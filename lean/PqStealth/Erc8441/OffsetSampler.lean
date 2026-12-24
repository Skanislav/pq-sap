import PqStealth.Erc8441.Scheme3Secp256k1Concrete
import Mathlib.Probability.ConditionalProbability

/-!
# The ERC-8441 rejection sampler and the attempt count

`OffsetRetry` models the sender as a fuel-truncated retry (`KEM.withRetry`): at most `fuel + 1`
attempts, the last one published even when its offset is invalid. ERC-8441 §2.4 instead redraws
until the offset derivation succeeds, so the published announcement is one encapsulation
**conditioned** on a valid shared secret. This module formalises that sampler and the observable
the retry model leaves out, the number of attempts.

The sampler's law is Mathlib's `ProbabilityTheory.cond` with every measurable space `⊤`. It is a
probability measure when the rejection probability is below one
(`isProbabilityMeasure_ercEncapsMeasure`), and it is within `rejectProb` of one plain
encapsulation on every set (`abs_ercEncapsMeasure_sub_le`). The fuel-truncated sender is within
`rejectProb ^ (fuel + 1)` of the sampler on every set
(`abs_retryEncaps_sub_ercEncapsMeasure_le`). `ercUnlinkBranch` gives the unlinkability branches
with the sampler as sender, as measures.

`pBad` stays a hypothesis, as in `OffsetRetry`: no small value is proved here.

## Main definitions

* `PqStealth.ercEncapsMeasure`: the ERC sender's output law: `𝒟[kem.encaps pk]` conditioned on
  `{ck | valid ck.2}`
* `PqStealth.ercUnlinkAdvantage`: unlinkability advantage with the ERC sampler as sender
* `PqStealth.retryEncapsCount`: the fuel-truncated retry, also returning the number of attempts
  made
* `PqStealth.StealthScheme.ofKEMFullRetryCount`: the retrying scheme whose announcement also
  publishes the number of attempts
* `PqStealth.StealthScheme.UnlinkAdv.withCountOne`: the plain-scheme adversary induced by one that
  also sees the attempt count

## Main statements

* `PqStealth.Erc8441.erc8441_scheme3_mlkem1024_ercSampler_unlinkAdvantage_le`:
  `erc8441_scheme3_mlkem1024_unlinkAdvantage_le` with the rejection sampler `ercEncapsMeasure` as
  its sender
* `PqStealth.ercEncapsMeasure_invalid`: the sampler never outputs an invalid shared secret
* `PqStealth.retry_tendsto_erc`: when one encapsulation is valid with positive probability, the
  fuel-truncated sender converges to `ercEncapsMeasure`
* `PqStealth.ercUnlinkAdvantage_le`: under the rejection bound `pBad`, the ERC sampler costs at
  most `2 · pBad`
* `PqStealth.unlinkAdvantage_withRetryCount_le`: publishing the attempt count costs at most
  `2 · pBad` against the plain scheme
-/

open OracleComp OracleSpec MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace PqStealth

/-! ## Conditioning a probability measure -/

section Conditioning

variable {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {A : Set α}

/-- Conditioning on `A` adds at most `μ Aᶜ` to the integral over `A` of a `[0, 1]`-valued
function. -/
theorem lintegral_cond_le_setLIntegral_add (hA : MeasurableSet A) (f : α → ℝ≥0∞)
    (hf : ∀ x, f x ≤ 1) : ∫⁻ x, f x ∂μ[|A] ≤ ∫⁻ x in A, f x ∂μ + μ Aᶜ := by
  have hI : ∫⁻ x in A, f x ∂μ ≤ μ A := by
    calc ∫⁻ x in A, f x ∂μ ≤ ∫⁻ _ in A, 1 ∂μ := lintegral_mono fun x => hf x
      _ = μ A := by rw [setLIntegral_const, one_mul]
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
  by_cases h0 : μ A = 0
  · rw [setLIntegral_measure_zero A f h0, mul_zero]
    exact zero_le
  · rw [ENNReal.inv_mul_le_iff h0 (measure_ne_top μ A)]
    calc (∫⁻ x in A, f x ∂μ) = (∫⁻ x in A, f x ∂μ) * (μ A + μ Aᶜ) := by
          rw [prob_add_prob_compl hA, mul_one]
      _ = μ A * (∫⁻ x in A, f x ∂μ) + (∫⁻ x in A, f x ∂μ) * μ Aᶜ := by ring
      _ ≤ μ A * (∫⁻ x in A, f x ∂μ) + μ A * μ Aᶜ := by gcongr
      _ = μ A * ((∫⁻ x in A, f x ∂μ) + μ Aᶜ) := by ring

/-- Conditioning on `A` lowers the integral of a `[0, 1]`-valued function by at most `μ Aᶜ`. -/
theorem lintegral_le_lintegral_cond_add (hA : MeasurableSet A) (f : α → ℝ≥0∞)
    (hf : ∀ x, f x ≤ 1) : ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂μ[|A] + μ Aᶜ := by
  refine (lintegral_add_compl (μ := μ) f hA).symm.trans_le (add_le_add ?_ ?_)
  · rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    calc ∫⁻ x in A, f x ∂μ = 1 * ∫⁻ x in A, f x ∂μ := (one_mul _).symm
      _ ≤ (μ A)⁻¹ * ∫⁻ x in A, f x ∂μ := by
          gcongr
          exact ENNReal.one_le_inv.2 prob_le_one
  · calc ∫⁻ x in Aᶜ, f x ∂μ ≤ ∫⁻ _ in Aᶜ, 1 ∂μ := lintegral_mono fun x => hf x
      _ = μ Aᶜ := by rw [setLIntegral_const, one_mul]

/-- Two-sided bounds `x ≤ y + q` and `y ≤ x + q` in `ℝ≥0∞`, with `y` and `q` finite, give
`|x - y| ≤ q` in `ℝ`. -/
theorem abs_toReal_sub_le_of_le_add {x y q : ℝ≥0∞} (hy : y ≠ ⊤) (hq : q ≠ ⊤)
    (h₁ : x ≤ y + q) (h₂ : y ≤ x + q) : |x.toReal - y.toReal| ≤ q.toReal := by
  have hx : x ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hy, hq⟩) h₁
  have h₁' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hy, hq⟩) h₁
  have h₂' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hx, hq⟩) h₂
  rw [ENNReal.toReal_add hy hq] at h₁'
  rw [ENNReal.toReal_add hx hq] at h₂'
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- On every set, conditioning on `A` moves a probability measure by at most `μ Aᶜ`. -/
theorem abs_cond_apply_sub_le (hA : MeasurableSet A) {S : Set α} (hS : MeasurableSet S) :
    |(μ[|A] S).toReal - (μ S).toReal| ≤ (μ Aᶜ).toReal := by
  have hf : ∀ x, S.indicator (1 : α → ℝ≥0∞) x ≤ 1 := fun x => by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
    · rw [Set.indicator_of_notMem hx]
      exact zero_le_one
  have h₁ := lintegral_cond_le_setLIntegral_add μ hA _ hf
  have h₂ := lintegral_le_lintegral_cond_add μ hA _ hf
  rw [lintegral_indicator_one hS] at h₁ h₂
  rw [lintegral_indicator_one hS] at h₂
  exact abs_toReal_sub_le_of_le_add (measure_ne_top μ S) (measure_ne_top μ Aᶜ)
    (h₁.trans (add_le_add (setLIntegral_le_lintegral A _) le_rfl)
      |>.trans_eq (by rw [lintegral_indicator_one hS])) h₂

end Conditioning

/-! ## The ERC sender's law -/

section Sampler

variable {PK SK C K Aux : Type}

/-- The complement of the valid set is the invalid set. -/
theorem compl_setOf_valid_eq (valid : K → Bool) :
    ({ck : C × K | valid ck.2 = true})ᶜ = {ck : C × K | valid ck.2 = false} := by
  ext ck
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Bool.not_eq_true]

/-- The rejection probability as the mass of the invalid set. -/
theorem rejectProb_eq_evalDist [MeasurableSpace (C × K)] [DiscreteMeasurableSpace (C × K)]
    (kem : KEM PK SK C K) (valid : K → Bool) (pk : PK) :
    rejectProb kem valid pk = 𝒟[kem.encaps pk] {ck | valid ck.2 = false} :=
  prEvent_eq_evalDist_of_discrete (kem.encaps pk) (fun ck => valid ck.2 = false)

/-- **The ERC-8441 sender's law** (§2.4): one encapsulation conditioned on a valid shared secret,
the output distribution of "redraw until the offset derivation succeeds". When every draw is
invalid (`rejectProb = 1`) this is the zero measure; the sampler then never terminates. -/
noncomputable def ercEncapsMeasure (kem : KEM PK SK C K) (valid : K → Bool) (pk : PK) :
    @Measure (C × K) ⊤ :=
  letI : MeasurableSpace (C × K) := ⊤
  𝒟[kem.encaps pk][|{ck | valid ck.2 = true}]

/-- The sampler never outputs an invalid shared secret. -/
theorem ercEncapsMeasure_invalid (kem : KEM PK SK C K) (valid : K → Bool) (pk : PK) :
    ercEncapsMeasure kem valid pk {ck | valid ck.2 = false} = 0 := by
  let _ : MeasurableSpace (C × K) := ⊤
  rw [ercEncapsMeasure, cond_apply MeasurableSet.of_discrete]
  have h : {ck : C × K | valid ck.2 = true} ∩ {ck | valid ck.2 = false} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun ck hck => absurd (hck.1.symm.trans hck.2) (by decide)
  rw [h, measure_empty, mul_zero]

/-- The sampler terminates with probability one when an encapsulation is valid with positive
probability. -/
theorem isProbabilityMeasure_ercEncapsMeasure (kem : KEM PK SK C K) (valid : K → Bool) (pk : PK)
    (h : rejectProb kem valid pk < 1) : IsProbabilityMeasure (ercEncapsMeasure kem valid pk) := by
  let _ : MeasurableSpace (C × K) := ⊤
  refine cond_isProbabilityMeasure fun h0 => ?_
  have hsum := prob_add_prob_compl (μ := 𝒟[kem.encaps pk])
    (MeasurableSet.of_discrete (s := {ck : C × K | valid ck.2 = true}))
  rw [h0, zero_add, compl_setOf_valid_eq, ← rejectProb_eq_evalDist] at hsum
  exact absurd hsum h.ne

/-- One draw from the sampler integrates a `[0, 1]`-valued function to at most its integral over
the valid set under one plain encapsulation, plus the rejection probability. -/
theorem lintegral_ercEncapsMeasure_le (kem : KEM PK SK C K) (valid : K → Bool) (pk : PK)
    (f : C × K → ℝ≥0∞) (hf : ∀ ck, f ck ≤ 1) :
    letI : MeasurableSpace (C × K) := ⊤
    ∫⁻ ck, f ck ∂ercEncapsMeasure kem valid pk ≤
      ∫⁻ ck in {ck | valid ck.2 = true}, f ck ∂𝒟[kem.encaps pk] + rejectProb kem valid pk := by
  let _ : MeasurableSpace (C × K) := ⊤
  rw [rejectProb_eq_evalDist, ← compl_setOf_valid_eq]
  exact lintegral_cond_le_setLIntegral_add _ MeasurableSet.of_discrete f hf

/-- One plain encapsulation integrates a `[0, 1]`-valued function to at most the sampler's
integral plus the rejection probability. -/
theorem lintegral_le_lintegral_ercEncapsMeasure (kem : KEM PK SK C K) (valid : K → Bool) (pk : PK)
    (f : C × K → ℝ≥0∞) (hf : ∀ ck, f ck ≤ 1) :
    letI : MeasurableSpace (C × K) := ⊤
    ∫⁻ ck, f ck ∂𝒟[kem.encaps pk] ≤
      ∫⁻ ck, f ck ∂ercEncapsMeasure kem valid pk + rejectProb kem valid pk := by
  let _ : MeasurableSpace (C × K) := ⊤
  rw [rejectProb_eq_evalDist, ← compl_setOf_valid_eq]
  exact lintegral_le_lintegral_cond_add _ MeasurableSet.of_discrete f hf

/-- **The sampler is within `rejectProb` of one plain encapsulation**, on every set. -/
theorem abs_ercEncapsMeasure_sub_le (kem : KEM PK SK C K) (valid : K → Bool) (pk : PK)
    (S : Set (C × K)) :
    letI : MeasurableSpace (C × K) := ⊤
    |(ercEncapsMeasure kem valid pk S).toReal - (𝒟[kem.encaps pk] S).toReal| ≤
      (rejectProb kem valid pk).toReal := by
  let _ : MeasurableSpace (C × K) := ⊤
  rw [rejectProb_eq_evalDist, ← compl_setOf_valid_eq]
  exact abs_cond_apply_sub_le _ MeasurableSet.of_discrete MeasurableSet.of_discrete

/-- One step of the retried sender: a valid first attempt is published, an invalid one restarts
with one less attempt. -/
theorem evalDist_retryEncaps_succ_apply (encaps : PK → ProbComp (C × K)) (valid : K → Bool)
    (n : Nat) (pk : PK) (S : Set (C × K)) :
    letI : MeasurableSpace (C × K) := ⊤
    𝒟[retryEncaps encaps valid (n + 1) pk] S =
      𝒟[encaps pk] ({ck | valid ck.2 = true} ∩ S) +
        𝒟[encaps pk] {ck | valid ck.2 = false} * 𝒟[retryEncaps encaps valid n pk] S := by
  let _ : MeasurableSpace (C × K) := ⊤
  have hA : MeasurableSet {ck : C × K | valid ck.2 = true} := MeasurableSet.of_discrete
  rw [retryEncaps, evalDist_bind_of_discrete,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
    ← lintegral_add_compl _ hA]
  congr 1
  · rw [setLIntegral_congr_fun hA (g := fun ck => S.indicator 1 ck) fun ck hck => ?_]
    · rw [lintegral_indicator_one MeasurableSet.of_discrete,
        Measure.restrict_apply MeasurableSet.of_discrete, Set.inter_comm]
    · have hv : valid ck.2 = true := hck
      simp only [hv, ↓reduceIte, evalDist_pure, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  · rw [setLIntegral_congr_fun hA.compl
      (g := fun _ => 𝒟[retryEncaps encaps valid n pk] S) fun ck hck => ?_]
    · rw [setLIntegral_const, compl_setOf_valid_eq, mul_comm]
    · have hv : valid ck.2 = false := by
        simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, Bool.not_eq_true] using hck
      simp only [hv, Bool.false_eq_true, ↓reduceIte]

/-- The sampler's mass on `S` is the fixed point of the retry step:
`erc(S) = Pr[valid ∧ S] + rejectProb · erc(S)`. -/
theorem ercEncapsMeasure_toReal_eq (kem : KEM PK SK C K) (valid : K → Bool) (pk : PK)
    (S : Set (C × K)) :
    letI : MeasurableSpace (C × K) := ⊤
    (ercEncapsMeasure kem valid pk S).toReal =
      (𝒟[kem.encaps pk] ({ck | valid ck.2 = true} ∩ S)).toReal +
        (rejectProb kem valid pk).toReal * (ercEncapsMeasure kem valid pk S).toReal := by
  let _ : MeasurableSpace (C × K) := ⊤
  have hA : MeasurableSet {ck : C × K | valid ck.2 = true} := MeasurableSet.of_discrete
  have hsum := prob_add_prob_compl (μ := 𝒟[kem.encaps pk]) hA
  have hmul : 𝒟[kem.encaps pk] {ck | valid ck.2 = true} * ercEncapsMeasure kem valid pk S =
      𝒟[kem.encaps pk] ({ck | valid ck.2 = true} ∩ S) := by
    rw [ercEncapsMeasure, cond_apply hA]
    by_cases h0 : 𝒟[kem.encaps pk] {ck | valid ck.2 = true} = 0
    · rw [h0, zero_mul, eq_comm]
      exact measure_mono_null Set.inter_subset_left h0
    · rw [← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]
  rw [compl_setOf_valid_eq, ← rejectProb_eq_evalDist] at hsum
  have hsumR : (𝒟[kem.encaps pk] {ck | valid ck.2 = true}).toReal +
      (rejectProb kem valid pk).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (ne_top_of_le_ne_top ENNReal.one_ne_top
      (hsum ▸ le_add_self)), hsum, ENNReal.toReal_one]
  have hmulR := congrArg ENNReal.toReal hmul
  rw [ENNReal.toReal_mul] at hmulR
  calc (ercEncapsMeasure kem valid pk S).toReal =
        ((𝒟[kem.encaps pk] {ck | valid ck.2 = true}).toReal + (rejectProb kem valid pk).toReal) *
          (ercEncapsMeasure kem valid pk S).toReal := by rw [hsumR, one_mul]
    _ = _ := by rw [add_mul, hmulR]

/-- **The fuel-truncated sender approaches the ERC sampler geometrically**: on every set, the
retried encapsulation with `fuel + 1` attempts is within `rejectProb ^ (fuel + 1)` of
`ercEncapsMeasure`. -/
theorem abs_retryEncaps_sub_ercEncapsMeasure_le (kem : KEM PK SK C K) (valid : K → Bool)
    (fuel : Nat) (pk : PK) (S : Set (C × K)) :
    letI : MeasurableSpace (C × K) := ⊤
    |(𝒟[retryEncaps kem.encaps valid fuel pk] S).toReal -
        (ercEncapsMeasure kem valid pk S).toReal| ≤
      (rejectProb kem valid pk).toReal ^ (fuel + 1) := by
  let _ : MeasurableSpace (C × K) := ⊤
  have hq : 0 ≤ (rejectProb kem valid pk).toReal := ENNReal.toReal_nonneg
  induction fuel with
  | zero =>
    rw [zero_add, pow_one, abs_sub_comm]
    exact abs_ercEncapsMeasure_sub_le kem valid pk S
  | succ n ih =>
    have hrec := congrArg ENNReal.toReal (evalDist_retryEncaps_succ_apply kem.encaps valid n pk S)
    rw [ENNReal.toReal_add (measure_ne_top _ _)
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ← rejectProb_eq_evalDist] at hrec
    have hfix := ercEncapsMeasure_toReal_eq kem valid pk S
    have hstep : (𝒟[retryEncaps kem.encaps valid (n + 1) pk] S).toReal -
          (ercEncapsMeasure kem valid pk S).toReal =
        (rejectProb kem valid pk).toReal * ((𝒟[retryEncaps kem.encaps valid n pk] S).toReal -
          (ercEncapsMeasure kem valid pk S).toReal) := by
      rw [hrec, mul_sub]
      linarith
    rw [hstep, abs_mul, abs_of_nonneg hq, pow_succ' _ (n + 1)]
    exact mul_le_mul_of_nonneg_left ih hq

/-- **Convergence of the retry model to the ERC sampler.** When one encapsulation is valid with
positive probability, the fuel-truncated sender converges to `ercEncapsMeasure` on every set as
the fuel grows. -/
theorem retry_tendsto_erc (kem : KEM PK SK C K) (valid : K → Bool) (pk : PK) (S : Set (C × K))
    (h : rejectProb kem valid pk < 1) :
    letI : MeasurableSpace (C × K) := ⊤
    Filter.Tendsto (fun fuel => (𝒟[retryEncaps kem.encaps valid fuel pk] S).toReal) Filter.atTop
      (𝓝 (ercEncapsMeasure kem valid pk S).toReal) := by
  let _ : MeasurableSpace (C × K) := ⊤
  have hq0 : 0 ≤ (rejectProb kem valid pk).toReal := ENNReal.toReal_nonneg
  have hq1 : (rejectProb kem valid pk).toReal < 1 := by
    have := ENNReal.toReal_strict_mono ENNReal.one_ne_top h
    rwa [ENNReal.toReal_one] at this
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun fuel => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (Filter.tendsto_add_atTop_nat 1))
  rw [Real.dist_eq]
  exact abs_retryEncaps_sub_ercEncapsMeasure_le kem valid fuel pk S

/-! ## Unlinkability with the ERC sampler -/

/-- One branch of the unlinkability game with the ERC sampler as sender, as a measure: two
honest key pairs, an announcement to recipient `b` drawn from `ercEncapsMeasure`, then the
adversary. -/
noncomputable def ercUnlinkBranch (kem : KEM PK SK C K) (auxGen : K → PK → Aux)
    (valid : K → Bool) (adv : StealthScheme.UnlinkAdv PK (C × Aux)) (b : Bool) : Measure Bool :=
  letI : MeasurableSpace (PK × PK) := ⊤
  letI : MeasurableSpace (C × K) := ⊤
  𝒟[kem.anonSetup].bind fun a =>
    (ercEncapsMeasure kem valid (if b then a.2 else a.1)).bind fun ck =>
      𝒟[adv a.1 a.2 (ck.1, auxGen ck.2 (if b then a.2 else a.1))]

/-- Each sampler branch is a probability measure when every honest key rejects with probability
at most `pBad < 1`: the sampler then terminates for every honest recipient. -/
theorem isProbabilityMeasure_ercUnlinkBranch (kem : KEM PK SK C K) (auxGen : K → PK → Aux)
    (valid : K → Bool) (adv : StealthScheme.UnlinkAdv PK (C × Aux)) (b : Bool) {pBad : ℝ≥0∞}
    (hbad : ∀ pk ∈ pkSupport kem, rejectProb kem valid pk ≤ pBad) (hlt : pBad < 1) :
    IsProbabilityMeasure (ercUnlinkBranch kem auxGen valid adv b) := by
  let _ : MeasurableSpace (PK × PK) := ⊤
  let _ : MeasurableSpace (C × K) := ⊤
  have hinner : ∀ᵐ a ∂𝒟[kem.anonSetup],
      ((ercEncapsMeasure kem valid (if b then a.2 else a.1)).bind fun ck =>
        𝒟[adv a.1 a.2 (ck.1, auxGen ck.2 (if b then a.2 else a.1))]) Set.univ = 1 := by
    refine evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun a ha => ?_
    obtain ⟨h1, h2⟩ := mem_pkSupport_of_mem_anonSetup kem ha
    have hpk : rejectProb kem valid (if b then a.2 else a.1) < 1 := by
      cases b
      · exact (hbad _ h1).trans_lt hlt
      · exact (hbad _ h2).trans_lt hlt
    have := isProbabilityMeasure_ercEncapsMeasure kem valid _ hpk
    rw [Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
    simp only [measure_univ, lintegral_const, mul_one]
  refine ⟨?_⟩
  rw [ercUnlinkBranch, Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable,
    lintegral_congr_ae hinner, lintegral_const, measure_univ, mul_one]

/-- Unlinkability advantage with the ERC sampler as sender: the distance between the two
branches' probabilities of output `true`. -/
noncomputable def ercUnlinkAdvantage (kem : KEM PK SK C K) (auxGen : K → PK → Aux)
    (valid : K → Bool) (adv : StealthScheme.UnlinkAdv PK (C × Aux)) : ℝ :=
  |(ercUnlinkBranch kem auxGen valid adv true {true}).toReal -
    (ercUnlinkBranch kem auxGen valid adv false {true}).toReal|

/-- A `[0, 1]`-valued integrand, bounded pointwise up to `c` almost everywhere, integrates to the
bound up to `c` under a probability measure. -/
theorem lintegral_le_lintegral_add_of_ae {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {F G : α → ℝ≥0∞} (c : ℝ≥0∞) (h : ∀ᵐ a ∂μ, F a ≤ G a + c) :
    ∫⁻ a, F a ∂μ ≤ ∫⁻ a, G a ∂μ + c :=
  calc ∫⁻ a, F a ∂μ ≤ ∫⁻ a, (G a + c) ∂μ := lintegral_mono_ae h
    _ = ∫⁻ a, G a ∂μ + c := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

variable [DecidableEq Aux]

/-- One sampler branch is within `pBad` of the same branch of the plain scheme. -/
theorem abs_ercUnlinkBranch_sub_le (kem : KEM PK SK C K) (auxGen : K → PK → Aux)
    (valid : K → Bool) (adv : StealthScheme.UnlinkAdv PK (C × Aux)) (pBad : ℝ≥0∞)
    (hbad : ∀ pk ∈ pkSupport kem, rejectProb kem valid pk ≤ pBad) (hp : pBad ≠ ⊤) (b : Bool) :
    |(ercUnlinkBranch kem auxGen valid adv b {true}).toReal -
      (𝒟[(StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
        (StealthScheme.ofKEMFull kem auxGen).unlinkBranch adv b] {true}).toReal| ≤ pBad.toReal := by
  let _ : MeasurableSpace (PK × PK) := ⊤
  let _ : MeasurableSpace (C × K) := ⊤
  let pkOf : PK × PK → PK := fun a => if b then a.2 else a.1
  let g : PK × PK → C × K → ℝ≥0∞ := fun a ck => 𝒟[adv a.1 a.2 (ck.1, auxGen ck.2 (pkOf a))] {true}
  have hg : ∀ a ck, g a ck ≤ 1 := fun _ _ => prob_le_one
  have hE : ercUnlinkBranch kem auxGen valid adv b {true} =
      ∫⁻ a, ∫⁻ ck, g a ck ∂ercEncapsMeasure kem valid (pkOf a) ∂𝒟[kem.anonSetup] := by
    rw [ercUnlinkBranch, Measure.bind_apply (measurableSet_singleton true)
      Measurable.of_discrete.aemeasurable]
    refine lintegral_congr fun a => ?_
    rw [Measure.bind_apply (measurableSet_singleton true) Measurable.of_discrete.aemeasurable]
  have hP : 𝒟[(StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
        (StealthScheme.ofKEMFull kem auxGen).unlinkBranch adv b] {true} =
      ∫⁻ a, ∫⁻ ck, g a ck ∂𝒟[kem.encaps (pkOf a)] ∂𝒟[kem.anonSetup] := by
    rw [unlinkSetup_ofKEMFull, evalDist_bind_of_discrete,
      Measure.bind_apply (measurableSet_singleton true) Measurable.of_discrete.aemeasurable]
    refine lintegral_congr fun a => ?_
    have hbr : (StealthScheme.ofKEMFull kem auxGen).unlinkBranch adv b a =
        kem.encaps (pkOf a) >>= fun ck => adv a.1 a.2 (ck.1, auxGen ck.2 (pkOf a)) := by
      simp only [StealthScheme.unlinkBranch, StealthScheme.ofKEMFull, pkOf, bind_assoc, pure_bind]
    rw [hbr, evalDist_bind_of_discrete,
      Measure.bind_apply (measurableSet_singleton true) Measurable.of_discrete.aemeasurable]
  have hsupp : ∀ a ∈ support kem.anonSetup, rejectProb kem valid (pkOf a) ≤ pBad := by
    intro a ha
    obtain ⟨h1, h2⟩ := mem_pkSupport_of_mem_anonSetup kem ha
    cases b
    · exact hbad _ h1
    · exact hbad _ h2
  rw [hE, hP]
  refine abs_toReal_sub_le_of_le_add ?_ hp ?_ ?_
  · refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∫⁻ a, ∫⁻ ck, g a ck ∂𝒟[kem.encaps (pkOf a)] ∂𝒟[kem.anonSetup] ≤
          ∫⁻ _, 1 ∂𝒟[kem.anonSetup] := lintegral_mono fun a =>
            (lintegral_mono fun ck => hg a ck).trans_eq (by rw [lintegral_const, measure_univ,
              mul_one])
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
  · refine lintegral_le_lintegral_add_of_ae _ _ (evalDist.ae_of_forall_mem_support _ _
      MeasurableSet.of_discrete fun a ha => ?_)
    exact (lintegral_ercEncapsMeasure_le kem valid (pkOf a) (g a) (hg a)).trans
      (add_le_add (setLIntegral_le_lintegral _ _) (hsupp a ha))
  · refine lintegral_le_lintegral_add_of_ae _ _ (evalDist.ae_of_forall_mem_support _ _
      MeasurableSet.of_discrete fun a ha => ?_)
    exact (lintegral_le_lintegral_ercEncapsMeasure kem valid (pkOf a) (g a) (hg a)).trans
      (add_le_add le_rfl (hsupp a ha))

/-- **The ERC sampler costs at most `2 · pBad`.** If every honest key rejects a fresh shared
secret with probability at most `pBad`, unlinkability with the ERC's rejection sampler as sender
is at most that of the plain scheme (one encapsulation, no validity condition) plus `2 · pBad`.

The left side is at most `1`, so the bound is trivial for every `pBad ≥ 1/2`. `hbad` is a
hypothesis: the only value at which it is proved is `pBad = 1` (`rejectBound_one`), where the
sampler may be the zero measure. The branches are probability measures when `pBad < 1`
(`isProbabilityMeasure_ercUnlinkBranch`). -/
theorem ercUnlinkAdvantage_le (kem : KEM PK SK C K) (auxGen : K → PK → Aux) (valid : K → Bool)
    (adv : StealthScheme.UnlinkAdv PK (C × Aux)) (pBad : ℝ) (hp0 : 0 ≤ pBad)
    (hbad : ∀ pk ∈ pkSupport kem, rejectProb kem valid pk ≤ ENNReal.ofReal pBad) :
    ercUnlinkAdvantage kem auxGen valid adv ≤
      (StealthScheme.ofKEMFull kem auxGen).unlinkAdvantage adv + 2 * pBad := by
  have hb := fun b => abs_ercUnlinkBranch_sub_le kem auxGen valid adv (ENNReal.ofReal pBad) hbad
    ENNReal.ofReal_ne_top b
  rw [ENNReal.toReal_ofReal hp0] at hb
  have ht := abs_le.1 (hb true)
  have hf := abs_le.1 (hb false)
  rw [StealthScheme.unlinkAdvantage_eq_branchDistAdvantage]
  unfold PFunctor.FreeM.boolDistAdvantage
  rw [Measure.toReal_boolDist]
  unfold ercUnlinkAdvantage
  set Pt := (𝒟[(StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
    (StealthScheme.ofKEMFull kem auxGen).unlinkBranch adv true] {true}).toReal
  set Pf := (𝒟[(StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
    (StealthScheme.ofKEMFull kem auxGen).unlinkBranch adv false] {true}).toReal
  have h3 := le_abs_self (Pt - Pf)
  have h4 := neg_abs_le (Pt - Pf)
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2, hf.1, hf.2]

end Sampler

/-! ## The attempt count -/

section Count

variable {PK SK C K Aux : Type}

/-- The fuel-truncated retry, also returning the number of attempts made (`1` to `fuel + 1`). -/
def retryEncapsCount (encaps : PK → ProbComp (C × K)) (valid : K → Bool) :
    Nat → PK → ProbComp ((C × K) × Nat)
  | 0, pk => (fun ck => (ck, 1)) <$> encaps pk
  | n + 1, pk => do
      let ck ← encaps pk
      if valid ck.2 then pure (ck, 1)
      else (fun r => (r.1, r.2 + 1)) <$> retryEncapsCount encaps valid n pk

/-- Forgetting the count gives the retried encapsulation of `OffsetRetry`. -/
theorem fst_map_retryEncapsCount (encaps : PK → ProbComp (C × K)) (valid : K → Bool) :
    ∀ (n : Nat) (pk : PK),
      Prod.fst <$> retryEncapsCount encaps valid n pk = retryEncaps encaps valid n pk
  | 0, pk => by
    rw [retryEncapsCount, retryEncaps, Functor.map_map]
    exact id_map (encaps pk)
  | n + 1, pk => by
    rw [retryEncapsCount, retryEncaps, map_bind]
    refine bind_congr fun ck => ?_
    cases valid ck.2
    · simp only [Bool.false_eq_true, ↓reduceIte, Functor.map_map]
      exact fst_map_retryEncapsCount encaps valid n pk
    · simp only [↓reduceIte, map_pure]

/-- The counted retry is within the rejection probability of one plain attempt with count `1`. -/
theorem measureETVDist_retryEncapsCount_le [MeasurableSpace (C × K)]
    [DiscreteMeasurableSpace (C × K)] [MeasurableSpace ((C × K) × Nat)]
    (encaps : PK → ProbComp (C × K)) (valid : K → Bool) (fuel : Nat) (pk : PK) :
    measureETVDist (retryEncapsCount encaps valid fuel pk) ((fun ck => (ck, 1)) <$> encaps pk) ≤
      𝒟[encaps pk] {ck | valid ck.2 = false} := by
  cases fuel with
  | zero => simp only [retryEncapsCount, measureETVDist_self, zero_le]
  | succ n =>
    rw [map_eq_bind_pure_comp]
    have h := measureETVDist_bind_bind_le_of_bad (encaps pk)
      (fun ck => if valid ck.2 then pure (ck, 1)
        else (fun r => (r.1, r.2 + 1)) <$> retryEncapsCount encaps valid n pk)
      (pure ∘ fun ck => (ck, 1)) Measurable.of_discrete Measurable.of_discrete
      (bad := {ck | valid ck.2 = false}) MeasurableSet.of_discrete 0 (by
        refine Filter.Eventually.of_forall fun ck hck => ?_
        have hv : valid ck.2 = true := by
          simpa only [Set.mem_ofPred_eq, Bool.not_eq_false] using hck
        simp only [hv, ite_true, Function.comp_apply, measureETVDist_self, le_refl])
    simpa only [retryEncapsCount, zero_mul, add_zero] using h

variable [DecidableEq Aux]

/-- The retrying scheme whose announcement also publishes the number of attempts. Key generation
and scanning are those of `StealthScheme.ofKEMFull`; the scanner ignores the count. -/
def StealthScheme.ofKEMFullRetryCount (kem : KEM PK SK C K) (auxGen : K → PK → Aux)
    (valid : K → Bool) (fuel : Nat) : StealthScheme PK (SK × PK) ((C × Aux) × Nat) where
  keygen := (StealthScheme.ofKEMFull kem auxGen).keygen
  announce pk := do
    let r ← retryEncapsCount kem.encaps valid fuel pk
    pure ((r.1.1, auxGen r.1.2 pk), r.2)
  scan sk a := (StealthScheme.ofKEMFull kem auxGen).scan sk a.1

/-- The plain-scheme adversary induced by one that also sees the attempt count: it supplies the
count `1`. -/
def StealthScheme.UnlinkAdv.withCountOne (adv : StealthScheme.UnlinkAdv PK ((C × Aux) × Nat)) :
    StealthScheme.UnlinkAdv PK (C × Aux) :=
  fun pk0 pk1 c => adv pk0 pk1 (c, 1)

/-- Branchwise closeness bounds unlinkability: if each branch of `S` against `adv` is within `ε`
(as a Boolean distinguishing advantage) of the same branch of `T` against `adv'`, then
`S`'s advantage is at most `T`'s plus `2 · ε`. -/
theorem StealthScheme.unlinkAdvantage_le_add_of_branch {MetaPub MetaPriv MetaPriv' A A' : Type}
    (S : StealthScheme MetaPub MetaPriv A) (T : StealthScheme MetaPub MetaPriv' A')
    (adv : StealthScheme.UnlinkAdv MetaPub A) (adv' : StealthScheme.UnlinkAdv MetaPub A') (ε : ℝ)
    (h : ∀ b, (S.unlinkSetup >>= S.unlinkBranch adv b).boolDistAdvantage
      (T.unlinkSetup >>= T.unlinkBranch adv' b) ≤ ε) :
    S.unlinkAdvantage adv ≤ T.unlinkAdvantage adv' + 2 * ε := by
  rw [StealthScheme.unlinkAdvantage_eq_branchDistAdvantage,
    StealthScheme.unlinkAdvantage_eq_branchDistAdvantage]
  have ht := h true
  have hf := h false
  have c1 := ProbComp.boolDistAdvantage_triangle (S.unlinkSetup >>= S.unlinkBranch adv true)
    (T.unlinkSetup >>= T.unlinkBranch adv' true) (S.unlinkSetup >>= S.unlinkBranch adv false)
  have c2 := ProbComp.boolDistAdvantage_triangle (T.unlinkSetup >>= T.unlinkBranch adv' true)
    (T.unlinkSetup >>= T.unlinkBranch adv' false) (S.unlinkSetup >>= S.unlinkBranch adv false)
  rw [ProbComp.boolDistAdvantage_comm (T.unlinkSetup >>= T.unlinkBranch adv' false)] at c2
  linarith

/-- **Publishing the attempt count costs at most `2 · pBad`.** With probability at least
`1 - rejectProb` the first attempt is valid and the count is `1`; so the scheme that publishes
the count, against any adversary, is at most the plain scheme against the named adversary
`adv.withCountOne` plus `2 · pBad`, for every fuel. -/
theorem unlinkAdvantage_withRetryCount_le (kem : KEM PK SK C K) (auxGen : K → PK → Aux)
    (valid : K → Bool) (fuel : Nat) (adv : StealthScheme.UnlinkAdv PK ((C × Aux) × Nat))
    (pBad : ℝ) (hp0 : 0 ≤ pBad)
    (hbad : ∀ pk ∈ pkSupport kem, rejectProb kem valid pk ≤ ENNReal.ofReal pBad) :
    (StealthScheme.ofKEMFullRetryCount kem auxGen valid fuel).unlinkAdvantage adv ≤
      (StealthScheme.ofKEMFull kem auxGen).unlinkAdvantage adv.withCountOne + 2 * pBad := by
  refine StealthScheme.unlinkAdvantage_le_add_of_branch _ _ _ _ pBad fun b => ?_
  refine (boolDistAdvantage_le_measureTVDist _ _).trans ?_
  rw [measureTVDist_eq_toReal_measureETVDist]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans (ENNReal.toReal_ofReal hp0).le
  let _ : MeasurableSpace (PK × PK) := ⊤
  let _ : MeasurableSpace (C × K) := ⊤
  let _ : MeasurableSpace ((C × K) × Nat) := ⊤
  have hset : (StealthScheme.ofKEMFullRetryCount kem auxGen valid fuel).unlinkSetup =
      (StealthScheme.ofKEMFull kem auxGen).unlinkSetup := rfl
  rw [hset]
  refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete
    Measurable.of_discrete (fun _ => ENNReal.ofReal pBad) ?_).trans ?_
  · refine evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun a ha => ?_
    rw [unlinkSetup_ofKEMFull] at ha
    obtain ⟨h1, h2⟩ := mem_pkSupport_of_mem_anonSetup kem ha
    have hpk : (if b then a.2 else a.1) ∈ pkSupport kem := by
      cases b
      · exact h1
      · exact h2
    have e1 : (StealthScheme.ofKEMFullRetryCount kem auxGen valid fuel).unlinkBranch adv b a =
        retryEncapsCount kem.encaps valid fuel (if b then a.2 else a.1) >>= fun r =>
          adv a.1 a.2 ((r.1.1, auxGen r.1.2 (if b then a.2 else a.1)), r.2) := by
      simp only [StealthScheme.unlinkBranch, StealthScheme.ofKEMFullRetryCount, bind_assoc,
        pure_bind]
    have e2 : (StealthScheme.ofKEMFull kem auxGen).unlinkBranch adv.withCountOne b a =
        ((fun ck => (ck, 1)) <$> kem.encaps (if b then a.2 else a.1)) >>= fun r =>
          adv a.1 a.2 ((r.1.1, auxGen r.1.2 (if b then a.2 else a.1)), r.2) := by
      simp only [StealthScheme.unlinkBranch, StealthScheme.ofKEMFull,
        StealthScheme.UnlinkAdv.withCountOne, bind_assoc, pure_bind, bind_map_left]
    rw [e1, e2]
    refine (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans ?_
    refine (measureETVDist_retryEncapsCount_le kem.encaps valid fuel _).trans ?_
    refine le_trans (le_of_eq ?_) (hbad _ hpk)
    exact (rejectProb_eq_evalDist kem valid _).symm
  · simp only [lintegral_const, measure_univ, mul_one, le_refl]

end Count

end PqStealth

/-! ## The ERC-8441 scheme-3 instance -/

namespace PqStealth.Erc8441

open MLKEM MLKEM.Concrete

/-- **The active scheme-3 bound with the ERC's rejection sampler.** The sender of
`erc8441_scheme3_mlkem1024_unlinkAdvantage_le` replaced by ERC-8441 §2.4's "redraw until the
offset is valid" (`ercEncapsMeasure`), at every ERC-8441 byte function. The residuals and
hypotheses are those of `erc8441_scheme3_mlkem1024_unlinkAdvantage_le` without `fuel`; the
hypothesis bundle is the same and is inhabited by
`erc8441_scheme3_mlkem1024_hypotheses_inhabited`.

That witness takes `pBad = 1`, the only value at which `hbad` is proved; the left side is at
most `1`, so the bound says nothing for `pBad ≥ 1/2`. No small `pBad` is proved for SHA-256. -/
theorem erc8441_scheme3_mlkem1024_ercSampler_unlinkAdvantage_le
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)
    (spendingPubGen : ProbComp Secp256k1Point)
    (hspend : HonestSpendingKeys hp hord spendingPubGen)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem1024 mlkem1024Encoding → EncapsulationKey mlkem1024 mlkem1024Encoding)
    (adv : Erc8441UnlinkAdv1024)
    (epsilonPrim epsilonKeyIdeal : ℝ) (pBad : ℝ) (hp0 : 0 ≤ pBad)
    (hPrim : ∀ b, primitiveIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
      (erc8441ReducedAdv hp hord hn spendingPubGen adv) b ≤ epsilonPrim)
    (hKeyIdeal : ∀ b, keyIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
      (erc8441ReducedAdv hp hord hn spendingPubGen adv)
      PqStealth.mlkem1024CompressedUniformCiphertext b ≤ epsilonKeyIdeal)
    (hbad : ∀ q ∈ pkSupport (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret),
      rejectProb (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret) (offsetValid vecToByteArray) q ≤ ENNReal.ofReal pBad) :
    ercUnlinkAdvantage
      (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret)
      (scheme3Aux erc8441ViewTag (erc8441StealthAddress hp hord)) (offsetValid vecToByteArray)
      adv ≤
      sharedSecretHiding
        (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
          encapsulationPublicOfSecret)
        (scheme3Aux erc8441ViewTag (erc8441StealthAddress hp hord)) adv true
      + (blindingAdvantage
          (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
            encapsulationPublicOfSecret)
          (secp256k1BlindedAux hp hord ethAddress) erc8441ViewTag (offsetTotal vecToByteArray)
          adv true
        + blindingAdvantage
          (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
            encapsulationPublicOfSecret)
          (secp256k1BlindedAux hp hord ethAddress) erc8441ViewTag (offsetTotal vecToByteArray)
          adv false)
      + (KEM.mlkem1024SprBound (erc8441ReducedAdv hp hord hn spendingPubGen adv) true
          epsilonPrim epsilonKeyIdeal
        + KEM.mlkem1024SprBound (erc8441ReducedAdv hp hord hn spendingPubGen adv) false
          epsilonPrim epsilonKeyIdeal)
      + sharedSecretHiding
        (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
          encapsulationPublicOfSecret)
        (scheme3Aux erc8441ViewTag (erc8441StealthAddress hp hord)) adv false + 2 * pBad := by
  have hsampler := ercUnlinkAdvantage_le
    (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret encapsulationPublicOfSecret)
    (scheme3Aux erc8441ViewTag (erc8441StealthAddress hp hord)) (offsetValid vecToByteArray) adv
    pBad hp0 hbad
  have hcap : (StealthScheme.ofKEMFull
      (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret)
      (scheme3Aux erc8441ViewTag (erc8441StealthAddress hp hord))).unlinkAdvantage adv ≤ _ :=
    secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding hp hord hn xCoordBytes
      secp256k1Packers1024 erc8441Ds spendingPubGen hspend viewingPublicOfSecret
      encapsulationPublicOfSecret erc8441ViewTag ethAddress (offsetTotal vecToByteArray) adv
      epsilonPrim epsilonKeyIdeal hPrim hKeyIdeal
  linarith

end PqStealth.Erc8441
