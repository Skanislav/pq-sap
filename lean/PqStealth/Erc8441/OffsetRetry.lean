import PqStealth.Erc8441.AddressBlinding
import PqStealth.Erc8441.HybridCombineLink
import PqStealth.Hybrid.HybridKEM.Parallel
import PqStealth.Hybrid.HybridKEM.SumBound
import PqStealth.KEM.KEMAnonymity.Basic
import PqStealth.KEM.KEMAnonymity.StealthScheme
import PqStealth.MLKEM.SPRTwoHop.Assumptions
import PqStealth.MLKEM.SPRTwoHop.Decomposition
import VCVio.EvalDist.MeasureTVDist.Bind
import VCVio.EvalDist.MeasureTVDist.Event

/-!
# Partial offset: rejection with retry

ERC-8441 derives the address offset from `SHA-256(offsetDomain ‖ ss)` and fails the whole
derivation when the value is `0` or `≥ n`; reduction mod `n` is forbidden
(`Erc8441.offsetScalar : Option Scalar`). The sender then announces with fresh randomness. The
address-blinding results in `AddressBlinding` and `HybridCombineLink` use a total scalar
`h : K → ZMod n`. This module bridges the two.

`KEM.withRetry kem valid fuel` is the KEM whose encapsulation retries while the shared secret
fails `valid`, for at most `fuel + 1` attempts, then returns the last attempt. Every output is an
output of `kem.encaps` (`support_retryEncaps_subset`), and key generation and decapsulation are
unchanged. The bridge is a coupling bound: one announcement from the retry KEM is within total
variation `rejectProb` of one announcement from the plain KEM, since the two agree whenever the
first attempt is valid. Hence

  `unlinkAdvantage (retry) ≤ unlinkAdvantage (plain) + 2 · pBad`

whenever every honest key rejects with probability at most `pBad`, for every `fuel`. The same
coupling transfers the other properties: support-level correctness unchanged
(`KEM.withRetry_correctOnSupport`), δ-correctness at `δ + pBad` (`KEM.withRetry_deltaCorrect`),
and the false-positive rate at `+ pBad` (`falsePositiveRate_ofKEMFull_withRetry_le`).

What is modelled here is a fuel-truncated sender, not the ERC's rejection sampler, which redraws
until the offset is valid and so outputs `encaps` conditioned on a valid offset. The proofs use
only that the retry sender agrees with one plain encapsulation on the branch where the first
attempt is valid; what it does on the invalid branch is charged in full to `pBad`. In the games
of this module only the final announcement is observable. The ERC's unbounded redraw and the
number of attempts are modelled in `OffsetSampler` (`ercEncapsMeasure`, the sampler's law as a
measure, with `ercUnlinkAdvantage_le`; `retryEncapsCount`, the attempt count of the
fuel-truncated sender, with `unlinkAdvantage_withRetryCount_le`). The sender's timing within one
attempt is outside every model.

`pBad` is a hypothesis (`hbad`); no small value is proved. `rejectBound_one` shows that the
hypothesis bundle holds at `pBad = 1`, but every `pBad ≥ 1/2` makes the unlinkability bound
trivial, since an advantage is at most `1`. `2^256 − n + 1` of the `2^256` digests fail, so a
uniform digest is unusable with probability exactly `offsetBadRate` (`OffsetDigest`); the ERC's
"below 2^-127" is a heuristic for a uniformly random digest. A small `pBad` for SHA-256 on honest
shared secrets, for every honest key, would need a model of the hash (such as a random oracle) that
this repository does not provide.

When every attempt fails, the model publishes the last one with offset `0` (`offsetTotal`), whose
address is that of the registered spending key itself. The ERC never publishes it. The model's
scanner (`StealthScheme.ofKEMFull`) recomputes the auxiliary data from the decapsulated secret,
also gets offset `0`, and accepts that announcement; an ERC scanner skips any announcement whose
offset derivation fails (ERC-8441 §2.5, listed as a skip in §2.7). The bounds here absorb the
event, but the model and the ERC scanner differ on it; `ScannerErc` defines the scanner with the
skip.

## Main definitions

* `PqStealth.KEM.withRetry`: the KEM whose encapsulation retries on invalid shared secrets
* `PqStealth.Erc8441.offsetTotal`: the offset as a total scalar: the ERC's offset when valid, and
  `0` otherwise
* `PqStealth.Erc8441.offsetValid`: a shared secret is usable when the ERC's offset derivation
  succeeds
* `PqStealth.retryEncaps`: encapsulate, and retry up to `fuel` more times while the shared secret
  fails `valid`
* `PqStealth.rejectProb`: the probability that one encapsulation to `pk` yields an invalid shared
  secret

## Main statements

* `PqStealth.rejectBound_one`: `pBad = 1` satisfies the per-key rejection bound for every KEM and
  validity test
* `PqStealth.unlinkAdvantage_withRetry_le`: under the rejection bound `pBad`, retry costs at most
  `2 · pBad` in unlinkability advantage
* `PqStealth.KEM.withRetry_correctOnSupport`: support-level correctness transfers to the retrying
  KEM unchanged
* `PqStealth.KEM.withRetry_deltaCorrect`: a `δ`-correct KEM with rejection bound `pBad` gives a
  `(δ + pBad)`-correct retrying KEM
* `PqStealth.falsePositiveRate_ofKEMFull_withRetry_le`: the retrying scheme's false-positive rate
  is at most the plain scheme's plus `pBad`
* `PqStealth.Erc8441.offsetTotal_of_offsetScalar_eq_some`: when `offsetScalar (ssBytes ss)` returns
  `some t`, `offsetTotal ssBytes ss` is `t.val` in `ZMod Secp256k1.n`
* `PqStealth.Erc8441.offsetValid_iff`: `offsetValid ssBytes ss` is `true` exactly when
  `offsetScalar (ssBytes ss)` returns a scalar
* `PqStealth.Erc8441.secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding_retry`: the
  active 1024 scheme-3 `_blinding` bound plus `2 * pBad`, with the retrying announcement
-/

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace PqStealth

section Generic

variable {PK SK C K Aux : Type}

/-- Encapsulate, and retry up to `fuel` more times (at most `fuel + 1` attempts) while the shared
secret fails `valid`. The last attempt is returned unconditionally. -/
def retryEncaps (encaps : PK → ProbComp (C × K)) (valid : K → Bool) : Nat → PK → ProbComp (C × K)
  | 0, pk => encaps pk
  | n + 1, pk => do
      let ck ← encaps pk
      if valid ck.2 then pure ck else retryEncaps encaps valid n pk

/-- The KEM whose encapsulation retries on invalid shared secrets. -/
def KEM.withRetry (kem : KEM PK SK C K) (valid : K → Bool) (fuel : Nat) : KEM PK SK C K :=
  { kem with encaps := retryEncaps kem.encaps valid fuel }

/-- The probability that one encapsulation to `pk` yields an invalid shared secret. -/
noncomputable def rejectProb (kem : KEM PK SK C K) (valid : K → Bool) (pk : PK) : ℝ≥0∞ :=
  prEvent ((fun ck : C × K => valid ck.2 = false) <$> kem.encaps pk)

/-- **Inhabitance of the rejection hypothesis.** `pBad = 1` satisfies `0 ≤ pBad` and the per-key
rejection bound for every KEM and validity test. At this value, and at every `pBad ≥ 1/2`, the
retry bound on unlinkability is trivial. -/
theorem rejectBound_one (kem : KEM PK SK C K) (valid : K → Bool) :
    0 ≤ (1 : ℝ) ∧ ∀ pk ∈ pkSupport kem, rejectProb kem valid pk ≤ ENNReal.ofReal 1 :=
  ⟨zero_le_one, fun _ _ => by
    rw [ENNReal.ofReal_one]
    exact prEvent_le_one _⟩

/-- Every output of the retried encapsulation is an output of one plain encapsulation. -/
theorem support_retryEncaps_subset (encaps : PK → ProbComp (C × K)) (valid : K → Bool)
    (fuel : Nat) (pk : PK) : support (retryEncaps encaps valid fuel pk) ⊆ support (encaps pk) := by
  induction fuel with
  | zero => exact Set.Subset.rfl
  | succ n ih =>
    intro ck hck
    simp only [retryEncaps, support_bind, Set.mem_iUnion] at hck
    obtain ⟨ck', hck', h⟩ := hck
    cases hv : valid ck'.2
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
      exact ih h
    · simp only [hv, ↓reduceIte, support_pure, Set.mem_singleton_iff] at h
      exact h ▸ hck'

/-- Support-level correctness transfers to the retrying KEM unchanged. -/
theorem KEM.withRetry_correctOnSupport (kem : KEM PK SK C K) (valid : K → Bool) (fuel : Nat)
    (h : kem.CorrectOnSupport) : (kem.withRetry valid fuel).CorrectOnSupport :=
  fun pk sk hks c k hck =>
    h pk sk hks c k (support_retryEncaps_subset kem.encaps valid fuel pk hck)

/-- Bool distinguishing advantage is at most total variation distance. -/
theorem boolDistAdvantage_le_measureTVDist (P Q : ProbComp Bool) :
    P.boolDistAdvantage Q ≤ measureTVDist P Q := by
  unfold PFunctor.FreeM.boolDistAdvantage
  rw [Measure.toReal_boolDist]
  have h := abs_prEvent_toReal_sub_le_measureTVDist P Q (fun x => x = true)
    (measurableSet_singleton true).mem
  rw [prEvent_eq_evalDist_singleton P true, prEvent_eq_evalDist_singleton Q true] at h
  exact h

/-- One retried encapsulation is within the rejection probability of one plain encapsulation. -/
theorem measureETVDist_retryEncaps_le [MeasurableSpace (C × K)] [DiscreteMeasurableSpace (C × K)]
    (encaps : PK → ProbComp (C × K)) (valid : K → Bool) (fuel : Nat) (pk : PK) :
    measureETVDist (retryEncaps encaps valid fuel pk) (encaps pk) ≤
      𝒟[encaps pk] {ck | valid ck.2 = false} := by
  cases fuel with
  | zero => simp only [retryEncaps, measureETVDist_self, zero_le]
  | succ n =>
    have h := measureETVDist_bind_bind_le_of_bad (encaps pk)
      (fun ck => if valid ck.2 then pure ck else retryEncaps encaps valid n pk)
      (fun ck => pure ck) Measurable.of_discrete Measurable.of_discrete
      (bad := {ck | valid ck.2 = false}) MeasurableSet.of_discrete 0 (by
        refine Filter.Eventually.of_forall fun ck hck => ?_
        have hv : valid ck.2 = true := by
          simpa only [Set.mem_ofPred_eq, Bool.not_eq_false] using hck
        simp only [hv, ite_true, measureETVDist_self, le_refl])
    simpa only [retryEncaps, bind_pure, zero_mul, add_zero] using h

/-- After any prefix that yields an honest key, replacing one plain encapsulation by a retried
one, followed by any common continuation, moves the output distribution by at most `pBad`. -/
theorem measureETVDist_bind_retryEncaps_le {X β : Type} [MeasurableSpace β]
    (kem : KEM PK SK C K) (valid : K → Bool) (fuel : Nat) (pre : ProbComp X) (pkOf : X → PK)
    (hpre : ∀ x ∈ support pre, pkOf x ∈ pkSupport kem) (cont : X → C × K → ProbComp β)
    (pBad : ℝ≥0∞) (hbad : ∀ pk ∈ pkSupport kem, rejectProb kem valid pk ≤ pBad) :
    measureETVDist (pre >>= fun x => retryEncaps kem.encaps valid fuel (pkOf x) >>= cont x)
      (pre >>= fun x => kem.encaps (pkOf x) >>= cont x) ≤ pBad := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace (C × K) := ⊤
  refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete
    Measurable.of_discrete (fun _ => pBad) ?_).trans ?_
  · refine evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun x hx => ?_
    refine (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans ?_
    refine (measureETVDist_retryEncaps_le kem.encaps valid fuel _).trans ?_
    refine le_trans (le_of_eq ?_) (hbad _ (hpre x hx))
    exact (prEvent_eq_evalDist_of_discrete (kem.encaps _)
      (fun ck : C × K => valid ck.2 = false)).symm
  · simp only [lintegral_const, measure_univ, mul_one, le_refl]

/-- **δ-correctness of the retrying KEM.** If the plain KEM is `δ`-correct and every honest key
rejects with probability at most `pBad`, the retrying KEM is `(δ + pBad)`-correct, for every
fuel. -/
theorem KEM.withRetry_deltaCorrect [DecidableEq K] (kem : KEM PK SK C K) (valid : K → Bool)
    (fuel : Nat) {δ pBad : ℝ≥0∞} (hkem : kem.DeltaCorrect δ)
    (hbad : ∀ pk ∈ pkSupport kem, rejectProb kem valid pk ≤ pBad) :
    (kem.withRetry valid fuel).DeltaCorrect (δ + pBad) := by
  let _ : MeasurableSpace ((PK × SK) × (C × K) × Option K) := ⊤
  have hE : ∀ k : KEM PK SK C K, Pr{let x ← k.correctnessExperiment}[x = false] =
      Pr{let a ← k.run}[decide (a.2.2 = some a.2.1.2) = false] := fun k => by
    simp only [KEM.correctExp_eq (kem := k), bind_pure_comp, prEvent_norm]
  unfold KEM.DeltaCorrect at hkem ⊢
  rw [hE kem] at hkem
  rw [hE]
  refine (prEvent_le_prEvent_add_measureETVDist _ kem.run _ Measurable.of_discrete).trans
    (add_le_add hkem ?_)
  exact measureETVDist_bind_retryEncaps_le kem valid fuel kem.keygen Prod.fst
    (fun ks hks => ⟨ks.2, hks⟩)
    (fun ks ck => kem.decaps ks.2 ck.1 >>= fun k? => pure (ks, ck, k?)) pBad hbad

variable [DecidableEq Aux]

/-- **False positives of the retrying scheme.** The non-recipient's scan fires on a retried
announcement with probability at most the plain scheme's false-positive rate plus `pBad`. -/
theorem falsePositiveRate_ofKEMFull_withRetry_le (kem : KEM PK SK C K) (auxGen : K → PK → Aux)
    (valid : K → Bool) (fuel : Nat) (pBad : ℝ) (hp0 : 0 ≤ pBad)
    (hbad : ∀ pk ∈ pkSupport kem, rejectProb kem valid pk ≤ ENNReal.ofReal pBad) :
    (StealthScheme.ofKEMFull (kem.withRetry valid fuel) auxGen).falsePositiveRate ≤
      (StealthScheme.ofKEMFull kem auxGen).falsePositiveRate + pBad := by
  let pre : ProbComp ((PK × SK) × (PK × SK)) := do
    let a ← kem.keygen
    let b ← kem.keygen
    pure (a, b)
  let cont : (PK × SK) × (PK × SK) → C × K → ProbComp Bool := fun x ck => do
    let k? ← kem.decaps x.1.2 ck.1
    pure (k?.elim false fun k => decide (auxGen ck.2 x.2.1 = auxGen k x.1.1))
  have hR : (StealthScheme.ofKEMFull (kem.withRetry valid fuel) auxGen).FalsePositiveExp =
      (pre >>= fun x => retryEncaps kem.encaps valid fuel x.2.1 >>= cont x) := by
    simp only [StealthScheme.FalsePositiveExp, StealthScheme.ofKEMFull, KEM.withRetry, pre, cont,
      bind_assoc, pure_bind]
  have hP : (StealthScheme.ofKEMFull kem auxGen).FalsePositiveExp =
      (pre >>= fun x => kem.encaps x.2.1 >>= cont x) := by
    simp only [StealthScheme.FalsePositiveExp, StealthScheme.ofKEMFull, pre, cont, bind_assoc,
      pure_bind]
  have hpre : ∀ x ∈ support pre, x.2.1 ∈ pkSupport kem := by
    intro x hx
    simp only [pre, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
    obtain ⟨a, _, b, hb, rfl⟩ := hx
    exact ⟨b.2, hb⟩
  have hTV := measureETVDist_bind_retryEncaps_le kem valid fuel pre (fun x => x.2.1) hpre cont
    _ hbad
  rw [← hR, ← hP] at hTV
  have hpr := (prEvent_le_prEvent_add_measureETVDist
    (StealthScheme.ofKEMFull (kem.withRetry valid fuel) auxGen).FalsePositiveExp
    (StealthScheme.ofKEMFull kem auxGen).FalsePositiveExp (fun x => x = true)
    Measurable.of_discrete).trans (add_le_add le_rfl hTV)
  unfold StealthScheme.falsePositiveRate
  calc _ ≤ (Pr{let x ← (StealthScheme.ofKEMFull kem auxGen).FalsePositiveExp}[x = true] +
          ENNReal.ofReal pBad).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨prEvent_ne_top _, ENNReal.ofReal_ne_top⟩) hpr
    _ = _ := by rw [ENNReal.toReal_add (prEvent_ne_top _) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hp0]

/-- One branch of the unlinkability game under the retry KEM is within `pBad` of the same
branch under the plain KEM, when every honest key rejects with probability at most `pBad`. -/
theorem measureETVDist_unlinkBranch_withRetry_le (kem : KEM PK SK C K) (auxGen : K → PK → Aux)
    (valid : K → Bool) (fuel : Nat) (adv : StealthScheme.UnlinkAdv PK (C × Aux))
    (pBad : ℝ≥0∞) (hbad : ∀ pk ∈ pkSupport kem, rejectProb kem valid pk ≤ pBad) (b : Bool) :
    measureETVDist
      ((StealthScheme.ofKEMFull (kem.withRetry valid fuel) auxGen).unlinkSetup >>=
        (StealthScheme.ofKEMFull (kem.withRetry valid fuel) auxGen).unlinkBranch adv b)
      ((StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
        (StealthScheme.ofKEMFull kem auxGen).unlinkBranch adv b) ≤ pBad := by
  let _ : MeasurableSpace (PK × PK) := ⊤
  let _ : MeasurableSpace (C × K) := ⊤
  let _ : MeasurableSpace (C × Aux) := ⊤
  have hset : (StealthScheme.ofKEMFull (kem.withRetry valid fuel) auxGen).unlinkSetup =
      (StealthScheme.ofKEMFull kem auxGen).unlinkSetup := by
    rw [unlinkSetup_ofKEMFull, unlinkSetup_ofKEMFull]
    rfl
  rw [hset]
  refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete
    Measurable.of_discrete (fun _ => pBad) ?_).trans ?_
  · refine evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun a ha => ?_
    rw [unlinkSetup_ofKEMFull] at ha
    obtain ⟨h1, h2⟩ := mem_pkSupport_of_mem_anonSetup kem ha
    have hpk : (if b then a.2 else a.1) ∈ pkSupport kem := by
      cases b
      · exact h1
      · exact h2
    have hrej := hbad _ hpk
    simp only [StealthScheme.unlinkBranch, StealthScheme.ofKEMFull, KEM.withRetry, bind_assoc,
      pure_bind]
    refine (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans ?_
    refine (measureETVDist_retryEncaps_le kem.encaps valid fuel _).trans ?_
    refine le_trans (le_of_eq ?_) hrej
    exact (prEvent_eq_evalDist_of_discrete (kem.encaps _)
      (fun ck : C × K => valid ck.2 = false)).symm
  · simp only [lintegral_const, measure_univ, mul_one, le_refl]

/-- **Retry costs at most `2 · pBad`.** If every honest key rejects a fresh shared secret with
probability at most `pBad`, the scheme that retries (any fuel) has unlinkability advantage at most
that of the plain scheme plus `2 · pBad`. The bound is trivial for `pBad ≥ 1/2`. -/
theorem unlinkAdvantage_withRetry_le (kem : KEM PK SK C K) (auxGen : K → PK → Aux)
    (valid : K → Bool) (fuel : Nat) (adv : StealthScheme.UnlinkAdv PK (C × Aux))
    (pBad : ℝ) (hp0 : 0 ≤ pBad)
    (hbad : ∀ pk ∈ pkSupport kem, rejectProb kem valid pk ≤ ENNReal.ofReal pBad) :
    (StealthScheme.ofKEMFull (kem.withRetry valid fuel) auxGen).unlinkAdvantage adv ≤
      (StealthScheme.ofKEMFull kem auxGen).unlinkAdvantage adv + 2 * pBad := by
  have hb : ∀ b, ((StealthScheme.ofKEMFull (kem.withRetry valid fuel) auxGen).unlinkSetup >>=
        (StealthScheme.ofKEMFull (kem.withRetry valid fuel) auxGen).unlinkBranch adv b
      ).boolDistAdvantage
      ((StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
        (StealthScheme.ofKEMFull kem auxGen).unlinkBranch adv b) ≤ pBad := by
    intro b
    refine (boolDistAdvantage_le_measureTVDist _ _).trans ?_
    rw [measureTVDist_eq_toReal_measureETVDist]
    calc _ ≤ (ENNReal.ofReal pBad).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top
            (measureETVDist_unlinkBranch_withRetry_le kem auxGen valid fuel adv _ hbad b)
      _ = pBad := ENNReal.toReal_ofReal hp0
  rw [StealthScheme.unlinkAdvantage_eq_branchDistAdvantage,
    StealthScheme.unlinkAdvantage_eq_branchDistAdvantage]
  have ht := hb true
  have hf := hb false
  have tri := ProbComp.boolDistAdvantage_triangle
  have c1 := tri ((StealthScheme.ofKEMFull (kem.withRetry valid fuel) auxGen).unlinkSetup >>=
        (StealthScheme.ofKEMFull (kem.withRetry valid fuel) auxGen).unlinkBranch adv true)
      ((StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
        (StealthScheme.ofKEMFull kem auxGen).unlinkBranch adv true)
      ((StealthScheme.ofKEMFull (kem.withRetry valid fuel) auxGen).unlinkSetup >>=
        (StealthScheme.ofKEMFull (kem.withRetry valid fuel) auxGen).unlinkBranch adv false)
  have c2 := tri ((StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
        (StealthScheme.ofKEMFull kem auxGen).unlinkBranch adv true)
      ((StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
        (StealthScheme.ofKEMFull kem auxGen).unlinkBranch adv false)
      ((StealthScheme.ofKEMFull (kem.withRetry valid fuel) auxGen).unlinkSetup >>=
        (StealthScheme.ofKEMFull (kem.withRetry valid fuel) auxGen).unlinkBranch adv false)
  rw [ProbComp.boolDistAdvantage_comm
    ((StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
        (StealthScheme.ofKEMFull kem auxGen).unlinkBranch adv false)] at c2
  linarith

end Generic

end PqStealth

namespace PqStealth

namespace Erc8441

open MLKEM MLKEM.Concrete

/-- A shared secret is usable when the ERC's offset derivation succeeds: the hash is in
`(0, n)`. `ssBytes` is the byte encoding of the shared secret. -/
def offsetValid {K : Type} (ssBytes : K → ByteArray) (ss : K) : Bool :=
  (offsetScalar (ssBytes ss)).isSome

/-- The offset as a total scalar: the ERC's offset when it is valid, and `0` otherwise. The value
on invalid secrets is used only when every attempt fails, giving the spending key's own address,
an output the ERC never publishes and an ERC scanner skips (§2.7); the model's scanner accepts it.
The retry bound absorbs that event. -/
def offsetTotal {K : Type} (ssBytes : K → ByteArray) (ss : K) : ZMod Secp256k1.n :=
  match offsetScalar (ssBytes ss) with
  | some t => (t.val : ZMod Secp256k1.n)
  | none => 0

/-- When `offsetScalar (ssBytes ss)` returns `some t`, `offsetTotal ssBytes ss` is `t.val` in
`ZMod Secp256k1.n`. -/
theorem offsetTotal_of_offsetScalar_eq_some {K : Type} (ssBytes : K → ByteArray) {ss : K}
    {t : Scalar} (h : offsetScalar (ssBytes ss) = some t) :
    offsetTotal ssBytes ss = (t.val : ZMod Secp256k1.n) := by
  simp only [offsetTotal, h]

/-- `offsetValid ssBytes ss` is `true` exactly when `offsetScalar (ssBytes ss)` returns a
scalar. -/
theorem offsetValid_iff {K : Type} (ssBytes : K → ByteArray) (ss : K) :
    offsetValid ssBytes ss = true ↔ ∃ t, offsetScalar (ssBytes ss) = some t := by
  simp only [offsetValid, Option.isSome_iff_exists]

/-- **The active 1024 scheme-3 bound with the ERC's retrying announcement.** The announcement
retries (at most `fuel + 1` attempts) until the offset derivation succeeds. The offset is derived
from the 32-byte hybrid shared secret `ss` as ERC-8441 §1 hashes it (`vecToByteArray`). The
bound is the `_blinding` capstone plus `2 * pBad`, where `pBad` bounds the probability that one
encapsulation yields an invalid offset. `pBad` is a hypothesis (`hbad`), not an estimate:
`rejectBound_one` inhabits it at `pBad = 1`, every `pBad ≥ 1/2` makes the bound trivial, and a
small value would need a model of SHA-256 that the repository lacks. The sender is the
fuel-truncated `KEM.withRetry`, not the ERC's unbounded rejection sampler. -/
theorem secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding_retry
    {K Address ViewTag : Type}
    [DecidableEq ViewTag] [DecidableEq Address]
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
    (hn : Nat.Prime Secp256k1.n) (f : Secp256k1Point → K)
    (pk : CombinerPackers Secp256k1Point
      (MLKEM.EncapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
      Secp256k1Point (MLKEM.Ciphertext MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
      K 1568 1568)
    (ds : ByteArray)
    (spendingPubGen : ProbComp Secp256k1Point)
    (hspend : HonestSpendingKeys hp hord spendingPubGen)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret :
      MLKEM.DecapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding →
        MLKEM.EncapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
    (viewTag : MLKEM.SharedSecret → ViewTag)
    (addrOf : Secp256k1Point → Address)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress Secp256k1Point Secp256k1Point
        (MLKEM.EncapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding))
      (Scheme3Announcement Secp256k1Point
        (MLKEM.Ciphertext MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
        ViewTag Address))
    (epsilonPrim epsilonKeyIdeal : ℝ) (fuel : Nat) (pBad : ℝ) (hp0 : 0 ≤ pBad)
    (hPrim : ∀ b, primitiveIdealization MLKEM.Concrete.concreteNTTRingOps
      MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives
      (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
        (scheme3AdvReduce spendingPubGen
          (adv.cipherOf (scheme3Aux viewTag
            (secp256k1StealthAddress hp hord addrOf (offsetTotal vecToByteArray)))))) b ≤
        epsilonPrim)
    (hKeyIdeal : ∀ b, keyIdealization MLKEM.Concrete.concreteNTTRingOps
      MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives
      (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
        (scheme3AdvReduce spendingPubGen
          (adv.cipherOf (scheme3Aux viewTag
            (secp256k1StealthAddress hp hord addrOf (offsetTotal vecToByteArray))))))
      PqStealth.mlkem1024CompressedUniformCiphertext b ≤ epsilonKeyIdeal)
    (hbad : ∀ q ∈ pkSupport (scheme3HybridKEM spendingPubGen
        (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
          viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds))),
      rejectProb (scheme3HybridKEM spendingPubGen
        (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
          viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
        (offsetValid vecToByteArray) q ≤ ENNReal.ofReal pBad) :
    (StealthScheme.scheme3
      ((scheme3HybridKEM spendingPubGen
        (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
          viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds))).withRetry
        (offsetValid vecToByteArray) fuel)
      viewTag (secp256k1StealthAddress hp hord addrOf (offsetTotal vecToByteArray))
      ).unlinkAdvantage adv ≤
      sharedSecretHiding
        (scheme3HybridKEM spendingPubGen
          (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
            viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
        (scheme3Aux viewTag
          (secp256k1StealthAddress hp hord addrOf (offsetTotal vecToByteArray))) adv true
      + (blindingAdvantage
          (scheme3HybridKEM spendingPubGen
            (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
              viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
          (secp256k1BlindedAux hp hord addrOf) viewTag (offsetTotal vecToByteArray) adv true
        + blindingAdvantage
          (scheme3HybridKEM spendingPubGen
            (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
              viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
          (secp256k1BlindedAux hp hord addrOf) viewTag (offsetTotal vecToByteArray) adv false)
      + (KEM.mlkem1024SprBound
          (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
            (scheme3AdvReduce spendingPubGen
              (adv.cipherOf (scheme3Aux viewTag
                (secp256k1StealthAddress hp hord addrOf (offsetTotal vecToByteArray))))))
          true epsilonPrim epsilonKeyIdeal
        + KEM.mlkem1024SprBound
          (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
            (scheme3AdvReduce spendingPubGen
              (adv.cipherOf (scheme3Aux viewTag
                (secp256k1StealthAddress hp hord addrOf (offsetTotal vecToByteArray))))))
          false epsilonPrim epsilonKeyIdeal)
      + sharedSecretHiding
        (scheme3HybridKEM spendingPubGen
          (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
            viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
        (scheme3Aux viewTag
          (secp256k1StealthAddress hp hord addrOf (offsetTotal vecToByteArray))) adv false
      + 2 * pBad := by
  have hretry := unlinkAdvantage_withRetry_le
    (scheme3HybridKEM spendingPubGen
      (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
        viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
    (scheme3Aux viewTag (secp256k1StealthAddress hp hord addrOf (offsetTotal vecToByteArray)))
    (offsetValid vecToByteArray) fuel adv pBad hp0 hbad
  have hcap := secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding hp hord hn f pk ds
    spendingPubGen hspend viewingPublicOfSecret encapsulationPublicOfSecret viewTag addrOf
    (offsetTotal vecToByteArray) adv epsilonPrim epsilonKeyIdeal hPrim hKeyIdeal
  exact hretry.trans (add_le_add_left hcap _)

end Erc8441

end PqStealth
