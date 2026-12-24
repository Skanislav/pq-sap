import PqStealth.Erc8441.OffsetSampler
import PqStealth.Scheme.DetectionSoundness

/-!
# The ERC-8441 scanner

The model scanner `StealthScheme.ofKEMFull` accepts an announcement when decapsulation succeeds
and the recomputed auxiliary data (view tag and address) matches. The ERC-8441 scan procedure
(§2.5; the skips are tabulated in §2.7) additionally skips every announcement whose offset
derivation fails, before comparing the address. The model scanner instead recomputes the address
with the total offset `offsetTotal`, which is `0` on an invalid secret, and accepts the fuel
sender's last-attempt fallback (`OffsetRetry`).

`StealthScheme.ofKEMFullValid kem auxGen valid` is the KEM-built scheme with the ERC scanner: it
accepts iff decapsulation succeeds, the decapsulated secret is `valid`, and the auxiliary data
matches. `StealthScheme.scheme3Erc` is its scheme-3 instance, still generic in the KEM, `valid`,
the view tag and the address. `Erc8441.erc8441Scheme3Erc` fixes them to the ERC-8441 byte
functions (`erc8441Hybrid1024` with the fuel sender, `erc8441ViewTag`, `erc8441StealthAddress`,
`valid := offsetValid vecToByteArray`). Key generation and announcing are the model's.

* `scan_ofKEMFullValid_le`: on every announcement the ERC scanner accepts with probability at most
  the model scanner's (acceptance implies model acceptance on every decapsulation result).
* `falsePositiveRate_ofKEMFullValid_le`: hence its false-positive rate is at most the model's, so
  every model false-positive bound (`scheme3_falsePositiveRate_le`,
  `falsePositiveRate_ofKEMFull_withRetry_le`) carries over. The sender in these statements is the
  encapsulation of the KEM passed in (plain, or `KEM.withRetry` for the fuel sender); no
  false-positive statement is made for the sampler measure `ercEncapsMeasure`.
* `unlinkAdvantage_ofKEMFullValid_eq`: unlinkability does not read `scan`, so it is unchanged.
* `completeWithin_ofKEMFullValid_withRetry`: with the fuel sender, a `δ`-correct KEM gives
  `(δ + pBad)`-completeness. The fallback announcement, which the model scanner accepted, is now
  a miss; it is charged to `pBad`.
* `ercCorrectMeasure_false_le`: with the ERC sampler `ercEncapsMeasure` as sender (a measure,
  so `CompleteWithin` does not apply), the miss probability is at most `δ + pBad`. Whether `δ`
  alone would do is not settled here: informally, conditioning on a valid secret can concentrate
  the decapsulation failures, and `δ` bounds them only on average over all secrets. No
  declaration states that `δ` fails.

`valid : K → Bool` reads the shared secret only. The reference scanner also skips an
announcement whose stealth point `P + offset(ss) · G` is the identity; that test reads the
spending key as well, so `valid` cannot express it and it is not modelled.

## Main statements

* `PqStealth.deltaCorrect_rejectBound_inhabited`: the completeness hypotheses hold jointly at
  `δ = pBad = 1`, where the conclusions are trivial.
* `PqStealth.scheme3Erc_completeWithin_withRetry`: δ-completeness of ERC scheme 3 with the fuel
  sender: `δ + pBad`.
* `PqStealth.Erc8441.falsePositiveRate_erc8441Scheme3Erc_le`: the ERC-8441 scanner's false
  positives are at most the model scanner's on the same scheme.
* `PqStealth.Erc8441.erc8441Scheme3Erc_completeWithin`: δ-completeness of the ERC-8441 scanner
  with the fuel sender: `δ + pBad`, for every fuel.
-/

open OracleComp OracleSpec MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PqStealth

section Generic

variable {PK SK C K Aux : Type} [DecidableEq Aux]

/-- The ERC scanner's verdict on one decapsulation result `k?`, for a recipient with public key
`pk` and an announcement carrying auxiliary data `aux`: decapsulation succeeded, the secret is
`valid`, and the auxiliary data matches. -/
def ercVerdict (auxGen : K → PK → Aux) (valid : K → Bool) (pk : PK) (aux : Aux)
    (k? : Option K) : Bool :=
  k?.elim false fun k => valid k && decide (aux = auxGen k pk)

/-- The model scanner's verdict on one decapsulation result accepts whenever the ERC scanner's
does. -/
theorem ercVerdict_imp (auxGen : K → PK → Aux) (valid : K → Bool) (pk : PK) (aux : Aux)
    (k? : Option K) (h : ercVerdict auxGen valid pk aux k? = true) :
    (k?.elim false fun k => decide (aux = auxGen k pk)) = true := by
  cases k? with
  | none => simp only [ercVerdict, Option.elim_none, Bool.false_eq_true] at h
  | some k =>
    simp only [ercVerdict, Option.elim_some, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact h.2

/-- The KEM-built scheme with the ERC-8441 scanner (§2.5): accept iff decapsulation succeeds, the
decapsulated secret is `valid`, and the recomputed auxiliary data matches. Key generation and
announcing are those of `StealthScheme.ofKEMFull`. -/
def StealthScheme.ofKEMFullValid (kem : KEM PK SK C K) (auxGen : K → PK → Aux)
    (valid : K → Bool) : StealthScheme PK (SK × PK) (C × Aux) where
  keygen := (StealthScheme.ofKEMFull kem auxGen).keygen
  announce := (StealthScheme.ofKEMFull kem auxGen).announce
  scan sk ca := do
    let k? ← kem.decaps sk.1 ca.1
    pure (ercVerdict auxGen valid sk.2 ca.2 k?)

/-- **ERC acceptance implies model acceptance.** On every announcement and private state, the ERC
scanner accepts with probability at most the model scanner's. -/
theorem scan_ofKEMFullValid_le (kem : KEM PK SK C K) (auxGen : K → PK → Aux) (valid : K → Bool)
    (sk : SK × PK) (ca : C × Aux) :
    Pr{let x ← (StealthScheme.ofKEMFullValid kem auxGen valid).scan sk ca}[x = true] ≤
      Pr{let x ← (StealthScheme.ofKEMFull kem auxGen).scan sk ca}[x = true] := by
  simp only [StealthScheme.ofKEMFullValid, StealthScheme.ofKEMFull, bind_pure_comp]
  rw [prEvent_map, prEvent_map]
  exact prEvent_mono _ _ _ fun k? hk => ercVerdict_imp auxGen valid sk.2 ca.2 k? hk

/-- **False positives of the ERC scanner.** A non-recipient's ERC scan fires at most as often as
the model scan. -/
theorem falsePositiveRate_ofKEMFullValid_le (kem : KEM PK SK C K) (auxGen : K → PK → Aux)
    (valid : K → Bool) :
    (StealthScheme.ofKEMFullValid kem auxGen valid).falsePositiveRate ≤
      (StealthScheme.ofKEMFull kem auxGen).falsePositiveRate := by
  let G : ProbComp ((SK × PK) × (C × Aux) × Option K) := do
    let a ← kem.keygen
    let b ← kem.keygen
    let ck ← kem.encaps b.1
    let k? ← kem.decaps a.2 ck.1
    pure ((a.2, a.1), (ck.1, auxGen ck.2 b.1), k?)
  have hE : (StealthScheme.ofKEMFullValid kem auxGen valid).FalsePositiveExp =
      (fun t => ercVerdict auxGen valid t.1.2 t.2.1.2 t.2.2) <$> G := by
    simp only [StealthScheme.FalsePositiveExp, StealthScheme.ofKEMFullValid,
      StealthScheme.ofKEMFull, G, bind_assoc, pure_bind, map_bind, map_pure]
  have hM : (StealthScheme.ofKEMFull kem auxGen).FalsePositiveExp =
      (fun t => t.2.2.elim false fun k => decide (t.2.1.2 = auxGen k t.1.2)) <$> G := by
    simp only [StealthScheme.FalsePositiveExp, StealthScheme.ofKEMFull, G, bind_assoc, pure_bind,
      map_bind, map_pure]
  unfold StealthScheme.falsePositiveRate
  rw [hE, hM, prEvent_map, prEvent_map]
  exact ENNReal.toReal_mono (prEvent_ne_top _) (prEvent_mono _ _ _ fun t ht =>
    ercVerdict_imp auxGen valid t.1.2 t.2.1.2 t.2.2 ht)

/-- **Unlinkability is the model's.** The unlinkability game never scans. -/
theorem unlinkAdvantage_ofKEMFullValid_eq (kem : KEM PK SK C K) (auxGen : K → PK → Aux)
    (valid : K → Bool) (adv : StealthScheme.UnlinkAdv PK (C × Aux)) :
    (StealthScheme.ofKEMFullValid kem auxGen valid).unlinkAdvantage adv =
      (StealthScheme.ofKEMFull kem auxGen).unlinkAdvantage adv :=
  rfl

/-- A retried encapsulation followed by `cont` is within the rejection probability of one plain
encapsulation followed by `cont'`, when the two continuations agree on valid outputs. -/
theorem measureETVDist_retryEncaps_bind_le_of_agree {β : Type} [MeasurableSpace β]
    (encaps : PK → ProbComp (C × K)) (valid : K → Bool) (fuel : Nat) (pk : PK)
    (cont cont' : C × K → ProbComp β) (hagree : ∀ ck, valid ck.2 = true → cont ck = cont' ck) :
    letI : MeasurableSpace (C × K) := ⊤
    measureETVDist (retryEncaps encaps valid fuel pk >>= cont) (encaps pk >>= cont') ≤
      𝒟[encaps pk] {ck | valid ck.2 = false} := by
  let _ : MeasurableSpace (C × K) := ⊤
  have key : ∀ f : C × K → ProbComp β, (∀ ck, valid ck.2 = true → f ck = cont' ck) →
      measureETVDist (encaps pk >>= f) (encaps pk >>= cont') ≤
        𝒟[encaps pk] {ck | valid ck.2 = false} := by
    intro f hf
    have h := measureETVDist_bind_bind_le_of_bad (encaps pk) f cont' Measurable.of_discrete
      Measurable.of_discrete (bad := {ck | valid ck.2 = false}) MeasurableSet.of_discrete 0 (by
        refine Filter.Eventually.of_forall fun ck hck => ?_
        have hv : valid ck.2 = true := by
          simpa only [Set.mem_ofPred_eq, Bool.not_eq_false] using hck
        simp only [hf ck hv, measureETVDist_self, le_refl])
    simpa only [zero_mul, add_zero] using h
  cases fuel with
  | zero => exact key cont hagree
  | succ n =>
    have e : retryEncaps encaps valid (n + 1) pk >>= cont = encaps pk >>= fun ck =>
        (if valid ck.2 then pure ck else retryEncaps encaps valid n pk) >>= cont := by
      simp only [retryEncaps, bind_assoc]
    rw [e]
    refine key _ fun ck hv => ?_
    simp only [hv, ↓reduceIte, pure_bind]
    exact hagree ck hv

/-- The model correctness failure, as the integral over key pairs and encapsulations of the
probability that one decapsulation misses. -/
theorem prEvent_run_fail_eq_lintegral [DecidableEq K] (kem : KEM PK SK C K) :
    letI : MeasurableSpace (PK × SK) := ⊤
    letI : MeasurableSpace (C × K) := ⊤
    Pr{let a ← kem.run}[decide (a.2.2 = some a.2.1.2) = false] =
      ∫⁻ ks, ∫⁻ ck, Pr{let k? ← kem.decaps ks.2 ck.1}[decide (k? = some ck.2) = false]
        ∂𝒟[kem.encaps ks.1] ∂𝒟[kem.keygen] := by
  let _ : MeasurableSpace (PK × SK) := ⊤
  let _ : MeasurableSpace (C × K) := ⊤
  rw [KEM.run, prEvent_bind_eq_lintegral_of_discrete]
  refine lintegral_congr fun ks => ?_
  rw [prEvent_bind_eq_lintegral_of_discrete]
  refine lintegral_congr fun ck => ?_
  rw [bind_pure_comp, prEvent_map]

/-- The model correctness failure is the KEM's correctness failure. -/
theorem prEvent_run_fail_eq_correctness [DecidableEq K] (kem : KEM PK SK C K) :
    Pr{let a ← kem.run}[decide (a.2.2 = some a.2.1.2) = false] =
      Pr{let x ← KEMScheme.correctnessExperiment kem}[x = false] := by
  simp only [KEM.correctExp_eq (kem := kem), bind_pure_comp, prEvent_norm]

/-- **The hypotheses of the completeness statements are jointly satisfiable**
(`completeWithin_ofKEMFullValid_withRetry`, `ercCorrectMeasure_false_le`): `δ = 1` and `pBad = 1`
work for every KEM and validity test. At these values the conclusions are trivial; no small
value of either is proved. -/
theorem deltaCorrect_rejectBound_inhabited [DecidableEq K] (kem : KEM PK SK C K)
    (valid : K → Bool) :
    kem.DeltaCorrect 1 ∧ ∀ pk ∈ pkSupport kem, rejectProb kem valid pk ≤ 1 :=
  ⟨kem.deltaCorrect_one, fun _ _ => prEvent_le_one _⟩

/-- **δ-completeness of the ERC scanner with the fuel sender.** If the KEM is `δ`-correct and
every honest key rejects with probability at most `pBad`, the ERC scanner misses an honest
announcement from the retrying sender with probability at most `δ + pBad`, for every fuel. The
miss on the all-attempts-invalid fallback is inside the `pBad` term. -/
theorem completeWithin_ofKEMFullValid_withRetry [DecidableEq K] (kem : KEM PK SK C K)
    (auxGen : K → PK → Aux) (valid : K → Bool) (fuel : Nat) {δ pBad : ℝ≥0∞}
    (hkem : kem.DeltaCorrect δ) (hbad : ∀ pk ∈ pkSupport kem, rejectProb kem valid pk ≤ pBad) :
    (StealthScheme.ofKEMFullValid (kem.withRetry valid fuel) auxGen valid).CompleteWithin
      (δ + pBad) := by
  let _ : MeasurableSpace (PK × SK) := ⊤
  let _ : MeasurableSpace (C × K) := ⊤
  let cont : PK × SK → C × K → ProbComp Bool := fun ks ck => do
    let k? ← kem.decaps ks.2 ck.1
    pure (ercVerdict auxGen valid ks.1 (auxGen ck.2 ks.1) k?)
  let cont' : PK × SK → C × K → ProbComp Bool := fun ks ck => do
    let k? ← kem.decaps ks.2 ck.1
    pure (if valid ck.2 then ercVerdict auxGen valid ks.1 (auxGen ck.2 ks.1) k? else true)
  have hR : (StealthScheme.ofKEMFullValid (kem.withRetry valid fuel) auxGen valid).CorrectExp =
      kem.keygen >>= fun ks => retryEncaps kem.encaps valid fuel ks.1 >>= cont ks := by
    simp only [StealthScheme.CorrectExp, StealthScheme.ofKEMFullValid, StealthScheme.ofKEMFull,
      KEM.withRetry, cont, bind_assoc, pure_bind]
  have hP : (kem.keygen >>= fun ks => kem.encaps ks.1 >>= cont' ks) =
      (fun a => if valid a.2.1.2 then ercVerdict auxGen valid a.1.1 (auxGen a.2.1.2 a.1.1) a.2.2
        else true) <$> kem.run := by
    simp only [KEM.run, cont', map_bind, map_pure]
  have hTV : measureETVDist (kem.keygen >>= fun ks => retryEncaps kem.encaps valid fuel ks.1 >>=
      cont ks) (kem.keygen >>= fun ks => kem.encaps ks.1 >>= cont' ks) ≤ pBad := by
    refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete
      Measurable.of_discrete (fun _ => pBad) ?_).trans ?_
    · refine evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun ks hks => ?_
      refine (measureETVDist_retryEncaps_bind_le_of_agree kem.encaps valid fuel ks.1 (cont ks)
        (cont' ks) fun ck hv => ?_).trans ?_
      · simp only [cont, cont', hv, ↓reduceIte]
      · exact (rejectProb_eq_evalDist kem valid ks.1).symm.trans_le (hbad ks.1 ⟨ks.2, hks⟩)
    · simp only [lintegral_const, measure_univ, mul_one, le_refl]
  have hfail : Pr{let x ← kem.keygen >>= fun ks => kem.encaps ks.1 >>= cont' ks}[x = false] ≤ δ := by
    rw [hP, prEvent_map]
    refine le_trans (prEvent_mono _ _ _ fun a ha => ?_)
      ((prEvent_run_fail_eq_correctness kem).trans_le hkem)
    cases hv : valid a.2.1.2
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false] at ha
    · simp only [hv, ↓reduceIte] at ha
      cases hd : decide (a.2.2 = some a.2.1.2)
      · rfl
      · rw [decide_eq_true_eq] at hd
        simp only [ercVerdict, hd, Option.elim_some, hv, Bool.true_and, decide_true,
          Bool.true_eq_false] at ha
  unfold StealthScheme.CompleteWithin
  rw [hR]
  exact (prEvent_le_prEvent_add_measureETVDist _ _ (fun x => x = false)
    Measurable.of_discrete).trans (add_le_add hfail hTV)

/-- One honest announcement from the ERC sampler, scanned by its recipient with the ERC scanner,
as a measure on the verdict. -/
noncomputable def ercCorrectMeasure (kem : KEM PK SK C K) (auxGen : K → PK → Aux)
    (valid : K → Bool) : Measure Bool :=
  letI : MeasurableSpace (PK × SK) := ⊤
  letI : MeasurableSpace (C × K) := ⊤
  𝒟[kem.keygen].bind fun ks => (ercEncapsMeasure kem valid ks.1).bind fun ck =>
    𝒟[(StealthScheme.ofKEMFullValid kem auxGen valid).scan (ks.2, ks.1) (ck.1, auxGen ck.2 ks.1)]

/-- **δ-completeness of the ERC scanner with the ERC sampler.** If the KEM is `δ`-correct and
every honest key rejects with probability at most `pBad`, the recipient's ERC scan of an
announcement drawn from the ERC sampler misses with probability at most `δ + pBad`. -/
theorem ercCorrectMeasure_false_le [DecidableEq K] (kem : KEM PK SK C K) (auxGen : K → PK → Aux)
    (valid : K → Bool) {δ pBad : ℝ≥0∞} (hkem : kem.DeltaCorrect δ)
    (hbad : ∀ pk ∈ pkSupport kem, rejectProb kem valid pk ≤ pBad) :
    ercCorrectMeasure kem auxGen valid {false} ≤ δ + pBad := by
  let _ : MeasurableSpace (PK × SK) := ⊤
  let _ : MeasurableSpace (C × K) := ⊤
  let h : PK × SK → C × K → ℝ≥0∞ := fun ks ck =>
    Pr{let k? ← kem.decaps ks.2 ck.1}[decide (k? = some ck.2) = false]
  have hδ : ∫⁻ ks, ∫⁻ ck, h ks ck ∂𝒟[kem.encaps ks.1] ∂𝒟[kem.keygen] ≤ δ := by
    rw [← prEvent_run_fail_eq_lintegral, prEvent_run_fail_eq_correctness]
    exact hkem
  have hscan : ∀ ks ck, valid ck.2 = true →
      𝒟[(StealthScheme.ofKEMFullValid kem auxGen valid).scan (ks.2, ks.1)
        (ck.1, auxGen ck.2 ks.1)] {false} ≤ h ks ck := by
    intro ks ck hv
    rw [← prEvent_eq_evalDist_singleton]
    simp only [StealthScheme.ofKEMFullValid, bind_pure_comp]
    rw [prEvent_map]
    refine prEvent_mono _ _ _ fun k? hk => ?_
    cases hd : decide (k? = some ck.2)
    · rfl
    · rw [decide_eq_true_eq] at hd
      simp only [ercVerdict, hd, Option.elim_some, hv, Bool.true_and, decide_true,
        Bool.true_eq_false] at hk
  have hinner : ∀ ks ∈ support kem.keygen,
      ((ercEncapsMeasure kem valid ks.1).bind fun ck =>
        𝒟[(StealthScheme.ofKEMFullValid kem auxGen valid).scan (ks.2, ks.1)
          (ck.1, auxGen ck.2 ks.1)]) {false} ≤ ∫⁻ ck, h ks ck ∂𝒟[kem.encaps ks.1] + pBad := by
    intro ks hks
    rw [Measure.bind_apply (measurableSet_singleton false) Measurable.of_discrete.aemeasurable]
    refine (lintegral_ercEncapsMeasure_le kem valid ks.1 _ fun _ => prob_le_one).trans
      (add_le_add ?_ (hbad ks.1 ⟨ks.2, hks⟩))
    exact (setLIntegral_mono Measurable.of_discrete fun ck hck => hscan ks ck hck).trans
      (setLIntegral_le_lintegral _ _)
  rw [ercCorrectMeasure, Measure.bind_apply (measurableSet_singleton false)
    Measurable.of_discrete.aemeasurable]
  exact (lintegral_le_lintegral_add_of_ae _ _ (evalDist.ae_of_forall_mem_support _ _
    MeasurableSet.of_discrete hinner)).trans (add_le_add hδ le_rfl)

end Generic

/-! ## Scheme 3 with the ERC scanner -/

section Scheme3

variable {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub
  KemCiphertext HybridSecret ViewTag Address : Type} [DecidableEq ViewTag] [DecidableEq Address]

/-- **ERC-8441 scheme 3 with the ERC scanner** (§2.5): `StealthScheme.scheme3` with a scan that
also skips announcements whose shared secret fails `valid` (the offset check). -/
def StealthScheme.scheme3Erc
    (hybridKem : KEM
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3TrackingKey ViewingSecret DecapsulationKey)
      (Scheme3Ciphertext EphemeralPub KemCiphertext)
      HybridSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address) (valid : HybridSecret → Bool) :
    StealthScheme
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3TrackingKey ViewingSecret DecapsulationKey ×
        Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address) :=
  StealthScheme.ofKEMFullValid hybridKem (scheme3Aux viewTag stealthAddress) valid

variable (hybridKem : KEM
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3TrackingKey ViewingSecret DecapsulationKey)
      (Scheme3Ciphertext EphemeralPub KemCiphertext)
      HybridSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address) (valid : HybridSecret → Bool)

/-- ERC scheme-3 acceptance implies model scheme-3 acceptance. -/
theorem scan_scheme3Erc_le
    (sk : Scheme3TrackingKey ViewingSecret DecapsulationKey ×
      Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
    (ca : Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address) :
    Pr{let x ← (StealthScheme.scheme3Erc hybridKem viewTag stealthAddress valid).scan sk ca}[
        x = true] ≤
      Pr{let x ← (StealthScheme.scheme3 hybridKem viewTag stealthAddress).scan sk ca}[x = true] :=
  scan_ofKEMFullValid_le hybridKem (scheme3Aux viewTag stealthAddress) valid sk ca

/-- **False positives of the ERC scheme-3 scanner** are at most the model scanner's. -/
theorem falsePositiveRate_scheme3Erc_le :
    (StealthScheme.scheme3Erc hybridKem viewTag stealthAddress valid).falsePositiveRate ≤
      (StealthScheme.scheme3 hybridKem viewTag stealthAddress).falsePositiveRate :=
  falsePositiveRate_ofKEMFullValid_le hybridKem (scheme3Aux viewTag stealthAddress) valid

/-- The ERC scheme-3 scanner inherits the named false-positive bound of
`scheme3_falsePositiveRate_le`. -/
theorem falsePositiveRate_scheme3Erc_le_named
    [DecidableEq (Scheme3Ciphertext EphemeralPub KemCiphertext)] [SampleableType HybridSecret]
    (sim : ProbComp (Scheme3Ciphertext EphemeralPub KemCiphertext)) :
    (StealthScheme.scheme3Erc hybridKem viewTag stealthAddress valid).falsePositiveRate ≤
      KEM.SPR_CCA_Advantage hybridKem ProbCompRuntime.probComp sim
          (fpSprReduction hybridKem (scheme3Aux viewTag stealthAddress)) +
        KEM.SSMT_CCA_Advantage hybridKem ProbCompRuntime.probComp sim
          (fpSmtReduction hybridKem (scheme3Aux viewTag stealthAddress)) +
        auxCollisionProb hybridKem (scheme3Aux viewTag stealthAddress) :=
  (falsePositiveRate_scheme3Erc_le hybridKem viewTag stealthAddress valid).trans
    (scheme3_falsePositiveRate_le hybridKem viewTag stealthAddress sim)

/-- **Unlinkability of the ERC scheme-3 scanner** equals the model's: the game never scans. -/
theorem unlinkAdvantage_scheme3Erc_eq
    (adv : StealthScheme.UnlinkAdv (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address)) :
    (StealthScheme.scheme3Erc hybridKem viewTag stealthAddress valid).unlinkAdvantage adv =
      (StealthScheme.scheme3 hybridKem viewTag stealthAddress).unlinkAdvantage adv :=
  rfl

/-- **δ-completeness of ERC scheme 3 with the fuel sender**: `δ + pBad`. -/
theorem scheme3Erc_completeWithin_withRetry [DecidableEq HybridSecret] (fuel : Nat)
    {δ pBad : ℝ≥0∞} (hkem : hybridKem.DeltaCorrect δ)
    (hbad : ∀ pk ∈ pkSupport hybridKem, rejectProb hybridKem valid pk ≤ pBad) :
    (StealthScheme.scheme3Erc (hybridKem.withRetry valid fuel) viewTag stealthAddress
      valid).CompleteWithin (δ + pBad) :=
  completeWithin_ofKEMFullValid_withRetry hybridKem (scheme3Aux viewTag stealthAddress) valid fuel
    hkem hbad

/-- **δ-completeness of ERC scheme 3 with the ERC sampler**: `δ + pBad`. -/
theorem scheme3Erc_ercCorrectMeasure_false_le [DecidableEq HybridSecret] {δ pBad : ℝ≥0∞}
    (hkem : hybridKem.DeltaCorrect δ)
    (hbad : ∀ pk ∈ pkSupport hybridKem, rejectProb hybridKem valid pk ≤ pBad) :
    ercCorrectMeasure hybridKem (scheme3Aux viewTag stealthAddress) valid {false} ≤ δ + pBad :=
  ercCorrectMeasure_false_le hybridKem (scheme3Aux viewTag stealthAddress) valid hkem hbad

end Scheme3

end PqStealth

/-! ## The ERC-8441 instance -/

namespace PqStealth.Erc8441

open MLKEM MLKEM.Concrete

variable (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)
  (spendingPubGen : ProbComp Secp256k1Point)
  (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
  (encapsulationPublicOfSecret :
    DecapsulationKey mlkem1024 mlkem1024Encoding → EncapsulationKey mlkem1024 mlkem1024Encoding)

/-- **ERC-8441 scheme 3 with the ERC scanner, at the ERC's byte functions.** The scheme of
`erc8441_scheme3_mlkem1024_unlinkAdvantage_le` (the hybrid `erc8441Hybrid1024` with the fuel
sender, `erc8441ViewTag`, `erc8441StealthAddress`) with the scan of `StealthScheme.scheme3Erc`
at `valid := offsetValid vecToByteArray`: an announcement whose offset derivation fails is
skipped. The scan does not depend on `fuel`. -/
noncomputable def erc8441Scheme3Erc (fuel : Nat) :
    StealthScheme
      (Scheme3MetaAddress Secp256k1Point Secp256k1Point
        (EncapsulationKey mlkem1024 mlkem1024Encoding))
      (Scheme3TrackingKey (ZMod Secp256k1.n) (DecapsulationKey mlkem1024 mlkem1024Encoding) ×
        Scheme3MetaAddress Secp256k1Point Secp256k1Point
          (EncapsulationKey mlkem1024 mlkem1024Encoding))
      (Scheme3Announcement Secp256k1Point (Ciphertext mlkem1024 mlkem1024Encoding)
        ByteArray ByteArray) :=
  StealthScheme.scheme3Erc
    ((erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
      encapsulationPublicOfSecret).withRetry (offsetValid vecToByteArray) fuel)
    erc8441ViewTag (erc8441StealthAddress hp hord) (offsetValid vecToByteArray)

/-- **False positives of the ERC-8441 scanner** are at most those of the model scanner on the
same scheme (the fuel sender of the capstone). -/
theorem falsePositiveRate_erc8441Scheme3Erc_le (fuel : Nat) :
    (erc8441Scheme3Erc hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret fuel).falsePositiveRate ≤
      (StealthScheme.scheme3
        ((erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
          encapsulationPublicOfSecret).withRetry (offsetValid vecToByteArray) fuel)
        erc8441ViewTag (erc8441StealthAddress hp hord)).falsePositiveRate :=
  falsePositiveRate_scheme3Erc_le _ _ _ _

/-- **False positives of the ERC-8441 scanner against the plain sender.** With the per-key
rejection bound `hbad`, the rate is at most the model scanner's with one plain encapsulation,
plus `pBad` (`falsePositiveRate_ofKEMFull_withRetry_le`). -/
theorem falsePositiveRate_erc8441Scheme3Erc_le_plain (fuel : Nat) (pBad : ℝ) (hp0 : 0 ≤ pBad)
    (hbad : ∀ q ∈ pkSupport (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret),
      rejectProb (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret) (offsetValid vecToByteArray) q ≤ ENNReal.ofReal pBad) :
    (erc8441Scheme3Erc hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret fuel).falsePositiveRate ≤
      (StealthScheme.scheme3
        (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
          encapsulationPublicOfSecret)
        erc8441ViewTag (erc8441StealthAddress hp hord)).falsePositiveRate + pBad :=
  (falsePositiveRate_erc8441Scheme3Erc_le hp hord hn spendingPubGen viewingPublicOfSecret
    encapsulationPublicOfSecret fuel).trans
    (falsePositiveRate_ofKEMFull_withRetry_le _ _ _ fuel pBad hp0 hbad)

/-- **Unlinkability of the ERC-8441 scheme with the ERC scanner** is that of the capstone's
scheme: the game never scans. `erc8441_scheme3_mlkem1024_unlinkAdvantage_le` bounds the right
side. -/
theorem unlinkAdvantage_erc8441Scheme3Erc_eq (fuel : Nat) (adv : Erc8441UnlinkAdv1024) :
    (erc8441Scheme3Erc hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret fuel).unlinkAdvantage adv =
      (StealthScheme.scheme3
        ((erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
          encapsulationPublicOfSecret).withRetry (offsetValid vecToByteArray) fuel)
        erc8441ViewTag (erc8441StealthAddress hp hord)).unlinkAdvantage adv :=
  rfl

/-- **δ-completeness of the ERC-8441 scanner with the fuel sender**: `δ + pBad`, for every fuel.
Both hypotheses hold at `δ = pBad = 1` (`deltaCorrect_rejectBound_inhabited`); no small value of
either is proved here. -/
theorem erc8441Scheme3Erc_completeWithin (fuel : Nat) {δ pBad : ℝ≥0∞}
    (hkem : (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
      encapsulationPublicOfSecret).DeltaCorrect δ)
    (hbad : ∀ q ∈ pkSupport (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret),
      rejectProb (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret) (offsetValid vecToByteArray) q ≤ pBad) :
    (erc8441Scheme3Erc hp hord hn spendingPubGen viewingPublicOfSecret
      encapsulationPublicOfSecret fuel).CompleteWithin (δ + pBad) :=
  scheme3Erc_completeWithin_withRetry _ _ _ _ fuel hkem hbad

/-- **δ-completeness of the ERC-8441 scanner with the ERC sampler**: the recipient's scan of an
announcement drawn from `ercEncapsMeasure` misses with probability at most `δ + pBad`. -/
theorem erc8441Scheme3Erc_ercCorrectMeasure_false_le {δ pBad : ℝ≥0∞}
    (hkem : (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
      encapsulationPublicOfSecret).DeltaCorrect δ)
    (hbad : ∀ q ∈ pkSupport (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret),
      rejectProb (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret) (offsetValid vecToByteArray) q ≤ pBad) :
    ercCorrectMeasure
      (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret)
      (scheme3Aux erc8441ViewTag (erc8441StealthAddress hp hord)) (offsetValid vecToByteArray)
      {false} ≤ δ + pBad :=
  scheme3Erc_ercCorrectMeasure_false_le _ _ _ _ hkem hbad

end PqStealth.Erc8441
