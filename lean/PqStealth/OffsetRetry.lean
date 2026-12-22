import PqStealth.AddressBlinding
import PqStealth.HybridCombineLink
import VCVio.EvalDist.MeasureTVDist.Bind
import VCVio.EvalDist.MeasureTVDist.Event

/-!
# Partial offset: rejection with retry

ERC-8441 derives the address offset from `SHA-256(offsetDomain ‖ ss)` and fails the whole
derivation when the value is `0` or `≥ n`; reduction mod `n` is forbidden
(`Erc8441.offsetScalar : Option Scalar`). The sender then announces with fresh randomness. The
address-blinding results in `AddressBlinding` and `HybridCombineLink` use a total scalar
`h : K → ZMod n`. This module bridges the two.

`KEM.withRetry kem valid fuel` is the KEM whose encapsulation retries until the shared secret
passes `valid`, at most `fuel` times, then returns the last attempt. Every output is an output of
`kem.encaps`, and key generation and decapsulation are unchanged. The bridge is a coupling bound:
one announcement from the retry KEM is within total variation `rejectProb` of one announcement
from the plain KEM, since the two agree whenever the first attempt is valid. Hence

  `unlinkAdvantage (retry) ≤ unlinkAdvantage (plain) + 2 · pBad`

whenever every honest key rejects with probability at most `pBad`, for every `fuel`. `pBad` is a
hypothesis. `2^256 − n + 1` of the `2^256` digests fail; this is a count over the codomain, not a
bound on `pBad` for SHA-256 on honest shared secrets. When every attempt fails the model publishes
the last one, with offset `0`, the address of the spending key itself, which the ERC never
publishes; the bound absorbs that event. The ERC's unbounded redraw is not modelled.
-/

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace PqStealth

section Generic

variable {PK SK C K Aux : Type}

/-- Encapsulate, and retry up to `fuel` more times while the shared secret fails `valid`. The
last attempt is returned unconditionally. -/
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

variable [DecidableEq Aux]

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
that of the plain scheme plus `2 · pBad`. -/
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
an output the ERC never publishes. The retry bound absorbs that event. -/
def offsetTotal {K : Type} (ssBytes : K → ByteArray) (ss : K) : ZMod Secp256k1.n :=
  match offsetScalar (ssBytes ss) with
  | some t => (t.val : ZMod Secp256k1.n)
  | none => 0

theorem offsetTotal_of_offsetScalar_eq_some {K : Type} (ssBytes : K → ByteArray) {ss : K}
    {t : Scalar} (h : offsetScalar (ssBytes ss) = some t) :
    offsetTotal ssBytes ss = (t.val : ZMod Secp256k1.n) := by
  simp only [offsetTotal, h]

theorem offsetValid_iff {K : Type} (ssBytes : K → ByteArray) (ss : K) :
    offsetValid ssBytes ss = true ↔ ∃ t, offsetScalar (ssBytes ss) = some t := by
  simp only [offsetValid, Option.isSome_iff_exists]

/-- **The active 1024 scheme-3 bound with the ERC's retrying announcement.** The announcement
retries (up to `fuel` times) until the offset derivation succeeds. The bound is the
`_blinding` capstone plus `2 * pBad`, where `pBad` bounds the probability that one encapsulation
yields an invalid offset. `pBad` is a hypothesis (`hbad`), not an estimate. -/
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
    (addrOf : Secp256k1Point → Address) (ssBytes : MLKEM.SharedSecret → ByteArray)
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
            (secp256k1StealthAddress hp hord addrOf (offsetTotal ssBytes)))))) b ≤ epsilonPrim)
    (hKeyIdeal : ∀ b, keyIdealization MLKEM.Concrete.concreteNTTRingOps
      MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives
      (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
        (scheme3AdvReduce spendingPubGen
          (adv.cipherOf (scheme3Aux viewTag
            (secp256k1StealthAddress hp hord addrOf (offsetTotal ssBytes))))))
      PqStealth.mlkem1024CompressedUniformCiphertext b ≤ epsilonKeyIdeal)
    (hbad : ∀ q ∈ pkSupport (scheme3HybridKEM spendingPubGen
        (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
          viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds))),
      rejectProb (scheme3HybridKEM spendingPubGen
        (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
          viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
        (offsetValid ssBytes) q ≤ ENNReal.ofReal pBad) :
    (StealthScheme.scheme3
      ((scheme3HybridKEM spendingPubGen
        (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
          viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds))).withRetry
        (offsetValid ssBytes) fuel)
      viewTag (secp256k1StealthAddress hp hord addrOf (offsetTotal ssBytes))).unlinkAdvantage adv ≤
      sharedSecretHiding
        (scheme3HybridKEM spendingPubGen
          (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
            viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
        (scheme3Aux viewTag (secp256k1StealthAddress hp hord addrOf (offsetTotal ssBytes))) adv true
      + (blindingAdvantage
          (scheme3HybridKEM spendingPubGen
            (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
              viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
          (secp256k1BlindedAux hp hord addrOf) viewTag (offsetTotal ssBytes) adv true
        + blindingAdvantage
          (scheme3HybridKEM spendingPubGen
            (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
              viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
          (secp256k1BlindedAux hp hord addrOf) viewTag (offsetTotal ssBytes) adv false)
      + (KEM.mlkem1024SprBound
          (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
            (scheme3AdvReduce spendingPubGen
              (adv.cipherOf (scheme3Aux viewTag
                (secp256k1StealthAddress hp hord addrOf (offsetTotal ssBytes))))))
          true epsilonPrim epsilonKeyIdeal
        + KEM.mlkem1024SprBound
          (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
            (scheme3AdvReduce spendingPubGen
              (adv.cipherOf (scheme3Aux viewTag
                (secp256k1StealthAddress hp hord addrOf (offsetTotal ssBytes))))))
          false epsilonPrim epsilonKeyIdeal)
      + sharedSecretHiding
        (scheme3HybridKEM spendingPubGen
          (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
            viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
        (scheme3Aux viewTag (secp256k1StealthAddress hp hord addrOf (offsetTotal ssBytes))) adv false + 2 * pBad := by
  have hretry := unlinkAdvantage_withRetry_le
    (scheme3HybridKEM spendingPubGen
      (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
        viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
    (scheme3Aux viewTag (secp256k1StealthAddress hp hord addrOf (offsetTotal ssBytes)))
    (offsetValid ssBytes) fuel adv pBad hp0 hbad
  have hcap := secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding hp hord hn f pk ds
    spendingPubGen hspend viewingPublicOfSecret encapsulationPublicOfSecret viewTag addrOf
    (offsetTotal ssBytes) adv epsilonPrim epsilonKeyIdeal hPrim hKeyIdeal
  exact hretry.trans (add_le_add_left hcap _)

end Erc8441

end PqStealth
