import PqStealth.Hybrid.CCAHybridTableBound
import PqStealth.KEM.MatchOracle
import PqStealth.Erc8441.Scheme3Secp256k1Concrete
import PqStealth.Erc8441.ScannerTiming
import PqStealth.Erc8441.Secp256k1Sec2

/-!
# CCA anonymity of the secp256k1 ‖ ML-KEM-1024 random-oracle hybrid

This module instantiates `hybrid_ANO_CCA_Advantage_le` at the ERC-8441 schemeId-3 legs: leg 1 is
the secp256k1 ECDH KEM with the ERC's x-coordinate encoding (`secp256k1KEM … xCoordBytes`), leg 2
is the concrete FIPS 203 ML-KEM-1024 KEM (`mlkem1024KEM`), and the combiner is a lazily sampled
random oracle with 32-byte outputs. Every structural hypothesis of the generic bound is
discharged here: both decapsulations are deterministic functions, both public keys are functions
of the secret keys, and the secp256k1 leg has the free-rider property.

What stays open are the ML-KEM-1024 terms of the bound: the leg-2 ANO-CCA advantage of
`reductionB`, the leg-2 IND-CCA advantage of `reductionC`, the leg-2 unintended-key advantage of
`reductionD`, the correctness error `δ₂` and the ciphertext spread `γ`. They are named terms and
hypotheses; none is estimated.

The match-oracle corollaries (`hybrid_ANO_PCA_Advantage_le`, generic, and
`mlkem1024_hybrid_ANO_PCA_Advantage_le`) bound the ANO-PCA advantage of a match-oracle adversary
by the same terms at its embedded CCA adversary. The scan-stage corollaries
(`hybrid_ANO_STAGE_Advantage_le`, `mlkem1024_hybrid_ANO_STAGE_Advantage_le`) do the same for a
stage-oracle adversary (`ScannerTiming`), which models scanner timing under data-independent
primitives. `mlkem1024_hybrid_ANO_CCA_Advantage_le_sec2` discharges the SEC 2 facts with
`Secp256k1Sec2`.

## Main statements

* `PqStealth.mlkem1024_hybrid_ANO_CCA_Advantage_le`: the key-revealing ANO-CCA advantage bound; the
  ML-KEM-1024 terms, `γ` and `δ₂` stay open
* `PqStealth.mlkem1024_hybrid_ANO_PCA_Advantage_le`: the ANO-PCA advantage is at most the ANO-CCA
  bound at the embedded CCA adversary
* `PqStealth.mlkem1024_hybrid_ANO_STAGE_Advantage_le`: the ANO-STAGE advantage is at most the
  ANO-CCA bound at the embedded CCA adversary
* `PqStealth.KEM.hybrid_ANO_PCA_Advantage_le`: the CCA bound of the embedding
  `adv.toANO_CCA.toUpstream` bounds a match-oracle (ANO-PCA) adversary
* `PqStealth.mlkem1024KEM_decapsFn`: the ML-KEM-1024 decapsulation is the deterministic function
  `mlkem1024Decaps`
* `PqStealth.mlkem1024_hybrid_ANO_CCA_hypotheses_inhabited`: the hypotheses of the ANO-CCA bound
  hold together, given the SEC 2 facts
* `PqStealth.mlkem1024_hybrid_ANO_CCA_table_hypotheses_inhabited`: the hypotheses of
  `hybrid_ANO_CCA_Advantage_le_of_realizes` hold together at the lifted ML-KEM-1024 leg and the
  uniform table on `Fin 2 →ₒ Bool`, given the SEC 2 facts
* `PqStealth.mlkem1024_hybrid_ANO_CCA_Advantage_le_sec2`: `mlkem1024_hybrid_ANO_CCA_Advantage_le`
  with `Nat.Prime p`, `PointOrderDividesN` and `Nat.Prime n` supplied by `Secp256k1Sec2`

## References

* [FIPS203]: the ML-KEM-1024 KEM used as leg 2
* [SEC2]: the secp256k1 domain parameters of the ECDH leg
-/

open OracleComp OracleSpec MeasureTheory ENNReal
open MLKEM MLKEM.Concrete PqStealth.Erc8441

namespace PqStealth

namespace KEM

section pca

variable {PK₁ SK₁ C₁ K₁ PK₂ SK₂ C₂ K₂ K : Type}
  [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [DecidableEq K] [SampleableType K] [SampleableType K₂]
  [Fintype K₂]
  (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
  (d₁ : SK₁ → C₁ → Option K₁) (d₂ : SK₂ → C₂ → K₂)

/-- **Match-oracle anonymity of the random-oracle hybrid.** A match-oracle (ANO-PCA) adversary is
bounded by the CCA bound of its embedding `adv.toANO_CCA.toUpstream`, which spends one
decapsulation query per match query. The runtime fixes the semantics of the oracles, so the bound
holds for every answer measure on the adversary's interface. -/
theorem hybrid_ANO_PCA_Advantage_le
    [OracleSpec.AnswerMeasure (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K)]
    (adv : ANO_PCA_Adversary (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) (PK₁ × PK₂) (C₁ × C₂) K)
    {qPre qPost qDpre : Nat} {γ δ₂ : ℝ≥0∞}
    (hq : MakesAtMostCombinerQueries kem₁ kem₂ p₁ p₂
      (adv.toANO_CCA.toUpstream (hybridRO (K := K) kem₁ kem₂ p₁ p₂)) qPre qPost qDpre)
    (hd₁ : DecapsFn kem₁ d₁) (hd₂ : DecapsFn kem₂ (fun sk c => some (d₂ sk c)))
    (hpk₁ : kem₁.PublicKeyBound p₁) (hpk₂ : kem₂.PublicKeyBound p₂)
    (hγ : CtSpread kem₂ γ) (hδ : CorrectnessError kem₂ δ₂) (hfr : CiphertextFreeRider kem₁) :
    ENNReal.ofReal (ANO_PCA_Advantage (hybridRO (K := K) kem₁ kem₂ p₁ p₂)
        (hybridRuntime (K := K)) adv) ≤
      KEMScheme.ANO_CCA_Advantage (kem := kem₂) ProbCompRuntime.probComp
          ((reductionB kem₁ kem₂ p₁ p₂
            (adv.toANO_CCA.toUpstream (hybridRO (K := K) kem₁ kem₂ p₁ p₂))).toUpstream kem₂) +
        2 * (keyCollisionProb kem₁ kem₂ + qDpre * γ + δ₂ +
          (KEMScheme.IND_CCA_Advantage ProbCompRuntime.probComp
              (reductionC kem₁ kem₂ p₁ p₂
                (adv.toANO_CCA.toUpstream (hybridRO (K := K) kem₁ kem₂ p₁ p₂))) +
            ((qPre + qPost : Nat) : ℝ≥0∞) / (Fintype.card K₂ : ℝ≥0∞)) +
          ENNReal.ofReal (UKG_Advantage kem₂ ProbCompRuntime.probComp (qPre + qPost)
            (reductionD kem₁ kem₂ p₁ p₂
              (adv.toANO_CCA.toUpstream (hybridRO (K := K) kem₁ kem₂ p₁ p₂))))) := by
  rw [ANO_PCA_Advantage_eq_ANO_CCA, ANO_CCA_Advantage_eq_upstream]
  exact ENNReal.ofReal_toReal_le.trans (hybrid_ANO_CCA_Advantage_le kem₁ kem₂ p₁ p₂ d₁ d₂ _ hq
    hd₁ hd₂ hpk₁ hpk₂ hγ hδ hfr)

omit [DecidableEq K] in
/-- **Scan-stage anonymity of the random-oracle hybrid.** A stage-oracle (ANO-STAGE) adversary,
which learns how far each recipient's scan of a queried announcement gets, is bounded by the CCA
bound of its embedding `(adv.toANO_CCA stageFn).toUpstream`, which spends one decapsulation query
per stage query. -/
theorem hybrid_ANO_STAGE_Advantage_le {Aux : Type}
    [OracleSpec.AnswerMeasure (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K)]
    (stageFn : PK₁ × PK₂ → Aux → K → ScanStage)
    (adv : ANO_STAGE_Adversary (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) (PK₁ × PK₂) (C₁ × C₂) Aux)
    {qPre qPost qDpre : Nat} {γ δ₂ : ℝ≥0∞}
    (hq : MakesAtMostCombinerQueries kem₁ kem₂ p₁ p₂
      ((adv.toANO_CCA stageFn).toUpstream (hybridRO (K := K) kem₁ kem₂ p₁ p₂)) qPre qPost qDpre)
    (hd₁ : DecapsFn kem₁ d₁) (hd₂ : DecapsFn kem₂ (fun sk c => some (d₂ sk c)))
    (hpk₁ : kem₁.PublicKeyBound p₁) (hpk₂ : kem₂.PublicKeyBound p₂)
    (hγ : CtSpread kem₂ γ) (hδ : CorrectnessError kem₂ δ₂) (hfr : CiphertextFreeRider kem₁) :
    ENNReal.ofReal (ANO_STAGE_Advantage (hybridRO (K := K) kem₁ kem₂ p₁ p₂) stageFn
        (hybridRuntime (K := K)) adv) ≤
      KEMScheme.ANO_CCA_Advantage (kem := kem₂) ProbCompRuntime.probComp
          ((reductionB kem₁ kem₂ p₁ p₂
            ((adv.toANO_CCA stageFn).toUpstream
              (hybridRO (K := K) kem₁ kem₂ p₁ p₂))).toUpstream kem₂) +
        2 * (keyCollisionProb kem₁ kem₂ + qDpre * γ + δ₂ +
          (KEMScheme.IND_CCA_Advantage ProbCompRuntime.probComp
              (reductionC kem₁ kem₂ p₁ p₂
                ((adv.toANO_CCA stageFn).toUpstream (hybridRO (K := K) kem₁ kem₂ p₁ p₂))) +
            ((qPre + qPost : Nat) : ℝ≥0∞) / (Fintype.card K₂ : ℝ≥0∞)) +
          ENNReal.ofReal (UKG_Advantage kem₂ ProbCompRuntime.probComp (qPre + qPost)
            (reductionD kem₁ kem₂ p₁ p₂
              ((adv.toANO_CCA stageFn).toUpstream
                (hybridRO (K := K) kem₁ kem₂ p₁ p₂))))) := by
  rw [ANO_STAGE_Advantage_eq_ANO_CCA, ANO_CCA_Advantage_eq_upstream]
  exact ENNReal.ofReal_toReal_le.trans (hybrid_ANO_CCA_Advantage_le kem₁ kem₂ p₁ p₂ d₁ d₂ _ hq
    hd₁ hd₂ hpk₁ hpk₂ hγ hδ hfr)

end pca

end KEM

/-! ### The ERC-8441 schemeId-3 legs -/

/-- The secp256k1 public key of a scalar: `sk · G`. -/
noncomputable def secp256k1PublicOfSecret (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) : ZMod Secp256k1.n → Secp256k1Point :=
  letI := pointGroup hp
  letI := scalarModule hp hord
  fun sk => sk • generator

/-- The secp256k1 decapsulation as a function: the identity is rejected, otherwise the encoding
of the shared point. -/
noncomputable def secp256k1Decaps {K₁ : Type} (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (f : Secp256k1Point → K₁) :
    ZMod Secp256k1.n → Secp256k1Point → Option K₁ :=
  letI := pointGroup hp
  letI := scalarModule hp hord
  fun sk c => if c = 0 then none else some (f (sk • c))

/-- The ML-KEM-1024 decapsulation as a function (`ML-KEM.Decaps_internal`, total). -/
def mlkem1024Decaps (dk : DecapsulationKey mlkem1024 mlkem1024Encoding)
    (c : Ciphertext mlkem1024 mlkem1024Encoding) : SharedSecret :=
  MLKEM.decapsInternal concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives dk c

/-- The secp256k1 public key is `sk · G` on the support of key generation. -/
theorem secp256k1KEM_publicKeyBound {K₁ : Type} (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n) (f : Secp256k1Point → K₁) :
    (secp256k1KEM hp hord hn f).PublicKeyBound (secp256k1PublicOfSecret hp hord) := by
  let _ := pointGroup hp
  let _ := scalarModule hp hord
  intro pk sk h
  simp only [secp256k1KEM, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff, Prod.mk.injEq] at h
  obtain ⟨r, _, hpk, hsk⟩ := h
  rw [hpk, hsk]
  rfl

/-- The secp256k1 decapsulation is the deterministic function `secp256k1Decaps`. -/
theorem secp256k1KEM_decapsFn {K₁ : Type} (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n) (f : Secp256k1Point → K₁) :
    KEM.DecapsFn (secp256k1KEM hp hord hn f) (secp256k1Decaps hp hord f) := fun _ _ => rfl

/-- The ML-KEM-1024 encapsulation key is the one stored in the decapsulation key (FIPS 203
Algorithm 16 stores `ek` in `dk`). -/
theorem mlkem1024KEM_publicKeyBound :
    mlkem1024KEM.PublicKeyBound
      (fun dk : DecapsulationKey mlkem1024 mlkem1024Encoding => dk.ekPKE) := by
  intro pk sk h
  simp only [mlkem1024KEM, MLKEM.asKEMScheme, MLKEM.keygen, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at h
  obtain ⟨d, -, z, -, h⟩ := h
  have hpk : pk = (keygenInternal concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
    d z).1 := congrArg Prod.fst h
  have hsk : sk = (keygenInternal concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
    d z).2 := congrArg Prod.snd h
  rw [hpk, hsk]
  rfl

/-- The ML-KEM-1024 decapsulation is the deterministic function `mlkem1024Decaps`. -/
theorem mlkem1024KEM_decapsFn :
    KEM.DecapsFn mlkem1024KEM (fun dk c => some (mlkem1024Decaps dk c)) :=
  mlkem1024_decaps_total

/-- The secp256k1 ‖ ML-KEM-1024 random-oracle hybrid of ERC-8441 schemeId 3, with 32-byte
combiner outputs. -/
noncomputable abbrev secp256k1MLKEM1024HybridRO (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n) :=
  KEM.hybridRO (K := SharedSecret) (secp256k1KEM hp hord hn xCoordBytes) mlkem1024KEM
    (secp256k1PublicOfSecret hp hord)
    (fun dk : DecapsulationKey mlkem1024 mlkem1024Encoding => dk.ekPKE)

/-- The leg-2 ANO-CCA term of the instantiated bound. -/
noncomputable abbrev mlkem1024HybridAnoTerm (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)
    (A : (secp256k1MLKEM1024HybridRO hp hord hn).ANO_CCA_Adversary) : ℝ≥0∞ :=
  KEMScheme.ANO_CCA_Advantage (kem := mlkem1024KEM) ProbCompRuntime.probComp
    ((KEM.reductionB (secp256k1KEM hp hord hn xCoordBytes) mlkem1024KEM
      (secp256k1PublicOfSecret hp hord) (fun dk => dk.ekPKE) A).toUpstream mlkem1024KEM)

/-- The leg-2 IND-CCA term of the instantiated bound. -/
noncomputable abbrev mlkem1024HybridIndTerm (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)
    (A : (secp256k1MLKEM1024HybridRO hp hord hn).ANO_CCA_Adversary) : ℝ≥0∞ :=
  KEMScheme.IND_CCA_Advantage ProbCompRuntime.probComp
    (KEM.reductionC (secp256k1KEM hp hord hn xCoordBytes) mlkem1024KEM
      (secp256k1PublicOfSecret hp hord) (fun dk => dk.ekPKE) A)

/-- The leg-2 unintended-key term of the instantiated bound, at list length `q`. -/
noncomputable abbrev mlkem1024HybridUkgTerm (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n) (q : Nat)
    (A : (secp256k1MLKEM1024HybridRO hp hord hn).ANO_CCA_Adversary) : ℝ≥0∞ :=
  ENNReal.ofReal (KEM.UKG_Advantage mlkem1024KEM ProbCompRuntime.probComp q
    (KEM.reductionD (secp256k1KEM hp hord hn xCoordBytes) mlkem1024KEM
      (secp256k1PublicOfSecret hp hord) (fun dk => dk.ekPKE) A))

/-- **CCA anonymity of the secp256k1 ‖ ML-KEM-1024 random-oracle hybrid.** For a key-revealing
ANO-CCA adversary making at most `qPre`/`qPost` direct combiner queries before/after the
challenge and `qDpre` decapsulation queries before it, the advantage is at most the ML-KEM-1024
ANO-CCA term of `reductionB`, plus twice the sum of the key-collision probability, `qDpre · γ`,
the ML-KEM-1024 correctness error `δ₂`, the ML-KEM-1024 IND-CCA term of `reductionC` plus
`(qPre + qPost) / |SharedSecret|`, and the ML-KEM-1024 unintended-key term of `reductionD`.
`γ` and `δ₂` are hypotheses: no ML-KEM-1024 value is proved here. -/
theorem mlkem1024_hybrid_ANO_CCA_Advantage_le (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)
    (A : (secp256k1MLKEM1024HybridRO hp hord hn).ANO_CCA_Adversary)
    {qPre qPost qDpre : Nat} {γ δ₂ : ℝ≥0∞}
    (hq : KEM.MakesAtMostCombinerQueries (secp256k1KEM hp hord hn xCoordBytes) mlkem1024KEM
      (secp256k1PublicOfSecret hp hord) (fun dk => dk.ekPKE) A qPre qPost qDpre)
    (hγ : KEM.CtSpread mlkem1024KEM γ) (hδ : KEM.CorrectnessError mlkem1024KEM δ₂) :
    (secp256k1MLKEM1024HybridRO hp hord hn).ANO_CCA_Advantage KEM.hybridRuntime A ≤
      mlkem1024HybridAnoTerm hp hord hn A +
        2 * (KEM.keyCollisionProb (secp256k1KEM hp hord hn xCoordBytes) mlkem1024KEM +
          qDpre * γ + δ₂ +
          (mlkem1024HybridIndTerm hp hord hn A +
            ((qPre + qPost : Nat) : ℝ≥0∞) / (Fintype.card SharedSecret : ℝ≥0∞)) +
          mlkem1024HybridUkgTerm hp hord hn (qPre + qPost) A) :=
  KEM.hybrid_ANO_CCA_Advantage_le _ _ _ _ (secp256k1Decaps hp hord xCoordBytes) mlkem1024Decaps
    A hq (secp256k1KEM_decapsFn hp hord hn xCoordBytes) mlkem1024KEM_decapsFn
    (secp256k1KEM_publicKeyBound hp hord hn xCoordBytes) mlkem1024KEM_publicKeyBound hγ hδ
    (secp256k1KEM_freeRider hp hord hn xCoordBytes)

/-- Uniform answer measures on the combiner oracle at the ERC-8441 schemeId-3 types (32-byte
outputs). With `UniformAnswerMeasure.unifSpec` they give the answer measures of the match-oracle
adversary's interface; the game itself runs under `hybridRuntime`, which fixes the combiner as
a lazily sampled random oracle. -/
noncomputable instance secp256k1MLKEM1024CombinerAnswerMeasure :
    OracleSpec.AnswerMeasure
      (KEM.combinerSpec Secp256k1Point (EncapsulationKey mlkem1024 mlkem1024Encoding)
        Secp256k1Point (Ciphertext mlkem1024 mlkem1024Encoding) (Vector UInt8 32) SharedSecret
        SharedSecret) :=
  (OracleSpec.UniformAnswerMeasure.ofFiniteNonempty _).toAnswerMeasure

/-- **Match-oracle anonymity of the secp256k1 ‖ ML-KEM-1024 random-oracle hybrid.** The
ANO-PCA advantage of a match-oracle adversary is at most the bound of
`mlkem1024_hybrid_ANO_CCA_Advantage_le` at its embedded CCA adversary. -/
theorem mlkem1024_hybrid_ANO_PCA_Advantage_le (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)
    (adv : KEM.ANO_PCA_Adversary
      (KEM.combinerROSpec Secp256k1Point (EncapsulationKey mlkem1024 mlkem1024Encoding)
        Secp256k1Point (Ciphertext mlkem1024 mlkem1024Encoding) (Vector UInt8 32) SharedSecret
        SharedSecret)
      (Secp256k1Point × EncapsulationKey mlkem1024 mlkem1024Encoding)
      (Secp256k1Point × Ciphertext mlkem1024 mlkem1024Encoding) SharedSecret)
    {qPre qPost qDpre : Nat} {γ δ₂ : ℝ≥0∞}
    (hq : KEM.MakesAtMostCombinerQueries (secp256k1KEM hp hord hn xCoordBytes) mlkem1024KEM
      (secp256k1PublicOfSecret hp hord) (fun dk => dk.ekPKE)
      (adv.toANO_CCA.toUpstream (secp256k1MLKEM1024HybridRO hp hord hn)) qPre qPost qDpre)
    (hγ : KEM.CtSpread mlkem1024KEM γ) (hδ : KEM.CorrectnessError mlkem1024KEM δ₂) :
    ENNReal.ofReal (KEM.ANO_PCA_Advantage (secp256k1MLKEM1024HybridRO hp hord hn)
        KEM.hybridRuntime adv) ≤
      mlkem1024HybridAnoTerm hp hord hn
          (adv.toANO_CCA.toUpstream (secp256k1MLKEM1024HybridRO hp hord hn)) +
        2 * (KEM.keyCollisionProb (secp256k1KEM hp hord hn xCoordBytes) mlkem1024KEM +
          qDpre * γ + δ₂ +
          (mlkem1024HybridIndTerm hp hord hn
              (adv.toANO_CCA.toUpstream (secp256k1MLKEM1024HybridRO hp hord hn)) +
            ((qPre + qPost : Nat) : ℝ≥0∞) / (Fintype.card SharedSecret : ℝ≥0∞)) +
          mlkem1024HybridUkgTerm hp hord hn (qPre + qPost)
            (adv.toANO_CCA.toUpstream (secp256k1MLKEM1024HybridRO hp hord hn))) :=
  KEM.hybrid_ANO_PCA_Advantage_le _ _ _ _ (secp256k1Decaps hp hord xCoordBytes) mlkem1024Decaps
    adv hq (secp256k1KEM_decapsFn hp hord hn xCoordBytes) mlkem1024KEM_decapsFn
    (secp256k1KEM_publicKeyBound hp hord hn xCoordBytes) mlkem1024KEM_publicKeyBound hγ hδ
    (secp256k1KEM_freeRider hp hord hn xCoordBytes)

/-- **Scan-stage anonymity of the secp256k1 ‖ ML-KEM-1024 random-oracle hybrid.** The ANO-STAGE
advantage of a stage-oracle adversary is at most the bound of
`mlkem1024_hybrid_ANO_CCA_Advantage_le` at its embedded CCA adversary. -/
theorem mlkem1024_hybrid_ANO_STAGE_Advantage_le (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n) {Aux : Type}
    (stageFn : Secp256k1Point × EncapsulationKey mlkem1024 mlkem1024Encoding → Aux →
      SharedSecret → ScanStage)
    (adv : KEM.ANO_STAGE_Adversary
      (KEM.combinerROSpec Secp256k1Point (EncapsulationKey mlkem1024 mlkem1024Encoding)
        Secp256k1Point (Ciphertext mlkem1024 mlkem1024Encoding) (Vector UInt8 32) SharedSecret
        SharedSecret)
      (Secp256k1Point × EncapsulationKey mlkem1024 mlkem1024Encoding)
      (Secp256k1Point × Ciphertext mlkem1024 mlkem1024Encoding) Aux)
    {qPre qPost qDpre : Nat} {γ δ₂ : ℝ≥0∞}
    (hq : KEM.MakesAtMostCombinerQueries (secp256k1KEM hp hord hn xCoordBytes) mlkem1024KEM
      (secp256k1PublicOfSecret hp hord) (fun dk => dk.ekPKE)
      ((adv.toANO_CCA stageFn).toUpstream (secp256k1MLKEM1024HybridRO hp hord hn))
      qPre qPost qDpre)
    (hγ : KEM.CtSpread mlkem1024KEM γ) (hδ : KEM.CorrectnessError mlkem1024KEM δ₂) :
    ENNReal.ofReal (KEM.ANO_STAGE_Advantage (secp256k1MLKEM1024HybridRO hp hord hn) stageFn
        KEM.hybridRuntime adv) ≤
      mlkem1024HybridAnoTerm hp hord hn
          ((adv.toANO_CCA stageFn).toUpstream (secp256k1MLKEM1024HybridRO hp hord hn)) +
        2 * (KEM.keyCollisionProb (secp256k1KEM hp hord hn xCoordBytes) mlkem1024KEM +
          qDpre * γ + δ₂ +
          (mlkem1024HybridIndTerm hp hord hn
              ((adv.toANO_CCA stageFn).toUpstream (secp256k1MLKEM1024HybridRO hp hord hn)) +
            ((qPre + qPost : Nat) : ℝ≥0∞) / (Fintype.card SharedSecret : ℝ≥0∞)) +
          mlkem1024HybridUkgTerm hp hord hn (qPre + qPost)
            ((adv.toANO_CCA stageFn).toUpstream (secp256k1MLKEM1024HybridRO hp hord hn))) :=
  KEM.hybrid_ANO_STAGE_Advantage_le _ _ _ _ (secp256k1Decaps hp hord xCoordBytes) mlkem1024Decaps
    stageFn adv hq (secp256k1KEM_decapsFn hp hord hn xCoordBytes) mlkem1024KEM_decapsFn
    (secp256k1KEM_publicKeyBound hp hord hn xCoordBytes) mlkem1024KEM_publicKeyBound hγ hδ
    (secp256k1KEM_freeRider hp hord hn xCoordBytes)

/-- The adversary that makes no query and always guesses `false`. -/
def secp256k1MLKEM1024ConstAdversary (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n) :
    (secp256k1MLKEM1024HybridRO hp hord hn).ANO_CCA_Adversary where
  State := Unit
  preChallenge _ _ := pure ()
  postChallenge _ _ _ := pure false

/-- **Non-vacuity of `mlkem1024_hybrid_ANO_CCA_Advantage_le`.** Its hypotheses hold together:
the query-free adversary meets the query bounds at zero, and `γ = δ₂ = 1` are a ciphertext
spread and a correctness error of ML-KEM-1024. This witnesses satisfiability only; it gives no
ML-KEM-1024 value of `γ` or `δ₂`. `hp`, `hord` and `hn` are inputs here, not discharged. -/
theorem mlkem1024_hybrid_ANO_CCA_hypotheses_inhabited (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n) :
    ∃ (A : (secp256k1MLKEM1024HybridRO hp hord hn).ANO_CCA_Adversary) (γ δ₂ : ℝ≥0∞),
      KEM.MakesAtMostCombinerQueries (secp256k1KEM hp hord hn xCoordBytes) mlkem1024KEM
        (secp256k1PublicOfSecret hp hord) (fun dk => dk.ekPKE) A 0 0 0 ∧
      KEM.CtSpread mlkem1024KEM γ ∧ KEM.CorrectnessError mlkem1024KEM δ₂ :=
  ⟨secp256k1MLKEM1024ConstAdversary hp hord hn, 1, 1,
    ⟨fun _ _ => isQueryBoundP_pure .., fun _ _ => isQueryBoundP_pure ..,
      fun _ _ _ => isQueryBoundP_pure ..⟩,
    fun _ _ _ _ => prEvent_le_one _, prob_le_one⟩

/-- **Non-vacuity of the hypotheses of `hybrid_ANO_CCA_Advantage_le_of_realizes`.** They hold
together at the secp256k1 leg, the lifted ML-KEM-1024 leg `liftToOracle mlkem1024KEM` over
`unifSpec + (Fin 2 →ₒ Bool)` and the uniform table `TableOracle.uniform (Fin 2 →ₒ Bool)`: the
query-free adversary meets the query bounds at zero, and `γ = δ₂ = 1`. This witnesses
satisfiability only. The lifted leg makes no table query, so every per-table conjunct reduces by
`kemAt_liftToOracle` to the constant ML-KEM-1024 facts, and the `Realizes` conjunct is the closed
fact `uniform_realizes_rom`; no dependence of the leg on the table is exercised. No ML-KEM-1024
value of `γ` or `δ₂` is given. `hp`, `hord` and `hn` are inputs here, not discharged. -/
theorem mlkem1024_hybrid_ANO_CCA_table_hypotheses_inhabited (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n) :
    ∃ (A : (KEM.hybridRO (K := SharedSecret) (secp256k1KEM hp hord hn xCoordBytes)
          (KEM.liftToOracle (spec₂ := unifSpec + (Fin 2 →ₒ Bool)) mlkem1024KEM)
          (secp256k1PublicOfSecret hp hord) (fun dk => dk.ekPKE)).ANO_CCA_Adversary)
      (γ δ₂ : ℝ≥0∞),
      (KEM.TableOracle.uniform (Fin 2 →ₒ Bool)).Realizes (ProbCompRuntime.rom (Fin 2 →ₒ Bool)) ∧
      KEM.MakesAtMostCombinerQueries (secp256k1KEM hp hord hn xCoordBytes)
        (KEM.liftToOracle mlkem1024KEM) (secp256k1PublicOfSecret hp hord) (fun dk => dk.ekPKE)
        A 0 0 0 ∧
      (∀ g, KEM.DecapsFn ((KEM.TableOracle.uniform (Fin 2 →ₒ Bool)).kemAt
        (KEM.liftToOracle mlkem1024KEM) g) (fun dk c => some (mlkem1024Decaps dk c))) ∧
      (∀ g, ((KEM.TableOracle.uniform (Fin 2 →ₒ Bool)).kemAt
        (KEM.liftToOracle mlkem1024KEM) g).PublicKeyBound (fun dk => dk.ekPKE)) ∧
      (∀ g, KEM.CtSpread ((KEM.TableOracle.uniform (Fin 2 →ₒ Bool)).kemAt
        (KEM.liftToOracle mlkem1024KEM) g) γ) ∧
      (ProbCompRuntime.rom (Fin 2 →ₒ Bool)).evalDist
        (KEM.liftToOracle mlkem1024KEM).correctnessExperiment {false} ≤ δ₂ :=
  ⟨{ State := Unit
     preChallenge := fun _ _ => pure ()
     postChallenge := fun _ _ _ => pure false }, 1, 1,
    KEM.TableOracle.uniform_realizes_rom _,
    ⟨fun _ _ => isQueryBoundP_pure .., fun _ _ => isQueryBoundP_pure ..,
      fun _ _ _ => isQueryBoundP_pure ..⟩,
    fun _ => by
      rw [KEM.TableOracle.kemAt_liftToOracle]
      exact mlkem1024KEM_decapsFn,
    fun _ => by
      rw [KEM.TableOracle.kemAt_liftToOracle]
      exact mlkem1024KEM_publicKeyBound,
    fun _ _ _ _ _ => prEvent_le_one _,
    by
      rw [(KEM.TableOracle.uniform_realizes_rom _).evalDist_eq]
      exact prob_le_one⟩

/-- **CCA anonymity of the secp256k1 ‖ ML-KEM-1024 hybrid, SEC 2 facts discharged.**
`mlkem1024_hybrid_ANO_CCA_Advantage_le` with `Nat.Prime p`, `PointOrderDividesN` and
`Nat.Prime n` supplied by `Secp256k1Sec2`. The ML-KEM-1024 terms, `γ` and `δ₂` stay open. -/
theorem mlkem1024_hybrid_ANO_CCA_Advantage_le_sec2
    (A : (secp256k1MLKEM1024HybridRO Secp256k1.p_prime secp256k1_pointOrderDividesN
      Secp256k1.n_prime).ANO_CCA_Adversary)
    {qPre qPost qDpre : Nat} {γ δ₂ : ℝ≥0∞}
    (hq : KEM.MakesAtMostCombinerQueries
      (secp256k1KEM Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime xCoordBytes)
      mlkem1024KEM (secp256k1PublicOfSecret Secp256k1.p_prime secp256k1_pointOrderDividesN)
      (fun dk => dk.ekPKE) A qPre qPost qDpre)
    (hγ : KEM.CtSpread mlkem1024KEM γ) (hδ : KEM.CorrectnessError mlkem1024KEM δ₂) :
    (secp256k1MLKEM1024HybridRO Secp256k1.p_prime secp256k1_pointOrderDividesN
        Secp256k1.n_prime).ANO_CCA_Advantage KEM.hybridRuntime A ≤
      mlkem1024HybridAnoTerm Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime A +
        2 * (KEM.keyCollisionProb
            (secp256k1KEM Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime
              xCoordBytes) mlkem1024KEM +
          qDpre * γ + δ₂ +
          (mlkem1024HybridIndTerm Secp256k1.p_prime secp256k1_pointOrderDividesN
              Secp256k1.n_prime A +
            ((qPre + qPost : Nat) : ℝ≥0∞) / (Fintype.card SharedSecret : ℝ≥0∞)) +
          mlkem1024HybridUkgTerm Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime
            (qPre + qPost) A) :=
  mlkem1024_hybrid_ANO_CCA_Advantage_le _ _ _ A hq hγ hδ

/-- **Non-vacuity of `mlkem1024_hybrid_ANO_CCA_Advantage_le_sec2`.** Its hypotheses hold together
at the SEC 2 facts (the query-free adversary, `γ = δ₂ = 1`); no ML-KEM-1024 value is given. -/
theorem mlkem1024_hybrid_ANO_CCA_hypotheses_inhabited_sec2 :
    ∃ (A : (secp256k1MLKEM1024HybridRO Secp256k1.p_prime secp256k1_pointOrderDividesN
        Secp256k1.n_prime).ANO_CCA_Adversary) (γ δ₂ : ℝ≥0∞),
      KEM.MakesAtMostCombinerQueries
        (secp256k1KEM Secp256k1.p_prime secp256k1_pointOrderDividesN Secp256k1.n_prime xCoordBytes)
        mlkem1024KEM (secp256k1PublicOfSecret Secp256k1.p_prime secp256k1_pointOrderDividesN)
        (fun dk => dk.ekPKE) A 0 0 0 ∧
      KEM.CtSpread mlkem1024KEM γ ∧ KEM.CorrectnessError mlkem1024KEM δ₂ :=
  mlkem1024_hybrid_ANO_CCA_hypotheses_inhabited _ _ _

end PqStealth
