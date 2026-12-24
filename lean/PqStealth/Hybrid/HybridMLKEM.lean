import PqStealth.Hybrid.HybridKEM.FreeRider
import PqStealth.Hybrid.HybridKEM.FreeRiderCondition
import PqStealth.Hybrid.HybridKEM.Parallel
import PqStealth.Hybrid.HybridKEM.SumBound
import PqStealth.KEM.KEMAnonymity.Basic
import PqStealth.MLKEM.SPRTwoHop.Assumptions
import PqStealth.MLKEM.SPRTwoHop.Decomposition
import PqStealth.MLKEM.SPRTwoHop.Hops
import PqStealth.MLKEM.SPRTwoHop.Instances

/-!
# A parallel hybrid's ciphertext anonymity, down to MLWE

`HybridKEM` bounds a passive parallel hybrid when the first leg is a
`CiphertextFreeRider`, reducing to the second leg's anonymity at `redAdv₂`.
`AnonymityFromSPR` and `SPRTwoHop` then give conditional MLWE decompositions
for the legacy ML-KEM-768 and active schemeId-3 ML-KEM-1024 target. This
module proves no generic confidentiality-OR theorem and does not bound active
SPR or instantiate an ECDH-specific 1024 hybrid.

For each branch the active 1024 bound contains three seeded MLWE advantages
and separate `primitiveIdealization` and `keyIdealization` residuals. Their
upper bounds are explicit hypotheses, not claimed small. The named adversary
`redAdv₂ kem₁ adv` may perform more work than `adv`; the `ProbComp` model has no
cost measure.

## Main definitions

* `PqStealth.KEM.mlkem1024SprBound`: the active ML-KEM-1024 target's bound for one branch of the
  hybrid theorem

## Main statements

* `PqStealth.KEM.anonAdvantage_parallel_mlkem1024_le_mlwe`: hybrid anonymity with a
  ciphertext-free first leg reduces to two conditional ML-KEM-1024 SPR bounds
* `PqStealth.KEM.anonAdvantage_parallel_mlkem768_le_mlwe`: a free-rider ⊕ legacy ML-KEM-768
  hybrid's ANO-CPA advantage is at most two per-branch SPR bounds
-/

open OracleComp OracleSpec MLKEM MLKEM.Concrete

namespace PqStealth

namespace KEM

/-- The right-hand side of `mlkem768_sprAdv_le_three_mlwe_compressed` for one
branch `b` and one adversary: the primitive idealization bound, the three seeded
MLWE advantages, and the key idealization bound. -/
noncomputable def mlkem768SprBound
    (adv : StealthScheme.UnlinkAdv (EncapsulationKey mlkem768 mlkem768Encoding)
      (Ciphertext mlkem768 mlkem768Encoding))
    (b : Bool) (epsilonPrim epsilonKeyIdeal : ℝ) : ℝ :=
  epsilonPrim
    + (LearningWithErrors.advantage
        (keyHopProblem concreteNTTRingOps mlkem768Encoding mlkem768Primitives)
        (keyHopAdv concreteNTTRingOps mlkem768Encoding mlkem768Primitives adv b)).toReal
    + (LearningWithErrors.advantage
        (ctHopProblem concreteNTTRingOps mlkem768Encoding mlkem768Primitives)
        (ctHopAdv concreteNTTRingOps mlkem768Encoding mlkem768Primitives adv b)).toReal
    + (LearningWithErrors.advantage
        (keyHopProblem concreteNTTRingOps mlkem768Encoding mlkem768Primitives)
        (keyRestorationAdv concreteNTTRingOps mlkem768Encoding mlkem768Primitives adv
          mlkem768CompressedUniformCiphertext b)).toReal
    + epsilonKeyIdeal

/-- **A free-rider ⊕ ML-KEM-768 parallel hybrid is anonymous down to MLWE.**
Let leg 1 be any KEM whose ciphertext is recipient-independent
(`CiphertextFreeRider`, for example a DH ephemeral key) and leg 2 ML-KEM-768, combined
by an arbitrary `combine`. The hybrid's ANO-CPA advantage against any adversary
`adv` is at most the two per-branch ML-KEM-768 SPR bounds, evaluated at the
reduction adversary `redAdv₂ kem₁ adv`.

The bound is stated for that reduction adversary, not for `adv` itself; see the
module docstring for what that does and does not mean. -/
theorem anonAdvantage_parallel_mlkem768_le_mlwe
    {PK₁ SK₁ C₁ K₁ K : Type} (kem₁ : KEM PK₁ SK₁ C₁ K₁)
    (pub₁ : SK₁ → PK₁)
    (pub₂ : DecapsulationKey mlkem768 mlkem768Encoding →
      EncapsulationKey mlkem768 mlkem768Encoding)
    (combine : PK₁ → EncapsulationKey mlkem768 mlkem768Encoding → C₁ →
      Ciphertext mlkem768 mlkem768Encoding → K₁ → SharedSecret → K)
    (hFree : CiphertextFreeRider kem₁)
    (adv : StealthScheme.UnlinkAdv
      (PK₁ × EncapsulationKey mlkem768 mlkem768Encoding)
      (C₁ × Ciphertext mlkem768 mlkem768Encoding))
    (epsilonPrim epsilonKeyIdeal : ℝ)
    (hPrim : ∀ b, primitiveIdealization concreteNTTRingOps mlkem768Encoding
      mlkem768Primitives (redAdv₂ kem₁ adv) b ≤ epsilonPrim)
    (hKeyIdeal : ∀ b, keyIdealization concreteNTTRingOps mlkem768Encoding
      mlkem768Primitives (redAdv₂ kem₁ adv) mlkem768CompressedUniformCiphertext b
        ≤ epsilonKeyIdeal) :
    (parallel kem₁ mlkem768KEM pub₁ pub₂ combine).anonAdvantage adv
      ≤ mlkem768SprBound (redAdv₂ kem₁ adv) true epsilonPrim epsilonKeyIdeal
        + mlkem768SprBound (redAdv₂ kem₁ adv) false epsilonPrim epsilonKeyIdeal := by
  calc (parallel kem₁ mlkem768KEM pub₁ pub₂ combine).anonAdvantage adv
      ≤ mlkem768KEM.anonAdvantage (redAdv₂ kem₁ adv) :=
        anonAdvantage_parallel_le_of_freeRider₁ kem₁ mlkem768KEM pub₁ pub₂ combine
          adv hFree
    _ ≤ mlkem768KEM.sprAdv mlkem768CompressedUniformCiphertext (redAdv₂ kem₁ adv) true
        + mlkem768KEM.sprAdv mlkem768CompressedUniformCiphertext (redAdv₂ kem₁ adv)
          false :=
        anonAdvantage_le_sprAdv mlkem768KEM mlkem768CompressedUniformCiphertext
          (redAdv₂ kem₁ adv)
    _ ≤ mlkem768SprBound (redAdv₂ kem₁ adv) true epsilonPrim epsilonKeyIdeal
        + mlkem768SprBound (redAdv₂ kem₁ adv) false epsilonPrim epsilonKeyIdeal :=
        add_le_add
          (mlkem768_sprAdv_le_three_mlwe_compressed (redAdv₂ kem₁ adv) true
            epsilonPrim epsilonKeyIdeal hPrim hKeyIdeal)
          (mlkem768_sprAdv_le_three_mlwe_compressed (redAdv₂ kem₁ adv) false
            epsilonPrim epsilonKeyIdeal hPrim hKeyIdeal)


/-- The active ML-KEM-1024 target's bound for one branch of the hybrid theorem. -/
noncomputable def mlkem1024SprBound
    (adv : StealthScheme.UnlinkAdv (EncapsulationKey mlkem1024 mlkem1024Encoding)
      (Ciphertext mlkem1024 mlkem1024Encoding))
    (b : Bool) (epsilonPrim epsilonKeyIdeal : ℝ) : ℝ :=
  epsilonPrim
    + (LearningWithErrors.advantage
        (keyHopProblem concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives)
        (keyHopAdv concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives adv b)).toReal
    + (LearningWithErrors.advantage
        (ctHopProblem concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives)
        (ctHopAdv concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives adv b)).toReal
    + (LearningWithErrors.advantage
        (keyHopProblem concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives)
        (keyRestorationAdv concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives adv
          mlkem1024CompressedUniformCiphertext b)).toReal
    + epsilonKeyIdeal

/-- The ciphertext-free first leg and active ML-KEM-1024 second leg reduce
hybrid anonymity to two conditional 1024 SPR bounds. Primitive and
key-idealization hypotheses are explicit; no KEM IND-CPA-to-MLWE lemma is
claimed. -/
theorem anonAdvantage_parallel_mlkem1024_le_mlwe
    {PK₁ SK₁ C₁ K₁ K : Type} (kem₁ : KEM PK₁ SK₁ C₁ K₁)
    (pub₁ : SK₁ → PK₁)
    (pub₂ : DecapsulationKey mlkem1024 mlkem1024Encoding →
      EncapsulationKey mlkem1024 mlkem1024Encoding)
    (combine : PK₁ → EncapsulationKey mlkem1024 mlkem1024Encoding → C₁ →
      Ciphertext mlkem1024 mlkem1024Encoding → K₁ → SharedSecret → K)
    (hFree : CiphertextFreeRider kem₁)
    (adv : StealthScheme.UnlinkAdv
      (PK₁ × EncapsulationKey mlkem1024 mlkem1024Encoding)
      (C₁ × Ciphertext mlkem1024 mlkem1024Encoding))
    (epsilonPrim epsilonKeyIdeal : ℝ)
    (hPrim : ∀ b, primitiveIdealization concreteNTTRingOps mlkem1024Encoding
      mlkem1024Primitives (redAdv₂ kem₁ adv) b ≤ epsilonPrim)
    (hKeyIdeal : ∀ b, keyIdealization concreteNTTRingOps mlkem1024Encoding
      mlkem1024Primitives (redAdv₂ kem₁ adv) mlkem1024CompressedUniformCiphertext b
        ≤ epsilonKeyIdeal) :
    (parallel kem₁ mlkem1024KEM pub₁ pub₂ combine).anonAdvantage adv
      ≤ mlkem1024SprBound (redAdv₂ kem₁ adv) true epsilonPrim epsilonKeyIdeal
        + mlkem1024SprBound (redAdv₂ kem₁ adv) false epsilonPrim epsilonKeyIdeal := by
  calc (parallel kem₁ mlkem1024KEM pub₁ pub₂ combine).anonAdvantage adv
      ≤ mlkem1024KEM.anonAdvantage (redAdv₂ kem₁ adv) :=
        anonAdvantage_parallel_le_of_freeRider₁ kem₁ mlkem1024KEM pub₁ pub₂ combine
          adv hFree
    _ ≤ mlkem1024KEM.sprAdv mlkem1024CompressedUniformCiphertext (redAdv₂ kem₁ adv) true
        + mlkem1024KEM.sprAdv mlkem1024CompressedUniformCiphertext (redAdv₂ kem₁ adv)
          false :=
        anonAdvantage_le_sprAdv mlkem1024KEM mlkem1024CompressedUniformCiphertext
          (redAdv₂ kem₁ adv)
    _ ≤ mlkem1024SprBound (redAdv₂ kem₁ adv) true epsilonPrim epsilonKeyIdeal
        + mlkem1024SprBound (redAdv₂ kem₁ adv) false epsilonPrim epsilonKeyIdeal :=
        add_le_add
          (mlkem1024_sprAdv_le_three_mlwe_compressed (redAdv₂ kem₁ adv) true
            epsilonPrim epsilonKeyIdeal hPrim hKeyIdeal)
          (mlkem1024_sprAdv_le_three_mlwe_compressed (redAdv₂ kem₁ adv) false
            epsilonPrim epsilonKeyIdeal hPrim hKeyIdeal)

/-- The conditional ML-KEM-1024 hybrid bound has simultaneously satisfiable
residual hypotheses: each residual has a common upper bound over the two branches. -/
theorem anonAdvantage_parallel_mlkem1024_le_mlwe_inhabited
    (G PK K : Type) [Inhabited PK] (draw : ProbComp G) (dh : G → PK → G)
    (pub₁ : PK → PK)
    (pub₂ : DecapsulationKey mlkem1024 mlkem1024Encoding →
      EncapsulationKey mlkem1024 mlkem1024Encoding)
    (combine : PK → EncapsulationKey mlkem1024 mlkem1024Encoding → G →
      Ciphertext mlkem1024 mlkem1024Encoding → G → SharedSecret → K)
    (adv : StealthScheme.UnlinkAdv
      (PK × EncapsulationKey mlkem1024 mlkem1024Encoding)
      (G × Ciphertext mlkem1024 mlkem1024Encoding)) :
    ∃ epsilonPrim epsilonKeyIdeal : ℝ,
      (KEM.parallel (dhShapeKEM G PK draw dh) mlkem1024KEM pub₁ pub₂ combine).anonAdvantage
          adv
        ≤ mlkem1024SprBound (KEM.redAdv₂ (dhShapeKEM G PK draw dh) adv) true
            epsilonPrim epsilonKeyIdeal
          + mlkem1024SprBound (KEM.redAdv₂ (dhShapeKEM G PK draw dh) adv) false
            epsilonPrim epsilonKeyIdeal := by
  obtain ⟨p, hp⟩ := Finite.exists_le
    (fun b : Bool => primitiveIdealization concreteNTTRingOps mlkem1024Encoding
      mlkem1024Primitives (KEM.redAdv₂ (dhShapeKEM G PK draw dh) adv) b)
  obtain ⟨k, hk⟩ := Finite.exists_le
    (fun b : Bool => keyIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
      (KEM.redAdv₂ (dhShapeKEM G PK draw dh) adv) mlkem1024CompressedUniformCiphertext b)
  exact ⟨p, k, KEM.anonAdvantage_parallel_mlkem1024_le_mlwe
    (dhShapeKEM G PK draw dh) pub₁ pub₂ combine
    (dhShapeKEM_freeRider G PK draw dh) adv p k hp hk⟩

end KEM

/-- **The hypotheses of `anonAdvantage_parallel_mlkem768_le_mlwe` are jointly
satisfiable.** At a DH-shaped leg 1 (`dhShapeKEM`, whose ciphertext marginal is
`draw` for every recipient) every hypothesis is discharged: the free-rider
condition by `dhShapeKEM_freeRider`, and the two idealization bounds by taking
the common upper bound of each residual over its two branch values. So the conditional bound is not
vacuous through its hypotheses. It does not say the residuals are *small*; that
is the named content of `primitiveIdealization` and `keyIdealization`. -/
theorem anonAdvantage_parallel_mlkem768_le_mlwe_inhabited
    (G PK K : Type) [Inhabited PK] (draw : ProbComp G) (dh : G → PK → G)
    (pub₁ : PK → PK)
    (pub₂ : DecapsulationKey mlkem768 mlkem768Encoding →
      EncapsulationKey mlkem768 mlkem768Encoding)
    (combine : PK → EncapsulationKey mlkem768 mlkem768Encoding → G →
      Ciphertext mlkem768 mlkem768Encoding → G → SharedSecret → K)
    (adv : StealthScheme.UnlinkAdv
      (PK × EncapsulationKey mlkem768 mlkem768Encoding)
      (G × Ciphertext mlkem768 mlkem768Encoding)) :
    ∃ epsilonPrim epsilonKeyIdeal : ℝ,
      (KEM.parallel (dhShapeKEM G PK draw dh) mlkem768KEM pub₁ pub₂ combine).anonAdvantage
          adv
        ≤ KEM.mlkem768SprBound (KEM.redAdv₂ (dhShapeKEM G PK draw dh) adv) true
            epsilonPrim epsilonKeyIdeal
          + KEM.mlkem768SprBound (KEM.redAdv₂ (dhShapeKEM G PK draw dh) adv) false
            epsilonPrim epsilonKeyIdeal := by
  obtain ⟨p, hp⟩ := Finite.exists_le
    (fun b : Bool => primitiveIdealization concreteNTTRingOps mlkem768Encoding
      mlkem768Primitives (KEM.redAdv₂ (dhShapeKEM G PK draw dh) adv) b)
  obtain ⟨k, hk⟩ := Finite.exists_le
    (fun b : Bool => keyIdealization concreteNTTRingOps mlkem768Encoding mlkem768Primitives
      (KEM.redAdv₂ (dhShapeKEM G PK draw dh) adv) mlkem768CompressedUniformCiphertext b)
  exact ⟨p, k, KEM.anonAdvantage_parallel_mlkem768_le_mlwe (dhShapeKEM G PK draw dh) pub₁
    pub₂ combine (dhShapeKEM_freeRider G PK draw dh) adv p k hp hk⟩

end PqStealth
