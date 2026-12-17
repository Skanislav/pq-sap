import PqStealth.HybridKEM
import PqStealth.SPRTwoHop

/-!
# A parallel hybrid's ciphertext anonymity, down to MLWE

`HybridKEM` bounds a parallel hybrid's ANO-CPA advantage by its legs' advantages
(`anonAdvantage_parallel_le_of_freeRider₁`: if leg 1's ciphertext does not depend
on the recipient, the hybrid is bounded by leg 2 against the reduction adversary
`redAdv₂`). `AnonymityFromSPR` and `SPRTwoHop` bound a single ML-KEM-768
ciphertext's anonymity by named MLWE advantages. This module composes the two.

No `ε` appears. The conclusion is a sum of concrete quantities: the three seeded
MLWE advantages of the hop adversaries built from `redAdv₂ kem₁ adv`, and the two
named idealization terms. So, unlike a `∀ adv, Adv adv ≤ ε` assumption (which `KEMProfile` used to
have and no longer does), it does not quantify over unbounded adversaries and is not
vacuous.

## Scope

* **ANO-CPA only.** No decapsulation oracle; no CCA hybrid is proved.
* **Leg 1 must be a free rider** (`CiphertextFreeRider`): its ciphertext is
  distributed independently of the recipient, as for a plain DH ephemeral key.
  Leg 2 is ML-KEM-768 and carries all of the bound.
* **Reduction cost.** The adversary in the bound is `redAdv₂ kem₁ adv`, which
  samples leg 1's keys and encapsulates itself; it is a different, costlier
  adversary than `adv`. The `ProbComp` model has no cost measure, so "costlier"
  is documented, not proved.
* The two idealization terms (`primitiveIdealization`, `keyIdealization`) are
  the named residuals of `SPRTwoHop`; they are hypotheses bounded by `εPrim` and
  `εKeyIdeal`, exactly as there.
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
(`CiphertextFreeRider`, e.g. a DH ephemeral key) and leg 2 ML-KEM-768, combined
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

end KEM

/-- **The hypotheses of `anonAdvantage_parallel_mlkem768_le_mlwe` are jointly
satisfiable.** At a DH-shaped leg 1 (`dhShapeKEM`, whose ciphertext marginal is
`draw` for every recipient) every hypothesis is discharged: the free-rider
condition by `dhShapeKEM_freeRider`, and the two idealization bounds by taking
the maximum of each residual's two branch values. So the conditional bound is not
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
  refine ⟨max (primitiveIdealization concreteNTTRingOps mlkem768Encoding
        mlkem768Primitives (KEM.redAdv₂ (dhShapeKEM G PK draw dh) adv) false)
      (primitiveIdealization concreteNTTRingOps mlkem768Encoding
        mlkem768Primitives (KEM.redAdv₂ (dhShapeKEM G PK draw dh) adv) true),
    max (keyIdealization concreteNTTRingOps mlkem768Encoding mlkem768Primitives
        (KEM.redAdv₂ (dhShapeKEM G PK draw dh) adv)
        mlkem768CompressedUniformCiphertext false)
      (keyIdealization concreteNTTRingOps mlkem768Encoding mlkem768Primitives
        (KEM.redAdv₂ (dhShapeKEM G PK draw dh) adv)
        mlkem768CompressedUniformCiphertext true), ?_⟩
  refine KEM.anonAdvantage_parallel_mlkem768_le_mlwe (dhShapeKEM G PK draw dh) pub₁
    pub₂ combine (dhShapeKEM_freeRider G PK draw dh) adv _ _ ?_ ?_
  · intro b
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  · intro b
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _

end PqStealth
