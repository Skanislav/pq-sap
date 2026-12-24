import PqStealth.KEM.KEMAnonymity.StealthScheme
import PqStealth.MLKEM.MLKEM
import PqStealth.MLKEM.SPRTwoHop.Assumptions
import PqStealth.MLKEM.SPRTwoHop.Decomposition
import PqStealth.MLKEM.SPRTwoHop.Hops
import PqStealth.MLKEM.SPRTwoHop.Instances

/-!
# Closed ML-KEM unlinkability bounds (legacy 768, active 1024)

`SPRTwoHop` proves `mlkem768_sprAdv_le_three_mlwe_compressed` and its 1024
counterpart; `MLKEM` has `mlkem768_unlinkAdvantage_le_full_decomposition` and
defines `mlkem768KEM` and `mlkem1024KEM`. This module chains them so the stealth
unlinkability advantage is named directly against the three seeded-MLWE
adversaries per branch and the two named primitive idealizations. The encoding
term is zero because the simulator is the compressed-uniform distribution.

These are ML-KEM-only results (`StealthScheme.ofKEMFull` with an arbitrary
`auxGen`), not the ECDH + ML-KEM scheme-3 hybrid. The two shared-secret-hiding
terms (the ML-KEM IND-CPA advantages) and `auxKeyIndependence` remain unreduced
raw advantages.

## Main statements

* `PqStealth.mlkem768_unlinkAdvantage_le_three_mlwe_compressed`: legacy ML-KEM-768 unlinkability
  bound: named MLWE reductions plus primitive and key-generation idealization epsilons
* `PqStealth.mlkem1024_unlinkAdvantage_le_three_mlwe_compressed`: active ML-KEM-1024 passive
  unlinkability bound; primitive and key idealization residuals remain explicit
-/

open OracleComp OracleSpec MLKEM MLKEM.Concrete

namespace PqStealth

section Generic

variable {params : Params} (ring : NTTRingOps) (encoding : Encoding params)
  (prims : Primitives params encoding)
variable [DecidableEq encoding.EncodedTHat] [DecidableEq encoding.EncodedU]
  [DecidableEq encoding.EncodedV]
  {Aux : Type} [DecidableEq Aux]
  (auxGen : SharedSecret → EncapsulationKey params encoding → Aux)
  (adv : StealthScheme.UnlinkAdv (EncapsulationKey params encoding)
    (Ciphertext params encoding × Aux))

omit [DecidableEq encoding.EncodedTHat] in
/-- **Active closed passive unlinkability, generic in the ML-KEM parameter set.**
The bound exposes the two shared-secret-hiding terms, auxiliary-key independence,
and three seeded-MLWE advantages in each branch, against the uniform-ciphertext
simulator `randCt encoding`. -/
theorem unlinkAdvantage_le_three_mlwe_randCt
    (epsilonPrim epsilonKeyIdeal : ℝ)
    (hPrim : ∀ b : Bool, primitiveIdealization ring encoding prims (adv.cipherOf auxGen) b
      ≤ epsilonPrim)
    (hKeyIdeal : ∀ b : Bool, keyIdealization ring encoding prims (adv.cipherOf auxGen)
      (randCt encoding) b ≤ epsilonKeyIdeal) :
    (StealthScheme.ofKEMFull (MLKEM.asKEMScheme ring encoding prims) auxGen).unlinkAdvantage
        adv ≤
      sharedSecretHiding (MLKEM.asKEMScheme ring encoding prims) auxGen adv true
      + auxKeyIndependence (MLKEM.asKEMScheme ring encoding prims) auxGen adv
      + sharedSecretHiding (MLKEM.asKEMScheme ring encoding prims) auxGen adv false
      + (2 * epsilonPrim
          + 2 * epsilonKeyIdeal
          + (LearningWithErrors.advantage (keyHopProblem ring encoding prims)
              (keyHopAdv ring encoding prims (adv.cipherOf auxGen) true)).toReal
          + (LearningWithErrors.advantage (ctHopProblem ring encoding prims)
              (ctHopAdv ring encoding prims (adv.cipherOf auxGen) true)).toReal
          + (LearningWithErrors.advantage (keyHopProblem ring encoding prims)
              (keyRestorationAdv ring encoding prims (adv.cipherOf auxGen) (randCt encoding)
                true)).toReal
          + (LearningWithErrors.advantage (keyHopProblem ring encoding prims)
              (keyHopAdv ring encoding prims (adv.cipherOf auxGen) false)).toReal
          + (LearningWithErrors.advantage (ctHopProblem ring encoding prims)
              (ctHopAdv ring encoding prims (adv.cipherOf auxGen) false)).toReal
          + (LearningWithErrors.advantage (keyHopProblem ring encoding prims)
              (keyRestorationAdv ring encoding prims (adv.cipherOf auxGen) (randCt encoding)
                false)).toReal) := by
  have hdec := unlinkAdvantage_ofKEMFull_le_full_decomposition
    (MLKEM.asKEMScheme ring encoding prims) auxGen (randCt encoding) adv
  have hT := sprAdv_le_three_mlwe_randCt ring encoding prims (adv.cipherOf auxGen) true
    epsilonPrim epsilonKeyIdeal hPrim hKeyIdeal
  have hF := sprAdv_le_three_mlwe_randCt ring encoding prims (adv.cipherOf auxGen) false
    epsilonPrim epsilonKeyIdeal hPrim hKeyIdeal
  linarith [hdec, hT, hF]

end Generic

section Closed

variable {Aux : Type} [DecidableEq Aux]
  (auxGen : SharedSecret → EncapsulationKey mlkem768 mlkem768Encoding → Aux)
  (adv : StealthScheme.UnlinkAdv (EncapsulationKey mlkem768 mlkem768Encoding)
    (Ciphertext mlkem768 mlkem768Encoding × Aux))

/-- **ML-KEM-768 unlinkability, SPR terms opened against the compressed-uniform
simulator.** Both `sprAdv` terms are replaced by their named MLWE reductions:
one `keyHopAdv` and one `ctHopAdv` per branch, plus one `keyRestorationAdv` per
branch, plus the primitive and key-generation idealization epsilons. The encoding
term is zero by `encodingRegularity_mlkem768CompressedUniformCiphertext`.
The remaining non-MLWE terms are `epsilonPrim` and `epsilonKeyIdeal`, the
explicit FIPS primitive idealizations. -/
theorem mlkem768_unlinkAdvantage_le_three_mlwe_compressed
    (epsilonPrim epsilonKeyIdeal : ℝ)
    (hPrim : ∀ b : Bool, primitiveIdealization concreteNTTRingOps mlkem768Encoding
      mlkem768Primitives (adv.cipherOf auxGen) b ≤ epsilonPrim)
    (hKeyIdeal : ∀ b : Bool, keyIdealization concreteNTTRingOps mlkem768Encoding
      mlkem768Primitives (adv.cipherOf auxGen) mlkem768CompressedUniformCiphertext b
        ≤ epsilonKeyIdeal) :
    (mlkem768StealthScheme auxGen).unlinkAdvantage adv ≤
      sharedSecretHiding mlkem768KEM auxGen adv true
      + auxKeyIndependence mlkem768KEM auxGen adv
      + sharedSecretHiding mlkem768KEM auxGen adv false
      + (2 * epsilonPrim
          + 2 * epsilonKeyIdeal
          + (LearningWithErrors.advantage mlkem768KeyHopProblem
              (keyHopAdv concreteNTTRingOps mlkem768Encoding mlkem768Primitives
                (adv.cipherOf auxGen) true)).toReal
          + (LearningWithErrors.advantage mlkem768CtHopProblem
              (ctHopAdv concreteNTTRingOps mlkem768Encoding mlkem768Primitives
                (adv.cipherOf auxGen) true)).toReal
          + (LearningWithErrors.advantage mlkem768KeyHopProblem
              (keyRestorationAdv concreteNTTRingOps mlkem768Encoding mlkem768Primitives
                (adv.cipherOf auxGen) mlkem768CompressedUniformCiphertext true)).toReal
          + (LearningWithErrors.advantage mlkem768KeyHopProblem
              (keyHopAdv concreteNTTRingOps mlkem768Encoding mlkem768Primitives
                (adv.cipherOf auxGen) false)).toReal
          + (LearningWithErrors.advantage mlkem768CtHopProblem
              (ctHopAdv concreteNTTRingOps mlkem768Encoding mlkem768Primitives
                (adv.cipherOf auxGen) false)).toReal
          + (LearningWithErrors.advantage mlkem768KeyHopProblem
              (keyRestorationAdv concreteNTTRingOps mlkem768Encoding mlkem768Primitives
                (adv.cipherOf auxGen) mlkem768CompressedUniformCiphertext false)).toReal) := by
  exact unlinkAdvantage_le_three_mlwe_randCt concreteNTTRingOps mlkem768Encoding
    mlkem768Primitives auxGen adv epsilonPrim epsilonKeyIdeal hPrim hKeyIdeal

/-! ## Active ML-KEM-1024 closed unlinkability -/

section Closed1024

variable {Aux : Type} [DecidableEq Aux]
  (auxGen : SharedSecret → EncapsulationKey mlkem1024 mlkem1024Encoding → Aux)
  (adv : StealthScheme.UnlinkAdv (EncapsulationKey mlkem1024 mlkem1024Encoding)
    (Ciphertext mlkem1024 mlkem1024Encoding × Aux))

/-- **Active ML-KEM-1024 closed passive unlinkability.** The bound exposes the
two shared-secret-hiding terms, auxiliary-key independence, and three seeded-MLWE
advantages in each branch. The compressed-uniform simulator has zero encoding
regularity; primitive and key idealization residuals remain explicit. -/
theorem mlkem1024_unlinkAdvantage_le_three_mlwe_compressed
    (epsilonPrim epsilonKeyIdeal : ℝ)
    (hPrim : ∀ b : Bool, primitiveIdealization concreteNTTRingOps mlkem1024Encoding
      mlkem1024Primitives (adv.cipherOf auxGen) b ≤ epsilonPrim)
    (hKeyIdeal : ∀ b : Bool, keyIdealization concreteNTTRingOps mlkem1024Encoding
      mlkem1024Primitives (adv.cipherOf auxGen) mlkem1024CompressedUniformCiphertext b
        ≤ epsilonKeyIdeal) :
    (mlkem1024StealthScheme auxGen).unlinkAdvantage adv ≤
      sharedSecretHiding mlkem1024KEM auxGen adv true
      + auxKeyIndependence mlkem1024KEM auxGen adv
      + sharedSecretHiding mlkem1024KEM auxGen adv false
      + (2 * epsilonPrim
          + 2 * epsilonKeyIdeal
          + (LearningWithErrors.advantage mlkem1024KeyHopProblem
              (keyHopAdv concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
                (adv.cipherOf auxGen) true)).toReal
          + (LearningWithErrors.advantage mlkem1024CtHopProblem
              (ctHopAdv concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
                (adv.cipherOf auxGen) true)).toReal
          + (LearningWithErrors.advantage mlkem1024KeyHopProblem
              (keyRestorationAdv concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
                (adv.cipherOf auxGen) mlkem1024CompressedUniformCiphertext true)).toReal
          + (LearningWithErrors.advantage mlkem1024KeyHopProblem
              (keyHopAdv concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
                (adv.cipherOf auxGen) false)).toReal
          + (LearningWithErrors.advantage mlkem1024CtHopProblem
              (ctHopAdv concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
                (adv.cipherOf auxGen) false)).toReal
          + (LearningWithErrors.advantage mlkem1024KeyHopProblem
              (keyRestorationAdv concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
                (adv.cipherOf auxGen) mlkem1024CompressedUniformCiphertext false)).toReal) := by
  exact unlinkAdvantage_le_three_mlwe_randCt concreteNTTRingOps mlkem1024Encoding
    mlkem1024Primitives auxGen adv epsilonPrim epsilonKeyIdeal hPrim hKeyIdeal

omit [DecidableEq Aux] in
/-- Inhabitance witness for the hypotheses of
`mlkem1024_unlinkAdvantage_le_three_mlwe_compressed`: the idealization bounds are
satisfiable, so the capstone is not vacuous. -/
theorem mlkem1024_unlinkAdvantage_le_three_mlwe_compressed_hypotheses_inhabited :
    ∃ epsilonPrim epsilonKeyIdeal : ℝ,
      (∀ b : Bool, primitiveIdealization concreteNTTRingOps mlkem1024Encoding
        mlkem1024Primitives (adv.cipherOf auxGen) b ≤ epsilonPrim) ∧
      (∀ b : Bool, keyIdealization concreteNTTRingOps mlkem1024Encoding
        mlkem1024Primitives (adv.cipherOf auxGen) mlkem1024CompressedUniformCiphertext b
          ≤ epsilonKeyIdeal) := by
  obtain ⟨p, hp⟩ := Finite.exists_le
    (fun b : Bool => primitiveIdealization concreteNTTRingOps mlkem1024Encoding
      mlkem1024Primitives (adv.cipherOf auxGen) b)
  obtain ⟨k, hk⟩ := Finite.exists_le
    (fun b : Bool => keyIdealization concreteNTTRingOps mlkem1024Encoding
      mlkem1024Primitives (adv.cipherOf auxGen) mlkem1024CompressedUniformCiphertext b)
  exact ⟨p, k, hp, hk⟩

end Closed1024

end Closed

end PqStealth
