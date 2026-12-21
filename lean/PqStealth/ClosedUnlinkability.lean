import PqStealth.MLKEM
import PqStealth.SPRTwoHop

/-!
# Closed ML-KEM-768 unlinkability bound

`SPRTwoHop` proves `mlkem768_sprAdv_le_three_mlwe_compressed`; `MLKEM` has
`mlkem768_unlinkAdvantage_le_full_decomposition` and defines `mlkem768KEM`.
This module chains them so the stealth unlinkability advantage is named directly
against the three seeded-MLWE adversaries, the two named primitive idealizations,
and the correctness terms. The encoding term is zero because the simulator is
the compressed-uniform distribution.
-/

open OracleComp OracleSpec MLKEM MLKEM.Concrete

namespace PqStealth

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
  calc (mlkem768StealthScheme auxGen).unlinkAdvantage adv
      ≤ sharedSecretHiding mlkem768KEM auxGen adv true
          + auxKeyIndependence mlkem768KEM auxGen adv
          + (mlkem768KEM.sprAdv mlkem768CompressedUniformCiphertext (adv.cipherOf auxGen) true
            + mlkem768KEM.sprAdv mlkem768CompressedUniformCiphertext (adv.cipherOf auxGen) false)
          + sharedSecretHiding mlkem768KEM auxGen adv false :=
        unlinkAdvantage_ofKEMFull_le_full_decomposition mlkem768KEM auxGen
          mlkem768CompressedUniformCiphertext adv
    _ ≤ sharedSecretHiding mlkem768KEM auxGen adv true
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
        have hT := mlkem768_sprAdv_le_three_mlwe_compressed (adv.cipherOf auxGen) true
          epsilonPrim epsilonKeyIdeal
          (fun b => hPrim b)
          (fun b => hKeyIdeal b)
        have hF := mlkem768_sprAdv_le_three_mlwe_compressed (adv.cipherOf auxGen) false
          epsilonPrim epsilonKeyIdeal
          (fun b => hPrim b)
          (fun b => hKeyIdeal b)
        rw [show mlkem768KeyHopProblem =
            keyHopProblem concreteNTTRingOps mlkem768Encoding mlkem768Primitives from rfl,
          show mlkem768CtHopProblem =
            ctHopProblem concreteNTTRingOps mlkem768Encoding mlkem768Primitives from rfl]
        linarith [hT, hF]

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
  calc (mlkem1024StealthScheme auxGen).unlinkAdvantage adv
      ≤ sharedSecretHiding mlkem1024KEM auxGen adv true
          + auxKeyIndependence mlkem1024KEM auxGen adv
          + (mlkem1024KEM.sprAdv mlkem1024CompressedUniformCiphertext
              (adv.cipherOf auxGen) true
            + mlkem1024KEM.sprAdv mlkem1024CompressedUniformCiphertext
              (adv.cipherOf auxGen) false)
          + sharedSecretHiding mlkem1024KEM auxGen adv false :=
        unlinkAdvantage_ofKEMFull_le_full_decomposition mlkem1024KEM auxGen
          mlkem1024CompressedUniformCiphertext adv
    _ ≤ sharedSecretHiding mlkem1024KEM auxGen adv true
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
        have hT := mlkem1024_sprAdv_le_three_mlwe_compressed (adv.cipherOf auxGen) true
          epsilonPrim epsilonKeyIdeal (fun b => hPrim b) (fun b => hKeyIdeal b)
        have hF := mlkem1024_sprAdv_le_three_mlwe_compressed (adv.cipherOf auxGen) false
          epsilonPrim epsilonKeyIdeal (fun b => hPrim b) (fun b => hKeyIdeal b)
        rw [show mlkem1024KeyHopProblem =
            keyHopProblem concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives from rfl,
          show mlkem1024CtHopProblem =
            ctHopProblem concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives from rfl]
        linarith [hT, hF]

end Closed1024

end Closed

end PqStealth
