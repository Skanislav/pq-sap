import LatticeCrypto.HardnessAssumptions.LearningWithErrors
import PqStealth.KEM.KEMAnonymity.Oracle
import PqStealth.KEM.KEMAnonymity.Runtime
import PqStealth.KEM.KEMAnonymity.SPRReduction
import PqStealth.MLKEM.SPRTwoHop.Assumptions
import VCVio.ProgramLogic.Tactics

/-!
# SPR two-hop bounds at ML-KEM-768 and ML-KEM-1024

The generic bounds instantiated at the legacy 768 and active 1024 parameter sets, and the
legacy ML-KEM-768 ANO-CCA bound.

## Main statements

* `PqStealth.mlkem768_ANO_CCA_Advantage_le_sprTerms`: legacy ML-KEM-768 ANO-CCA advantage is at
  most SPR(true) + SPR(false) against the compressed-uniform simulator
-/

open OracleComp OracleSpec MLKEM MLKEM.Concrete ENNReal

namespace PqStealth

/-! ## At ML-KEM-768 -/

section Mlkem768

variable (adv768 : StealthScheme.UnlinkAdv (EncapsulationKey mlkem768 mlkem768Encoding)
  (Ciphertext mlkem768 mlkem768Encoding))

/-- The key hop at ML-KEM-768: `t̂ = Â·ŝ + ê` against uniform, over the matrix
`SampleNTT` expands from `rho`. -/
def mlkem768KeyHopProblem :
    LearningWithErrors.Problem Seed32 (TqVec mlkem768.k) (TqVec mlkem768.k) :=
  keyHopProblem concreteNTTRingOps mlkem768Encoding mlkem768Primitives

/-- The ciphertext hop at ML-KEM-768: `(u, v)` against uniform, secret `ŷ`, over
`[Âᵀ | t̂ᵀ]`. -/
def mlkem768CtHopProblem :
    LearningWithErrors.Problem (Seed32 × TqVec mlkem768.k) (TqVec mlkem768.k)
      (RqVec mlkem768.k × Rq) :=
  ctHopProblem concreteNTTRingOps mlkem768Encoding mlkem768Primitives

/-- **The SPR term of the ML-KEM-768 unlinkability decomposition, opened up.**
Two of the four terms are decision-MLWE advantages of explicit reduction
adversaries; the other two are named and unbounded here. -/
theorem mlkem768_sprAdv_le_two_hop_decomposition (b : Bool) :
    mlkem768KEM.sprAdv mlkem768CompressedUniformCiphertext adv768 b ≤
      primitiveIdealization concreteNTTRingOps mlkem768Encoding mlkem768Primitives adv768 b
        + (LearningWithErrors.advantage mlkem768KeyHopProblem
            (keyHopAdv concreteNTTRingOps mlkem768Encoding mlkem768Primitives adv768 b)).toReal
        + (LearningWithErrors.advantage mlkem768CtHopProblem
            (ctHopAdv concreteNTTRingOps mlkem768Encoding mlkem768Primitives adv768 b)).toReal
        + simulatorGap concreteNTTRingOps mlkem768Encoding mlkem768Primitives adv768
            mlkem768CompressedUniformCiphertext b :=
  sprAdv_le_two_hop_decomposition concreteNTTRingOps mlkem768Encoding mlkem768Primitives adv768
    mlkem768CompressedUniformCiphertext b

end Mlkem768

/-! ## Active schemeId-3 ML-KEM-1024 specialization

These are generic two-hop statements instantiated at the active target's
ML-KEM-1024 parameter set. They do not establish a KEM IND-CPA-to-MLWE theorem
or any concrete failure bound. -/

section Mlkem1024Reference

variable (adv1024 : StealthScheme.UnlinkAdv
  (EncapsulationKey mlkem1024 mlkem1024Encoding)
  (Ciphertext mlkem1024 mlkem1024Encoding))

/-- Seeded-MLWE key-hop problem for the active ML-KEM-1024 target. -/
def mlkem1024KeyHopProblem :
    LearningWithErrors.Problem Seed32 (TqVec mlkem1024.k) (TqVec mlkem1024.k) :=
  keyHopProblem concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives

/-- Seeded-MLWE ciphertext-hop problem for the active ML-KEM-1024 target. -/
def mlkem1024CtHopProblem :
    LearningWithErrors.Problem (Seed32 × TqVec mlkem1024.k) (TqVec mlkem1024.k)
      (RqVec mlkem1024.k × Rq) :=
  ctHopProblem concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives

/-- Generic SPR decomposition for the active ML-KEM-1024 target. Primitive and
simulator residuals remain explicit and unbounded. -/
theorem mlkem1024_sprAdv_le_two_hop_decomposition (b : Bool) :
    mlkem1024KEM.sprAdv mlkem1024CompressedUniformCiphertext adv1024 b ≤
      primitiveIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives adv1024 b
        + (LearningWithErrors.advantage mlkem1024KeyHopProblem
            (keyHopAdv concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives adv1024 b)).toReal
        + (LearningWithErrors.advantage mlkem1024CtHopProblem
            (ctHopAdv concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives adv1024 b)).toReal
        + simulatorGap concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives adv1024
            mlkem1024CompressedUniformCiphertext b :=
  sprAdv_le_two_hop_decomposition concreteNTTRingOps mlkem1024Encoding
    mlkem1024Primitives adv1024 mlkem1024CompressedUniformCiphertext b

end Mlkem1024Reference

section Mlkem768Closed

variable (adv768 : StealthScheme.UnlinkAdv (EncapsulationKey mlkem768 mlkem768Encoding)
  (Ciphertext mlkem768 mlkem768Encoding))

/-- Against `mlkem768CompressedUniformCiphertext`, the encoding-regularity
residual is identically zero because the simulator is the final ideal game's
own `randCt` distribution. -/
theorem encodingRegularity_mlkem768CompressedUniformCiphertext (b : Bool) :
    encodingRegularity concreteNTTRingOps mlkem768Encoding mlkem768Primitives adv768
      mlkem768CompressedUniformCiphertext b = 0 :=
  encodingRegularity_randCt concreteNTTRingOps mlkem768Encoding mlkem768Primitives adv768 b

/-- **ML-KEM-768 SPR against the compressed-uniform simulator.** FIPS 203
compression makes a uniform-byte simulator observably different, so this exact
ideal-game simulator removes the encoding residual rather than assuming it
small. The remaining non-MLWE terms are the two explicit primitive
idealizations. -/
theorem mlkem768_sprAdv_le_three_mlwe_compressed (b : Bool)
    (epsilonPrim epsilonKeyIdeal : ℝ)
    (hPrim : ∀ b, primitiveIdealization concreteNTTRingOps mlkem768Encoding
      mlkem768Primitives adv768 b ≤ epsilonPrim)
    (hKeyIdeal : ∀ b, keyIdealization concreteNTTRingOps mlkem768Encoding
      mlkem768Primitives adv768 mlkem768CompressedUniformCiphertext b ≤ epsilonKeyIdeal) :
    mlkem768KEM.sprAdv mlkem768CompressedUniformCiphertext adv768 b ≤
      epsilonPrim
        + (LearningWithErrors.advantage
            (keyHopProblem concreteNTTRingOps mlkem768Encoding mlkem768Primitives)
            (keyHopAdv concreteNTTRingOps mlkem768Encoding mlkem768Primitives adv768 b)).toReal
        + (LearningWithErrors.advantage
            (ctHopProblem concreteNTTRingOps mlkem768Encoding mlkem768Primitives)
            (ctHopAdv concreteNTTRingOps mlkem768Encoding mlkem768Primitives adv768 b)).toReal
        + (LearningWithErrors.advantage
            (keyHopProblem concreteNTTRingOps mlkem768Encoding mlkem768Primitives)
            (keyRestorationAdv concreteNTTRingOps mlkem768Encoding mlkem768Primitives adv768
              mlkem768CompressedUniformCiphertext b)).toReal
        + epsilonKeyIdeal := by
  exact sprAdv_le_three_mlwe_randCt concreteNTTRingOps mlkem768Encoding mlkem768Primitives
    adv768 b epsilonPrim epsilonKeyIdeal hPrim hKeyIdeal

end Mlkem768Closed

/-! ## Active schemeId-3 ML-KEM-1024 SPR capstone -/

section Mlkem1024Closed

variable (adv1024 : StealthScheme.UnlinkAdv
  (EncapsulationKey mlkem1024 mlkem1024Encoding)
  (Ciphertext mlkem1024 mlkem1024Encoding))

/-- The compressed-uniform simulator is the final ideal game's own
`randCt` distribution, so its encoding-regularity residual is zero. -/
theorem encodingRegularity_mlkem1024CompressedUniformCiphertext (b : Bool) :
    encodingRegularity concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives adv1024
      mlkem1024CompressedUniformCiphertext b = 0 :=
  encodingRegularity_randCt concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives adv1024 b

/-- Three seeded-MLWE advantages bound the SPR term for the active ML-KEM-1024
target, conditional on explicit primitive-idealization and key-idealization
bounds. No concrete 1024 security or failure bound is asserted. -/
theorem mlkem1024_sprAdv_le_three_mlwe_compressed (b : Bool)
    (epsilonPrim epsilonKeyIdeal : ℝ)
    (hPrim : ∀ b, primitiveIdealization concreteNTTRingOps mlkem1024Encoding
      mlkem1024Primitives adv1024 b ≤ epsilonPrim)
    (hKeyIdeal : ∀ b, keyIdealization concreteNTTRingOps mlkem1024Encoding
      mlkem1024Primitives adv1024 mlkem1024CompressedUniformCiphertext b ≤ epsilonKeyIdeal) :
    mlkem1024KEM.sprAdv mlkem1024CompressedUniformCiphertext adv1024 b ≤
      epsilonPrim
        + (LearningWithErrors.advantage
            (keyHopProblem concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives)
            (keyHopAdv concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives adv1024 b)).toReal
        + (LearningWithErrors.advantage
            (ctHopProblem concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives)
            (ctHopAdv concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives adv1024 b)).toReal
        + (LearningWithErrors.advantage
            (keyHopProblem concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives)
            (keyRestorationAdv concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives adv1024
              mlkem1024CompressedUniformCiphertext b)).toReal
        + epsilonKeyIdeal := by
  exact sprAdv_le_three_mlwe_randCt concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
    adv1024 b epsilonPrim epsilonKeyIdeal hPrim hKeyIdeal

end Mlkem1024Closed


/-! ## The deployed-adversary (ANO-CCA) bound at ML-KEM-768

`PqStealth.KEM.ANO_CCA_Advantage_le_of_spr_full` bounds a *decap-querying*
adversary's ANO-CCA advantage by the two per-branch SPR terms. At the concrete
ML-KEM-768 instance the runtime-coherence bundle discharges at `probComp`
(`probComp_heval_*`, `probComp_hnf`), so this is assumption-free wiring: no
instance hypotheses, no `sorry`. The SPR terms themselves are the
open-but-named quantities here — bounded for the CPA context by
`sprAdv_le_three_mlwe_compressed` above; their CCA-context refinement is open: `SPRCCA`
restates each as an SPR-CCA advantage (Xagawa, ePrint 2021/1323, Def. 2.9) of a named
reduction, and Xagawa's Theorem 4.1 is the paper bound for the SXY shape FIPS 203
instantiates, up to deriving `K` and `r` from one hash of `m ‖ H(ek)` (quantum ROM, not
machine-checked). -/

/-- **The ML-KEM-768 ANO-CCA bound for the full deployed adversary**: any
adversary with live Bool-keyed decapsulation oracles has advantage at most
SPR(true) + SPR(false) against the compressed-uniform simulator — the concrete
instantiation of `KEM.ANO_CCA_Advantage_le_of_spr_full` with every coherence
hypothesis discharged. -/
theorem mlkem768_ANO_CCA_Advantage_le_sprTerms
    (adv : KEM.ANO_CCA_Adversary unifSpec
      (EncapsulationKey mlkem768 mlkem768Encoding)
      (Ciphertext mlkem768 mlkem768Encoding) SharedSecret) :
    KEM.ANO_CCA_Advantage mlkem768KEM ProbCompRuntime.probComp adv ≤
      KEM.ANO_SPR_Term mlkem768KEM ProbCompRuntime.probComp adv
        mlkem768CompressedUniformCiphertext true
      + KEM.ANO_SPR_Term mlkem768KEM ProbCompRuntime.probComp adv
        mlkem768CompressedUniformCiphertext false :=
  KEM.ANO_CCA_Advantage_le_of_spr_full mlkem768KEM ProbCompRuntime.probComp adv
    mlkem768CompressedUniformCiphertext
    probComp_heval_pure probComp_heval_bind probComp_heval_liftProbComp probComp_hnf
    (le_refl _) (le_refl _)

end PqStealth
