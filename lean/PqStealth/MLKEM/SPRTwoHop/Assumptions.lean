import LatticeCrypto.HardnessAssumptions.LearningWithErrors
import PqStealth.KEM.KEMAnonymity.Basic
import PqStealth.MLKEM.SPRTwoHop.Decomposition
import VCVio.ProgramLogic.Tactics

/-!
# Named MLWE assumptions and the three-MLWE bound

Assumption records for the non-MLWE residuals, the key-restoration reduction `keyRestorationAdv`, the bounds `sprAdv_le_mlwe` and `sprAdv_le_three_mlwe`, and an inhabitance witness for the latter's hypotheses.

## Main definitions

* `PqStealth.keyIdealization`: the key-only idealization residue: ideal keys for both recipients
  against real ML-KEM key generation
-/

open OracleComp OracleSpec MLKEM MLKEM.Concrete ENNReal

namespace PqStealth

/-! ## Named assumption records and the per-branch cap

The three non-MLWE residuals become explicit assumption records, and a
`keyRestoration` MLWE reduction is added. -/

section Assumptions

variable {params : Params} (ring : NTTRingOps) (encoding : Encoding params)
  (prims : Primitives params encoding)
variable [DecidableEq encoding.EncodedTHat] [DecidableEq encoding.EncodedU]
  [DecidableEq encoding.EncodedV]
  (adv : StealthScheme.UnlinkAdv (EncapsulationKey params encoding)
    (Ciphertext params encoding))
  (sim : ProbComp (Ciphertext params encoding))

/-- ROM/PRF assumption: the primitive-idealization term is bounded by
`epsilonPrim`. -/
def primitiveIdealizationBound (epsilonPrim : ℝ) : Prop :=
  ∀ b, primitiveIdealization ring encoding prims adv b ≤ epsilonPrim

/-- Compression-and-encoding regularity assumption: `sim` is indistinguishable
from uniform ring elements after compress/encode. -/
def encodingRegularityBound (epsilonEnc : ℝ) : Prop :=
  ∀ b, encodingRegularity ring encoding prims adv sim b ≤ epsilonEnc

/-- **Key-restoration reduction.** With the ciphertext already key-independent
(`sim`), plant the MLWE challenge as recipient `b`'s key and generate the other
recipient's key ideally. Its two games are the ideal-key and uniform-key
branches with a simulated ciphertext (`game0_keyRestorationAdv`,
`game1_keyRestorationAdv`); the remaining distance to real ML-KEM key
generation is `keyIdealization`. -/
def keyRestorationAdv (b : Bool) :
    LearningWithErrors.Adversary (keyHopProblem ring encoding prims) :=
  fun chal => do
    let simCt ← sim
    let pkOther ← idealKeygen ring encoding prims
    adv (if b then pkOther else pkOf encoding chal.1 chal.2)
      (if b then pkOf encoding chal.1 chal.2 else pkOther) simCt

omit [DecidableEq encoding.EncodedTHat] [DecidableEq encoding.EncodedU]
  [DecidableEq encoding.EncodedV] in
/-- **The real branch of `keyRestorationAdv` IS the ideal-key game with a
key-independent ciphertext.** MLWE game 0 is the real distribution
`t̂ = Â·ŝ + ê`, which is `idealKeygen`. -/
theorem game0_keyRestorationAdv (b : Bool) :
    LearningWithErrors.realExperiment (keyHopProblem ring encoding prims)
      (keyRestorationAdv ring encoding prims adv sim b) =
      idealBranch ring encoding prims adv (idealKeygen ring encoding prims)
        (fun _ => sim) b := by
  simp only [LearningWithErrors.realExperiment, LearningWithErrors.distr, keyHopProblem,
    keyRestorationAdv, idealBranch, idealKeygen, bind_assoc, pure_bind]

omit [DecidableEq encoding.EncodedTHat] [DecidableEq encoding.EncodedU]
  [DecidableEq encoding.EncodedV] in
/-- **The uniform branch of `keyRestorationAdv` IS the uniform-key game with a
key-independent ciphertext.** -/
theorem game1_keyRestorationAdv (b : Bool) :
    LearningWithErrors.randomExperiment (keyHopProblem ring encoding prims)
      (keyRestorationAdv ring encoding prims adv sim b) =
      idealBranch ring encoding prims adv (uniformKeygen encoding)
        (fun _ => sim) b := by
  simp only [LearningWithErrors.randomExperiment, LearningWithErrors.uniformDistr, keyHopProblem,
    keyRestorationAdv, idealBranch, uniformKeygen, bind_assoc, pure_bind]

/-- The key-only idealization residue: ideal `(rho, Â·ŝ + ê)` keys for both
recipients against real ML-KEM key generation, with the same key-independent
ciphertext. Like `primitiveIdealization` this is the ROM/PRF step for
`G`/`PRF_η`, restricted to key generation; it is not a lattice term. -/
noncomputable def keyIdealization (b : Bool) : ℝ :=
  (idealBranch ring encoding prims adv (idealKeygen ring encoding prims)
      (fun _ => sim) b).boolDistAdvantage
    (KEM.anonSetup (MLKEM.asKEMScheme ring encoding prims) >>= KEM.simBranch sim adv)

omit [DecidableEq encoding.EncodedTHat] in
/-- **`keyRestoration` is a seeded-MLWE advantage plus `keyIdealization`.**
The uniform-key game hops to the ideal-key game through `keyRestorationAdv`'s
MLWE experiment, and from there to real key generation through the
idealization residue. -/
theorem keyRestoration_le_mlwe_add_keyIdealization (b : Bool) :
    keyRestoration ring encoding prims adv sim b ≤
      (LearningWithErrors.advantage (keyHopProblem ring encoding prims)
        (keyRestorationAdv ring encoding prims adv sim b)).toReal
        + keyIdealization ring encoding prims adv sim b := by
  rw [keyRestoration, keyIdealization, LearningWithErrors.advantage_eq_boolDistAdvantage,
    game0_keyRestorationAdv, game1_keyRestorationAdv]
  set Gu : ProbComp Bool :=
    idealBranch ring encoding prims adv (uniformKeygen encoding) (fun _ => sim) b
  set Gi : ProbComp Bool :=
    idealBranch ring encoding prims adv (idealKeygen ring encoding prims) (fun _ => sim) b
  set Gr : ProbComp Bool :=
    KEM.anonSetup (MLKEM.asKEMScheme ring encoding prims) >>= KEM.simBranch sim adv
  calc ProbComp.boolDistAdvantage Gu Gr
      ≤ ProbComp.boolDistAdvantage Gu Gi + ProbComp.boolDistAdvantage Gi Gr :=
        ProbComp.boolDistAdvantage_triangle _ _ _
    _ = ProbComp.boolDistAdvantage Gi Gu + ProbComp.boolDistAdvantage Gi Gr := by
        rw [show ProbComp.boolDistAdvantage Gu Gi = ProbComp.boolDistAdvantage Gi Gu from
          PFunctor.FreeM.boolDistAdvantage_comm Gu Gi]

/-- The named bound on the whole key-restoration gap; by
`keyRestoration_le_mlwe_add_keyIdealization` it is met by any bound on the
MLWE advantage of `keyRestorationAdv` plus the key-only idealization term. -/
def keyRestorationMLWE (epsilonRestore : ℝ) : Prop :=
  ∀ b, keyRestoration ring encoding prims adv sim b ≤ epsilonRestore

omit [DecidableEq encoding.EncodedTHat] in
/-- **SPR bounded by three MLWE advantages plus the two non-MLWE assumptions.** -/
theorem sprAdv_le_mlwe (b : Bool)
    (epsilonPrim epsilonEnc epsilonRestore : ℝ)
    (hPrim : ∀ b, primitiveIdealization ring encoding prims adv b ≤ epsilonPrim)
    (hEnc : ∀ b, encodingRegularity ring encoding prims adv sim b ≤ epsilonEnc)
    (hRestore : ∀ b, keyRestoration ring encoding prims adv sim b ≤ epsilonRestore) :
    KEM.sprAdv (MLKEM.asKEMScheme ring encoding prims) sim adv b ≤
      epsilonPrim
        + (LearningWithErrors.advantage (keyHopProblem ring encoding prims)
            (keyHopAdv ring encoding prims adv b)).toReal
        + (LearningWithErrors.advantage (ctHopProblem ring encoding prims)
            (ctHopAdv ring encoding prims adv b)).toReal
        + epsilonEnc
        + epsilonRestore := by
  calc
    KEM.sprAdv (MLKEM.asKEMScheme ring encoding prims) sim adv b
      ≤ primitiveIdealization ring encoding prims adv b
          + (LearningWithErrors.advantage (keyHopProblem ring encoding prims)
              (keyHopAdv ring encoding prims adv b)).toReal
          + (LearningWithErrors.advantage (ctHopProblem ring encoding prims)
              (ctHopAdv ring encoding prims adv b)).toReal
          + simulatorGap ring encoding prims adv sim b :=
        sprAdv_le_two_hop_decomposition ring encoding prims adv sim b
    _ ≤ epsilonPrim + _ + _ + (encodingRegularity ring encoding prims adv sim b
          + keyRestoration ring encoding prims adv sim b) := by
        gcongr
        · exact hPrim b
        · exact simulatorGap_le ring encoding prims adv sim b
    _ ≤ epsilonPrim + _ + _ + (epsilonEnc + epsilonRestore) := by
        gcongr
        · exact hEnc b
        · exact hRestore b
    _ = _ := by ring

omit [DecidableEq encoding.EncodedTHat] [DecidableEq encoding.EncodedU]
  [DecidableEq encoding.EncodedV] in
/-- Encoding regularity against the uniform ciphertext simulator `randCt encoding`
is identically zero: that simulator is the ideal game's own distribution. -/
theorem encodingRegularity_randCt (b : Bool) :
    encodingRegularity ring encoding prims adv (randCt encoding) b = 0 := by
  simp only [encodingRegularity, PFunctor.FreeM.boolDistAdvantage]
  simp only [MeasureTheory.Measure.boolDist_self, toReal_zero]

omit [DecidableEq encoding.EncodedTHat] in
/-- **SPR bounded by three explicit MLWE reductions and three named
idealizations.** Unlike `sprAdv_le_mlwe`, the key-restoration term is opened:
its reduction adversary and its remaining key-generation idealization are both
visible in the statement. -/
theorem sprAdv_le_three_mlwe (b : Bool)
    (epsilonPrim epsilonEnc epsilonKeyIdeal : ℝ)
    (hPrim : ∀ b, primitiveIdealization ring encoding prims adv b ≤ epsilonPrim)
    (hEnc : ∀ b, encodingRegularity ring encoding prims adv sim b ≤ epsilonEnc)
    (hKeyIdeal : ∀ b, keyIdealization ring encoding prims adv sim b ≤ epsilonKeyIdeal) :
    KEM.sprAdv (MLKEM.asKEMScheme ring encoding prims) sim adv b ≤
      epsilonPrim
        + (LearningWithErrors.advantage (keyHopProblem ring encoding prims)
            (keyHopAdv ring encoding prims adv b)).toReal
        + (LearningWithErrors.advantage (ctHopProblem ring encoding prims)
            (ctHopAdv ring encoding prims adv b)).toReal
        + epsilonEnc
        + (LearningWithErrors.advantage (keyHopProblem ring encoding prims)
            (keyRestorationAdv ring encoding prims adv sim b)).toReal
        + epsilonKeyIdeal := by
  calc
    KEM.sprAdv (MLKEM.asKEMScheme ring encoding prims) sim adv b
      ≤ primitiveIdealization ring encoding prims adv b
          + (LearningWithErrors.advantage (keyHopProblem ring encoding prims)
              (keyHopAdv ring encoding prims adv b)).toReal
          + (LearningWithErrors.advantage (ctHopProblem ring encoding prims)
              (ctHopAdv ring encoding prims adv b)).toReal
          + simulatorGap ring encoding prims adv sim b :=
        sprAdv_le_two_hop_decomposition ring encoding prims adv sim b
    _ ≤ primitiveIdealization ring encoding prims adv b
          + (LearningWithErrors.advantage (keyHopProblem ring encoding prims)
              (keyHopAdv ring encoding prims adv b)).toReal
          + (LearningWithErrors.advantage (ctHopProblem ring encoding prims)
              (ctHopAdv ring encoding prims adv b)).toReal
          + (encodingRegularity ring encoding prims adv sim b
            + keyRestoration ring encoding prims adv sim b) := by
        gcongr
        exact simulatorGap_le ring encoding prims adv sim b
    _ ≤ primitiveIdealization ring encoding prims adv b
          + (LearningWithErrors.advantage (keyHopProblem ring encoding prims)
              (keyHopAdv ring encoding prims adv b)).toReal
          + (LearningWithErrors.advantage (ctHopProblem ring encoding prims)
              (ctHopAdv ring encoding prims adv b)).toReal
          + (encodingRegularity ring encoding prims adv sim b
            + ((LearningWithErrors.advantage (keyHopProblem ring encoding prims)
                (keyRestorationAdv ring encoding prims adv sim b)).toReal
              + keyIdealization ring encoding prims adv sim b)) := by
        gcongr
        exact keyRestoration_le_mlwe_add_keyIdealization ring encoding prims adv sim b
    _ ≤ epsilonPrim
          + (LearningWithErrors.advantage (keyHopProblem ring encoding prims)
              (keyHopAdv ring encoding prims adv b)).toReal
          + (LearningWithErrors.advantage (ctHopProblem ring encoding prims)
              (ctHopAdv ring encoding prims adv b)).toReal
          + (epsilonEnc
            + ((LearningWithErrors.advantage (keyHopProblem ring encoding prims)
                (keyRestorationAdv ring encoding prims adv sim b)).toReal
              + epsilonKeyIdeal)) := by
        gcongr
        · exact hPrim b
        · exact hEnc b
        · exact hKeyIdeal b
    _ = _ := by ring

omit [DecidableEq encoding.EncodedTHat] in
/-- **SPR bounded by three explicit MLWE reductions against the uniform ciphertext
simulator.** The encoding-regularity residual vanishes, so only the primitive and
key-idealization terms remain. -/
theorem sprAdv_le_three_mlwe_randCt (b : Bool)
    (epsilonPrim epsilonKeyIdeal : ℝ)
    (hPrim : ∀ b, primitiveIdealization ring encoding prims adv b ≤ epsilonPrim)
    (hKeyIdeal : ∀ b, keyIdealization ring encoding prims adv (randCt encoding) b
      ≤ epsilonKeyIdeal) :
    KEM.sprAdv (MLKEM.asKEMScheme ring encoding prims) (randCt encoding) adv b ≤
      epsilonPrim
        + (LearningWithErrors.advantage (keyHopProblem ring encoding prims)
            (keyHopAdv ring encoding prims adv b)).toReal
        + (LearningWithErrors.advantage (ctHopProblem ring encoding prims)
            (ctHopAdv ring encoding prims adv b)).toReal
        + (LearningWithErrors.advantage (keyHopProblem ring encoding prims)
            (keyRestorationAdv ring encoding prims adv (randCt encoding) b)).toReal
        + epsilonKeyIdeal := by
  have h := sprAdv_le_three_mlwe ring encoding prims adv (randCt encoding) b epsilonPrim 0
    epsilonKeyIdeal hPrim (fun b => (encodingRegularity_randCt ring encoding prims adv b).le)
    hKeyIdeal
  linarith

omit [DecidableEq encoding.EncodedTHat] in
/-- The three hypotheses of `sprAdv_le_three_mlwe` are jointly inhabitable:
bound each residual by a single value that dominates both `Bool` branches. This
prevents the conditional bound from being vacuous. -/
theorem sprAdv_le_three_mlwe_hypotheses_inhabited :
    ∃ epsilonPrim epsilonEnc epsilonKeyIdeal : ℝ,
      (∀ b, primitiveIdealization ring encoding prims adv b ≤ epsilonPrim)
        ∧ (∀ b, encodingRegularity ring encoding prims adv sim b ≤ epsilonEnc)
        ∧ (∀ b, keyIdealization ring encoding prims adv sim b ≤ epsilonKeyIdeal) := by
  obtain ⟨p, hp⟩ := Finite.exists_le
    (fun b : Bool => primitiveIdealization ring encoding prims adv b)
  obtain ⟨e, he⟩ := Finite.exists_le
    (fun b : Bool => encodingRegularity ring encoding prims adv sim b)
  obtain ⟨k, hk⟩ := Finite.exists_le
    (fun b : Bool => keyIdealization ring encoding prims adv sim b)
  exact ⟨p, e, k, hp, he, hk⟩

end Assumptions

end PqStealth
