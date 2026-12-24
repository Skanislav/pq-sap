import LatticeCrypto.HardnessAssumptions.LearningWithErrors
import PqStealth.KEM.KEMAnonymity.Basic
import PqStealth.MLKEM.SPRTwoHop.Hops
import VCVio.ProgramLogic.Tactics

/-!
# SPR two-hop decomposition

The real anonymity branch reordered into the idealized games' draw order, the four named terms of
the two-hop bound, and the bound itself.

## Main definitions

* `PqStealth.primitiveIdealization`: the gap between the reordered real ML-KEM anonymity branch
  and its idealized form
* `PqStealth.simulatorGap`: the gap between the last idealized game and the SPR simulator
* `PqStealth.encodingRegularity`: the encoding half of `simulatorGap`, with the keys fixed
* `PqStealth.keyRestoration`: the key half of `simulatorGap`: restoring the honest key
  distribution

## Main statements

* `PqStealth.sprAdv_le_two_hop_decomposition`: per-branch SPR advantage is bounded by primitive
  idealization, two decision-MLWE advantages and the simulator gap
-/

open OracleComp OracleSpec MLKEM MLKEM.Concrete ENNReal

namespace PqStealth

variable {params : Params} (ring : NTTRingOps) (encoding : Encoding params)
  (prims : Primitives params encoding)

variable (adv : StealthScheme.UnlinkAdv (EncapsulationKey params encoding)
  (Ciphertext params encoding))

/-! ## The real branch, reordered

The idealized games encapsulate to the challenge key first and draw the other
key afterwards; the real anonymity branch draws both keys first. The two orders
are the same distribution, and VCVio's relational tactics close the swap. -/

section Reorder

variable {K PK SK C : Type} (kem : KEM PK SK C K) (adv : StealthScheme.UnlinkAdv PK C)

/-- The real anonymity branch in the idealized games' order: challenge key,
its encapsulation, then the other key. -/
def KEM.anonBranchReordered (b : Bool) : ProbComp Bool := do
  let pkb ← Prod.fst <$> kem.keygen
  let c ← Prod.fst <$> kem.encaps pkb
  let pkOther ← Prod.fst <$> kem.keygen
  adv (if b then pkOther else pkb) (if b then pkb else pkOther) c

/-- Drawing the other key before or after the encapsulation is the same game. -/
theorem KEM.evalDist_anonSetup_bind_anonBranch (b : Bool) :
    𝒟[kem.anonSetup >>= kem.anonBranch adv b] = 𝒟[kem.anonBranchReordered adv b] := by
  cases b
  · simp only [KEM.anonSetup, KEM.anonBranch, KEM.anonBranchReordered, bind_assoc, pure_bind,
      map_eq_bind_pure_comp, Function.comp_def, Bool.false_eq_true, ite_false]
    by_equiv
    rvcstep
    intro a b hab
    cases hab
    rvcstep swap left
    rvcgen
  · simp only [KEM.anonSetup, KEM.anonBranch, KEM.anonBranchReordered, bind_assoc, pure_bind,
      map_eq_bind_pure_comp, Function.comp_def, ite_true]
    by_equiv
    rvcstep swap left
    rvcstep
    intro a b hab
    cases hab
    rvcstep swap left
    rvcgen

/-- The reorder is free: zero distinguishing advantage. -/
theorem KEM.boolDistAdvantage_anonBranch_anonBranchReordered (b : Bool) :
    (kem.anonSetup >>= kem.anonBranch adv b).boolDistAdvantage
      (kem.anonBranchReordered adv b) = 0 := by
  rw [PFunctor.FreeM.boolDistAdvantage, kem.evalDist_anonSetup_bind_anonBranch adv b]
  simp only [MeasureTheory.Measure.boolDist_self, toReal_zero]

end Reorder

/-! ## The four named terms -/

section Terms

variable [DecidableEq encoding.EncodedTHat] [DecidableEq encoding.EncodedU]
  [DecidableEq encoding.EncodedV] (sim : ProbComp (Ciphertext params encoding))

/-- The gap between the (reordered) real ML-KEM anonymity branch and its
idealized form: `G` as a fresh-seed sampler (key seeds, and the encryption coins
`G(m ‖ H(ek))`) and `PRF_η` as an independent sampler. `SampleNTT` stays
concrete -- the MLWE problems below are seeded on `rho`. Not a lattice term --
it is the ROM/PRF step. -/
noncomputable def primitiveIdealization (b : Bool) : ℝ :=
  (KEM.anonBranchReordered (MLKEM.asKEMScheme ring encoding prims) adv b).boolDistAdvantage
    (idealBranch ring encoding prims adv (idealKeygen ring encoding prims)
      (idealEncrypt ring encoding prims) b)

/-- The gap between the last idealized game and the SPR simulator: compression
and byte encoding of uniform ring elements against `sim`, and the honest key
distribution, which the idealized ciphertext does not depend on. -/
noncomputable def simulatorGap (b : Bool) : ℝ :=
  (idealBranch ring encoding prims adv (uniformKeygen encoding)
      (fun _ => randCt encoding) b).boolDistAdvantage
    (KEM.anonSetup (MLKEM.asKEMScheme ring encoding prims) >>= KEM.simBranch sim adv)

/-- The encoding half of `simulatorGap`: `compressDU`/`compressDV` then
`byteEncode` of uniform ring elements, against `sim`, with the keys fixed. -/
noncomputable def encodingRegularity (b : Bool) : ℝ :=
  (idealBranch ring encoding prims adv (uniformKeygen encoding)
      (fun _ => randCt encoding) b).boolDistAdvantage
    (idealBranch ring encoding prims adv (uniformKeygen encoding) (fun _ => sim) b)

/-- The key half of `simulatorGap`: restoring the honest key distribution once
the challenge ciphertext is key-independent. -/
noncomputable def keyRestoration (b : Bool) : ℝ :=
  (idealBranch ring encoding prims adv (uniformKeygen encoding) (fun _ => sim) b).boolDistAdvantage
    (KEM.anonSetup (MLKEM.asKEMScheme ring encoding prims) >>= KEM.simBranch sim adv)

omit [DecidableEq encoding.EncodedTHat] in
/-- `simulatorGap` splits into its encoding half and its key half. -/
theorem simulatorGap_le (b : Bool) :
    simulatorGap ring encoding prims adv sim b ≤
      encodingRegularity ring encoding prims adv sim b
        + keyRestoration ring encoding prims adv sim b :=
  ProbComp.boolDistAdvantage_triangle _ _ _

/-! ## The bound -/

omit [DecidableEq encoding.EncodedTHat] in
/-- **SPR of ML-KEM through the two MLWE hops.** The per-branch SPR advantage is
bounded by the primitive-idealization term, the two decision-MLWE advantages of
the named reduction adversaries, and the simulator gap. -/
theorem sprAdv_le_two_hop_decomposition (b : Bool) :
    KEM.sprAdv (MLKEM.asKEMScheme ring encoding prims) sim adv b ≤
      primitiveIdealization ring encoding prims adv b
        + (LearningWithErrors.advantage (keyHopProblem ring encoding prims)
            (keyHopAdv ring encoding prims adv b)).toReal
        + (LearningWithErrors.advantage (ctHopProblem ring encoding prims)
            (ctHopAdv ring encoding prims adv b)).toReal
        + simulatorGap ring encoding prims adv sim b := by
  have hkey : (LearningWithErrors.advantage (keyHopProblem ring encoding prims)
      (keyHopAdv ring encoding prims adv b)).toReal =
      (idealBranch ring encoding prims adv (idealKeygen ring encoding prims)
          (idealEncrypt ring encoding prims) b).boolDistAdvantage
        (idealBranch ring encoding prims adv (uniformKeygen encoding)
          (idealEncrypt ring encoding prims) b) := by
    rw [LearningWithErrors.advantage_eq_boolDistAdvantage, game0_keyHopProblem,
      game1_keyHopProblem]
  have hct : (LearningWithErrors.advantage (ctHopProblem ring encoding prims)
      (ctHopAdv ring encoding prims adv b)).toReal =
      (idealBranch ring encoding prims adv (uniformKeygen encoding)
          (idealEncrypt ring encoding prims) b).boolDistAdvantage
        (idealBranch ring encoding prims adv (uniformKeygen encoding)
          (fun _ => randCt encoding) b) := by
    rw [LearningWithErrors.advantage_eq_boolDistAdvantage, game0_ctHopProblem,
      game1_ctHopProblem]
  rw [KEM.sprAdv, hkey, hct, primitiveIdealization, simulatorGap]
  set kem : KEM (EncapsulationKey params encoding) (DecapsulationKey params encoding)
    (Ciphertext params encoding) SharedSecret := MLKEM.asKEMScheme ring encoding prims
  set G₀ : ProbComp Bool := KEM.anonSetup kem >>= KEM.anonBranch kem adv b
  set G₀' : ProbComp Bool := KEM.anonBranchReordered kem adv b
  set G₁ : ProbComp Bool := idealBranch ring encoding prims adv (idealKeygen ring encoding prims)
    (idealEncrypt ring encoding prims) b
  set G₂ : ProbComp Bool := idealBranch ring encoding prims adv (uniformKeygen encoding)
    (idealEncrypt ring encoding prims) b
  set G₃ : ProbComp Bool := idealBranch ring encoding prims adv (uniformKeygen encoding)
    (fun _ => randCt encoding) b
  set G₄ : ProbComp Bool := KEM.anonSetup kem >>= KEM.simBranch sim adv
  calc ProbComp.boolDistAdvantage G₀ G₄
      ≤ ProbComp.boolDistAdvantage G₀ G₀' + ProbComp.boolDistAdvantage G₀' G₄ :=
        ProbComp.boolDistAdvantage_triangle _ _ _
    _ = ProbComp.boolDistAdvantage G₀' G₄ := by
        rw [show ProbComp.boolDistAdvantage G₀ G₀' = 0 by
          simpa only [G₀, G₀'] using KEM.boolDistAdvantage_anonBranch_anonBranchReordered kem adv b,
          zero_add]
    _ ≤ ProbComp.boolDistAdvantage G₀' G₁ + ProbComp.boolDistAdvantage G₁ G₄ :=
        ProbComp.boolDistAdvantage_triangle _ _ _
    _ ≤ ProbComp.boolDistAdvantage G₀' G₁ +
          (ProbComp.boolDistAdvantage G₁ G₂ + ProbComp.boolDistAdvantage G₂ G₄) := by
        gcongr
        exact ProbComp.boolDistAdvantage_triangle _ _ _
    _ ≤ ProbComp.boolDistAdvantage G₀' G₁ +
          (ProbComp.boolDistAdvantage G₁ G₂ +
            (ProbComp.boolDistAdvantage G₂ G₃ + ProbComp.boolDistAdvantage G₃ G₄)) := by
        gcongr
        exact ProbComp.boolDistAdvantage_triangle _ _ _
    _ = _ := by ring

end Terms

end PqStealth
