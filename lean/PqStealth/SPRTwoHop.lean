import PqStealth.MLKEM
import LatticeCrypto.HardnessAssumptions.LearningWithErrors
import VCVio.ProgramLogic.Tactics

/-!
# SPR of K-PKE: the two MLWE hops

Proved: the two named decision-MLWE problems and reduction adversaries for the
two-hop SPR decomposition, instantiated at legacy ML-KEM-768 and the active
schemeId-3 ML-KEM-1024 target. The 1024 and 768 three-MLWE capstones retain
explicit primitive-idealization and simulator residuals; neither proves a
concrete security bound. The MLWE game gaps equal the advantages of the named
reduction adversaries.

Also proved: the real anonymity branch may be reordered to encapsulate first
and draw the other key afterwards (`evalDist_anonSetup_bind_anonBranch`, by
VCVio's relational tactics), so that reorder costs nothing and is NOT folded
into the idealization term.

Assumed: the two non-lattice terms of that bound stay unbounded here -- the
primitive-idealization term (`G` and `PRF_eta` as independent samplers; the
seeded shape keeps `SampleNTT` concrete) and the simulator term
(compress-and-encode regularity, plus the honest key distribution). Neither is
an MLWE statement. See `docs/proofs/spr-two-hop.md`.
-/

open OracleComp OracleSpec MLKEM MLKEM.Concrete ENNReal

namespace PqStealth

/-! ## VCVio's LWE advantage as a game distance -/

/-- The decision-LWE advantage is the distance between the two named games, so
it composes with the game-hopping triangle inequalities. (Scoped under
`PqStealth`; upstream ask, `docs/maintenance/vcvio-upstream.md` item 4.) -/
theorem LearningWithErrors.advantage_eq_boolDistAdvantage {Sample Secret Output : Type}
    [Add Output] (problem : LearningWithErrors.Problem Sample Secret Output)
    (adv : LearningWithErrors.Adversary problem) :
    (LearningWithErrors.advantage problem adv).toReal =
      (LearningWithErrors.realExperiment problem adv).boolDistAdvantage
        (LearningWithErrors.randomExperiment problem adv) := by
  rw [NoisyLearning.advantage_eq_boolDist, ← PFunctor.FreeM.boolDistAdvantage]

variable {params : Params} (ring : NTTRingOps) (encoding : Encoding params)
  (prims : Primitives params encoding)

/-! ## The idealized samplers

`pkOf`/`ctOf`/`uniformKeygen`/`randCt` live in `MLKEM`, beside the simulators. -/

/-- The `PRF_η₁` vector at a fresh seed, moved to the NTT domain: the
distribution K-PKE gives `s`, `e` and the encryption randomness `y`, with the
seed idealized to a fresh uniform draw. -/
def sampleEta1Hat (offset : ℕ) : ProbComp (TqVec params.k) := do
  let sigma ← $ᵗ Seed32
  pure (ring.nttVec (prims.sampleVecEta1 sigma offset))

/-- The encryption noise pair `(e₁, e₂)`, each at a fresh idealized seed. -/
def sampleNoise : ProbComp (RqVec params.k × Rq) := do
  let c₁ ← $ᵗ Coins
  let c₂ ← $ᵗ Coins
  pure (prims.sampleVecEta2 c₁ params.k, prims.prfEta2 c₂ (2 * params.k))

/-- Idealized K-PKE key generation: `t̂ = Â·ŝ + ê` with `rho`, `ŝ` and `ê`
independent. -/
def idealKeygen : ProbComp (EncapsulationKey params encoding) := do
  let rho ← $ᵗ Seed32
  let s ← sampleEta1Hat ring encoding prims 0
  let e ← sampleEta1Hat ring encoding prims params.k
  pure (pkOf encoding rho (ring.matVecMul (prims.publicMatrix rho) s + e))

/-- Idealized K-PKE encryption of a uniform message with independent
randomness: `(u, v) = (Âᵀŷ + e₁, t̂ᵀŷ + e₂ + μ)`. -/
def idealEncrypt (ek : EncapsulationKey params encoding) :
    ProbComp (Ciphertext params encoding) := do
  let y ← sampleEta1Hat ring encoding prims 0
  let ne ← sampleNoise encoding prims
  let m ← $ᵗ Message
  pure (ctOf encoding
    (ring.invNTTVec (ring.matTransposeVecMul (prims.publicMatrix ek.rho) y) + ne.1)
    (ring.invNTT (ring.dot (encoding.byteDecode12Vec ek.tHatEncoded) y) + ne.2
      + encoding.decompress1 (encoding.byteDecode1 m)))

/-! ## The game chain

Every game draws the CHALLENGE key first, then the ciphertext, then the other
recipient's key. That order is what makes each hop the reduction adversary's own
game on the nose, with no distribution-level reordering. -/

/-- The anonymity branch in idealized form, parametric in how the challenge key
and the challenge ciphertext are produced. -/
def idealBranch (adv : StealthScheme.UnlinkAdv (EncapsulationKey params encoding)
      (Ciphertext params encoding))
    (kb : ProbComp (EncapsulationKey params encoding))
    (ct : EncapsulationKey params encoding → ProbComp (Ciphertext params encoding))
    (b : Bool) : ProbComp Bool := do
  let pkb ← kb
  let c ← ct pkb
  let pkOther ← idealKeygen ring encoding prims
  adv (if b then pkOther else pkb) (if b then pkb else pkOther) c

/-! ## The two decision-MLWE problems

Both are SEEDED: the challenge is `rho`, not the matrix, because the reduction
has to hand the distinguisher a public key and cannot invert `SampleNTT`. -/

/-- **Key hop.** Given `(rho, t̂)`, decide whether `t̂ = Â·ŝ + ê` for
`PRF_η₁`-distributed `(ŝ, ê)` or `t̂` is uniform. -/
def keyHopProblem :
    LearningWithErrors.Problem Seed32 (TqVec params.k) (TqVec params.k) where
  sampleChallenge := $ᵗ Seed32
  sampleSecret := sampleEta1Hat ring encoding prims 0
  sampleError := sampleEta1Hat ring encoding prims params.k
  noiseless := fun s rho => ring.matVecMul (prims.publicMatrix rho) s
  sampleUniform := $ᵗ (TqVec params.k)

/-- **Ciphertext hop.** With `t̂` already uniform, `(u, v)` is an MLWE sample
with secret `ŷ` over the module-dimension-`k+1` matrix `[Âᵀ | t̂ᵀ]`. -/
def ctHopProblem :
    LearningWithErrors.Problem (Seed32 × TqVec params.k) (TqVec params.k)
      (RqVec params.k × Rq) where
  sampleChallenge := do
    let rho ← $ᵗ Seed32
    let t ← $ᵗ (TqVec params.k)
    pure (rho, t)
  sampleSecret := sampleEta1Hat ring encoding prims 0
  sampleError := sampleNoise encoding prims
  noiseless := fun y ch =>
    (ring.invNTTVec (ring.matTransposeVecMul (prims.publicMatrix ch.1) y),
      ring.invNTT (ring.dot ch.2 y))
  sampleUniform := do
    let u ← $ᵗ (RqVec params.k)
    let v ← $ᵗ Rq
    pure (u, v)

/-! ## The two reduction adversaries -/

variable (adv : StealthScheme.UnlinkAdv (EncapsulationKey params encoding)
  (Ciphertext params encoding))

/-- **Key-hop reduction.** Plant the MLWE challenge as recipient `b`'s
encapsulation key, generate the other recipient honestly, encrypt honestly to
the planted key. -/
def keyHopAdv (b : Bool) : LearningWithErrors.Adversary (keyHopProblem ring encoding prims) :=
  fun chal => do
    let c ← idealEncrypt ring encoding prims (pkOf encoding chal.1 chal.2)
    let pkOther ← idealKeygen ring encoding prims
    adv (if b then pkOther else pkOf encoding chal.1 chal.2)
      (if b then pkOf encoding chal.1 chal.2 else pkOther) c

/-- **Ciphertext-hop reduction.** Plant the MLWE challenge's public part as
recipient `b`'s key and its noisy part as the challenge ciphertext, adding the
message contribution the reduction samples itself. -/
def ctHopAdv (b : Bool) : LearningWithErrors.Adversary (ctHopProblem ring encoding prims) :=
  fun chal => do
    let m ← $ᵗ Message
    let pkOther ← idealKeygen ring encoding prims
    adv (if b then pkOther else pkOf encoding chal.1.1 chal.1.2)
      (if b then pkOf encoding chal.1.1 chal.1.2 else pkOther)
      (ctOf encoding chal.2.1 (chal.2.2 + encoding.decompress1 (encoding.byteDecode1 m)))

/-! ## The hop identities -/

/-- Encrypting to a planted key sees `t̂` itself: the `byteEncode12Vec` /
`byteDecode12Vec` roundtrip is an `Encoding` field, not a `Laws` hypothesis. -/
theorem idealEncrypt_pkOf (rho : Seed32) (t : TqVec params.k) :
    idealEncrypt ring encoding prims (pkOf encoding rho t) = (do
      let y ← sampleEta1Hat ring encoding prims 0
      let ne ← sampleNoise encoding prims
      let m ← $ᵗ Message
      pure (ctOf encoding
        (ring.invNTTVec (ring.matTransposeVecMul (prims.publicMatrix rho) y) + ne.1)
        (ring.invNTT (ring.dot t y) + ne.2
          + encoding.decompress1 (encoding.byteDecode1 m)))) := by
  simp only [idealEncrypt, pkOf, encoding.byteDecode12Vec_byteEncode12Vec]

/-- **The key hop IS the reduction's real game.** -/
theorem game0_keyHopProblem (b : Bool) :
    LearningWithErrors.realExperiment (keyHopProblem ring encoding prims)
      (keyHopAdv ring encoding prims adv b) =
      idealBranch ring encoding prims adv (idealKeygen ring encoding prims)
        (idealEncrypt ring encoding prims) b := by
  simp only [LearningWithErrors.realExperiment, LearningWithErrors.distr, keyHopProblem, keyHopAdv,
    idealBranch, idealKeygen, bind_assoc, pure_bind]

/-- **The key hop's ideal game IS the reduction's uniform game.** -/
theorem game1_keyHopProblem (b : Bool) :
    LearningWithErrors.randomExperiment (keyHopProblem ring encoding prims)
      (keyHopAdv ring encoding prims adv b) =
      idealBranch ring encoding prims adv (uniformKeygen encoding)
        (idealEncrypt ring encoding prims) b := by
  simp only [LearningWithErrors.randomExperiment, LearningWithErrors.uniformDistr, keyHopProblem,
    keyHopAdv, idealBranch, uniformKeygen, bind_assoc, pure_bind]

/-- **The ciphertext hop IS the reduction's real game.** -/
theorem game0_ctHopProblem (b : Bool) :
    LearningWithErrors.realExperiment (ctHopProblem ring encoding prims)
      (ctHopAdv ring encoding prims adv b) =
      idealBranch ring encoding prims adv (uniformKeygen encoding)
        (idealEncrypt ring encoding prims) b := by
  simp only [LearningWithErrors.realExperiment, LearningWithErrors.distr, ctHopProblem, ctHopAdv,
    idealBranch, uniformKeygen, idealEncrypt_pkOf, bind_assoc, pure_bind, Prod.fst_add,
    Prod.snd_add]

/-- **The ciphertext hop's ideal game IS the reduction's uniform game.** -/
theorem game1_ctHopProblem (b : Bool) :
    LearningWithErrors.randomExperiment (ctHopProblem ring encoding prims)
      (ctHopAdv ring encoding prims adv b) =
      idealBranch ring encoding prims adv (uniformKeygen encoding)
        (fun _ => randCt encoding) b := by
  simp only [LearningWithErrors.randomExperiment, LearningWithErrors.uniformDistr, ctHopProblem,
    ctHopAdv, idealBranch, uniformKeygen, randCt, bind_assoc, pure_bind]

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
distribution the ciphertext no longer depends on. -/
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


/-! ## Post-plan additions: named assumption records and per-branch cap

The plan closes the SPR gap by turning the three non-MLWE residuals into
explicit assumption records and adding a `keyRestoration` MLWE reduction. -/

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
omit [DecidableEq encoding.EncodedTHat] in
/-- The three hypotheses of `sprAdv_le_three_mlwe` are jointly inhabitable:
take the maximum of each residual's two branch values. This prevents the
conditional bound from being vacuous. -/
theorem sprAdv_le_three_mlwe_hypotheses_inhabited :
    ∃ epsilonPrim epsilonEnc epsilonKeyIdeal : ℝ,
      (∀ b, primitiveIdealization ring encoding prims adv b ≤ epsilonPrim)
        ∧ (∀ b, encodingRegularity ring encoding prims adv sim b ≤ epsilonEnc)
        ∧ (∀ b, keyIdealization ring encoding prims adv sim b ≤ epsilonKeyIdeal) := by
  refine ⟨max (primitiveIdealization ring encoding prims adv false)
      (primitiveIdealization ring encoding prims adv true),
    max (encodingRegularity ring encoding prims adv sim false)
      (encodingRegularity ring encoding prims adv sim true),
    max (keyIdealization ring encoding prims adv sim false)
      (keyIdealization ring encoding prims adv sim true), ?_, ?_, ?_⟩
  · intro b
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  · intro b
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  · intro b
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _

end Assumptions


section Mlkem768Closed

variable (adv768 : StealthScheme.UnlinkAdv (EncapsulationKey mlkem768 mlkem768Encoding)
  (Ciphertext mlkem768 mlkem768Encoding))

/-- Against `mlkem768CompressedUniformCiphertext`, the encoding-regularity
residual is identically zero because the simulator is the final ideal game's
own `randCt` distribution. -/
theorem encodingRegularity_mlkem768CompressedUniformCiphertext (b : Bool) :
    encodingRegularity concreteNTTRingOps mlkem768Encoding mlkem768Primitives adv768
      mlkem768CompressedUniformCiphertext b = 0 := by
  simp only [encodingRegularity, mlkem768CompressedUniformCiphertext,
    PFunctor.FreeM.boolDistAdvantage]
  simp only [MeasureTheory.Measure.boolDist_self, toReal_zero]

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
  calc
    mlkem768KEM.sprAdv mlkem768CompressedUniformCiphertext adv768 b
      ≤ epsilonPrim
          + (LearningWithErrors.advantage
              (keyHopProblem concreteNTTRingOps mlkem768Encoding mlkem768Primitives)
              (keyHopAdv concreteNTTRingOps mlkem768Encoding mlkem768Primitives adv768 b)).toReal
          + (LearningWithErrors.advantage
              (ctHopProblem concreteNTTRingOps mlkem768Encoding mlkem768Primitives)
              (ctHopAdv concreteNTTRingOps mlkem768Encoding mlkem768Primitives adv768 b)).toReal
          + 0
          + (LearningWithErrors.advantage
              (keyHopProblem concreteNTTRingOps mlkem768Encoding mlkem768Primitives)
              (keyRestorationAdv concreteNTTRingOps mlkem768Encoding mlkem768Primitives adv768
                mlkem768CompressedUniformCiphertext b)).toReal
          + epsilonKeyIdeal :=
        sprAdv_le_three_mlwe concreteNTTRingOps mlkem768Encoding mlkem768Primitives adv768
          mlkem768CompressedUniformCiphertext b epsilonPrim 0 epsilonKeyIdeal hPrim
          (fun b => le_of_eq (encodingRegularity_mlkem768CompressedUniformCiphertext adv768 b))
          hKeyIdeal
    _ = _ := by ring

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
      mlkem1024CompressedUniformCiphertext b = 0 := by
  simp only [encodingRegularity, mlkem1024CompressedUniformCiphertext,
    PFunctor.FreeM.boolDistAdvantage]
  simp only [MeasureTheory.Measure.boolDist_self, toReal_zero]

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
  calc
    mlkem1024KEM.sprAdv mlkem1024CompressedUniformCiphertext adv1024 b
      ≤ epsilonPrim
          + (LearningWithErrors.advantage
              (keyHopProblem concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives)
              (keyHopAdv concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives adv1024 b)).toReal
          + (LearningWithErrors.advantage
              (ctHopProblem concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives)
              (ctHopAdv concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives adv1024 b)).toReal
          + 0
          + (LearningWithErrors.advantage
              (keyHopProblem concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives)
              (keyRestorationAdv concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives adv1024
                mlkem1024CompressedUniformCiphertext b)).toReal
          + epsilonKeyIdeal :=
        sprAdv_le_three_mlwe concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives adv1024
          mlkem1024CompressedUniformCiphertext b epsilonPrim 0 epsilonKeyIdeal hPrim
          (fun b => le_of_eq (encodingRegularity_mlkem1024CompressedUniformCiphertext
            adv1024 b))
          hKeyIdeal
    _ = _ := by ring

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
