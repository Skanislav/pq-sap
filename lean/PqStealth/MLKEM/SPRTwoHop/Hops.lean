import LatticeCrypto.HardnessAssumptions.LearningWithErrors
import PqStealth.MLKEM.MLKEM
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

## Main definitions

* `PqStealth.keyHopProblem`: given `(rho, t̂)`, decide whether `t̂ = Â·ŝ + ê` or `t̂` is uniform
* `PqStealth.ctHopProblem`: with `t̂` uniform, `(u, v)` is an MLWE sample with secret `ŷ` over
  `[Âᵀ | t̂ᵀ]`
* `PqStealth.keyHopAdv`: plant the MLWE challenge as recipient `b`'s encapsulation key
* `PqStealth.ctHopAdv`: plant the MLWE challenge's public part as `b`'s key, its noisy part as
  the ciphertext

## Main statements

* `PqStealth.LearningWithErrors.advantage_eq_boolDistAdvantage`: the decision-LWE advantage is
  the distance between the two named games

## Layout

* `SPRTwoHop.Hops` (this file): the MLWE problems, reduction adversaries and hop identities;
* `SPRTwoHop.Decomposition`: the reordered real branch, the named terms, and the two-hop bound;
* `SPRTwoHop.Assumptions`: assumption records, the key-restoration reduction, and the three-MLWE bound;
* `SPRTwoHop.Instances`: the bound at ML-KEM-768 and ML-KEM-1024, and the ANO-CCA bound at 768.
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


end PqStealth
