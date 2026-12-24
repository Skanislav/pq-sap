import PqStealth.KEM.Games
import ToMathlib.MeasureTheory.Measure.Bool
import VCVio.CryptoFoundations.KeyEncapMech
import VCVio.EvalDist.Kernel
import VCVio.OracleComp.EvalDist.AnswerMeasure

/-!
# KEM anonymity and the unlinkability reduction

Proved: `KEM` (VCVio's `KEMScheme` over `ProbComp`) and its anonymity game --
key privacy, which VCVio does not ship; `ofKEM`, whose unlinkability EQUALS the
KEM's anonymity advantage; `ofKEMFull`, the faithful scheme whose announcement
also carries `auxGen sharedSecret pk` and whose scan recomputes it, with
`unlinkAdvantage_ofKEMFull_le` bounding unlinkability by two
shared-secret-hiding terms, `auxKeyIndependence`, and anonymity; and detection
completeness of `ofKEMFull` from VCVio's `KEMScheme.PerfectlyCorrect`.

The oracle-backed recipient-anonymity games live in `OracleGames`: ANO-CPA
(two-phase wrapper over `AnonExp`) and oracle-backed ANO-CCA on a Bool-keyed,
level-0 decapsulation oracle (`anonOracleSpec spec C K = spec + ((Bool × C)
→ₒ Option K)`, matching VCVio's `IND_CCA` shape). `simulateQ_toANO_CCA` and
`toANO_CCA_pre/PostChallenge` prove the oracle-ignoring CPA adversary is
identical across the two games phase-for-phase. `ANO_CCA_Advantage_le_of_spr`
closes the reduction: a CPA anonymity adversary lifted into the CCA game is
bounded by the two per-branch SPR terms against a key-independent simulator,
under explicit runtime-coherence hypotheses (`heval_pure/bind/liftProbComp`,
and `hnf` totality on `Bool` computations) — the same pattern VCVio's
KEM+DEM reduction carries.

VCVio's `KEMScheme.ANO_CPA_Game` and `ANO_CCA_Game` give the adversary the
encapsulated key after the challenge; these games are ciphertext-only, and
`UpstreamANO` relates the two. The unlinkability chain bottoms out in the CPA anonymity term
`anonAdvantage`; the CCA variant here is the deployed-adversary refinement.
`ANO_CCA_Advantage_le_of_spr_full` extends the bound to the **full CCA
adversary** — one that queries the decapsulation oracle: the hidden-bit
decomposition and SPR triangle were generic in the adversary all along.
Bounding the SPR terms themselves at ML-KEM-768 is what remains. For the CPA context,
`SPRTwoHop` reduces them to three MLWE hops plus two named idealization terms (primitive,
key-generation); the CCA context instead needs an SPR-CCA bound, whose paper form for FIPS
203's SXY transform is Xagawa's Theorem 4.1 (ePrint 2021/1323). Maram–Xagawa (ePrint
2022/1696) prove the analogous bound for round-3 Kyber's `K = H(K̄, H'(c))` shape, which
FIPS 203 does not use.
`anonymity → MLWE` for ML-KEM is the open piece (`AnonymityFromSPR`).

## Main definitions

* `PqStealth.KEM.anonAdvantage`: anonymity advantage

## Main statements

* `PqStealth.probOutput_true_eq_one_of_imp`: transfer a probability-one Boolean verdict along a
  pointwise implication

## Layout

* `KEMAnonymity.Basic` (this file): `KEM`, correctness, and the CPA anonymity game `anonAdvantage`;
* `KEMAnonymity.Oracle`: the ANO-CPA / ANO-CCA oracle games and the embedding `ANO_Adversary.toANO_CCA`;
* `KEMAnonymity.SPRReduction`: ANO-CCA advantage is at most the sum of two per-branch SPR terms;
* `KEMAnonymity.StealthScheme`: `StealthScheme.ofKEM` / `ofKEMFull` and the unlinkability decomposition;
* `KEMAnonymity.Runtime`: the `probComp` runtime coherence bundle.

## References

* [FIPS203]: ML-KEM and its SXY transform
* [Xag22]: Theorem 4.1, the SPR-CCA bound for the SXY transform
* [MX23]: the analogous bound for round-3 Kyber's `K = H(K̄, H'(c))` shape
-/

open OracleComp OracleSpec MeasureTheory

namespace PqStealth

/-! ## An abstract KEM

`abbrev` rather than `def` so dot notation reaches both this namespace and
`KEMScheme`; correctness and KEM IND-CPA are therefore VCVio's own. -/

/-- A key encapsulation mechanism over `ProbComp`: key generation, encapsulation
(producing a ciphertext and a shared secret), and decapsulation. -/
abbrev KEM (PK SK C K : Type) := KEMScheme ProbComp K PK SK C

/-! ## A `Pr{let x ← …}[x = true] = 1` transfer lemma -/

/-- Transfer a probability-one Boolean verdict along a pointwise implication:
VCVio's `prEvent_mono` read through `prEvent_map`. It turns the strictly stronger
verdict of KEM correctness into detection completeness. -/
theorem probOutput_true_eq_one_of_imp {α : Type} (oa : ProbComp α) {p q : α → Bool}
    (h : ∀ a ∈ support oa, p a = true → q a = true)
    (hp : Pr{let x ← (do let a ← oa; pure (p a))}[x = true] = 1) :
    Pr{let x ← (do let a ← oa; pure (q a))}[x = true] = 1 := by
  rw [bind_pure_comp, prEvent_map] at hp ⊢
  exact le_antisymm (prEvent_le_one _)
    (hp ▸ prEvent_mono_of_support oa (fun a => p a = true) (fun a => q a = true) h)

namespace KEM

variable {PK SK C K : Type} (kem : KEM PK SK C K)
  (adv : StealthScheme.UnlinkAdv PK C)

/-! ## Correctness

VCVio's `KEMScheme.PerfectlyCorrect`; `run` names the shared draw prefix so the
verdict can be varied. -/

/-- The draw prefix common to KEM correctness and to detection completeness:
a keypair, an encapsulation to its public key, and a decapsulation of the
result. -/
def run : ProbComp ((PK × SK) × (C × K) × Option K) := do
  let ks ← kem.keygen
  let ck ← kem.encaps ks.1
  let k? ← kem.decaps ks.2 ck.1
  pure (ks, ck, k?)

/-- VCVio's correctness experiment is `run` scored by "the decapsulated key is
the encapsulated one". -/
theorem correctExp_eq [DecidableEq K] :
    kem.correctnessExperiment = (do let a ← kem.run; pure (decide (a.2.2 = some a.2.1.2))) := by
  simp only [KEMScheme.correctnessExperiment, KEM.run, bind_assoc, pure_bind]

/-! ## Anonymity (key privacy)

The hidden bit selects which of two public keys the challenge ciphertext is
encapsulated to. The distinguisher is exactly `UnlinkAdv PK C`. -/

/-- Shared prefix: two keypairs, both public keys published. -/
def anonSetup : ProbComp (PK × PK) := do
  let (pk0, _) ← kem.keygen
  let (pk1, _) ← kem.keygen
  pure (pk0, pk1)

/-- The branch selected by the hidden bit: encapsulate to public key `b`. -/
def anonBranch (b : Bool) (a : PK × PK) : ProbComp Bool := do
  let (c, _) ← kem.encaps (if b then a.2 else a.1)
  adv a.1 a.2 c

/-- Anonymity experiment in VCVio hidden-bit form. -/
def AnonExp : ProbComp Bool := do
  let a ← kem.anonSetup
  let b ← ($ᵗ Bool)
  let z ← kem.anonBranch adv b a
  pure (b == z)

/-- Anonymity advantage. -/
noncomputable def anonAdvantage : ℝ := (kem.AnonExp adv).boolBiasAdvantage

/-- The anonymity advantage decomposes into the advantage of distinguishing an
encapsulation to key 1 from one to key 0 -- same VCVio lemma as unlinkability. -/
theorem anonAdvantage_eq_branchDistAdvantage :
    kem.anonAdvantage adv =
      (kem.anonSetup >>= kem.anonBranch adv true).boolDistAdvantage
      (kem.anonSetup >>= kem.anonBranch adv false) :=
  ProbComp.boolBiasAdvantage_bind_uniformBool_branch kem.anonSetup (kem.anonBranch adv)

end KEM

end PqStealth
