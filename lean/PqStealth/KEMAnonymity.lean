import PqStealth.Games
import VCVio.CryptoFoundations.KeyEncapMech
import ToMathlib.MeasureTheory.Measure.Bool
import VCVio.OracleComp.EvalDist.AnswerMeasure
import VCVio.EvalDist.Kernel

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

These are the local stand-ins for upstream `Verified-zkEVM/VCVio#848`; if that
lands, this section is what gets upstreamed and replaced. The unlinkability
chain still bottoms out in the CPA anonymity term `anonAdvantage`; the CCA
variant here is the deployed-adversary refinement.
`ANO_CCA_Advantage_le_of_spr_full` extends the bound to the **full CCA
adversary** — one that queries the decapsulation oracle: the hidden-bit
decomposition and SPR triangle were generic in the adversary all along.
Bounding the SPR terms themselves at ML-KEM-768 (seeded-MLWE chain plus the
ROM/PRF and collision terms of Maram–Xagawa's Theorem 2, per
the Maram–Xagawa Theorem 2 paper verification) is what remains.
`anonymity → MLWE` for ML-KEM is the open piece (`AnonymityFromSPR`).
-/

open OracleComp OracleSpec MeasureTheory

universe u

namespace PqStealth

/-! ## An abstract KEM

`abbrev` rather than `def` so dot notation reaches both this namespace and
`KEMScheme`; correctness and KEM IND-CPA are therefore VCVio's own. -/

/-- A key encapsulation mechanism over `ProbComp`: key generation, encapsulation
(producing a ciphertext and a shared secret), and decapsulation. -/
abbrev KEM (PK SK C K : Type) := KEMScheme ProbComp K PK SK C

/-! ## A `Pr{let x ← …}[x = true] = 1` transfer lemma -/

/-- Transfer a probability-one Boolean verdict along a pointwise implication:
VCVio's `prEvent_mono` read through `prEvent_map`. Used to derive detection
completeness from the strictly stronger verdict of KEM correctness. -/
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

/-! ## Recipient anonymity as a security game

Two variants, mirroring VCVio's `IND-CPA` / `IND-CCA` split and held back from
upstream until `Verified-zkEVM/VCVio#848` lands.

* **ANO-CPA** is the hidden-bit key-privacy game already proved above as
  `AnonExp` / `anonAdvantage`; this section adds the two-phase
  `ANO_CPA_Adversary` wrapper and a reusable experiment.

* **ANO-CCA** adds a live decapsulation oracle keyed by the recipient bit,
  modelled exactly like VCVio's `IND_CCA_Game`: the adversary runs against
  `spec + ((Bool × C) →ₒ Option K)` (base, then `(whichKey, ciphertext)`), the
  post-challenge oracle masks its own challenge ciphertext to `none` on both
  keys, and the adversary is simulated back into `OracleComp spec` with the real
  `decaps`. This is the game a deployed ERC-5564 adversary actually plays — it
  can decapsulate every registered candidate's announcements. The two recipients
  share one `Type 0` oracle (index `Bool × C`) so the whole development stays in
  VCVio's level-0 `simulateQ`/`SubSpec` API — the same shape as `IND_CCA`. -/

section OracleGames

/-- Oracle spec for the anonymity games: the base `spec` plus a decapsulation
oracle taking `(whichKey : Bool, ciphertext : C)` to the shared key `K`. Both
recipient keys share one oracle, selected by the Boolean, exactly as VCVio's
`IND_CCA_oracleSpec` shares one `C →ₒ Option K` for its single key. -/
@[reducible] def anonOracleSpec {ι : Type} (spec : OracleSpec ι) (C K : Type) :
    OracleSpec (ι ⊕ Bool × C) :=
  spec + ((Bool × C) →ₒ Option K)

/-- Two-phase ciphertext-only anonymity adversary. The hidden bit selects which
of two public keys the challenge ciphertext encapsulates to; `postChallenge`
sees both public keys and the challenge ciphertext but never the encapsulated
secret. -/
structure ANO_Adversary {ι : Type} (spec : OracleSpec ι) (PK C : Type) where
  /-- Internal adversary state carried across the challenge. -/
  State : Type
  /-- Pre-challenge phase: sees both public keys, returns a state. -/
  preChallenge : PK → PK → OracleComp spec State
  /-- Post-challenge phase: sees the state and the challenge ciphertext. -/
  postChallenge : State → C → OracleComp spec Bool

/-- Fixed-branch ANO-CPA experiment: no decapsulation oracle, matching
`IND_CPA_Exp` but on the challenge ciphertext rather than the shared key; the
observation is the output measure of the runtime. -/
noncomputable def ANO_CPA_Exp {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}
    [OracleSpec.AnswerMeasure spec]
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) (b : Bool)
    (adv : ANO_Adversary spec PK C) : Measure Bool :=
  runtime.evalDist do
    let (pk0, _) ← kem.keygen
    let (pk1, _) ← kem.keygen
    let st ← adv.preChallenge pk0 pk1
    let (cStar, _) ← kem.encaps (if b then pk1 else pk0)
    adv.postChallenge st cStar

/-- Single-bit ANO-CPA experiment (output measure). -/
noncomputable def ANO_CPA_Game {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}
    [OracleSpec.AnswerMeasure spec]
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) (adv : ANO_Adversary spec PK C) :
    Measure Bool :=
  runtime.evalDist do
    let (pk0, _) ← kem.keygen
    let (pk1, _) ← kem.keygen
    let st ← adv.preChallenge pk0 pk1
    let b ← runtime.liftProbComp ($ᵗ Bool)
    let (cStar, _) ← kem.encaps (if b then pk1 else pk0)
    let b' ← adv.postChallenge st cStar
    return (b == b')

/-- ANO-CPA anonymity advantage: bias of the hidden-bit guessing game. -/
noncomputable def ANO_CPA_Advantage {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}
    [OracleSpec.AnswerMeasure spec]
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) (adv : ANO_Adversary spec PK C) : ℝ :=
  (ANO_CPA_Game kem runtime adv).boolBiasAdvantage

/-- Two-phase ANO-CCA anonymity adversary with a decapsulation oracle for both
keys. Neither phase ever sees the challenge shared secret; both phases may
query decapsulation of `(whichKey, ciphertext)` through the ambient
`OracleComp (anonOracleSpec …)`. -/
structure ANO_CCA_Adversary {ι : Type} (spec : OracleSpec ι) (PK C K : Type) where
  /-- Internal adversary state carried across the challenge. -/
  State : Type
  /-- Pre-challenge phase: sees both public keys, may decapsulate under both. -/
  preChallenge : PK → PK → OracleComp (anonOracleSpec spec C K) State
  /-- Post-challenge phase: sees the state and ciphertext, oracle still live. -/
  postChallenge : State → C → OracleComp (anonOracleSpec spec C K) Bool

/-- Pre-challenge ANO-CCA oracle implementation: real decapsulation under the
key selected by the Boolean. -/
def anoPreChallengeImpl {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}
    (kem : KEMScheme (OracleComp spec) K PK SK C) (sk0 sk1 : SK) :
    QueryImpl (anonOracleSpec spec C K) (OracleComp spec) :=
  (HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec)) +
    (fun (bc : Bool × C) => if bc.1 then kem.decaps sk1 bc.2 else kem.decaps sk0 bc.2)

/-- Post-challenge ANO-CCA oracle implementation: the challenge ciphertext maps
to `none` under either key, everything else decapsulates for real. -/
def anoPostChallengeImpl {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}
    (kem : KEMScheme (OracleComp spec) K PK SK C) [DecidableEq C]
    (sk0 sk1 : SK) (cStar : C) :
    QueryImpl (anonOracleSpec spec C K) (OracleComp spec) :=
  (HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec)) +
    (fun (bc : Bool × C) => if bc.2 = cStar then return none
      else if bc.1 then kem.decaps sk1 bc.2 else kem.decaps sk0 bc.2)

/-- ANO-CCA experiment: the hidden bit picks which key encapsulates the
challenge ciphertext; both decapsulation oracles stay live throughout, each
masking its own challenge (output measure).

**Deliberately not upstream's game — do not replace with an alias.**
`VCVio.CryptoFoundations.KeyEncapMech.ANO` defines an `ANO_CCA_Game` whose
`ANO_CCA_Adversary.postChallenge : State → C → K → …` receives the
*encapsulated key* (Grubbs–Maram–Paterson, key-revealing). The adversary here
is **ciphertext-only** (`postChallenge : State → C → …`). These are different
adversary classes; the local one is strictly weaker, so aliasing would silently
strengthen every downstream statement (`ANO_SPR_Term`, `ANOAssumption`, the
ERC-8441 capstone). The bridge is a separate theorem: embed a ciphertext-only
adversary as a key-revealing one that ignores `kStar`, relate the games by
`=ᵈ`, and conclude `localAdvantage A ≤ upstreamANO_CCA_Advantage (embed A)`.
See `docs/anocca-port-VCVio/PR-FILING.md` (oracle-ignoring embedding,
`ANO_Adversary.toANO_CCA`) and `docs/migration-notes-vcvio-1f43ff5.md`
(`Adv_KR (wrapper A) = Adv_CO A`). -/
noncomputable def ANO_CCA_Game {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) [DecidableEq C]
    [OracleSpec.AnswerMeasure spec]
    (adv : ANO_CCA_Adversary spec PK C K) : Measure Bool :=
  runtime.evalDist do
    let (pk0, sk0) ← kem.keygen
    let (pk1, sk1) ← kem.keygen
    let st ← simulateQ (anoPreChallengeImpl kem sk0 sk1) (adv.preChallenge pk0 pk1)
    let b ← runtime.liftProbComp ($ᵗ Bool)
    let (cStar, _) ← kem.encaps (if b then pk1 else pk0)
    let b' ← simulateQ (anoPostChallengeImpl kem sk0 sk1 cStar) (adv.postChallenge st cStar)
    return (b == b')

/-- ANO-CCA anonymity advantage: bias of the hidden-bit guessing game. -/
noncomputable def ANO_CCA_Advantage {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}
    [OracleSpec.AnswerMeasure spec]
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) [DecidableEq C]
    (adv : ANO_CCA_Adversary spec PK C K) : ℝ :=
  (ANO_CCA_Game kem runtime adv).boolBiasAdvantage

/-- Embed a ciphertext-only CPA anonymity adversary into the CCA game by
ignoring the decapsulation oracle. The lift is `simulateQ` with the base-`spec`
handler `HasQuery.toQueryImpl`, which — by `HasQuery.toQueryImpl_eq_id'` — is the
identity semantics, so no randomness enters and the CPA branch is preserved
exactly. This is the anonymity analogue of VCVio's
`IND_CPA_Adversary.toIND_CCA`. -/
def ANO_Adversary.toANO_CCA {ι : Type} {spec : OracleSpec ι} {PK C K : Type}
    (adv : ANO_Adversary spec PK C) : ANO_CCA_Adversary spec PK C K where
  State := adv.State
  preChallenge pk0 pk1 := simulateQ
    (HasQuery.toQueryImpl (spec := spec) (m := OracleComp (anonOracleSpec spec C K)))
    (adv.preChallenge pk0 pk1)
  postChallenge st c := simulateQ
    (HasQuery.toQueryImpl (spec := spec) (m := OracleComp (anonOracleSpec spec C K)))
    (adv.postChallenge st c)

/-- Composing the game handler `base + decapOracle` with the oracle-ignoring
lift collapses to the identity: an adversary phase that never queries
decapsulation is simulated away exactly. This is the anonymity form of VCVio's
`IND_CPA_Game_eq_IND_CCA_Game_toIND_CCA`, at the level-0 `spec + ((Bool × C)
→ₒ Option K)` oracle so the stock `simulateQ` / `SubSpec` lemmas apply. -/
theorem simulateQ_toANO_CCA {ι : Type} {spec : OracleSpec ι} {K C : Type}
    (impl₂ : QueryImpl ((Bool × C) →ₒ Option K) (OracleComp spec))
    {α : Type} (oa : OracleComp spec α) :
    simulateQ ((HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec)) + impl₂)
      (simulateQ (HasQuery.toQueryImpl (spec := spec)
        (m := OracleComp (anonOracleSpec spec C K))) oa) = oa := by
  rw [← QueryImpl.simulateQ_compose]
  have : (HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec) + impl₂) ∘ₛ
      HasQuery.toQueryImpl (spec := spec)
        (m := OracleComp (anonOracleSpec spec C K)) = QueryImpl.id' spec := by
    ext t
    simp only [QueryImpl.compose, QueryImpl.id']
    change simulateQ (QueryImpl.id' spec + impl₂)
      (liftM (liftM (spec.query t) : OracleQuery (anonOracleSpec spec C K) _)) = _
    simp [simulateQ_query]
  rw [this, simulateQ_id']

/-- Pre-challenge phase of the oracle-ignoring adversary is exactly the CPA
phase: the decapsulation oracle contributes nothing it does not query. -/
theorem toANO_CCA_preChallenge {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}
    (kem : KEMScheme (OracleComp spec) K PK SK C) (sk0 sk1 : SK)
    (adv : ANO_Adversary spec PK C) (pk0 pk1 : PK) :
    simulateQ (anoPreChallengeImpl kem sk0 sk1)
      ((ANO_Adversary.toANO_CCA adv).preChallenge pk0 pk1) = adv.preChallenge pk0 pk1 :=
  simulateQ_toANO_CCA _ _

/-- Post-challenge phase of the oracle-ignoring adversary is exactly the CPA
phase, even though the real handler masks the challenge ciphertext — the
adversary never queries it. -/
theorem toANO_CCA_postChallenge {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}
    (kem : KEMScheme (OracleComp spec) K PK SK C) [DecidableEq C]
    (sk0 sk1 : SK) (cStar : C) (adv : ANO_Adversary spec PK C) (st : adv.State) (c : C) :
    simulateQ (anoPostChallengeImpl kem sk0 sk1 cStar)
      ((ANO_Adversary.toANO_CCA adv).postChallenge st c) = adv.postChallenge st c :=
  simulateQ_toANO_CCA _ _

/-! ### The SPR reduction: ANO-CCA advantage ≤ sum of per-branch SPR terms

For the oracle-ignoring CPA-to-CCA lift `adv.toANO_CCA`, the hidden-bit ANO-CCA
advantage decomposes — via the fair-coin hidden-bit lemma — into the
distinguishing advantage between the two fixed-branch CCA experiments, which is
then bounded branch-by-branch by the SPR (simulated pseudo-randomness)
advantage of replacing the challenge encapsulation with the key-independent
simulator `sim`. All distribution-level steps are carried out for a general
`ProbCompRuntime`, passing the required coherence of `runtime.evalDist` with
`pure`/`>>=`, its agreement with `𝒟` on lifted `ProbComp` sampling, and its
totality on `Bool`-valued computations as explicit hypotheses — exactly the
pattern of VCVio's `ind_cpa_one_time_bias_advantage_compose_with_dem_le`. -/

/-- Fixed-branch ANO-CCA experiment: the hidden bit is fixed to `b`, so the
challenge ciphertext is always encapsulated to public key `b`; both
decapsulation oracles stay live (pre-challenge unmasked, post-challenge masking
its own challenge); observation is the runtime's output measure. -/
noncomputable def ANO_CCA_Branch {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) [DecidableEq C]
    [OracleSpec.AnswerMeasure spec]
    (adv : ANO_CCA_Adversary spec PK C K) (b : Bool) : Measure Bool :=
  runtime.evalDist do
    let (pk0, sk0) ← kem.keygen
    let (pk1, sk1) ← kem.keygen
    let st ← simulateQ (anoPreChallengeImpl kem sk0 sk1) (adv.preChallenge pk0 pk1)
    let (cStar, _) ← kem.encaps (if b then pk1 else pk0)
    simulateQ (anoPostChallengeImpl kem sk0 sk1 cStar) (adv.postChallenge st cStar)

/-- Key-independent simulator branch: the challenge ciphertext is drawn from
`sim` instead of an encapsulation, both decapsulation oracles stay live, and the
adversary's verdict is returned (output measure). -/
noncomputable def ANO_CCA_SimBranch {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) [DecidableEq C]
    [OracleSpec.AnswerMeasure spec]
    (adv : ANO_CCA_Adversary spec PK C K) (sim : ProbComp C) : Measure Bool :=
  runtime.evalDist do
    let (pk0, sk0) ← kem.keygen
    let (pk1, sk1) ← kem.keygen
    let st ← simulateQ (anoPreChallengeImpl kem sk0 sk1) (adv.preChallenge pk0 pk1)
    let cStar ← runtime.liftProbComp sim
    simulateQ (anoPostChallengeImpl kem sk0 sk1 cStar) (adv.postChallenge st cStar)

/-- SPR (simulated pseudo-randomness) advantage of branch `b`: the distinguishing
advantage between honestly encapsulating the challenge ciphertext under public
key `b` and drawing it from the key-independent simulator `sim`. -/
noncomputable def ANO_SPR_Term {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}
    [OracleSpec.AnswerMeasure spec]
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) [DecidableEq C]
    (adv : ANO_CCA_Adversary spec PK C K) (sim : ProbComp C) (b : Bool) : ℝ :=
  (ANO_CCA_Branch kem runtime adv b).boolDistAdvantage (ANO_CCA_SimBranch kem runtime adv sim)

/-- **Coin hoist for the hidden-bit ANO-CCA game.** The game draws its coin
mid-chain (after both key generations and the pre-challenge phase); under the
runtime's monad-morphism laws it equals the fair coin drawn first, followed by
the fixed-`b` branch and the comparison with `b`.

This is a statement about denoted measures, not about programs: `OracleComp`
is a free monad, so the two orders are different computations. The hoist is
`Measure.bind_bind_swap`, which applies because every runtime observation is a
subprobability (hence s-finite) measure. -/
theorem ANO_CCA_Game_eq_coin_bind_branch {ι : Type} {spec : OracleSpec ι}
    [OracleSpec.AnswerMeasure spec]
    {K PK SK C : Type} [DecidableEq C]
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec))
    (adv : ANO_CCA_Adversary spec PK C K)
    (heval_pure : ∀ {α : Type} [MeasurableSpace α] (a : α),
      runtime.evalDist (pure a : OracleComp spec α) = Measure.dirac a)
    (heval_bind : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      (mx : OracleComp spec α)
      (f : α → OracleComp spec β),
      Measurable (fun a => runtime.evalDist (f a)) →
      runtime.evalDist (mx >>= f) =
        Measure.bind (runtime.evalDist mx) fun a => runtime.evalDist (f a))
    (heval_liftProbComp : ∀ {α : Type} [MeasurableSpace α] (pc : ProbComp α),
      runtime.evalDist (runtime.liftProbComp pc) = 𝒟[pc]) :
    ANO_CCA_Game kem runtime adv =
      (𝒟[($ᵗ Bool : ProbComp Bool)]).bind fun b =>
        (ANO_CCA_Branch kem runtime adv b).bind fun z => Measure.dirac (b == z) := by
  let T := (PK × SK) × (PK × SK) × adv.State
  let _ : MeasurableSpace T := ⊤
  -- The coin-free prefix, and the coin-dependent suffix of each branch.
  let P : OracleComp spec T :=
    kem.keygen >>= fun k0 => kem.keygen >>= fun k1 =>
      simulateQ (anoPreChallengeImpl kem k0.2 k1.2) (adv.preChallenge k0.1 k1.1) >>= fun st =>
        pure (k0, k1, st)
  let R : T → Bool → OracleComp spec Bool := fun t b =>
    kem.encaps (if b then t.2.1.1 else t.1.1) >>= fun ck =>
      simulateQ (anoPostChallengeImpl kem t.1.2 t.2.1.2 ck.1) (adv.postChallenge t.2.2 ck.1)
  have hG : ANO_CCA_Game kem runtime adv = runtime.evalDist (P >>= fun t =>
      runtime.liftProbComp ($ᵗ Bool) >>= fun b => R t b >>= fun b' => pure (b == b')) := by
    simp only [ANO_CCA_Game, P, R, bind_assoc, pure_bind]
  have hB : ∀ b, ANO_CCA_Branch kem runtime adv b =
      runtime.evalDist (P >>= fun t => R t b) := by
    intro b
    simp only [ANO_CCA_Branch, P, R, bind_assoc, pure_bind]
  have hfinP : SFinite (runtime.evalDist P) :=
    inferInstanceAs (SFinite (runtime.toSemanticsVia.evalDist P))
  have hcoin : (fun t => runtime.evalDist (runtime.liftProbComp ($ᵗ Bool) >>= fun b =>
        R t b >>= fun b' => pure (b == b'))) =
      fun t => (𝒟[($ᵗ Bool : ProbComp Bool)]).bind fun b =>
        runtime.evalDist (R t b >>= fun b' => pure (b == b')) :=
    funext fun t => by rw [heval_bind _ _ Measurable.of_discrete, heval_liftProbComp]
  rw [hG, heval_bind _ _ Measurable.of_discrete, hcoin, MeasureTheory.Measure.bind_bind_swap _ _
    (measurable_from_prod_countable_left fun _ => Measurable.of_discrete)]
  refine congrArg _ (funext fun b => ?_)
  calc (runtime.evalDist P).bind (fun t => runtime.evalDist (R t b >>= fun b' => pure (b == b')))
      = runtime.evalDist (P >>= fun t => R t b >>= fun b' => pure (b == b')) :=
        (heval_bind _ _ Measurable.of_discrete).symm
    _ = runtime.evalDist ((P >>= fun t => R t b) >>= fun z => pure (b == z)) :=
        congrArg _ (bind_assoc P (fun t => R t b) fun z => pure (b == z)).symm
    _ = (runtime.evalDist (P >>= fun t => R t b)).bind fun z => runtime.evalDist
          (pure (b == z) : OracleComp spec Bool) :=
        heval_bind _ _ Measurable.of_discrete
    _ = (ANO_CCA_Branch kem runtime adv b).bind fun z => Measure.dirac (b == z) := by
        simp only [hB, heval_pure]

/-- The SPR reduction: the ANO-CCA advantage of the oracle-ignoring lift
`adv.toANO_CCA` is at most the sum of the per-branch SPR terms. The proof has
two stages:

* **Hidden-bit decomposition.** The single ANO-CCA game equals a fair-coin
  branch over the two fixed-branch experiments — the branches re-run exactly
  the game's own phases for the lift `adv.toANO_CCA`, and the coin is hoisted
  in front at the measure level (`ANO_CCA_Game_eq_coin_bind_branch`) — so its
  bias advantage equals the distinguishing advantage between the branches
  (`Measure.boolBiasAdvantage_bind_coin`, with the fair-coin probabilities from
  `SampleableType.evalDist_uniformSample_singleton`).

* **Branch-wise SPR bound.** The `true` SPR term is definitionally the
  `true`-branch-to-simulator distinguishing advantage, and the `false` term is
  the same advantage with arguments flipped (`boolDistAdvantage_comm`); one application
  of `boolDistAdvantage_triangle` through the key-independent simulator branch
  bounds the inter-branch advantage by their sum.

The coherence hypotheses on the general `runtime` are the standard ones:
monad-morphism laws for `runtime.evalDist` (`heval_pure`, `heval_bind`),
agreement with `𝒟` on lifted `ProbComp` sampling (`heval_liftProbComp`, giving
the fair coin), and totality on `Bool`-valued computations (`hnf`, giving the
per-branch totality the coin-branch decomposition requires). -/
theorem ANO_CCA_Advantage_le_of_spr {ι : Type} {spec : OracleSpec ι}
    [OracleSpec.UniformAnswerMeasure spec]
    {K PK SK C : Type} [DecidableEq C]
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec))
    (adv : ANO_Adversary spec PK C)
    (sim : ProbComp C)
    (heval_pure : ∀ {α : Type} [MeasurableSpace α] (a : α),
      runtime.evalDist (pure a : OracleComp spec α) = Measure.dirac a)
    (heval_bind : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      (mx : OracleComp spec α)
      (f : α → OracleComp spec β),
      Measurable (fun a => runtime.evalDist (f a)) →
      runtime.evalDist (mx >>= f) =
        Measure.bind (runtime.evalDist mx) fun a => runtime.evalDist (f a))
    (heval_liftProbComp : ∀ {α : Type} [MeasurableSpace α] (pc : ProbComp α),
      runtime.evalDist (runtime.liftProbComp pc) = 𝒟[pc])
    (hnf : ∀ (mx : OracleComp spec Bool),
      runtime.evalDist mx {true} + runtime.evalDist mx {false} = 1)
    {sprTrue sprFalse : ℝ}
    (hT : ANO_SPR_Term kem runtime adv.toANO_CCA sim true ≤ sprTrue)
    (hF : ANO_SPR_Term kem runtime adv.toANO_CCA sim false ≤ sprFalse) :
    ANO_CCA_Advantage kem runtime adv.toANO_CCA ≤ sprTrue + sprFalse := by
  -- Fairness of the uniform `Bool` coin, read through `𝒟`.
  have hcoin : 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = 1 / 2 ∧
      𝒟[($ᵗ Bool : ProbComp Bool)] {false} = 1 / 2 := by
    have htrue := SampleableType.evalDist_uniformSample_singleton (α := Bool) true
    have hfalse := SampleableType.evalDist_uniformSample_singleton (α := Bool) false
    have hcard : ((Fintype.card Bool : ℕ) : ENNReal) = 2 := by
      rw [Fintype.card_bool]; norm_num
    rw [hcard] at htrue hfalse
    exact ⟨by rw [htrue]; norm_num, by rw [hfalse]; norm_num⟩
  -- Stage 1: the hidden-bit ANO-CCA game of the lift is the fair-coin branch
  -- over the two fixed branches, with the coin drawn first.
  have hgame : ANO_CCA_Game kem runtime adv.toANO_CCA =
      (𝒟[($ᵗ Bool : ProbComp Bool)]).bind fun b =>
        (if b then ANO_CCA_Branch kem runtime adv.toANO_CCA true
              else ANO_CCA_Branch kem runtime adv.toANO_CCA false) |>.bind
          fun z => Measure.dirac (b == z) := by
    rw [ANO_CCA_Game_eq_coin_bind_branch kem runtime _ heval_pure heval_bind heval_liftProbComp]
    refine congrArg _ (funext fun b => ?_)
    cases b <;> rfl
  -- Stage 2: the bias of the hidden-bit game is the distinguishing advantage
  -- between the branches; totality of each branch is `hnf` at the branch
  -- experiment (`ANO_CCA_Branch … b` is `runtime.evalDist` of an
  -- `OracleComp spec Bool` computation).
  have h_cca : ANO_CCA_Advantage kem runtime adv.toANO_CCA =
      (ANO_CCA_Branch kem runtime adv.toANO_CCA true).boolDistAdvantage
        (ANO_CCA_Branch kem runtime adv.toANO_CCA false) := by
    have htotT : ANO_CCA_Branch kem runtime adv.toANO_CCA true {true} +
        ANO_CCA_Branch kem runtime adv.toANO_CCA true {false} = 1 := hnf _
    have htotF : ANO_CCA_Branch kem runtime adv.toANO_CCA false {true} +
        ANO_CCA_Branch kem runtime adv.toANO_CCA false {false} = 1 := hnf _
    have htT_top : ANO_CCA_Branch kem runtime adv.toANO_CCA true {true} +
        ANO_CCA_Branch kem runtime adv.toANO_CCA true {false} < ⊤ := by
      rw [htotT]; exact ENNReal.one_lt_top
    have htF_top : ANO_CCA_Branch kem runtime adv.toANO_CCA false {true} +
        ANO_CCA_Branch kem runtime adv.toANO_CCA false {false} < ⊤ := by
      rw [htotF]; exact ENNReal.one_lt_top
    have : IsFiniteMeasure (ANO_CCA_Branch kem runtime adv.toANO_CCA true) :=
      ⟨by rw [← MeasureTheory.Measure.apply_true_add_apply_false]; exact htT_top⟩
    have : IsFiniteMeasure (ANO_CCA_Branch kem runtime adv.toANO_CCA false) :=
      ⟨by rw [← MeasureTheory.Measure.apply_true_add_apply_false]; exact htF_top⟩
    rw [ANO_CCA_Advantage, hgame]
    exact MeasureTheory.Measure.boolBiasAdvantage_bind_coin (coin := 𝒟[($ᵗ Bool : ProbComp Bool)])
      hcoin.1 hcoin.2 htotT htotF
  -- Stage 3: branch-wise SPR bounds via the triangle inequality. The `true`
  -- SPR term is definitionally the `true`-branch-to-simulator advantage; the
  -- `false` SPR term is the same advantage read on the other argument order.
  have htriT : (ANO_CCA_Branch kem runtime adv.toANO_CCA true).boolDistAdvantage
      (ANO_CCA_Branch kem runtime adv.toANO_CCA false) ≤
      ANO_SPR_Term kem runtime adv.toANO_CCA sim true +
      ANO_SPR_Term kem runtime adv.toANO_CCA sim false := by
    have hfinT : IsFiniteMeasure (ANO_CCA_Branch kem runtime adv.toANO_CCA true) :=
      ⟨by rw [← MeasureTheory.Measure.apply_true_add_apply_false]; exact (hnf _).trans_lt ENNReal.one_lt_top⟩
    have hfinS : IsFiniteMeasure (ANO_CCA_SimBranch kem runtime adv.toANO_CCA sim) :=
      ⟨by rw [← MeasureTheory.Measure.apply_true_add_apply_false]; exact (hnf _).trans_lt ENNReal.one_lt_top⟩
    have hfinF : IsFiniteMeasure (ANO_CCA_Branch kem runtime adv.toANO_CCA false) :=
      ⟨by rw [← MeasureTheory.Measure.apply_true_add_apply_false]; exact (hnf _).trans_lt ENNReal.one_lt_top⟩
    have := hfinT; have := hfinS; have := hfinF
    have h := MeasureTheory.Measure.boolDistAdvantage_triangle
      (μ := ANO_CCA_Branch kem runtime adv.toANO_CCA true)
      (ν := ANO_CCA_SimBranch kem runtime adv.toANO_CCA sim)
      (ρ := ANO_CCA_Branch kem runtime adv.toANO_CCA false)
    rw [show ANO_SPR_Term kem runtime adv.toANO_CCA sim false =
        (ANO_CCA_SimBranch kem runtime adv.toANO_CCA sim).boolDistAdvantage
          (ANO_CCA_Branch kem runtime adv.toANO_CCA false) from
        MeasureTheory.Measure.boolDistAdvantage_comm _ _]
    exact h
  calc ANO_CCA_Advantage kem runtime adv.toANO_CCA
      = (ANO_CCA_Branch kem runtime adv.toANO_CCA true).boolDistAdvantage
          (ANO_CCA_Branch kem runtime adv.toANO_CCA false) := h_cca
    _ ≤ ANO_SPR_Term kem runtime adv.toANO_CCA sim true +
        ANO_SPR_Term kem runtime adv.toANO_CCA sim false := htriT
    _ ≤ sprTrue + sprFalse := add_le_add hT hF

/-- **The ANO-CCA SPR bound for the FULL CCA adversary** — the
decomposition and the branch-wise SPR triangle are generic in the adversary:
the lift-specific step in the earlier theorem (`toANO_CCA`'s phases re-running)
was never needed for the coin-branch rewrite — the game's own phases are what
the branch experiments re-run, for *any* adversary. Hence a decap-*querying*
adversary's ANO-CCA advantage is bounded by the same two per-branch SPR terms:
distinguishing honest encapsulation under key `b` from the key-independent
simulator `sim`, in the full CCA context with live decapsulation oracles.

This is the shape Maram–Xagawa (PKC 2023, eprint 2022/1696) need on the way to
their SPR-CCA ⇒ ANO-CCA corollary: what remains to close the deployed-adversary
claim is bounding the SPR terms themselves for ML-KEM-768 — the seeded-MLWE
chain of `SPRTwoHop` plus the ROM/PRF and collision terms their Theorem 2
names. Same runtime-coherence hypotheses as the lifted variant; proved with
the identical tactic structure (verified against the paper text, see
Maram–Xagawa, eprint 2022/1696). -/
theorem ANO_CCA_Advantage_le_of_spr_full {ι : Type} {spec : OracleSpec ι}
    [OracleSpec.UniformAnswerMeasure spec]
    {K PK SK C : Type} [DecidableEq C]
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec))
    (adv : ANO_CCA_Adversary spec PK C K)
    (sim : ProbComp C)
    (heval_pure : ∀ {α : Type} [MeasurableSpace α] (a : α),
      runtime.evalDist (pure a : OracleComp spec α) = Measure.dirac a)
    (heval_bind : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      (mx : OracleComp spec α)
      (f : α → OracleComp spec β),
      Measurable (fun a => runtime.evalDist (f a)) →
      runtime.evalDist (mx >>= f) =
        Measure.bind (runtime.evalDist mx) fun a => runtime.evalDist (f a))
    (heval_liftProbComp : ∀ {α : Type} [MeasurableSpace α] (pc : ProbComp α),
      runtime.evalDist (runtime.liftProbComp pc) = 𝒟[pc])
    (hnf : ∀ (mx : OracleComp spec Bool),
      runtime.evalDist mx {true} + runtime.evalDist mx {false} = 1)
    {sprTrue sprFalse : ℝ}
    (hT : ANO_SPR_Term kem runtime adv sim true ≤ sprTrue)
    (hF : ANO_SPR_Term kem runtime adv sim false ≤ sprFalse) :
    ANO_CCA_Advantage kem runtime adv ≤ sprTrue + sprFalse := by
  -- Fairness of the uniform `Bool` coin, read through `𝒟`.
  have hcoin : 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = 1 / 2 ∧
      𝒟[($ᵗ Bool : ProbComp Bool)] {false} = 1 / 2 := by
    have htrue := SampleableType.evalDist_uniformSample_singleton (α := Bool) true
    have hfalse := SampleableType.evalDist_uniformSample_singleton (α := Bool) false
    have hcard : ((Fintype.card Bool : ℕ) : ENNReal) = 2 := by
      rw [Fintype.card_bool]; norm_num
    rw [hcard] at htrue hfalse
    exact ⟨by rw [htrue]; norm_num, by rw [hfalse]; norm_num⟩
  -- Stage 1: the hidden-bit ANO-CCA game of the lift is the fair-coin branch
  -- over the two fixed branches, with the coin drawn first. Both sides of each
  -- branch are the same computation, because the game's adversary is exactly
  -- the lift `adv` whose phases the branch experiments re-run.
  have hgame : ANO_CCA_Game kem runtime adv =
      (𝒟[($ᵗ Bool : ProbComp Bool)]).bind fun b =>
        (if b then ANO_CCA_Branch kem runtime adv true
              else ANO_CCA_Branch kem runtime adv false) |>.bind
          fun z => Measure.dirac (b == z) := by
    rw [ANO_CCA_Game_eq_coin_bind_branch kem runtime _ heval_pure heval_bind heval_liftProbComp]
    refine congrArg _ (funext fun b => ?_)
    cases b <;> rfl
  -- Stage 2: the bias of the hidden-bit game is the distinguishing advantage
  -- between the branches; totality of each branch is `hnf` at the branch
  -- experiment (`ANO_CCA_Branch … b` is `runtime.evalDist` of an
  -- `OracleComp spec Bool` computation).
  have h_cca : ANO_CCA_Advantage kem runtime adv =
      (ANO_CCA_Branch kem runtime adv true).boolDistAdvantage
        (ANO_CCA_Branch kem runtime adv false) := by
    have htotT : ANO_CCA_Branch kem runtime adv true {true} +
        ANO_CCA_Branch kem runtime adv true {false} = 1 := hnf _
    have htotF : ANO_CCA_Branch kem runtime adv false {true} +
        ANO_CCA_Branch kem runtime adv false {false} = 1 := hnf _
    have htT_top : ANO_CCA_Branch kem runtime adv true {true} +
        ANO_CCA_Branch kem runtime adv true {false} < ⊤ := by
      rw [htotT]; exact ENNReal.one_lt_top
    have htF_top : ANO_CCA_Branch kem runtime adv false {true} +
        ANO_CCA_Branch kem runtime adv false {false} < ⊤ := by
      rw [htotF]; exact ENNReal.one_lt_top
    have : IsFiniteMeasure (ANO_CCA_Branch kem runtime adv true) :=
      ⟨by rw [← MeasureTheory.Measure.apply_true_add_apply_false]; exact htT_top⟩
    have : IsFiniteMeasure (ANO_CCA_Branch kem runtime adv false) :=
      ⟨by rw [← MeasureTheory.Measure.apply_true_add_apply_false]; exact htF_top⟩
    rw [ANO_CCA_Advantage, hgame]
    exact MeasureTheory.Measure.boolBiasAdvantage_bind_coin hcoin.1 hcoin.2 htotT htotF
  -- Stage 3: branch-wise SPR bounds via the triangle inequality. The `true`
  -- SPR term is definitionally the `true`-branch-to-simulator advantage; the
  -- `false` SPR term is the same advantage read on the other argument order.
  have htriT : (ANO_CCA_Branch kem runtime adv true).boolDistAdvantage
      (ANO_CCA_Branch kem runtime adv false) ≤
      ANO_SPR_Term kem runtime adv sim true +
      ANO_SPR_Term kem runtime adv sim false := by
    have hfinT : IsFiniteMeasure (ANO_CCA_Branch kem runtime adv true) :=
      ⟨by rw [← MeasureTheory.Measure.apply_true_add_apply_false]; exact (hnf _).trans_lt ENNReal.one_lt_top⟩
    have hfinS : IsFiniteMeasure (ANO_CCA_SimBranch kem runtime adv sim) :=
      ⟨by rw [← MeasureTheory.Measure.apply_true_add_apply_false]; exact (hnf _).trans_lt ENNReal.one_lt_top⟩
    have hfinF : IsFiniteMeasure (ANO_CCA_Branch kem runtime adv false) :=
      ⟨by rw [← MeasureTheory.Measure.apply_true_add_apply_false]; exact (hnf _).trans_lt ENNReal.one_lt_top⟩
    have := hfinT; have := hfinS; have := hfinF
    have h := MeasureTheory.Measure.boolDistAdvantage_triangle
      (μ := ANO_CCA_Branch kem runtime adv true)
      (ν := ANO_CCA_SimBranch kem runtime adv sim)
      (ρ := ANO_CCA_Branch kem runtime adv false)
    rw [show ANO_SPR_Term kem runtime adv sim false =
        (ANO_CCA_SimBranch kem runtime adv sim).boolDistAdvantage
          (ANO_CCA_Branch kem runtime adv false) from
        MeasureTheory.Measure.boolDistAdvantage_comm _ _]
    exact h
  calc ANO_CCA_Advantage kem runtime adv
      = (ANO_CCA_Branch kem runtime adv true).boolDistAdvantage
          (ANO_CCA_Branch kem runtime adv false) := h_cca
    _ ≤ ANO_SPR_Term kem runtime adv sim true +
        ANO_SPR_Term kem runtime adv sim false := htriT
    _ ≤ sprTrue + sprFalse := add_le_add hT hF

end OracleGames

end KEM

/-! ## The KEM-based stealth scheme and the reduction -/

variable {PK SK C K : Type}

/-- Stealth scheme from a KEM: announcement = ciphertext, detection = "did
decapsulation succeed". A teaching model, not the scheme -- on an
implicit-rejection KEM its `scan` is the constant `true`. -/
def StealthScheme.ofKEM (kem : KEM PK SK C K) : StealthScheme PK SK C where
  keygen := kem.keygen
  announce pk := do
    let (c, _) ← kem.encaps pk
    pure c
  scan sk c := do
    let k ← kem.decaps sk c
    pure k.isSome

/-- **The reduction.** Unlinkability of the KEM-based stealth scheme EQUALS the
KEM's anonymity advantage: with the announcement modelled as the ciphertext, the
two experiments are the same computation. -/
theorem unlinkAdvantage_ofKEM_eq_anonAdvantage
    (kem : KEM PK SK C K) (adv : StealthScheme.UnlinkAdv PK C) :
    (StealthScheme.ofKEM kem).unlinkAdvantage adv = kem.anonAdvantage adv := by
  unfold StealthScheme.unlinkAdvantage KEM.anonAdvantage
  congr 1
  simp only [StealthScheme.UnlinkExp, KEM.AnonExp, StealthScheme.unlinkSetup,
    KEM.anonSetup, StealthScheme.unlinkBranch, KEM.anonBranch,
    StealthScheme.ofKEM, bind_assoc, pure_bind]

/-! ## Folding in the view tag and stealth address

The announcement is `(ciphertext, auxGen sharedSecret pk)`. Unlinkability then
rests on three separate things -- shared-secret hiding, key independence of the
auxiliary data, and ciphertext anonymity -- and the bound below names each
rather than merging them. See `docs/announcement-model.md`. -/

variable {Aux : Type}

/-- Stealth scheme from a KEM with a full announcement: ciphertext plus
`auxGen sharedSecret pk`. Detection recomputes the auxiliary data from the
decapsulated secret and the recipient's OWN key, hence the `SK × PK` state. -/
def StealthScheme.ofKEMFull [DecidableEq Aux] (kem : KEM PK SK C K)
    (auxGen : K → PK → Aux) : StealthScheme PK (SK × PK) (C × Aux) where
  keygen := do
    let ks ← kem.keygen
    pure (ks.1, (ks.2, ks.1))
  announce pk := do
    let ck ← kem.encaps pk
    pure (ck.1, auxGen ck.2 pk)
  scan sk ca := do
    let k? ← kem.decaps sk.1 ca.1
    pure (k?.elim false fun k => decide (ca.2 = auxGen k sk.2))

/-- **Detection completeness.** A recipient always detects an announcement
addressed to them, given only VCVio's `KEMScheme.PerfectlyCorrect`. That
hypothesis is doing the work: `deadKEM_ofKEMFull_not_perfectlyComplete`. -/
theorem perfectlyComplete_ofKEMFull [DecidableEq K] [DecidableEq Aux]
    (kem : KEM PK SK C K) (auxGen : K → PK → Aux)
    (hkem : kem.PerfectlyCorrect ProbCompRuntime.probComp) :
    (StealthScheme.ofKEMFull kem auxGen).PerfectlyComplete := by
  have hCE : (StealthScheme.ofKEMFull kem auxGen).CorrectExp =
      (do let a ← kem.run
          pure (a.2.2.elim false fun k => decide (auxGen a.2.1.2 a.1.1 = auxGen k a.1.1))) := by
    simp only [StealthScheme.CorrectExp, StealthScheme.ofKEMFull, KEM.run,
      bind_assoc, pure_bind]
  rw [StealthScheme.PerfectlyComplete, hCE]
  have hinner1 : Pr{let a ← kem.run}[decide (a.2.2 = some a.2.1.2) = true] = 1 := by
    have hpr : Pr{let a ← kem.run}[decide (a.2.2 = some a.2.1.2) = true] =
        Pr{let x ← KEMScheme.correctnessExperiment kem}[x = true] := by
      simp only [KEM.correctExp_eq (kem := kem), bind_pure_comp, prEvent_norm]
    rw [hpr, prEvent_eq_evalDist_singleton]
    exact hkem
  have himp : ∀ a ∈ support kem.run,
      (decide (a.2.2 = some a.2.1.2) = true) →
      ((a.2.2.elim false fun k =>
        decide (auxGen a.2.1.2 a.1.1 = auxGen k a.1.1)) = true) := by
    intro a _ ha
    simp only [decide_eq_true_eq] at ha
    rw [show a.2.2 = some a.2.1.2 from ha]
    simp only [Option.elim_some]
    rfl
  simp only [bind_pure_comp]
  rw [prEvent_map kem.run
    (fun a => a.2.2.elim false fun k =>
      decide (auxGen a.2.1.2 a.1.1 = auxGen k a.1.1)) (· = true)]
  apply le_antisymm (prEvent_le_one _) _
  calc (1 : ENNReal) = Pr{let a ← kem.run}[decide (a.2.2 = some a.2.1.2) = true] :=
        hinner1.symm
    _ ≤ Pr{let a ← kem.run}[
          (a.2.2.elim false fun k =>
            decide (auxGen a.2.1.2 a.1.1 = auxGen k a.1.1)) = true] :=
        prEvent_mono_of_support (m := OracleComp unifSpec) kem.run _ _ himp
/-- The unlinkability prefix of the full-announcement scheme is the KEM's
anonymity prefix: both draw two keypairs and publish the public keys. -/
theorem unlinkSetup_ofKEMFull [DecidableEq Aux] (kem : KEM PK SK C K)
    (auxGen : K → PK → Aux) :
    (StealthScheme.ofKEMFull kem auxGen).unlinkSetup = kem.anonSetup := by
  simp only [StealthScheme.unlinkSetup, KEM.anonSetup, StealthScheme.ofKEMFull,
    bind_assoc, pure_bind]

variable [SampleableType K]

/-- The ciphertext-anonymity adversary induced by a full-announcement one: it
synthesizes the auxiliary data from a FRESH random shared secret and a FIXED
public key, recipient 0's. See `docs/announcement-model.md`. -/
def StealthScheme.UnlinkAdv.cipherOf
    (adv : StealthScheme.UnlinkAdv PK (C × Aux)) (auxGen : K → PK → Aux) :
    StealthScheme.UnlinkAdv PK C :=
  fun pk0 pk1 c => do
    let k' ← ($ᵗ K)
    adv pk0 pk1 (c, auxGen k' pk0)

variable (kem : KEM PK SK C K) (auxGen : K → PK → Aux)
  (adv : StealthScheme.UnlinkAdv PK (C × Aux))

/-- The intermediate game on branch `b`: same ciphertext and same public key,
but the auxiliary data is built from a fresh random shared secret. -/
def randAuxBranch (b : Bool) (a : PK × PK) : ProbComp Bool := do
  let (c, _) ← kem.encaps (if b then a.2 else a.1)
  let k' ← ($ᵗ K)
  adv a.1 a.2 (c, auxGen k' (if b then a.2 else a.1))

/-- On the `b = 0` branch the intermediate game IS the anonymity game of the
induced ciphertext adversary: `cipherOf` fixes recipient 0's key, which is the
key that branch encapsulates to anyway. -/
theorem randAuxBranch_false :
    randAuxBranch kem auxGen adv false = kem.anonBranch (adv.cipherOf auxGen) false := rfl

variable [DecidableEq Aux]

/-- Shared-secret-hiding advantage on branch `b`: real shared secret versus a
fresh random key, from the SAME public key on both sides. A KEM IND-CPA
advantage (`sharedSecretHiding_eq_indCpaAdvantage`). -/
noncomputable def sharedSecretHiding (b : Bool) : ℝ :=
  ((StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
      (StealthScheme.ofKEMFull kem auxGen).unlinkBranch adv b).boolDistAdvantage
    ((StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
      randAuxBranch kem auxGen adv b)

/-- **The term the shared-secret-only model was missing.** With the shared secret
already idealized, does the auxiliary data still betray WHICH public key built
it? For this scheme that is the blinding argument (`ConstructionA`). -/
noncomputable def auxKeyIndependence : ℝ :=
  ((StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
      randAuxBranch kem auxGen adv true).boolDistAdvantage
    (kem.anonSetup >>= kem.anonBranch (adv.cipherOf auxGen) true)

/-- **The faithful reduction.** With the view tag and stealth address folded in,
unlinkability is bounded by anonymity, `auxKeyIndependence`, and one
shared-secret-hiding term per branch. Triangle inequality over `randAuxBranch`. -/
theorem unlinkAdvantage_ofKEMFull_le :
    (StealthScheme.ofKEMFull kem auxGen).unlinkAdvantage adv ≤
      sharedSecretHiding kem auxGen adv true
      + auxKeyIndependence kem auxGen adv
      + kem.anonAdvantage (adv.cipherOf auxGen)
      + sharedSecretHiding kem auxGen adv false := by
  have hQf : kem.anonSetup >>= kem.anonBranch (adv.cipherOf auxGen) false =
      (StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
        randAuxBranch kem auxGen adv false := by
    rw [randAuxBranch_false, unlinkSetup_ofKEMFull]
  rw [StealthScheme.unlinkAdvantage_eq_branchDistAdvantage,
    KEM.anonAdvantage_eq_branchDistAdvantage]
  unfold sharedSecretHiding auxKeyIndependence
  rw [hQf, ProbComp.boolDistAdvantage_comm
    ((StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
      (StealthScheme.ofKEMFull kem auxGen).unlinkBranch adv false)]
  set Pt := (StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
    (StealthScheme.ofKEMFull kem auxGen).unlinkBranch adv true
  set Pf := (StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
    (StealthScheme.ofKEMFull kem auxGen).unlinkBranch adv false
  set Mt := (StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
    randAuxBranch kem auxGen adv true
  set Mf := (StealthScheme.ofKEMFull kem auxGen).unlinkSetup >>=
    randAuxBranch kem auxGen adv false
  set Qt := kem.anonSetup >>= kem.anonBranch (adv.cipherOf auxGen) true
  calc Pt.boolDistAdvantage Pf
      ≤ Pt.boolDistAdvantage Mt + Mt.boolDistAdvantage Pf :=
        PFunctor.FreeM.boolDistAdvantage_triangle Pt Mt Pf
    _ ≤ Pt.boolDistAdvantage Mt + (Mt.boolDistAdvantage Qt + Qt.boolDistAdvantage Pf) := by
        gcongr
        exact PFunctor.FreeM.boolDistAdvantage_triangle Mt Qt Pf
    _ ≤ Pt.boolDistAdvantage Mt + (Mt.boolDistAdvantage Qt
          + (Qt.boolDistAdvantage Mf + Mf.boolDistAdvantage Pf)) := by
        gcongr
        exact PFunctor.FreeM.boolDistAdvantage_triangle Qt Mf Pf
    _ = Pt.boolDistAdvantage Mt + Mt.boolDistAdvantage Qt
          + Qt.boolDistAdvantage Mf + Mf.boolDistAdvantage Pf := by
        ring


/-! ## The `probComp` runtime coherence bundle, discharged once

The ANO-CCA reductions (`ANO_CCA_Advantage_le_of_spr`, `..._full`) carry the
coherence of a general `ProbCompRuntime` as four explicit hypotheses
(`heval_pure`, `heval_bind`, `heval_liftProbComp`, `hnf`). At the canonical
`probComp` runtime every one of them is a theorem: uniform-spec `OracleComp`s
never fail (pure returns and uniform queries are total, bind preserves
totality), so consumers at `unifSpec`/`probComp` discharge the bundle with
these lemmas instead of re-proving it. -/

/-- The `hnf` totality hypothesis of the ANO-CCA reductions, at `probComp`
(measure mass form; `probComp.evalDist` is `𝒟` definitionally). -/
theorem probComp_hnf : ∀ (mx : OracleComp unifSpec Bool),
    ProbCompRuntime.probComp.evalDist mx {true} +
      ProbCompRuntime.probComp.evalDist mx {false} = 1 := by
  intro mx
  rw [Measure.apply_true_add_apply_false]
  exact evalDist_apply_univ_eq_one mx

/-- The `heval_pure` coherence hypothesis of the ANO-CCA reductions, at
`probComp`: evaluation of a pure return is the Dirac measure. -/
theorem probComp_heval_pure : ∀ {α : Type} [MeasurableSpace α] (a : α),
    ProbCompRuntime.probComp.evalDist (pure a : OracleComp unifSpec α) = Measure.dirac a := by
  intro α _ a
  exact evalDist_pure a

/-- The `heval_bind` coherence hypothesis: evaluation commutes with bind. -/
theorem probComp_heval_bind : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (mx : OracleComp unifSpec α)
    (f : α → OracleComp unifSpec β),
    Measurable (fun a => ProbCompRuntime.probComp.evalDist (f a)) →
    ProbCompRuntime.probComp.evalDist (mx >>= f) =
      Measure.bind (ProbCompRuntime.probComp.evalDist mx)
        fun a => ProbCompRuntime.probComp.evalDist (f a) := by
  intro α β _ _ mx f hf
  exact evalDist_bind mx f hf

/-- The `heval_liftProbComp` coherence hypothesis: the identity lift evaluates
to the plain `ProbComp` distribution (`probComp.evalDist` is `𝒟` definitionally). -/
theorem probComp_heval_liftProbComp : ∀ {α : Type} [MeasurableSpace α] (pc : ProbComp α),
    ProbCompRuntime.probComp.evalDist (ProbCompRuntime.probComp.liftProbComp pc) = 𝒟[pc] := by
  intro α _ pc
  rfl
end PqStealth
