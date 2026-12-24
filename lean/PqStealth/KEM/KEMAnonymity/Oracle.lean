import PqStealth.KEM.KEMAnonymity.Basic
import ToMathlib.MeasureTheory.Measure.Bool
import VCVio.CryptoFoundations.KeyEncapMech
import VCVio.EvalDist.Kernel
import VCVio.OracleComp.EvalDist.AnswerMeasure

/-!
# ANO-CPA and ANO-CCA oracle games

The two-phase recipient-anonymity games `ANO_CPA_*` and `ANO_CCA_*` over one decapsulation oracle shared by both recipients, the oracle-ignoring embedding of a CPA adversary into the CCA game, and its simulation lemmas.

## Main definitions

* `PqStealth.KEM.ANO_CPA_Advantage`: bias of the hidden-bit ANO-CPA guessing game
* `PqStealth.KEM.ANO_CCA_Advantage`: bias of the hidden-bit ANO-CCA guessing game
* `PqStealth.KEM.anoPreChallengeImpl`: real decapsulation under the selected key
* `PqStealth.KEM.anoPostChallengeImpl`: the challenge ciphertext maps to `none` under either key
* `PqStealth.KEM.ANO_Adversary.toANO_CCA`: embeds a CPA adversary by ignoring the oracle

## Main statements

* `PqStealth.KEM.simulateQ_toANO_CCA`: the game handler composed with the lift is the identity
-/

open OracleComp OracleSpec MeasureTheory

namespace PqStealth

namespace KEM

/-! ## Recipient anonymity as a security game

Two variants, mirroring VCVio's `IND-CPA` / `IND-CCA` split. VCVio's own
`KEMScheme.ANO_*` games are key-revealing (see `UpstreamANO`).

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
    (⟨fun (bc : Bool × C) => if bc.1 then kem.decaps sk1 bc.2 else kem.decaps sk0 bc.2⟩ :
      QueryImpl ((Bool × C) →ₒ Option K) (OracleComp spec))

/-- Post-challenge ANO-CCA oracle implementation: the challenge ciphertext maps
to `none` under either key, everything else decapsulates for real. -/
def anoPostChallengeImpl {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}
    (kem : KEMScheme (OracleComp spec) K PK SK C) [DecidableEq C]
    (sk0 sk1 : SK) (cStar : C) :
    QueryImpl (anonOracleSpec spec C K) (OracleComp spec) :=
  (HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec)) +
    (⟨fun (bc : Bool × C) => if bc.2 = cStar then return none
      else if bc.1 then kem.decaps sk1 bc.2 else kem.decaps sk0 bc.2⟩ :
      QueryImpl ((Bool × C) →ₒ Option K) (OracleComp spec))

/-- ANO-CCA experiment: the hidden bit picks which key encapsulates the
challenge ciphertext; both decapsulation oracles stay live throughout, each
masking its own challenge (output measure).

**Deliberately not upstream's game — do not replace with an alias.**
`VCVio.CryptoFoundations.KeyEncapMech.ANO` defines an `ANO_CCA_Game` whose
`ANO_CCA_Adversary.postChallenge : State → C → K → …` receives the
*encapsulated key* (Grubbs–Maram–Paterson, key-revealing). The adversary here
is **ciphertext-only** (`postChallenge : State → C → …`). These are different
adversary classes; the local one is strictly weaker, so aliasing would silently
strengthen every downstream statement (`ANO_SPR_Term`, the ANO-CCA assumption
layer, the scheme capstones). The bridge is proved in
`PqStealth/KEM/UpstreamANO.lean` (`ANO_CCA_Advantage_eq_upstream`): a ciphertext-only
adversary embeds as a key-revealing one that ignores `kStar`, and its local
advantage equals upstream's advantage of the embedding. -/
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
    simp only [OracleQuery.liftM_add_left_query, simulateQ_query, OracleQuery.input_query,
      add_apply_inl, OracleQuery.cont_query, QueryImpl.add_apply_inl, QueryImpl.id'_apply, id_map,
      QueryImpl.liftTarget_apply, QueryImpl.id_apply]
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


end OracleGames

end KEM

end PqStealth
