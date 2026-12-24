import PqStealth.KEM.KEMAnonymity.Oracle

/-!
# The match-oracle (plaintext-checking) anonymity game

ERC-8441 never hands an outsider a decapsulation oracle, but a wallet that auto-sweeps or an
indexer API that reports "this announcement is mine" answers one bit per adversarially crafted
announcement. That is a **plaintext-checking oracle**

`PCO(β, c, k) = [decaps(sk_β, c) = some k]`

for the recipient key selected by `β`: weaker than the decapsulation oracle of `ANO_CCA_Game`,
since it returns a bit and never a key. `ANO_PCA_Game` is the anonymity game with this oracle in
place of the decapsulation oracle; as in `ANO_CCA_Game` the challenge ciphertext is masked, so
its match answer is `false` under both keys.

`ANO_PCA_Advantage_eq_ANO_CCA` shows the match-oracle game **is** the ANO-CCA game of an embedded
adversary (`ANO_PCA_Adversary.toANO_CCA`, one decapsulation query and a comparison per match
query). So every ANO-CCA bound for a KEM bounds its ANO-PCA advantage, and ANO-PCA is the smaller
target. The threat model is `lean/docs/active-security/match-oracle-threat-model.md`.

Nothing here bounds either advantage for a particular KEM.

## Main definitions

* `PqStealth.KEM.ANO_PCA_Game`: the ANO-PCA game
* `PqStealth.KEM.ANO_PCA_Advantage`: the ANO-PCA advantage
* `PqStealth.KEM.ANO_PCA_Adversary.toANO_CCA`: the CCA adversary that answers each match query
  with one decapsulation query
* `PqStealth.KEM.pcoOfDecaps`: the match oracle answered from a decapsulation handler
* `PqStealth.KEM.pcaToCcaImpl`: the embedding handler

## Main statements

* `PqStealth.KEM.ANO_PCA_Advantage_eq_ANO_CCA`: the match-oracle game is the CCA game of the
  embedded adversary
-/

open OracleComp OracleSpec

namespace PqStealth

namespace KEM

/-- Oracle interface of the match-oracle (plaintext-checking) anonymity game: the ambient `spec` plus
`(β, c, k) ↦ [decaps(sk_β, c) = some k]`. One bit per query, never a key. -/
@[reducible] def pcaOracleSpec {ι : Type} (spec : OracleSpec ι) (C K : Type) :
    OracleSpec (ι ⊕ Bool × C × K) :=
  spec + ((Bool × C × K) →ₒ Bool)

/-- Two-phase ciphertext-only anonymity adversary with a match oracle for both keys. -/
structure ANO_PCA_Adversary {ι : Type} (spec : OracleSpec ι) (PK C K : Type) where
  /-- Internal adversary state carried across the challenge. -/
  State : Type
  /-- Pre-challenge phase: sees both public keys, may query the match oracle. -/
  preChallenge : PK → PK → OracleComp (pcaOracleSpec spec C K) State
  /-- Post-challenge phase: sees the state and the challenge ciphertext, oracle still live. -/
  postChallenge : State → C → OracleComp (pcaOracleSpec spec C K) Bool

section impl
variable {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type} [DecidableEq K]

/-- the match oracle answered from a decapsulation handler -/
def pcoOfDecaps (dec : (Bool × C) → OracleComp spec (Option K)) :
    QueryImpl ((Bool × C × K) →ₒ Bool) (OracleComp spec) :=
  ⟨fun x => (fun o => decide (o = some x.2.2)) <$> dec (x.1, x.2.1)⟩

/-- Pre-challenge match-oracle implementation: real decapsulation under the key selected by the
Boolean, compared with the guess. -/
def anoPrePcaImpl (kem : KEMScheme (OracleComp spec) K PK SK C) (sk0 sk1 : SK) :
    QueryImpl (pcaOracleSpec spec C K) (OracleComp spec) :=
  (HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec)) +
    pcoOfDecaps (fun bc => if bc.1 then kem.decaps sk1 bc.2 else kem.decaps sk0 bc.2)

/-- post-challenge: the challenge ciphertext is masked, so its match answer is `false` under both keys -/
def anoPostPcaImpl [DecidableEq C] (kem : KEMScheme (OracleComp spec) K PK SK C)
    (sk0 sk1 : SK) (cStar : C) : QueryImpl (pcaOracleSpec spec C K) (OracleComp spec) :=
  (HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec)) +
    pcoOfDecaps (fun bc => if bc.2 = cStar then return none
      else if bc.1 then kem.decaps sk1 bc.2 else kem.decaps sk0 bc.2)

/-- ANO-PCA game. -/
noncomputable def ANO_PCA_Game [OracleSpec.AnswerMeasure spec] [DecidableEq C]
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec))
    (adv : ANO_PCA_Adversary spec PK C K) : MeasureTheory.Measure Bool :=
  runtime.evalDist do
    let (pk0, sk0) ← kem.keygen
    let (pk1, sk1) ← kem.keygen
    let st ← simulateQ (anoPrePcaImpl kem sk0 sk1) (adv.preChallenge pk0 pk1)
    let b ← runtime.liftProbComp ($ᵗ Bool)
    let (cStar, _) ← kem.encaps (if b then pk1 else pk0)
    let b' ← simulateQ (anoPostPcaImpl kem sk0 sk1 cStar) (adv.postChallenge st cStar)
    return (b == b')

/-- ANO-PCA advantage. -/
noncomputable def ANO_PCA_Advantage [OracleSpec.AnswerMeasure spec] [DecidableEq C]
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec))
    (adv : ANO_PCA_Adversary spec PK C K) : ℝ :=
  (ANO_PCA_Game kem runtime adv).boolBiasAdvantage

/-- the embedding handler -/
def pcaToCcaImpl : QueryImpl (pcaOracleSpec spec C K) (OracleComp (anonOracleSpec spec C K)) :=
  (HasQuery.toQueryImpl (spec := spec) (m := OracleComp (anonOracleSpec spec C K))) +
    (⟨fun x : Bool × C × K => (fun o => decide (o = some x.2.2)) <$>
      (query (spec := anonOracleSpec spec C K) (Sum.inr (x.1, x.2.1)) :
        OracleComp (anonOracleSpec spec C K) (Option K))⟩ :
      QueryImpl ((Bool × C × K) →ₒ Bool) (OracleComp (anonOracleSpec spec C K)))

/-- The CCA adversary that answers each match query with one decapsulation query. -/
def ANO_PCA_Adversary.toANO_CCA (adv : ANO_PCA_Adversary spec PK C K) :
    ANO_CCA_Adversary spec PK C K where
  State := adv.State
  preChallenge pk0 pk1 := simulateQ (pcaToCcaImpl (K := K) (C := C)) (adv.preChallenge pk0 pk1)
  postChallenge st c := simulateQ (pcaToCcaImpl (K := K) (C := C)) (adv.postChallenge st c)

theorem simulateQ_pcaToCcaImpl_pre (kem : KEMScheme (OracleComp spec) K PK SK C) (sk0 sk1 : SK)
    {α : Type} (oa : OracleComp (pcaOracleSpec spec C K) α) :
    simulateQ (anoPreChallengeImpl kem sk0 sk1) (simulateQ (pcaToCcaImpl (K := K) (C := C)) oa)
      = simulateQ (anoPrePcaImpl kem sk0 sk1) oa := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  ext t
  rcases t with t | x
  · simp only [QueryImpl.compose, pcaToCcaImpl, anoPreChallengeImpl, anoPrePcaImpl,
      ]
    erw [QueryImpl.add_apply_inl, QueryImpl.add_apply_inl]
    simp only [HasQuery.toQueryImpl]
    exact QueryImpl.simulateQ_add_liftM_query_left _ _ t
  · simp only [QueryImpl.compose, pcaToCcaImpl, anoPreChallengeImpl, anoPrePcaImpl]
    erw [QueryImpl.add_apply_inr, QueryImpl.add_apply_inr]
    rw [simulateQ_map]
    congr 1
    exact QueryImpl.simulateQ_add_query_right _ _ _

theorem simulateQ_pcaToCcaImpl_post [DecidableEq C] (kem : KEMScheme (OracleComp spec) K PK SK C) (sk0 sk1 : SK)
    (cStar : C) {α : Type} (oa : OracleComp (pcaOracleSpec spec C K) α) :
    simulateQ (anoPostChallengeImpl kem sk0 sk1 cStar) (simulateQ (pcaToCcaImpl (K := K) (C := C)) oa)
      = simulateQ (anoPostPcaImpl kem sk0 sk1 cStar) oa := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  ext t
  rcases t with t | x
  · simp only [QueryImpl.compose, pcaToCcaImpl, anoPostChallengeImpl, anoPostPcaImpl]
    erw [QueryImpl.add_apply_inl, QueryImpl.add_apply_inl]
    simp only [HasQuery.toQueryImpl]
    exact QueryImpl.simulateQ_add_liftM_query_left _ _ t
  · simp only [QueryImpl.compose, pcaToCcaImpl, anoPostChallengeImpl, anoPostPcaImpl]
    erw [QueryImpl.add_apply_inr, QueryImpl.add_apply_inr]
    rw [simulateQ_map]
    congr 1
    exact QueryImpl.simulateQ_add_query_right _ _ _

/-- **Target (statement only).** The match-oracle game is the CCA game of the embedded adversary,
so `ANO-PCA ≤ ANO-CCA` (here with equality). -/
theorem ANO_PCA_Advantage_eq_ANO_CCA [OracleSpec.AnswerMeasure spec] [DecidableEq C]
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) (adv : ANO_PCA_Adversary spec PK C K) :
    ANO_PCA_Advantage kem runtime adv = ANO_CCA_Advantage kem runtime adv.toANO_CCA := by
  unfold ANO_PCA_Advantage ANO_CCA_Advantage ANO_PCA_Game ANO_CCA_Game
  simp only [ANO_PCA_Adversary.toANO_CCA, simulateQ_pcaToCcaImpl_pre, simulateQ_pcaToCcaImpl_post]

end impl

end KEM

end PqStealth
