import PqStealth.KEM.MatchOracle
import PqStealth.Erc8441.ScannerErc

/-!
# Scanner timing as a stage oracle

An ERC-8441 scanner (scan procedure §2.5; the errors and skips are tabulated in §2.7) processes
one announcement in stages: decapsulate both legs, compare the view tag, derive the offset,
compare the address. A scanner that returns early leaks, through its running time, how far an
announcement got. This module models that leak.

**Modelling assumption.** Every primitive (ECDH, ML-KEM decapsulation, the hashes, scalar
multiplication) runs in time independent of its data, so the observable cost of one scan is a
function of the stage it stopped at: `scanCost cost = cost <$> stage`. Timing variation inside a
primitive is outside this model.

`stageOfDecaps` computes the stage from the decapsulation result and public data, and
`scan_scheme3Erc_eq_stage` shows the ERC scanner's verdict is "the stage is `matched`".

* `ANO_STAGE_Game` is the anonymity game of `MatchOracle` with a **stage oracle** in place of the
  match oracle. The game takes the stage function `stageFn` as a parameter: a query `(β, c, aux)`
  is answered `stageFn pk_β aux` of the decapsulation of `c` under `sk_β`, or `decapsReject`
  (`stoOfDecaps_real`). At `stageFn := scheme3ScanStage viewTag stealthAddress valid` that answer
  is the stage of recipient `β`'s scan of `(c, aux)`. The stage game **is** the ANO-CCA game of
  a named embedded adversary (one decapsulation query per stage query, the stage then computed
  from public data). Every ANO-CCA bound therefore bounds what the stage oracle reveals.
* `ANO_COST_Game` is the same game with a **cost oracle** `cost ∘ stage` (`costOfStage`; at
  scheme 3 its answer is `scanCost`, by `costOfStage_scheme3ScanStage`).
  `ANO_COST_Advantage_eq_ANO_STAGE` shows it is the stage game of a named adversary, which
  applies `cost` to each stage answer, and composing the two embeddings gives an ANO-CCA game.
  Under the modelling assumption an ANO-CCA bound therefore bounds what the timing of the scans
  the oracle answers reveals.

**What the game leaves out.**

* *Every stage observation on the challenge ciphertext.* After the challenge, a query whose
  ciphertext equals the challenge ciphertext is answered `decapsReject` under either key and for
  every `aux` (`stoOfDecaps_masked`, `stoOfDecaps_scheme3ScanStage_masked`). That removes the
  recipient's own scan of the challenge announcement, and also every scan of a later announcement
  that reuses the challenge's `ephemeralPubKey` bytes with a different view tag or address.
  Announcing is permissionless, so anyone can publish such an announcement. The mask corresponds
  to a deployment in which the scanner skips a repeated `ephemeralPubKey` at entry, or runs in
  constant time through the address stage; for any other scanner the bound does not cover those
  scans.
* *An observer who sees the challenge tag and address.* The challenge handed to the adversary is
  the ciphertext alone (`postChallenge : State → C → …`), as in `ANO_PCA_Game`. The view tag and
  the stealth address of the challenge announcement, which are public onchain, are not given to
  it. No statement is made for a stage-oracle observer who also has them.

**Inherent leak.** Some masking is essential and is not a proof artefact. The recipient's own
scan of the challenge announcement reaches `matched` while every other key's scan of it stops at
an earlier stage, so the timing of that one scan identifies the recipient; no anonymity notion
bounds it, as ANO-CCA excludes decapsulation of the challenge. The mask used here is wider than
that one scan, as described above.

Nothing here bounds `ANO_CCA_Advantage` for a particular KEM.

## Main definitions

* `PqStealth.scheme3ScanStage`: the scheme-3 checks after decapsulation, in ERC-8441 §2.5 order:
  view tag, offset validity, address.
* `PqStealth.KEM.ANO_STAGE_Adversary.toANO_CCA`: the CCA adversary that answers each stage query
  with one decapsulation query.
* `PqStealth.ScanStage`: the stage at which an ERC-8441 scan (§2.5) of one announcement stops.
* `PqStealth.scheme3ScanStageComp`: the stage of a scheme-3 scan: decapsulation under the
  tracking key, then the checks.
* `PqStealth.KEM.ANO_STAGE_Advantage`: the ANO-STAGE advantage.
* `PqStealth.KEM.ANO_COST_Advantage`: the ANO-COST advantage.
* `PqStealth.KEM.ANO_COST_Adversary.toANO_STAGE`: the stage adversary that answers each cost
  query with one stage query.

## Main statements

* `PqStealth.KEM.ANO_STAGE_Advantage_eq_ANO_CCA`: the ANO-STAGE game is the ANO-CCA game of the
  embedded adversary `adv.toANO_CCA stageFn`.
* `PqStealth.KEM.ANO_COST_Advantage_eq_ANO_CCA`: under the cost model, the ANO-COST game is the
  ANO-CCA game of `(adv.toANO_STAGE cost).toANO_CCA stageFn`.
* `PqStealth.stoOfDecaps_scheme3ScanStage`: before the challenge, the stage oracle at
  `scheme3ScanStage` answers with the stage of recipient `β`'s scan.
* `PqStealth.Erc8441.scan_erc8441Scheme3Erc_eq_stage`: the ERC-8441 scanner's verdict is a
  function of the stage, at the ERC's byte functions.
-/

open OracleComp OracleSpec

namespace PqStealth

/-- The stage at which an ERC-8441 scan (§2.5) of one announcement stops. -/
inductive ScanStage where
  /-- Decapsulation rejected the ciphertext. -/
  | decapsReject
  /-- The view tag differs. -/
  | tagMismatch
  /-- The offset derivation failed. -/
  | offsetInvalid
  /-- The stealth address differs. -/
  | addressMismatch
  /-- Every check passed: the announcement is the scanner's. -/
  | matched
  deriving DecidableEq, Repr

/-- The stage reached from a decapsulation result: `decapsReject` on rejection, otherwise the
stage `stageFn pk aux k` of the remaining checks on the secret `k`. -/
def stageOfDecaps {PK Aux K : Type} (stageFn : PK → Aux → K → ScanStage) (pk : PK) (aux : Aux)
    (k? : Option K) : ScanStage :=
  k?.elim .decapsReject (stageFn pk aux)

section Scheme3

variable {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub
  KemCiphertext HybridSecret ViewTag Address : Type} [DecidableEq ViewTag] [DecidableEq Address]

/-- The scheme-3 checks after decapsulation, in ERC-8441 §2.5 order: view tag, offset validity,
address. -/
def scheme3ScanStage (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address) (valid : HybridSecret → Bool)
    (metaAddress : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
    (aux : ViewTag × Address) (k : HybridSecret) : ScanStage :=
  if aux.1 ≠ viewTag k then .tagMismatch
  else if valid k = false then .offsetInvalid
  else if aux.2 ≠ stealthAddress metaAddress.spendingPub k then .addressMismatch
  else .matched

/-- The stage of a scheme-3 scan: decapsulate under the tracking key, then run the checks against
the recipient's own meta-address. -/
def scheme3ScanStageComp
    (hybridKem : KEM
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3TrackingKey ViewingSecret DecapsulationKey)
      (Scheme3Ciphertext EphemeralPub KemCiphertext)
      HybridSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address) (valid : HybridSecret → Bool)
    (sk : Scheme3TrackingKey ViewingSecret DecapsulationKey ×
      Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
    (ca : Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address) : ProbComp ScanStage := do
  let k? ← hybridKem.decaps sk.1 ca.1
  pure (stageOfDecaps (scheme3ScanStage viewTag stealthAddress valid) sk.2 ca.2 k?)

/-- **The cost model.** Under data-independent primitives, the observable cost of a scan is a
function `cost` of the stage it stops at. `costOfStage_scheme3ScanStage` identifies it with the
answer of the cost oracle of `KEM.ANO_COST_Game`. -/
def scanCost (cost : ScanStage → Nat)
    (hybridKem : KEM
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3TrackingKey ViewingSecret DecapsulationKey)
      (Scheme3Ciphertext EphemeralPub KemCiphertext)
      HybridSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address) (valid : HybridSecret → Bool)
    (sk : Scheme3TrackingKey ViewingSecret DecapsulationKey ×
      Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
    (ca : Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address) : ProbComp Nat :=
  cost <$> scheme3ScanStageComp hybridKem viewTag stealthAddress valid sk ca

/-- The ERC verdict on a decapsulation result is "the stage is `matched`". -/
theorem ercVerdict_scheme3_eq_stage (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address) (valid : HybridSecret → Bool)
    (metaAddress : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
    (aux : ViewTag × Address) (k? : Option HybridSecret) :
    ercVerdict (scheme3Aux viewTag stealthAddress) valid metaAddress aux k? =
      decide (stageOfDecaps (scheme3ScanStage viewTag stealthAddress valid) metaAddress aux k? =
        .matched) := by
  cases k? with
  | none => rfl
  | some k =>
    obtain ⟨t, a⟩ := aux
    simp only [ercVerdict, stageOfDecaps, Option.elim_some, scheme3ScanStage, scheme3Aux,
      Prod.mk.injEq]
    by_cases ht : t = viewTag k
    · by_cases hv : valid k = true
      · by_cases ha : a = stealthAddress metaAddress.spendingPub k
        · simp only [ht, hv, ha, ne_eq, not_true_eq_false, ↓reduceIte, Bool.true_eq_false,
            and_self, decide_true, Bool.and_self]
        · simp only [ht, hv, ha, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
            Bool.true_eq_false, and_false, decide_false, Bool.and_false, reduceCtorEq]
      · rw [Bool.not_eq_true] at hv
        simp only [ht, hv, ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_and, reduceCtorEq,
          decide_false]
    · simp only [ht, ne_eq, not_false_eq_true, ↓reduceIte, false_and, decide_false,
        Bool.and_false, reduceCtorEq]

/-- **The ERC scanner's verdict is a function of the stage.** -/
theorem scan_scheme3Erc_eq_stage
    (hybridKem : KEM
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3TrackingKey ViewingSecret DecapsulationKey)
      (Scheme3Ciphertext EphemeralPub KemCiphertext)
      HybridSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address) (valid : HybridSecret → Bool)
    (sk : Scheme3TrackingKey ViewingSecret DecapsulationKey ×
      Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
    (ca : Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address) :
    (StealthScheme.scheme3Erc hybridKem viewTag stealthAddress valid).scan sk ca =
      (fun s => decide (s = .matched)) <$>
        scheme3ScanStageComp hybridKem viewTag stealthAddress valid sk ca := by
  simp only [StealthScheme.scheme3Erc, StealthScheme.ofKEMFullValid, scheme3ScanStageComp,
    map_bind, map_pure, ercVerdict_scheme3_eq_stage]

/-- The scan does not depend on the sender: with the fuel sender `KEM.withRetry`, the ERC
scanner's verdict is the stage computed with the plain KEM's decapsulation. -/
theorem scan_scheme3Erc_withRetry_eq_stage
    (hybridKem : KEM
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3TrackingKey ViewingSecret DecapsulationKey)
      (Scheme3Ciphertext EphemeralPub KemCiphertext)
      HybridSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (valid retryValid : HybridSecret → Bool) (fuel : Nat)
    (sk : Scheme3TrackingKey ViewingSecret DecapsulationKey ×
      Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
    (ca : Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address) :
    (StealthScheme.scheme3Erc (hybridKem.withRetry retryValid fuel) viewTag stealthAddress
        valid).scan sk ca =
      (fun s => decide (s = .matched)) <$>
        scheme3ScanStageComp hybridKem viewTag stealthAddress valid sk ca :=
  scan_scheme3Erc_eq_stage (hybridKem.withRetry retryValid fuel) viewTag stealthAddress valid sk ca

end Scheme3

namespace KEM

/-- Oracle interface of the stage-oracle anonymity game: the ambient `spec` plus
`(β, c, aux) ↦ stage of recipient β's scan of (c, aux)`. -/
@[reducible] def stageOracleSpec {ι : Type} (spec : OracleSpec ι) (C Aux : Type) :
    OracleSpec (ι ⊕ Bool × C × Aux) :=
  spec + ((Bool × C × Aux) →ₒ ScanStage)

/-- Two-phase ciphertext-only anonymity adversary with a stage oracle for both keys. -/
structure ANO_STAGE_Adversary {ι : Type} (spec : OracleSpec ι) (PK C Aux : Type) where
  /-- Internal adversary state carried across the challenge. -/
  State : Type
  /-- Pre-challenge phase: sees both public keys, may query the stage oracle. -/
  preChallenge : PK → PK → OracleComp (stageOracleSpec spec C Aux) State
  /-- Post-challenge phase: sees the state and the challenge ciphertext, oracle still live. -/
  postChallenge : State → C → OracleComp (stageOracleSpec spec C Aux) Bool

section impl

variable {ι : Type} {spec : OracleSpec ι} {K PK SK C Aux : Type}

/-- The stage oracle answered from a decapsulation handler: decapsulate under key `β`, then
compute the stage against recipient `β`'s public key. -/
def stoOfDecaps (stageFn : PK → Aux → K → ScanStage) (pk0 pk1 : PK)
    (dec : (Bool × C) → OracleComp spec (Option K)) :
    QueryImpl ((Bool × C × Aux) →ₒ ScanStage) (OracleComp spec) :=
  ⟨fun x => stageOfDecaps stageFn (if x.1 then pk1 else pk0) x.2.2 <$> dec (x.1, x.2.1)⟩

/-- Pre-challenge stage-oracle implementation: real decapsulation under the key selected by the
Boolean. -/
def anoPreStageImpl (kem : KEMScheme (OracleComp spec) K PK SK C)
    (stageFn : PK → Aux → K → ScanStage) (pk0 pk1 : PK) (sk0 sk1 : SK) :
    QueryImpl (stageOracleSpec spec C Aux) (OracleComp spec) :=
  (HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec)) +
    stoOfDecaps stageFn pk0 pk1 (fun bc => if bc.1 then kem.decaps sk1 bc.2 else kem.decaps sk0 bc.2)

/-- Post-challenge stage-oracle implementation: the challenge ciphertext is masked, so its stage
is `decapsReject` under both keys. -/
def anoPostStageImpl [DecidableEq C] (kem : KEMScheme (OracleComp spec) K PK SK C)
    (stageFn : PK → Aux → K → ScanStage) (pk0 pk1 : PK) (sk0 sk1 : SK) (cStar : C) :
    QueryImpl (stageOracleSpec spec C Aux) (OracleComp spec) :=
  (HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec)) +
    stoOfDecaps stageFn pk0 pk1 (fun bc => if bc.2 = cStar then return none
      else if bc.1 then kem.decaps sk1 bc.2 else kem.decaps sk0 bc.2)

/-- ANO-STAGE game: the anonymity game with the stage oracle. -/
noncomputable def ANO_STAGE_Game [OracleSpec.AnswerMeasure spec] [DecidableEq C]
    (kem : KEMScheme (OracleComp spec) K PK SK C) (stageFn : PK → Aux → K → ScanStage)
    (runtime : ProbCompRuntime (OracleComp spec))
    (adv : ANO_STAGE_Adversary spec PK C Aux) : MeasureTheory.Measure Bool :=
  runtime.evalDist do
    let (pk0, sk0) ← kem.keygen
    let (pk1, sk1) ← kem.keygen
    let st ← simulateQ (anoPreStageImpl kem stageFn pk0 pk1 sk0 sk1) (adv.preChallenge pk0 pk1)
    let b ← runtime.liftProbComp ($ᵗ Bool)
    let (cStar, _) ← kem.encaps (if b then pk1 else pk0)
    let b' ← simulateQ (anoPostStageImpl kem stageFn pk0 pk1 sk0 sk1 cStar)
      (adv.postChallenge st cStar)
    return (b == b')

/-- ANO-STAGE advantage. -/
noncomputable def ANO_STAGE_Advantage [OracleSpec.AnswerMeasure spec] [DecidableEq C]
    (kem : KEMScheme (OracleComp spec) K PK SK C) (stageFn : PK → Aux → K → ScanStage)
    (runtime : ProbCompRuntime (OracleComp spec)) (adv : ANO_STAGE_Adversary spec PK C Aux) : ℝ :=
  (ANO_STAGE_Game kem stageFn runtime adv).boolBiasAdvantage

/-- The embedding handler: one decapsulation query per stage query, the stage then computed from
the public key the adversary was given. -/
def stageToCcaImpl (stageFn : PK → Aux → K → ScanStage) (pk0 pk1 : PK) :
    QueryImpl (stageOracleSpec spec C Aux) (OracleComp (anonOracleSpec spec C K)) :=
  (HasQuery.toQueryImpl (spec := spec) (m := OracleComp (anonOracleSpec spec C K))) +
    (⟨fun x : Bool × C × Aux => stageOfDecaps stageFn (if x.1 then pk1 else pk0) x.2.2 <$>
      (query (spec := anonOracleSpec spec C K) (Sum.inr (x.1, x.2.1)) :
        OracleComp (anonOracleSpec spec C K) (Option K))⟩ :
      QueryImpl ((Bool × C × Aux) →ₒ ScanStage) (OracleComp (anonOracleSpec spec C K)))

/-- The CCA adversary that answers each stage query with one decapsulation query. It keeps both
public keys in its state, since a stage depends on the queried recipient's public key. -/
def ANO_STAGE_Adversary.toANO_CCA (stageFn : PK → Aux → K → ScanStage)
    (adv : ANO_STAGE_Adversary spec PK C Aux) : ANO_CCA_Adversary spec PK C K where
  State := PK × PK × adv.State
  preChallenge pk0 pk1 := (fun st => (pk0, pk1, st)) <$>
    simulateQ (stageToCcaImpl (C := C) stageFn pk0 pk1) (adv.preChallenge pk0 pk1)
  postChallenge st c :=
    simulateQ (stageToCcaImpl (C := C) stageFn st.1 st.2.1) (adv.postChallenge st.2.2 c)

/-- Pre-challenge: the embedded adversary run under the decapsulation oracle is the stage adversary
run under the stage oracle. -/
theorem simulateQ_stageToCcaImpl_pre (kem : KEMScheme (OracleComp spec) K PK SK C)
    (stageFn : PK → Aux → K → ScanStage) (pk0 pk1 : PK) (sk0 sk1 : SK)
    {α : Type} (oa : OracleComp (stageOracleSpec spec C Aux) α) :
    simulateQ (anoPreChallengeImpl kem sk0 sk1)
        (simulateQ (stageToCcaImpl (C := C) stageFn pk0 pk1) oa) =
      simulateQ (anoPreStageImpl kem stageFn pk0 pk1 sk0 sk1) oa := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  ext t
  rcases t with t | x
  · simp only [QueryImpl.compose, stageToCcaImpl, anoPreChallengeImpl, anoPreStageImpl]
    erw [QueryImpl.add_apply_inl, QueryImpl.add_apply_inl]
    simp only [HasQuery.toQueryImpl]
    exact QueryImpl.simulateQ_add_liftM_query_left _ _ t
  · simp only [QueryImpl.compose, stageToCcaImpl, anoPreChallengeImpl, anoPreStageImpl,
      stoOfDecaps]
    erw [QueryImpl.add_apply_inr, QueryImpl.add_apply_inr]
    rw [simulateQ_map]
    congr 1
    exact QueryImpl.simulateQ_add_query_right _ _ _

/-- Post-challenge: the embedded adversary run under the masked decapsulation oracle is the stage
adversary run under the masked stage oracle. -/
theorem simulateQ_stageToCcaImpl_post [DecidableEq C]
    (kem : KEMScheme (OracleComp spec) K PK SK C) (stageFn : PK → Aux → K → ScanStage)
    (pk0 pk1 : PK) (sk0 sk1 : SK) (cStar : C)
    {α : Type} (oa : OracleComp (stageOracleSpec spec C Aux) α) :
    simulateQ (anoPostChallengeImpl kem sk0 sk1 cStar)
        (simulateQ (stageToCcaImpl (C := C) stageFn pk0 pk1) oa) =
      simulateQ (anoPostStageImpl kem stageFn pk0 pk1 sk0 sk1 cStar) oa := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  ext t
  rcases t with t | x
  · simp only [QueryImpl.compose, stageToCcaImpl, anoPostChallengeImpl, anoPostStageImpl]
    erw [QueryImpl.add_apply_inl, QueryImpl.add_apply_inl]
    simp only [HasQuery.toQueryImpl]
    exact QueryImpl.simulateQ_add_liftM_query_left _ _ t
  · simp only [QueryImpl.compose, stageToCcaImpl, anoPostChallengeImpl, anoPostStageImpl,
      stoOfDecaps]
    erw [QueryImpl.add_apply_inr, QueryImpl.add_apply_inr]
    rw [simulateQ_map]
    congr 1
    exact QueryImpl.simulateQ_add_query_right _ _ _

/-- **The stage oracle is no stronger than decapsulation.** The ANO-STAGE game is the ANO-CCA
game of the embedded adversary `adv.toANO_CCA stageFn`, so every ANO-CCA bound for the KEM bounds
the ANO-STAGE advantage (here with equality). -/
theorem ANO_STAGE_Advantage_eq_ANO_CCA [OracleSpec.AnswerMeasure spec] [DecidableEq C]
    (kem : KEMScheme (OracleComp spec) K PK SK C) (stageFn : PK → Aux → K → ScanStage)
    (runtime : ProbCompRuntime (OracleComp spec)) (adv : ANO_STAGE_Adversary spec PK C Aux) :
    ANO_STAGE_Advantage kem stageFn runtime adv =
      ANO_CCA_Advantage kem runtime (adv.toANO_CCA stageFn) := by
  unfold ANO_STAGE_Advantage ANO_CCA_Advantage ANO_STAGE_Game ANO_CCA_Game
  simp only [ANO_STAGE_Adversary.toANO_CCA, simulateQ_map, bind_map_left,
    simulateQ_stageToCcaImpl_pre, simulateQ_stageToCcaImpl_post]

/-- **What the stage oracle answers before the challenge.** With the real decapsulation handler,
a query `(β, c, aux)` is answered by the stage that `stageFn` assigns, at recipient `β`'s public
key, to the decapsulation of `c` under recipient `β`'s secret key. -/
theorem stoOfDecaps_real (kem : KEMScheme (OracleComp spec) K PK SK C)
    (stageFn : PK → Aux → K → ScanStage) (pk0 pk1 : PK) (sk0 sk1 : SK) (x : Bool × C × Aux) :
    (stoOfDecaps stageFn pk0 pk1
        (fun bc => if bc.1 then kem.decaps sk1 bc.2 else kem.decaps sk0 bc.2) x :
      OracleComp spec ScanStage) =
      stageOfDecaps stageFn (if x.1 then pk1 else pk0) x.2.2 <$>
        kem.decaps (if x.1 then sk1 else sk0) x.2.1 := by
  obtain ⟨β, c, aux⟩ := x
  cases β <;> simp only [stoOfDecaps, Bool.false_eq_true, ↓reduceIte]

/-- **What the stage oracle answers after the challenge.** A query whose ciphertext is the
challenge ciphertext is answered `decapsReject`, under either key and for every `aux`; every
other query is answered as before the challenge. -/
theorem stoOfDecaps_masked [DecidableEq C] (kem : KEMScheme (OracleComp spec) K PK SK C)
    (stageFn : PK → Aux → K → ScanStage) (pk0 pk1 : PK) (sk0 sk1 : SK) (cStar : C)
    (x : Bool × C × Aux) :
    (stoOfDecaps stageFn pk0 pk1 (fun bc => if bc.2 = cStar then pure none
        else if bc.1 then kem.decaps sk1 bc.2 else kem.decaps sk0 bc.2) x :
      OracleComp spec ScanStage) =
      if x.2.1 = cStar then pure ScanStage.decapsReject
      else stageOfDecaps stageFn (if x.1 then pk1 else pk0) x.2.2 <$>
        kem.decaps (if x.1 then sk1 else sk0) x.2.1 := by
  obtain ⟨β, c, aux⟩ := x
  by_cases hc : c = cStar
  · simp only [stoOfDecaps, hc, ↓reduceIte, map_pure, stageOfDecaps, Option.elim_none]
  · cases β <;> simp only [stoOfDecaps, hc, Bool.false_eq_true, ↓reduceIte]

end impl

/-! ## The cost oracle -/

/-- Oracle interface of the cost-oracle anonymity game: the ambient `spec` plus
`(β, c, aux) ↦ cost of recipient β's scan of (c, aux)`. -/
@[reducible] def costOracleSpec {ι : Type} (spec : OracleSpec ι) (C Aux : Type) :
    OracleSpec (ι ⊕ Bool × C × Aux) :=
  spec + ((Bool × C × Aux) →ₒ Nat)

/-- Two-phase ciphertext-only anonymity adversary with a cost oracle for both keys: it observes
the cost (running time) of each scan it asks for, not the stage. -/
structure ANO_COST_Adversary {ι : Type} (spec : OracleSpec ι) (PK C Aux : Type) where
  /-- Internal adversary state carried across the challenge. -/
  State : Type
  /-- Pre-challenge phase: sees both public keys, may query the cost oracle. -/
  preChallenge : PK → PK → OracleComp (costOracleSpec spec C Aux) State
  /-- Post-challenge phase: sees the state and the challenge ciphertext, oracle still live. -/
  postChallenge : State → C → OracleComp (costOracleSpec spec C Aux) Bool

section costImpl

variable {ι : Type} {spec : OracleSpec ι} {K PK SK C Aux : Type}

/-- The cost oracle answered from a stage oracle: the cost of the stage. This is the cost model:
the observable cost of a scan is a function of the stage at which it stops. -/
def costOfStage (cost : ScanStage → Nat)
    (sto : QueryImpl ((Bool × C × Aux) →ₒ ScanStage) (OracleComp spec)) :
    QueryImpl ((Bool × C × Aux) →ₒ Nat) (OracleComp spec) :=
  ⟨fun x => cost <$> sto x⟩

/-- Pre-challenge cost-oracle implementation: the cost of the stage of `anoPreStageImpl`. -/
def anoPreCostImpl (kem : KEMScheme (OracleComp spec) K PK SK C)
    (stageFn : PK → Aux → K → ScanStage) (cost : ScanStage → Nat) (pk0 pk1 : PK) (sk0 sk1 : SK) :
    QueryImpl (costOracleSpec spec C Aux) (OracleComp spec) :=
  (HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec)) +
    costOfStage cost (stoOfDecaps stageFn pk0 pk1
      (fun bc => if bc.1 then kem.decaps sk1 bc.2 else kem.decaps sk0 bc.2))

/-- Post-challenge cost-oracle implementation: the cost of the stage of `anoPostStageImpl`, so
the challenge ciphertext costs `cost decapsReject` under both keys. -/
def anoPostCostImpl [DecidableEq C] (kem : KEMScheme (OracleComp spec) K PK SK C)
    (stageFn : PK → Aux → K → ScanStage) (cost : ScanStage → Nat) (pk0 pk1 : PK) (sk0 sk1 : SK)
    (cStar : C) : QueryImpl (costOracleSpec spec C Aux) (OracleComp spec) :=
  (HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec)) +
    costOfStage cost (stoOfDecaps stageFn pk0 pk1 (fun bc => if bc.2 = cStar then return none
      else if bc.1 then kem.decaps sk1 bc.2 else kem.decaps sk0 bc.2))

/-- ANO-COST game: the anonymity game with the cost oracle. -/
noncomputable def ANO_COST_Game [OracleSpec.AnswerMeasure spec] [DecidableEq C]
    (kem : KEMScheme (OracleComp spec) K PK SK C) (stageFn : PK → Aux → K → ScanStage)
    (cost : ScanStage → Nat) (runtime : ProbCompRuntime (OracleComp spec))
    (adv : ANO_COST_Adversary spec PK C Aux) : MeasureTheory.Measure Bool :=
  runtime.evalDist do
    let (pk0, sk0) ← kem.keygen
    let (pk1, sk1) ← kem.keygen
    let st ← simulateQ (anoPreCostImpl kem stageFn cost pk0 pk1 sk0 sk1)
      (adv.preChallenge pk0 pk1)
    let b ← runtime.liftProbComp ($ᵗ Bool)
    let (cStar, _) ← kem.encaps (if b then pk1 else pk0)
    let b' ← simulateQ (anoPostCostImpl kem stageFn cost pk0 pk1 sk0 sk1 cStar)
      (adv.postChallenge st cStar)
    return (b == b')

/-- ANO-COST advantage. -/
noncomputable def ANO_COST_Advantage [OracleSpec.AnswerMeasure spec] [DecidableEq C]
    (kem : KEMScheme (OracleComp spec) K PK SK C) (stageFn : PK → Aux → K → ScanStage)
    (cost : ScanStage → Nat) (runtime : ProbCompRuntime (OracleComp spec))
    (adv : ANO_COST_Adversary spec PK C Aux) : ℝ :=
  (ANO_COST_Game kem stageFn cost runtime adv).boolBiasAdvantage

/-- The embedding handler: one stage query per cost query, then `cost` applied to the answer. -/
def costToStageImpl (cost : ScanStage → Nat) :
    QueryImpl (costOracleSpec spec C Aux) (OracleComp (stageOracleSpec spec C Aux)) :=
  (HasQuery.toQueryImpl (spec := spec) (m := OracleComp (stageOracleSpec spec C Aux))) +
    (⟨fun x : Bool × C × Aux => cost <$>
      (query (spec := stageOracleSpec spec C Aux) (Sum.inr x) :
        OracleComp (stageOracleSpec spec C Aux) ScanStage)⟩ :
      QueryImpl ((Bool × C × Aux) →ₒ Nat) (OracleComp (stageOracleSpec spec C Aux)))

/-- The stage adversary that answers each cost query with one stage query. -/
def ANO_COST_Adversary.toANO_STAGE (cost : ScanStage → Nat)
    (adv : ANO_COST_Adversary spec PK C Aux) : ANO_STAGE_Adversary spec PK C Aux where
  State := adv.State
  preChallenge pk0 pk1 :=
    simulateQ (costToStageImpl (C := C) (Aux := Aux) cost) (adv.preChallenge pk0 pk1)
  postChallenge st c :=
    simulateQ (costToStageImpl (C := C) (Aux := Aux) cost) (adv.postChallenge st c)

/-- The embedded adversary run under a stage oracle is the cost adversary run under the cost
oracle of that stage oracle. -/
theorem simulateQ_costToStageImpl (cost : ScanStage → Nat)
    (sto : QueryImpl ((Bool × C × Aux) →ₒ ScanStage) (OracleComp spec))
    {α : Type} (oa : OracleComp (costOracleSpec spec C Aux) α) :
    simulateQ ((HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec)) + sto)
        (simulateQ (costToStageImpl (C := C) (Aux := Aux) cost) oa) =
      simulateQ ((HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec)) +
        costOfStage cost sto) oa := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  ext t
  rcases t with t | x
  · simp only [QueryImpl.compose, costToStageImpl]
    erw [QueryImpl.add_apply_inl, QueryImpl.add_apply_inl]
    simp only [HasQuery.toQueryImpl]
    exact QueryImpl.simulateQ_add_liftM_query_left _ _ t
  · simp only [QueryImpl.compose, costToStageImpl, costOfStage]
    erw [QueryImpl.add_apply_inr, QueryImpl.add_apply_inr]
    rw [simulateQ_map]
    congr 1
    exact QueryImpl.simulateQ_add_query_right _ _ _

/-- Pre-challenge instance of `simulateQ_costToStageImpl`. -/
theorem simulateQ_costToStageImpl_pre (kem : KEMScheme (OracleComp spec) K PK SK C)
    (stageFn : PK → Aux → K → ScanStage) (cost : ScanStage → Nat) (pk0 pk1 : PK) (sk0 sk1 : SK)
    {α : Type} (oa : OracleComp (costOracleSpec spec C Aux) α) :
    simulateQ (anoPreStageImpl kem stageFn pk0 pk1 sk0 sk1)
        (simulateQ (costToStageImpl (C := C) (Aux := Aux) cost) oa) =
      simulateQ (anoPreCostImpl kem stageFn cost pk0 pk1 sk0 sk1) oa :=
  simulateQ_costToStageImpl cost _ oa

/-- Post-challenge instance of `simulateQ_costToStageImpl`. -/
theorem simulateQ_costToStageImpl_post [DecidableEq C]
    (kem : KEMScheme (OracleComp spec) K PK SK C) (stageFn : PK → Aux → K → ScanStage)
    (cost : ScanStage → Nat) (pk0 pk1 : PK) (sk0 sk1 : SK) (cStar : C)
    {α : Type} (oa : OracleComp (costOracleSpec spec C Aux) α) :
    simulateQ (anoPostStageImpl kem stageFn pk0 pk1 sk0 sk1 cStar)
        (simulateQ (costToStageImpl (C := C) (Aux := Aux) cost) oa) =
      simulateQ (anoPostCostImpl kem stageFn cost pk0 pk1 sk0 sk1 cStar) oa :=
  simulateQ_costToStageImpl cost _ oa

/-- **The cost oracle is no stronger than the stage oracle.** The ANO-COST game is the ANO-STAGE
game of the embedded adversary `adv.toANO_STAGE cost`, for every cost function. -/
theorem ANO_COST_Advantage_eq_ANO_STAGE [OracleSpec.AnswerMeasure spec] [DecidableEq C]
    (kem : KEMScheme (OracleComp spec) K PK SK C) (stageFn : PK → Aux → K → ScanStage)
    (cost : ScanStage → Nat) (runtime : ProbCompRuntime (OracleComp spec))
    (adv : ANO_COST_Adversary spec PK C Aux) :
    ANO_COST_Advantage kem stageFn cost runtime adv =
      ANO_STAGE_Advantage kem stageFn runtime (adv.toANO_STAGE cost) := by
  unfold ANO_COST_Advantage ANO_STAGE_Advantage ANO_COST_Game ANO_STAGE_Game
  simp only [ANO_COST_Adversary.toANO_STAGE, simulateQ_costToStageImpl_pre,
    simulateQ_costToStageImpl_post]

/-- **Scanner timing is no stronger than decapsulation**, under the cost model: the ANO-COST game
is the ANO-CCA game of the named adversary `(adv.toANO_STAGE cost).toANO_CCA stageFn`. -/
theorem ANO_COST_Advantage_eq_ANO_CCA [OracleSpec.AnswerMeasure spec] [DecidableEq C]
    (kem : KEMScheme (OracleComp spec) K PK SK C) (stageFn : PK → Aux → K → ScanStage)
    (cost : ScanStage → Nat) (runtime : ProbCompRuntime (OracleComp spec))
    (adv : ANO_COST_Adversary spec PK C Aux) :
    ANO_COST_Advantage kem stageFn cost runtime adv =
      ANO_CCA_Advantage kem runtime ((adv.toANO_STAGE cost).toANO_CCA stageFn) := by
  rw [ANO_COST_Advantage_eq_ANO_STAGE, ANO_STAGE_Advantage_eq_ANO_CCA]

end costImpl

end KEM

/-! ## The stage and cost oracles at scheme 3 -/

section Scheme3Oracle

variable {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub
  KemCiphertext HybridSecret ViewTag Address : Type} [DecidableEq ViewTag] [DecidableEq Address]
  (hybridKem : KEM
    (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
    (Scheme3TrackingKey ViewingSecret DecapsulationKey)
    (Scheme3Ciphertext EphemeralPub KemCiphertext)
    HybridSecret)
  (viewTag : HybridSecret → ViewTag)
  (stealthAddress : SpendingPub → HybridSecret → Address) (valid : HybridSecret → Bool)
  (pk0 pk1 : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
  (sk0 sk1 : Scheme3TrackingKey ViewingSecret DecapsulationKey)

/-- **The stage oracle at `scheme3ScanStage` is the scanner's stage.** Before the challenge, the
oracle of `KEM.ANO_STAGE_Game` at `stageFn := scheme3ScanStage viewTag stealthAddress valid`
answers a query `(β, c, aux)` with `scheme3ScanStageComp` of recipient `β`'s tracking key and
meta-address on the announcement `(c, aux)`: the stage of recipient `β`'s scan. -/
theorem stoOfDecaps_scheme3ScanStage
    (x : Bool × Scheme3Ciphertext EphemeralPub KemCiphertext × (ViewTag × Address)) :
    (KEM.stoOfDecaps (scheme3ScanStage viewTag stealthAddress valid) pk0 pk1
        (fun bc => if bc.1 then hybridKem.decaps sk1 bc.2 else hybridKem.decaps sk0 bc.2) x :
      ProbComp ScanStage) =
      scheme3ScanStageComp hybridKem viewTag stealthAddress valid
        (if x.1 then (sk1, pk1) else (sk0, pk0)) (x.2.1, x.2.2) := by
  obtain ⟨β, c, aux⟩ := x
  cases β <;>
    simp only [KEM.stoOfDecaps, scheme3ScanStageComp, Bool.false_eq_true, ↓reduceIte,
      bind_pure_comp]

/-- **The masked stage oracle at `scheme3ScanStage`.** After the challenge, a query on the
challenge ciphertext is answered `decapsReject` whatever the key and the `(view tag, address)`
pair; every other query is answered with the stage of the queried recipient's scan. -/
theorem stoOfDecaps_scheme3ScanStage_masked
    [DecidableEq (Scheme3Ciphertext EphemeralPub KemCiphertext)]
    (cStar : Scheme3Ciphertext EphemeralPub KemCiphertext)
    (x : Bool × Scheme3Ciphertext EphemeralPub KemCiphertext × (ViewTag × Address)) :
    (KEM.stoOfDecaps (scheme3ScanStage viewTag stealthAddress valid) pk0 pk1
        (fun bc => if bc.2 = cStar then pure none
          else if bc.1 then hybridKem.decaps sk1 bc.2 else hybridKem.decaps sk0 bc.2) x :
      ProbComp ScanStage) =
      if x.2.1 = cStar then pure ScanStage.decapsReject
      else scheme3ScanStageComp hybridKem viewTag stealthAddress valid
        (if x.1 then (sk1, pk1) else (sk0, pk0)) (x.2.1, x.2.2) := by
  obtain ⟨β, c, aux⟩ := x
  by_cases hc : c = cStar
  · simp only [KEM.stoOfDecaps, hc, ↓reduceIte, map_pure, stageOfDecaps, Option.elim_none]
  · cases β <;>
      simp only [KEM.stoOfDecaps, scheme3ScanStageComp, hc, Bool.false_eq_true, ↓reduceIte,
        bind_pure_comp]

/-- **The cost oracle at `scheme3ScanStage` is `scanCost`.** Before the challenge, the oracle of
`KEM.ANO_COST_Game` answers a query `(β, c, aux)` with `scanCost cost` of recipient `β`'s scan of
`(c, aux)`. -/
theorem costOfStage_scheme3ScanStage (cost : ScanStage → Nat)
    (x : Bool × Scheme3Ciphertext EphemeralPub KemCiphertext × (ViewTag × Address)) :
    (KEM.costOfStage cost (KEM.stoOfDecaps (scheme3ScanStage viewTag stealthAddress valid) pk0 pk1
        (fun bc => if bc.1 then hybridKem.decaps sk1 bc.2 else hybridKem.decaps sk0 bc.2)) x :
      ProbComp Nat) =
      scanCost cost hybridKem viewTag stealthAddress valid
        (if x.1 then (sk1, pk1) else (sk0, pk0)) (x.2.1, x.2.2) :=
  congrArg (cost <$> ·)
    (stoOfDecaps_scheme3ScanStage hybridKem viewTag stealthAddress valid pk0 pk1 sk0 sk1 x)

end Scheme3Oracle

end PqStealth

/-! ## The ERC-8441 instance -/

namespace PqStealth.Erc8441

open MLKEM MLKEM.Concrete

/-- **The ERC-8441 scanner's verdict is a function of the stage**, at the ERC's byte functions:
`erc8441Scheme3Erc` accepts iff the scan of `erc8441Hybrid1024` with `erc8441ViewTag`,
`erc8441StealthAddress` and `offsetValid vecToByteArray` reaches `matched`. -/
theorem scan_erc8441Scheme3Erc_eq_stage
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)
    (spendingPubGen : ProbComp Secp256k1Point)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem1024 mlkem1024Encoding → EncapsulationKey mlkem1024 mlkem1024Encoding)
    (fuel : Nat)
    (sk : Scheme3TrackingKey (ZMod Secp256k1.n) (DecapsulationKey mlkem1024 mlkem1024Encoding) ×
      Scheme3MetaAddress Secp256k1Point Secp256k1Point
        (EncapsulationKey mlkem1024 mlkem1024Encoding))
    (ca : Scheme3Announcement Secp256k1Point (Ciphertext mlkem1024 mlkem1024Encoding)
      ByteArray ByteArray) :
    (erc8441Scheme3Erc hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret fuel).scan sk ca =
      (fun s => decide (s = ScanStage.matched)) <$>
        scheme3ScanStageComp
          (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
            encapsulationPublicOfSecret)
          erc8441ViewTag (erc8441StealthAddress hp hord) (offsetValid vecToByteArray) sk ca :=
  scan_scheme3Erc_withRetry_eq_stage
    (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret encapsulationPublicOfSecret)
    erc8441ViewTag (erc8441StealthAddress hp hord) (offsetValid vecToByteArray)
    (offsetValid vecToByteArray) fuel sk ca

end PqStealth.Erc8441
