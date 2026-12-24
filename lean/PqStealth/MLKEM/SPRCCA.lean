import PqStealth.KEM.KEMAnonymity.Oracle
import PqStealth.KEM.KEMAnonymity.SPRReduction
import PqStealth.MLKEM.SPRTwoHop.Instances

/-!
# SPR-CCA game and the Theorem 2.5 reduction

Xagawa's SPR-CCA game (ePrint 2021/1323, Def. 2.9) in two-phase form: pre-challenge decapsulation
queries are unmasked, and post-challenge queries mask `cStar`. The game is ciphertext-only and
single-key, and each per-branch term of the CCA-context anonymity bound is an SPR-CCA advantage
of a named adversary (Theorem 2.5: the two-hop step of `KEM.ANO_CCA_Advantage_le_of_spr_full`).

The reduction's keygen swap uses `OracleComp.evalDist_bind_bind_swap`, which is stated for
the `𝒟` semantics. The equalities are therefore proved at `unifSpec` and
`ProbCompRuntime.probComp`, the only runtime the ML-KEM-768 instance uses.

## Main definitions

* `PqStealth.KEM.SPR_CCA_Advantage`: distinguishing advantage of the real and ideal experiments

## Main statements

* `PqStealth.KEM.ANO_SPR_Term_eq_SPR_CCA_Advantage`: each per-branch term is an SPR-CCA advantage
* `PqStealth.mlkem768_ANO_CCA_Advantage_le_SPR_CCA`: legacy ML-KEM-768 ANO-CCA bound via SPR-CCA

## References

* [Xag22]: the SPR-CCA game (Def. 2.9) and Theorem 2.5
-/

open OracleComp OracleSpec MeasureTheory ENNReal

namespace PqStealth

namespace KEM

section SPROracleGames

variable {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}

/-- Oracle interface of the SPR-CCA game: the base oracles plus a ciphertext-only
decapsulation oracle returning `Option K`. -/
@[reducible] def sprOracleSpec {ι : Type} (spec : OracleSpec ι) (C K : Type) :
    OracleSpec (ι ⊕ C) :=
  spec + (C →ₒ Option K)

/-- SPR-CCA adversary: a pre-challenge phase on the public key, then a post-challenge phase
that receives the challenge ciphertext and its key. -/
structure SPR_CCA_Adversary {ι : Type} (spec : OracleSpec ι) (PK C K : Type) where
  /-- State carried from the pre-challenge phase to the post-challenge phase. -/
  State : Type
  /-- Pre-challenge phase on the public key; may query the decapsulation oracle. -/
  preChallenge : PK → OracleComp (sprOracleSpec spec C K) State
  /-- Post-challenge phase on the state, the challenge ciphertext and its key; the
  decapsulation oracle masks the challenge ciphertext. -/
  postChallenge : State → C → K → OracleComp (sprOracleSpec spec C K) Bool

/-- Pre-challenge handler: base queries pass through; decapsulation queries use `sk`. -/
def sprPreChallengeImpl (kem : KEMScheme (OracleComp spec) K PK SK C) (sk : SK) :
    QueryImpl (sprOracleSpec spec C K) (OracleComp spec) :=
  (HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec)) +
    (⟨fun c => kem.decaps sk c⟩ : QueryImpl (C →ₒ Option K) (OracleComp spec))

/-- Post-challenge handler: as `sprPreChallengeImpl`, but the decapsulation oracle answers the
challenge ciphertext `cStar` with `none`. -/
def sprPostChallengeImpl [DecidableEq C] (kem : KEMScheme (OracleComp spec) K PK SK C)
    (sk : SK) (cStar : C) : QueryImpl (sprOracleSpec spec C K) (OracleComp spec) :=
  (HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec)) +
    (⟨fun c => if c = cStar then return none else kem.decaps sk c⟩ :
      QueryImpl (C →ₒ Option K) (OracleComp spec))

/-- SPR-CCA real experiment: honest key generation, the adversary's pre-challenge phase, an
honest encapsulation `(cStar, kStar)`, then the post-challenge phase. -/
noncomputable def SPR_CCA_Real (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) [DecidableEq C]
    [OracleSpec.AnswerMeasure spec]
    (adv : SPR_CCA_Adversary spec PK C K) : Measure Bool :=
  runtime.evalDist do
    let (pk, sk) ← kem.keygen
    let st ← simulateQ (sprPreChallengeImpl kem sk) (adv.preChallenge pk)
    let (cStar, kStar) ← kem.encaps pk
    simulateQ (sprPostChallengeImpl kem sk cStar) (adv.postChallenge st cStar kStar)

/-- SPR-CCA ideal experiment: the challenge ciphertext is drawn from `sim` and the key is
uniform. The uniform key is drawn first, because the post-challenge phase of the reduction
ignores it and `evalDist_bind_const` then removes the draw. -/
noncomputable def SPR_CCA_Ideal (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) [DecidableEq C] [SampleableType K]
    [OracleSpec.AnswerMeasure spec] (sim : ProbComp C)
    (adv : SPR_CCA_Adversary spec PK C K) : Measure Bool :=
  runtime.evalDist do
    let kStar ← runtime.liftProbComp ($ᵗ K)
    let (pk, sk) ← kem.keygen
    let st ← simulateQ (sprPreChallengeImpl kem sk) (adv.preChallenge pk)
    let cStar ← runtime.liftProbComp sim
    simulateQ (sprPostChallengeImpl kem sk cStar) (adv.postChallenge st cStar kStar)

/-- SPR-CCA advantage of `adv` against the simulator `sim`: the distinguishing advantage
between the real and ideal experiments. -/
noncomputable def SPR_CCA_Advantage (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) [DecidableEq C] [SampleableType K]
    [OracleSpec.AnswerMeasure spec]
    (sim : ProbComp C) (adv : SPR_CCA_Adversary spec PK C K) : ℝ :=
  (SPR_CCA_Real kem runtime adv).boolDistAdvantage (SPR_CCA_Ideal kem runtime sim adv)

/-- Handler of the Theorem 2.5 reduction. Query `(β, c)` to the ANO-CCA oracle: when `β = b`
it is the SPR-CCA decapsulation oracle (the honest key); otherwise it decapsulates under the
auxiliary key `sk'`, answering `none` on `cStar?` when that challenge is given. -/
def anoToSprImpl [DecidableEq C] (kem : KEMScheme (OracleComp spec) K PK SK C) (b : Bool)
    (sk' : SK) (cStar? : Option C) :
    QueryImpl (anonOracleSpec spec C K) (OracleComp (sprOracleSpec spec C K)) :=
  (HasQuery.toQueryImpl (spec := spec) (m := OracleComp (sprOracleSpec spec C K))) +
    (⟨fun (bc : Bool × C) =>
      if bc.1 = b then
        (query (spec := sprOracleSpec spec C K) (Sum.inr bc.2) :
          OracleComp (sprOracleSpec spec C K) (Option K))
      else if some bc.2 = cStar? then return none
      else simulateQ (HasQuery.toQueryImpl (spec := spec)
        (m := OracleComp (sprOracleSpec spec C K))) (kem.decaps sk' bc.2)⟩ :
      QueryImpl ((Bool × C) →ₒ Option K) (OracleComp (sprOracleSpec spec C K)))

/-- The Theorem 2.5 reduction: from an ANO-CCA adversary and a bit `b`, an SPR-CCA adversary.
The pre-challenge phase draws the auxiliary key pair itself and places the honest key in
slot `b`; the post-challenge phase runs the ANO-CCA adversary against the auxiliary key. -/
def ANO_CCA_Adversary.toSPR_CCA [DecidableEq C] (kem : KEMScheme (OracleComp spec) K PK SK C)
    (adv : ANO_CCA_Adversary spec PK C K) (b : Bool) : SPR_CCA_Adversary spec PK C K where
  State := adv.State × SK
  preChallenge pk := do
    let (pk', sk') ← simulateQ
      (HasQuery.toQueryImpl (spec := spec) (m := OracleComp (sprOracleSpec spec C K))) kem.keygen
    let st ← simulateQ (anoToSprImpl kem b sk' none)
      (adv.preChallenge (if b then pk' else pk) (if b then pk else pk'))
    return (st, sk')
  postChallenge s cStar _ :=
    simulateQ (anoToSprImpl kem b s.2 (some cStar)) (adv.postChallenge s.1 cStar)

/-- Lifting an `spec`-computation into the SPR oracle interface and simulating the
decapsulation oracle away leaves it unchanged. -/
theorem simulateQ_sprLift [DecidableEq C] {α : Type}
    (impl₂ : QueryImpl (C →ₒ Option K) (OracleComp spec)) (oa : OracleComp spec α) :
    simulateQ ((HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec)) + impl₂)
      (simulateQ (HasQuery.toQueryImpl (spec := spec) (m := OracleComp (sprOracleSpec spec C K)))
        oa) = oa := by
  rw [← QueryImpl.simulateQ_compose]
  have h : ((HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec)) + impl₂) ∘ₛ
      HasQuery.toQueryImpl (spec := spec) (m := OracleComp (sprOracleSpec spec C K)) =
        QueryImpl.id' spec := by
    ext t
    simp only [QueryImpl.compose, QueryImpl.id']
    change simulateQ (QueryImpl.id' spec + impl₂)
      (liftM (liftM (spec.query t) : OracleQuery (sprOracleSpec spec C K) _)) = _
    simp only [OracleQuery.liftM_add_left_query, simulateQ_query, OracleQuery.input_query,
      add_apply_inl, OracleQuery.cont_query, QueryImpl.add_apply_inl, QueryImpl.id'_apply, id_map,
      QueryImpl.liftTarget_apply, QueryImpl.id_apply]
  rw [h, simulateQ_id']

/-- Lifting an `spec`-computation through the SPR pre-challenge handler leaves it unchanged. -/
theorem simulateQ_sprPre_lift [DecidableEq C] (kem : KEMScheme (OracleComp spec) K PK SK C)
    (sk : SK) {α : Type} (oa : OracleComp spec α) :
    simulateQ (sprPreChallengeImpl kem sk)
      (simulateQ (HasQuery.toQueryImpl (spec := spec) (m := OracleComp (sprOracleSpec spec C K))) oa) =
        oa :=
  simulateQ_sprLift
    (⟨fun c => kem.decaps sk c⟩ : QueryImpl (C →ₒ Option K) (OracleComp spec)) oa

/-- The reduction's handler on an `inr` query: the honest oracle when `β = b`, otherwise the
auxiliary decapsulation oracle (or `none` on the challenge). Definitional. -/
theorem anoToSprImpl_inr [DecidableEq C] (kem : KEMScheme (OracleComp spec) K PK SK C)
    (b : Bool) (sk' : SK) (cStar? : Option C) (bc : Bool × C) :
    anoToSprImpl kem b sk' cStar? (Sum.inr bc) =
      (if bc.1 = b then
        (query (spec := sprOracleSpec spec C K) (Sum.inr bc.2) :
          OracleComp (sprOracleSpec spec C K) (Option K))
      else if some bc.2 = cStar? then return none
      else simulateQ (HasQuery.toQueryImpl (spec := spec) (m := OracleComp (sprOracleSpec spec C K)))
        (kem.decaps sk' bc.2)) := rfl

/-- The SPR pre-challenge handler on an `inr` query is the decapsulation oracle. -/
theorem sprPreChallengeImpl_inr (kem : KEMScheme (OracleComp spec) K PK SK C) (sk : SK) (c : C) :
    sprPreChallengeImpl kem sk (Sum.inr c) = kem.decaps sk c := rfl

/-- The SPR post-challenge handler on an `inr` query masks the challenge and decapsulates
otherwise. -/
theorem sprPostChallengeImpl_inr [DecidableEq C] (kem : KEMScheme (OracleComp spec) K PK SK C)
    (sk : SK) (cStar c : C) :
    sprPostChallengeImpl kem sk cStar (Sum.inr c) =
      (if c = cStar then (return none : OracleComp spec (Option K)) else kem.decaps sk c) := rfl

/-- The ANO pre-challenge handler on an `inr` query decapsulates under the key of its bit. -/
theorem anoPreChallengeImpl_inr (kem : KEMScheme (OracleComp spec) K PK SK C) (sk0 sk1 : SK)
    (bc : Bool × C) :
    anoPreChallengeImpl kem sk0 sk1 (Sum.inr bc) =
      (if bc.1 = true then kem.decaps sk1 bc.2 else kem.decaps sk0 bc.2) := rfl

/-- The ANO post-challenge handler on an `inr` query masks the challenge and decapsulates under
the key of its bit. -/
theorem anoPostChallengeImpl_inr [DecidableEq C] (kem : KEMScheme (OracleComp spec) K PK SK C)
    (sk0 sk1 : SK) (cStar : C) (bc : Bool × C) :
    anoPostChallengeImpl kem sk0 sk1 cStar (Sum.inr bc) =
      (if bc.2 = cStar then (return none : OracleComp spec (Option K))
        else if bc.1 = true then kem.decaps sk1 bc.2 else kem.decaps sk0 bc.2) := rfl

/-- Lifting an `spec`-computation through the SPR post-challenge handler leaves it unchanged. -/
theorem simulateQ_sprPost_lift [DecidableEq C] (kem : KEMScheme (OracleComp spec) K PK SK C)
    (sk : SK) (cStar : C) {α : Type} (oa : OracleComp spec α) :
    simulateQ (sprPostChallengeImpl kem sk cStar)
      (simulateQ (HasQuery.toQueryImpl (spec := spec) (m := OracleComp (sprOracleSpec spec C K))) oa) =
        oa :=
  simulateQ_sprLift
    (⟨fun c => if c = cStar then return none else kem.decaps sk c⟩ :
      QueryImpl (C →ₒ Option K) (OracleComp spec)) oa

/-- The reduction's ANO handler, composed with the SPR pre-challenge handler, is the ANO
pre-challenge handler with the honest key in slot `b`. -/
theorem sprPre_comp_anoToSpr [DecidableEq C] (kem : KEMScheme (OracleComp spec) K PK SK C)
    (b : Bool) (sk sk' : SK) :
    sprPreChallengeImpl kem sk ∘ₛ anoToSprImpl kem b sk' none =
      anoPreChallengeImpl kem (if b then sk' else sk) (if b then sk else sk') := by
  ext t
  rcases t with a | ⟨β, c⟩
  · rfl
  · cases b <;> cases β <;>
      simp only [QueryImpl.apply_compose, anoToSprImpl_inr, sprPreChallengeImpl_inr,
        anoPreChallengeImpl_inr, simulateQ_HasQuery_query, simulateQ_sprPre_lift,
        Option.some_ne_none, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]

/-- The reduction's ANO handler, composed with the SPR post-challenge handler, is the ANO
post-challenge handler with the honest key in slot `b`. -/
theorem sprPost_comp_anoToSpr [DecidableEq C] (kem : KEMScheme (OracleComp spec) K PK SK C)
    (b : Bool) (sk sk' : SK) (cStar : C) :
    sprPostChallengeImpl kem sk cStar ∘ₛ anoToSprImpl kem b sk' (some cStar) =
      anoPostChallengeImpl kem (if b then sk' else sk) (if b then sk else sk') cStar := by
  ext t
  rcases t with a | ⟨β, c⟩
  · rfl
  · by_cases hc : c = cStar <;> cases b <;> cases β <;>
      simp only [QueryImpl.apply_compose, anoToSprImpl_inr, sprPostChallengeImpl_inr,
        anoPostChallengeImpl_inr, simulateQ_HasQuery_query, simulateQ_sprPost_lift, simulateQ_pure,
        hc, Option.some.injEq, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]

/-- Simulating an ANO pre-challenge computation through the reduction's handler, then the SPR
pre-challenge handler, is the ANO pre-challenge simulation with the honest key in slot `b`. -/
theorem sprPre_simulateQ_anoToSpr [DecidableEq C] (kem : KEMScheme (OracleComp spec) K PK SK C)
    (b : Bool) (sk sk' : SK) {α : Type} (oa : OracleComp (anonOracleSpec spec C K) α) :
    simulateQ (sprPreChallengeImpl kem sk) (simulateQ (anoToSprImpl kem b sk' none) oa) =
      simulateQ (anoPreChallengeImpl kem (if b then sk' else sk) (if b then sk else sk')) oa := by
  rw [← QueryImpl.simulateQ_compose, sprPre_comp_anoToSpr]

/-- Simulating an ANO post-challenge computation through the reduction's handler, then the SPR
post-challenge handler, is the ANO post-challenge simulation with the honest key in slot `b`. -/
theorem sprPost_simulateQ_anoToSpr [DecidableEq C]
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (b : Bool) (sk sk' : SK) (cStar : C) {α : Type} (oa : OracleComp (anonOracleSpec spec C K) α) :
    simulateQ (sprPostChallengeImpl kem sk cStar)
      (simulateQ (anoToSprImpl kem b sk' (some cStar)) oa) =
      simulateQ (anoPostChallengeImpl kem (if b then sk' else sk) (if b then sk else sk') cStar)
        oa := by
  rw [← QueryImpl.simulateQ_compose, sprPost_comp_anoToSpr]

/-- Pre-challenge phase of the reduction under the honest key `sk`: the auxiliary key pair is
drawn first and the ANO pre-challenge phase runs with the honest key in slot `b`. -/
theorem sprPre_toSPR [DecidableEq C] (kem : KEMScheme (OracleComp spec) K PK SK C)
    (adv : ANO_CCA_Adversary spec PK C K) (b : Bool) (sk : SK) (pk : PK) :
    simulateQ (sprPreChallengeImpl kem sk) ((adv.toSPR_CCA kem b).preChallenge pk) =
      (do
        let (pk', sk') ← kem.keygen
        let st ← simulateQ (anoPreChallengeImpl kem (if b then sk' else sk) (if b then sk else sk'))
          (adv.preChallenge (if b then pk' else pk) (if b then pk else pk'))
        return (st, sk')) := by
  simp only [ANO_CCA_Adversary.toSPR_CCA, simulateQ_bind, simulateQ_pure, simulateQ_sprPre_lift,
    sprPre_simulateQ_anoToSpr]

/-- Post-challenge phase of the reduction under the honest key `sk`: the ANO post-challenge
phase runs with the honest key in slot `b`. -/
theorem sprPost_toSPR [DecidableEq C] (kem : KEMScheme (OracleComp spec) K PK SK C)
    (adv : ANO_CCA_Adversary spec PK C K) (b : Bool) (sk : SK) (s : (adv.toSPR_CCA kem b).State)
    (cStar : C) (kStar : K) :
    simulateQ (sprPostChallengeImpl kem sk cStar)
      ((adv.toSPR_CCA kem b).postChallenge s cStar kStar) =
      simulateQ (anoPostChallengeImpl kem (if b then s.2 else sk) (if b then sk else s.2) cStar)
        (adv.postChallenge s.1 cStar) := by
  rcases s with ⟨st, sk'⟩
  simp only [ANO_CCA_Adversary.toSPR_CCA, sprPost_simulateQ_anoToSpr]

/-- Two independent key generations at `unifSpec` may be drawn in either order, under the
measure semantics. -/
theorem evalDist_keygen_swap {K PK SK C γ : Type} [MeasurableSpace γ]
    (kem : KEMScheme (OracleComp unifSpec) K PK SK C)
    (F : PK × SK → PK × SK → OracleComp unifSpec γ) :
    𝒟[kem.keygen >>= fun x => kem.keygen >>= fun y => F x y] =
      𝒟[kem.keygen >>= fun y => kem.keygen >>= fun x => F x y] :=
  OracleComp.evalDist_bind_bind_swap kem.keygen kem.keygen F

/-- **Real branch.** At `unifSpec` with the canonical runtime, the ANO-CCA branch `b` is the
SPR-CCA real experiment of the reduction: the keygen draw that is honest in SPR is second in ANO
when `b = true`, and `evalDist_keygen_swap` reorders it. -/
theorem ANO_CCA_Branch_eq_SPR_CCA_Real [DecidableEq C]
    (kem : KEMScheme (OracleComp unifSpec) K PK SK C)
    (adv : ANO_CCA_Adversary unifSpec PK C K) (b : Bool) :
    ANO_CCA_Branch kem ProbCompRuntime.probComp adv b =
      SPR_CCA_Real kem ProbCompRuntime.probComp (adv.toSPR_CCA kem b) := by
  unfold ANO_CCA_Branch SPR_CCA_Real
  simp only [ProbCompRuntime.probComp_evalDist, sprPre_toSPR, sprPost_toSPR, bind_pure_comp]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, ANO_CCA_Adversary.toSPR_CCA,
      map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  · refine (evalDist_keygen_swap kem _).trans ?_
    simp only [↓reduceIte, ANO_CCA_Adversary.toSPR_CCA, map_eq_bind_pure_comp,
      Function.comp_def, bind_assoc, pure_bind]

/-- **Ideal branch.** At `unifSpec` with the canonical runtime, the key-independent ANO-CCA
simulator branch is the SPR-CCA ideal experiment of the reduction, with the same swap as
`ANO_CCA_Branch_eq_SPR_CCA_Real` and the unused uniform key removed by `evalDist_bind_const`. -/
theorem ANO_CCA_SimBranch_eq_SPR_CCA_Ideal [DecidableEq C] [SampleableType K]
    (kem : KEMScheme (OracleComp unifSpec) K PK SK C)
    (adv : ANO_CCA_Adversary unifSpec PK C K) (sim : ProbComp C) (b : Bool) :
    ANO_CCA_SimBranch kem ProbCompRuntime.probComp adv sim =
      SPR_CCA_Ideal kem ProbCompRuntime.probComp sim (adv.toSPR_CCA kem b) := by
  unfold ANO_CCA_SimBranch SPR_CCA_Ideal
  simp only [ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_liftProbComp,
    sprPre_toSPR, sprPost_toSPR, bind_pure_comp, OracleComp.evalDist_bind_const]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, ANO_CCA_Adversary.toSPR_CCA,
      map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  · refine (evalDist_keygen_swap kem _).trans ?_
    simp only [↓reduceIte, ANO_CCA_Adversary.toSPR_CCA, map_eq_bind_pure_comp,
      Function.comp_def, bind_assoc, pure_bind]

/-- **Theorem 2.5 reduction, per branch.** At `unifSpec` with the canonical runtime, the
per-branch anonymity term is the SPR-CCA advantage of the reduction `adv.toSPR_CCA kem b`. -/
theorem ANO_SPR_Term_eq_SPR_CCA_Advantage [DecidableEq C] [SampleableType K]
    (kem : KEMScheme (OracleComp unifSpec) K PK SK C)
    (adv : ANO_CCA_Adversary unifSpec PK C K) (sim : ProbComp C) (b : Bool) :
    ANO_SPR_Term kem ProbCompRuntime.probComp adv sim b =
      SPR_CCA_Advantage kem ProbCompRuntime.probComp sim (adv.toSPR_CCA kem b) := by
  unfold ANO_SPR_Term SPR_CCA_Advantage
  rw [ANO_CCA_Branch_eq_SPR_CCA_Real, ANO_CCA_SimBranch_eq_SPR_CCA_Ideal]

end SPROracleGames

end KEM

open MLKEM MLKEM.Concrete

/-- **ML-KEM-768 anonymity through SPR-CCA (Theorem 2.5).** The ANO-CCA advantage of a
decapsulation-querying adversary is at most two SPR-CCA advantages of the named reductions
`adv.toSPR_CCA`, at the compressed-uniform simulator. Xagawa, ePrint 2021/1323, Theorem 2.5. -/
theorem mlkem768_ANO_CCA_Advantage_le_SPR_CCA
    (adv : KEM.ANO_CCA_Adversary unifSpec
      (EncapsulationKey mlkem768 mlkem768Encoding)
      (Ciphertext mlkem768 mlkem768Encoding) SharedSecret) :
    KEM.ANO_CCA_Advantage mlkem768KEM ProbCompRuntime.probComp adv ≤
      KEM.SPR_CCA_Advantage mlkem768KEM ProbCompRuntime.probComp
        mlkem768CompressedUniformCiphertext (adv.toSPR_CCA mlkem768KEM true)
      + KEM.SPR_CCA_Advantage mlkem768KEM ProbCompRuntime.probComp
        mlkem768CompressedUniformCiphertext (adv.toSPR_CCA mlkem768KEM false) :=
  (mlkem768_ANO_CCA_Advantage_le_sprTerms adv).trans (le_of_eq (by
    rw [KEM.ANO_SPR_Term_eq_SPR_CCA_Advantage, KEM.ANO_SPR_Term_eq_SPR_CCA_Advantage]))

end PqStealth
