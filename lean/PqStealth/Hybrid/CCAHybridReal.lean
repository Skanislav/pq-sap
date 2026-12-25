import PqStealth.Hybrid.CCAHybridSim
import PqStealth.KEM.KEMAnonymity.Oracle

/-!
# The real hybrid game as the simulator's real run

The real CCA game of the hybrid KEM, run over the lazily sampled combiner and the
public-randomness lift, equals the simulator's real run `gameReal` with the cache
and the simulator state threaded through. The lemmas here are the per-phase
bridges and the keygen/encaps/post-challenge reductions that give `key_real`.

## Main statements

* `PqStealth.KEM.key_real`: the hybrid's real ANO game equals `gameReal` mapped to hidden-bit win
  and final combiner table
-/


open OracleComp OracleSpec MeasureTheory ENNReal

namespace PqStealth
namespace KEM

variable {PK₁ SK₁ C₁ K₁ PK₂ SK₂ C₂ K₂ K : Type}
variable [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [SampleableType K]

/-- The base handler of the real world: lifted public randomness and the lazily sampled
combiner, over a cache. -/
abbrev baseImpl :
    QueryImpl (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K)
      (StateT (CombCache PK₁ PK₂ C₁ C₂ K₁ K₂ K) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (CombCache PK₁ PK₂ C₁ C₂ K₁ K₂ K) ProbComp) +
    (combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).randomOracle

/-- A lifted public-randomness computation runs verbatim under the base handler. -/
theorem run_lift_base {σ α : Type} (oa : ProbComp α) (s : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp))
      (oa : OracleComp unifSpec α)).run s = (fun x => (x, s)) <$> oa := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind t oa ih =>
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, QueryImpl.liftTarget_apply,
      QueryImpl.ofLift_apply, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    have hlift : (liftM (liftM (OracleSpec.query t) : ProbComp (unifSpec.Range t)) :
        StateT σ ProbComp (unifSpec.Range t)).run s
        = (fun x => (x, s)) <$> (liftM (OracleSpec.query t) : ProbComp (unifSpec.Range t)) := by
      rw [StateT.run_monadLift]; rfl
    rw [hlift, map_eq_bind_pure_comp, bind_assoc]
    simp only [Function.comp_apply, pure_bind, map_bind]
    refine bind_congr fun u => ?_
    exact ih u s

/-- A lifted public-randomness computation runs verbatim under `baseImpl`. -/
theorem run_base_liftM {α : Type} (oa : ProbComp α)
    (s : CombCache PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (simulateQ (baseImpl (K := K) (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂)
      (K₁ := K₁) (K₂ := K₂))
      (liftM oa : OracleComp (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) α)).run s =
      (fun x => (x, s)) <$> oa := by
  unfold baseImpl
  rw [QueryImpl.simulateQ_add_liftM_left]
  exact run_lift_base oa s

/-- A combiner query runs as the lazy random oracle on the cache. -/
theorem run_base_combinerQuery
    (x : PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂)
    (s : CombCache PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (simulateQ (baseImpl (K := K) (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂)
      (K₁ := K₁) (K₂ := K₂))
      (combinerQuery (K := K) (spec₂ := unifSpec) x)).run s =
      ((combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).randomOracle x).run s := by
  unfold combinerQuery baseImpl
  simp only [simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query, id_map]
  rfl


/-- Running a state modification in a `StateT` layer. -/
theorem run_modifyGet' {m : Type → Type} [Monad m] {σ α : Type} (f : σ → α × σ) (s : σ) :
    (StateT.modifyGet f : StateT σ m α).run s = pure (f s) := rfl

/-- Running a lifted computation in a `StateT` layer. -/
theorem run_lift' {m : Type → Type} [Monad m] [LawfulMonad m] {σ α : Type} (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α).run s = (fun a => (a, s)) <$> x := by
  simp only [StateT.lift, StateT.run, bind_pure_comp]

/-- The decapsulation projection with no challenge yet: the simulator's decapsulation, with the
combiner table as the projected state, is the hybrid decapsulation under the base handler. -/
theorem decapsQ_proj_real
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (keys₁ : Bool → PK₁ × SK₁) (keys₂ : Bool → PK₂ × SK₂) (chall : Option (C₁ × C₂))
    (β : Bool) (c : C₁ × C₂) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    Prod.map id SimState.comb <$>
      ((decapsQ (S := unifSpec) (realCfg kem₁ kem₂ p₁ p₂ keys₁ keys₂ chall false) β c).run s) =
    (simulateQ (baseImpl (K := K) (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂)
      (K₁ := K₁) (K₂ := K₂))
      (if chall = some c then pure none
        else (hybridRO (K := K) kem₁ kem₂ p₁ p₂).decaps
          ((keys₁ β).2, (keys₂ β).2) c)).run s.comb := by
  rcases hc : chall with _ | ⟨c₁s, c₂s⟩
  · simp only [decapsQ, realCfg, hybridRO, parallelRO, parallelROOver, Option.isNone_none,
      reduceCtorEq, Bool.false_eq_true, false_and, ↓reduceIte, modify, modifyGet,
      MonadStateOf.modifyGet, run_modifyGet', run_lift', StateT.run_bind, simulateQ_bind,
      run_base_liftM, pure_bind, map_bind, bind_map_left]
    refine bind_congr fun a => bind_congr fun a_1 => ?_
    rcases a with _ | k₁ <;> rcases a_1 with _ | k₂
    · simp only [Prod.map, StateT.run_pure, simulateQ_pure, map_pure]
      rfl
    · simp only [Prod.map, StateT.run_pure, simulateQ_pure, map_pure]
      rfl
    · simp only [Prod.map, StateT.run_pure, simulateQ_pure, map_pure]
      rfl
    · simp only [roQuery, simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, StateT.run_mk]
      rw [run_base_combinerQuery]
      rfl
  · simp only [decapsQ, realCfg, hybridRO, parallelRO, parallelROOver, Option.isNone_some,
      Bool.false_eq_true, false_and, ↓reduceIte, Option.some.injEq, Option.map_some]
    by_cases h : (c₁s, c₂s) = c
    · simp only [h, ↓reduceIte]
      simp only [Prod.map, StateT.run_pure, simulateQ_pure, map_pure]
      rfl
    · simp only [h, ↓reduceIte]
      simp only [StateT.run_bind, simulateQ_bind, run_base_liftM, run_lift', map_bind,
        bind_map_left]
      refine bind_congr fun a => bind_congr fun a_1 => ?_
      rcases a with _ | k₁ <;> rcases a_1 with _ | k₂
      · simp only [Prod.map, StateT.run_pure, simulateQ_pure, map_pure]
        rfl
      · simp only [Prod.map, StateT.run_pure, simulateQ_pure, map_pure]
        rfl
      · simp only [Prod.map, StateT.run_pure, simulateQ_pure, map_pure]
        rfl
      · simp only [roQuery, simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, StateT.run_mk]
        rw [run_base_combinerQuery]
        rfl

/-- The pre-challenge phase, one query: the simulator's answer, with the combiner table as the
projected state, is the base handler applied to the ANO pre-challenge handler. -/
theorem pre_hproj
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (keys₁ : Bool → PK₁ × SK₁) (keys₂ : Bool → PK₂ × SK₂)
    (t : (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).Domain)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    Prod.map id SimState.comb <$>
      ((simImpl (spec₂ := unifSpec) (realCfg kem₁ kem₂ p₁ p₂ keys₁ keys₂ none false)) t).run s =
    (simulateQ (baseImpl (K := K) (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂)
        (K₁ := K₁) (K₂ := K₂))
      ((hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_preChallengeImpl
        ((keys₁ false).2, (keys₂ false).2) ((keys₁ true).2, (keys₂ true).2) t)).run s.comb := by
  rcases t with (u | x) | ⟨β, c⟩
  · simp only [add_apply_inl, simImpl, HasQuery.instOfMonadLift_query, monadLift_self,
      QueryImpl.add_apply_inl, StateT.run_lift, bind_pure_comp, Functor.map_map, Prod.map_apply,
      id_eq, KEMScheme.ANO_CCA_preChallengeImpl, QueryImpl.liftTarget_self, QueryImpl.add_apply_eq,
      QueryImpl.id'_apply, baseImpl]
    rfl
  · simp only [add_apply_inl, add_apply_inr, simImpl, HasQuery.instOfMonadLift_query, monadLift_self,
      directRO, roQuery, QueryImpl.withCaching_apply, uniformSampleImpl_apply, StateT.run_bind,
      StateT.run_get, pure_bind, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
      StateT.run_modify, StateT.run_mk, Functor.map_map, Prod.map_apply, id_eq, Prod.mk.eta,
      id_map', KEMScheme.ANO_CCA_preChallengeImpl, QueryImpl.liftTarget_self,
      QueryImpl.add_apply_eq, QueryImpl.id'_apply]
    exact (run_base_combinerQuery x s.comb).symm
  · simp only [simImpl, QueryImpl.add_apply_inr, KEMScheme.ANO_CCA_preChallengeImpl]
    refine (decapsQ_proj_real kem₁ kem₂ p₁ p₂ keys₁ keys₂ none β c s).trans ?_
    cases β
    · rfl
    · rfl


/-- The post-challenge phase, one query: the simulator with the challenge set to `cStar` answers
like the base handler applied to the ANO post-challenge handler. -/
theorem post_hproj
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (keys₁ : Bool → PK₁ × SK₁) (keys₂ : Bool → PK₂ × SK₂) (cStar : C₁ × C₂)
    (t : (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).Domain)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    Prod.map id SimState.comb <$>
      ((simImpl (spec₂ := unifSpec)
        (realCfg kem₁ kem₂ p₁ p₂ keys₁ keys₂ (some cStar) false)) t).run s =
    (simulateQ (baseImpl (K := K) (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂)
        (K₁ := K₁) (K₂ := K₂))
      ((hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_postChallengeImpl
        ((keys₁ false).2, (keys₂ false).2) ((keys₁ true).2, (keys₂ true).2) cStar t)).run s.comb := by
  rcases t with (u | x) | ⟨β, c⟩
  · simp only [add_apply_inl, simImpl, HasQuery.instOfMonadLift_query, monadLift_self,
      QueryImpl.add_apply_inl, StateT.run_lift, bind_pure_comp, Functor.map_map, Prod.map_apply,
      id_eq, KEMScheme.ANO_CCA_postChallengeImpl, QueryImpl.liftTarget_self, QueryImpl.add_apply_eq,
      QueryImpl.id'_apply, baseImpl]
    rfl
  · simp only [add_apply_inl, add_apply_inr, simImpl, HasQuery.instOfMonadLift_query, monadLift_self,
      directRO, roQuery, QueryImpl.withCaching_apply, uniformSampleImpl_apply, StateT.run_bind,
      StateT.run_get, pure_bind, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
      StateT.run_modify, StateT.run_mk, Functor.map_map, Prod.map_apply, id_eq, Prod.mk.eta,
      id_map', KEMScheme.ANO_CCA_postChallengeImpl, QueryImpl.liftTarget_self,
      QueryImpl.add_apply_eq, QueryImpl.id'_apply]
    exact (run_base_combinerQuery x s.comb).symm
  · simp only [simImpl, QueryImpl.add_apply_eq, QueryImpl.add_apply_inr,
      KEMScheme.ANO_CCA_postChallengeImpl]
    refine (decapsQ_proj_real kem₁ kem₂ p₁ p₂ keys₁ keys₂ (some cStar) β c s).trans ?_
    have hc : (some cStar = some c) = (c = cStar) :=
      propext ⟨fun e => (Option.some.inj e).symm, fun e => congrArg some e.symm⟩
    simp only [hc]
    cases β <;> by_cases h : c = cStar <;> simp only [h, ↓reduceIte] <;> rfl


/-- The pre-challenge phase of the simulator, run over a whole computation, projects onto the
base handler applied to the ANO pre-challenge handler. -/
theorem pre_phase
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (keys₁ : Bool → PK₁ × SK₁) (keys₂ : Bool → PK₂ × SK₂) {α : Type}
    (oa : OracleComp ((hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_oracleSpec) α)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    Prod.map id SimState.comb <$>
      (simulateQ (simImpl (realCfg kem₁ kem₂ p₁ p₂ keys₁ keys₂ none false))
        (oa : OracleComp (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) α)).run s =
    (simulateQ (baseImpl (K := K) (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂)
        (K₁ := K₁) (K₂ := K₂))
      (simulateQ ((hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_preChallengeImpl
        ((keys₁ false).2, (keys₂ false).2) ((keys₁ true).2, (keys₂ true).2)) oa)).run s.comb := by
  rw [← QueryImpl.simulateQ_compose]
  exact map_run_simulateQ_eq_of_query_map_eq _ _ SimState.comb
    (fun t s => pre_hproj kem₁ kem₂ p₁ p₂ keys₁ keys₂ t s) _ s

/-- The post-challenge phase of the simulator, run over a whole computation, projects onto the
base handler applied to the ANO post-challenge handler. -/
theorem post_phase
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (keys₁ : Bool → PK₁ × SK₁) (keys₂ : Bool → PK₂ × SK₂) (cStar : C₁ × C₂) {α : Type}
    (oa : OracleComp ((hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_oracleSpec) α)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    Prod.map id SimState.comb <$>
      (simulateQ (simImpl (realCfg kem₁ kem₂ p₁ p₂ keys₁ keys₂ (some cStar) false))
        (oa : OracleComp (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) α)).run s =
    (simulateQ (baseImpl (K := K) (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂)
        (K₁ := K₁) (K₂ := K₂))
      (simulateQ ((hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_postChallengeImpl
        ((keys₁ false).2, (keys₂ false).2) ((keys₁ true).2, (keys₂ true).2) cStar) oa)).run
        s.comb := by
  rw [← QueryImpl.simulateQ_compose]
  exact map_run_simulateQ_eq_of_query_map_eq _ _ SimState.comb
    (fun t s => post_hproj kem₁ kem₂ p₁ p₂ keys₁ keys₂ cStar t s) _ s


/-- The hybrid keygen runs as its two legs, with the cache unchanged. -/
theorem keygen_run (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂) (s : CombCache PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (simulateQ (baseImpl (K := K) (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂)
        (K₁ := K₁) (K₂ := K₂)) ((hybridRO (K := K) kem₁ kem₂ p₁ p₂).keygen)).run s =
    (fun ks => (ks, s)) <$>
      (do let a ← kem₁.keygen; let b ← kem₂.keygen; pure ((a.1, b.1), (a.2, b.2))) := by
  unfold hybridRO parallelRO parallelROOver
  simp only [simulateQ_bind, StateT.run_bind, run_base_liftM, simulateQ_pure, StateT.run_pure,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]

/-- The hybrid encapsulation runs its two legs, then one combiner query on the cache. -/
theorem encaps_run (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂) (pk : PK₁ × PK₂)
    (s : CombCache PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (simulateQ (baseImpl (K := K) (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂)
        (K₁ := K₁) (K₂ := K₂)) ((hybridRO (K := K) kem₁ kem₂ p₁ p₂).encaps pk)).run s =
    (do let c₁ ← kem₁.encaps pk.1; let c₂ ← kem₂.encaps pk.2
        let q ← ((combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).randomOracle
            (pk.1, pk.2, c₁.1, c₂.1, c₁.2, c₂.2)).run s
        pure (((c₁.1, c₂.1), q.1), q.2)) := by
  unfold hybridRO parallelRO parallelROOver
  simp only [simulateQ_bind, StateT.run_bind, run_base_liftM, simulateQ_pure, StateT.run_pure,
    run_base_combinerQuery, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply]

/-- A sample from the lifted runtime runs verbatim under the base handler. -/
theorem lift_run {α : Type} (x : ProbComp α) (s : CombCache PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (simulateQ (baseImpl (K := K) (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂)
        (K₁ := K₁) (K₂ := K₂))
      ((hybridRuntime (K := K) (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂)
        (K₁ := K₁) (K₂ := K₂)).liftProbComp.toFun α x)).run s = (fun a => (a, s)) <$> x :=
  run_base_liftM x s

/-- Continuation congruence for a monadic bind. -/
theorem bind_congr' {m : Type → Type} [Monad m] {α β : Type} (x : m α) {f g : α → m β}
    (h : ∀ a, f a = g a) : x >>= f = x >>= g :=
  congrArg (x >>= ·) (funext h)

/-- One combiner query on the simulator state, as a run over the cache. -/
theorem roQuery_run (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂) (st : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (roQuery (S := unifSpec) (K := K) x).run st =
    (fun r => (r.1, { st with comb := r.2 })) <$>
      (liftM (((combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).randomOracle x).run st.comb) :
        OracleComp unifSpec (K × CombCache PK₁ PK₂ C₁ C₂ K₁ K₂ K)) := rfl

/-- The pre-challenge phase from an empty cache, as the simulator from its initial state. -/
theorem pre_init
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (keys₁ : Bool → PK₁ × SK₁) (keys₂ : Bool → PK₂ × SK₂) {α : Type}
    (oa : OracleComp ((hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_oracleSpec) α) :
    (simulateQ (baseImpl (K := K) (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂)
        (K₁ := K₁) (K₂ := K₂))
      (simulateQ ((hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_preChallengeImpl
        ((keys₁ false).2, (keys₂ false).2) ((keys₁ true).2, (keys₂ true).2)) oa)).run ∅ =
    Prod.map id SimState.comb <$>
      (simulateQ (simImpl (realCfg kem₁ kem₂ p₁ p₂ keys₁ keys₂ none false))
        (oa : OracleComp (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) α)).run SimState.init :=
  (pre_phase kem₁ kem₂ p₁ p₂ keys₁ keys₂ oa SimState.init).symm

/-- The real ANO game of the hybrid, run under the base handler from an empty cache, equals the
simulator game `gameReal` with its outcome mapped to the hidden-bit win and the final combiner
table. -/
theorem key_real (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary) :
    (simulateQ (baseImpl (K := K) (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂)
        (K₁ := K₁) (K₂ := K₂))
      ((hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Game (hybridRuntime (K := K)) A)).run ∅ =
    (fun r => (HybRun.win r, r.sim.comb)) <$> gameReal kem₁ kem₂ p₁ p₂ A := by
  unfold KEMScheme.ANO_CCA_Game gameReal gamePre realTail
  simp only [simulateQ_bind, StateT.run_bind, keygen_run, lift_run, encaps_run,
    Function.comp_apply, map_eq_bind_pure_comp, bind_assoc, pure_bind]
  refine bind_congr' _ fun x => ?_
  refine bind_congr' _ fun x1 => ?_
  refine bind_congr' _ fun x2 => ?_
  refine bind_congr' _ fun x3 => ?_
  have hpre := pre_init kem₁ kem₂ p₁ p₂ (fun β => if β = true then x2 else x)
    (fun β => if β = true then x3 else x1) (A.preChallenge (x.1, x1.1) (x2.1, x3.1))
  simp only [Bool.false_eq_true, ↓reduceIte] at hpre
  rw [hpre]
  simp only [map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr' _ fun r => ?_
  simp only [Function.comp_apply, pure_bind, Prod.map_fst, Prod.map_snd, id_eq, roQuery_run,
    monadLift_self, map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr' _ fun b => ?_
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    refine bind_congr' _ fun x_1 => ?_
    refine bind_congr' _ fun x_2 => ?_
    refine bind_congr' _ fun x_3 => ?_
    have hpost := post_phase kem₁ kem₂ p₁ p₂ (fun β => if β = true then x2 else x)
      (fun β => if β = true then x3 else x1) (x_1.1, x_2.1) (A.postChallenge r.1 (x_1.1, x_2.1) x_3.1)
      ({ r.2 with comb := x_3.2 })
    simp only [Bool.false_eq_true, ↓reduceIte] at hpost
    rw [← hpost]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Prod.map_fst, Prod.map_snd, id_eq,
      Function.comp_apply, simulateQ_pure, StateT.run_pure]
    refine bind_congr' _ fun x => ?_
    rfl

/-- The hybrid ANO-CCA game, observed through the lazily sampled combiner runtime, has the
distribution of the simulator game `gameReal` under its hidden-bit outcome. -/
theorem hybrid_ANO_CCA_Game_eq_gameReal (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary) :
    (hybridRuntime (K := K)).evalDist
        ((hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Game (hybridRuntime (K := K)) A) =
      𝒟[HybRun.win <$> gameReal kem₁ kem₂ p₁ p₂ A] := by
  refine (ProbCompRuntime.withStateOracle_evalDist
    (combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).randomOracle ∅ _).trans ?_
  rw [StateT.run'_eq, key_real, Functor.map_map]

end KEM
end PqStealth
