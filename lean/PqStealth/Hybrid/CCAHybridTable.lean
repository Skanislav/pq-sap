import PqStealth.Hybrid.CCAHybridBound
import PqStealth.KEM.TableOracle

/-!
# The random-oracle hybrid with a table-form second leg

This module runs the random-oracle hybrid `hybridRO kem₁ kem₂ p₁ p₂` whose second leg `kem₂` is a
KEM over `OracleComp spec₂`, where `spec₂` is answered by a table oracle `L : TableOracle spec₂`.
Its runtime `TableOracle.hybridRuntime L` is a bespoke runtime: it draws one leg-2 table eagerly up
front from `L.sample` and answers the combiner from a lazily sampled table that starts empty.

Binding the table first reduces the hybrid to the `ProbComp` hybrid at the per-table KEM
`L.kemAt kem₂ g`. The hybrid adversary becomes `L.advAt g A`; the ANO-CCA game under
`hybridRuntime` has the output measure of the per-table simulator game `gameReal`, averaged over
the table; and each leg-2 reduction, run against the fixed table, is the reduction built from the
per-table hybrid and adversary. Only output measures are averaged here; no advantage is averaged.

## Main definitions

* `PqStealth.KEM.TableOracle.hybridImpl`: the hybrid's oracles over a fixed leg-2 table and a
  lazily sampled combiner cache
* `PqStealth.KEM.TableOracle.hybridRuntime`: the runtime drawing the leg-2 table up front, with a
  lazily sampled combiner starting empty
* `PqStealth.KEM.TableOracle.fixedTableImpl`, `PqStealth.KEM.TableOracle.hybridAdvImpl`: the
  hybrid's oracles, and the hybrid adversary's oracles, answered against a fixed table
* `PqStealth.KEM.TableOracle.advAt`: a hybrid adversary run against a fixed table

## Main statements

* `PqStealth.KEM.TableOracle.hybrid_ANO_CCA_Game_evalDist`: under `hybridRuntime`, the hybrid's
  ANO-CCA game has the output measure of `gameReal` of the per-table hybrid and adversary,
  averaged over the table
* `PqStealth.KEM.TableOracle.makesAtMost_advAt`: the per-table adversary keeps the query bounds
* `PqStealth.KEM.TableOracle.anoAdvAt_reductionB`, `PqStealth.KEM.TableOracle.ukgAdvAt_reductionD`,
  `PqStealth.KEM.TableOracle.indAdvAt_reductionC`: each leg-2 reduction run against a fixed table
  is the reduction of the per-table hybrid and adversary
* `PqStealth.KEM.TableOracle.unit_hybridRuntime_evalDist`,
  `PqStealth.KEM.TableOracle.unit_hybridRuntime_liftProbComp`,
  `PqStealth.KEM.TableOracle.unit_advAt`: the trivial table gives back the `ProbComp` hybrid
-/

open OracleComp OracleSpec MeasureTheory ENNReal

namespace PqStealth
namespace KEM

variable {PK₁ SK₁ C₁ K₁ PK₂ SK₂ C₂ K₂ K : Type}
variable [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [SampleableType K]

/-! ## Transporting the simulator along a handler into another oracle world -/

section transport

variable {ιS ιS' : Type} {S : OracleSpec ιS} {S' : OracleSpec ιS'}
  [MonadLiftT ProbComp (OracleComp S)] [MonadLiftT ProbComp (OracleComp S')]

/-- One combiner-table query, transported along a handler that maps lifted `ProbComp`
computations to lifted `ProbComp` computations. -/
theorem simulateQ_roQuery_run_base (outer : QueryImpl S (OracleComp S'))
    (hlift : ∀ {α : Type} (pc : ProbComp α),
      simulateQ outer (liftM pc : OracleComp S α) = (liftM pc : OracleComp S' α))
    (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    simulateQ outer ((roQuery (S := S) (K := K) x).run s) =
      (roQuery (S := S') (K := K) x).run s := by
  simp only [roQuery, StateT.run_mk, simulateQ_map, hlift]

/-- One direct combiner query, transported as in `simulateQ_roQuery_run_base`. -/
theorem simulateQ_directRO_run_base (outer : QueryImpl S (OracleComp S'))
    (hlift : ∀ {α : Type} (pc : ProbComp α),
      simulateQ outer (liftM pc : OracleComp S α) = (liftM pc : OracleComp S' α))
    (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    simulateQ outer ((directRO (S := S) (K := K) x).run s) =
      (directRO (S := S') (K := K) x).run s := by
  simp only [directRO, StateT.run_bind, StateT.run_modify, pure_bind,
    simulateQ_roQuery_run_base outer hlift]

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₂] [DecidableEq K₁] [DecidableEq K₂] in
/-- One fresh-world challenge lookup, transported as in `simulateQ_roQuery_run_base`. -/
theorem simulateQ_chalQuery_run_base (outer : QueryImpl S (OracleComp S'))
    (hlift : ∀ {α : Type} (pc : ProbComp α),
      simulateQ outer (liftM pc : OracleComp S α) = (liftM pc : OracleComp S' α))
    (i : Bool × C₁) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    simulateQ outer ((chalQuery (S := S) (K := K) i).run s) =
      (chalQuery (S := S') (K := K) i).run s := by
  unfold chalQuery
  cases hc : s.chal i with
  | some k => simp only [StateT.run_bind, StateT.run_get, pure_bind, hc, StateT.run_pure,
      simulateQ_pure]
  | none =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hc, StateT.run_lift,
      StateT.run_set, StateT.run_pure, simulateQ_bind, simulateQ_pure, hlift, bind_assoc]

/-- One decapsulation query of the simulator, transported along a handler that maps lifted
`ProbComp` computations to lifted `ProbComp` computations and agrees with the configuration on
leg decapsulation. -/
theorem simulateQ_decapsQ_run_base (outer : QueryImpl S (OracleComp S'))
    (hlift : ∀ {α : Type} (pc : ProbComp α),
      simulateQ outer (liftM pc : OracleComp S α) = (liftM pc : OracleComp S' α))
    (cfgS : SimCfg S PK₁ PK₂ C₁ C₂ K₁ K₂) (cfgP : SimCfg S' PK₁ PK₂ C₁ C₂ K₁ K₂)
    (hpk : cfgS.pk = cfgP.pk) (hchall : cfgS.chall = cfgP.chall) (hfresh : cfgS.fresh = cfgP.fresh)
    (hdec₁ : ∀ β c, simulateQ outer (cfgS.dec₁ β c) = cfgP.dec₁ β c)
    (hdec₂ : ∀ β c₂, (cfgS.fresh = true → cfgS.chall.map Prod.snd ≠ some c₂) →
      simulateQ outer (cfgS.dec₂ β c₂) = cfgP.dec₂ β c₂)
    (β : Bool) (c : C₁ × C₂) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    simulateQ outer ((decapsQ (K := K) cfgS β c).run s) = (decapsQ (K := K) cfgP β c).run s := by
  have hro : ∀ (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂) (t : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K),
      simulateQ outer ((roQuery (S := S) (K := K) x).run t) =
        (roQuery (S := S') (K := K) x).run t :=
    simulateQ_roQuery_run_base outer hlift
  have hchal : ∀ (i : Bool × C₁) (t : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K),
      simulateQ outer ((chalQuery (S := S) (K := K) i).run t) =
        (chalQuery (S := S') (K := K) i).run t :=
    simulateQ_chalQuery_run_base outer hlift
  have hd2 : ¬(cfgP.fresh = true ∧ Option.map Prod.snd cfgP.chall = some c.2) →
      simulateQ outer (cfgS.dec₂ β c.2) = cfgP.dec₂ β c.2 := by
    intro hn
    apply hdec₂
    intro hf h
    exact hn ⟨by rw [← hfresh]; exact hf, by rw [← hchall]; exact h⟩
  simp only [decapsQ, hchall, hfresh, hpk]
  split_ifs with h1 h2 h3
  all_goals simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
    simulateQ_bind, simulateQ_pure, hdec₁, pure_bind, bind_assoc]
  · congr 1
    funext x
    rcases x with _ | k₁ <;>
      simp only [simulateQ_pure, StateT.run_pure, StateT.run_map, simulateQ_map, hchal]
  · rw [hd2 ‹¬(cfgP.fresh = true ∧ Option.map Prod.snd cfgP.chall = some c.2)›]
    congr 1
    funext x
    congr 1
    funext x₁
    rcases x with _ | k₁ <;> rcases x₁ with _ | k₂ <;>
      simp only [simulateQ_pure, StateT.run_pure, StateT.run_map, simulateQ_map, hro]
  · congr 1
    funext x
    rcases x with _ | k₁ <;>
      simp only [simulateQ_pure, StateT.run_pure, StateT.run_map, simulateQ_map, hchal]
  · rw [hd2 ‹¬(cfgP.fresh = true ∧ Option.map Prod.snd cfgP.chall = some c.2)›]
    congr 1
    funext x
    congr 1
    funext x₁
    rcases x with _ | k₁ <;> rcases x₁ with _ | k₂ <;>
      simp only [simulateQ_pure, StateT.run_pure, StateT.run_map, simulateQ_map, hro]

end transport

namespace TableOracle

variable {ι₂ : Type} {spec₂ : OracleSpec ι₂} [MonadLiftT ProbComp (OracleComp spec₂)]

/-! ## The hybrid against a fixed table -/

/-- The hybrid's oracles answered against the fixed table `g`: `spec₂` queries are answered by
`L.answer g`, lifted into the world of a `ProbComp` second leg, and combiner queries are passed
through. -/
def fixedTableImpl (L : TableOracle spec₂) (g : L.Table) :
    QueryImpl (withCombiner spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K)
      (OracleComp (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K)) :=
  (L.answer g).liftTarget (OracleComp (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K)) +
    (QueryImpl.id' (combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K)).liftTarget
      (OracleComp (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K))

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] [SampleableType K] in
/-- A lifted `ProbComp` computation runs unchanged against the fixed table. -/
theorem simulateQ_fixedTableImpl_liftM (L : TableOracle spec₂) (g : L.Table) {α : Type}
    (pc : ProbComp α) :
    simulateQ (L.fixedTableImpl (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂) (K₁ := K₁)
        (K₂ := K₂) (K := K) g)
        (liftM pc : OracleComp (withCombiner spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K) α) =
      (liftM pc : OracleComp (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) α) := by
  change simulateQ _ (liftM (liftM pc : OracleComp spec₂ α) :
    OracleComp (withCombiner spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K) α) = _
  rw [fixedTableImpl, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget, L.answer_liftM]

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] [SampleableType K] in
/-- A lifted leg-2 computation runs against the fixed table as its simulation by `L.answer g`. -/
theorem simulateQ_fixedTableImpl_liftM_spec₂ (L : TableOracle spec₂) (g : L.Table) {α : Type}
    (oc : OracleComp spec₂ α) :
    simulateQ (L.fixedTableImpl (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂) (K₁ := K₁)
        (K₂ := K₂) (K := K) g)
        (liftM oc : OracleComp (withCombiner spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K) α) =
      (liftM (simulateQ (L.answer g) oc) :
        OracleComp (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) α) := by
  rw [fixedTableImpl, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget]

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] [SampleableType K] in
/-- A combiner query passes through the fixed table. -/
theorem simulateQ_fixedTableImpl_combinerQuery (L : TableOracle spec₂) (g : L.Table)
    (x : PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂) :
    simulateQ (L.fixedTableImpl (K := K) g) (combinerQuery (K := K) (spec₂ := spec₂) x) =
      combinerQuery (K := K) (spec₂ := unifSpec) x := by
  rw [combinerQuery, simulateQ_spec_query]
  rfl

/-- The handler that runs a hybrid adversary against the fixed table `g`: its hybrid queries are
answered by `L.fixedTableImpl g` and its decapsulation queries are passed through. -/
def hybridAdvImpl (L : TableOracle spec₂) (g : L.Table) :
    QueryImpl (HybridOracleSpec spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K)
      (OracleComp (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K)) :=
  (L.fixedTableImpl g).liftTarget
      (OracleComp (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K)) +
    (QueryImpl.id' ((Bool × (C₁ × C₂)) →ₒ Option K)).liftTarget
      (OracleComp (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K))

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] [SampleableType K] in
/-- A game handler that passes the hybrid's oracles through, followed by the fixed table, is the
adversary run against the table followed by the per-table game handler, provided the two
decapsulation handlers agree after the table is applied. -/
theorem simulateQ_fixedTableImpl_simulateQ_add (L : TableOracle spec₂) (g : L.Table)
    (implD : QueryImpl ((Bool × (C₁ × C₂)) →ₒ Option K)
      (OracleComp (withCombiner spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K)))
    (implD' : QueryImpl ((Bool × (C₁ × C₂)) →ₒ Option K)
      (OracleComp (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K)))
    (hD : ∀ t, simulateQ (L.fixedTableImpl g) (implD t) = implD' t) {α : Type}
    (oa : OracleComp (HybridOracleSpec spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K) α) :
    simulateQ (L.fixedTableImpl g)
        (simulateQ (QueryImpl.id' (withCombiner spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K) + implD) oa) =
      simulateQ (QueryImpl.id' (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) + implD')
        (simulateQ (L.hybridAdvImpl g) oa) := by
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply
    (impl := (QueryImpl.id' (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) + implD') ∘ₛ
      L.hybridAdvImpl g) ?_ oa, QueryImpl.simulateQ_compose]
  rintro (t | t)
  · simp only [QueryImpl.apply_compose, QueryImpl.add_apply_inl, QueryImpl.id'_apply,
      simulateQ_spec_query, hybridAdvImpl, QueryImpl.liftTarget_apply,
      QueryImpl.simulateQ_add_liftM_left, simulateQ_id']
  · simp only [QueryImpl.apply_compose, QueryImpl.add_apply_inr, hD, hybridAdvImpl,
      QueryImpl.liftTarget_apply, QueryImpl.simulateQ_add_liftM_right, QueryImpl.id'_apply,
      simulateQ_spec_query]

section hybridAt

variable (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEMScheme (OracleComp spec₂) K₂ PK₂ SK₂ C₂)
  (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] [SampleableType K] in
/-- Against the fixed table, the hybrid's key generation is that of the per-table hybrid. -/
theorem simulateQ_fixedTableImpl_keygen (L : TableOracle spec₂) (g : L.Table) :
    simulateQ (L.fixedTableImpl g) (hybridRO (K := K) kem₁ kem₂ p₁ p₂).keygen =
      (hybridRO (K := K) kem₁ (L.kemAt kem₂ g) p₁ p₂).keygen := by
  simp only [hybridRO, parallelRO, parallelROOver, simulateQ_bind, simulateQ_pure,
    simulateQ_fixedTableImpl_liftM, simulateQ_fixedTableImpl_liftM_spec₂, kemAt]

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] [SampleableType K] in
/-- Against the fixed table, the hybrid's encapsulation is that of the per-table hybrid. -/
theorem simulateQ_fixedTableImpl_encaps (L : TableOracle spec₂) (g : L.Table) (pk : PK₁ × PK₂) :
    simulateQ (L.fixedTableImpl g) ((hybridRO (K := K) kem₁ kem₂ p₁ p₂).encaps pk) =
      (hybridRO (K := K) kem₁ (L.kemAt kem₂ g) p₁ p₂).encaps pk := by
  simp only [hybridRO, parallelRO, parallelROOver, simulateQ_bind, simulateQ_pure,
    simulateQ_fixedTableImpl_liftM, simulateQ_fixedTableImpl_liftM_spec₂,
    simulateQ_fixedTableImpl_combinerQuery, kemAt]

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] [SampleableType K] in
/-- Against the fixed table, the hybrid's decapsulation is that of the per-table hybrid. -/
theorem simulateQ_fixedTableImpl_decaps (L : TableOracle spec₂) (g : L.Table) (sk : SK₁ × SK₂)
    (c : C₁ × C₂) :
    simulateQ (L.fixedTableImpl g) ((hybridRO (K := K) kem₁ kem₂ p₁ p₂).decaps sk c) =
      (hybridRO (K := K) kem₁ (L.kemAt kem₂ g) p₁ p₂).decaps sk c := by
  simp only [hybridRO, parallelRO, parallelROOver, simulateQ_bind,
    simulateQ_fixedTableImpl_liftM, simulateQ_fixedTableImpl_liftM_spec₂, kemAt]
  refine bind_congr fun k₁? => bind_congr fun k₂? => ?_
  rcases k₁? with _ | k₁ <;> rcases k₂? with _ | k₂ <;>
    simp only [simulateQ_pure, simulateQ_map, simulateQ_fixedTableImpl_combinerQuery]

variable {kem₁ kem₂ p₁ p₂} in
/-- The hybrid adversary `A` run against the fixed table `g`: the same state, with both phases
simulated by `L.hybridAdvImpl g`. -/
def advAt (L : TableOracle spec₂) (g : L.Table)
    (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary) :
    (hybridRO (K := K) kem₁ (L.kemAt kem₂ g) p₁ p₂).ANO_CCA_Adversary where
  State := A.State
  preChallenge pk0 pk1 := simulateQ (L.hybridAdvImpl g) (A.preChallenge pk0 pk1)
  postChallenge st c k := simulateQ (L.hybridAdvImpl g) (A.postChallenge st c k)

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] [SampleableType K] in
/-- The hybrid's pre-challenge ANO-CCA handler commutes with the fixed table. -/
theorem simulateQ_fixedTableImpl_preChallengeImpl (L : TableOracle spec₂) (g : L.Table)
    (sk0 sk1 : SK₁ × SK₂) {α : Type}
    (oa : OracleComp (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_oracleSpec α) :
    simulateQ (L.fixedTableImpl g)
        (simulateQ ((hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_preChallengeImpl sk0 sk1) oa) =
      simulateQ ((hybridRO (K := K) kem₁ (L.kemAt kem₂ g) p₁ p₂).ANO_CCA_preChallengeImpl sk0 sk1)
        (simulateQ (L.hybridAdvImpl g) oa) := by
  refine L.simulateQ_fixedTableImpl_simulateQ_add g _ _ ?_ oa
  rintro ⟨b, c⟩
  cases b
  · exact simulateQ_fixedTableImpl_decaps kem₁ kem₂ p₁ p₂ L g sk0 c
  · exact simulateQ_fixedTableImpl_decaps kem₁ kem₂ p₁ p₂ L g sk1 c

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq K₁] [DecidableEq K₂]
  [SampleableType K] in
/-- The hybrid's post-challenge ANO-CCA handler commutes with the fixed table. -/
theorem simulateQ_fixedTableImpl_postChallengeImpl (L : TableOracle spec₂) (g : L.Table)
    (sk0 sk1 : SK₁ × SK₂) (cStar : C₁ × C₂) {α : Type}
    (oa : OracleComp (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_oracleSpec α) :
    simulateQ (L.fixedTableImpl g)
        (simulateQ ((hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_postChallengeImpl sk0 sk1 cStar)
          oa) =
      simulateQ
        ((hybridRO (K := K) kem₁ (L.kemAt kem₂ g) p₁ p₂).ANO_CCA_postChallengeImpl sk0 sk1 cStar)
        (simulateQ (L.hybridAdvImpl g) oa) := by
  refine L.simulateQ_fixedTableImpl_simulateQ_add g _ _ ?_ oa
  rintro ⟨b, c⟩
  dsimp only
  split_ifs
  · exact simulateQ_pure _ _
  · exact simulateQ_fixedTableImpl_decaps kem₁ kem₂ p₁ p₂ L g sk1 c
  · exact simulateQ_fixedTableImpl_decaps kem₁ kem₂ p₁ p₂ L g sk0 c

end hybridAt

/-! ## The hybrid runtime of a table oracle -/

/-- The handler of the hybrid's oracles over a table and a combiner cache: `spec₂` queries are
answered by `L.answer` at the table, which stays fixed, and combiner queries by the lazily sampled
combiner table. -/
noncomputable def hybridImpl (L : TableOracle spec₂) :
    QueryImpl (withCombiner spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K)
      (StateT (L.Table × CombCache PK₁ PK₂ C₁ C₂ K₁ K₂ K) ProbComp) :=
  (⟨fun t => StateT.mk fun s => (fun a => (a, s)) <$> L.answer s.1 t⟩ :
      QueryImpl spec₂ (StateT (L.Table × CombCache PK₁ PK₂ C₁ C₂ K₁ K₂ K) ProbComp)) +
    (⟨fun x => StateT.mk fun s => (fun r => (r.1, (s.1, r.2))) <$>
        ((combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).randomOracle x).run s.2⟩ :
      QueryImpl (combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K)
        (StateT (L.Table × CombCache PK₁ PK₂ C₁ C₂ K₁ K₂ K) ProbComp))

/-- The hybrid handler run from the table `g` is the base handler of the `ProbComp` hybrid run on
the computation answered against `g`, with the table kept alongside the combiner cache. -/
theorem run_simulateQ_hybridImpl (L : TableOracle spec₂) (g : L.Table) {α : Type}
    (oa : OracleComp (withCombiner spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K) α)
    (s : CombCache PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (simulateQ L.hybridImpl oa).run (g, s) =
      Prod.map id (fun s' => (g, s')) <$>
        (simulateQ (baseImpl (K := K) (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂)
          (K₁ := K₁) (K₂ := K₂)) (simulateQ (L.fixedTableImpl g) oa)).run s := by
  rw [← QueryImpl.simulateQ_compose]
  refine (map_run_simulateQ_eq_of_query_map_eq _ _ (fun s' => (g, s')) ?_ oa s).symm
  rintro (t | x) s'
  · simp only [QueryImpl.apply_compose, fixedTableImpl, QueryImpl.add_apply_inl,
      QueryImpl.liftTarget_apply, run_base_liftM, Functor.map_map]
    rfl
  · simp only [QueryImpl.apply_compose, fixedTableImpl, QueryImpl.add_apply_inr,
      QueryImpl.liftTarget_apply, QueryImpl.id'_apply, baseImpl,
      QueryImpl.simulateQ_add_liftM_right, simulateQ_spec_query]
    rfl

section runtime

variable [LawfulMonadLiftT ProbComp (OracleComp spec₂)]

/-- A bespoke runtime for the hybrid over a table oracle: one leg-2 table is drawn eagerly up
front from `L.sample`, and the combiner is a lazily sampled table starting empty. -/
noncomputable def hybridRuntime (L : TableOracle spec₂) :
    ProbCompRuntime (OracleComp (withCombiner spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K)) where
  toSemanticsVia :=
    { Sem := StateT (L.Table × CombCache PK₁ PK₂ C₁ C₂ K₁ K₂ K) ProbComp
      instMonadSem := inferInstance
      interpret := simulateQ' L.hybridImpl
      observe := fun mx => 𝒟[L.sample >>= fun g => StateT.run' mx (g, ∅)]
      observe_apply_univ_le_one := fun mx => _root_.evalDist_apply_univ_le_one _ }
  toProbCompLift := ProbCompLift.ofMonadLift _
  evalDist_map_eq f hf mx := by
    change 𝒟[L.sample >>= fun g => StateT.run' (simulateQ L.hybridImpl (f <$> mx)) (g, ∅)] =
      (𝒟[L.sample >>= fun g => StateT.run' (simulateQ L.hybridImpl mx) (g, ∅)]).map f
    simp only [simulateQ_map, StateT.run'_map', ← map_bind, evalDist_map _ hf]

/-- The hybrid runtime of a table oracle observes the table average of the simulated runs from
the empty combiner cache. -/
theorem hybridRuntime_evalDist (L : TableOracle spec₂) {α : Type} [MeasurableSpace α]
    (oa : OracleComp (withCombiner spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K) α) :
    (L.hybridRuntime (K := K)).evalDist oa =
      𝒟[L.sample >>= fun g => (simulateQ L.hybridImpl oa).run' (g, ∅)] :=
  rfl

/-- The `ProbComp` lift of the hybrid runtime of a table oracle is the monad lift. -/
theorem hybridRuntime_liftProbComp_toFun (L : TableOracle spec₂) {α : Type} (pc : ProbComp α) :
    (L.hybridRuntime (K := K)).liftProbComp.toFun α pc =
      (liftM pc : OracleComp (withCombiner spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K) α) :=
  rfl

omit [LawfulMonadLiftT ProbComp (OracleComp spec₂)] in
/-- The `ProbComp` lift of the hybrid runtime of a `ProbComp` second leg is the monad lift. -/
theorem _root_.PqStealth.KEM.hybridRuntime_liftProbComp_toFun {α : Type} (pc : ProbComp α) :
    (KEM.hybridRuntime (K := K) (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂) (K₁ := K₁)
      (K₂ := K₂)).liftProbComp.toFun α pc =
      (liftM pc : OracleComp (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) α) :=
  rfl

section hybridGame

variable {kem₁ : KEM PK₁ SK₁ C₁ K₁} {kem₂ : KEMScheme (OracleComp spec₂) K₂ PK₂ SK₂ C₂}
  {p₁ : SK₁ → PK₁} {p₂ : SK₂ → PK₂}

/-- Against the fixed table `g`, the hybrid's ANO-CCA game under its table runtime is the ANO-CCA
game of the per-table hybrid, under the lazily sampled combiner runtime, of the per-table
adversary. -/
theorem simulateQ_fixedTableImpl_ANO_CCA_Game (L : TableOracle spec₂) (g : L.Table)
    (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary) :
    simulateQ (L.fixedTableImpl g)
        ((hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Game (L.hybridRuntime (K := K)) A) =
      (hybridRO (K := K) kem₁ (L.kemAt kem₂ g) p₁ p₂).ANO_CCA_Game (KEM.hybridRuntime (K := K))
        (L.advAt g A) := by
  unfold KEMScheme.ANO_CCA_Game
  rw [simulateQ_bind, simulateQ_fixedTableImpl_keygen]
  refine bind_congr fun p₀ => ?_
  obtain ⟨pk0, sk0⟩ := p₀
  dsimp only
  rw [simulateQ_bind, simulateQ_fixedTableImpl_keygen]
  refine bind_congr fun p₁' => ?_
  obtain ⟨pk1, sk1⟩ := p₁'
  dsimp only
  rw [simulateQ_bind, simulateQ_fixedTableImpl_preChallengeImpl]
  refine bind_congr fun st => ?_
  rw [simulateQ_bind, hybridRuntime_liftProbComp_toFun, simulateQ_fixedTableImpl_liftM,
    _root_.PqStealth.KEM.hybridRuntime_liftProbComp_toFun]
  refine bind_congr fun b => ?_
  rw [simulateQ_bind, simulateQ_fixedTableImpl_encaps]
  refine bind_congr fun p₂' => ?_
  obtain ⟨cStar, kStar⟩ := p₂'
  dsimp only
  rw [simulateQ_bind, simulateQ_fixedTableImpl_postChallengeImpl]
  refine bind_congr fun b' => ?_
  rw [simulateQ_pure]

/-- Under the hybrid runtime of a table oracle, the hybrid's ANO-CCA game has the output measure
of the simulator game `gameReal` of the per-table hybrid and adversary, averaged over the table,
under its hidden-bit outcome. -/
theorem hybrid_ANO_CCA_Game_evalDist (L : TableOracle spec₂)
    (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary) :
    (L.hybridRuntime (K := K)).evalDist
        ((hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Game (L.hybridRuntime (K := K)) A) =
      𝒟[L.sample >>= fun g =>
        HybRun.win <$> gameReal kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)] := by
  rw [hybridRuntime_evalDist]
  congr 1
  refine bind_congr fun g => ?_
  rw [StateT.run'_eq, run_simulateQ_hybridImpl, simulateQ_fixedTableImpl_ANO_CCA_Game, key_real,
    Functor.map_map, Functor.map_map]
  rfl

end hybridGame

end runtime

/-! ## Query bounds against a fixed table -/

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] [SampleableType K] in
/-- A `ProbComp` computation lifted into the hybrid adversary's world makes no query outside the
uniform-sampling oracle. -/
theorem isQueryBoundP_liftM_liftM
    {q : (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).Domain → Prop} [DecidablePred q]
    (hq : ∀ n, ¬ q (Sum.inl (Sum.inl n))) {α : Type} (pc : ProbComp α) :
    IsQueryBoundP (liftM (liftM pc : OracleComp (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) α) :
      OracleComp (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) α) q 0 := by
  induction pc using OracleComp.inductionOn with
  | pure a =>
    simp only [liftM_pure]
    exact isQueryBoundP_pure ..
  | query_bind n k ih =>
    simp only [liftM_bind]
    exact isQueryBoundP_bind_zero _ _
      ((isQueryBoundP_query_iff (spec := HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) q
        (Sum.inl (Sum.inl n)) 0).2 fun h => absurd h (hq n)) ih

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] [SampleableType K] in
/-- Running a hybrid adversary against the fixed table preserves its query bounds: a `spec₂`
query becomes a lifted `ProbComp` computation, which makes no combiner or decapsulation query,
and combiner and decapsulation queries pass through. -/
theorem isQueryBoundP_simulateQ_hybridAdvImpl (L : TableOracle spec₂) (g : L.Table)
    {p : (HybridOracleSpec spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K).Domain → Prop} [DecidablePred p]
    {q : (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).Domain → Prop} [DecidablePred q]
    (hq : ∀ n, ¬ q (Sum.inl (Sum.inl n)))
    (hcomb : ∀ x, p (Sum.inl (Sum.inr x)) ↔ q (Sum.inl (Sum.inr x)))
    (hdec : ∀ y, p (Sum.inr y) ↔ q (Sum.inr y)) {α : Type}
    {oa : OracleComp (HybridOracleSpec spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K) α} {n : ℕ}
    (h : IsQueryBoundP oa p n) : IsQueryBoundP (simulateQ (L.hybridAdvImpl g) oa) q n := by
  refine h.simulateQ_of_step (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with (t | x) | y
    · exact (isQueryBoundP_liftM_liftM hq _).mono (Nat.zero_le 1)
    · exact (isQueryBoundP_query_iff (spec := HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) q
        (Sum.inl (Sum.inr x)) 1).2 fun _ => Nat.one_pos
    · exact (isQueryBoundP_query_iff (spec := HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) q
        (Sum.inr y) 1).2 fun _ => Nat.one_pos
  · rcases t with (t | x) | y
    · exact isQueryBoundP_liftM_liftM hq _
    · exact (isQueryBoundP_query_iff (spec := HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) q
        (Sum.inl (Sum.inr x)) 0).2 fun h' => absurd ((hcomb x).2 h') ht
    · exact (isQueryBoundP_query_iff (spec := HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) q
        (Sum.inr y) 0).2 fun h' => absurd ((hdec y).2 h') ht

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] [SampleableType K] in
/-- The per-table adversary keeps the combiner and decapsulation query bounds of `A`. -/
theorem makesAtMost_advAt {kem₁ : KEM PK₁ SK₁ C₁ K₁}
    {kem₂ : KEMScheme (OracleComp spec₂) K₂ PK₂ SK₂ C₂} {p₁ : SK₁ → PK₁} {p₂ : SK₂ → PK₂}
    (L : TableOracle spec₂) {A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary}
    {qPre qPost qDpre : ℕ} (hq : MakesAtMostCombinerQueries kem₁ kem₂ p₁ p₂ A qPre qPost qDpre)
    (g : L.Table) :
    MakesAtMostCombinerQueries kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A) qPre qPost qDpre :=
  ⟨fun pk0 pk1 => L.isQueryBoundP_simulateQ_hybridAdvImpl g (fun _ => Bool.false_ne_true)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) (hq.1 pk0 pk1),
    fun pk0 pk1 => L.isQueryBoundP_simulateQ_hybridAdvImpl g (fun _ => Bool.false_ne_true)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) (hq.2.1 pk0 pk1),
    fun st c k => L.isQueryBoundP_simulateQ_hybridAdvImpl g (fun _ => Bool.false_ne_true)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) (hq.2.2 st c k)⟩

/-! ## The standard-model instance -/

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] [SampleableType K] in
/-- Against the trivial table, the fixed-table handler is the identity. -/
theorem unit_fixedTableImpl :
    TableOracle.unit.fixedTableImpl (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂) (K₁ := K₁)
      (K₂ := K₂) (K := K) () = QueryImpl.id' (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) := by
  ext t
  rcases t with n | x <;> rfl

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] [SampleableType K] in
/-- Against the trivial table, the adversary handler is the identity. -/
theorem unit_hybridAdvImpl :
    TableOracle.unit.hybridAdvImpl (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂) (K₁ := K₁)
      (K₂ := K₂) (K := K) () = QueryImpl.id' (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) := by
  ext t
  rcases t with (n | x) | y <;> rfl

/-- The hybrid runtime of the trivial table observes the lazily sampled combiner runtime. -/
theorem unit_hybridRuntime_evalDist {α : Type} [MeasurableSpace α]
    (oa : OracleComp (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) α) :
    (TableOracle.unit.hybridRuntime (K := K)).evalDist oa =
      (KEM.hybridRuntime (K := K)).evalDist oa := by
  rw [hybridRuntime_evalDist]
  change 𝒟[(pure () : ProbComp Unit) >>= fun g =>
    (simulateQ TableOracle.unit.hybridImpl oa).run' (g, ∅)] =
      𝒟[(simulateQ (baseImpl (K := K) (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂)
        (K₁ := K₁) (K₂ := K₂)) oa).run' ∅]
  rw [pure_bind, StateT.run'_eq, StateT.run'_eq]
  refine (congrArg (fun x => 𝒟[Prod.fst <$> x])
    (run_simulateQ_hybridImpl TableOracle.unit () oa ∅)).trans ?_
  rw [unit_fixedTableImpl, simulateQ_id', Functor.map_map]
  rfl

/-- The hybrid runtime of the trivial table and the lazily sampled combiner runtime lift
`ProbComp` computations the same way. -/
theorem unit_hybridRuntime_liftProbComp :
    (TableOracle.unit.hybridRuntime (K := K) (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂)
      (K₁ := K₁) (K₂ := K₂)).liftProbComp = (KEM.hybridRuntime (K := K)).liftProbComp :=
  rfl

/-- The ANO-CCA advantage of a hybrid with a `ProbComp` second leg is the same under the hybrid
runtime of the trivial table and under the lazily sampled combiner runtime. -/
theorem unit_hybrid_ANO_CCA_Advantage (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary) :
    (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Advantage (TableOracle.unit.hybridRuntime (K := K))
        A =
      (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Advantage (KEM.hybridRuntime (K := K)) A := by
  unfold KEMScheme.ANO_CCA_Advantage
  rw [unit_hybridRuntime_evalDist]
  rfl

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] [SampleableType K] in
/-- Against the trivial table, the per-table adversary is `A` itself, read at the per-table
hybrid. -/
theorem unit_advAt (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) (p₁ : SK₁ → PK₁)
    (p₂ : SK₂ → PK₂) (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary) :
    TableOracle.unit.advAt () A = ⟨A.State, A.preChallenge, A.postChallenge⟩ := by
  simp only [advAt, unit_hybridAdvImpl]
  congr 1
  · funext pk0 pk1
    exact simulateQ_id' _
  · funext st c k
    exact simulateQ_id' _

/-! ## The reductions against a fixed table -/

/-- The `ProbComp`-leg simulator runs a `ProbComp` computation lifted into the hybrid adversary's
world as the computation itself, lifted into the outer world, with the state unchanged. -/
theorem run_simulateQ_simImpl_liftM_liftM {ιS' : Type} {S' : OracleSpec ιS'}
    [MonadLiftT ProbComp (OracleComp S')] [LawfulMonadLiftT ProbComp (OracleComp S')]
    (cfg : SimCfg S' PK₁ PK₂ C₁ C₂ K₁ K₂) {α : Type} (pc : ProbComp α)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (simulateQ (simImpl (K := K) (spec₂ := unifSpec) cfg)
      (liftM (liftM pc : OracleComp (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) α) :
        OracleComp (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) α)).run s =
      (liftM pc : OracleComp S' α) >>= fun a => pure (a, s) := by
  induction pc using OracleComp.inductionOn with
  | pure a => simp only [liftM_pure, simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind n k ih =>
    have hq : (simulateQ (simImpl (K := K) (spec₂ := unifSpec) cfg)
        (liftM (liftM (liftM (OracleSpec.query n) : ProbComp _) :
          OracleComp (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) _) :
            OracleComp (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) _)).run s =
        (liftM (liftM (OracleSpec.query n) : ProbComp _) : OracleComp S' _) >>=
          fun a => pure (a, s) := by
      rw [simImpl, QueryImpl.simulateQ_add_liftM_left, QueryImpl.simulateQ_add_liftM_left,
        simulateQ_spec_query, StateT.run_lift]
      rfl
    simp only [liftM_bind, simulateQ_bind, StateT.run_bind, hq, bind_assoc, pure_bind, ih]

/-- Transporting the simulator over the second leg's oracle `spec₂` along a handler `outer` into
another oracle world: provided `outer` maps lifted `ProbComp` computations to lifted `ProbComp`
computations, answers each `spec₂` query by `L.answer g`, and agrees with the configuration on
leg decapsulation, a run of the simulator followed by `outer` is a run of the `ProbComp`-leg
simulator on the adversary run against the table `g`. -/
theorem simulateQ_simImpl_run_hybridAdvImpl {ιS ιS' : Type} {S : OracleSpec ιS}
    {S' : OracleSpec ιS'} [MonadLiftT ProbComp (OracleComp S)]
    [MonadLiftT (OracleComp spec₂) (OracleComp S)] [MonadLiftT ProbComp (OracleComp S')]
    [LawfulMonadLiftT ProbComp (OracleComp S')] (L : TableOracle spec₂) (g : L.Table)
    (outer : QueryImpl S (OracleComp S'))
    (hlift : ∀ {α : Type} (pc : ProbComp α),
      simulateQ outer (liftM pc : OracleComp S α) = (liftM pc : OracleComp S' α))
    (hspec : ∀ t, simulateQ outer
      (liftM (query (spec := spec₂) t : OracleComp spec₂ (spec₂.Range t)) :
        OracleComp S (spec₂.Range t)) = (liftM (L.answer g t) : OracleComp S' (spec₂.Range t)))
    (cfgS : SimCfg S PK₁ PK₂ C₁ C₂ K₁ K₂) (cfgP : SimCfg S' PK₁ PK₂ C₁ C₂ K₁ K₂)
    (hpk : cfgS.pk = cfgP.pk) (hchall : cfgS.chall = cfgP.chall) (hfresh : cfgS.fresh = cfgP.fresh)
    (hdec₁ : ∀ β c, simulateQ outer (cfgS.dec₁ β c) = cfgP.dec₁ β c)
    (hdec₂ : ∀ β c₂, (cfgS.fresh = true → cfgS.chall.map Prod.snd ≠ some c₂) →
      simulateQ outer (cfgS.dec₂ β c₂) = cfgP.dec₂ β c₂) {α : Type}
    (oa : OracleComp (HybridOracleSpec spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K) α)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    simulateQ outer ((simulateQ (simImpl (K := K) (spec₂ := spec₂) cfgS) oa).run s) =
      (simulateQ (simImpl (K := K) (spec₂ := unifSpec) cfgP)
        (simulateQ (L.hybridAdvImpl g) oa)).run s := by
  have himpl : outer.mapStateTBase (simImpl (K := K) (spec₂ := spec₂) cfgS) =
      simImpl (K := K) (spec₂ := unifSpec) cfgP ∘ₛ L.hybridAdvImpl g := by
    ext t s'
    rcases t with (t | x) | ⟨β, c⟩
    · simp only [QueryImpl.mapStateTBase_apply, StateT.run_mk, QueryImpl.apply_compose,
        hybridAdvImpl, fixedTableImpl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
        run_simulateQ_simImpl_liftM_liftM]
      simp only [simImpl, QueryImpl.add_apply_inl, StateT.run_lift, simulateQ_bind, hspec,
        simulateQ_pure]
    · simp only [QueryImpl.mapStateTBase_apply, StateT.run_mk, QueryImpl.apply_compose,
        hybridAdvImpl, fixedTableImpl, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
        QueryImpl.liftTarget_apply, simImpl, QueryImpl.simulateQ_add_liftM_left,
        QueryImpl.simulateQ_add_liftM_right, QueryImpl.id'_apply, simulateQ_spec_query,
        simulateQ_directRO_run_base outer hlift]
    · simp only [QueryImpl.mapStateTBase_apply, StateT.run_mk, QueryImpl.apply_compose,
        hybridAdvImpl, QueryImpl.add_apply_inr, QueryImpl.liftTarget_apply, simImpl,
        QueryImpl.simulateQ_add_liftM_right, QueryImpl.id'_apply, simulateQ_spec_query,
        simulateQ_decapsQ_run_base outer hlift cfgS cfgP hpk hchall hfresh hdec₁ hdec₂]
  rw [QueryImpl.simulateQ_mapStateTBase_run, himpl, QueryImpl.simulateQ_compose]

section liftImpl

variable {κ : Type} {D : OracleSpec κ}

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] [SampleableType K] in
/-- A lifted `ProbComp` computation runs unchanged under `L.liftImpl g`. -/
theorem simulateQ_liftImpl_liftM (L : TableOracle spec₂) (g : L.Table) {α : Type}
    (pc : ProbComp α) :
    simulateQ (L.liftImpl g D) (liftM pc : OracleComp (spec₂ + D) α) =
      (liftM pc : OracleComp (unifSpec + D) α) := by
  change simulateQ _ (liftM (liftM pc : OracleComp spec₂ α) : OracleComp (spec₂ + D) α) = _
  rw [liftImpl, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget, L.answer_liftM]

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] [SampleableType K] in
/-- A lifted leg-2 computation runs under `L.liftImpl g` as its simulation by `L.answer g`. -/
theorem simulateQ_liftImpl_liftM_spec₂ (L : TableOracle spec₂) (g : L.Table) {α : Type}
    (oc : OracleComp spec₂ α) :
    simulateQ (L.liftImpl g D) (liftM oc : OracleComp (spec₂ + D) α) =
      (liftM (simulateQ (L.answer g) oc) : OracleComp (unifSpec + D) α) := by
  rw [liftImpl, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget]

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] [SampleableType K] in
/-- A lifted `spec₂` query is answered under `L.liftImpl g` by `L.answer g`. -/
theorem simulateQ_liftImpl_liftM_query (L : TableOracle spec₂) (g : L.Table) (t : ι₂) :
    simulateQ (L.liftImpl g D)
        (liftM (query (spec := spec₂) t : OracleComp spec₂ (spec₂.Range t)) :
          OracleComp (spec₂ + D) (spec₂.Range t)) =
      (liftM (L.answer g t) : OracleComp (unifSpec + D) (spec₂.Range t)) := by
  rw [simulateQ_liftImpl_liftM_spec₂, simulateQ_HasQuery_query]

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] [SampleableType K] in
/-- A query to the extra oracle `D` passes through `L.liftImpl g`. -/
theorem simulateQ_liftImpl_query_inr (L : TableOracle spec₂) (g : L.Table) (y : κ) :
    simulateQ (L.liftImpl g D) (query (spec := spec₂ + D) (Sum.inr y) :
        OracleComp (spec₂ + D) (D.Range y)) =
      (query (spec := unifSpec + D) (Sum.inr y) : OracleComp (unifSpec + D) (D.Range y)) := by
  rw [simulateQ_HasQuery_query]
  rfl

end liftImpl

section reductionsAt

variable {kem₁ : KEM PK₁ SK₁ C₁ K₁} {kem₂ : KEMScheme (OracleComp spec₂) K₂ PK₂ SK₂ C₂}
  {p₁ : SK₁ → PK₁} {p₂ : SK₂ → PK₂}

/-- A run of the reductions' simulator against the leg-2 anonymity oracles, followed by the
fixed table, is the per-table reductions' simulator run on the adversary against the table. -/
theorem simulateQ_liftImpl_anoCfg_run (L : TableOracle spec₂) (g : L.Table)
    (keys₁ : Bool → PK₁ × SK₁) (pk₂ : Bool → PK₂) (chall : Option (C₁ × C₂)) (fresh : Bool)
    {α : Type} (oa : OracleComp (HybridOracleSpec spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K) α)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    simulateQ (L.liftImpl g ((Bool × C₂) →ₒ Option K₂))
        ((simulateQ (simImpl (K := K) (spec₂ := spec₂)
          (anoCfg (spec₂ := spec₂) (K₂ := K₂) kem₁ keys₁ pk₂ chall fresh)) oa).run s) =
      (simulateQ (simImpl (K := K) (spec₂ := unifSpec)
          (anoCfg (spec₂ := unifSpec) (K₂ := K₂) kem₁ keys₁ pk₂ chall fresh))
        (simulateQ (L.hybridAdvImpl g) oa)).run s :=
  L.simulateQ_simImpl_run_hybridAdvImpl g (L.liftImpl g ((Bool × C₂) →ₒ Option K₂))
    (simulateQ_liftImpl_liftM L g) (simulateQ_liftImpl_liftM_query L g)
    (anoCfg (spec₂ := spec₂) (K₂ := K₂) kem₁ keys₁ pk₂ chall fresh)
    (anoCfg (spec₂ := unifSpec) (K₂ := K₂) kem₁ keys₁ pk₂ chall fresh) rfl rfl rfl
    (fun _ _ => simulateQ_liftImpl_liftM L g _) (fun _ _ _ => simulateQ_liftImpl_query_inr L g _)
    oa s

/-- Against the fixed table, the reductions' pre-challenge phase is that of the per-table
hybrid and adversary. -/
theorem simulateQ_liftImpl_anoPre (L : TableOracle spec₂) (g : L.Table)
    (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary) (pk0 pk1 : PK₂) :
    simulateQ (L.liftImpl g ((Bool × C₂) →ₒ Option K₂)) (anoPre kem₁ kem₂ p₁ p₂ A pk0 pk1) =
      anoPre kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A) pk0 pk1 := by
  unfold anoPre
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_liftImpl_liftM]
  refine bind_congr fun a₀ => bind_congr fun a₁ => ?_
  exact congrArg (· >>= _) (L.simulateQ_liftImpl_anoCfg_run g _ _ _ _ _ _)

/-- Against the fixed table, the reductions' post-challenge phase is that of the per-table
hybrid and adversary. -/
theorem simulateQ_liftImpl_anoPost (L : TableOracle spec₂) (g : L.Table)
    (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary)
    (s : RedState A.State PK₁ SK₁ PK₂ C₁ C₂ K₁ K₂ K) (c₂ : C₂) :
    simulateQ (L.liftImpl g ((Bool × C₂) →ₒ Option K₂)) (anoPost kem₁ kem₂ p₁ p₂ A s c₂) =
      anoPost kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A) s c₂ := by
  unfold anoPost
  simp only [simulateQ_bind, simulateQ_liftImpl_liftM]
  refine bind_congr fun c₁ => bind_congr fun kStar => ?_
  exact L.simulateQ_liftImpl_anoCfg_run g _ _ _ _ _ _

/-- Against the fixed table, the ciphertext-only ANO-CCA reduction `reductionB` is the reduction
of the per-table hybrid and adversary. -/
theorem anoAdvAt_reductionB (L : TableOracle spec₂) (g : L.Table)
    (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary) :
    L.anoAdvAt g (reductionB kem₁ kem₂ p₁ p₂ A) =
      reductionB kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A) := by
  simp only [anoAdvAt, reductionB, simulateQ_map, simulateQ_liftImpl_anoPre,
    simulateQ_liftImpl_anoPost]
  rfl

/-- Against the fixed table, the unintended-key reduction `reductionD` is the reduction of the
per-table hybrid and adversary. -/
theorem ukgAdvAt_reductionD (L : TableOracle spec₂) (g : L.Table)
    (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary) :
    L.ukgAdvAt g (reductionD kem₁ kem₂ p₁ p₂ A) =
      reductionD kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A) := by
  simp only [ukgAdvAt, reductionD, simulateQ_map, simulateQ_liftImpl_anoPre,
    simulateQ_liftImpl_anoPost]
  rfl

/-- A run of the IND-CCA reduction's simulator, followed by the fixed table, is the per-table
reduction's simulator run on the adversary against the table. -/
theorem simulateQ_liftImpl_indCfg_run (L : TableOracle spec₂) (g : L.Table)
    (keys₁ : Bool → PK₁ × SK₁) (pk₂ : Bool → PK₂) (slot : Bool) (skO : SK₂)
    (chall : Option (C₁ × C₂)) (fresh : Bool) {α : Type}
    (oa : OracleComp (HybridOracleSpec spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K) α)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    simulateQ (L.liftImpl g (C₂ →ₒ Option K₂))
        ((simulateQ (simImpl (K := K) (spec₂ := spec₂)
          (indCfg kem₁ kem₂ keys₁ pk₂ slot skO chall fresh)) oa).run s) =
      (simulateQ (simImpl (K := K) (spec₂ := unifSpec)
          (indCfg kem₁ (L.kemAt kem₂ g) keys₁ pk₂ slot skO chall fresh))
        (simulateQ (L.hybridAdvImpl g) oa)).run s :=
  L.simulateQ_simImpl_run_hybridAdvImpl g (L.liftImpl g (C₂ →ₒ Option K₂))
    (simulateQ_liftImpl_liftM L g) (simulateQ_liftImpl_liftM_query L g)
    (indCfg kem₁ kem₂ keys₁ pk₂ slot skO chall fresh)
    (indCfg kem₁ (L.kemAt kem₂ g) keys₁ pk₂ slot skO chall fresh) rfl rfl rfl
    (fun _ _ => simulateQ_liftImpl_liftM L g _) (fun β c _ => by
      dsimp only [indCfg]
      split_ifs
      · exact simulateQ_liftImpl_query_inr L g c
      · exact simulateQ_liftImpl_liftM_spec₂ L g _)
    oa s

/-- Against the fixed table, the IND-CCA reduction's pre-challenge phase is that of the
per-table hybrid and adversary. -/
theorem simulateQ_liftImpl_indPre [SampleableType K₂] (L : TableOracle spec₂) (g : L.Table)
    (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary) (pk : PK₂) :
    simulateQ (L.liftImpl g (C₂ →ₒ Option K₂)) (indPre kem₁ kem₂ p₁ p₂ A pk) =
      indPre kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A) pk := by
  unfold indPre
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_liftImpl_liftM,
    simulateQ_liftImpl_liftM_spec₂]
  refine bind_congr fun slot => bind_congr fun a₀ => bind_congr fun a₁ =>
    bind_congr fun o => ?_
  exact congrArg (· >>= _) (L.simulateQ_liftImpl_indCfg_run g _ _ _ _ _ _ _ _)

/-- Against the fixed table, the IND-CCA reduction's post-challenge phase is that of the
per-table hybrid and adversary. -/
theorem simulateQ_liftImpl_indPost [SampleableType K₂] (L : TableOracle spec₂) (g : L.Table)
    (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary)
    (s : RedState A.State PK₁ SK₁ PK₂ C₁ C₂ K₁ K₂ K × Bool × SK₂) (c₂ : C₂) (k : K₂) :
    simulateQ (L.liftImpl g (C₂ →ₒ Option K₂)) (indPost kem₁ kem₂ p₁ p₂ A s c₂ k) =
      indPost kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A) s c₂ k := by
  unfold indPost
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_liftImpl_liftM]
  refine bind_congr fun c₁ => bind_congr fun kStar => ?_
  exact congrArg (· >>= _) (L.simulateQ_liftImpl_indCfg_run g _ _ _ _ _ _ _ _)

/-- Against the fixed table, the IND-CCA reduction `reductionC` is the reduction of the
per-table hybrid and adversary. -/
theorem indAdvAt_reductionC [SampleableType K₂] (L : TableOracle spec₂) (g : L.Table)
    (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary) :
    L.indAdvAt g (reductionC kem₁ kem₂ p₁ p₂ A) =
      reductionC kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A) := by
  simp only [indAdvAt, reductionC, simulateQ_liftImpl_indPre, simulateQ_liftImpl_indPost]
  rfl

end reductionsAt

end TableOracle

end KEM
end PqStealth
