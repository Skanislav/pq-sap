import PqStealth.Hybrid.HybridKEM.Parallel

/-!
# Parallel hybrid KEM with a random-oracle combiner

`KEM.parallel` takes the combiner as a pure function. The CCA anonymity analysis
of a hybrid needs the combiner to be a *query* to a lazily sampled random
oracle, so that a reduction can answer combiner queries it cannot evaluate (see
`docs/active-security/cca-hybrid-anonymity.md`). This module defines that hybrid, `parallelRO`,
and proves it is well formed: instantiating the
oracle with any fixed function `h` gives exactly `KEM.parallel` with combiner
`h`, so every CPA-level and correctness result for `parallel` applies to it for
each `h`.

The second leg is a KEM over an arbitrary interface `spec₂` (a `ProbComp` KEM
is the case `spec₂ = unifSpec`), so a Fujisaki–Okamoto KEM over
`UTransform.oracleSpec` can be that leg. The well-formedness theorems below are
stated for the `ProbComp` second leg.

Nothing here is a security statement. `parallel` and its theorems are untouched.

## Main definitions

* `PqStealth.KEM.combinerSpec`: the combiner's oracle: the six inputs `KEM.parallel`'s `combine`
  receives, to the hybrid shared secret
* `PqStealth.KEM.parallelRO`: the parallel hybrid with a random-oracle combiner
* `PqStealth.KEM.fixedCombinerImpl`: answers the combiner oracle with a fixed function `h`,
  forwarding uniform sampling

## Main statements

* `PqStealth.KEM.parallelROWith_perfectlyCorrect`: the random-oracle hybrid is perfectly correct
  under every fixed oracle function, given the component hypotheses
-/

open OracleComp OracleSpec

namespace PqStealth

namespace KEM

variable {PK₁ SK₁ C₁ K₁ PK₂ SK₂ C₂ K₂ K : Type}

/-- The combiner's oracle: the six inputs `KEM.parallel`'s `combine` receives,
to the hybrid shared secret. -/
abbrev combinerSpec (PK₁ PK₂ C₁ C₂ K₁ K₂ K : Type) :=
  (PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂) →ₒ K

/-- The interface of the hybrid over a second-leg interface `spec₂`: whatever
`spec₂` provides, plus the combiner oracle. -/
abbrev withCombiner {ι₂ : Type} (spec₂ : OracleSpec ι₂) (PK₁ PK₂ C₁ C₂ K₁ K₂ K : Type) :=
  spec₂ + combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K

/-- Computations with uniform sampling and the combiner oracle: `withCombiner`
at a `ProbComp` second leg. -/
abbrev combinerROSpec (PK₁ PK₂ C₁ C₂ K₁ K₂ K : Type) :=
  withCombiner unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K

/-- One combiner-oracle query. -/
def combinerQuery {ι₂ : Type} {spec₂ : OracleSpec ι₂}
    (x : PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂) :
    OracleComp (withCombiner spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K) K :=
  (withCombiner spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K).query (Sum.inr x)

/-- **The parallel hybrid over a chosen oracle world.** The same hybrid as
`parallelRO`, with the world `W` it lives in and the combiner query `cq` left as
arguments. `parallelRO` is the case `W = spec₂ + combinerSpec`. A stateful
runtime for the combiner needs the right-associated world
`unifSpec + (h₂ + combinerSpec)`, which is the other case this serves
(`PqStealth.CCAHybrid`). -/
def parallelROOver {ι₂ : Type} {spec₂ : OracleSpec ι₂} {ιW : Type} {W : OracleSpec ιW}
    [MonadLiftT ProbComp (OracleComp W)] [MonadLiftT (OracleComp spec₂) (OracleComp W)]
    (cq : PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂ → OracleComp W K)
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEMScheme (OracleComp spec₂) K₂ PK₂ SK₂ C₂)
    (publicOfSecret₁ : SK₁ → PK₁) (publicOfSecret₂ : SK₂ → PK₂) :
    KEMScheme (OracleComp W) K (PK₁ × PK₂) (SK₁ × SK₂) (C₁ × C₂) where
  keygen := do
    let ks₁ ← (liftM kem₁.keygen : OracleComp W _)
    let ks₂ ← (liftM kem₂.keygen : OracleComp W _)
    pure ((ks₁.1, ks₂.1), (ks₁.2, ks₂.2))
  encaps := fun pk => do
    let ck₁ ← (liftM (kem₁.encaps pk.1) : OracleComp W _)
    let ck₂ ← (liftM (kem₂.encaps pk.2) : OracleComp W _)
    let k ← cq (pk.1, pk.2, ck₁.1, ck₂.1, ck₁.2, ck₂.2)
    pure ((ck₁.1, ck₂.1), k)
  decaps := fun sk c => do
    let k₁? ← (liftM (kem₁.decaps sk.1 c.1) : OracleComp W _)
    let k₂? ← (liftM (kem₂.decaps sk.2 c.2) : OracleComp W _)
    match k₁?, k₂? with
    | some k₁, some k₂ =>
      some <$> cq (publicOfSecret₁ sk.1, publicOfSecret₂ sk.2, c.1, c.2, k₁, k₂)
    | _, _ => pure none

/-- **The parallel hybrid with a random-oracle combiner.** The first leg is a
`ProbComp` KEM (the classical leg: sampling only). The second leg is a KEM over
an arbitrary interface `spec₂ ⊇ unifSpec`, so that a Fujisaki–Okamoto KEM, whose
interface is `unifSpec` plus its hash oracles (`UTransform.oracleSpec`), is a
valid second leg and a ROM proof about it can discharge the hybrid's
hypotheses. The hybrid shared secret is one oracle query on the same six inputs
`KEM.parallel`'s combiner sees, made by both encapsulation and decapsulation, so
they agree on the oracle's answer. -/
def parallelRO {ι₂ : Type} {spec₂ : OracleSpec ι₂} [MonadLiftT ProbComp (OracleComp spec₂)]
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEMScheme (OracleComp spec₂) K₂ PK₂ SK₂ C₂)
    (publicOfSecret₁ : SK₁ → PK₁) (publicOfSecret₂ : SK₂ → PK₂) :
    KEMScheme (OracleComp (withCombiner spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K)) K
      (PK₁ × PK₂) (SK₁ × SK₂) (C₁ × C₂) :=
  parallelROOver (K := K) (spec₂ := spec₂) (combinerQuery (K := K) (spec₂ := spec₂))
    kem₁ kem₂ publicOfSecret₁ publicOfSecret₂

/-! ## Instantiating the oracle with a fixed function -/

/-- Answer the combiner oracle with a fixed function `h`, forwarding uniform
sampling. -/
noncomputable def fixedCombinerImpl
    (h : PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂ → K) :
    QueryImpl (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) ProbComp :=
  (HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)) +
    (show QueryImpl (combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) ProbComp from
      ⟨fun x => (pure (h x) : ProbComp K)⟩)

/-- Uniform sampling passes through the fixed-function handler untouched, so a
lifted component computation is unchanged. -/
theorem simulateQ_fixedCombinerImpl_liftM
    (h : PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂ → K) {α : Type} (oa : ProbComp α) :
    simulateQ (fixedCombinerImpl (K := K) h)
        (liftM oa : OracleComp (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) α) = oa := by
  unfold fixedCombinerImpl
  rw [QueryImpl.simulateQ_add_liftM_left]
  exact QueryImpl.simulateQ_toQueryImpl oa

/-- A combiner query is answered by `h`. -/
theorem simulateQ_fixedCombinerImpl_combinerQuery
    (h : PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂ → K) (x : PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂) :
    simulateQ (fixedCombinerImpl (K := K) h)
        (combinerQuery (K := K) (spec₂ := unifSpec) x) = pure (h x) := by
  simp only [fixedCombinerImpl, combinerQuery, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query]
  rfl

/-- The random-oracle hybrid with its oracle answered by the fixed function `h`,
as an ordinary `ProbComp` KEM. -/
noncomputable def parallelROWith (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (publicOfSecret₁ : SK₁ → PK₁) (publicOfSecret₂ : SK₂ → PK₂)
    (h : PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂ → K) :
    KEM (PK₁ × PK₂) (SK₁ × SK₂) (C₁ × C₂) K where
  keygen := simulateQ (fixedCombinerImpl (K := K) h)
    (parallelRO (K := K) kem₁ kem₂ publicOfSecret₁ publicOfSecret₂).keygen
  encaps := fun pk => simulateQ (fixedCombinerImpl (K := K) h)
    ((parallelRO (K := K) kem₁ kem₂ publicOfSecret₁ publicOfSecret₂).encaps pk)
  decaps := fun sk c => simulateQ (fixedCombinerImpl (K := K) h)
    ((parallelRO (K := K) kem₁ kem₂ publicOfSecret₁ publicOfSecret₂).decaps sk c)

/-- **Well-formedness.** Fixing the oracle to a function `h` turns `parallelRO`
into `KEM.parallel` with combiner `h`. -/
theorem parallelROWith_eq_parallel (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (publicOfSecret₁ : SK₁ → PK₁) (publicOfSecret₂ : SK₂ → PK₂)
    (h : PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂ → K) :
    parallelROWith kem₁ kem₂ publicOfSecret₁ publicOfSecret₂ h =
      parallel kem₁ kem₂ publicOfSecret₁ publicOfSecret₂
        (fun a b c d e f => h (a, b, c, d, e, f)) := by
  have hl : ∀ {α : Type} (oa : ProbComp α),
      simulateQ (fixedCombinerImpl (K := K) h)
        (liftM oa : OracleComp (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) α) = oa :=
    fun oa => simulateQ_fixedCombinerImpl_liftM h oa
  have hq : ∀ x : PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂,
      simulateQ (fixedCombinerImpl (K := K) h) (combinerQuery (K := K) (spec₂ := unifSpec) x) = pure (h x) :=
    fun x => simulateQ_fixedCombinerImpl_combinerQuery h x
  unfold parallelROWith parallelRO parallelROOver parallel
  congr 1
  · simp only [simulateQ_bind, simulateQ_pure, hl]
  · funext pk
    simp only [simulateQ_bind, simulateQ_pure, hl, hq, pure_bind]
  · funext sk c
    simp only [simulateQ_bind, hl]
    refine bind_congr fun k₁? => bind_congr fun k₂? => ?_
    cases k₁? <;> cases k₂? <;>
      simp only [simulateQ_pure, simulateQ_map, hq, map_pure]

/-- The random-oracle hybrid is perfectly correct under every fixed oracle
function, given the same component hypotheses as `parallel_perfectlyCorrect`. -/
theorem parallelROWith_perfectlyCorrect [DecidableEq K₁] [DecidableEq K₂] [DecidableEq K]
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (publicOfSecret₁ : SK₁ → PK₁) (publicOfSecret₂ : SK₂ → PK₂)
    (hpk₁ : kem₁.PublicKeyBound publicOfSecret₁)
    (hpk₂ : kem₂.PublicKeyBound publicOfSecret₂)
    (hcorrect₁ : kem₁.PerfectlyCorrect ProbCompRuntime.probComp)
    (hcorrect₂ : kem₂.PerfectlyCorrect ProbCompRuntime.probComp)
    (h : PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂ → K) :
    (parallelROWith kem₁ kem₂ publicOfSecret₁ publicOfSecret₂ h).PerfectlyCorrect
      ProbCompRuntime.probComp := by
  rw [parallelROWith_eq_parallel]
  exact parallel_perfectlyCorrect kem₁ kem₂ publicOfSecret₁ publicOfSecret₂ _ hpk₁ hpk₂
    hcorrect₁ hcorrect₂

end KEM

end PqStealth
