import PqStealth.HybridRO
import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable
import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable

/-!
A finite-domain, 256-bit-output model of SHA3 as a sampled random function.
This is not a theorem about the deterministic SHA3-256 algorithm: that algorithm
is not uniformly distributed over functions. The idealization samples the entire
function independently and uniformly; no distributional assertion about SHA3-256
is assumed or proved here.
-/

open OracleComp OracleSpec

namespace PqStealth.KEM
/-- Sample a complete ideal combiner table and run an adaptive hybrid-world game
with fixed combiner responses and live uniform sampling. -/
noncomputable def sampledCombinerGame
    {PK₁ PK₂ C₁ C₂ K₁ K₂ K : Type}
    [Fintype PK₁] [Fintype PK₂] [Fintype C₁] [Fintype C₂]
    [Fintype K₁] [Fintype K₂]
    [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
    [DecidableEq K₁] [DecidableEq K₂] [SampleableType K]
    (game : OracleComp (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) Bool) : ProbComp Bool := do
  let table ← ($ᵗ ((PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂) → K) : ProbComp _)
  simulateQ (fixedCombinerImpl table) game
 
/-- Full-table sampling and lazy random-oracle evaluation give equal outcome
distributions for every adaptive game over the actual six-tuple combiner world.
This does not identify a deterministic hash function with an ideal oracle. -/
theorem sampledCombinerGame_eq_lazy
    {PK₁ PK₂ C₁ C₂ K₁ K₂ K : Type}
    [Fintype PK₁] [Fintype PK₂] [Fintype C₁] [Fintype C₂]
    [Fintype K₁] [Fintype K₂]
    [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
    [DecidableEq K₁] [DecidableEq K₂] [SampleableType K]
    (game : OracleComp (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) Bool) :
    𝒟[sampledCombinerGame game] =
      (ProbCompRuntime.rom (combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) ∅).evalDist game := by
  rw [ProbCompRuntime.rom_evalDist,
    OracleComp.evalDist_simulateQ_romImpl_run'_eq_completeTable game ∅]
  simp only [OracleComp.completeTable_empty]
  rfl
 

/-- The finite six-component input domain of the illustrative SHA3 combiner. -/
abbrev SHA3ModelInput := Bool × Bool × Bool × Bool × Bool × Bool

/-- The 256-bit output domain of the illustrative SHA3 combiner. -/
abbrev SHA3ModelOutput := BitVec 256

/-- The named coupling: sample one entire random-function table, then execute the
oracle game with that fixed table. Every cell is a uniform 256-bit word and cells
are independent. This is an idealized SHA3 oracle, not concrete SHA3-256. -/
noncomputable def sampledSHA3Game {α : Type}
    (game : OracleComp (SHA3ModelInput →ₒ SHA3ModelOutput) α) : ProbComp α := do
  let table ← ($ᵗ (SHA3ModelInput → SHA3ModelOutput) : ProbComp _)
  pure (evalWithAnswerFn (QueryImpl.ofFn table) game)

/-- Any adaptive game, including games with repeated queries, has exactly the
same output distribution with the sampled-function model and the pinned lazy RO.
No bound is required: the finite input domain permits sampling the entire table. -/
theorem sampledSHA3Game_eq_lazy {α : Type} [MeasurableSpace α]
    (game : OracleComp (SHA3ModelInput →ₒ SHA3ModelOutput) α) :
    𝒟[sampledSHA3Game game] =
      𝒟[(simulateQ (SHA3ModelInput →ₒ SHA3ModelOutput).randomOracle game).run' ∅] := by
  exact (evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable game).symm

/-- A two-query game that observes whether the oracle keeps its answer on a
repeated query, rather than merely querying and discarding its answer. -/
def repeatedSHA3Game (input : SHA3ModelInput) :
    OracleComp (SHA3ModelInput →ₒ SHA3ModelOutput) Bool := do
  let first ← (query (spec := SHA3ModelInput →ₒ SHA3ModelOutput) input)
  let second ← (query (spec := SHA3ModelInput →ₒ SHA3ModelOutput) input)
  pure (first == second)

/-- The repeated-query game is distributionally identified in the two models. -/
theorem repeatedSHA3Game_eq_lazy (input : SHA3ModelInput) :
    𝒟[sampledSHA3Game (repeatedSHA3Game input)] =
      𝒟[(simulateQ (SHA3ModelInput →ₒ SHA3ModelOutput).randomOracle
        (repeatedSHA3Game input)).run' ∅] :=
  sampledSHA3Game_eq_lazy (repeatedSHA3Game input)

end PqStealth.KEM
