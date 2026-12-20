import PqStealth.CCAHybridSim

open OracleComp OracleSpec

namespace PqStealth
namespace KEM

variable {PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K : Type}
  [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [SampleableType K]

/-- One combiner query from a cache only adds the queried input to the cache. -/
theorem combRO_support_isSome {c : (combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).QueryCache}
    {x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂} {u : K} {c' : (combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).QueryCache}
    (hz : (u, c') ∈ support (((combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).randomOracle x).run c))
    (y : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂) (hy : (c' y).isSome) : (c y).isSome ∨ y = x := by
  rw [randomOracle.run_eq] at hz
  cases h : c x with
  | some v =>
    simp only [h, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hz
    obtain ⟨-, rfl⟩ := hz
    exact Or.inl (by simpa using hy)
  | none =>
    simp only [h, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop, Prod.mk.injEq] at hz
    obtain ⟨u', -, hu, hc⟩ := hz
    subst hc
    by_cases hyx : y = x
    · exact Or.inr hyx
    · left
      rw [QueryCache.cacheQuery_of_ne _ _ hyx] at hy
      simpa using hy

end KEM
end PqStealth
