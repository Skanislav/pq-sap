import PqStealth.Hybrid.HybridRO
import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic

/-!
# Collision resistance of the lazy random-oracle combiner

`CollisionGame` runs an adversary against the lazily sampled random oracle `D →ₒ K`, then
queries the two inputs it names and wins when they are distinct with equal answers.
`collisionGame_le` is the birthday bound `(q + 2)² / (2 |K|)` for an adversary making at most
`q` queries, and `combiner_collision_le` instantiates it at the six-tuple combiner oracle
`combinerSpec`.
-/

open OracleComp OracleSpec ENNReal

namespace PqStealth
namespace KEM

section

variable {D K : Type} [DecidableEq D] [SampleableType K] [DecidableEq K]

/-- Random-oracle specification `D → K` for the collision game. -/
abbrev roSpec (D K : Type) := D →ₒ K

/-- An adversary that outputs a pair of inputs to collide on. -/
abbrev CollisionAdversary (D K : Type) := OracleComp (roSpec D K) (D × D)

/-- Collision game: run `A` against the lazy random oracle, then query its two outputs and
return `true` iff they are distinct inputs with equal answers. -/
noncomputable def CollisionGame (A : CollisionAdversary D K) : ProbComp Bool := do
  let ((x, y), cache) ← (simulateQ OracleSpec.randomOracle (spec := roSpec D K) A).run ∅
  let (kx, cache') ← (OracleSpec.randomOracle (spec := roSpec D K) x).run cache
  let (ky, _) ← (OracleSpec.randomOracle (spec := roSpec D K) y).run cache'
  pure (decide (x ≠ y ∧ kx = ky))

/-- The cache holds one answer at two distinct inputs. -/
def Clash (c : (roSpec D K).QueryCache) : Prop :=
  ∃ x y : D, x ≠ y ∧ ∃ k : K, c x = some k ∧ c y = some k

/-- Every cached input lies in the finite set `S`. -/
def CacheIn (S : Finset D) (c : (roSpec D K).QueryCache) : Prop :=
  ∀ t u, c t = some u → t ∈ S

omit [DecidableEq K] in
/-- One lazy random-oracle query records its own answer and keeps every earlier answer. -/
lemma randomOracle_mem_support (t : D) (c : (roSpec D K).QueryCache)
    {z : K × (roSpec D K).QueryCache}
    (hz : z ∈ support ((OracleSpec.randomOracle (spec := roSpec D K) t).run c)) :
    z.2 t = some z.1 ∧ ∀ t' v, c t' = some v → z.2 t' = some v := by
  cases hc : c t with
  | some v =>
    simp only [randomOracle.run_eq, hc, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hc, fun _ _ h => h⟩
  | none =>
    simp only [randomOracle.run_eq, hc, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hz
    obtain ⟨u, -, rfl⟩ := hz
    refine ⟨by simp only [QueryCache.cacheQuery_self], fun t' v h => ?_⟩
    have hne : t' ≠ t := fun e => by subst e; rw [hc] at h; cases h
    simp only [QueryCache.cacheQuery_of_ne _ _ hne]
    exact h

/-- Sum of the per-step collision probabilities of the lazy random oracle.
A fresh answer collides only with one of at most `s` recorded answers, so each query costs at
most `(s + j) / |K|`. -/
theorem prEvent_clash_run_le [Fintype K] {α : Type} (oa : OracleComp (roSpec D K) α) :
    ∀ (m s : ℕ) (c : (roSpec D K).QueryCache) (S : Finset D), IsTotalQueryBound oa m →
      CacheIn S c → S.card ≤ s → ¬ Clash c →
      Pr{let z ← (simulateQ OracleSpec.randomOracle oa).run c}[Clash z.2]
        ≤ ∑ j ∈ Finset.range m, ((s + j : ℕ) : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro m s c S _ _ _ hnc
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => ?_) bot_le
    change z ∈ support (pure (x, c) : ProbComp _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hnc h
  | query_bind t mx ih =>
    intro m s c S hm hS hcard hnc
    obtain ⟨_, hrest⟩ := isTotalQueryBound_query_bind_iff.mp hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hrest
    by_cases ht : ∃ v, c t = some v
    · obtain ⟨v, hv⟩ := ht
      have hrun : (simulateQ OracleSpec.randomOracle
            ((liftM (OracleSpec.query t) : OracleComp (roSpec D K) K) >>= mx)).run c
          = (simulateQ OracleSpec.randomOracle (mx v)).run c := by
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
          randomOracle.run_eq, hv, pure_bind]
      rw [hrun]
      refine (ih v m' s c S (hrest v) hS hcard hnc).trans ?_
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ m'))
    · simp only [not_exists] at ht
      have hnone : c t = none := Option.eq_none_iff_forall_ne_some.mpr ht
      have hrun : (simulateQ OracleSpec.randomOracle
            ((liftM (OracleSpec.query t) : OracleComp (roSpec D K) K) >>= mx)).run c
          = ($ᵗ K : ProbComp K) >>= fun u => (simulateQ OracleSpec.randomOracle (mx u)).run
              (c.cacheQuery t u) := by
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
          randomOracle.run_eq, hnone, bind_assoc, pure_bind]
      rw [hrun]
      set L : List K := S.toList.filterMap c with hL
      have hLlen : L.length ≤ s := by
        have h1 : L.length ≤ S.toList.length := List.length_filterMap_le _ _
        rw [Finset.length_toList] at h1
        omega
      have hnotin : ∀ a, a ∉ L → ¬ Clash (c.cacheQuery t a) := by
        intro a haL hcl
        obtain ⟨x, y, hxy, k, hx, hy⟩ := hcl
        by_cases hxt : x = t <;> by_cases hyt : y = t
        · exact hxy (hxt.trans hyt.symm)
        · rw [hxt, QueryCache.cacheQuery_self] at hx
          rw [QueryCache.cacheQuery_of_ne _ _ hyt] at hy
          obtain rfl := Option.some.inj hx
          exact haL (List.mem_filterMap.2 ⟨y, Finset.mem_toList.2 (hS y _ hy), hy⟩)
        · rw [hyt, QueryCache.cacheQuery_self] at hy
          rw [QueryCache.cacheQuery_of_ne _ _ hxt] at hx
          obtain rfl := Option.some.inj hy
          exact haL (List.mem_filterMap.2 ⟨x, Finset.mem_toList.2 (hS x _ hx), hx⟩)
        · rw [QueryCache.cacheQuery_of_ne _ _ hxt] at hx
          rw [QueryCache.cacheQuery_of_ne _ _ hyt] at hy
          exact hnc ⟨x, y, hxy, k, hx, hy⟩
      have hSins : ∀ a, CacheIn (insert t S) (c.cacheQuery t a) := by
        intro a t' v h
        by_cases ht' : t' = t
        · exact ht' ▸ Finset.mem_insert_self _ _
        · rw [QueryCache.cacheQuery_of_ne _ _ ht'] at h
          exact Finset.mem_insert_of_mem (hS t' v h)
      have hcard' : (insert t S).card ≤ s + 1 :=
        (Finset.card_insert_le t S).trans (Nat.add_le_add_right hcard 1)
      have hsum : ∑ j ∈ Finset.range m', ((s + 1 + j : ℕ) : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞)
          = ∑ j ∈ Finset.range m', ((s + (j + 1) : ℕ) : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞) :=
        Finset.sum_congr rfl fun j _ => by rw [show s + (j + 1) = s + 1 + j by omega]
      refine (prEvent_bind_le_prEvent_add_of_support ($ᵗ K : ProbComp K)
        (fun u => (simulateQ OracleSpec.randomOracle (mx u)).run (c.cacheQuery t u))
        (· ∈ L) (fun z => Clash z.2)
        (ε := ∑ j ∈ Finset.range m', ((s + 1 + j : ℕ) : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞))
        ?_).trans ?_
      · intro a _ ha
        exact ih a m' (s + 1) (c.cacheQuery t a) (insert t S) (hrest a) (hSins a) hcard'
          (hnotin a ha)
      · refine (add_le_add (SampleableType.prEvent_uniformSample_mem_le L) le_rfl).trans ?_
        rw [Finset.sum_range_succ', hsum]
        refine (add_le_add ?_ le_rfl).trans (le_of_eq (add_comm _ _))
        simp only [Nat.add_zero]
        exact ENNReal.div_le_div_right (by exact_mod_cast hLlen) _

/-- Full experiment: run the adversary, then query the lazy oracle at both of its output points. -/
noncomputable def fullAdv (A : CollisionAdversary D K) : OracleComp (roSpec D K) (D × D × K × K) :=
  A >>= fun p => (query (spec := roSpec D K) p.1 : OracleComp (roSpec D K) K) >>= fun kx =>
    (query (spec := roSpec D K) p.2 : OracleComp (roSpec D K) K) >>= fun ky =>
      pure (p.1, p.2, kx, ky)

omit [DecidableEq D] [SampleableType K] [DecidableEq K] in
/-- The full experiment makes `q + 2` queries when the adversary makes `q`. -/
lemma fullAdv_bound (A : CollisionAdversary D K) (q : ℕ) (hA : IsTotalQueryBound A q) :
    IsTotalQueryBound (fullAdv A) (q + 2) := by
  have hq : ∀ t : D, IsTotalQueryBound (query (spec := roSpec D K) t : OracleComp (roSpec D K) K) 1 := by
    intro t
    rw [← bind_pure (query (spec := roSpec D K) t : OracleComp (roSpec D K) K)]
    exact isTotalQueryBound_query_bind_iff.2 ⟨Nat.one_pos, fun u => isTotalQueryBound_zero_iff.2 ⟨u, rfl⟩⟩
  have hin : ∀ p : D × D, IsTotalQueryBound
      ((query (spec := roSpec D K) p.1 : OracleComp (roSpec D K) K) >>= fun kx =>
        (query (spec := roSpec D K) p.2 : OracleComp (roSpec D K) K) >>= fun ky =>
          pure (p.1, p.2, kx, ky)) 2 := fun p =>
    (isTotalQueryBound_bind (hq p.1) fun kx =>
      isTotalQueryBound_bind (hq p.2) fun ky => isTotalQueryBound_zero_iff.2 ⟨_, rfl⟩).mono (by omega)
  exact isTotalQueryBound_bind hA hin

omit [DecidableEq K] in
/-- A single query run under the lazy oracle is the lazy oracle's own run. -/
lemma simulateQ_query_run (t : D) (c : (roSpec D K).QueryCache) :
    (simulateQ OracleSpec.randomOracle (query (spec := roSpec D K) t)).run c =
      (OracleSpec.randomOracle (spec := roSpec D K) t).run c := by
  rw [show query (spec := roSpec D K) t =
      (liftM (OracleSpec.query (spec := roSpec D K) t) : OracleComp (roSpec D K) K) from rfl,
    simulateQ_spec_query]

omit [DecidableEq K] in
/-- The final cache of the full experiment holds both output points with their answers. -/
lemma fullAdv_support_cache (A : CollisionAdversary D K)
    (z : (D × D × K × K) × (roSpec D K).QueryCache)
    (hz : z ∈ support ((simulateQ OracleSpec.randomOracle (fullAdv A)).run ∅)) :
    z.2 z.1.1 = some z.1.2.2.1 ∧ z.2 z.1.2.1 = some z.1.2.2.2 := by
  unfold fullAdv at hz
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, Prod.exists,
    simulateQ_query_run] at hz
  obtain ⟨a, b, c1, -, a1, c2, h1, a2, c3, h2, rfl⟩ := hz
  obtain ⟨hx1, hp1⟩ := randomOracle_mem_support a c1 h1
  obtain ⟨hy1, hp2⟩ := randomOracle_mem_support b c2 h2
  exact ⟨hp2 a a1 hx1, hy1⟩

/-- The collision game equals the final-cache test of the full experiment. -/
lemma collisionGame_eq (A : CollisionAdversary D K) :
    CollisionGame A = (fun z => decide (z.1.1 ≠ z.1.2.1 ∧ z.1.2.2.1 = z.1.2.2.2)) <$>
      (simulateQ OracleSpec.randomOracle (fullAdv A)).run ∅ := by
  unfold CollisionGame fullAdv
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    simulateQ_query_run, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]

omit [DecidableEq D] [SampleableType K] [DecidableEq K] in
/-- The empty query cache answers no point. -/
lemma empty_cache_apply (t : D) : (∅ : (roSpec D K).QueryCache) t = none := rfl

omit [SampleableType K] [DecidableEq K] in
/-- The gap sum for `s = 0` and `m = q + 2` queries is at most `(q + 2)^2 / (2 |K|)`. -/
lemma sum_gap_le [Fintype K] (m : ℕ) :
    ∑ j ∈ Finset.range m, ((0 + j : ℕ) : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞)
      ≤ (m : ℝ≥0∞) ^ 2 / (2 * (Fintype.card K : ℝ≥0∞)) := by
  have hn : (∑ j ∈ Finset.range m, (0 + j)) * 2 ≤ m ^ 2 := by
    simp only [Nat.zero_add]
    rw [Finset.sum_range_id_mul_two, sq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2 : ((∑ j ∈ Finset.range m, (0 + j) : ℕ) : ℝ≥0∞) * 2 ≤ (m : ℝ≥0∞) ^ 2 := by
    exact_mod_cast hn
  have hS : ((∑ j ∈ Finset.range m, (0 + j) : ℕ) : ℝ≥0∞) ≤ (m : ℝ≥0∞) ^ 2 / 2 :=
    (ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).2 h2
  have hsum : ∑ j ∈ Finset.range m, ((0 + j : ℕ) : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞) =
      ((∑ j ∈ Finset.range m, (0 + j) : ℕ) : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞) := by
    rw [Nat.cast_sum]
    simp only [div_eq_mul_inv]
    rw [Finset.sum_mul]
  rw [hsum]
  calc ((∑ j ∈ Finset.range m, (0 + j) : ℕ) : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞)
      ≤ ((m : ℝ≥0∞) ^ 2 / 2) / (Fintype.card K : ℝ≥0∞) := ENNReal.div_le_div_right hS _
    _ = (m : ℝ≥0∞) ^ 2 / (2 * (Fintype.card K : ℝ≥0∞)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      ring

/-- Birthday bound for the lazy random oracle: a collision-finding adversary that makes at
most `q` queries succeeds with probability at most `(q + 2)^2 / (2 |K|)`. -/
theorem collisionGame_le [Fintype K] (A : CollisionAdversary D K) (q : ℕ)
    (hA : IsTotalQueryBound A q) :
    Pr{let b ← CollisionGame A}[b = true] ≤ ((q + 2 : ℕ) : ℝ≥0∞) ^ 2 / (2 * (Fintype.card K : ℝ≥0∞)) := by
  rw [collisionGame_eq, prEvent_map]
  refine (prEvent_mono_of_support _ _ (fun z => Clash z.2) ?_).trans ?_
  · intro z hz hp
    simp only [decide_eq_true_eq] at hp
    obtain ⟨h1, h2⟩ := fullAdv_support_cache A z hz
    obtain ⟨hxy, hk⟩ := hp
    exact ⟨z.1.1, z.1.2.1, hxy, z.1.2.2.1, h1, by rw [hk]; exact h2⟩
  · have hCache : CacheIn (∅ : Finset D) (∅ : (roSpec D K).QueryCache) :=
      fun t u h => absurd (by rw [empty_cache_apply] at h; exact h) (by intro e; cases e)
    have hnc : ¬ Clash (∅ : (roSpec D K).QueryCache) := by
      rintro ⟨x, y, -, k, h, -⟩
      rw [empty_cache_apply] at h
      cases h
    have hcard : (∅ : Finset D).card ≤ 0 := by simp only [Finset.card_empty, le_refl]
    exact (prEvent_clash_run_le (fullAdv A) (q + 2) 0 ∅ ∅ (fullAdv_bound A q hA) hCache hcard hnc).trans
      (sum_gap_le (q + 2))

end

section combiner
variable {PK₁ PK₂ C₁ C₂ K₁ K₂ K : Type} [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁]
  [DecidableEq C₂] [DecidableEq K₁] [DecidableEq K₂] [SampleableType K] [DecidableEq K] [Fintype K]

/-- **Strong collision-freeness of the combiner, as a game bound.** An adversary making at
most `q` queries to the lazy random-oracle combiner finds two distinct six-tuples with equal
answers with probability at most `(q + 2)² / (2 |K|)`. -/
theorem combiner_collision_le
    (A : OracleComp (combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K)
      ((PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂) × (PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂)))
    (q : ℕ) (hA : IsTotalQueryBound A q) :
    Pr{let b ← CollisionGame (D := PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂) (K := K) A}[b = true] ≤
      ((q + 2 : ℕ) : ℝ≥0∞) ^ 2 / (2 * (Fintype.card K : ℝ≥0∞)) :=
  collisionGame_le A q hA
end combiner
end KEM
end PqStealth
