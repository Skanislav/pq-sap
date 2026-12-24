import PqStealth.Hybrid.HybridKEM.SumBound
import PqStealth.KEM.KEMAnonymity.Basic

/-!
# A free-riding first leg

A KEM whose ciphertext marginal ignores the recipient has zero anonymity advantage (`anonAdvantage_eq_zero_of_freeRider`); with such a first leg the sum bound collapses to the second leg's reduction (`anonAdvantage_parallel_le_of_freeRider₁`). Also `anonAdvantage_parallel_le_sum_uncond`, the sum bound with both branch relations discharged.

## Main statements

* `PqStealth.KEM.anonAdvantage_parallel_le_of_freeRider₁`: the sum bound
  `anonAdvantage_parallel_le_sum` with its leg-1 term zero
* `PqStealth.KEM.anonAdvantage_parallel_le_sum_uncond`: the hybrid's ANO-CPA advantage is at most
  the sum of the two reductions' ANO-CPA advantages
* `PqStealth.KEM.anonAdvantage_eq_zero_of_freeRider`: if a KEM's ciphertext marginal ignores the
  recipient key, its anonymity advantage is exactly zero
-/

open OracleComp OracleSpec

namespace PqStealth

namespace KEM

variable {PK₁ SK₁ C₁ K₁ PK₂ SK₂ C₂ K₂ K : Type}

set_option maxHeartbeats 2400000 in
/-- **A free-riding leg contributes nothing to anonymity.** If a KEM's ciphertext
marginal does not depend on the recipient's public key, its anonymity advantage
is exactly zero: the two branches of the anonymity game are the same measure.

For the classical leg of a parallel hybrid this is Bao--Pan Lemma 4's payoff —
the leg's reduction term vanishes, so the hybrid's ANO-CPA advantage is bounded
by that of the reduction `redAdv₂` against the PQ leg
(`anonAdvantage_parallel_le_of_freeRider₁`), up to that reduction's cost; it is
equal to the PQ leg's anonymity only as a supremum over adversaries.
Note the proof pins the measurable structure on the ciphertext to `⊤` and uses
the free-rider hypothesis at that instance, which is why `CiphertextFreeRider`
quantifies its instance *inside*. -/
theorem anonAdvantage_eq_zero_of_freeRider {PK SK C K : Type} (kem : KEM PK SK C K)
    (adv : StealthScheme.UnlinkAdv PK C)
    (h : ∀ [MeasurableSpace C] (pk pk' : PK),
      𝒟[Prod.fst <$> kem.encaps pk] = 𝒟[Prod.fst <$> kem.encaps pk']) :
    anonAdvantage kem adv = 0 := by
  let : MeasurableSpace C := ⊤
  rw [anonAdvantage_eq_branchDistAdvantage]
  have hbr : ∀ (pk0 pk1 : PK),
      𝒟[kem.encaps pk1 >>= fun ck => adv pk0 pk1 ck.1]
        = 𝒟[kem.encaps pk0 >>= fun ck => adv pk0 pk1 ck.1] := by
    intro pk0 pk1
    have e : ∀ (p : PK),
        𝒟[(Prod.fst <$> kem.encaps p) >>= (fun c => adv pk0 pk1 c)]
          = 𝒟[kem.encaps p >>= fun ck => adv pk0 pk1 ck.1] := fun p => by
      rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_def, pure_bind]
    rw [← e pk1, ← e pk0]
    exact evalDist_bind_congr_left_of_forall (h pk1 pk0) (fun c => adv pk0 pk1 c)
  have hmeq : 𝒟[kem.anonSetup >>= kem.anonBranch adv true]
      = 𝒟[kem.anonSetup >>= kem.anonBranch adv false] := by
    refine evalDist_bind_congr' (β := Bool) kem.anonSetup ?_
    intro ⟨pk0, pk1⟩
    simp only [KEM.anonBranch, Bool.false_eq_true, ite_false, ite_true]
    exact hbr pk0 pk1
  unfold PFunctor.FreeM.boolDistAdvantage
  rw [hmeq, MeasureTheory.Measure.boolDist_self]
  simp only [ENNReal.toReal_zero]

/-! ## Collapsing a free-riding first leg

With leg 1 a ciphertext free rider, the three-hybrid sum bound collapses to the
leg-2 term. `h₁` of `anonAdvantage_parallel_le_sum` holds with both sides zero:
the reduction's advantage by `anonAdvantage_eq_zero_of_freeRider`, and
`dist(H₁, H₀)` because H₀ and H₁ differ only in leg 1's recipient
(`hybridBranch_freeRider₁`). `h₂` is the pair of branch relations
`b2_branch_true` / `b2_branch_false`.
-/

set_option maxHeartbeats 2400000 in
/-- **Reduction B₂'s false branch** matches the hybrid H₁ measure
(`hybridBranch … true false`): leg 1 encapsulates to recipient 1 (`redAdv₂`'s
second leg-1 keygen) and leg 2 to recipient 0. Same six independent draws as
`b2_branch_true`, with the leg-2 encapsulation keyed by the first leg-2 keygen;
the proof is that one's peel-and-slide sequence with `enc₂(X₀)` in place of
`enc₂(X₁)`. -/
theorem b2_branch_false
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂)) :
    𝒟[kem₂.anonSetup >>= kem₂.anonBranch (redAdv₂ kem₁ adv) false]
      = 𝒟[hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true false] := by
  simp only [Bool.false_eq_true, ite_false, ite_true, KEM.anonSetup, KEM.anonBranch, redAdv₂,
    hybridBranch, parallel, bind_assoc, pure_bind]
  -- LHS: kg₂(X₀); kg₂(X₁); enc₂(X₀); kg₁(a₀); kg₁(b₀); enc₁(b₀); adv
  -- RHS: kg₁(a₀); kg₂(X₀); kg₁(b₀); kg₂(X₁); enc₁(b₀); enc₂(X₀); adv
  rw [evalDist_bind_bind_swap kem₁.keygen kem₂.keygen
    (fun a₀ X₀ => kem₁.keygen >>= fun b₀ => kem₂.keygen >>= fun X₁ =>
      kem₁.encaps b₀.1 >>= fun ck₁ => kem₂.encaps X₀.1 >>= fun ck₂ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))]
  -- peel the shared kg₂(X₀)
  refine evalDist_bind_congr' (mx := kem₂.keygen)
    (f := fun X₀ => kem₂.keygen >>= fun X₁ => kem₂.encaps X₀.1 >>= fun ck₂ =>
      kem₁.keygen >>= fun a₀ => kem₁.keygen >>= fun b₀ => kem₁.encaps b₀.1 >>= fun ck₁ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))
    (g := fun X₀ => kem₁.keygen >>= fun a₀ => kem₁.keygen >>= fun b₀ =>
      kem₂.keygen >>= fun X₁ => kem₁.encaps b₀.1 >>= fun ck₁ => kem₂.encaps X₀.1 >>= fun ck₂ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1)) ?_
  intro X₀
  -- move kg₁(a₀) past the (kg₂(X₁), enc₂(X₀)) block on the LHS
  rw [keygen_commute_encaps_block (mx := kem₂.keygen) (my := fun _ => kem₂.encaps X₀.1)
    (kz := kem₁.keygen)
    (f := fun a₀ X₁ ck₂ => kem₁.keygen >>= fun b₀ => kem₁.encaps b₀.1 >>= fun ck₁ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))]
  -- peel the shared kg₁(a₀)
  refine evalDist_bind_congr' (mx := kem₁.keygen)
    (f := fun a₀ => kem₂.keygen >>= fun X₁ => kem₂.encaps X₀.1 >>= fun ck₂ =>
      kem₁.keygen >>= fun b₀ => kem₁.encaps b₀.1 >>= fun ck₁ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))
    (g := fun a₀ => kem₁.keygen >>= fun b₀ => kem₂.keygen >>= fun X₁ =>
      kem₁.encaps b₀.1 >>= fun ck₁ => kem₂.encaps X₀.1 >>= fun ck₂ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1)) ?_
  intro a₀
  -- move kg₁(b₀) past the (kg₂(X₁), enc₂(X₀)) block on the LHS
  rw [keygen_commute_encaps_block (mx := kem₂.keygen) (my := fun _ => kem₂.encaps X₀.1)
    (kz := kem₁.keygen)
    (f := fun b₀ X₁ ck₂ => kem₁.encaps b₀.1 >>= fun ck₁ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))]
  -- peel the shared kg₁(b₀)
  refine evalDist_bind_congr' (mx := kem₁.keygen)
    (f := fun b₀ => kem₂.keygen >>= fun X₁ => kem₂.encaps X₀.1 >>= fun ck₂ =>
      kem₁.encaps b₀.1 >>= fun ck₁ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))
    (g := fun b₀ => kem₂.keygen >>= fun X₁ => kem₁.encaps b₀.1 >>= fun ck₁ =>
      kem₂.encaps X₀.1 >>= fun ck₂ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1)) ?_
  intro b₀
  -- peel the shared kg₂(X₁)
  refine evalDist_bind_congr' (mx := kem₂.keygen)
    (f := fun X₁ => kem₂.encaps X₀.1 >>= fun ck₂ => kem₁.encaps b₀.1 >>= fun ck₁ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))
    (g := fun X₁ => kem₁.encaps b₀.1 >>= fun ck₁ => kem₂.encaps X₀.1 >>= fun ck₂ =>
      adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1)) ?_
  intro X₁
  -- swap enc₂(X₀)/enc₁(b₀)
  rw [evalDist_bind_bind_swap (kem₂.encaps X₀.1) (kem₁.encaps b₀.1)
    (fun ck₂ ck₁ => adv (a₀.1, X₀.1) (b₀.1, X₁.1) (ck₁.1, ck₂.1))]

/-- The right-hand side of `b2_branch_true` is the hybrid H₂
(`hybridBranch … true true`) as a computation: unfolding `parallel.encaps`
and dropping its `pure` leaves exactly the two direct encapsulations. -/
theorem hybridBranch_true_true_eq
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂)) :
    ((parallel kem₁ kem₂ pub₁ pub₂ combine).anonSetup >>= fun a =>
        (parallel kem₁ kem₂ pub₁ pub₂ combine).encaps a.2 >>= fun ck =>
        adv a.1 a.2 ck.1)
      = hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true true := by
  simp only [hybridBranch, parallel, ite_true, bind_assoc, pure_bind]

/-- The right-hand side of `b1_branch_true` is the hybrid H₁
(`hybridBranch … true false`): leg 1 to recipient 1, leg 2 to recipient 0. -/
theorem hybridBranch_true_false_eq
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂)) :
    ((parallel kem₁ kem₂ pub₁ pub₂ combine).anonSetup >>= fun a => do
        let ck₁ ← kem₁.encaps a.2.1
        let ck₂ ← kem₂.encaps a.1.2
        adv a.1 a.2 (ck₁.1, ck₂.1))
      = hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true false := by
  simp only [hybridBranch, Bool.false_eq_true, ite_true, ite_false]

/-- The right-hand side of `b1_branch_false` is the hybrid H₀
(`hybridBranch … false false`): both legs to recipient 0. -/
theorem hybridBranch_false_false_eq
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂)) :
    ((parallel kem₁ kem₂ pub₁ pub₂ combine).anonSetup >>= fun a =>
        (parallel kem₁ kem₂ pub₁ pub₂ combine).encaps a.1 >>= fun ck =>
        adv a.1 a.2 ck.1)
      = hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv false false := by
  simp only [hybridBranch, parallel, Bool.false_eq_true, ite_false, bind_assoc, pure_bind]

/-- **`h₁` of `anonAdvantage_parallel_le_sum` is a theorem.** Combining
`b1_branch_true` (the `true` branch is H₁) and `b1_branch_false` (the `false`
branch is H₀) with `anonAdvantage_eq_branchDistAdvantage` identifies the
reduction's advantage with the H₁/H₀ distributional distance, discharging the
hypothesis with no further assumption on the component KEMs. -/
theorem h₁_of_branch_relations
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂)) :
    anonAdvantage kem₁ (redAdv₁ kem₂ adv)
      = (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true false).boolDistAdvantage
          (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv false false) := by
  rw [anonAdvantage_eq_branchDistAdvantage]
  unfold PFunctor.FreeM.boolDistAdvantage
  rw [b1_branch_true kem₁ kem₂ pub₁ pub₂ combine adv,
    b1_branch_false kem₁ kem₂ pub₁ pub₂ combine adv,
    hybridBranch_true_false_eq kem₁ kem₂ pub₁ pub₂ combine adv,
    hybridBranch_false_false_eq kem₁ kem₂ pub₁ pub₂ combine adv]

/-- **Leg 1's recipient is invisible in the hybrid.** If leg 1's ciphertext
marginal does not depend on the public key, the mixed hybrid's measure does not
depend on which recipient leg 1 encapsulates to. Only `ck₁.1` reaches the
adversary, so the leg-1 draw factors through `Prod.fst <$> kem₁.encaps _`, where
the free-rider hypothesis applies under the bind. -/
theorem hybridBranch_freeRider₁
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂))
    (h : ∀ [MeasurableSpace C₁] (pk pk' : PK₁),
      𝒟[Prod.fst <$> kem₁.encaps pk] = 𝒟[Prod.fst <$> kem₁.encaps pk'])
    (b₁ b₁' b₂ : Bool) :
    𝒟[hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv b₁ b₂]
      = 𝒟[hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv b₁' b₂] := by
  let : MeasurableSpace C₁ := ⊤
  unfold hybridBranch
  refine evalDist_bind_congr' (mx := (parallel kem₁ kem₂ pub₁ pub₂ combine).anonSetup)
    (f := fun a => kem₁.encaps (if b₁ then a.2.1 else a.1.1) >>= fun ck₁ =>
      kem₂.encaps (if b₂ then a.2.2 else a.1.2) >>= fun ck₂ => adv a.1 a.2 (ck₁.1, ck₂.1))
    (g := fun a => kem₁.encaps (if b₁' then a.2.1 else a.1.1) >>= fun ck₁ =>
      kem₂.encaps (if b₂ then a.2.2 else a.1.2) >>= fun ck₂ => adv a.1 a.2 (ck₁.1, ck₂.1)) ?_
  intro a
  have e : ∀ p : PK₁,
      𝒟[(Prod.fst <$> kem₁.encaps p) >>= fun c₁ =>
          kem₂.encaps (if b₂ then a.2.2 else a.1.2) >>= fun ck₂ => adv a.1 a.2 (c₁, ck₂.1)]
        = 𝒟[kem₁.encaps p >>= fun ck₁ =>
          kem₂.encaps (if b₂ then a.2.2 else a.1.2) >>= fun ck₂ =>
            adv a.1 a.2 (ck₁.1, ck₂.1)] := fun p => by
    rw [map_eq_bind_pure_comp, bind_assoc]
    simp only [Function.comp_def, pure_bind]
  rw [← e, ← e]
  exact evalDist_bind_congr_left_of_forall (h _ _) _

/-- **A parallel hybrid with a free-riding first leg is bounded by its second
leg's reduction.** The sum bound `anonAdvantage_parallel_le_sum` with its leg-1
term zero: the hybrid's ANO-CPA advantage against `adv` is at most that of
`redAdv₂ kem₁ adv` against `kem₂` alone.

This is the ciphertext-level (CPA, no decapsulation oracle) form of Bao–Pan
Lemma 4's collapse, and an upper bound rather than an equality: `redAdv₂ kem₁ adv`
is a different adversary from `adv`, costlier by two leg-1 keygens and one
leg-1 encapsulation. With `anonAdvantage_parallel_eq₂` it gives equality with
leg 2's anonymity only as a supremum over adversaries. No projection of the
hybrid adversary onto a leg is used: `redAdv₂` *simulates* leg 1 (sampling both
of its keypairs and encapsulating to recipient 1), so the bound holds for
adversaries that correlate their verdict across legs. -/
theorem anonAdvantage_parallel_le_of_freeRider₁
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂))
    (h : ∀ [MeasurableSpace C₁] (pk pk' : PK₁),
      𝒟[Prod.fst <$> kem₁.encaps pk] = 𝒟[Prod.fst <$> kem₁.encaps pk']) :
    anonAdvantage (parallel kem₁ kem₂ pub₁ pub₂ combine) adv
      ≤ anonAdvantage kem₂ (redAdv₂ kem₁ adv) := by
  have h0 : anonAdvantage kem₁ (redAdv₁ kem₂ adv) = 0 :=
    anonAdvantage_eq_zero_of_freeRider kem₁ (redAdv₁ kem₂ adv) h
  have h₁ : anonAdvantage kem₁ (redAdv₁ kem₂ adv)
      = (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true false).boolDistAdvantage
          (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv false false) := by
    rw [h0]
    unfold PFunctor.FreeM.boolDistAdvantage
    rw [hybridBranch_freeRider₁ kem₁ kem₂ pub₁ pub₂ combine adv h true false false,
      MeasureTheory.Measure.boolDist_self, ENNReal.toReal_zero]
  have h₂ : anonAdvantage kem₂ (redAdv₂ kem₁ adv)
      = (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true true).boolDistAdvantage
          (hybridBranch kem₁ kem₂ pub₁ pub₂ combine adv true false) := by
    rw [anonAdvantage_eq_branchDistAdvantage]
    unfold PFunctor.FreeM.boolDistAdvantage
    rw [b2_branch_true kem₁ kem₂ pub₁ pub₂ combine adv,
      b2_branch_false kem₁ kem₂ pub₁ pub₂ combine adv,
      hybridBranch_true_true_eq kem₁ kem₂ pub₁ pub₂ combine adv]
  have hsum := anonAdvantage_parallel_le_sum kem₁ kem₂ pub₁ pub₂ combine adv h₁ h₂
  rwa [h0, zero_add] at hsum

set_option maxHeartbeats 2400000 in
/-- **The sum bound with both branch relations discharged.** Both hypotheses of
`anonAdvantage_parallel_le_sum` are now proved, so the hybrid's ANO-CPA
advantage against `adv` is at most the sum of the ANO-CPA advantages of the two
reductions `redAdv₁ kem₂ adv` and `redAdv₂ kem₁ adv` against the legs. -/
theorem anonAdvantage_parallel_le_sum_uncond
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pub₁ : SK₁ → PK₁) (pub₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (adv : StealthScheme.UnlinkAdv (PK₁ × PK₂) (C₁ × C₂)) :
    anonAdvantage (parallel kem₁ kem₂ pub₁ pub₂ combine) adv
      ≤ anonAdvantage kem₁ (redAdv₁ kem₂ adv) + anonAdvantage kem₂ (redAdv₂ kem₁ adv) := by
  refine anonAdvantage_parallel_le_sum kem₁ kem₂ pub₁ pub₂ combine adv ?_ ?_
  · exact h₁_of_branch_relations kem₁ kem₂ pub₁ pub₂ combine adv
  · rw [anonAdvantage_eq_branchDistAdvantage]
    unfold PFunctor.FreeM.boolDistAdvantage
    rw [b2_branch_true kem₁ kem₂ pub₁ pub₂ combine adv,
      b2_branch_false kem₁ kem₂ pub₁ pub₂ combine adv,
      hybridBranch_true_true_eq kem₁ kem₂ pub₁ pub₂ combine adv]

end KEM

end PqStealth
