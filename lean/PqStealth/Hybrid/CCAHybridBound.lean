import PqStealth.Hybrid.CCAHybridReal
import PqStealth.Hybrid.HybridKEM.FreeRiderCondition
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBadCoupling
import VCVio.OracleComp.SimSemantics.StateT.PreservesInv

/-!
# CCA anonymity of the random-oracle hybrid

This module bounds the key-revealing ANO-CCA advantage of the parallel hybrid with a lazily
sampled random-oracle combiner (`hybridRO`) on the simulator-form games of `CCAHybridSim`.
"Key-revealing" is VCVio's notion: after the challenge the adversary receives the challenge
ciphertext and the real hybrid shared secret; no secret key and no leg key is revealed.

* **Hop 1** (`boolDist_gameReal_gameFresh_le`): `gameReal` and `gameFresh` agree until the bad
  event `HybRun.bad`, by an until-bad coupling of the two simulators.
* **Hop 2** (`gameFresh_eqd_gameSim`): `gameFresh` has the law of `gameSim`, the world of the
  reductions, in which the leg-1 challenge ciphertext is drawn under the slot-0 key
  (`CiphertextFreeRider`).
* **Step 3** (`anoGame_reductionB`): the win bit of `gameSim` is the ciphertext-only leg-2
  ANO-CCA game of the named reduction `reductionB`.
* **Bad events**: `keyEq` is `keyCollisionProb`; `preHit` is at most `qDpre · γ`; `decFail` is
  at most `δ₂`; `hitKey` is at most the leg-2 IND-CCA advantage of `reductionC` plus
  `(qPre + qPost) / |K₂|`; `hitOther` is the unintended-key advantage of `reductionD`.

## Main definitions

* `PqStealth.KEM.reductionB`: a ciphertext-only ANO-CCA adversary against leg 2
* `PqStealth.KEM.reductionD`: an unintended-key adversary against leg 2
* `PqStealth.KEM.reductionC`: an IND-CCA adversary against leg 2

## Main statements

* `PqStealth.KEM.hybrid_ANO_CCA_Advantage_le`: the key-revealing ANO-CCA advantage bound for the
  parallel hybrid with a lazily sampled random-oracle combiner
-/

open OracleComp OracleSpec MeasureTheory ENNReal
open OracleComp.ProgramLogic.Relational

namespace PqStealth
namespace KEM

variable {PK₁ SK₁ C₁ K₁ PK₂ SK₂ C₂ K₂ K : Type}
variable [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [SampleableType K]

/-! ### One step of the simulator, unfolded -/

/-- One combiner query on the simulator state: a cached answer, or a fresh uniform one stored at
the queried point. -/
theorem roQuery_run_eq (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (roQuery (S := unifSpec) (K := K) x).run s =
      match s.comb x with
      | some u => pure (u, s)
      | none => ($ᵗ K : ProbComp K) >>= fun u =>
          pure (u, { s with comb := s.comb.cacheQuery x u }) := by
  rw [roQuery_run]
  simp only [liftM, monadLift_self]
  rw [randomOracle.run_eq]
  cases h : s.comb x with
  | some u => simp only [map_pure]
  | none => simp only [map_bind, map_pure]

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₂] [DecidableEq K₁] [DecidableEq K₂] in
/-- One fresh-world challenge lookup: a stored answer, or a fresh uniform one stored at `i`. -/
theorem chalQuery_run_eq (i : Bool × C₁) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (chalQuery (S := unifSpec) (K := K) i).run s =
      match s.chal i with
      | some k => pure (k, s)
      | none => ($ᵗ K : ProbComp K) >>= fun k =>
          pure (k, { s with chal := Function.update s.chal i (some k) }) := by
  unfold chalQuery
  cases h : s.chal i with
  | some k => simp only [StateT.run_bind, StateT.run_get, pure_bind, h, StateT.run_pure]
  | none =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind, h, StateT.run_lift, StateT.run_set,
      StateT.run_pure, bind_assoc, monadLift_self]

/-- A direct combiner query records its leg-2 pair, then queries the table. -/
theorem directRO_run_eq (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (directRO (S := unifSpec) (K := K) x).run s =
      (roQuery (S := unifSpec) (K := K) x).run
        { s with dq := (x.2.2.2.1, x.2.2.2.2.2) :: s.dq } := by
  simp only [directRO, StateT.run_bind, StateT.run_modify, pure_bind]

/-- A uniform-sampling query leaves the simulator state unchanged. -/
theorem simImpl_unif_run (cfg : SimCfg unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂) (n : ℕ)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    ((simImpl (K := K) (spec₂ := unifSpec) cfg) (Sum.inl (Sum.inl n))).run s =
      (liftM (query (spec := unifSpec) n : ProbComp _) : ProbComp _) >>= fun u => pure (u, s) := by
  simp only [simImpl, QueryImpl.add_apply_inl, StateT.run_lift, monadLift_self]
  rfl

/-- A direct combiner query of the adversary is `directRO`. -/
theorem simImpl_direct_run (cfg : SimCfg unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂)
    (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    ((simImpl (K := K) (spec₂ := unifSpec) cfg) (Sum.inl (Sum.inr x))).run s =
      (directRO (S := unifSpec) (K := K) x).run s := by
  simp only [simImpl, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]

/-- A decapsulation query of the adversary is `decapsQ`. -/
theorem simImpl_decaps_run (cfg : SimCfg unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂) (β : Bool)
    (c : C₁ × C₂) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    ((simImpl (K := K) (spec₂ := unifSpec) cfg) (Sum.inr (β, c))).run s =
      (decapsQ (K := K) cfg β c).run s := by
  simp only [simImpl, QueryImpl.add_apply_inr]

section decaps

variable (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) (p₁ : SK₁ → PK₁)
  (p₂ : SK₂ → PK₂) (d₁ : SK₁ → C₁ → Option K₁) (d₂ : SK₂ → C₂ → K₂)
  (keys₁ : Bool → PK₁ × SK₁) (keys₂ : Bool → PK₂ × SK₂)

/-- After the challenge, a decapsulation query on the challenge itself is refused. -/
theorem decapsQ_run_chall (cs : C₁ × C₂) (fr : Bool) (β : Bool)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (decapsQ (K := K) (realCfg kem₁ kem₂ p₁ p₂ keys₁ keys₂ (some cs) fr) β cs).run s =
      pure (none, s) := by
  simp only [decapsQ, realCfg, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
    StateT.run_pure]

/-- In the fresh world, a decapsulation query on the challenge's leg-2 ciphertext with another
leg-1 ciphertext is answered from the fresh table, after the leg-1 check. -/
theorem decapsQ_run_fresh_hit (hd₁ : DecapsFn kem₁ d₁) (cs c : C₁ × C₂) (hc : c ≠ cs)
    (h2 : c.2 = cs.2) (β : Bool) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (decapsQ (K := K) (realCfg kem₁ kem₂ p₁ p₂ keys₁ keys₂ (some cs) true) β c).run s =
      match d₁ (keys₁ β).2 c.1 with
      | none => pure (none, s)
      | some _ => (fun q => (some q.1, q.2)) <$> (chalQuery (S := unifSpec) (K := K) (β, c.1)).run s := by
  have hc' : ¬ cs = c := fun h => hc h.symm
  have hd₁' : ∀ sk c, kem₁.decaps sk c = pure (d₁ sk c) := hd₁
  simp only [decapsQ, realCfg, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, pure_bind,
    Option.some.injEq, hc', Option.map_some, h2, and_self, StateT.run_bind, StateT.run_lift,
    hd₁', pure_bind]
  cases d₁ (keys₁ β).2 c.1 with
  | none => simp only [StateT.run_pure]
  | some k => simp only [StateT.run_map]

/-- Off the fresh branch, a decapsulation query decapsulates both legs and queries the table. -/
theorem decapsQ_run_else (hd₁ : DecapsFn kem₁ d₁) (hd₂ : DecapsFn kem₂ (fun sk c => some (d₂ sk c)))
    (cs c : C₁ × C₂) (fr : Bool) (hc : c ≠ cs) (hn : ¬ (fr = true ∧ c.2 = cs.2)) (β : Bool)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (decapsQ (K := K) (realCfg kem₁ kem₂ p₁ p₂ keys₁ keys₂ (some cs) fr) β c).run s =
      match d₁ (keys₁ β).2 c.1 with
      | none => pure (none, s)
      | some k₁ => (fun q => (some q.1, q.2)) <$> (roQuery (S := unifSpec) (K := K)
          (p₁ (keys₁ β).2, p₂ (keys₂ β).2, c.1, c.2, k₁, d₂ (keys₂ β).2 c.2)).run s := by
  have hc' : ¬ cs = c := fun h => hc h.symm
  have hd₁' : ∀ sk c, kem₁.decaps sk c = pure (d₁ sk c) := hd₁
  have hn' : ¬ (fr = true ∧ cs.2 = c.2) := fun h => hn ⟨h.1, h.2.symm⟩
  have hd₂' : ∀ sk c, kem₂.decaps sk c = pure (some (d₂ sk c)) := hd₂
  simp only [decapsQ, realCfg, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, pure_bind,
    Option.some.injEq, hc', Option.map_some, hn', StateT.run_bind, StateT.run_lift, hd₁', hd₂', pure_bind]
  cases d₁ (keys₁ β).2 c.1 with
  | none => simp only [StateT.run_pure]
  | some k => simp only [StateT.run_map]

end decaps

/-! ### Support facts -/

/-- A combiner query changes only the table. -/
theorem roQuery_support (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    ∀ z ∈ support ((roQuery (S := unifSpec) (K := K) x).run s),
      z.2.dq = s.dq ∧ z.2.dpre = s.dpre ∧ z.2.chal = s.chal := by
  intro z hz
  rw [roQuery_run_eq] at hz
  cases h : s.comb x with
  | some u =>
    simp only [h, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, rfl, rfl⟩
  | none =>
    simp only [h, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, _, rfl⟩ := hz
    exact ⟨rfl, rfl, rfl⟩

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₂] [DecidableEq K₁] [DecidableEq K₂] in
/-- A fresh-world challenge lookup changes only the fresh table. -/
theorem chalQuery_support (i : Bool × C₁) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    ∀ z ∈ support ((chalQuery (S := unifSpec) (K := K) i).run s),
      z.2.dq = s.dq ∧ z.2.dpre = s.dpre ∧ z.2.comb = s.comb := by
  intro z hz
  rw [chalQuery_run_eq] at hz
  cases h : s.chal i with
  | some u =>
    simp only [h, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, rfl, rfl⟩
  | none =>
    simp only [h, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, _, rfl⟩ := hz
    exact ⟨rfl, rfl, rfl⟩

/-! ### The fresh-answer hop -/

section hop

variable {St : Type}

namespace HybPre

variable (π : HybPre St PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K)

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] [SampleableType K]

/-- The run a tail returns from `π`, a guess and a final simulator state. -/
def toRun (b' : Bool) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    HybRun PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K :=
  ⟨π.keys₁, π.keys₂, π.b, b', π.c₂s, π.k₂s, s⟩

/-- The combiner input of the challenge key. -/
def chalPt : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂ :=
  ((π.keys₁ π.b).1, (π.keys₂ π.b).1, π.c₁s, π.c₂s, π.k₁s, π.k₂s)

/-- The combiner input of the real answer to `(β, (c₁, c₂*))` when leg 1 decapsulates to `k₁`. -/
def decPt (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂) (d₂ : SK₂ → C₂ → K₂) (β : Bool) (c₁ : C₁)
    (k₁ : K₁) : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂ :=
  (p₁ (π.keys₁ β).2, p₂ (π.keys₂ β).2, c₁, π.c₂s, k₁, d₂ (π.keys₂ β).2 π.c₂s)

/-- The combiner inputs on which the real and the fresh world may disagree: the challenge's
leg-2 ciphertext with the challenge key or with the unintended key's decapsulation. -/
def Special (d₂ : SK₂ → C₂ → K₂) (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂) : Prop :=
  x.2.2.2.1 = π.c₂s ∧ (x.2.2.2.2.2 = π.k₂s ∨ x.2.2.2.2.2 = d₂ (π.keys₂ (!π.b)).2 π.c₂s)

/-- The coupling invariant of the post-challenge phase: off the special inputs the two tables
agree; the real table holds the challenge key at the challenge input; and it holds the fresh
answer to `(β, (c₁, c₂*))` at the corresponding real input. -/
def Rel (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂) (d₁ : SK₁ → C₁ → Option K₁) (d₂ : SK₂ → C₂ → K₂)
    (kS : K) (s₁ s₂ : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) : Prop :=
  (∀ x, ¬ π.Special d₂ x → s₂.comb x = s₁.comb x) ∧ s₂.comb π.chalPt = some kS ∧
    ∀ β c₁ k₁, c₁ ≠ π.c₁s → d₁ (π.keys₁ β).2 c₁ = some k₁ →
      s₂.comb (π.decPt p₁ p₂ d₂ β c₁ k₁) = s₁.chal (β, c₁)

/-- The bad event of `π` at a simulator state. -/
def Bad (d₂ : SK₂ → C₂ → K₂) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) : Prop :=
  (π.toRun false s).bad d₂

/-- The bad event of the run a tail returns is the bad event of `π` at its final state. -/
theorem bad_toRun (d₂ : SK₂ → C₂ → K₂) (b' : Bool) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (π.toRun b' s).bad d₂ ↔ π.Bad d₂ s := Iff.rfl

/-- The bad event of `π`, unfolded into its five disjuncts. -/
theorem bad_iff (d₂ : SK₂ → C₂ → K₂) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    π.Bad d₂ s ↔ ((π.keys₁ false).1 = (π.keys₁ true).1 ∧ (π.keys₂ false).1 = (π.keys₂ true).1) ∨
      π.c₂s ∈ s.dpre ∨ d₂ (π.keys₂ π.b).2 π.c₂s ≠ π.k₂s ∨ (π.c₂s, π.k₂s) ∈ s.dq ∨
      (π.c₂s, d₂ (π.keys₂ (!π.b)).2 π.c₂s) ∈ s.dq := Iff.rfl

/-- The challenge input is special. -/
theorem chalPt_special (d₂ : SK₂ → C₂ → K₂) : π.Special d₂ π.chalPt :=
  ⟨rfl, Or.inl rfl⟩

/-- When the challenge key decapsulates correctly, every real decapsulation input on the
challenge's leg-2 ciphertext is special. -/
theorem decPt_special (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂) (d₂ : SK₂ → C₂ → K₂)
    (hdec : d₂ (π.keys₂ π.b).2 π.c₂s = π.k₂s) (β : Bool) (c₁ : C₁) (k₁ : K₁) :
    π.Special d₂ (π.decPt p₁ p₂ d₂ β c₁ k₁) := by
  refine ⟨rfl, ?_⟩
  by_cases hβ : β = π.b
  · subst hβ
    exact Or.inl hdec
  · have hβ' : β = !π.b := by
      revert hβ
      cases β <;> cases π.b <;> decide
    subst hβ'
    exact Or.inr rfl

/-- A real decapsulation input with a leg-1 ciphertext other than the challenge's is not the
challenge input. -/
theorem decPt_ne_chalPt (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂) (d₂ : SK₂ → C₂ → K₂) (β : Bool)
    (c₁ : C₁) (k₁ : K₁) (hc : c₁ ≠ π.c₁s) : π.decPt p₁ p₂ d₂ β c₁ k₁ ≠ π.chalPt := by
  intro h
  simp only [decPt, chalPt, Prod.mk.injEq] at h
  exact hc h.2.2.1

/-- Two real decapsulation inputs coincide only for the same slot and leg-1 ciphertext, when the
two slots' public keys differ. -/
theorem decPt_inj (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂) (d₂ : SK₂ → C₂ → K₂)
    (hkeys : ∀ β, p₁ (π.keys₁ β).2 = (π.keys₁ β).1 ∧ p₂ (π.keys₂ β).2 = (π.keys₂ β).1)
    (hne : ¬ ((π.keys₁ false).1 = (π.keys₁ true).1 ∧ (π.keys₂ false).1 = (π.keys₂ true).1))
    {β β' : Bool} {c₁ c₁' : C₁} {k₁ k₁' : K₁}
    (h : π.decPt p₁ p₂ d₂ β c₁ k₁ = π.decPt p₁ p₂ d₂ β' c₁' k₁') : β = β' ∧ c₁ = c₁' := by
  simp only [decPt, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, -⟩ := h
  refine ⟨?_, h3⟩
  rw [(hkeys β).1, (hkeys β').1] at h1
  rw [(hkeys β).2, (hkeys β').2] at h2
  cases β <;> cases β'
  · rfl
  · exact absurd ⟨h1, h2⟩ hne
  · exact absurd ⟨h1.symm, h2.symm⟩ hne
  · rfl

end HybPre

variable (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) (p₁ : SK₁ → PK₁)
  (p₂ : SK₂ → PK₂) (d₁ : SK₁ → C₁ → Option K₁) (d₂ : SK₂ → C₂ → K₂)

/-- After the challenge, a fresh-world query keeps `dpre`, extends `dq`, and records a direct
combiner query in `dq`. -/
theorem freshStep_support (hd₁ : DecapsFn kem₁ d₁)
    (hd₂ : DecapsFn kem₂ (fun sk c => some (d₂ sk c)))
    (keys₁ : Bool → PK₁ × SK₁) (keys₂ : Bool → PK₂ × SK₂) (cs : C₁ × C₂)
    (t : (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).Domain)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    ∀ z ∈ support (((simImpl (K := K) (spec₂ := unifSpec)
        (realCfg kem₁ kem₂ p₁ p₂ keys₁ keys₂ (some cs) true)) t).run s),
      z.2.dpre = s.dpre ∧ (∀ e ∈ s.dq, e ∈ z.2.dq) ∧
        (∀ x, t = Sum.inl (Sum.inr x) → (x.2.2.2.1, x.2.2.2.2.2) ∈ z.2.dq) := by
  intro z hz
  rcases t with (n | x) | ⟨β, c⟩
  · rw [simImpl_unif_run] at hz
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, _, rfl⟩ := hz
    exact ⟨rfl, fun e he => he, fun x hx => by simp only [Sum.inl.injEq, reduceCtorEq] at hx⟩
  · rw [simImpl_direct_run, directRO_run_eq] at hz
    obtain ⟨h1, h2, -⟩ := roQuery_support (K := K) x _ z hz
    refine ⟨h2, fun e he => ?_, fun y hy => ?_⟩
    · rw [h1]
      exact List.mem_cons_of_mem _ he
    · simp only [Sum.inl.injEq, Sum.inr.injEq] at hy
      subst hy
      rw [h1]
      exact List.mem_cons_self
  · rw [simImpl_decaps_run] at hz
    have hno : ∀ x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂,
        (Sum.inr (β, c) : (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).Domain) ≠
          Sum.inl (Sum.inr x) := fun x => by simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    by_cases hc : c = cs
    · subst hc
      rw [decapsQ_run_chall] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, fun e he => he, fun x hx => absurd hx (hno x)⟩
    · by_cases h2 : c.2 = cs.2
      · rw [decapsQ_run_fresh_hit kem₁ kem₂ p₁ p₂ d₁ keys₁ keys₂ hd₁ cs c hc h2] at hz
        cases hk : d₁ (keys₁ β).2 c.1 with
        | none =>
          simp only [hk, support_pure, Set.mem_singleton_iff] at hz
          subst hz
          exact ⟨rfl, fun e he => he, fun x hx => absurd hx (hno x)⟩
        | some k₁ =>
          simp only [hk, support_map, Set.mem_image] at hz
          obtain ⟨q, hq, rfl⟩ := hz
          obtain ⟨e1, e2, -⟩ := chalQuery_support (K := K) _ _ q hq
          exact ⟨e2, fun e he => e1 ▸ he, fun x hx => absurd hx (hno x)⟩
      · rw [decapsQ_run_else kem₁ kem₂ p₁ p₂ d₁ d₂ keys₁ keys₂ hd₁ hd₂ cs c true hc
          (fun h => h2 h.2)] at hz
        cases hk : d₁ (keys₁ β).2 c.1 with
        | none =>
          simp only [hk, support_pure, Set.mem_singleton_iff] at hz
          subst hz
          exact ⟨rfl, fun e he => he, fun x hx => absurd hx (hno x)⟩
        | some k₁ =>
          simp only [hk, support_map, Set.mem_image] at hz
          obtain ⟨q, hq, rfl⟩ := hz
          obtain ⟨e1, e2, -⟩ := roQuery_support (K := K) _ _ q hq
          exact ⟨e2, fun e he => e1 ▸ he, fun x hx => absurd hx (hno x)⟩

/-- The bad event, once raised, stays raised in the fresh world. -/
theorem freshStep_bad_mono (hd₁ : DecapsFn kem₁ d₁)
    (hd₂ : DecapsFn kem₂ (fun sk c => some (d₂ sk c)))
    {St : Type} (π : HybPre St PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K)
    (t : (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).Domain)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K)
    (hs : π.Bad d₂ s) :
    ∀ z ∈ support (((simImpl (K := K) (spec₂ := unifSpec)
        (realCfg kem₁ kem₂ p₁ p₂ π.keys₁ π.keys₂ (some (π.c₁s, π.c₂s)) true)) t).run s),
      π.Bad d₂ z.2 := by
  intro z hz
  obtain ⟨h1, h2, -⟩ := freshStep_support kem₁ kem₂ p₁ p₂ d₁ d₂ hd₁ hd₂ _ _ _ t s z hz
  rw [HybPre.bad_iff] at hs ⊢
  rw [h1]
  rcases hs with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h2 _ h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h2 _ h))))

/-- Off the special inputs, one combiner query to each table is coupled on equal answers, and
the coupling invariant survives. -/
theorem rel_roQuery {St : Type} (π : HybPre St PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) (kS : K)
    (hdec : d₂ (π.keys₂ π.b).2 π.c₂s = π.k₂s)
    (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂) (hx : ¬ π.Special d₂ x)
    (s₁ s₂ : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) (hR : π.Rel p₁ p₂ d₁ d₂ kS s₁ s₂) :
    RelTriple ((roQuery (S := unifSpec) (K := K) x).run s₁)
      ((roQuery (S := unifSpec) (K := K) x).run s₂)
      (fun q₁ q₂ => q₁.1 = q₂.1 ∧ π.Rel p₁ p₂ d₁ d₂ kS q₁.2 q₂.2) := by
  obtain ⟨hR1, hR2, hR3⟩ := hR
  rw [roQuery_run_eq, roQuery_run_eq, hR1 x hx]
  cases h : s₁.comb x with
  | some u => exact relTriple_pure_pure ⟨rfl, hR1, hR2, hR3⟩
  | none =>
    refine relTriple_bind relTriple_uniformSample_refl fun u u' hu => ?_
    subst hu
    refine relTriple_pure_pure ⟨rfl, fun y hy => ?_, ?_, fun β c₁ k₁ hc hk => ?_⟩
    · by_cases hyx : y = x
      · subst hyx
        simp only [QueryCache.cacheQuery_self]
      · simp only [QueryCache.cacheQuery_of_ne _ _ hyx]
        exact hR1 y hy
    · have hne : π.chalPt ≠ x := fun e => hx (e ▸ π.chalPt_special d₂)
      simp only [QueryCache.cacheQuery_of_ne _ _ hne]
      exact hR2
    · have hne : π.decPt p₁ p₂ d₂ β c₁ k₁ ≠ x :=
        fun e => hx (e ▸ π.decPt_special p₁ p₂ d₂ hdec β c₁ k₁)
      simp only [QueryCache.cacheQuery_of_ne _ _ hne]
      exact hR3 β c₁ k₁ hc hk

/-- **One post-challenge query, fresh against real.** From related states whose fresh side is
not bad, one query to the fresh and the real simulator is coupled so that the fresh state turns
bad, or the answers agree and the states stay related. -/
theorem tail_step (hd₁ : DecapsFn kem₁ d₁) (hd₂ : DecapsFn kem₂ (fun sk c => some (d₂ sk c)))
    {St : Type} (π : HybPre St PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) (kS : K)
    (hkeys : ∀ β, p₁ (π.keys₁ β).2 = (π.keys₁ β).1 ∧ p₂ (π.keys₂ β).2 = (π.keys₂ β).1)
    (t : (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).Domain)
    (s₁ s₂ : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K)
    (hR : π.Rel p₁ p₂ d₁ d₂ kS s₁ s₂) (hb : ¬ π.Bad d₂ s₁) :
    RelTriple (((simImpl (K := K) (spec₂ := unifSpec)
        (realCfg kem₁ kem₂ p₁ p₂ π.keys₁ π.keys₂ (some (π.c₁s, π.c₂s)) true)) t).run s₁)
      (((simImpl (K := K) (spec₂ := unifSpec)
        (realCfg kem₁ kem₂ p₁ p₂ π.keys₁ π.keys₂ (some (π.c₁s, π.c₂s)) false)) t).run s₂)
      (fun q₁ q₂ => π.Bad d₂ q₁.2 ∨ (q₁.1 = q₂.1 ∧ π.Rel p₁ p₂ d₁ d₂ kS q₁.2 q₂.2)) := by
  have hb' := hb
  rw [HybPre.bad_iff] at hb'
  simp only [not_or, not_not] at hb'
  obtain ⟨hkeq, -, hdec, -, -⟩ := hb'
  rcases t with (n | x) | ⟨β, c⟩
  · rw [simImpl_unif_run, simImpl_unif_run]
    refine relTriple_bind (relTriple_refl _) fun u u' hu => ?_
    subst hu
    exact relTriple_pure_pure (Or.inr ⟨rfl, hR⟩)
  · rw [simImpl_direct_run, simImpl_direct_run, directRO_run_eq, directRO_run_eq]
    by_cases hx : π.Special d₂ x
    · refine relTriple_post_mono (relTriple_prod (P := fun q => π.Bad d₂ q.2)
        (Q := fun _ => True) ?_ fun _ _ => trivial) fun _ _ h => Or.inl h.1
      intro z hz
      obtain ⟨h1, -, -⟩ := roQuery_support (K := K) x _ z hz
      rw [HybPre.bad_iff, h1]
      obtain ⟨hx1, hx2⟩ := hx
      rcases hx2 with hx2 | hx2
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        have e : (π.c₂s, π.k₂s) = (x.2.2.2.1, x.2.2.2.2.2) := by rw [hx1, hx2]
        rw [e]
        exact List.mem_cons_self
      · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        have e : (π.c₂s, d₂ (π.keys₂ (!π.b)).2 π.c₂s) = (x.2.2.2.1, x.2.2.2.2.2) := by
          rw [hx1, hx2]
        rw [e]
        exact List.mem_cons_self
    · exact relTriple_post_mono (rel_roQuery p₁ p₂ d₁ d₂ π kS hdec x hx _ _ hR)
        fun _ _ h => Or.inr h
  · rw [simImpl_decaps_run, simImpl_decaps_run]
    by_cases hc : c = (π.c₁s, π.c₂s)
    · subst hc
      rw [decapsQ_run_chall, decapsQ_run_chall]
      exact relTriple_pure_pure (Or.inr ⟨rfl, hR⟩)
    · by_cases h2 : c.2 = π.c₂s
      · rw [decapsQ_run_fresh_hit kem₁ kem₂ p₁ p₂ d₁ π.keys₁ π.keys₂ hd₁ _ c hc h2,
          decapsQ_run_else kem₁ kem₂ p₁ p₂ d₁ d₂ π.keys₁ π.keys₂ hd₁ hd₂ _ c false hc
            (fun h => Bool.false_ne_true h.1)]
        cases hk : d₁ (π.keys₁ β).2 c.1 with
        | none => exact relTriple_pure_pure (Or.inr ⟨rfl, hR⟩)
        | some k₁ =>
          have hc1 : c.1 ≠ π.c₁s := fun h => hc (Prod.ext h h2)
          have hpt : (p₁ (π.keys₁ β).2, p₂ (π.keys₂ β).2, c.1, c.2, k₁, d₂ (π.keys₂ β).2 c.2) =
              π.decPt p₁ p₂ d₂ β c.1 k₁ := by
            rw [h2]
            rfl
          obtain ⟨hR1, hR2, hR3⟩ := hR
          dsimp only
          rw [hpt, chalQuery_run_eq, roQuery_run_eq, hR3 β c.1 k₁ hc1 hk]
          cases hch : s₁.chal (β, c.1) with
          | some u =>
            simp only [map_pure]
            exact relTriple_pure_pure (Or.inr ⟨rfl, hR1, hR2, hR3⟩)
          | none =>
            simp only [map_bind, map_pure]
            refine relTriple_bind relTriple_uniformSample_refl fun u u' hu => ?_
            subst hu
            refine relTriple_pure_pure (Or.inr ⟨rfl, fun y hy => ?_, ?_, fun β' c₁' k₁' hc' hk' => ?_⟩)
            · have hne : y ≠ π.decPt p₁ p₂ d₂ β c.1 k₁ :=
                fun e => hy (e ▸ π.decPt_special p₁ p₂ d₂ hdec β c.1 k₁)
              simp only [QueryCache.cacheQuery_of_ne _ _ hne]
              exact hR1 y hy
            · have hne : π.chalPt ≠ π.decPt p₁ p₂ d₂ β c.1 k₁ :=
                fun e => π.decPt_ne_chalPt p₁ p₂ d₂ β c.1 k₁ hc1 e.symm
              simp only [QueryCache.cacheQuery_of_ne _ _ hne]
              exact hR2
            · by_cases he : (β', c₁') = (β, c.1)
              · simp only [Prod.mk.injEq] at he
                obtain ⟨rfl, rfl⟩ := he
                rw [hk] at hk'
                obtain rfl := Option.some.inj hk'
                simp only [QueryCache.cacheQuery_self, Function.update_self]
              · have hne : π.decPt p₁ p₂ d₂ β' c₁' k₁' ≠ π.decPt p₁ p₂ d₂ β c.1 k₁ := by
                  intro e
                  obtain ⟨e1, e2⟩ := π.decPt_inj p₁ p₂ d₂ hkeys hkeq e
                  exact he (by rw [e1, e2])
                simp only [QueryCache.cacheQuery_of_ne _ _ hne,
                  Function.update_of_ne he]
                exact hR3 β' c₁' k₁' hc' hk'
      · rw [decapsQ_run_else kem₁ kem₂ p₁ p₂ d₁ d₂ π.keys₁ π.keys₂ hd₁ hd₂ _ c true hc
            (fun h => h2 h.2),
          decapsQ_run_else kem₁ kem₂ p₁ p₂ d₁ d₂ π.keys₁ π.keys₂ hd₁ hd₂ _ c false hc
            (fun h => Bool.false_ne_true h.1)]
        cases hk : d₁ (π.keys₁ β).2 c.1 with
        | none => exact relTriple_pure_pure (Or.inr ⟨rfl, hR⟩)
        | some k₁ =>
          refine relTriple_map (relTriple_post_mono (rel_roQuery p₁ p₂ d₁ d₂ π kS hdec _
            (fun h => h2 h.1) _ _ hR) fun q₁ q₂ h => Or.inr ⟨by rw [h.1], h.2⟩)

/-! ### The pre-challenge invariant -/

/-- A combiner query adds at most the queried cell to the table. -/
theorem roQuery_support_comb (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    ∀ z ∈ support ((roQuery (S := unifSpec) (K := K) x).run s),
      ∀ y, z.2.comb y ≠ none → y = x ∨ s.comb y ≠ none := by
  intro z hz y hy
  rw [roQuery_run_eq] at hz
  cases h : s.comb x with
  | some u =>
    simp only [h, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inr hy
  | none =>
    simp only [h, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, _, rfl⟩ := hz
    by_cases hyx : y = x
    · exact Or.inl hyx
    · refine Or.inr ?_
      simpa only [QueryCache.cacheQuery_of_ne _ _ hyx] using hy

/-- Every occupied cell of the combiner table was filled by a recorded query: its leg-2 pair is
a direct query, or its leg-2 ciphertext was decapsulated; and the fresh table is empty. -/
def SimState.PreInv (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) : Prop :=
  (∀ x, s.comb x ≠ none → (x.2.2.2.1, x.2.2.2.2.2) ∈ s.dq ∨ x.2.2.2.1 ∈ s.dpre) ∧
    ∀ i, s.chal i = none

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] [SampleableType K] in
/-- The initial simulator state satisfies the pre-challenge invariant. -/
theorem SimState.preInv_init : (SimState.init : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K).PreInv :=
  ⟨fun _ h => absurd rfl h, fun _ => rfl⟩

/-- Before the challenge, a decapsulation query records its leg-2 ciphertext, decapsulates both
legs and queries the table. -/
theorem decapsQ_run_pre (cfg : SimCfg unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂) (hcfg : cfg.chall = none)
    (β : Bool) (c : C₁ × C₂) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    (decapsQ (K := K) cfg β c).run s =
      cfg.dec₁ β c.1 >>= fun k₁? => cfg.dec₂ β c.2 >>= fun k₂? =>
        match k₁?, k₂? with
        | some k₁, some k₂ => (fun q => (some q.1, q.2)) <$> (roQuery (S := unifSpec) (K := K)
            ((cfg.pk β).1, (cfg.pk β).2, c.1, c.2, k₁, k₂)).run
              { s with dpre := c.2 :: s.dpre }
        | _, _ => pure (none, { s with dpre := c.2 :: s.dpre }) := by
  simp only [decapsQ, hcfg, Option.isNone_none, ↓reduceIte, reduceCtorEq, Option.map_none,
    and_false, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_lift, bind_assoc]
  refine bind_congr fun a => bind_congr fun b => ?_
  rcases a with _ | k₁ <;> rcases b with _ | k₂
  · simp only [StateT.run_pure]
  · simp only [StateT.run_pure]
  · simp only [StateT.run_pure]
  · simp only [StateT.run_map]

/-- The pre-challenge simulator preserves `PreInv`. -/
theorem preInv_step (cfg : SimCfg unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂) (hcfg : cfg.chall = none) :
    QueryImpl.PreservesInv (simImpl (K := K) (spec₂ := unifSpec) cfg) SimState.PreInv := by
  intro t s hs z hz
  rcases t with (n | x) | ⟨β, c⟩
  · rw [simImpl_unif_run] at hz
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, _, rfl⟩ := hz
    exact hs
  · rw [simImpl_direct_run, directRO_run_eq] at hz
    obtain ⟨h1, h2, h3⟩ := roQuery_support (K := K) x _ z hz
    have h4 := roQuery_support_comb (K := K) x _ z hz
    refine ⟨fun y hy => ?_, fun i => by rw [h3]; exact hs.2 i⟩
    rw [h1, h2]
    rcases h4 y hy with rfl | hy'
    · exact Or.inl List.mem_cons_self
    · rcases hs.1 y hy' with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr h
  · rw [simImpl_decaps_run, decapsQ_run_pre cfg hcfg] at hz
    simp only [support_bind, Set.mem_iUnion] at hz
    obtain ⟨a, -, b, -, hz⟩ := hz
    have hpre : SimState.PreInv { s with dpre := c.2 :: s.dpre } :=
      ⟨fun y hy => (hs.1 y hy).imp id (List.mem_cons_of_mem _), hs.2⟩
    rcases a with _ | k₁ <;> rcases b with _ | k₂
    all_goals try
      (simp only [support_pure, Set.mem_singleton_iff] at hz
       subst hz
       exact hpre)
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    obtain ⟨h1, h2, h3⟩ := roQuery_support (K := K) _ _ q hq
    have h4 := roQuery_support_comb (K := K) _ _ q hq
    refine ⟨fun y hy => ?_, fun i => by rw [h3]; exact hs.2 i⟩
    rw [h1, h2]
    rcases h4 y hy with rfl | hy'
    · exact Or.inr List.mem_cons_self
    · exact hpre.1 y hy'

section games

variable (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary)

/-- Every outcome of the shared prefix has honestly generated keys, so each slot's
reconstructed public keys are its generated ones, and a pre-challenge state satisfying
`PreInv`. -/
theorem gamePre_support (hpk₁ : kem₁.PublicKeyBound p₁) (hpk₂ : kem₂.PublicKeyBound p₂) :
    ∀ π ∈ support (gamePre kem₁ kem₂ p₁ p₂ A),
      (∀ β, p₁ (π.keys₁ β).2 = (π.keys₁ β).1 ∧ p₂ (π.keys₂ β).2 = (π.keys₂ β).1) ∧
        π.sim.PreInv := by
  intro π hπ
  unfold gamePre at hπ
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hπ
  obtain ⟨a₀, ha₀, b₀, hb₀, a₁, ha₁, b₁, hb₁, r, hr, b, -, e₁, -, e₂, -, rfl⟩ := hπ
  refine ⟨fun β => ?_, ?_⟩
  · cases β
    · exact ⟨hpk₁ a₀.1 a₀.2 ha₀, hpk₂ b₀.1 b₀.2 hb₀⟩
    · exact ⟨hpk₁ a₁.1 a₁.2 ha₁, hpk₂ b₁.1 b₁.2 hb₁⟩
  · exact OracleComp.simulateQ_run_preservesInv _ SimState.PreInv
      (preInv_step _ rfl) _ SimState.init SimState.preInv_init r hr

/-- **The fresh-answer hop on one prefix.** The fresh and the real tail are coupled so that the
fresh run is bad, or the two runs agree on the win bit. -/
theorem tail_coupling (hd₁ : DecapsFn kem₁ d₁) (hd₂ : DecapsFn kem₂ (fun sk c => some (d₂ sk c)))
    (π : HybPre A.State PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K)
    (hkeys : ∀ β, p₁ (π.keys₁ β).2 = (π.keys₁ β).1 ∧ p₂ (π.keys₂ β).2 = (π.keys₂ β).1)
    (hinv : π.sim.PreInv) :
    RelTriple (freshTail kem₁ kem₂ p₁ p₂ A π) (realTail kem₁ kem₂ p₁ p₂ A π)
      (fun r₁ r₂ => r₁.bad d₂ ∨ r₁.win = r₂.win) := by
  have hmono : ∀ t s, π.Bad d₂ s → ∀ z ∈ support (((simImpl (K := K) (spec₂ := unifSpec)
      (realCfg kem₁ kem₂ p₁ p₂ π.keys₁ π.keys₂ (some (π.c₁s, π.c₂s)) true)) t).run s),
      π.Bad d₂ z.2 := fun t s hs z hz =>
    freshStep_bad_mono kem₁ kem₂ p₁ p₂ d₁ d₂ hd₁ hd₂ π t s hs z hz
  by_cases h0 : π.Bad d₂ π.sim
  · refine relTriple_post_mono (relTriple_prod (P := fun r => r.bad d₂) (Q := fun _ => True)
      ?_ fun _ _ => trivial) fun _ _ h => Or.inl h.1
    intro r hr
    unfold freshTail at hr
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr
    obtain ⟨k, -, z, hz, rfl⟩ := hr
    exact OracleComp.simulateQ_run_preservesInv _ (π.Bad d₂) hmono _ π.sim h0 z hz
  · have hb := h0
    rw [HybPre.bad_iff] at hb
    simp only [not_or, not_not] at hb
    obtain ⟨-, hpre, hdec, hhk, hho⟩ := hb
    have hnone : ∀ x, π.Special d₂ x → π.sim.comb x = none := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := hx
      by_contra hne
      rcases hinv.1 x hne with h | h
      · rw [hx1] at h
        rcases hx2 with hx2 | hx2
        · rw [hx2] at h
          exact hhk h
        · rw [hx2] at h
          exact hho h
      · rw [hx1] at h
        exact hpre h
    have hcp : π.sim.comb ((π.keys₁ π.b).1, (π.keys₂ π.b).1, π.c₁s, π.c₂s, π.k₁s, π.k₂s) =
        none := hnone _ (π.chalPt_special d₂)
    unfold freshTail realTail
    rw [roQuery_run_eq, hcp]
    simp only [bind_assoc, pure_bind]
    refine relTriple_bind relTriple_uniformSample_refl fun k k' hk => ?_
    subst hk
    refine relTriple_bind (relTriple_simulateQ_run_until_bad _ _ (π.Rel p₁ p₂ d₁ d₂ k)
      (π.Bad d₂) _ (fun t s₁ s₂ hR hb =>
        tail_step kem₁ kem₂ p₁ p₂ d₁ d₂ hd₁ hd₂ π k hkeys t s₁ s₂ hR hb) hmono _ _
      (Or.inr ⟨fun x hx => ?_, ?_, fun β c₁ k₁ hc hk => ?_⟩)) fun z₁ z₂ h =>
        relTriple_pure_pure ?_
    · have hne : x ≠ π.chalPt := fun e => hx (e ▸ π.chalPt_special d₂)
      exact QueryCache.cacheQuery_of_ne _ _ hne
    · exact QueryCache.cacheQuery_self _ _ _
    · have hne : π.decPt p₁ p₂ d₂ β c₁ k₁ ≠ π.chalPt := π.decPt_ne_chalPt p₁ p₂ d₂ β c₁ k₁ hc
      refine (QueryCache.cacheQuery_of_ne _ _ hne).trans ?_
      rw [hnone _ (π.decPt_special p₁ p₂ d₂ hdec β c₁ k₁), hinv.2]
    · rcases h with h | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr (by simp only [HybRun.win, h])

/-- **The fresh-answer hop.** `gameFresh` and `gameReal` are coupled so that the fresh run is
bad, or the two runs agree on the win bit. -/
theorem gameFresh_gameReal_coupling (hd₁ : DecapsFn kem₁ d₁)
    (hd₂ : DecapsFn kem₂ (fun sk c => some (d₂ sk c)))
    (hpk₁ : kem₁.PublicKeyBound p₁) (hpk₂ : kem₂.PublicKeyBound p₂) :
    RelTriple (gameFresh kem₁ kem₂ p₁ p₂ A) (gameReal kem₁ kem₂ p₁ p₂ A)
      (fun r₁ r₂ => r₁.bad d₂ ∨ r₁.win = r₂.win) := by
  unfold gameFresh gameReal
  refine relTriple_bind (relTriple_refl_of_mem_support _
    (R := fun π π' => π = π' ∧ π ∈ support (gamePre kem₁ kem₂ p₁ p₂ A))
    fun π hπ => ⟨rfl, hπ⟩) fun π π' h => ?_
  obtain ⟨rfl, hπ⟩ := h
  obtain ⟨hkeys, hinv⟩ := gamePre_support kem₁ kem₂ p₁ p₂ A hpk₁ hpk₂ π hπ
  exact tail_coupling kem₁ kem₂ p₁ p₂ d₁ d₂ A hd₁ hd₂ π hkeys hinv

/-- The win probability of `gameReal` is at most that of `gameFresh` plus the bad event. -/
theorem gameReal_win_le (hd₁ : DecapsFn kem₁ d₁)
    (hd₂ : DecapsFn kem₂ (fun sk c => some (d₂ sk c)))
    (hpk₁ : kem₁.PublicKeyBound p₁) (hpk₂ : kem₂.PublicKeyBound p₂) :
    Pr{let r ← gameReal kem₁ kem₂ p₁ p₂ A}[r.win = true] ≤
      Pr{let r ← gameFresh kem₁ kem₂ p₁ p₂ A}[r.win = true] +
        Pr{let r ← gameFresh kem₁ kem₂ p₁ p₂ A}[r.bad d₂] := by
  have h := relTriple_symm (gameFresh_gameReal_coupling kem₁ kem₂ p₁ p₂ d₁ d₂ A hd₁ hd₂ hpk₁ hpk₂)
  calc _ ≤ Pr{let r ← gameFresh kem₁ kem₂ p₁ p₂ A}[r.win = true ∨ r.bad d₂] :=
        prEvent_le_of_relTriple h fun a b hab ha => by
          rcases hab with hab | hab
          · exact Or.inr hab
          · exact Or.inl (hab.trans ha)
    _ ≤ _ := prEvent_or_le _ _ _

/-- The win probability of `gameFresh` is at most that of `gameReal` plus the bad event. -/
theorem gameFresh_win_le (hd₁ : DecapsFn kem₁ d₁)
    (hd₂ : DecapsFn kem₂ (fun sk c => some (d₂ sk c)))
    (hpk₁ : kem₁.PublicKeyBound p₁) (hpk₂ : kem₂.PublicKeyBound p₂) :
    Pr{let r ← gameFresh kem₁ kem₂ p₁ p₂ A}[r.win = true] ≤
      Pr{let r ← gameReal kem₁ kem₂ p₁ p₂ A}[r.win = true] +
        Pr{let r ← gameFresh kem₁ kem₂ p₁ p₂ A}[r.bad d₂] := by
  have h := gameFresh_gameReal_coupling kem₁ kem₂ p₁ p₂ d₁ d₂ A hd₁ hd₂ hpk₁ hpk₂
  calc _ ≤ Pr{let r ← gameFresh kem₁ kem₂ p₁ p₂ A}[(r.win = true ∧ ¬ r.bad d₂) ∨ r.bad d₂] :=
        prEvent_mono_of_support _ _ _ fun a _ ha => by
          by_cases hb : a.bad d₂
          · exact Or.inr hb
          · exact Or.inl ⟨ha, hb⟩
    _ ≤ Pr{let r ← gameFresh kem₁ kem₂ p₁ p₂ A}[r.win = true ∧ ¬ r.bad d₂] +
          Pr{let r ← gameFresh kem₁ kem₂ p₁ p₂ A}[r.bad d₂] := prEvent_or_le _ _ _
    _ ≤ _ := by
      gcongr
      exact prEvent_le_of_relTriple h fun a b hab ha => by
        rcases hab with hab | hab
        · exact absurd hab ha.2
        · exact hab ▸ ha.1

/-- The win bit of a game, as the mass of `true`. -/
theorem evalDist_win_true {α : Type} (f : α → Bool) (g : ProbComp α) :
    𝒟[f <$> g] {true} = Pr{let r ← g}[f r = true] := by
  rw [← prEvent_eq_evalDist_singleton]
  simp only [Functor.map_map]

/-- **Hop 1.** The win bits of `gameReal` and `gameFresh` are within the probability of the bad
event in `gameFresh`. -/
theorem boolDist_gameReal_gameFresh_le (hd₁ : DecapsFn kem₁ d₁)
    (hd₂ : DecapsFn kem₂ (fun sk c => some (d₂ sk c)))
    (hpk₁ : kem₁.PublicKeyBound p₁) (hpk₂ : kem₂.PublicKeyBound p₂) :
    𝒟[HybRun.win <$> gameReal kem₁ kem₂ p₁ p₂ A].boolDist
        𝒟[HybRun.win <$> gameFresh kem₁ kem₂ p₁ p₂ A] ≤
      Pr{let r ← gameFresh kem₁ kem₂ p₁ p₂ A}[r.bad d₂] := by
  rw [Measure.boolDist_le_iff, evalDist_win_true, evalDist_win_true]
  exact ⟨gameReal_win_le kem₁ kem₂ p₁ p₂ d₁ d₂ A hd₁ hd₂ hpk₁ hpk₂,
    gameFresh_win_le kem₁ kem₂ p₁ p₂ d₁ d₂ A hd₁ hd₂ hpk₁ hpk₂⟩

end games

end hop

/-! ### The simulation game -/

section simGame

variable (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) (p₁ : SK₁ → PK₁)
  (p₂ : SK₂ → PK₂)

/-- The simulator configuration of the reductions' world: each slot's generated public keys,
leg 1 decapsulated with the slot's own key, leg 2 by `dec₂`. -/
def keyCfg (keys₁ : Bool → PK₁ × SK₁) (pk₂ : Bool → PK₂)
    (dec₂ : Bool → C₂ → ProbComp (Option K₂)) (chall : Option (C₁ × C₂)) (fresh : Bool) :
    SimCfg unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ where
  pk β := ((keys₁ β).1, pk₂ β)
  dec₁ β c := kem₁.decaps (keys₁ β).2 c
  dec₂ := dec₂
  chall := chall
  fresh := fresh

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] in
/-- With honest keys, the real configuration is the key configuration. -/
theorem realCfg_eq_keyCfg (a₀ a₁ : PK₁ × SK₁) (b₀ b₁ : PK₂ × SK₂)
    (hkeys : ∀ β : Bool, p₁ (if β then a₁ else a₀).2 = (if β then a₁ else a₀).1 ∧
      p₂ (if β then b₁ else b₀).2 = (if β then b₁ else b₀).1)
    (chall : Option (C₁ × C₂)) (fresh : Bool) :
    realCfg kem₁ kem₂ p₁ p₂ (fun β => if β then a₁ else a₀) (fun β => if β then b₁ else b₀)
        chall fresh =
      keyCfg kem₁ (fun β => if β then a₁ else a₀) (fun β => if β then b₁.1 else b₀.1)
        (fun β c => if β then kem₂.decaps b₁.2 c else kem₂.decaps b₀.2 c) chall fresh := by
  simp only [realCfg, keyCfg, SimCfg.mk.injEq, and_true, true_and]
  constructor
  · funext β
    rw [(hkeys β).1, (hkeys β).2]
    cases β <;> rfl
  · funext β c
    cases β <;> rfl

variable (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary)

/-- The simulation game after key generation: the pre-challenge phase, the hidden bit, the leg-2
challenge, a leg-1 challenge ciphertext under the slot-0 key, a fresh challenge key, and the
post-challenge phase with fresh answers on the challenge's leg-2 ciphertext. -/
noncomputable def simBody (a₀ : PK₁ × SK₁) (b₀ : PK₂ × SK₂) (a₁ : PK₁ × SK₁)
    (b₁ : PK₂ × SK₂) : ProbComp (HybRun PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) := do
  let r ← (simulateQ (simImpl (K := K) (keyCfg kem₁ (fun β => if β then a₁ else a₀)
      (fun β => if β then b₁.1 else b₀.1)
      (fun β c => if β then kem₂.decaps b₁.2 c else kem₂.decaps b₀.2 c) none false))
    (A.preChallenge (a₀.1, b₀.1) (a₁.1, b₁.1))).run SimState.init
  let b ← ($ᵗ Bool : ProbComp Bool)
  let e₂ ← kem₂.encaps (if b then b₁.1 else b₀.1)
  let c₁ ← Prod.fst <$> kem₁.encaps a₀.1
  let kStar ← ($ᵗ K : ProbComp K)
  let z ← (simulateQ (simImpl (K := K) (keyCfg kem₁ (fun β => if β then a₁ else a₀)
      (fun β => if β then b₁.1 else b₀.1)
      (fun β c => if β then kem₂.decaps b₁.2 c else kem₂.decaps b₀.2 c) (some (c₁, e₂.1)) true))
    (A.postChallenge r.1 (c₁, e₂.1) kStar)).run r.2
  pure ⟨fun β => if β then a₁ else a₀, fun β => if β then b₁ else b₀, b, z.1, e₂.1, e₂.2, z.2⟩

/-- The simulation game: `gameFresh` with honest public keys in the simulator and the leg-1
challenge ciphertext drawn under the slot-0 key. -/
noncomputable def gameSim : ProbComp (HybRun PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) := do
  let a₀ ← kem₁.keygen
  let b₀ ← kem₂.keygen
  let a₁ ← kem₁.keygen
  let b₁ ← kem₂.keygen
  simBody kem₁ kem₂ p₁ p₂ A a₀ b₀ a₁ b₁

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [SampleableType K] in
/-- Bind both sides of an equality coupling on the same first computation. -/
theorem relTriple_bind_same {α β : Type} (oa : ProbComp α) {f g : α → ProbComp β}
    (h : ∀ a ∈ support oa, RelTriple (f a) (g a) (EqRel β)) :
    RelTriple (oa >>= f) (oa >>= g) (EqRel β) :=
  relTriple_bind (relTriple_refl_of_mem_support oa (R := fun a a' => a = a' ∧ a ∈ support oa)
    fun a ha => ⟨rfl, ha⟩) fun a a' haa => by
      obtain ⟨rfl, ha⟩ := haa
      exact h a ha

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [SampleableType K] in
/-- A continuation that reads only the first component sees two computations with equal
first-component laws alike. -/
theorem relTriple_bind_fst {C' K' β : Type} (X X' : ProbComp (C' × K'))
    (h : (Prod.fst <$> X) =ᵈ (Prod.fst <$> X')) (F : C' × K' → ProbComp β)
    (hF : ∀ e e' : C' × K', e.1 = e'.1 → F e = F e') :
    RelTriple (X >>= F) (X' >>= F) (EqRel β) := by
  obtain ⟨e₀, -⟩ := OracleComp.support_nonempty X
  have hX : ∀ Y : ProbComp (C' × K'), Y >>= F = (Prod.fst <$> Y) >>= fun c => F (c, e₀.2) :=
    fun Y => by
      rw [bind_map_left]
      exact bind_congr fun e => hF e (e.1, e₀.2) rfl
  rw [hX X, hX X']
  exact relTriple_bind (relTriple_eqRel_of_evalDistEq h) fun c c' hc => by
    subst hc
    exact relTriple_refl _

/-- **Hop 2.** `gameFresh` and the simulation game have the same distribution: with honest keys
the simulator configurations agree, and the leg-1 challenge ciphertext's law does not depend
on the key it is drawn under. -/
theorem gameFresh_eqd_gameSim (hpk₁ : kem₁.PublicKeyBound p₁) (hpk₂ : kem₂.PublicKeyBound p₂)
    (hfr : CiphertextFreeRider kem₁) :
    gameFresh kem₁ kem₂ p₁ p₂ A =ᵈ gameSim kem₁ kem₂ p₁ p₂ A := by
  refine evalDistEq_of_relTriple_eqRel ?_
  unfold gameFresh gamePre freshTail gameSim simBody
  simp only [bind_assoc, pure_bind]
  refine relTriple_bind_same _ fun a₀ ha₀ => relTriple_bind_same _ fun b₀ hb₀ =>
    relTriple_bind_same _ fun a₁ ha₁ => relTriple_bind_same _ fun b₁ hb₁ => ?_
  have hkeys : ∀ β : Bool, p₁ (if β then a₁ else a₀).2 = (if β then a₁ else a₀).1 ∧
      p₂ (if β then b₁ else b₀).2 = (if β then b₁ else b₀).1 := by
    intro β
    cases β
    · exact ⟨hpk₁ _ _ ha₀, hpk₂ _ _ hb₀⟩
    · exact ⟨hpk₁ _ _ ha₁, hpk₂ _ _ hb₁⟩
  simp only [realCfg_eq_keyCfg kem₁ kem₂ p₁ p₂ a₀ a₁ b₀ b₁ hkeys, bind_map_left]
  refine relTriple_bind_same _ fun r _ => relTriple_bind_same _ fun b _ => ?_
  refine relTriple_trans_eqRel relTriple_bind_bind_swap_eqRel ?_
  cases b
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine relTriple_bind_same _ fun e₂ _ => ?_
    refine relTriple_bind_fst _ _ (evalDistEq_iff_evalDist_eq.2 (@hfr ⊤ _ _)) _ ?_
    intro e e' h
    simp only [h]

end simGame

/-! ### The reductions in the leg-2 anonymity world -/

section reductions

variable {ι₂ : Type} {spec₂ : OracleSpec ι₂} [MonadLiftT ProbComp (OracleComp spec₂)]
  (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEMScheme (OracleComp spec₂) K₂ PK₂ SK₂ C₂)
  (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)

/-- The reductions' simulator configuration over the leg-2 anonymity oracles: leg-1 keys are
the reduction's own, and leg-2 decapsulation is a query to the anonymity oracle. -/
def anoCfg (keys₁ : Bool → PK₁ × SK₁) (pk₂ : Bool → PK₂) (chall : Option (C₁ × C₂))
    (fresh : Bool) : SimCfg (anonOracleSpec spec₂ C₂ K₂) PK₁ PK₂ C₁ C₂ K₁ K₂ where
  pk β := ((keys₁ β).1, pk₂ β)
  dec₁ β c := liftM (kem₁.decaps (keys₁ β).2 c)
  dec₂ β c := (query (spec := anonOracleSpec spec₂ C₂ K₂) (Sum.inr (β, c)) :
    OracleComp (anonOracleSpec spec₂ C₂ K₂) (Option K₂))
  chall := chall
  fresh := fresh

/-- The reductions' state after the pre-challenge phase. -/
structure RedState (St PK₁ SK₁ PK₂ C₁ C₂ K₁ K₂ K : Type) where
  /-- The hybrid adversary's state. -/
  aSt : St
  /-- The simulator state. -/
  sim : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K
  /-- The reduction's own leg-1 keys. -/
  keys₁ : Bool → PK₁ × SK₁
  /-- The leg-2 public keys of the two slots. -/
  pk₂ : Bool → PK₂

variable (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary)

/-- The reductions' pre-challenge phase: generate both leg-1 key pairs and run the hybrid
adversary's pre-challenge phase against the simulator. -/
noncomputable def anoPre (pk0 pk1 : PK₂) :
    OracleComp (anonOracleSpec spec₂ C₂ K₂) (RedState A.State PK₁ SK₁ PK₂ C₁ C₂ K₁ K₂ K) := do
  let a₀ ← (liftM kem₁.keygen : OracleComp (anonOracleSpec spec₂ C₂ K₂) (PK₁ × SK₁))
  let a₁ ← (liftM kem₁.keygen : OracleComp (anonOracleSpec spec₂ C₂ K₂) (PK₁ × SK₁))
  let r ← (simulateQ (simImpl (K := K) (spec₂ := spec₂)
      (anoCfg (spec₂ := spec₂) kem₁ (fun β => if β then a₁ else a₀)
        (fun β => if β then pk1 else pk0) none false))
    (A.preChallenge (a₀.1, pk0) (a₁.1, pk1))).run SimState.init
  pure ⟨r.1, r.2, fun β => if β then a₁ else a₀, fun β => if β then pk1 else pk0⟩

/-- The reductions' post-challenge phase: a leg-1 challenge ciphertext under the slot-0 key, a
fresh challenge key, and the hybrid adversary's post-challenge phase against the simulator with
fresh answers on the challenge's leg-2 ciphertext. -/
noncomputable def anoPost (s : RedState A.State PK₁ SK₁ PK₂ C₁ C₂ K₁ K₂ K) (c₂ : C₂) :
    OracleComp (anonOracleSpec spec₂ C₂ K₂) (Bool × SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) := do
  let c₁ ← (liftM (Prod.fst <$> kem₁.encaps (s.keys₁ false).1) :
    OracleComp (anonOracleSpec spec₂ C₂ K₂) C₁)
  let kStar ← (liftM ($ᵗ K : ProbComp K) : OracleComp (anonOracleSpec spec₂ C₂ K₂) K)
  (simulateQ (simImpl (K := K) (spec₂ := spec₂)
      (anoCfg (spec₂ := spec₂) kem₁ s.keys₁ s.pk₂ (some (c₁, c₂)) true))
    (A.postChallenge s.aSt (c₁, c₂) kStar)).run s.sim

/-- **`B_A`**, a ciphertext-only ANO-CCA adversary against leg 2. It generates its own leg-1
keys, runs the hybrid adversary against the simulator with a lazily sampled combiner table, leg-2
decapsulation through its oracle, fresh answers on the challenge's leg-2 ciphertext and a fresh
challenge key, and outputs the hybrid adversary's guess. -/
noncomputable def reductionB : ANO_CCA_Adversary spec₂ PK₂ C₂ K₂ where
  State := RedState A.State PK₁ SK₁ PK₂ C₁ C₂ K₁ K₂ K
  preChallenge := anoPre kem₁ kem₂ p₁ p₂ A
  postChallenge s c₂ := Prod.fst <$> anoPost kem₁ kem₂ p₁ p₂ A s c₂

/-- **`D_A`**, an unintended-key adversary against leg 2: the same simulation as `B_A`; it
outputs every leg-2 key the hybrid adversary fed the combiner together with the challenge's
leg-2 ciphertext. -/
noncomputable def reductionD : UKG_Adversary spec₂ PK₂ C₂ K₂ where
  State := RedState A.State PK₁ SK₁ PK₂ C₁ C₂ K₁ K₂ K
  pre := anoPre kem₁ kem₂ p₁ p₂ A
  guess s c₂ := (fun z => (z.2.dq.filter (fun x => x.1 = c₂)).map Prod.snd) <$>
    anoPost kem₁ kem₂ p₁ p₂ A s c₂

end reductions

section reductionsProbComp

variable (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) (p₁ : SK₁ → PK₁)
  (p₂ : SK₂ → PK₂)

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [SampleableType K] in
/-- A lifted public-randomness computation runs verbatim under an anonymity handler. -/
theorem simulateQ_anoImpl_liftM (D : QueryImpl ((Bool × C₂) →ₒ Option K₂) ProbComp) {α : Type}
    (pc : ProbComp α) :
    simulateQ ((HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)) + D)
      (liftM pc : OracleComp (anonOracleSpec unifSpec C₂ K₂) α) = pc := by
  rw [QueryImpl.simulateQ_add_liftM_left]
  exact QueryImpl.simulateQ_toQueryImpl pc

/-- Before the challenge, the reductions' simulator under an anonymity handler `D` is the
simulator of the key configuration with leg-2 decapsulation `dec₂`. -/
theorem mapStateTBase_anoCfg_pre (D : QueryImpl ((Bool × C₂) →ₒ Option K₂) ProbComp)
    (dec₂ : Bool → C₂ → ProbComp (Option K₂)) (hD : ∀ β c₂, D (β, c₂) = dec₂ β c₂)
    (fresh : Bool) (keys₁ : Bool → PK₁ × SK₁) (pk₂ : Bool → PK₂) :
    ((HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)) + D).mapStateTBase
        (simImpl (K := K) (spec₂ := unifSpec) (anoCfg kem₁ keys₁ pk₂ none fresh)) =
      simImpl (K := K) (spec₂ := unifSpec) (keyCfg kem₁ keys₁ pk₂ dec₂ none fresh) :=
  mapStateTBase_simImpl _ (fun pc => simulateQ_anoImpl_liftM D pc) _ _ rfl rfl rfl
    (fun _ _ => simulateQ_anoImpl_liftM D _) fun β c₂ _ =>
      (QueryImpl.simulateQ_add_query_right _ _ _).trans (hD β c₂)

/-- After the challenge, the same transport, given agreement off the challenge's leg-2
ciphertext. -/
theorem mapStateTBase_anoCfg_post (D : QueryImpl ((Bool × C₂) →ₒ Option K₂) ProbComp)
    (dec₂ : Bool → C₂ → ProbComp (Option K₂)) (cs₂ : C₂)
    (hD : ∀ β c₂, c₂ ≠ cs₂ → D (β, c₂) = dec₂ β c₂)
    (c₁ : C₁) (keys₁ : Bool → PK₁ × SK₁) (pk₂ : Bool → PK₂) :
    ((HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)) + D).mapStateTBase
        (simImpl (K := K) (spec₂ := unifSpec) (anoCfg kem₁ keys₁ pk₂ (some (c₁, cs₂)) true)) =
      simImpl (K := K) (spec₂ := unifSpec) (keyCfg kem₁ keys₁ pk₂ dec₂ (some (c₁, cs₂)) true) :=
  mapStateTBase_simImpl _ (fun pc => simulateQ_anoImpl_liftM D pc) _ _ rfl rfl rfl
    (fun _ _ => simulateQ_anoImpl_liftM D _) fun β c₂ h =>
      (QueryImpl.simulateQ_add_query_right _ _ _).trans (hD β c₂ fun e => h rfl (by rw [e]; rfl))

variable (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary)

/-- A whole pre-challenge run of the reductions' simulator under an anonymity handler. -/
theorem simulateQ_anoCfg_pre_run (D : QueryImpl ((Bool × C₂) →ₒ Option K₂) ProbComp)
    (dec₂ : Bool → C₂ → ProbComp (Option K₂)) (hD : ∀ β c₂, D (β, c₂) = dec₂ β c₂)
    (fresh : Bool) (keys₁ : Bool → PK₁ × SK₁) (pk₂ : Bool → PK₂) {α : Type}
    (oa : OracleComp (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) α)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    simulateQ ((HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)) + D)
        ((simulateQ (simImpl (K := K) (anoCfg kem₁ keys₁ pk₂ none fresh)) oa).run s) =
      (simulateQ (simImpl (K := K) (keyCfg kem₁ keys₁ pk₂ dec₂ none fresh)) oa).run s := by
  rw [← mapStateTBase_anoCfg_pre kem₁ D dec₂ hD]
  exact QueryImpl.simulateQ_mapStateTBase_run _ _ _ _

/-- A whole post-challenge run of the reductions' simulator under an anonymity handler. -/
theorem simulateQ_anoCfg_post_run (D : QueryImpl ((Bool × C₂) →ₒ Option K₂) ProbComp)
    (dec₂ : Bool → C₂ → ProbComp (Option K₂)) (cs₂ : C₂)
    (hD : ∀ β c₂, c₂ ≠ cs₂ → D (β, c₂) = dec₂ β c₂)
    (c₁ : C₁) (keys₁ : Bool → PK₁ × SK₁) (pk₂ : Bool → PK₂) {α : Type}
    (oa : OracleComp (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) α)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    simulateQ ((HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)) + D)
        ((simulateQ (simImpl (K := K) (anoCfg kem₁ keys₁ pk₂ (some (c₁, cs₂)) true)) oa).run s) =
      (simulateQ (simImpl (K := K) (keyCfg kem₁ keys₁ pk₂ dec₂ (some (c₁, cs₂)) true)) oa).run
        s := by
  rw [← mapStateTBase_anoCfg_post kem₁ D dec₂ cs₂ hD]
  exact QueryImpl.simulateQ_mapStateTBase_run _ _ _ _

/-- The reductions' pre-challenge phase under the anonymity game's pre-challenge handler. -/
theorem simulateQ_anoPre (sk0 sk1 : SK₂) (pk0 pk1 : PK₂) :
    simulateQ (anoPreChallengeImpl kem₂ sk0 sk1) (anoPre kem₁ kem₂ p₁ p₂ A pk0 pk1) =
      kem₁.keygen >>= fun a₀ => kem₁.keygen >>= fun a₁ =>
        (simulateQ (simImpl (K := K) (keyCfg kem₁ (fun β => if β then a₁ else a₀)
            (fun β => if β then pk1 else pk0)
            (fun β c => if β then kem₂.decaps sk1 c else kem₂.decaps sk0 c) none false))
          (A.preChallenge (a₀.1, pk0) (a₁.1, pk1))).run SimState.init >>= fun r =>
        pure ⟨r.1, r.2, fun β => if β then a₁ else a₀, fun β => if β then pk1 else pk0⟩ := by
  unfold anoPre anoPreChallengeImpl
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_anoImpl_liftM]
  refine bind_congr fun a₀ => bind_congr fun a₁ => ?_
  congr 1
  exact simulateQ_anoCfg_pre_run kem₁
    ⟨fun bc => if bc.1 then kem₂.decaps sk1 bc.2 else kem₂.decaps sk0 bc.2⟩
    (fun β c => if β then kem₂.decaps sk1 c else kem₂.decaps sk0 c) (fun _ _ => rfl) _ _ _ _ _

/-- The reductions' post-challenge phase under the anonymity game's post-challenge handler. -/
theorem simulateQ_anoPost (sk0 sk1 : SK₂) (cs₂ : C₂)
    (s : RedState A.State PK₁ SK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    simulateQ (anoPostChallengeImpl kem₂ sk0 sk1 cs₂) (anoPost kem₁ kem₂ p₁ p₂ A s cs₂) =
      (Prod.fst <$> kem₁.encaps (s.keys₁ false).1) >>= fun c₁ => ($ᵗ K : ProbComp K) >>=
        fun kStar => (simulateQ (simImpl (K := K) (keyCfg kem₁ s.keys₁ s.pk₂
            (fun β c => if β then kem₂.decaps sk1 c else kem₂.decaps sk0 c) (some (c₁, cs₂)) true))
          (A.postChallenge s.aSt (c₁, cs₂) kStar)).run s.sim := by
  unfold anoPost anoPostChallengeImpl
  simp only [simulateQ_bind, simulateQ_anoImpl_liftM]
  refine bind_congr fun c₁ => bind_congr fun kStar => ?_
  exact simulateQ_anoCfg_post_run kem₁
    ⟨fun bc => if bc.2 = cs₂ then return none
      else if bc.1 then kem₂.decaps sk1 bc.2 else kem₂.decaps sk0 bc.2⟩
    (fun β c => if β then kem₂.decaps sk1 c else kem₂.decaps sk0 c) cs₂
    (fun _ _ h => ite_eq_right h) _ _ _ _ _

end reductionsProbComp

/-! ### Support and query-count facts of the simulator -/

section simFacts

/-- One decapsulation query leaves `dq` unchanged; before the challenge it records its leg-2
ciphertext in `dpre`, after the challenge it leaves `dpre` unchanged. -/
theorem decapsQ_support_gen (cfg : SimCfg unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂) (β : Bool)
    (c : C₁ × C₂) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    ∀ z ∈ support ((decapsQ (K := K) cfg β c).run s),
      z.2.dq = s.dq ∧ (cfg.chall = none → z.2.dpre = c.2 :: s.dpre) ∧
        (cfg.chall ≠ none → z.2.dpre = s.dpre) := by
  intro z hz
  rcases hch : cfg.chall with _ | cs
  · rw [decapsQ_run_pre cfg hch] at hz
    simp only [support_bind, Set.mem_iUnion] at hz
    obtain ⟨a, -, b, -, hz⟩ := hz
    rcases a with _ | k₁ <;> rcases b with _ | k₂
    all_goals try
      (simp only [support_pure, Set.mem_singleton_iff] at hz
       subst hz
       exact ⟨rfl, fun _ => rfl, fun h => absurd rfl h⟩)
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    obtain ⟨h1, h2, -⟩ := roQuery_support (K := K) _ _ q hq
    exact ⟨h1, fun _ => h2, fun h => absurd rfl h⟩
  · have hne : (some cs : Option (C₁ × C₂)) ≠ none := Option.some_ne_none cs
    simp only [decapsQ, hch, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq, Option.map_some] at hz
    split_ifs at hz with h1 h2
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, fun h => absurd h hne, fun _ => rfl⟩
    · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, support_bind,
        Set.mem_iUnion] at hz
      obtain ⟨a, -, hz⟩ := hz
      rcases a with _ | k₁
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨rfl, fun h => absurd h hne, fun _ => rfl⟩
      · simp only [StateT.run_map, support_map, Set.mem_image] at hz
        obtain ⟨q, hq, rfl⟩ := hz
        obtain ⟨e1, e2, -⟩ := chalQuery_support (K := K) _ _ q hq
        exact ⟨e1, fun h => absurd h hne, fun _ => e2⟩
    · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, support_bind,
        Set.mem_iUnion] at hz
      obtain ⟨a, -, b, -, hz⟩ := hz
      rcases a with _ | k₁ <;> rcases b with _ | k₂
      all_goals try
        (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
         subst hz
         exact ⟨rfl, fun h => absurd h hne, fun _ => rfl⟩)
      simp only [StateT.run_map, support_map, Set.mem_image] at hz
      obtain ⟨q, hq, rfl⟩ := hz
      obtain ⟨e1, e2, -⟩ := roQuery_support (K := K) _ _ q hq
      exact ⟨e1, fun h => absurd h hne, fun _ => e2⟩

/-- One query to the simulator adds at most one direct query to `dq`, at most one leg-2
ciphertext to `dpre` (only for a decapsulation query), and none to `dpre` after the
challenge. -/
theorem simImpl_support_gen (cfg : SimCfg unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂)
    (t : (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).Domain)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    ∀ z ∈ support (((simImpl (K := K) (spec₂ := unifSpec) cfg) t).run s),
      (z.2.dq.length ≤ s.dq.length ∨
        ∃ x, t = Sum.inl (Sum.inr x) ∧ z.2.dq.length = s.dq.length + 1) ∧
      (z.2.dpre.length ≤ s.dpre.length ∨
        ∃ βc, t = Sum.inr βc ∧ z.2.dpre.length = s.dpre.length + 1) ∧
      (cfg.chall ≠ none → z.2.dpre = s.dpre) := by
  intro z hz
  rcases t with (n | x) | ⟨β, c⟩
  · rw [simImpl_unif_run] at hz
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, _, rfl⟩ := hz
    exact ⟨Or.inl le_rfl, Or.inl le_rfl, fun _ => rfl⟩
  · rw [simImpl_direct_run, directRO_run_eq] at hz
    obtain ⟨h1, h2, -⟩ := roQuery_support (K := K) x _ z hz
    refine ⟨Or.inr ⟨x, rfl, ?_⟩, Or.inl (le_of_eq (congrArg List.length h2)), fun _ => h2⟩
    rw [h1]
    rfl
  · rw [simImpl_decaps_run] at hz
    obtain ⟨h1, h2, h3⟩ := decapsQ_support_gen cfg β c s z hz
    refine ⟨Or.inl (le_of_eq (congrArg List.length h1)), ?_, h3⟩
    by_cases hch : cfg.chall = none
    · refine Or.inr ⟨(β, c), rfl, ?_⟩
      rw [h2 hch]
      rfl
    · exact Or.inl (le_of_eq (congrArg List.length (h3 hch)))

/-- A run of a computation with at most `n` queries satisfying `p`, where `p` holds of every
direct combiner query, adds at most `n` entries to `dq`. -/
theorem run_dq_length_le (cfg : SimCfg unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂) {α : Type}
    {oa : OracleComp (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) α} {n : ℕ}
    {p : (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).Domain → Prop} [DecidablePred p]
    (hq : IsQueryBoundP oa p n) (hp : ∀ x, p (Sum.inl (Sum.inr x)))
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    ∀ z ∈ support ((simulateQ (simImpl (K := K) cfg) oa).run s),
      z.2.dq.length ≤ s.dq.length + n :=
  len_le_of_isQueryBoundP (simImpl (K := K) cfg) (fun s => s.dq.length) p
    (fun t s z hz => by
      rcases (simImpl_support_gen cfg t s z hz).1 with h | ⟨x, rfl, h⟩
      · exact h.trans (Nat.le_add_right _ _)
      · simp only [hp x, ↓reduceIte]
        exact le_of_eq h) hq s

/-- A run of a computation with at most `n` queries satisfying `p`, where `p` holds of every
decapsulation query, adds at most `n` entries to `dpre`. -/
theorem run_dpre_length_le (cfg : SimCfg unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂) {α : Type}
    {oa : OracleComp (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) α} {n : ℕ}
    {p : (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).Domain → Prop} [DecidablePred p]
    (hq : IsQueryBoundP oa p n) (hp : ∀ βc, p (Sum.inr βc))
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    ∀ z ∈ support ((simulateQ (simImpl (K := K) cfg) oa).run s),
      z.2.dpre.length ≤ s.dpre.length + n :=
  len_le_of_isQueryBoundP (simImpl (K := K) cfg) (fun s => s.dpre.length) p
    (fun t s z hz => by
      rcases (simImpl_support_gen cfg t s z hz).2.1 with h | ⟨βc, rfl, h⟩
      · exact h.trans (Nat.le_add_right _ _)
      · simp only [hp βc, ↓reduceIte]
        exact le_of_eq h) hq s

/-- After the challenge, a run leaves `dpre` unchanged. -/
theorem run_dpre_eq (cfg : SimCfg unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂) (hch : cfg.chall ≠ none)
    {α : Type} (oa : OracleComp (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) α)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    ∀ z ∈ support ((simulateQ (simImpl (K := K) cfg) oa).run s), z.2.dpre = s.dpre :=
  OracleComp.simulateQ_run_preservesInv _ (fun s' => s'.dpre = s.dpre)
    (fun t s' hs' z hz => ((simImpl_support_gen cfg t s' z hz).2.2 hch).trans hs') oa s rfl

end simFacts

/-! ### Probability helpers -/

section probHelpers

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [SampleableType K]

theorem evalDistEq_bind_const {α β : Type} (mx : ProbComp α) (my : ProbComp β) :
    (mx >>= fun _ => my) =ᵈ my :=
  evalDistEq_iff_evalDist_eq.2
    (letI : MeasurableSpace β := ⊤; OracleComp.evalDist_bind_const mx my)

theorem evalDistEq_map_const {α β : Type} (mx : ProbComp α) (f : α → β) (v : β)
    (h : ∀ a ∈ support mx, f a = v) : (f <$> mx) =ᵈ (pure v : ProbComp β) := by
  have h1 : RelTriple mx (pure () : ProbComp Unit)
      (fun a u => EqRel β (f a) ((fun _ : Unit => v) u)) :=
    relTriple_post_mono (relTriple_prod (P := fun a => f a = v) (Q := fun _ => True) h
      fun _ _ => trivial) fun _ _ hh => hh.1
  have h2 := relTriple_map (R := EqRel β) (f := f) (g := fun _ : Unit => v) h1
  rw [map_pure] at h2
  exact evalDistEq_of_relTriple_eqRel h2

theorem evalDistEq_of_support_const {β : Type} (mx : ProbComp β) (v : β)
    (h : ∀ a ∈ support mx, a = v) : mx =ᵈ (pure v : ProbComp β) := by
  have := evalDistEq_map_const mx id v h
  rwa [id_map] at this

/-- An event determined on every branch by the first computation's output. -/
theorem prEvent_bind_of_support {α β : Type} (oa : ProbComp α) (f : α → ProbComp β)
    (p : α → Prop) (q : β → Prop) (h : ∀ a ∈ support oa, ∀ b ∈ support (f a), q b = p a) :
    Pr{let b ← oa >>= f}[q b] = Pr{let a ← oa}[p a] := by
  have hrel : RelTriple (oa >>= fun a => q <$> f a)
      (oa >>= fun a => (pure (p a) : ProbComp Prop)) (EqRel Prop) :=
    relTriple_bind_same oa fun a ha =>
      relTriple_eqRel_of_evalDistEq (evalDistEq_map_const (f a) q (p a) (h a ha))
  have := (evalDistEq_of_relTriple_eqRel hrel).prEvent_eq (fun x => x)
  simpa only [map_bind, id_map', bind_pure_comp] using this

theorem prEvent_eq_zero_of_support {α : Type} (mx : ProbComp α) (p : α → Prop)
    (h : ∀ x ∈ support mx, ¬ p x) : Pr{let x ← mx}[p x] = 0 :=
  le_antisymm ((prEvent_mono_of_support mx p (fun _ => False) fun x hx hp => h x hx hp).trans
    (le_of_eq (prEvent_false mx))) bot_le

/-- Union bound over a list of target values. -/
theorem prEvent_mem_list_le {α β : Type} (mx : ProbComp α) (f : α → β) (γ : ℝ≥0∞)
    (h : ∀ c, Pr{let x ← mx}[f x = c] ≤ γ) (L : List β) :
    Pr{let x ← mx}[f x ∈ L] ≤ L.length * γ := by
  induction L with
  | nil =>
    rw [prEvent_eq_zero_of_support mx _ fun x _ hx => List.not_mem_nil hx]
    exact bot_le
  | cons c L ih =>
    calc Pr{let x ← mx}[f x ∈ c :: L] ≤ Pr{let x ← mx}[f x = c ∨ f x ∈ L] :=
          prEvent_mono_of_support mx _ _ fun x _ hx => List.mem_cons.1 hx
      _ ≤ Pr{let x ← mx}[f x = c] + Pr{let x ← mx}[f x ∈ L] := prEvent_or_le _ _ _
      _ ≤ γ + L.length * γ := add_le_add (h c) ih
      _ = ((c :: L).length : ℝ≥0∞) * γ := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring

end probHelpers

/-! ### The reductions' games and the bad events -/

section badEvents

variable (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) (p₁ : SK₁ → PK₁)
  (p₂ : SK₂ → PK₂) (d₁ : SK₁ → C₁ → Option K₁) (d₂ : SK₂ → C₂ → K₂)
  (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary)

/-- Every outcome of the simulation game after key generation carries those keys. -/
theorem simBody_support (a₀ : PK₁ × SK₁) (b₀ : PK₂ × SK₂) (a₁ : PK₁ × SK₁) (b₁ : PK₂ × SK₂) :
    ∀ r ∈ support (simBody kem₁ kem₂ p₁ p₂ A a₀ b₀ a₁ b₁),
      r.keys₁ = (fun β => if β then a₁ else a₀) ∧ r.keys₂ = (fun β => if β then b₁ else b₀) := by
  intro r hr
  unfold simBody at hr
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hr
  exact ⟨rfl, rfl⟩

/-- Under the query bounds, every outcome of the simulation game after key generation records at
most `qPre + qPost` direct combiner queries. -/
theorem simBody_dq_length_le {qPre qPost qDpre : ℕ}
    (hq : MakesAtMostCombinerQueries kem₁ kem₂ p₁ p₂ A qPre qPost qDpre)
    (a₀ : PK₁ × SK₁) (b₀ : PK₂ × SK₂) (a₁ : PK₁ × SK₁) (b₁ : PK₂ × SK₂) :
    ∀ r ∈ support (simBody kem₁ kem₂ p₁ p₂ A a₀ b₀ a₁ b₁), r.sim.dq.length ≤ qPre + qPost := by
  intro r hr
  unfold simBody at hr
  rw [mem_support_bind_iff] at hr
  obtain ⟨r', hr', hr⟩ := hr
  rw [mem_support_bind_iff] at hr
  obtain ⟨b, -, hr⟩ := hr
  rw [mem_support_bind_iff] at hr
  obtain ⟨e₂, -, hr⟩ := hr
  rw [mem_support_bind_iff] at hr
  obtain ⟨c₁, -, hr⟩ := hr
  rw [mem_support_bind_iff] at hr
  obtain ⟨kStar, -, hr⟩ := hr
  rw [mem_support_bind_iff] at hr
  obtain ⟨z, hz, hr⟩ := hr
  rw [support_pure, Set.mem_singleton_iff] at hr
  subst hr
  have h1 := run_dq_length_le _ (hq.1 _ _) (fun _ => rfl) _ r' hr'
  have h2 := run_dq_length_le _ (hq.2.2 _ _ _) (fun _ => rfl) _ z hz
  simp only [SimState.init, List.length_nil, zero_add] at h1
  exact h2.trans (Nat.add_le_add_right h1 _)

/-- **Step 3, the ciphertext-only term.** The anonymity game of `B_A` is the win bit of the
simulation game. -/
theorem anoGame_reductionB :
    ANO_CCA_Game kem₂ ProbCompRuntime.probComp (reductionB kem₁ kem₂ p₁ p₂ A) =
      𝒟[HybRun.win <$> gameSim kem₁ kem₂ p₁ p₂ A] := by
  simp only [gameSim, map_bind]
  rw [evalDist_perm₄]
  unfold ANO_CCA_Game
  rw [ProbCompRuntime.probComp_evalDist]
  congr 1
  refine bind_congr fun x0 => ?_
  rcases x0 with ⟨pk0, sk0⟩
  dsimp only
  refine bind_congr fun x1 => ?_
  rcases x1 with ⟨pk1, sk1⟩
  dsimp only
  simp only [reductionB, simulateQ_anoPre, simulateQ_map, bind_assoc, pure_bind,
    ProbCompRuntime.probComp_liftProbComp]
  refine bind_congr fun a₀ => bind_congr fun a₁ => ?_
  unfold simBody
  simp only [map_bind]
  refine bind_congr fun r => bind_congr fun b => bind_congr fun e => ?_
  rcases e with ⟨c₂, k₂⟩
  simp only [simulateQ_anoPost, Bool.false_eq_true, ↓reduceIte, map_bind, bind_map_left,
    bind_assoc, map_pure, HybRun.win]

/-- The unintended-key game of `D_A` is an event of the simulation game. -/
theorem ukgGame_reductionD (hd₂ : DecapsFn kem₂ (fun sk c => some (d₂ sk c))) (q : ℕ) :
    𝒟[UKG_Game kem₂ ProbCompRuntime.probComp q (reductionD kem₁ kem₂ p₁ p₂ A)] =
      𝒟[(fun r : HybRun PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K =>
        decide ((((r.sim.dq.filter (fun x : C₂ × K₂ => x.1 = r.c₂s)).map Prod.snd).length ≤ q ∧
          ∃ k ∈ (r.sim.dq.filter (fun x : C₂ × K₂ => x.1 = r.c₂s)).map Prod.snd,
            some (d₂ (r.keys₂ (!r.b)).2 r.c₂s) = some k))) <$>
        gameSim kem₁ kem₂ p₁ p₂ A] := by
  have hd₂' : ∀ sk c, kem₂.decaps sk c = pure (some (d₂ sk c)) := hd₂
  simp only [gameSim, map_bind]
  rw [evalDist_perm₄]
  congr 1
  unfold UKG_Game
  refine bind_congr fun x0 => ?_
  rcases x0 with ⟨pk0, sk0⟩
  dsimp only
  refine bind_congr fun x1 => ?_
  rcases x1 with ⟨pk1, sk1⟩
  dsimp only
  simp only [reductionD, simulateQ_anoPre, simulateQ_map, bind_assoc, pure_bind,
    ProbCompRuntime.probComp_liftProbComp]
  refine bind_congr fun a₀ => bind_congr fun a₁ => ?_
  unfold simBody
  simp only [map_bind]
  refine bind_congr fun r => bind_congr fun b => bind_congr fun e => ?_
  rcases e with ⟨c₂, k₂⟩
  cases b <;> simp only [simulateQ_anoPost, hd₂', Bool.false_eq_true, ↓reduceIte, Bool.not_false,
    Bool.not_true, map_bind, bind_map_left, bind_assoc, pure_bind, map_pure]

omit [DecidableEq K₂] in
/-- The unintended-key value is in a guess list exactly when its pair was queried. -/
theorem mem_guesses_iff (dq : List (C₂ × K₂)) (c : C₂) (k : K₂) :
    (∃ k' ∈ (dq.filter (fun x => x.1 = c)).map Prod.snd, some k = some k') ↔ (c, k) ∈ dq := by
  constructor
  · rintro ⟨k', hk', he⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hk'
    obtain ⟨hy1, hy2⟩ := List.mem_filter.1 hy
    have hc : y.1 = c := of_decide_eq_true hy2
    rw [Option.some.injEq] at he
    rw [he, ← hc]
    exact hy1
  · intro h
    exact ⟨k, List.mem_map.2 ⟨(c, k), List.mem_filter.2 ⟨h, decide_eq_true rfl⟩, rfl⟩, rfl⟩

/-- **The unintended-key term.** -/
theorem prEvent_hitOther_eq {qPre qPost qDpre : ℕ}
    (hq : MakesAtMostCombinerQueries kem₁ kem₂ p₁ p₂ A qPre qPost qDpre)
    (hd₂ : DecapsFn kem₂ (fun sk c => some (d₂ sk c))) :
    Pr{let r ← gameSim kem₁ kem₂ p₁ p₂ A}[r.hitOther d₂] =
      ENNReal.ofReal (UKG_Advantage kem₂ ProbCompRuntime.probComp (qPre + qPost)
        (reductionD kem₁ kem₂ p₁ p₂ A)) := by
  unfold UKG_Advantage
  rw [ProbCompRuntime.probComp_evalDist, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ukgGame_reductionD kem₁ kem₂ p₁ p₂ d₂ A hd₂, evalDist_win_true]
  refine prEvent_congr_of_support _ _ _ fun r hr => ?_
  unfold gameSim at hr
  rw [mem_support_bind_iff] at hr
  obtain ⟨a₀, -, hr⟩ := hr
  rw [mem_support_bind_iff] at hr
  obtain ⟨b₀, -, hr⟩ := hr
  rw [mem_support_bind_iff] at hr
  obtain ⟨a₁, -, hr⟩ := hr
  rw [mem_support_bind_iff] at hr
  obtain ⟨b₁, -, hr⟩ := hr
  have hlen := simBody_dq_length_le kem₁ kem₂ p₁ p₂ A hq a₀ b₀ a₁ b₁ r hr
  have hlen' : ((r.sim.dq.filter (fun x : C₂ × K₂ => x.1 = r.c₂s)).map Prod.snd).length ≤
      qPre + qPost := by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans hlen
  rw [decide_eq_true_iff, mem_guesses_iff]
  exact ⟨fun h => ⟨hlen', h⟩, fun h => h.2⟩

/-- **The key-collision term.** -/
theorem prEvent_keyEq_eq :
    Pr{let r ← gameSim kem₁ kem₂ p₁ p₂ A}[r.keyEq] = keyCollisionProb kem₁ kem₂ := by
  have h : gameSim kem₁ kem₂ p₁ p₂ A = (do
      let a₀ ← kem₁.keygen
      let b₀ ← kem₂.keygen
      let a₁ ← kem₁.keygen
      let b₁ ← kem₂.keygen
      pure (a₀, b₀, a₁, b₁)) >>= fun t =>
        simBody kem₁ kem₂ p₁ p₂ A t.1 t.2.1 t.2.2.1 t.2.2.2 := by
    simp only [gameSim, bind_assoc, pure_bind]
  rw [h, prEvent_bind_of_support _ _ (fun t => t.1.1 = t.2.2.1.1 ∧ t.2.1.1 = t.2.2.2.1)]
  · simp only [keyCollisionProb, map_bind, bind_pure_comp, Functor.map_map]
  · intro t _ r hr
    obtain ⟨hk1, hk2⟩ := simBody_support kem₁ kem₂ p₁ p₂ A _ _ _ _ r hr
    simp only [HybRun.keyEq, hk1, hk2, Bool.false_eq_true, ↓reduceIte]

/-- **The pre-challenge hit term.** -/
theorem prEvent_preHit_le {qPre qPost qDpre : ℕ} {γ : ℝ≥0∞}
    (hq : MakesAtMostCombinerQueries kem₁ kem₂ p₁ p₂ A qPre qPost qDpre)
    (hγ : CtSpread kem₂ γ) :
    Pr{let r ← gameSim kem₁ kem₂ p₁ p₂ A}[r.preHit] ≤ qDpre * γ := by
  unfold gameSim
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun a₀ _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun b₀ hb₀ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun a₁ _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun b₁ hb₁ => ?_
  unfold simBody
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun r hr => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun b _ => ?_
  refine (prEvent_bind_le_prEvent_of_support _ _ (fun e => e.1 ∈ r.2.dpre) _ ?_).trans ?_
  · intro e _ he
    refine prEvent_eq_zero_of_support _ _ fun r' hr' hhit => he ?_
    rw [mem_support_bind_iff] at hr'
    obtain ⟨c₁, -, hr'⟩ := hr'
    rw [mem_support_bind_iff] at hr'
    obtain ⟨kStar, -, hr'⟩ := hr'
    rw [mem_support_bind_iff] at hr'
    obtain ⟨z, hz, hr'⟩ := hr'
    rw [support_pure, Set.mem_singleton_iff] at hr'
    subst hr'
    have hd := run_dpre_eq _ (Option.some_ne_none _) _ _ z hz
    simp only [HybRun.preHit] at hhit
    rwa [hd] at hhit
  · have hlen := run_dpre_length_le _ (hq.2.1 _ _) (fun _ => rfl) _ r hr
    simp only [SimState.init, List.length_nil, zero_add] at hlen
    have hks : (if b then b₁.1 else b₀.1, if b then b₁.2 else b₀.2) ∈ support kem₂.keygen := by
      cases b
      · exact hb₀
      · exact hb₁
    refine (prEvent_mem_list_le _ Prod.fst γ (hγ _ _ hks) _).trans ?_
    gcongr

/-- The challenge's leg-2 key pair and encapsulation in the simulation game are an honest key
pair and an honest encapsulation under it. -/
theorem map_gameSim_keyEncaps :
    (fun r : HybRun PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K => (r.keys₂ r.b, (r.c₂s, r.k₂s))) <$>
        gameSim kem₁ kem₂ p₁ p₂ A =ᵈ
      (do let k ← kem₂.keygen; let e ← kem₂.encaps k.1; pure (k, e)) := by
  refine evalDistEq_of_relTriple_eqRel ?_
  -- drop everything after the leg-2 encapsulation, then the pre-challenge phase
  have hbody : ∀ a₀ b₀ a₁ b₁,
      RelTriple ((fun r : HybRun PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K =>
          (r.keys₂ r.b, (r.c₂s, r.k₂s))) <$> simBody kem₁ kem₂ p₁ p₂ A a₀ b₀ a₁ b₁)
        (($ᵗ Bool : ProbComp Bool) >>= fun b => kem₂.encaps (if b then b₁.1 else b₀.1) >>=
          fun e => pure (if b then b₁ else b₀, e)) (EqRel _) := by
    intro a₀ b₀ a₁ b₁
    unfold simBody
    simp only [map_bind, map_pure]
    refine relTriple_trans_eqRel (relTriple_bind_same _ fun r _ =>
      (?_ : RelTriple _ (($ᵗ Bool : ProbComp Bool) >>= fun b =>
        kem₂.encaps (if b then b₁.1 else b₀.1) >>= fun e => pure (if b then b₁ else b₀, e))
        (EqRel _))) (relTriple_eqRel_of_evalDistEq (evalDistEq_bind_const _ _))
    refine relTriple_bind_same _ fun b _ => relTriple_bind_same _ fun e _ =>
      relTriple_eqRel_of_evalDistEq (evalDistEq_of_support_const _ _ fun x hx => ?_)
    rw [mem_support_bind_iff] at hx
    obtain ⟨c₁, -, hx⟩ := hx
    rw [mem_support_bind_iff] at hx
    obtain ⟨kStar, -, hx⟩ := hx
    rw [mem_support_bind_iff] at hx
    obtain ⟨z, -, hx⟩ := hx
    rw [support_pure, Set.mem_singleton_iff] at hx
    subst hx
    rcases e with ⟨c, k⟩
    cases b <;> rfl
  unfold gameSim
  simp only [map_bind]
  refine relTriple_trans_eqRel (relTriple_bind_same _ fun a₀ _ => relTriple_bind_same _
    fun b₀ _ => relTriple_bind_same _ fun a₁ _ => relTriple_bind_same _ fun b₁ _ =>
      hbody a₀ b₀ a₁ b₁) ?_
  -- drop the unused leg-1 keys
  refine relTriple_trans_eqRel (relTriple_eqRel_of_evalDistEq (evalDistEq_bind_const _ _)) ?_
  refine relTriple_trans_eqRel (relTriple_bind_same _ fun b₀ _ =>
    relTriple_eqRel_of_evalDistEq (evalDistEq_bind_const _ _)) ?_
  -- draw the hidden bit first
  refine relTriple_trans_eqRel (relTriple_bind_same _ fun b₀ _ =>
    relTriple_bind_bind_swap_eqRel) ?_
  refine relTriple_trans_eqRel relTriple_bind_bind_swap_eqRel ?_
  refine relTriple_trans_eqRel (relTriple_bind_same _ fun b _ => ?_)
    (relTriple_eqRel_of_evalDistEq (evalDistEq_bind_const ($ᵗ Bool : ProbComp Bool) _))
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact relTriple_bind_same _ fun b₀ _ =>
      relTriple_eqRel_of_evalDistEq (evalDistEq_bind_const _ _)
  · simp only [↓reduceIte]
    exact relTriple_eqRel_of_evalDistEq (evalDistEq_bind_const _ _)

/-- **The correctness-failure event.** In the simulation game the challenge key fails to
decapsulate to itself with exactly the leg-2 correctness-failure probability. -/
theorem prEvent_decFail_eq (hd₂ : DecapsFn kem₂ (fun sk c => some (d₂ sk c))) :
    Pr{let r ← gameSim kem₁ kem₂ p₁ p₂ A}[r.decFail d₂] =
      𝒟[kem₂.correctnessExperiment] {false} := by
  have hd₂' : ∀ sk c, kem₂.decaps sk c = pure (some (d₂ sk c)) := hd₂
  have h1 := (map_gameSim_keyEncaps kem₁ kem₂ p₁ p₂ A).prEvent_eq
    (fun x => d₂ x.1.2 x.2.1 ≠ x.2.2)
  simp only [Functor.map_map] at h1
  calc Pr{let r ← gameSim kem₁ kem₂ p₁ p₂ A}[r.decFail d₂] = _ := h1
    _ = Pr{let x ← kem₂.correctnessExperiment}[x = false] := by
        unfold KEMScheme.correctnessExperiment
        simp only [hd₂', map_bind, map_pure, pure_bind]
        congr 1
        refine bind_congr fun x => ?_
        rcases x with ⟨pk, sk⟩
        dsimp only
        refine bind_congr fun y => ?_
        rcases y with ⟨c, k⟩
        dsimp only
        simp only [Option.some.injEq, decide_eq_false_iff_not]
    _ = 𝒟[kem₂.correctnessExperiment] {false} := prEvent_eq_evalDist_singleton _ _

/-- **The correctness-failure term.** In the simulation game the challenge key fails to
decapsulate to itself with probability at most the leg-2 correctness error `δ₂`. -/
theorem prEvent_decFail_le {δ₂ : ℝ≥0∞} (hd₂ : DecapsFn kem₂ (fun sk c => some (d₂ sk c)))
    (hδ : CorrectnessError kem₂ δ₂) :
    Pr{let r ← gameSim kem₁ kem₂ p₁ p₂ A}[r.decFail d₂] ≤ δ₂ :=
  (prEvent_decFail_eq kem₁ kem₂ p₁ p₂ d₂ A hd₂).trans_le hδ

end badEvents

/-! ### The IND-CCA reduction for the challenge-key hit -/

section indCCA

/-- The oracle world of a leg-2 IND-CCA adversary: the second leg's oracle `spec₂` and
decapsulation. -/
abbrev IndSpec {ι₂ : Type} (spec₂ : OracleSpec ι₂) (C₂ K₂ : Type) := spec₂ + (C₂ →ₒ Option K₂)

variable {ι₂ : Type} {spec₂ : OracleSpec ι₂} [MonadLiftT ProbComp (OracleComp spec₂)]
  (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEMScheme (OracleComp spec₂) K₂ PK₂ SK₂ C₂)
  (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)

/-- The IND-CCA reduction's simulator configuration: slot `slot` carries the challenge public
key and its leg-2 decapsulation goes to the IND-CCA oracle; the other slot uses the reduction's
own leg-2 secret key. -/
def indCfg (keys₁ : Bool → PK₁ × SK₁) (pk₂ : Bool → PK₂) (slot : Bool) (skO : SK₂)
    (chall : Option (C₁ × C₂)) (fresh : Bool) :
    SimCfg (IndSpec spec₂ C₂ K₂) PK₁ PK₂ C₁ C₂ K₁ K₂ where
  pk β := ((keys₁ β).1, pk₂ β)
  dec₁ β c := liftM (kem₁.decaps (keys₁ β).2 c)
  dec₂ β c := if β = slot then
      (query (spec := IndSpec spec₂ C₂ K₂) (Sum.inr c) :
        OracleComp (IndSpec spec₂ C₂ K₂) (Option K₂))
    else liftM (kem₂.decaps skO c)
  chall := chall
  fresh := fresh

variable [SampleableType K₂] (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary)

/-- The IND-CCA reduction's pre-challenge phase: a uniform slot for the challenge key, both
leg-1 key pairs and the other slot's leg-2 key pair, and the hybrid adversary's pre-challenge
phase against the simulator. -/
noncomputable def indPre (pk : PK₂) :
    OracleComp (IndSpec spec₂ C₂ K₂)
      (RedState A.State PK₁ SK₁ PK₂ C₁ C₂ K₁ K₂ K × Bool × SK₂) := do
  let slot ← (liftM ($ᵗ Bool : ProbComp Bool) : OracleComp (IndSpec spec₂ C₂ K₂) Bool)
  let a₀ ← (liftM kem₁.keygen : OracleComp (IndSpec spec₂ C₂ K₂) (PK₁ × SK₁))
  let a₁ ← (liftM kem₁.keygen : OracleComp (IndSpec spec₂ C₂ K₂) (PK₁ × SK₁))
  let o ← (liftM kem₂.keygen : OracleComp (IndSpec spec₂ C₂ K₂) (PK₂ × SK₂))
  let r ← (simulateQ (simImpl (K := K) (spec₂ := spec₂)
      (indCfg kem₁ kem₂ (fun β => if β then a₁ else a₀)
        (fun β => if β = slot then pk else o.1) slot o.2 none false))
    (A.preChallenge (a₀.1, if false = slot then pk else o.1)
      (a₁.1, if true = slot then pk else o.1))).run SimState.init
  pure (⟨r.1, r.2, fun β => if β then a₁ else a₀, fun β => if β = slot then pk else o.1⟩,
    slot, o.2)

/-- The IND-CCA reduction's post-challenge phase: a leg-1 challenge ciphertext under the slot-0
key, a fresh challenge key, the hybrid adversary's post-challenge phase with fresh answers on
the challenge's leg-2 ciphertext, and the verdict whether it queried the combiner at the
challenge's leg-2 ciphertext with the key under test. -/
noncomputable def indPost (s : RedState A.State PK₁ SK₁ PK₂ C₁ C₂ K₁ K₂ K × Bool × SK₂)
    (c₂ : C₂) (k : K₂) : OracleComp (IndSpec spec₂ C₂ K₂) Bool := do
  let c₁ ← (liftM (Prod.fst <$> kem₁.encaps (s.1.keys₁ false).1) :
    OracleComp (IndSpec spec₂ C₂ K₂) C₁)
  let kStar ← (liftM ($ᵗ K : ProbComp K) : OracleComp (IndSpec spec₂ C₂ K₂) K)
  let z ← (simulateQ (simImpl (K := K) (spec₂ := spec₂)
      (indCfg kem₁ kem₂ s.1.keys₁ s.1.pk₂ s.2.1 s.2.2 (some (c₁, c₂)) true))
    (A.postChallenge s.1.aSt (c₁, c₂) kStar)).run s.1.sim
  pure (decide ((c₂, k) ∈ z.2.dq))

/-- **`C_A`**, an IND-CCA adversary against leg 2. It places the challenge public key at a
uniform slot, generates the other slot's leg-2 key pair and both leg-1 key pairs, runs the
hybrid adversary against the fresh-answer simulator (leg-2 decapsulation of the challenge slot
through the IND-CCA oracle), and outputs whether the hybrid adversary queried the combiner at
the challenge's leg-2 ciphertext with the key under test. -/
noncomputable def reductionC : kem₂.IND_CCA_Adversary where
  State := RedState A.State PK₁ SK₁ PK₂ C₁ C₂ K₁ K₂ K × Bool × SK₂
  preChallenge := indPre kem₁ kem₂ p₁ p₂ A
  postChallenge := indPost kem₁ kem₂ p₁ p₂ A

end indCCA

section indCCAProbComp

variable (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) (p₁ : SK₁ → PK₁)
  (p₂ : SK₂ → PK₂)

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [SampleableType K] in
/-- A lifted public-randomness computation runs verbatim under an IND-CCA handler. -/
theorem simulateQ_indImpl_liftM (D : QueryImpl (C₂ →ₒ Option K₂) ProbComp) {α : Type}
    (pc : ProbComp α) :
    simulateQ (QueryImpl.add unifSpec.passthrough D)
      (liftM pc : OracleComp (IndSpec unifSpec C₂ K₂) α) = pc := by
  rw [QueryImpl.add_eq_hAdd, QueryImpl.simulateQ_add_liftM_left, QueryImpl.liftTarget_self,
    simulateQ_id']

/-- The IND-CCA reduction's simulator, transported along an IND-CCA handler `D` that agrees with
decapsulation under `sk` off the challenge's leg-2 ciphertext. -/
theorem mapStateTBase_indCfg (D : QueryImpl (C₂ →ₒ Option K₂) ProbComp) (sk skO : SK₂)
    (slot : Bool) (chall : Option (C₁ × C₂)) (fresh : Bool)
    (hD : ∀ c₂, (fresh = true → chall.map Prod.snd ≠ some c₂) → D c₂ = kem₂.decaps sk c₂)
    (keys₁ : Bool → PK₁ × SK₁) (pk₂ : Bool → PK₂) :
    (QueryImpl.add unifSpec.passthrough D).mapStateTBase
        (simImpl (K := K) (spec₂ := unifSpec) (indCfg kem₁ kem₂ keys₁ pk₂ slot skO chall fresh)) =
      simImpl (K := K) (spec₂ := unifSpec) (keyCfg kem₁ keys₁ pk₂
        (fun β c => if β = slot then kem₂.decaps sk c else kem₂.decaps skO c) chall fresh) :=
  mapStateTBase_simImpl _ (fun pc => simulateQ_indImpl_liftM D pc) _ _ rfl rfl rfl
    (fun _ _ => simulateQ_indImpl_liftM D _) fun β c₂ h => by
      dsimp only [indCfg, keyCfg]
      split_ifs
      · rw [QueryImpl.add_eq_hAdd]
        exact (QueryImpl.simulateQ_add_query_right _ _ _).trans (hD c₂ h)
      · exact simulateQ_indImpl_liftM D _

/-- A whole run of the IND-CCA reduction's simulator under an IND-CCA handler. -/
theorem simulateQ_indCfg_run (D : QueryImpl (C₂ →ₒ Option K₂) ProbComp) (sk skO : SK₂)
    (slot : Bool) (chall : Option (C₁ × C₂)) (fresh : Bool)
    (hD : ∀ c₂, (fresh = true → chall.map Prod.snd ≠ some c₂) → D c₂ = kem₂.decaps sk c₂)
    (keys₁ : Bool → PK₁ × SK₁) (pk₂ : Bool → PK₂) {α : Type}
    (oa : OracleComp (HybridOracleSpec unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K) α)
    (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) :
    simulateQ (QueryImpl.add unifSpec.passthrough D)
        ((simulateQ (simImpl (K := K) (indCfg kem₁ kem₂ keys₁ pk₂ slot skO chall fresh)) oa).run
          s) =
      (simulateQ (simImpl (K := K) (keyCfg kem₁ keys₁ pk₂
        (fun β c => if β = slot then kem₂.decaps sk c else kem₂.decaps skO c) chall fresh)) oa).run
        s := by
  rw [← mapStateTBase_indCfg kem₁ kem₂ D sk skO slot chall fresh hD]
  exact QueryImpl.simulateQ_mapStateTBase_run _ _ _ _

variable [SampleableType K₂] (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary)

omit [SampleableType K₂] in
/-- `C_A`'s pre-challenge phase under the IND-CCA decapsulation oracle: the simulation game's
pre-challenge phase with the key under test at a uniform slot. -/
theorem simulateQ_indPre (sk : SK₂) (pk : PK₂) :
    simulateQ (kem₂.IND_CCA_preChallengeImpl sk) (indPre kem₁ kem₂ p₁ p₂ A pk) =
      ($ᵗ Bool : ProbComp Bool) >>= fun slot => kem₁.keygen >>= fun a₀ =>
        kem₁.keygen >>= fun a₁ => kem₂.keygen >>= fun o =>
        (simulateQ (simImpl (K := K) (keyCfg kem₁ (fun β => if β then a₁ else a₀)
            (fun β => if β = slot then pk else o.1)
            (fun β c => if β = slot then kem₂.decaps sk c else kem₂.decaps o.2 c) none false))
          (A.preChallenge (a₀.1, if false = slot then pk else o.1)
            (a₁.1, if true = slot then pk else o.1))).run SimState.init >>= fun r =>
        pure (⟨r.1, r.2, fun β => if β then a₁ else a₀, fun β => if β = slot then pk else o.1⟩,
          slot, o.2) := by
  unfold indPre KEMScheme.IND_CCA_preChallengeImpl KEMScheme.IND_CCA_oracleSpec
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_indImpl_liftM]
  refine bind_congr fun slot => bind_congr fun a₀ => bind_congr fun a₁ =>
    bind_congr fun o => ?_
  congr 1
  exact simulateQ_indCfg_run kem₁ kem₂ ⟨kem₂.decaps sk⟩ sk o.2 slot none false
    (fun _ _ => rfl) _ _ _ _

omit [SampleableType K₂] in
/-- `C_A`'s post-challenge phase under the IND-CCA decapsulation oracle: the simulation game's
post-challenge phase, with the leg-2 challenge ciphertext answered fresh. -/
theorem simulateQ_indPost (sk : SK₂) (cs : C₂)
    (s : RedState A.State PK₁ SK₁ PK₂ C₁ C₂ K₁ K₂ K × Bool × SK₂) (k : K₂) :
    simulateQ (kem₂.IND_CCA_postChallengeImpl sk cs) (indPost kem₁ kem₂ p₁ p₂ A s cs k) =
      (Prod.fst <$> kem₁.encaps (s.1.keys₁ false).1) >>= fun c₁ =>
        ($ᵗ K : ProbComp K) >>= fun kStar =>
        (simulateQ (simImpl (K := K) (keyCfg kem₁ s.1.keys₁ s.1.pk₂
            (fun β c => if β = s.2.1 then kem₂.decaps sk c else kem₂.decaps s.2.2 c)
            (some (c₁, cs)) true))
          (A.postChallenge s.1.aSt (c₁, cs) kStar)).run s.1.sim >>= fun z =>
        pure (decide ((cs, k) ∈ z.2.dq)) := by
  unfold indPost KEMScheme.IND_CCA_postChallengeImpl KEMScheme.IND_CCA_oracleSpec
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_indImpl_liftM]
  refine bind_congr fun c₁ => bind_congr fun kStar => ?_
  congr 1
  exact simulateQ_indCfg_run kem₁ kem₂ ⟨fun c => if c = cs then return none else kem₂.decaps sk c⟩
    sk s.2.2 s.2.1 (some (c₁, cs)) true
    (fun _ h => ite_eq_right fun e => h rfl (by rw [e]; rfl)) _ _ _ _

/-- A fixed-branch run of the IND-CCA game of `C_A`: the challenge key under test is the
encapsulated one (`real = true`) or a uniform one. -/
noncomputable def indBranch (real : Bool) : ProbComp Bool := do
  let ks ← kem₂.keygen
  let st ← simulateQ (kem₂.IND_CCA_preChallengeImpl ks.2)
    ((reductionC kem₁ kem₂ p₁ p₂ A).preChallenge ks.1)
  let e ← kem₂.encaps ks.1
  let kRand ← ($ᵗ K₂ : ProbComp K₂)
  simulateQ (kem₂.IND_CCA_postChallengeImpl ks.2 e.1)
    ((reductionC kem₁ kem₂ p₁ p₂ A).postChallenge st e.1 (if real then e.2 else kRand))

/-- The IND-CCA game of `C_A` has the law of a uniform coin choosing between its two
fixed-branch runs, compared with the coin. -/
theorem indGame_eqd_coin :
    KEMScheme.IND_CCA_Game ProbCompRuntime.probComp (reductionC kem₁ kem₂ p₁ p₂ A) =ᵈ
      (do let b ← ($ᵗ Bool : ProbComp Bool)
          let z ← if b then indBranch kem₁ kem₂ p₁ p₂ A true
            else indBranch kem₁ kem₂ p₁ p₂ A false
          pure (b == z)) := by
  have h1 : KEMScheme.IND_CCA_Game ProbCompRuntime.probComp (reductionC kem₁ kem₂ p₁ p₂ A) =
      kem₂.keygen >>= fun ks => simulateQ (kem₂.IND_CCA_preChallengeImpl ks.2)
        ((reductionC kem₁ kem₂ p₁ p₂ A).preChallenge ks.1) >>= fun st =>
        ($ᵗ Bool : ProbComp Bool) >>= fun b => kem₂.encaps ks.1 >>= fun e =>
        ($ᵗ K₂ : ProbComp K₂) >>= fun kRand => simulateQ (kem₂.IND_CCA_postChallengeImpl ks.2 e.1)
          ((reductionC kem₁ kem₂ p₁ p₂ A).postChallenge st e.1 (if b then e.2 else kRand)) >>=
        fun b' => pure (b == b') := by
    unfold KEMScheme.IND_CCA_Game
    simp only [ProbCompRuntime.probComp_liftProbComp]
  refine evalDistEq_of_relTriple_eqRel ?_
  rw [h1]
  refine relTriple_trans_eqRel (relTriple_bind_same _ fun ks _ =>
    relTriple_bind_bind_swap_eqRel) ?_
  refine relTriple_trans_eqRel relTriple_bind_bind_swap_eqRel ?_
  refine relTriple_bind_same _ fun b _ => ?_
  cases b <;> simp only [indBranch, ↓reduceIte, Bool.false_eq_true, bind_assoc] <;>
    exact relTriple_refl _

/-- The IND-CCA advantage of `C_A` is the distance between its two fixed-branch runs. -/
theorem indAdvantage_eq :
    KEMScheme.IND_CCA_Advantage ProbCompRuntime.probComp (reductionC kem₁ kem₂ p₁ p₂ A) =
      𝒟[indBranch kem₁ kem₂ p₁ p₂ A true].boolDist 𝒟[indBranch kem₁ kem₂ p₁ p₂ A false] := by
  rw [KEMScheme.IND_CCA_Advantage, ProbCompRuntime.probComp_evalDist,
    (indGame_eqd_coin kem₁ kem₂ p₁ p₂ A).evalDist_eq]
  exact evalDist_boolBias_bind_coin _ _ _ (evalDist_uniformBool_apply true)
    (evalDist_uniformBool_apply false)

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [SampleableType K] [SampleableType K₂] in
theorem fun_ite_eq_false {γ : Type} (x y : γ) :
    (fun β : Bool => if β = false then x else y) = fun β => if β = true then y else x := by
  funext β
  cases β <;> rfl

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [SampleableType K] [SampleableType K₂] in
theorem fun_ite_eq_false₂ {γ δ : Type} (f g : γ → δ) :
    (fun (β : Bool) (c : γ) => if β = false then f c else g c) =
      fun β c => if β = true then g c else f c := by
  funext β c
  cases β <;> rfl

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [SampleableType K] [SampleableType K₂] in
theorem relTriple_eqRel_symm {α : Type} {oa ob : ProbComp α} (h : RelTriple oa ob (EqRel α)) :
    RelTriple ob oa (EqRel α) :=
  relTriple_post_mono (relTriple_symm h) fun _ _ e => e.symm

/-- The real branch of `C_A`'s game is the challenge-key hit event of the simulation game. -/
theorem indBranch_true_eqd :
    (fun r : HybRun PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K => decide ((r.c₂s, r.k₂s) ∈ r.sim.dq)) <$>
        gameSim kem₁ kem₂ p₁ p₂ A =ᵈ indBranch kem₁ kem₂ p₁ p₂ A true := by
  refine evalDistEq_of_relTriple_eqRel ?_
  unfold gameSim simBody
  simp only [map_bind, map_pure]
  -- hoist the hidden bit of the simulation game to the front
  refine relTriple_trans_eqRel (relTriple_bind_same _ fun a₀ _ => relTriple_bind_same _
    fun b₀ _ => relTriple_bind_same _ fun a₁ _ => relTriple_bind_same _ fun b₁ _ =>
      relTriple_bind_bind_swap_eqRel) ?_
  refine relTriple_trans_eqRel (relTriple_bind_same _ fun a₀ _ => relTriple_bind_same _
    fun b₀ _ => relTriple_bind_same _ fun a₁ _ => relTriple_bind_bind_swap_eqRel) ?_
  refine relTriple_trans_eqRel (relTriple_bind_same _ fun a₀ _ => relTriple_bind_same _
    fun b₀ _ => relTriple_bind_bind_swap_eqRel) ?_
  refine relTriple_trans_eqRel (relTriple_bind_same _ fun a₀ _ =>
    relTriple_bind_bind_swap_eqRel) ?_
  refine relTriple_trans_eqRel relTriple_bind_bind_swap_eqRel ?_
  -- and the slot of `C_A` to the front of its branch
  unfold indBranch
  simp only [reductionC, simulateQ_indPre, simulateQ_indPost, bind_assoc, pure_bind,
    ↓reduceIte, Bool.false_eq_true]
  refine relTriple_trans_eqRel ?_ (relTriple_eqRel_symm relTriple_bind_bind_swap_eqRel)
  refine relTriple_bind_same _ fun b _ => ?_
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, fun_ite_eq_false, fun_ite_eq_false₂]
    refine relTriple_trans_eqRel relTriple_bind_bind_swap_eqRel ?_
    refine relTriple_bind_same _ fun b₀ _ => relTriple_bind_same _ fun a₀ _ =>
      relTriple_bind_same _ fun a₁ _ => relTriple_bind_same _ fun b₁ _ =>
      relTriple_bind_same _ fun r _ => relTriple_bind_same _ fun e _ =>
      relTriple_eqRel_symm (relTriple_eqRel_of_evalDistEq (evalDistEq_bind_const _ _))
  · simp only [↓reduceIte]
    refine relTriple_trans_eqRel (relTriple_bind_same _ fun a₀ _ => relTriple_bind_same _
      fun b₀ _ => relTriple_bind_bind_swap_eqRel) ?_
    refine relTriple_trans_eqRel (relTriple_bind_same _ fun a₀ _ =>
      relTriple_bind_bind_swap_eqRel) ?_
    refine relTriple_trans_eqRel relTriple_bind_bind_swap_eqRel ?_
    refine relTriple_trans_eqRel (relTriple_bind_same _ fun b₁ _ => relTriple_bind_same _
      fun a₀ _ => relTriple_bind_bind_swap_eqRel) ?_
    refine relTriple_bind_same _ fun b₁ _ => relTriple_bind_same _ fun a₀ _ =>
      relTriple_bind_same _ fun a₁ _ => relTriple_bind_same _ fun b₀ _ =>
      relTriple_bind_same _ fun r _ => relTriple_bind_same _ fun e _ =>
      relTriple_eqRel_symm (relTriple_eqRel_of_evalDistEq (evalDistEq_bind_const _ _))

/-- In the random branch of `C_A`'s game the key under test is independent of the adversary's
view, so it is in the adversary's direct-query list with probability at most
`(qPre + qPost) / |K₂|`. -/
theorem indBranch_false_le [Fintype K₂] {qPre qPost qDpre : ℕ}
    (hq : MakesAtMostCombinerQueries kem₁ kem₂ p₁ p₂ A qPre qPost qDpre) :
    𝒟[indBranch kem₁ kem₂ p₁ p₂ A false] {true} ≤
      ((qPre + qPost : ℕ) : ℝ≥0∞) / (Fintype.card K₂ : ℝ≥0∞) := by
  rw [← prEvent_eq_evalDist_singleton]
  unfold indBranch
  simp only [reductionC, simulateQ_indPre, simulateQ_indPost, bind_assoc, pure_bind,
    ↓reduceIte, Bool.false_eq_true]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun ks _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun slot _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun a₀ _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun a₁ _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun o _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun r hr => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun e _ => ?_
  -- draw the key under test last
  have key : ∀ (oa ob : ProbComp Bool) (ε : ℝ≥0∞), RelTriple oa ob (EqRel Bool) →
      Pr{let x ← ob}[x = true] ≤ ε → Pr{let x ← oa}[x = true] ≤ ε := fun oa ob ε h hb =>
    (le_of_eq ((evalDistEq_of_relTriple_eqRel h).prEvent_eq _)).trans hb
  refine key _ ?ob₁ _ ?h₁ ?_
  case h₁ => exact relTriple_bind_bind_swap_eqRel (spec₁ := unifSpec)
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun c₁ _ => ?_
  refine key _ ?ob₂ _ ?h₂ ?_
  case h₂ => exact relTriple_bind_bind_swap_eqRel (spec₁ := unifSpec)
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun kStar _ => ?_
  refine key _ ?ob₃ _ ?h₃ ?_
  case h₃ => exact relTriple_bind_bind_swap_eqRel (spec₁ := unifSpec)
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz => ?_
  have hlen₁ := run_dq_length_le _ (hq.1 _ _) (fun _ => rfl) _ r hr
  have hlen₂ := run_dq_length_le _ (hq.2.2 _ _ _) (fun _ => rfl) _ z hz
  simp only [SimState.init, List.length_nil, zero_add] at hlen₁
  have hlen : z.2.dq.length ≤ qPre + qPost := hlen₂.trans (Nat.add_le_add_right hlen₁ _)
  simp only [bind_pure_comp, Functor.map_map, decide_eq_true_eq]
  refine (prEvent_mem_list_le _ (fun kR => (e.1, kR)) (Fintype.card K₂ : ℝ≥0∞)⁻¹
    (fun c => ?_) _).trans ?_
  · calc Pr{let x ← ($ᵗ K₂ : ProbComp K₂)}[(e.1, x) = c] ≤ Pr{let x ← ($ᵗ K₂ : ProbComp K₂)}[x = c.2] :=
          prEvent_mono_of_support _ _ _ fun x _ hx => by rw [← hx]
      _ = (Fintype.card K₂ : ℝ≥0∞)⁻¹ := SampleableType.prEvent_uniformSample_eq_singleton c.2
  · rw [div_eq_mul_inv]
    gcongr

/-- **The challenge-key hit term.** -/
theorem prEvent_hitKey_le [Fintype K₂] {qPre qPost qDpre : ℕ}
    (hq : MakesAtMostCombinerQueries kem₁ kem₂ p₁ p₂ A qPre qPost qDpre) :
    Pr{let r ← gameSim kem₁ kem₂ p₁ p₂ A}[r.hitKey] ≤
      KEMScheme.IND_CCA_Advantage ProbCompRuntime.probComp (reductionC kem₁ kem₂ p₁ p₂ A) +
        ((qPre + qPost : ℕ) : ℝ≥0∞) / (Fintype.card K₂ : ℝ≥0∞) := by
  have h1 : Pr{let r ← gameSim kem₁ kem₂ p₁ p₂ A}[r.hitKey] =
      𝒟[indBranch kem₁ kem₂ p₁ p₂ A true] {true} := by
    rw [← (indBranch_true_eqd kem₁ kem₂ p₁ p₂ A).evalDist_eq, evalDist_win_true]
    simp only [decide_eq_true_eq]
    rfl
  rw [h1, indAdvantage_eq, add_comm]
  calc 𝒟[indBranch kem₁ kem₂ p₁ p₂ A true] {true}
      ≤ 𝒟[indBranch kem₁ kem₂ p₁ p₂ A false] {true} +
          𝒟[indBranch kem₁ kem₂ p₁ p₂ A true].boolDist 𝒟[indBranch kem₁ kem₂ p₁ p₂ A false] :=
        Measure.apply_true_le_add_boolDist _ _
    _ ≤ _ := by
      gcongr
      exact indBranch_false_le kem₁ kem₂ p₁ p₂ A hq

end indCCAProbComp

/-! ### The bound -/

section bound

variable (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) (p₁ : SK₁ → PK₁)
  (p₂ : SK₂ → PK₂) (d₁ : SK₁ → C₁ → Option K₁) (d₂ : SK₂ → C₂ → K₂)
  (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary)

omit [DecidableEq PK₂] [DecidableEq K₂] in
/-- Upstream's key-revealing ANO-CCA advantage of the key-ignoring embedding is the bias of the
local ciphertext-only game. -/
theorem upstream_ANO_CCA_Advantage_toUpstream (B : ANO_CCA_Adversary unifSpec PK₂ C₂ K₂) :
    KEMScheme.ANO_CCA_Advantage (kem := kem₂) ProbCompRuntime.probComp (B.toUpstream kem₂) =
      (ANO_CCA_Game kem₂ ProbCompRuntime.probComp B).boolBias := rfl

/-- Hops 1 and 2 with step 3: the hybrid's ANO-CCA advantage is at most the bias of `B_A`'s game
plus twice the bad event of the simulation game. -/
theorem hybrid_ANO_CCA_Advantage_le_bias_add_bad (hd₁ : DecapsFn kem₁ d₁)
    (hd₂ : DecapsFn kem₂ (fun sk c => some (d₂ sk c)))
    (hpk₁ : kem₁.PublicKeyBound p₁) (hpk₂ : kem₂.PublicKeyBound p₂)
    (hfr : CiphertextFreeRider kem₁) :
    (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Advantage (hybridRuntime (K := K)) A ≤
      (ANO_CCA_Game kem₂ ProbCompRuntime.probComp (reductionB kem₁ kem₂ p₁ p₂ A)).boolBias +
        2 * Pr{let r ← gameSim kem₁ kem₂ p₁ p₂ A}[r.bad d₂] := by
  have hEq := gameFresh_eqd_gameSim kem₁ kem₂ p₁ p₂ A hpk₁ hpk₂ hfr
  have h1 : 𝒟[HybRun.win <$> gameFresh kem₁ kem₂ p₁ p₂ A] =
      𝒟[HybRun.win <$> gameSim kem₁ kem₂ p₁ p₂ A] := (hEq.map HybRun.win).evalDist_eq
  have h2 : Pr{let r ← gameFresh kem₁ kem₂ p₁ p₂ A}[r.bad d₂] =
      Pr{let r ← gameSim kem₁ kem₂ p₁ p₂ A}[r.bad d₂] := hEq.prEvent_eq _
  rw [KEMScheme.ANO_CCA_Advantage_eq_game_bias, hybrid_ANO_CCA_Game_eq_gameReal,
    anoGame_reductionB, ← h1, ← h2]
  refine (Measure.boolBias_le_add_two_mul_boolDist
    𝒟[HybRun.win <$> gameReal kem₁ kem₂ p₁ p₂ A]
    𝒟[HybRun.win <$> gameFresh kem₁ kem₂ p₁ p₂ A]).trans ?_
  gcongr
  exact boolDist_gameReal_gameFresh_le kem₁ kem₂ p₁ p₂ d₁ d₂ A hd₁ hd₂ hpk₁ hpk₂

/-- **CCA anonymity of the random-oracle hybrid.** For a key-revealing ANO-CCA adversary `A`
against the parallel hybrid with a lazily sampled random-oracle combiner, making at most
`qPre`/`qPost` direct combiner queries before/after the challenge and `qDpre` decapsulation
queries before it, the advantage is at most the ciphertext-only leg-2 ANO-CCA advantage of
`B_A`, plus twice the sum of: the key-collision probability, `qDpre · γ` (pre-challenge hits on
the challenge's leg-2 ciphertext), the leg-2 correctness error `δ₂`, the leg-2 IND-CCA advantage
of `C_A` plus `(qPre + qPost) / |K₂|` (direct queries at the challenge key), and the
unintended-key advantage of `D_A` at list length `qPre + qPost`. -/
theorem hybrid_ANO_CCA_Advantage_le [SampleableType K₂] [Fintype K₂]
    {qPre qPost qDpre : ℕ} {γ δ₂ : ℝ≥0∞}
    (hq : MakesAtMostCombinerQueries kem₁ kem₂ p₁ p₂ A qPre qPost qDpre)
    (hd₁ : DecapsFn kem₁ d₁) (hd₂ : DecapsFn kem₂ (fun sk c => some (d₂ sk c)))
    (hpk₁ : kem₁.PublicKeyBound p₁) (hpk₂ : kem₂.PublicKeyBound p₂)
    (hγ : CtSpread kem₂ γ) (hδ : CorrectnessError kem₂ δ₂) (hfr : CiphertextFreeRider kem₁) :
    (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Advantage (hybridRuntime (K := K)) A ≤
      KEMScheme.ANO_CCA_Advantage (kem := kem₂) ProbCompRuntime.probComp
          ((reductionB kem₁ kem₂ p₁ p₂ A).toUpstream kem₂) +
        2 * (keyCollisionProb kem₁ kem₂ + qDpre * γ + δ₂ +
          (KEMScheme.IND_CCA_Advantage ProbCompRuntime.probComp
              (reductionC kem₁ kem₂ p₁ p₂ A) +
            ((qPre + qPost : ℕ) : ℝ≥0∞) / (Fintype.card K₂ : ℝ≥0∞)) +
          ENNReal.ofReal (UKG_Advantage kem₂ ProbCompRuntime.probComp (qPre + qPost)
            (reductionD kem₁ kem₂ p₁ p₂ A))) := by
  rw [upstream_ANO_CCA_Advantage_toUpstream]
  refine (hybrid_ANO_CCA_Advantage_le_bias_add_bad kem₁ kem₂ p₁ p₂ d₁ d₂ A hd₁ hd₂ hpk₁ hpk₂
    hfr).trans ?_
  gcongr
  let G := gameSim kem₁ kem₂ p₁ p₂ A
  calc Pr{let r ← G}[r.bad d₂]
      ≤ Pr{let r ← G}[r.keyEq] +
          Pr{let r ← G}[r.preHit ∨ r.decFail d₂ ∨ r.hitKey ∨ r.hitOther d₂] :=
        prEvent_or_le _ _ _
    _ ≤ Pr{let r ← G}[r.keyEq] + (Pr{let r ← G}[r.preHit] +
          (Pr{let r ← G}[r.decFail d₂] + (Pr{let r ← G}[r.hitKey] +
            Pr{let r ← G}[r.hitOther d₂]))) := by
        gcongr
        refine (prEvent_or_le _ _ _).trans ?_
        gcongr
        refine (prEvent_or_le _ _ _).trans ?_
        gcongr
        exact prEvent_or_le _ _ _
    _ ≤ _ := by
        rw [prEvent_keyEq_eq kem₁ kem₂ p₁ p₂ A,
          prEvent_hitOther_eq kem₁ kem₂ p₁ p₂ d₂ A hq hd₂]
        have h1 := prEvent_preHit_le kem₁ kem₂ p₁ p₂ A hq hγ
        have h2 := prEvent_decFail_le kem₁ kem₂ p₁ p₂ d₂ A hd₂ hδ
        have h3 := prEvent_hitKey_le kem₁ kem₂ p₁ p₂ A hq
        calc _ ≤ keyCollisionProb kem₁ kem₂ + (qDpre * γ + (δ₂ +
              ((KEMScheme.IND_CCA_Advantage ProbCompRuntime.probComp
                (reductionC kem₁ kem₂ p₁ p₂ A) +
                ((qPre + qPost : ℕ) : ℝ≥0∞) / (Fintype.card K₂ : ℝ≥0∞)) +
              ENNReal.ofReal (UKG_Advantage kem₂ ProbCompRuntime.probComp (qPre + qPost)
                (reductionD kem₁ kem₂ p₁ p₂ A))))) := by gcongr
          _ = _ := by ring

end bound


end KEM
end PqStealth
