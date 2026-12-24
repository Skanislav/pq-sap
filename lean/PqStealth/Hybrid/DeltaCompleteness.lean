import PqStealth.Hybrid.HybridKEM.Marginals
import PqStealth.Hybrid.HybridKEM.Parallel
import PqStealth.KEM.KEMAnonymity.Basic
import PqStealth.KEM.KEMAnonymity.StealthScheme

/-!
# δ-completeness

Perfect correctness (`KEMScheme.PerfectlyCorrect`) is an idealization: FIPS 203
reports an ML-KEM-768 decapsulation failure probability of `2⁻¹⁶⁴·⁸` (Table 1).
This generic module keeps the failure bound `δ` explicit (Xagawa, ePrint 2021/1323,
Def. 2.8; the PKE form, Def. 2.2, is a different notion).

Nothing here assumes the failure bound is small; `δ` is a parameter.

## Main definitions

* `PqStealth.KEM.DeltaCorrect`: the honest encapsulate/decapsulate round trip fails with
  probability at most `δ`
* `PqStealth.StealthScheme.CompleteWithin`: an honest announcement is missed with probability at
  most `δ`

## Main statements

* `PqStealth.KEM.deltaCorrect_one`: every KEM is `1`-correct
* `PqStealth.KEM.parallel_deltaCorrect`: the hybrid's failure probability is at most the sum of
  the legs' failure bounds
* `PqStealth.completeWithin_ofKEMFull`: a recipient misses their announcement with probability at
  most the KEM's decapsulation failure `δ`

## References

* [FIPS203]: the ML-KEM-768 decapsulation failure probability of Table 1
* [Xag22]: δ-correctness of a KEM (Def. 2.8)
-/

open OracleComp OracleSpec ENNReal

namespace PqStealth

namespace KEM

variable {PK SK C K : Type} {PK₁ SK₁ C₁ K₁ PK₂ SK₂ C₂ K₂ : Type}

/-- **δ-correctness** (Xagawa, ePrint 2021/1323, Def. 2.8; FIPS 203 §3, decapsulation failure
rate): the honest encapsulate/decapsulate round trip fails with probability at most `δ`. -/
def DeltaCorrect [DecidableEq K] (kem : KEM PK SK C K) (δ : ℝ≥0∞) : Prop :=
  Pr{let x ← kem.correctnessExperiment}[x = false] ≤ δ

/-- Every KEM is `1`-correct: no event has probability above one. -/
theorem deltaCorrect_one [DecidableEq K] (kem : KEM PK SK C K) : kem.DeltaCorrect 1 :=
  prEvent_le_one _

/-- On the support of the correctness experiment, the verdict is always `true` when every
honest decapsulation returns the encapsulated key. -/
theorem correctnessExperiment_support_eq_true [DecidableEq K] (kem : KEM PK SK C K)
    (hcorrect : kem.CorrectOnSupport) :
    ∀ x ∈ support kem.correctnessExperiment, x = true := by
  intro verdict hverdict
  rw [KEMScheme.correctnessExperiment, support_bind] at hverdict
  simp only [Set.mem_iUnion] at hverdict
  obtain ⟨ks, hks, hverdict⟩ := hverdict
  rw [support_bind] at hverdict
  simp only [Set.mem_iUnion] at hverdict
  obtain ⟨ck, hck, hverdict⟩ := hverdict
  rw [support_bind] at hverdict
  simp only [Set.mem_iUnion] at hverdict
  obtain ⟨kOpt, hkOpt, hverdict⟩ := hverdict
  simp only [support_pure, Set.mem_singleton_iff] at hverdict
  have hOpt : kOpt = some ck.2 :=
    hcorrect ks.1 ks.2 hks ck.1 ck.2 hck kOpt hkOpt
  simpa only [hOpt, decide_true] using hverdict

/-- Support-level correctness gives zero failure: `δ = 0`. -/
theorem deltaCorrect_zero_of_correctOnSupport [DecidableEq K] (kem : KEM PK SK C K)
    (h : kem.CorrectOnSupport) : kem.DeltaCorrect 0 := by
  refine le_of_eq ((prEvent_eq_zero_iff _ _).mpr ?_)
  intro verdict hverdict hfalse
  have htrue := correctnessExperiment_support_eq_true kem h verdict hverdict
  rw [hfalse] at htrue
  exact absurd htrue (by decide)

/-- Perfect correctness gives zero failure: `δ = 0`. -/
theorem deltaCorrect_zero_of_perfectlyCorrect [DecidableEq K] (kem : KEM PK SK C K)
    (h : kem.PerfectlyCorrect ProbCompRuntime.probComp) : kem.DeltaCorrect 0 :=
  deltaCorrect_zero_of_correctOnSupport kem (correctOnSupport_of_perfectlyCorrect kem h)

/-- Two consecutive dead draws after a live prefix vanish together. -/
theorem discard_dependent₂ {α γ δ β : Type} [MeasurableSpace β]
    (k₁ : ProbComp α) (k₂ : α → ProbComp γ) (k₃ : α → γ → ProbComp δ) (f : ProbComp β) :
    𝒟[do let a ← k₁; let b ← k₂ a; let _ ← k₃ a b; f] = 𝒟[f] := by
  have h : 𝒟[do let a ← k₁; let b ← k₂ a; let _ ← k₃ a b; f] =
      𝒟[do let a ← k₁; let _ ← k₂ a; f] := by
    refine evalDist_bind_congr' k₁ ?_
    intro a
    refine evalDist_bind_congr' (k₂ a) ?_
    intro b
    exact OracleComp.evalDist_bind_const (k₃ a b) f
  rw [h]
  exact discard_dependent k₁ k₂ f

/-- A leg-1 block (`encaps`, then `decaps`) whose outputs the continuation ignores vanishes
even when a live leg-2 draw `e₂` sits inside it. -/
theorem leg₁_dead_cross {α γ δ ε β : Type} [MeasurableSpace β]
    (k₁ : ProbComp α) (e₁ : α → ProbComp γ) (d₁ : α → γ → ProbComp δ)
    (e₂ : ProbComp ε) (h : ε → ProbComp β) :
    𝒟[do let a ← k₁; let g ← e₁ a; let c ← e₂; let _ ← d₁ a g; h c]
      = 𝒟[do let c ← e₂; h c] := by
  have hswap₁ : 𝒟[do let a ← k₁; let g ← e₁ a; let c ← e₂; let _ ← d₁ a g; h c] =
      𝒟[do let a ← k₁; let c ← e₂; let g ← e₁ a; let _ ← d₁ a g; h c] := by
    refine evalDist_bind_congr' k₁ ?_
    intro a
    exact evalDist_bind_bind_swap (e₁ a) e₂ (fun g c => do let _ ← d₁ a g; h c)
  have hswap₂ : 𝒟[do let a ← k₁; let c ← e₂; let g ← e₁ a; let _ ← d₁ a g; h c] =
      𝒟[do let c ← e₂; let a ← k₁; let g ← e₁ a; let _ ← d₁ a g; h c] :=
    evalDist_bind_bind_swap k₁ e₂ (fun a c => do let g ← e₁ a; let _ ← d₁ a g; h c)
  rw [hswap₁, hswap₂]
  refine evalDist_bind_congr' e₂ ?_
  intro c
  exact discard_dependent₂ k₁ e₁ d₁ (h c)

/-- The hybrid's decapsulation verdict as a pure function of the two component verdicts. -/
def parallelOpt (pos₁ : SK₁ → PK₁) (pos₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K) (sk₁ : SK₁) (sk₂ : SK₂) (c₁ : C₁) (c₂ : C₂)
    (k₁? : Option K₁) (k₂? : Option K₂) : Option K :=
  match k₁?, k₂? with
  | some k₁, some k₂ => some (combine (pos₁ sk₁) (pos₂ sk₂) c₁ c₂ k₁ k₂)
  | _, _ => none

/-- The hybrid's decapsulation is the two component decapsulations followed by `parallelOpt`. -/
theorem parallel_decaps_eq (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pos₁ : SK₁ → PK₁) (pos₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K) (sk : SK₁ × SK₂) (c : C₁ × C₂) :
    (parallel kem₁ kem₂ pos₁ pos₂ combine).decaps sk c =
      (do let k₁? ← kem₁.decaps sk.1 c.1
          let k₂? ← kem₂.decaps sk.2 c.2
          pure (parallelOpt pos₁ pos₂ combine sk.1 sk.2 c.1 c.2 k₁? k₂?)) := by
  simp only [parallel]
  congr 1
  funext k₁?
  congr 1
  funext k₂?
  cases k₁? <;> cases k₂? <;> rfl

/-- The hybrid's key generation runs the two component key generations in order. -/
theorem parallel_keygen_eq (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pos₁ : SK₁ → PK₁) (pos₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K) :
    (parallel kem₁ kem₂ pos₁ pos₂ combine).keygen =
      (do let ks₁ ← kem₁.keygen
          let ks₂ ← kem₂.keygen
          pure ((ks₁.1, ks₂.1), (ks₁.2, ks₂.2))) := rfl

/-- The hybrid's encapsulation runs the two component encapsulations in order. -/
theorem parallel_encaps_eq (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pos₁ : SK₁ → PK₁) (pos₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K) :
    (parallel kem₁ kem₂ pos₁ pos₂ combine).encaps =
      fun pk => (do let ck₁ ← kem₁.encaps pk.1
                    let ck₂ ← kem₂.encaps pk.2
                    pure ((ck₁.1, ck₂.1), combine pk.1 pk.2 ck₁.1 ck₂.1 ck₁.2 ck₂.2)) := rfl

/-- The joint run behind `parallel`'s correctness experiment: the six draws of the hybrid in
the order it makes them, returning the hybrid verdict and leg 2's verdict. -/
noncomputable def parallelJoint [DecidableEq K] [DecidableEq K₂] (kem₁ : KEM PK₁ SK₁ C₁ K₁)
    (kem₂ : KEM PK₂ SK₂ C₂ K₂) (pos₁ : SK₁ → PK₁) (pos₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K) : ProbComp (Bool × Bool) := do
  let x ← kem₁.keygen
  let y ← kem₂.keygen
  let ce ← kem₁.encaps x.1
  let c2e ← kem₂.encaps y.1
  let d1 ← kem₁.decaps x.2 ce.1
  let d2 ← kem₂.decaps y.2 c2e.1
  pure (decide (parallelOpt pos₁ pos₂ combine x.2 y.2 ce.1 c2e.1 d1 d2 =
      some (combine x.1 y.1 ce.1 c2e.1 ce.2 c2e.2)), decide (d2 = some c2e.2))

/-- The joint run is the hybrid's correctness experiment, with leg 2's verdict attached. -/
theorem parallel_correctnessExperiment_eq [DecidableEq K] [DecidableEq K₂]
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pos₁ : SK₁ → PK₁) (pos₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K) :
    (parallel kem₁ kem₂ pos₁ pos₂ combine).correctnessExperiment =
      (fun t => t.1) <$> parallelJoint kem₁ kem₂ pos₁ pos₂ combine := by
  simp only [KEMScheme.correctnessExperiment, parallel_keygen_eq, parallel_encaps_eq,
    parallel_decaps_eq, parallelJoint, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply]

/-- Leg 2's marginal of the joint run is `kem₂`'s correctness experiment. -/
theorem parallelJoint_snd_evalDist [DecidableEq K] [DecidableEq K₂] (kem₁ : KEM PK₁ SK₁ C₁ K₁)
    (kem₂ : KEM PK₂ SK₂ C₂ K₂) (pos₁ : SK₁ → PK₁) (pos₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K) :
    𝒟[(fun t => t.2) <$> parallelJoint kem₁ kem₂ pos₁ pos₂ combine]
      = 𝒟[kem₂.correctnessExperiment] := by
  simp only [parallelJoint, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    KEMScheme.correctnessExperiment]
  refine (evalDist_bind_bind_swap kem₁.keygen kem₂.keygen _).trans ?_
  refine evalDist_bind_congr' kem₂.keygen ?_
  intro y
  refine (leg₁_dead_cross kem₁.keygen (fun x => kem₁.encaps x.1)
    (fun x ce => kem₁.decaps x.2 ce.1) (kem₂.encaps y.1)
    (fun c2e => kem₂.decaps y.2 c2e.1 >>= fun d2 => pure (decide (d2 = some c2e.2)))).trans ?_
  rfl

/-- The joint run with both leg verdicts attached: the hybrid verdict, then leg 1's verdict,
then leg 2's verdict. -/
noncomputable def parallelTriple [DecidableEq K] [DecidableEq K₁] [DecidableEq K₂]
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) (pos₁ : SK₁ → PK₁) (pos₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K) : ProbComp (Bool × Bool × Bool) := do
  let x ← kem₁.keygen
  let y ← kem₂.keygen
  let ce ← kem₁.encaps x.1
  let c2e ← kem₂.encaps y.1
  let d1 ← kem₁.decaps x.2 ce.1
  let d2 ← kem₂.decaps y.2 c2e.1
  pure (decide (parallelOpt pos₁ pos₂ combine x.2 y.2 ce.1 c2e.1 d1 d2 =
      some (combine x.1 y.1 ce.1 c2e.1 ce.2 c2e.2)),
    decide (d1 = some ce.2), decide (d2 = some c2e.2))

/-- Dropping leg 1's verdict from the triple gives the joint run. -/
theorem parallelTriple_map_eq [DecidableEq K] [DecidableEq K₁] [DecidableEq K₂]
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pos₁ : SK₁ → PK₁) (pos₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K) :
    (fun t => (t.1, t.2.2)) <$> parallelTriple kem₁ kem₂ pos₁ pos₂ combine =
      parallelJoint kem₁ kem₂ pos₁ pos₂ combine := by
  simp only [parallelTriple, parallelJoint, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply]

/-- Leg 1's verdict marginal of the triple is `kem₁`'s correctness experiment. -/
theorem parallelTriple_fst_evalDist [DecidableEq K] [DecidableEq K₁] [DecidableEq K₂]
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pos₁ : SK₁ → PK₁) (pos₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K) :
    𝒟[(fun t => t.2.1) <$> parallelTriple kem₁ kem₂ pos₁ pos₂ combine]
      = 𝒟[kem₁.correctnessExperiment] := by
  simp only [parallelTriple, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    KEMScheme.correctnessExperiment, Function.comp_apply]
  refine evalDist_bind_congr' kem₁.keygen ?_
  intro x
  refine (evalDist_bind_bind_swap kem₂.keygen (kem₁.encaps x.1) _).trans ?_
  refine evalDist_bind_congr' (kem₁.encaps x.1) ?_
  intro ce
  refine (evalDist_bind_congr' kem₂.keygen (fun y => evalDist_bind_bind_swap
    (kem₂.encaps y.1) (kem₁.decaps x.2 ce.1) (fun c2e d1 =>
      kem₂.decaps y.2 c2e.1 >>= fun d2 => pure (decide (d1 = some ce.2))))).trans ?_
  refine (evalDist_bind_bind_swap kem₂.keygen (kem₁.decaps x.2 ce.1) (fun y d1 =>
    kem₂.encaps y.1 >>= fun c2e => kem₂.decaps y.2 c2e.1 >>= fun d2 =>
      pure (decide (d1 = some ce.2)))).trans ?_
  refine evalDist_bind_congr' (kem₁.decaps x.2 ce.1) ?_
  intro d1
  exact discard_dependent₂ kem₂.keygen (fun y => kem₂.encaps y.1)
    (fun y c2e => kem₂.decaps y.2 c2e.1) (pure (decide (d1 = some ce.2)))

/-- On the support of the triple, two true leg verdicts force the hybrid verdict. -/
theorem parallelTriple_support [DecidableEq K] [DecidableEq K₁] [DecidableEq K₂]
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pos₁ : SK₁ → PK₁) (pos₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (hpk₁ : kem₁.PublicKeyBound pos₁) (hpk₂ : kem₂.PublicKeyBound pos₂)
    (t : Bool × Bool × Bool)
    (ht : t ∈ support (parallelTriple kem₁ kem₂ pos₁ pos₂ combine))
    (h1 : t.2.1 = true) (h2 : t.2.2 = true) : t.1 = true := by
  simp only [parallelTriple, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop] at ht
  obtain ⟨x, hx, y, hy, ce, hce, c2e, hc2, d1, hd1, d2, hd2, rfl⟩ := ht
  have e1 : d1 = some ce.2 := of_decide_eq_true h1
  have e2 : d2 = some c2e.2 := of_decide_eq_true h2
  have p1 : pos₁ x.2 = x.1 := hpk₁ x.1 x.2 hx
  have p2 : pos₂ y.2 = y.1 := hpk₂ y.1 y.2 hy
  subst e1 e2
  simp only [parallelOpt, p1, p2, decide_eq_true_eq]

/-- Leg 1's verdict probability in the triple equals `kem₁`'s failure probability. -/
theorem parallelTriple_fst_prob [DecidableEq K] [DecidableEq K₁] [DecidableEq K₂]
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pos₁ : SK₁ → PK₁) (pos₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K) :
    Pr{let t ← parallelTriple kem₁ kem₂ pos₁ pos₂ combine}[t.2.1 = false]
      = Pr{let x ← kem₁.correctnessExperiment}[x = false] :=
  calc Pr{let t ← parallelTriple kem₁ kem₂ pos₁ pos₂ combine}[t.2.1 = false]
      = Pr{let x ← (fun t : Bool × Bool × Bool => t.2.1) <$> parallelTriple kem₁ kem₂ pos₁ pos₂ combine}[x = false] :=
        (prEvent_map _ (fun t : Bool × Bool × Bool => t.2.1) (fun b => b = false)).symm
    _ = 𝒟[(fun t : Bool × Bool × Bool => t.2.1) <$> parallelTriple kem₁ kem₂ pos₁ pos₂ combine] {false} :=
        prEvent_eq_evalDist_singleton _ _
    _ = 𝒟[kem₁.correctnessExperiment] {false} := by
        rw [parallelTriple_fst_evalDist]
    _ = Pr{let x ← kem₁.correctnessExperiment}[x = false] :=
        (prEvent_eq_evalDist_singleton _ _).symm

/-- Leg 2's verdict probability in the triple equals `kem₂`'s failure probability. -/
theorem parallelTriple_snd_prob [DecidableEq K] [DecidableEq K₁] [DecidableEq K₂]
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (pos₁ : SK₁ → PK₁) (pos₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K) :
    Pr{let t ← parallelTriple kem₁ kem₂ pos₁ pos₂ combine}[t.2.2 = false]
      = Pr{let x ← kem₂.correctnessExperiment}[x = false] :=
  calc Pr{let t ← parallelTriple kem₁ kem₂ pos₁ pos₂ combine}[t.2.2 = false]
      = Pr{let x ← (fun t : Bool × Bool × Bool => t.2.2) <$> parallelTriple kem₁ kem₂ pos₁ pos₂ combine}[x = false] :=
        (prEvent_map _ (fun t : Bool × Bool × Bool => t.2.2) (fun b => b = false)).symm
    _ = 𝒟[(fun t : Bool × Bool × Bool => t.2.2) <$> parallelTriple kem₁ kem₂ pos₁ pos₂ combine] {false} :=
        prEvent_eq_evalDist_singleton _ _
    _ = 𝒟[kem₂.correctnessExperiment] {false} := by
        rw [← parallelJoint_snd_evalDist kem₁ kem₂ pos₁ pos₂ combine,
          ← parallelTriple_map_eq, Functor.map_map]
    _ = Pr{let x ← kem₂.correctnessExperiment}[x = false] :=
        (prEvent_eq_evalDist_singleton _ _).symm

/-- Union bound over the two leg verdicts of an abstract triple whose support has the property
that two true leg verdicts force a true hybrid verdict. -/
theorem triple_union_bound (T : ProbComp (Bool × Bool × Bool))
    (hsupp : ∀ t ∈ support T, t.2.1 = true → t.2.2 = true → t.1 = true) {x y : ℝ≥0∞}
    (hA : Pr{let t ← T}[t.2.1 = false] ≤ x) (hB : Pr{let t ← T}[t.2.2 = false] ≤ y) :
    Pr{let t ← T}[t.1 = false] ≤ x + y := by
  refine le_trans ?_ (add_le_add hA hB)
  refine le_trans (prEvent_mono_of_support T (fun t => t.1 = false)
    (fun t => t.2.1 = false ∨ t.2.2 = false) ?_)
    (prEvent_or_le T (fun t => t.2.1 = false) (fun t => t.2.2 = false))
  intro t ht hf
  have hf' : t.1 = false := hf
  show t.2.1 = false ∨ t.2.2 = false
  by_contra hne
  rw [not_or] at hne
  have g1 : t.2.1 = true := Bool.eq_true_of_ne_false hne.1
  have g2 : t.2.2 = true := Bool.eq_true_of_ne_false hne.2
  have hv := hsupp t ht g1 g2
  rw [hf'] at hv
  exact absurd hv (by decide)

/-- **Primary δ-completeness of the parallel hybrid**: the hybrid's failure probability is at
most the sum of the legs' failure bounds. -/
theorem parallel_deltaCorrect [DecidableEq K] [DecidableEq K₁] [DecidableEq K₂]
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂)
    (publicOfSecret₁ : SK₁ → PK₁) (publicOfSecret₂ : SK₂ → PK₂)
    (combine : PK₁ → PK₂ → C₁ → C₂ → K₁ → K₂ → K)
    (hpk₁ : kem₁.PublicKeyBound publicOfSecret₁) (hpk₂ : kem₂.PublicKeyBound publicOfSecret₂)
    {δ₁ δ₂ : ℝ≥0∞} (h₁ : kem₁.DeltaCorrect δ₁) (h₂ : kem₂.DeltaCorrect δ₂) :
    (parallel kem₁ kem₂ publicOfSecret₁ publicOfSecret₂ combine).DeltaCorrect (δ₁ + δ₂) := by
  unfold DeltaCorrect at h₁ h₂ ⊢
  have hsupp : ∀ t ∈ support (parallelTriple kem₁ kem₂ publicOfSecret₁ publicOfSecret₂ combine),
      t.2.1 = true → t.2.2 = true → t.1 = true :=
    fun t ht h1 h2 => parallelTriple_support kem₁ kem₂ publicOfSecret₁ publicOfSecret₂ combine
      hpk₁ hpk₂ t ht h1 h2
  have hA := (parallelTriple_fst_prob kem₁ kem₂ publicOfSecret₁ publicOfSecret₂ combine).trans_le h₁
  have hB := (parallelTriple_snd_prob kem₁ kem₂ publicOfSecret₁ publicOfSecret₂ combine).trans_le h₂
  have hT := triple_union_bound (parallelTriple kem₁ kem₂ publicOfSecret₁ publicOfSecret₂ combine)
    hsupp hA hB
  have hHyb : Pr{let x ← (fun t => t.1) <$> parallelJoint kem₁ kem₂ publicOfSecret₁ publicOfSecret₂ combine}[x = false] = Pr{let t ← parallelTriple kem₁ kem₂ publicOfSecret₁ publicOfSecret₂ combine}[t.1 = false] := by
    rw [← parallelTriple_map_eq, Functor.map_map]
    exact prEvent_map _ _ _
  rw [parallel_correctnessExperiment_eq]
  exact hHyb.trans_le hT

end KEM

namespace StealthScheme

/-- **δ-completeness**: an honest announcement is missed with probability at most `δ`. -/
def CompleteWithin {MetaPub MetaPriv Announcement : Type}
    (S : StealthScheme MetaPub MetaPriv Announcement) (δ : ℝ≥0∞) : Prop :=
  Pr{let x ← S.CorrectExp}[x = false] ≤ δ

end StealthScheme

/-- **δ-completeness of the KEM-built scheme.** A recipient misses an announcement addressed
to them with probability at most the KEM's decapsulation failure `δ`; a perfectly correct KEM
is the case `δ = 0`. -/
theorem completeWithin_ofKEMFull {PK SK C K Aux : Type} [DecidableEq K] [DecidableEq Aux]
    (kem : KEM PK SK C K) (auxGen : K → PK → Aux) {δ : ℝ≥0∞}
    (hkem : kem.DeltaCorrect δ) :
    (StealthScheme.ofKEMFull kem auxGen).CompleteWithin δ := by
  have hCE : (StealthScheme.ofKEMFull kem auxGen).CorrectExp =
      (do let a ← kem.run
          pure (a.2.2.elim false fun k => decide (auxGen a.2.1.2 a.1.1 = auxGen k a.1.1))) := by
    simp only [StealthScheme.CorrectExp, StealthScheme.ofKEMFull, KEM.run,
      bind_assoc, pure_bind]
  have hpr : Pr{let a ← kem.run}[decide (a.2.2 = some a.2.1.2) = false] ≤ δ := by
    have hEq : Pr{let a ← kem.run}[decide (a.2.2 = some a.2.1.2) = false] =
        Pr{let x ← KEMScheme.correctnessExperiment kem}[x = false] := by
      simp only [KEM.correctExp_eq (kem := kem), bind_pure_comp, prEvent_norm]
    rw [hEq]
    exact hkem
  have himp : ∀ a ∈ support kem.run,
      (decide (a.2.2 = some a.2.1.2) = true) →
      ((a.2.2.elim false fun k =>
        decide (auxGen a.2.1.2 a.1.1 = auxGen k a.1.1)) = true) := by
    intro a _ ha
    simp only [decide_eq_true_eq] at ha
    rw [show a.2.2 = some a.2.1.2 from ha]
    simp only [Option.elim_some]
    rfl
  have hkey : ∀ a ∈ support kem.run,
      (a.2.2.elim false fun k => decide (auxGen a.2.1.2 a.1.1 = auxGen k a.1.1)) = false →
      decide (a.2.2 = some a.2.1.2) = false := by
    intro a ha hf
    cases hd : decide (a.2.2 = some a.2.1.2)
    · rfl
    · exact absurd ((himp a ha hd).symm.trans hf) (by decide)
  rw [StealthScheme.CompleteWithin, hCE]
  simp only [bind_pure_comp]
  rw [prEvent_map kem.run
    (fun a => a.2.2.elim false fun k =>
      decide (auxGen a.2.1.2 a.1.1 = auxGen k a.1.1)) (· = false)]
  exact (prEvent_mono_of_support (m := OracleComp unifSpec) kem.run _ _ hkey).trans hpr

end PqStealth
