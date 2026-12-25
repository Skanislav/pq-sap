import PqStealth.Hybrid.CCAHybridTable

/-!
# CCA anonymity of the random-oracle hybrid with a table-form second leg

This module bounds the key-revealing ANO-CCA advantage of the parallel hybrid with a lazily
sampled random-oracle combiner (`hybridRO`) whose second leg is a KEM over `OracleComp spec₂`,
where `spec₂` has a table form `L : TableOracle spec₂`. The advantage is measured under the
bespoke runtime `L.hybridRuntime`, which draws one leg-2 table up front and samples the combiner
lazily; the leg-2 terms are measured under any runtime `rt₂` realizing `L`.

The proof binds the table first and reuses the `ProbComp` hops and bad-event bounds of
`CCAHybridBound` at each table. Only linear facts are averaged over the table: equalities of
output measures, couplings and bounds on event probabilities. The bias inequality
`Measure.boolBias_le_add_two_mul_boolDist` is applied once, to the table-averaged games; no
per-table advantage is averaged. The IND-CCA term in particular is the distance between the two
table-averaged fixed-branch runs of `C_A`, which is the IND-CCA advantage under `rt₂`
(`TableOracle.mixed_indAdvantage_eq`).

The `ProbComp` bound `hybrid_ANO_CCA_Advantage_le` is the instance at the trivial table
`TableOracle.unit` and the runtime `ProbCompRuntime.probComp`.

## Main definitions

* `PqStealth.KEM.TableOracle.keyCollisionProb`: the key-collision probability at a drawn table

## Main statements

* `PqStealth.KEM.hybrid_ANO_CCA_Advantage_le_of_realizes`: the key-revealing ANO-CCA advantage
  bound for the hybrid with a table-form second leg, with leg-2 terms under a realizing runtime
* `PqStealth.KEM.hybrid_ANO_CCA_Advantage_le`: the key-revealing ANO-CCA advantage bound for the
  parallel hybrid with a lazily sampled random-oracle combiner
-/

open OracleComp OracleSpec MeasureTheory ENNReal

namespace PqStealth
namespace KEM

variable {PK₁ SK₁ C₁ K₁ PK₂ SK₂ C₂ K₂ K : Type}
variable [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [SampleableType K]

/-! ## Events after a common draw -/

section probHelpers

/-- A bound on each continuation event by the sum of two others survives a common draw. -/
theorem prEvent_bind_le_add_of_le {α : Type} (mx : ProbComp α) (f g h : α → ProbComp Prop)
    (hle : ∀ a ∈ support mx, prEvent (f a) ≤ prEvent (g a) + prEvent (h a)) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) + prEvent (mx >>= h) := by
  have key := prEvent_bind_le_add_of_forall_le_of_support mx f g h (fun y => y) (fun y => y)
    (fun y => y) (by simpa only [id_map'] using hle)
  simpa only [id_map'] using key

/-- A constant bound on each continuation event survives a common draw. -/
theorem prEvent_bind_le_of_le {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop) {ε : ℝ≥0∞}
    (hle : ∀ a ∈ support mx, prEvent (f a) ≤ ε) : prEvent (mx >>= f) ≤ ε := by
  have key := prEvent_bind_le_of_forall_le_of_support mx f (fun y => y)
    (by simpa only [id_map'] using hle)
  simpa only [id_map'] using key

/-- The mass of an outcome after a draw is the event, after the same draw, that the continuation
returns it. -/
theorem evalDist_bind_singleton_eq_prEvent {α : Type} (mx : ProbComp α) (f : α → ProbComp Bool)
    (b : Bool) : 𝒟[mx >>= f] {b} = prEvent (mx >>= fun a => (fun x => x = b) <$> f a) := by
  rw [← prEvent_eq_evalDist_singleton, map_bind]

/-- A draw before a hidden-bit game over two continuations can be moved after the coin, into
both branches. -/
theorem evalDist_bind_coin_swap {α : Type} (mx : ProbComp α) (X Y : α → ProbComp Bool) :
    𝒟[mx >>= fun a => do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let z ← if b then X a else Y a
        pure (b == z)] =
      𝒟[do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let z ← if b then mx >>= X else mx >>= Y
        pure (b == z)] := by
  rw [OracleComp.evalDist_bind_bind_swap]
  congr 1
  refine bind_congr fun b => ?_
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]

end probHelpers

/-! ## The key-collision probability at a drawn table -/

section keyCollision

variable {ι₂ : Type} {spec₂ : OracleSpec ι₂} [MonadLiftT ProbComp (OracleComp spec₂)]

/-- The probability that, at one table drawn from `L.sample`, two independent key generations of
both legs agree on both public keys. -/
noncomputable def TableOracle.keyCollisionProb (L : TableOracle spec₂) (kem₁ : KEM PK₁ SK₁ C₁ K₁)
    (kem₂ : KEMScheme (OracleComp spec₂) K₂ PK₂ SK₂ C₂) : ℝ≥0∞ :=
  Pr{
    let g ← L.sample
    let a₀ ← kem₁.keygen
    let b₀ ← (L.kemAt kem₂ g).keygen
    let a₁ ← kem₁.keygen
    let b₁ ← (L.kemAt kem₂ g).keygen}[a₀.1 = a₁.1 ∧ b₀.1 = b₁.1]

end keyCollision

omit [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂] [DecidableEq K₁]
  [DecidableEq K₂] in
/-- At the trivial table, the key-collision probability is that of the `ProbComp` legs. -/
theorem TableOracle.unit_keyCollisionProb (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) :
    TableOracle.unit.keyCollisionProb kem₁ kem₂ = KEM.keyCollisionProb kem₁ kem₂ := by
  have hk : ∀ g : TableOracle.unit.Table, TableOracle.unit.kemAt kem₂ g = kem₂ := fun _ =>
    TableOracle.unit_kemAt kem₂
  simp only [TableOracle.keyCollisionProb, hk]
  rfl

/-! ## The simulation game averaged over the table -/

section mixed

variable {ι₂ : Type} {spec₂ : OracleSpec ι₂} [MonadLiftT ProbComp (OracleComp spec₂)]
  (L : TableOracle spec₂) (rt₂ : ProbCompRuntime (OracleComp spec₂)) (kem₁ : KEM PK₁ SK₁ C₁ K₁)
  (kem₂ : KEMScheme (OracleComp spec₂) K₂ PK₂ SK₂ C₂) (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
  (d₁ : SK₁ → C₁ → Option K₁) (d₂ : L.Table → SK₂ → C₂ → K₂)
  (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary)

/-- **Hops 1 and 2, averaged over the table.** The win bits of `gameReal` and `gameSim`, each
averaged over the table, are within the table-averaged bad event of `gameSim`. -/
theorem TableOracle.mixed_boolDist_gameReal_gameSim_le (hd₁ : DecapsFn kem₁ d₁)
    (hd₂ : ∀ g, DecapsFn (L.kemAt kem₂ g) (fun sk c => some (d₂ g sk c)))
    (hpk₁ : kem₁.PublicKeyBound p₁) (hpk₂ : ∀ g, (L.kemAt kem₂ g).PublicKeyBound p₂)
    (hfr : CiphertextFreeRider kem₁) :
    𝒟[L.sample >>= fun g =>
        HybRun.win <$> gameReal kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)].boolDist
        𝒟[L.sample >>= fun g =>
          HybRun.win <$> gameSim kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)] ≤
      Pr{let g ← L.sample; let r ← gameSim kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)}[
        r.bad (d₂ g)] := by
  have hE := fun g =>
    gameFresh_eqd_gameSim kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A) hpk₁ (hpk₂ g) hfr
  have hwin : ∀ g, Pr{let r ← gameFresh kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)}[
      r.win = true] =
      Pr{let r ← gameSim kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)}[r.win = true] := fun g =>
    (hE g).prEvent_eq _
  have hbad : ∀ g, Pr{let r ← gameFresh kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)}[
      r.bad (d₂ g)] =
      Pr{let r ← gameSim kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)}[r.bad (d₂ g)] := fun g =>
    (hE g).prEvent_eq _
  rw [Measure.boolDist_le_iff, evalDist_bind_singleton_eq_prEvent,
    evalDist_bind_singleton_eq_prEvent]
  constructor
  · refine prEvent_bind_le_add_of_le _ _ _ _ fun g _ => ?_
    have h := gameReal_win_le kem₁ (L.kemAt kem₂ g) p₁ p₂ d₁ (d₂ g) (L.advAt g A) hd₁ (hd₂ g)
      hpk₁ (hpk₂ g)
    rw [hwin g, hbad g] at h
    simpa only [Functor.map_map, Function.comp_def] using h
  · refine prEvent_bind_le_add_of_le _ _ _ _ fun g _ => ?_
    have h := gameFresh_win_le kem₁ (L.kemAt kem₂ g) p₁ p₂ d₁ (d₂ g) (L.advAt g A) hd₁ (hd₂ g)
      hpk₁ (hpk₂ g)
    rw [hwin g, hbad g] at h
    simpa only [Functor.map_map, Function.comp_def] using h

/-- **Step 3, averaged over the table.** The ciphertext-only leg-2 ANO-CCA advantage of `B_A`
under a runtime realizing `L` is the bias of the win bit of `gameSim` averaged over the table. -/
theorem TableOracle.mixed_anoAdvantage_eq (hrt : L.Realizes rt₂) :
    KEMScheme.ANO_CCA_Advantage (kem := kem₂) rt₂
        ((reductionB kem₁ kem₂ p₁ p₂ A).toUpstream kem₂) =
      𝒟[L.sample >>= fun g =>
        HybRun.win <$> gameSim kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)].boolBias := by
  rw [KEMScheme.ANO_CCA_Advantage_eq_game_bias, TableOracle.ANO_CCA_Game_evalDist hrt]
  congr 1
  refine evalDist_bind_congr_of_support _ _ _ fun g _ => ?_
  rw [TableOracle.anoAdvAt_reductionB]
  exact anoGame_reductionB kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)

/-- The union bound for the bad event, after the table draw. -/
theorem TableOracle.mixed_bad_le :
    Pr{let g ← L.sample; let r ← gameSim kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)}[
        r.bad (d₂ g)] ≤
      Pr{let g ← L.sample; let r ← gameSim kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)}[
          r.keyEq] +
        (Pr{let g ← L.sample; let r ← gameSim kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)}[
            r.preHit] +
          (Pr{let g ← L.sample; let r ← gameSim kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)}[
              r.decFail (d₂ g)] +
            (Pr{let g ← L.sample; let r ← gameSim kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)}[
                r.hitKey] +
              Pr{let g ← L.sample; let r ← gameSim kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)}[
                r.hitOther (d₂ g)]))) := by
  refine (prEvent_bind_le_add_of_le _ _ _ _ fun g _ => prEvent_or_le _ _ _).trans ?_
  gcongr
  refine (prEvent_bind_le_add_of_le _ _ _ _ fun g _ => prEvent_or_le _ _ _).trans ?_
  gcongr
  refine (prEvent_bind_le_add_of_le _ _ _ _ fun g _ => prEvent_or_le _ _ _).trans ?_
  gcongr
  exact prEvent_bind_le_add_of_le _ _ _ _ fun g _ => prEvent_or_le _ _ _

/-- **The key-collision term, averaged over the table.** -/
theorem TableOracle.mixed_keyEq_eq :
    Pr{let g ← L.sample; let r ← gameSim kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)}[r.keyEq] =
      L.keyCollisionProb kem₁ kem₂ := by
  unfold TableOracle.keyCollisionProb
  refine prEvent_bind_congr_of_support _ _ _ fun g _ => ?_
  exact prEvent_keyEq_eq kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)

/-- **The pre-challenge hit term, averaged over the table.** -/
theorem TableOracle.mixed_preHit_le {qPre qPost qDpre : ℕ} {γ : ℝ≥0∞}
    (hq : MakesAtMostCombinerQueries kem₁ kem₂ p₁ p₂ A qPre qPost qDpre)
    (hγ : ∀ g, CtSpread (L.kemAt kem₂ g) γ) :
    Pr{let g ← L.sample; let r ← gameSim kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)}[r.preHit] ≤
      qDpre * γ :=
  prEvent_bind_le_of_le _ _ fun g _ =>
    prEvent_preHit_le kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A) (L.makesAtMost_advAt hq g) (hγ g)

/-- **The correctness-failure term, averaged over the table.** It is the correctness-failure
probability of the leg-2 KEM under a runtime realizing `L`. -/
theorem TableOracle.mixed_decFail_eq (hrt : L.Realizes rt₂)
    (hd₂ : ∀ g, DecapsFn (L.kemAt kem₂ g) (fun sk c => some (d₂ g sk c))) :
    Pr{let g ← L.sample; let r ← gameSim kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)}[
        r.decFail (d₂ g)] =
      rt₂.evalDist kem₂.correctnessExperiment {false} := by
  rw [TableOracle.correctnessExperiment_evalDist hrt kem₂, evalDist_bind_singleton_eq_prEvent]
  refine prEvent_bind_congr_of_support _ _ _ fun g _ => ?_
  rw [prEvent_decFail_eq kem₁ (L.kemAt kem₂ g) p₁ p₂ (d₂ g) (L.advAt g A) (hd₂ g),
    prEvent_eq_evalDist_singleton]

/-- The leg-2 IND-CCA advantage of `C_A` under a runtime realizing `L` is the distance between
its two fixed-branch runs, each averaged over the table. -/
theorem TableOracle.mixed_indAdvantage_eq [SampleableType K₂] (hrt : L.Realizes rt₂) :
    KEMScheme.IND_CCA_Advantage rt₂ (reductionC kem₁ kem₂ p₁ p₂ A) =
      𝒟[L.sample >>= fun g =>
          indBranch kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A) true].boolDist
        𝒟[L.sample >>= fun g => indBranch kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A) false] := by
  rw [KEMScheme.IND_CCA_Advantage, TableOracle.IND_CCA_Game_evalDist hrt]
  simp only [TableOracle.indAdvAt_reductionC]
  rw [evalDist_bind_congr_of_support L.sample _ _ fun g _ =>
      (indGame_eqd_coin kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)).evalDist_eq,
    evalDist_bind_coin_swap]
  exact evalDist_boolBias_bind_coin _ _ _ (evalDist_uniformBool_apply true)
    (evalDist_uniformBool_apply false)

/-- **The challenge-key hit term, averaged over the table.** The averaged hit event is the
`true` mass of the averaged real branch of `C_A`; the averaged random branch has `true` mass at
most `(qPre + qPost) / |K₂|`, and the distance between the averaged branches is the IND-CCA
advantage under `rt₂`. -/
theorem TableOracle.mixed_hitKey_le [SampleableType K₂] [Fintype K₂] {qPre qPost qDpre : ℕ}
    (hrt : L.Realizes rt₂) (hq : MakesAtMostCombinerQueries kem₁ kem₂ p₁ p₂ A qPre qPost qDpre) :
    Pr{let g ← L.sample; let r ← gameSim kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)}[r.hitKey] ≤
      KEMScheme.IND_CCA_Advantage rt₂ (reductionC kem₁ kem₂ p₁ p₂ A) +
        ((qPre + qPost : ℕ) : ℝ≥0∞) / (Fintype.card K₂ : ℝ≥0∞) := by
  have hT :
      Pr{let g ← L.sample; let r ← gameSim kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)}[
          r.hitKey] =
        𝒟[L.sample >>= fun g => indBranch kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A) true]
          {true} := by
    rw [evalDist_bind_singleton_eq_prEvent]
    refine prEvent_bind_congr_of_support _ _ _ fun g _ => ?_
    have h := (indBranch_true_eqd kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)).prEvent_eq
      (fun x => x = true)
    simp only [Functor.map_map, decide_eq_true_eq] at h
    exact h
  have hF :
      𝒟[L.sample >>= fun g => indBranch kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A) false]
          {true} ≤
        ((qPre + qPost : ℕ) : ℝ≥0∞) / (Fintype.card K₂ : ℝ≥0∞) := by
    rw [evalDist_bind_singleton_eq_prEvent]
    refine prEvent_bind_le_of_le _ _ fun g _ => ?_
    rw [prEvent_eq_evalDist_singleton]
    exact indBranch_false_le kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A) (L.makesAtMost_advAt hq g)
  rw [hT, TableOracle.mixed_indAdvantage_eq L rt₂ kem₁ kem₂ p₁ p₂ A hrt, add_comm]
  exact (Measure.apply_true_le_add_boolDist _ _).trans (add_le_add hF le_rfl)

/-- **The unintended-key term, averaged over the table.** It is the unintended-key advantage of
`D_A` under a runtime realizing `L`. -/
theorem TableOracle.mixed_hitOther_eq {qPre qPost qDpre : ℕ} (hrt : L.Realizes rt₂)
    (hq : MakesAtMostCombinerQueries kem₁ kem₂ p₁ p₂ A qPre qPost qDpre)
    (hd₂ : ∀ g, DecapsFn (L.kemAt kem₂ g) (fun sk c => some (d₂ g sk c))) :
    Pr{let g ← L.sample; let r ← gameSim kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)}[
        r.hitOther (d₂ g)] =
      ENNReal.ofReal (UKG_Advantage kem₂ rt₂ (qPre + qPost) (reductionD kem₁ kem₂ p₁ p₂ A)) := by
  unfold UKG_Advantage
  rw [TableOracle.UKG_Game_evalDist hrt, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp only [TableOracle.ukgAdvAt_reductionD]
  rw [evalDist_bind_singleton_eq_prEvent]
  refine prEvent_bind_congr_of_support _ _ _ fun g _ => ?_
  rw [prEvent_hitOther_eq kem₁ (L.kemAt kem₂ g) p₁ p₂ (d₂ g) (L.advAt g A)
    (L.makesAtMost_advAt hq g) (hd₂ g)]
  unfold UKG_Advantage
  rw [ProbCompRuntime.probComp_evalDist, ENNReal.ofReal_toReal (measure_ne_top _ _),
    prEvent_eq_evalDist_singleton]

end mixed

/-! ## The bound for a table-form second leg -/

section general

variable {ι₂ : Type} {spec₂ : OracleSpec ι₂} [MonadLiftT ProbComp (OracleComp spec₂)]
  [LawfulMonadLiftT ProbComp (OracleComp spec₂)]

/-- **CCA anonymity of the random-oracle hybrid with a table-form second leg.** Leg 2 is a KEM
over `OracleComp spec₂` whose oracle has the table form `L`. The adversary `A` is a
key-revealing ANO-CCA adversary against the parallel hybrid; `hq` bounds only its direct
combiner queries (`qPre` before and `qPost` after the challenge) and its decapsulation queries
before the challenge (`qDpre`), not its `spec₂` queries.

The left side is measured under the bespoke runtime `L.hybridRuntime`, which draws one leg-2
table up front from `L.sample` and samples the combiner lazily from an empty table; it is not
`ProbCompRuntime.rom`. The leg-2 terms are measured under any runtime `rt₂` that realizes `L`
(`hrt`); for example `ProbCompRuntime.rom hashSpec` realizes the uniform table
`TableOracle.uniform hashSpec` of an oracle with a finite domain
(`TableOracle.uniform_realizes_rom`).

The advantage is at most the ciphertext-only leg-2 ANO-CCA advantage of `B_A`, plus twice the
sum of: the key-collision probability at a drawn table; `qDpre · γ`, where `CtSpread γ` must hold
at every table, so `γ` is a worst case over tables; the leg-2 correctness error `δ₂` of `kem₂`
under `rt₂`, that is, averaged over the table; the leg-2 IND-CCA advantage of `C_A` plus
`(qPre + qPost) / |K₂|`; and the unintended-key advantage of `D_A` at list length
`qPre + qPost`. `DecapsFn` and `PublicKeyBound` must also hold at every table. -/
theorem hybrid_ANO_CCA_Advantage_le_of_realizes (L : TableOracle spec₂)
    (rt₂ : ProbCompRuntime (OracleComp spec₂)) (kem₁ : KEM PK₁ SK₁ C₁ K₁)
    (kem₂ : KEMScheme (OracleComp spec₂) K₂ PK₂ SK₂ C₂) (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (d₁ : SK₁ → C₁ → Option K₁) (d₂ : L.Table → SK₂ → C₂ → K₂)
    (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary) [SampleableType K₂] [Fintype K₂]
    {qPre qPost qDpre : ℕ} {γ δ₂ : ℝ≥0∞} (hrt : L.Realizes rt₂)
    (hq : MakesAtMostCombinerQueries kem₁ kem₂ p₁ p₂ A qPre qPost qDpre)
    (hd₁ : DecapsFn kem₁ d₁) (hd₂ : ∀ g, DecapsFn (L.kemAt kem₂ g) (fun sk c => some (d₂ g sk c)))
    (hpk₁ : kem₁.PublicKeyBound p₁) (hpk₂ : ∀ g, (L.kemAt kem₂ g).PublicKeyBound p₂)
    (hγ : ∀ g, CtSpread (L.kemAt kem₂ g) γ)
    (hδ : rt₂.evalDist kem₂.correctnessExperiment {false} ≤ δ₂)
    (hfr : CiphertextFreeRider kem₁) :
    (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Advantage (L.hybridRuntime (K := K)) A ≤
      KEMScheme.ANO_CCA_Advantage (kem := kem₂) rt₂
          ((reductionB kem₁ kem₂ p₁ p₂ A).toUpstream kem₂) +
        2 * (L.keyCollisionProb kem₁ kem₂ + qDpre * γ + δ₂ +
          (KEMScheme.IND_CCA_Advantage rt₂ (reductionC kem₁ kem₂ p₁ p₂ A) +
            ((qPre + qPost : ℕ) : ℝ≥0∞) / (Fintype.card K₂ : ℝ≥0∞)) +
          ENNReal.ofReal (UKG_Advantage kem₂ rt₂ (qPre + qPost)
            (reductionD kem₁ kem₂ p₁ p₂ A))) := by
  rw [KEMScheme.ANO_CCA_Advantage_eq_game_bias, TableOracle.hybrid_ANO_CCA_Game_evalDist,
    TableOracle.mixed_anoAdvantage_eq L rt₂ kem₁ kem₂ p₁ p₂ A hrt]
  refine (Measure.boolBias_le_add_two_mul_boolDist _ 𝒟[L.sample >>= fun g =>
    HybRun.win <$> gameSim kem₁ (L.kemAt kem₂ g) p₁ p₂ (L.advAt g A)]).trans ?_
  gcongr
  refine (TableOracle.mixed_boolDist_gameReal_gameSim_le L kem₁ kem₂ p₁ p₂ d₁ d₂ A hd₁ hd₂ hpk₁
    hpk₂ hfr).trans ?_
  refine (TableOracle.mixed_bad_le L kem₁ kem₂ p₁ p₂ d₂ A).trans ?_
  rw [TableOracle.mixed_keyEq_eq,
    TableOracle.mixed_hitOther_eq L rt₂ kem₁ kem₂ p₁ p₂ d₂ A hrt hq hd₂]
  have hpre := TableOracle.mixed_preHit_le L kem₁ kem₂ p₁ p₂ A hq hγ
  have hdec := (TableOracle.mixed_decFail_eq L rt₂ kem₁ kem₂ p₁ p₂ d₂ A hrt hd₂).trans_le hδ
  have hhit := TableOracle.mixed_hitKey_le L rt₂ kem₁ kem₂ p₁ p₂ A hrt hq
  refine (add_le_add le_rfl (add_le_add hpre (add_le_add hdec (add_le_add hhit le_rfl)))).trans
    (le_of_eq ?_)
  ring

end general

/-! ## The bound for a `ProbComp` second leg -/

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

/-- **CCA anonymity of the random-oracle hybrid.** For a key-revealing ANO-CCA adversary `A`
against the parallel hybrid with a lazily sampled random-oracle combiner, making at most
`qPre`/`qPost` direct combiner queries before/after the challenge and `qDpre` decapsulation
queries before it, the advantage is at most the ciphertext-only leg-2 ANO-CCA advantage of
`B_A`, plus twice the sum of: the key-collision probability, `qDpre · γ` (pre-challenge hits on
the challenge's leg-2 ciphertext), the leg-2 correctness error `δ₂`, the leg-2 IND-CCA advantage
of `C_A` plus `(qPre + qPost) / |K₂|` (direct queries at the challenge key), and the
unintended-key advantage of `D_A` at list length `qPre + qPost`. This is
`hybrid_ANO_CCA_Advantage_le_of_realizes` at the trivial table `TableOracle.unit`. -/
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
  have hk : ∀ g : TableOracle.unit.Table, TableOracle.unit.kemAt kem₂ g = kem₂ := fun _ =>
    TableOracle.unit_kemAt kem₂
  have h := hybrid_ANO_CCA_Advantage_le_of_realizes TableOracle.unit ProbCompRuntime.probComp
    kem₁ kem₂ p₁ p₂ d₁ (fun _ => d₂) A (γ := γ) (δ₂ := δ₂) TableOracle.unit_realizes hq hd₁
    (fun g => by rw [hk g]; exact hd₂) hpk₁ (fun g => by rw [hk g]; exact hpk₂)
    (fun g => by rw [hk g]; exact hγ) (by rw [ProbCompRuntime.probComp_evalDist]; exact hδ) hfr
  rwa [TableOracle.unit_hybrid_ANO_CCA_Advantage, TableOracle.unit_keyCollisionProb] at h

end bound

end KEM
end PqStealth
