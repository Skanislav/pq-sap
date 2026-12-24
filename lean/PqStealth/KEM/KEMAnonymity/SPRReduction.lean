import PqStealth.KEM.KEMAnonymity.Oracle
import ToMathlib.MeasureTheory.Measure.Bool
import VCVio.CryptoFoundations.KeyEncapMech
import VCVio.EvalDist.Kernel
import VCVio.OracleComp.EvalDist.AnswerMeasure

/-!
# The SPR reduction for ANO-CCA

The hidden-bit ANO-CCA advantage is at most the sum of the two per-branch SPR terms, for a
general `ProbCompRuntime`.

## Main statements

* `PqStealth.KEM.ANO_CCA_Advantage_le_of_spr_full`: the ANO-CCA SPR bound for the full CCA
  adversary
* `PqStealth.KEM.ANO_CCA_Advantage_le_of_spr`: the ANO-CCA SPR bound for the oracle-ignoring
  lift `adv.toANO_CCA`
-/

open OracleComp OracleSpec MeasureTheory

namespace PqStealth

namespace KEM

section OracleGames

/-! ### The SPR reduction: ANO-CCA advantage ≤ sum of per-branch SPR terms

For the oracle-ignoring CPA-to-CCA lift `adv.toANO_CCA`, the hidden-bit ANO-CCA
advantage decomposes — via the fair-coin hidden-bit lemma — into the
distinguishing advantage between the two fixed-branch CCA experiments, which is
then bounded branch-by-branch by the SPR (simulated pseudo-randomness)
advantage of replacing the challenge encapsulation with the key-independent
simulator `sim`. All distribution-level steps are proved for a general
`ProbCompRuntime`, passing the required coherence of `runtime.evalDist` with
`pure`/`>>=`, its agreement with `𝒟` on lifted `ProbComp` sampling, and its
totality on `Bool`-valued computations as explicit hypotheses — exactly the
pattern of VCVio's `ind_cpa_one_time_bias_advantage_compose_with_dem_le`. -/

/-- Fixed-branch ANO-CCA experiment: the hidden bit is fixed to `b`, so the
challenge ciphertext is always encapsulated to public key `b`; both
decapsulation oracles stay live (pre-challenge unmasked, post-challenge masking
its own challenge); observation is the runtime's output measure. -/
noncomputable def ANO_CCA_Branch {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) [DecidableEq C]
    [OracleSpec.AnswerMeasure spec]
    (adv : ANO_CCA_Adversary spec PK C K) (b : Bool) : Measure Bool :=
  runtime.evalDist do
    let (pk0, sk0) ← kem.keygen
    let (pk1, sk1) ← kem.keygen
    let st ← simulateQ (anoPreChallengeImpl kem sk0 sk1) (adv.preChallenge pk0 pk1)
    let (cStar, _) ← kem.encaps (if b then pk1 else pk0)
    simulateQ (anoPostChallengeImpl kem sk0 sk1 cStar) (adv.postChallenge st cStar)

/-- Key-independent simulator branch: the challenge ciphertext is drawn from
`sim` instead of an encapsulation, both decapsulation oracles stay live, and the
adversary's verdict is returned (output measure). -/
noncomputable def ANO_CCA_SimBranch {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) [DecidableEq C]
    [OracleSpec.AnswerMeasure spec]
    (adv : ANO_CCA_Adversary spec PK C K) (sim : ProbComp C) : Measure Bool :=
  runtime.evalDist do
    let (pk0, sk0) ← kem.keygen
    let (pk1, sk1) ← kem.keygen
    let st ← simulateQ (anoPreChallengeImpl kem sk0 sk1) (adv.preChallenge pk0 pk1)
    let cStar ← runtime.liftProbComp sim
    simulateQ (anoPostChallengeImpl kem sk0 sk1 cStar) (adv.postChallenge st cStar)

/-- SPR (simulated pseudo-randomness) advantage of branch `b`: the distinguishing
advantage between honestly encapsulating the challenge ciphertext under public
key `b` and drawing it from the key-independent simulator `sim`. -/
noncomputable def ANO_SPR_Term {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}
    [OracleSpec.AnswerMeasure spec]
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec)) [DecidableEq C]
    (adv : ANO_CCA_Adversary spec PK C K) (sim : ProbComp C) (b : Bool) : ℝ :=
  (ANO_CCA_Branch kem runtime adv b).boolDistAdvantage (ANO_CCA_SimBranch kem runtime adv sim)

/-- **Coin hoist for the hidden-bit ANO-CCA game.** The game draws its coin
mid-chain (after both key generations and the pre-challenge phase); under the
runtime's monad-morphism laws it equals the fair coin drawn first, followed by
the fixed-`b` branch and the comparison with `b`.

This is a statement about denoted measures, not about programs: `OracleComp`
is a free monad, so the two orders are different computations. The hoist is
`Measure.bind_bind_swap`, which applies because every runtime observation is a
subprobability (hence s-finite) measure. -/
theorem ANO_CCA_Game_eq_coin_bind_branch {ι : Type} {spec : OracleSpec ι}
    [OracleSpec.AnswerMeasure spec]
    {K PK SK C : Type} [DecidableEq C]
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec))
    (adv : ANO_CCA_Adversary spec PK C K)
    (heval_pure : ∀ {α : Type} [MeasurableSpace α] (a : α),
      runtime.evalDist (pure a : OracleComp spec α) = Measure.dirac a)
    (heval_bind : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      (mx : OracleComp spec α)
      (f : α → OracleComp spec β),
      Measurable (fun a => runtime.evalDist (f a)) →
      runtime.evalDist (mx >>= f) =
        Measure.bind (runtime.evalDist mx) fun a => runtime.evalDist (f a))
    (heval_liftProbComp : ∀ {α : Type} [MeasurableSpace α] (pc : ProbComp α),
      runtime.evalDist (runtime.liftProbComp pc) = 𝒟[pc]) :
    ANO_CCA_Game kem runtime adv =
      (𝒟[($ᵗ Bool : ProbComp Bool)]).bind fun b =>
        (ANO_CCA_Branch kem runtime adv b).bind fun z => Measure.dirac (b == z) := by
  let T := (PK × SK) × (PK × SK) × adv.State
  let _ : MeasurableSpace T := ⊤
  -- The coin-free prefix, and the coin-dependent suffix of each branch.
  let P : OracleComp spec T :=
    kem.keygen >>= fun k0 => kem.keygen >>= fun k1 =>
      simulateQ (anoPreChallengeImpl kem k0.2 k1.2) (adv.preChallenge k0.1 k1.1) >>= fun st =>
        pure (k0, k1, st)
  let R : T → Bool → OracleComp spec Bool := fun t b =>
    kem.encaps (if b then t.2.1.1 else t.1.1) >>= fun ck =>
      simulateQ (anoPostChallengeImpl kem t.1.2 t.2.1.2 ck.1) (adv.postChallenge t.2.2 ck.1)
  have hG : ANO_CCA_Game kem runtime adv = runtime.evalDist (P >>= fun t =>
      runtime.liftProbComp ($ᵗ Bool) >>= fun b => R t b >>= fun b' => pure (b == b')) := by
    simp only [ANO_CCA_Game, P, R, bind_assoc, pure_bind]
  have hB : ∀ b, ANO_CCA_Branch kem runtime adv b =
      runtime.evalDist (P >>= fun t => R t b) := by
    intro b
    simp only [ANO_CCA_Branch, P, R, bind_assoc, pure_bind]
  have hfinP : SFinite (runtime.evalDist P) :=
    inferInstanceAs (SFinite (runtime.toSemanticsVia.evalDist P))
  have hcoin : (fun t => runtime.evalDist (runtime.liftProbComp ($ᵗ Bool) >>= fun b =>
        R t b >>= fun b' => pure (b == b'))) =
      fun t => (𝒟[($ᵗ Bool : ProbComp Bool)]).bind fun b =>
        runtime.evalDist (R t b >>= fun b' => pure (b == b')) :=
    funext fun t => by rw [heval_bind _ _ Measurable.of_discrete, heval_liftProbComp]
  rw [hG, heval_bind _ _ Measurable.of_discrete, hcoin, MeasureTheory.Measure.bind_bind_swap _ _
    (measurable_from_prod_countable_left fun _ => Measurable.of_discrete)]
  refine congrArg _ (funext fun b => ?_)
  calc (runtime.evalDist P).bind (fun t => runtime.evalDist (R t b >>= fun b' => pure (b == b')))
      = runtime.evalDist (P >>= fun t => R t b >>= fun b' => pure (b == b')) :=
        (heval_bind _ _ Measurable.of_discrete).symm
    _ = runtime.evalDist ((P >>= fun t => R t b) >>= fun z => pure (b == z)) :=
        congrArg _ (bind_assoc P (fun t => R t b) fun z => pure (b == z)).symm
    _ = (runtime.evalDist (P >>= fun t => R t b)).bind fun z => runtime.evalDist
          (pure (b == z) : OracleComp spec Bool) :=
        heval_bind _ _ Measurable.of_discrete
    _ = (ANO_CCA_Branch kem runtime adv b).bind fun z => Measure.dirac (b == z) := by
        simp only [hB, heval_pure]

/-- The SPR reduction: the ANO-CCA advantage of the oracle-ignoring lift
`adv.toANO_CCA` is at most the sum of the per-branch SPR terms. The proof has
two stages:

* **Hidden-bit decomposition.** The single ANO-CCA game equals a fair-coin
  branch over the two fixed-branch experiments — the branches re-run exactly
  the game's own phases for the lift `adv.toANO_CCA`, and the coin is hoisted
  in front at the measure level (`ANO_CCA_Game_eq_coin_bind_branch`) — so its
  bias advantage equals the distinguishing advantage between the branches
  (`Measure.boolBiasAdvantage_bind_coin`, with the fair-coin probabilities from
  `SampleableType.evalDist_uniformSample_singleton`).

* **Branch-wise SPR bound.** The `true` SPR term is definitionally the
  `true`-branch-to-simulator distinguishing advantage, and the `false` term is
  the same advantage with arguments flipped (`boolDistAdvantage_comm`); one application
  of `boolDistAdvantage_triangle` through the key-independent simulator branch
  bounds the inter-branch advantage by their sum.

The coherence hypotheses on the general `runtime` are the standard ones:
monad-morphism laws for `runtime.evalDist` (`heval_pure`, `heval_bind`),
agreement with `𝒟` on lifted `ProbComp` sampling (`heval_liftProbComp`, giving
the fair coin), and totality on `Bool`-valued computations (`hnf`, giving the
per-branch totality the coin-branch decomposition requires). -/
theorem ANO_CCA_Advantage_le_of_spr {ι : Type} {spec : OracleSpec ι}
    [OracleSpec.UniformAnswerMeasure spec]
    {K PK SK C : Type} [DecidableEq C]
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec))
    (adv : ANO_Adversary spec PK C)
    (sim : ProbComp C)
    (heval_pure : ∀ {α : Type} [MeasurableSpace α] (a : α),
      runtime.evalDist (pure a : OracleComp spec α) = Measure.dirac a)
    (heval_bind : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      (mx : OracleComp spec α)
      (f : α → OracleComp spec β),
      Measurable (fun a => runtime.evalDist (f a)) →
      runtime.evalDist (mx >>= f) =
        Measure.bind (runtime.evalDist mx) fun a => runtime.evalDist (f a))
    (heval_liftProbComp : ∀ {α : Type} [MeasurableSpace α] (pc : ProbComp α),
      runtime.evalDist (runtime.liftProbComp pc) = 𝒟[pc])
    (hnf : ∀ (mx : OracleComp spec Bool),
      runtime.evalDist mx {true} + runtime.evalDist mx {false} = 1)
    {sprTrue sprFalse : ℝ}
    (hT : ANO_SPR_Term kem runtime adv.toANO_CCA sim true ≤ sprTrue)
    (hF : ANO_SPR_Term kem runtime adv.toANO_CCA sim false ≤ sprFalse) :
    ANO_CCA_Advantage kem runtime adv.toANO_CCA ≤ sprTrue + sprFalse := by
  -- Fairness of the uniform `Bool` coin, read through `𝒟`.
  have hcoin : 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = 1 / 2 ∧
      𝒟[($ᵗ Bool : ProbComp Bool)] {false} = 1 / 2 := by
    have htrue := SampleableType.evalDist_uniformSample_singleton (α := Bool) true
    have hfalse := SampleableType.evalDist_uniformSample_singleton (α := Bool) false
    have hcard : ((Fintype.card Bool : ℕ) : ENNReal) = 2 := by
      rw [Fintype.card_bool]; norm_num
    rw [hcard] at htrue hfalse
    exact ⟨by rw [htrue]; norm_num, by rw [hfalse]; norm_num⟩
  -- Stage 1: the hidden-bit ANO-CCA game of the lift is the fair-coin branch
  -- over the two fixed branches, with the coin drawn first.
  have hgame : ANO_CCA_Game kem runtime adv.toANO_CCA =
      (𝒟[($ᵗ Bool : ProbComp Bool)]).bind fun b =>
        (if b then ANO_CCA_Branch kem runtime adv.toANO_CCA true
              else ANO_CCA_Branch kem runtime adv.toANO_CCA false) |>.bind
          fun z => Measure.dirac (b == z) := by
    rw [ANO_CCA_Game_eq_coin_bind_branch kem runtime _ heval_pure heval_bind heval_liftProbComp]
    refine congrArg _ (funext fun b => ?_)
    cases b <;> rfl
  -- Stage 2: the bias of the hidden-bit game is the distinguishing advantage
  -- between the branches; totality of each branch is `hnf` at the branch
  -- experiment (`ANO_CCA_Branch … b` is `runtime.evalDist` of an
  -- `OracleComp spec Bool` computation).
  have h_cca : ANO_CCA_Advantage kem runtime adv.toANO_CCA =
      (ANO_CCA_Branch kem runtime adv.toANO_CCA true).boolDistAdvantage
        (ANO_CCA_Branch kem runtime adv.toANO_CCA false) := by
    have htotT : ANO_CCA_Branch kem runtime adv.toANO_CCA true {true} +
        ANO_CCA_Branch kem runtime adv.toANO_CCA true {false} = 1 := hnf _
    have htotF : ANO_CCA_Branch kem runtime adv.toANO_CCA false {true} +
        ANO_CCA_Branch kem runtime adv.toANO_CCA false {false} = 1 := hnf _
    have htT_top : ANO_CCA_Branch kem runtime adv.toANO_CCA true {true} +
        ANO_CCA_Branch kem runtime adv.toANO_CCA true {false} < ⊤ := by
      rw [htotT]; exact ENNReal.one_lt_top
    have htF_top : ANO_CCA_Branch kem runtime adv.toANO_CCA false {true} +
        ANO_CCA_Branch kem runtime adv.toANO_CCA false {false} < ⊤ := by
      rw [htotF]; exact ENNReal.one_lt_top
    have : IsFiniteMeasure (ANO_CCA_Branch kem runtime adv.toANO_CCA true) :=
      ⟨by rw [← MeasureTheory.Measure.apply_true_add_apply_false]; exact htT_top⟩
    have : IsFiniteMeasure (ANO_CCA_Branch kem runtime adv.toANO_CCA false) :=
      ⟨by rw [← MeasureTheory.Measure.apply_true_add_apply_false]; exact htF_top⟩
    rw [ANO_CCA_Advantage, hgame]
    exact MeasureTheory.Measure.boolBiasAdvantage_bind_coin (coin := 𝒟[($ᵗ Bool : ProbComp Bool)])
      hcoin.1 hcoin.2 htotT htotF
  -- Stage 3: branch-wise SPR bounds via the triangle inequality. The `true`
  -- SPR term is definitionally the `true`-branch-to-simulator advantage; the
  -- `false` SPR term is the same advantage read on the other argument order.
  have htriT : (ANO_CCA_Branch kem runtime adv.toANO_CCA true).boolDistAdvantage
      (ANO_CCA_Branch kem runtime adv.toANO_CCA false) ≤
      ANO_SPR_Term kem runtime adv.toANO_CCA sim true +
      ANO_SPR_Term kem runtime adv.toANO_CCA sim false := by
    have hfinT : IsFiniteMeasure (ANO_CCA_Branch kem runtime adv.toANO_CCA true) :=
      ⟨by rw [← MeasureTheory.Measure.apply_true_add_apply_false]; exact (hnf _).trans_lt ENNReal.one_lt_top⟩
    have hfinS : IsFiniteMeasure (ANO_CCA_SimBranch kem runtime adv.toANO_CCA sim) :=
      ⟨by rw [← MeasureTheory.Measure.apply_true_add_apply_false]; exact (hnf _).trans_lt ENNReal.one_lt_top⟩
    have hfinF : IsFiniteMeasure (ANO_CCA_Branch kem runtime adv.toANO_CCA false) :=
      ⟨by rw [← MeasureTheory.Measure.apply_true_add_apply_false]; exact (hnf _).trans_lt ENNReal.one_lt_top⟩
    have := hfinT; have := hfinS; have := hfinF
    have h := MeasureTheory.Measure.boolDistAdvantage_triangle
      (μ := ANO_CCA_Branch kem runtime adv.toANO_CCA true)
      (ν := ANO_CCA_SimBranch kem runtime adv.toANO_CCA sim)
      (ρ := ANO_CCA_Branch kem runtime adv.toANO_CCA false)
    rw [show ANO_SPR_Term kem runtime adv.toANO_CCA sim false =
        (ANO_CCA_SimBranch kem runtime adv.toANO_CCA sim).boolDistAdvantage
          (ANO_CCA_Branch kem runtime adv.toANO_CCA false) from
        MeasureTheory.Measure.boolDistAdvantage_comm _ _]
    exact h
  calc ANO_CCA_Advantage kem runtime adv.toANO_CCA
      = (ANO_CCA_Branch kem runtime adv.toANO_CCA true).boolDistAdvantage
          (ANO_CCA_Branch kem runtime adv.toANO_CCA false) := h_cca
    _ ≤ ANO_SPR_Term kem runtime adv.toANO_CCA sim true +
        ANO_SPR_Term kem runtime adv.toANO_CCA sim false := htriT
    _ ≤ sprTrue + sprFalse := add_le_add hT hF

/-- **The ANO-CCA SPR bound for the FULL CCA adversary** — the
decomposition and the branch-wise SPR triangle are generic in the adversary:
the lift-specific step in the earlier theorem (`toANO_CCA`'s phases re-running)
was never needed for the coin-branch rewrite — the game's own phases are what
the branch experiments re-run, for *any* adversary. Hence a decap-*querying*
adversary's ANO-CCA advantage is bounded by the same two per-branch SPR terms:
distinguishing honest encapsulation under key `b` from the key-independent
simulator `sim`, in the full CCA context with live decapsulation oracles.

This is Xagawa's Theorem 2.5 (SPR-CCA ⇒ ANON-CCA, ePrint 2021/1323), which Maram–Xagawa
(PKC 2023, ePrint 2022/1696) also use; `SPRCCA` restates the two terms as SPR-CCA advantages
of named reductions. What remains is bounding those terms at ML-KEM-768. Same
runtime-coherence hypotheses as the lifted variant. -/
theorem ANO_CCA_Advantage_le_of_spr_full {ι : Type} {spec : OracleSpec ι}
    [OracleSpec.UniformAnswerMeasure spec]
    {K PK SK C : Type} [DecidableEq C]
    (kem : KEMScheme (OracleComp spec) K PK SK C)
    (runtime : ProbCompRuntime (OracleComp spec))
    (adv : ANO_CCA_Adversary spec PK C K)
    (sim : ProbComp C)
    (heval_pure : ∀ {α : Type} [MeasurableSpace α] (a : α),
      runtime.evalDist (pure a : OracleComp spec α) = Measure.dirac a)
    (heval_bind : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      (mx : OracleComp spec α)
      (f : α → OracleComp spec β),
      Measurable (fun a => runtime.evalDist (f a)) →
      runtime.evalDist (mx >>= f) =
        Measure.bind (runtime.evalDist mx) fun a => runtime.evalDist (f a))
    (heval_liftProbComp : ∀ {α : Type} [MeasurableSpace α] (pc : ProbComp α),
      runtime.evalDist (runtime.liftProbComp pc) = 𝒟[pc])
    (hnf : ∀ (mx : OracleComp spec Bool),
      runtime.evalDist mx {true} + runtime.evalDist mx {false} = 1)
    {sprTrue sprFalse : ℝ}
    (hT : ANO_SPR_Term kem runtime adv sim true ≤ sprTrue)
    (hF : ANO_SPR_Term kem runtime adv sim false ≤ sprFalse) :
    ANO_CCA_Advantage kem runtime adv ≤ sprTrue + sprFalse := by
  -- Fairness of the uniform `Bool` coin, read through `𝒟`.
  have hcoin : 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = 1 / 2 ∧
      𝒟[($ᵗ Bool : ProbComp Bool)] {false} = 1 / 2 := by
    have htrue := SampleableType.evalDist_uniformSample_singleton (α := Bool) true
    have hfalse := SampleableType.evalDist_uniformSample_singleton (α := Bool) false
    have hcard : ((Fintype.card Bool : ℕ) : ENNReal) = 2 := by
      rw [Fintype.card_bool]; norm_num
    rw [hcard] at htrue hfalse
    exact ⟨by rw [htrue]; norm_num, by rw [hfalse]; norm_num⟩
  -- Stage 1: the hidden-bit ANO-CCA game of the lift is the fair-coin branch
  -- over the two fixed branches, with the coin drawn first. Both sides of each
  -- branch are the same computation, because the game's adversary is exactly
  -- the lift `adv` whose phases the branch experiments re-run.
  have hgame : ANO_CCA_Game kem runtime adv =
      (𝒟[($ᵗ Bool : ProbComp Bool)]).bind fun b =>
        (if b then ANO_CCA_Branch kem runtime adv true
              else ANO_CCA_Branch kem runtime adv false) |>.bind
          fun z => Measure.dirac (b == z) := by
    rw [ANO_CCA_Game_eq_coin_bind_branch kem runtime _ heval_pure heval_bind heval_liftProbComp]
    refine congrArg _ (funext fun b => ?_)
    cases b <;> rfl
  -- Stage 2: the bias of the hidden-bit game is the distinguishing advantage
  -- between the branches; totality of each branch is `hnf` at the branch
  -- experiment (`ANO_CCA_Branch … b` is `runtime.evalDist` of an
  -- `OracleComp spec Bool` computation).
  have h_cca : ANO_CCA_Advantage kem runtime adv =
      (ANO_CCA_Branch kem runtime adv true).boolDistAdvantage
        (ANO_CCA_Branch kem runtime adv false) := by
    have htotT : ANO_CCA_Branch kem runtime adv true {true} +
        ANO_CCA_Branch kem runtime adv true {false} = 1 := hnf _
    have htotF : ANO_CCA_Branch kem runtime adv false {true} +
        ANO_CCA_Branch kem runtime adv false {false} = 1 := hnf _
    have htT_top : ANO_CCA_Branch kem runtime adv true {true} +
        ANO_CCA_Branch kem runtime adv true {false} < ⊤ := by
      rw [htotT]; exact ENNReal.one_lt_top
    have htF_top : ANO_CCA_Branch kem runtime adv false {true} +
        ANO_CCA_Branch kem runtime adv false {false} < ⊤ := by
      rw [htotF]; exact ENNReal.one_lt_top
    have : IsFiniteMeasure (ANO_CCA_Branch kem runtime adv true) :=
      ⟨by rw [← MeasureTheory.Measure.apply_true_add_apply_false]; exact htT_top⟩
    have : IsFiniteMeasure (ANO_CCA_Branch kem runtime adv false) :=
      ⟨by rw [← MeasureTheory.Measure.apply_true_add_apply_false]; exact htF_top⟩
    rw [ANO_CCA_Advantage, hgame]
    exact MeasureTheory.Measure.boolBiasAdvantage_bind_coin hcoin.1 hcoin.2 htotT htotF
  -- Stage 3: branch-wise SPR bounds via the triangle inequality. The `true`
  -- SPR term is definitionally the `true`-branch-to-simulator advantage; the
  -- `false` SPR term is the same advantage read on the other argument order.
  have htriT : (ANO_CCA_Branch kem runtime adv true).boolDistAdvantage
      (ANO_CCA_Branch kem runtime adv false) ≤
      ANO_SPR_Term kem runtime adv sim true +
      ANO_SPR_Term kem runtime adv sim false := by
    have hfinT : IsFiniteMeasure (ANO_CCA_Branch kem runtime adv true) :=
      ⟨by rw [← MeasureTheory.Measure.apply_true_add_apply_false]; exact (hnf _).trans_lt ENNReal.one_lt_top⟩
    have hfinS : IsFiniteMeasure (ANO_CCA_SimBranch kem runtime adv sim) :=
      ⟨by rw [← MeasureTheory.Measure.apply_true_add_apply_false]; exact (hnf _).trans_lt ENNReal.one_lt_top⟩
    have hfinF : IsFiniteMeasure (ANO_CCA_Branch kem runtime adv false) :=
      ⟨by rw [← MeasureTheory.Measure.apply_true_add_apply_false]; exact (hnf _).trans_lt ENNReal.one_lt_top⟩
    have := hfinT; have := hfinS; have := hfinF
    have h := MeasureTheory.Measure.boolDistAdvantage_triangle
      (μ := ANO_CCA_Branch kem runtime adv true)
      (ν := ANO_CCA_SimBranch kem runtime adv sim)
      (ρ := ANO_CCA_Branch kem runtime adv false)
    rw [show ANO_SPR_Term kem runtime adv sim false =
        (ANO_CCA_SimBranch kem runtime adv sim).boolDistAdvantage
          (ANO_CCA_Branch kem runtime adv false) from
        MeasureTheory.Measure.boolDistAdvantage_comm _ _]
    exact h
  calc ANO_CCA_Advantage kem runtime adv
      = (ANO_CCA_Branch kem runtime adv true).boolDistAdvantage
          (ANO_CCA_Branch kem runtime adv false) := h_cca
    _ ≤ ANO_SPR_Term kem runtime adv sim true +
        ANO_SPR_Term kem runtime adv sim false := htriT
    _ ≤ sprTrue + sprFalse := add_le_add hT hF

end OracleGames

end KEM

end PqStealth
