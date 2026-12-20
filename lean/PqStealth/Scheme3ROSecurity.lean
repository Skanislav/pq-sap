import PqStealth.Scheme3
import PqStealth.CombinerCollision
import PqStealth.SharedSecretHiding
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBadCoupling

/-! Passive, post-announcement access to the scheme-3 combiner random oracle. -/

open OracleComp OracleSpec ENNReal MeasureTheory ProbabilityTheory
open OracleComp.ProgramLogic.Relational

namespace PqStealth
namespace Scheme3ROSecurity

/-- A component sampler's single-key mass, derived from its uniform output measure. -/
theorem component_uniform_point_mass {K : Type} [SampleableType K] (k : K) :
    Pr{let x ← ($ᵗ K : ProbComp K)}[x = k] = (Nat.card K : ℝ≥0∞)⁻¹ := by
  let : Fintype K := Fintype.ofFinite K
  let : MeasurableSpace K := ⊤
  rw [prEvent_eq_evalDist_singleton, SampleableType.evalDist_uniformSample,
    uniformOn_univ_apply_singleton, Nat.card_eq_fintype_card]

/-- A fixed list catches a uniformly sampled component key with probability at most its
length divided by the key-space cardinality. The list may contain repetitions. -/
theorem component_uniform_mem_list_le {K : Type} [SampleableType K] (xs : List K) :
    Pr{let x ← ($ᵗ K : ProbComp K)}[x ∈ xs] ≤
      (xs.length : ℝ≥0∞) * (Nat.card K : ℝ≥0∞)⁻¹ := by
  calc
    Pr{let x ← ($ᵗ K : ProbComp K)}[x ∈ xs] ≤
        Pr{let x ← ($ᵗ K : ProbComp K)}[∃ i ∈ xs, x = i] :=
      prEvent_mono _ _ _ (fun x hx => ⟨x, hx, rfl⟩)
    _ ≤ (xs.map fun i => Pr{let x ← ($ᵗ K : ProbComp K)}[x = i]).sum :=
      prEvent_exists_list_le xs ($ᵗ K : ProbComp K) (fun i x => x = i)
    _ = (xs.length : ℝ≥0∞) * (Nat.card K : ℝ≥0∞)⁻¹ := by
      simp only [component_uniform_point_mass]
      induction xs with
      | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul]
      | cons a xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul,
          one_mul, ih, add_comm]


/-- An independent uniform component key hits a bounded transcript with probability at most
the transcript's query budget divided by the component key-space cardinality. -/
theorem component_uniform_independent_log_le {K : Type} [SampleableType K]
    (log : ProbComp (List K)) (q : ℕ)
    (hq : ∀ xs ∈ support log, xs.length ≤ q) :
    Pr{let p ← (do let xs ← log; let x ← ($ᵗ K : ProbComp K); pure (xs, x) :
      ProbComp (List K × K))}[p.2 ∈ p.1] ≤
      (q : ℝ≥0∞) * (Nat.card K : ℝ≥0∞)⁻¹ := by
  apply prEvent_bind_le_of_forall_le_of_support
  intro xs hxs
  simp only [prEvent_norm]
  refine (component_uniform_mem_list_le xs).trans ?_
  gcongr
  exact_mod_cast hq xs hxs

/-- A coupling that agrees away from the ideal hit bounds the total variation of the
complete verdict-and-hit outputs by that ideal hit probability. -/
theorem pair_until_bad_tv
    (real ideal : ProbComp (Bool × Bool))
    (h : RelTriple ideal real (fun i r => i.2 = true ∨ i = r)) :
    measureETVDist real ideal ≤ Pr{let i ← ideal}[i.2 = true] := by
  refine iSup_le fun A => ?_
  have hA (oa : ProbComp (Bool × Bool)) :
      𝒟[oa] A.1 = Pr{let z ← oa}[z ∈ A.1] := by
    have he := prEvent_eq_evalDist oa (· ∈ A.1) A.2.mem
    rw [Set.ofPred_mem_eq] at he
    exact he.symm
  rw [hA, hA]
  apply ENNReal.absDiff_le_iff.2
  constructor
  · calc
      Pr{let r ← real}[r ∈ A.1] ≤
          Pr{let i ← ideal}[i ∈ A.1 ∨ i.2 = true] :=
        prEvent_le_of_relTriple (relTriple_symm h) (by
          intro r i hri hr
          rcases hri with hi | hir
          · exact Or.inr hi
          · exact Or.inl (hir ▸ hr))
      _ ≤ Pr{let i ← ideal}[i ∈ A.1] + Pr{let i ← ideal}[i.2 = true] :=
        prEvent_or_le ideal _ _
  · have hgood :
        Pr{let i ← ideal}[i ∈ A.1 ∧ i.2 ≠ true] ≤ Pr{let r ← real}[r ∈ A.1] :=
      prEvent_le_of_relTriple h (by
        intro i r hir hi
        rcases hir with hb | heq
        · exact (hi.2 hb).elim
        · exact heq ▸ hi.1)
    calc
      Pr{let i ← ideal}[i ∈ A.1] ≤
          Pr{let i ← ideal}[(i ∈ A.1 ∧ i.2 ≠ true) ∨ i.2 = true] :=
        prEvent_mono _ _ _ (by
          intro i hi
          by_cases hb : i.2 = true
          · exact Or.inr hb
          · exact Or.inl ⟨hi, hb⟩)
      _ ≤ Pr{let i ← ideal}[i ∈ A.1 ∧ i.2 ≠ true] +
            Pr{let i ← ideal}[i.2 = true] := prEvent_or_le ideal _ _
      _ ≤ Pr{let r ← real}[r ∈ A.1] + Pr{let i ← ideal}[i.2 = true] :=
        add_le_add hgood le_rfl

/-- Couplings in both orientations establish equality of the two hit probabilities. -/
theorem pair_until_bad_hit_eq
    (real ideal : ProbComp (Bool × Bool))
    (hi : RelTriple ideal real (fun i r => i.2 = true ∨ i = r))
    (hr : RelTriple real ideal (fun r i => r.2 = true ∨ r = i)) :
    Pr{let r ← real}[r.2 = true] = Pr{let i ← ideal}[i.2 = true] := by
  apply le_antisymm
  · exact prEvent_le_of_relTriple (relTriple_symm hi) (by
      intro r i h hit
      rcases h with bad | same
      · exact bad
      · exact same ▸ hit)
  · exact prEvent_le_of_relTriple (relTriple_symm hr) (by
      intro i r h hit
      rcases h with bad | same
      · exact bad
      · exact same ▸ hit)

/-- An independent uniform recipient bit averages the two Boolean hit probabilities. -/
theorem prEvent_uniform_recipient (branch : Bool → ProbComp Bool) :
    Pr{let hit ← (do let b ← ($ᵗ Bool : ProbComp Bool); branch b)}[hit = true] =
      (Pr{let hit ← branch false}[hit = true] +
        Pr{let hit ← branch true}[hit = true]) / 2 := by
  rw [prEvent_bind_eq_sum_fintype, Fintype.sum_bool]
  simp only [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_bool]
  rw [ENNReal.div_eq_inv_mul, mul_add]
  norm_num [add_comm]

/-- Move a seventh independent draw in front of a six-draw prefix, at distribution level. -/
theorem evalDist_pull₇ {A B C D E F G H : Type} [MeasurableSpace H]
    (oa : ProbComp A) (ob : ProbComp B) (oc : ProbComp C) (od : ProbComp D)
    (oe : ProbComp E) (ofn : ProbComp F) (og : ProbComp G)
    (k : A → B → C → D → E → F → G → ProbComp H) :
    𝒟[oa >>= fun a => ob >>= fun b => oc >>= fun c => od >>= fun d => oe >>= fun e =>
      ofn >>= fun f => og >>= fun g => k a b c d e f g] =
      𝒟[og >>= fun g => oa >>= fun a => ob >>= fun b => oc >>= fun c => od >>= fun d =>
        oe >>= fun e => ofn >>= fun f => k a b c d e f g] := by
  calc
    _ = 𝒟[oa >>= fun a => og >>= fun g => ob >>= fun b => oc >>= fun c =>
        od >>= fun d => oe >>= fun e => ofn >>= fun f => k a b c d e f g] := by
      exact evalDist_bind_congr' _ fun a => evalDist_pull₆ ob oc od oe ofn og (k a)
    _ = _ := evalDist_bind_bind_swap oa og _

/-- Moving the independent IND-CPA challenge bit ahead of key generation and the
pre-challenge computation preserves the game distribution. -/
theorem indCpaGame_evalDist_coinBranches {PK SK C K : Type} [SampleableType K]
    (kem : KEM PK SK C K) (adv : kem.IND_CPA_Adversary) :
    𝒟[KEMScheme.IND_CPA_Game ProbCompRuntime.probComp adv] =
      𝒟[(do
        let hb ← ($ᵗ Bool : ProbComp Bool)
        let z ← if hb then
          KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp adv true
          else KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp adv false
        pure (hb == z) : ProbComp Bool)] := by
  calc
    𝒟[KEMScheme.IND_CPA_Game ProbCompRuntime.probComp adv] =
        𝒟[(do
          let kp ← kem.keygen
          let st ← adv.preChallenge kp.1
          let hb ← ($ᵗ Bool : ProbComp Bool)
          let ck ← kem.encaps kp.1
          let kr ← ($ᵗ K : ProbComp K)
          let z ← adv.postChallenge st ck.1 (if hb then ck.2 else kr)
          pure (hb == z) : ProbComp Bool)] := by
      simp only [KEMScheme.IND_CPA_Game, ProbCompRuntime.probComp,
        ProbCompRuntime.liftProbComp, ProbCompLift.id]
      rfl
    _ = 𝒟[(do
          let hb ← ($ᵗ Bool : ProbComp Bool)
          let kp ← kem.keygen
          let st ← adv.preChallenge kp.1
          let ck ← kem.encaps kp.1
          let kr ← ($ᵗ K : ProbComp K)
          let z ← adv.postChallenge st ck.1 (if hb then ck.2 else kr)
          pure (hb == z) : ProbComp Bool)] :=
      evalDist_bind_pull_front kem.keygen (fun kp => adv.preChallenge kp.1)
        ($ᵗ Bool : ProbComp Bool) _
    _ = _ := by
      refine evalDist_bind_congr' _ fun hb => ?_
      cases hb <;>
        simp only [KEMScheme.IND_CPA_Experiment, ProbCompRuntime.probComp,
          ProbCompRuntime.liftProbComp, ProbCompLift.id, Bool.false_eq_true, ↓reduceIte,
          bind_assoc] <;> rfl

/-- The KEM IND-CPA advantage is the Boolean distance of its real and random branches. -/
theorem indCpaAdvantage_eq_branch_boolDist {PK SK C K : Type} [SampleableType K]
    (kem : KEM PK SK C K) (adv : kem.IND_CPA_Adversary) :
    KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp adv =
      (𝒟[KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp adv true]).boolDist
        𝒟[KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp adv false] := by
  rw [KEMScheme.IND_CPA_Advantage, ProbCompRuntime.probComp_evalDist,
    indCpaGame_evalDist_coinBranches]
  exact evalDist_boolBias_bind_coin ($ᵗ Bool : ProbComp Bool)
    (KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp adv true)
    (KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp adv false)
    (evalDist_uniformBool_apply true) (evalDist_uniformBool_apply false)

/-- The probability of a real-component Boolean event is at most the IND-CPA
advantage plus its probability on the random-component branch. -/
theorem indCpa_real_event_le {PK SK C K : Type} [SampleableType K]
    (kem : KEM PK SK C K) (adv : kem.IND_CPA_Adversary) :
    Pr{let z ← KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp adv true}[z = true] ≤
      KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp adv +
        Pr{let z ← KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp adv false}[z = true] := by
  rw [prEvent_eq_evalDist_singleton, prEvent_eq_evalDist_singleton,
    indCpaAdvantage_eq_branch_boolDist]
  calc
    _ ≤ 𝒟[KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp adv false] {true} +
        (𝒟[KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp adv true]).boolDist
          𝒟[KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp adv false] :=
      Measure.apply_true_le_add_boolDist _ _
    _ = _ := add_comm _ _

variable {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub
  KemCiphertext EcdhSecret KemSecret HybridSecret ViewTag Address : Type}

/-- The six typed inputs of the combiner. -/
abbrev CombIn := ViewingPub × EncapsulationKey × EphemeralPub × KemCiphertext ×
  EcdhSecret × KemSecret

/-- The adversary receives both meta-addresses and the announcement before making oracle queries. -/
abbrev Adversary (SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
    EcdhSecret KemSecret HybridSecret ViewTag Address : Type) :=
  Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey →
  Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey →
  Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address →
  OracleComp (KEM.combinerROSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext
    EcdhSecret KemSecret HybridSecret) Bool

/-- Embed an ordinary unlinkability adversary without making combiner queries. -/
def embed (adv : StealthScheme.UnlinkAdv
    (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
    (Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address)) :
    Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address :=
  fun m₀ m₁ ann => liftM (adv m₀ m₁ ann)

/-- A bound on direct combiner queries, excluding uniform-sampling queries. -/
def MakesAtMostQueries
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address) (q : ℕ) : Prop :=
  ∀ m₀ m₁ ann, IsQueryBoundP (adv m₀ m₁ ann) (fun t => t.isRight) q

/-- An embedded ordinary adversary makes no direct combiner queries. -/
theorem embed_makes_no_queries
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address)) :
    MakesAtMostQueries
      (embed (EcdhSecret := EcdhSecret) (KemSecret := KemSecret)
        (HybridSecret := HybridSecret) adv) 0 := by
  intro m₀ m₁ ann
  exact isQueryBoundP_liftM_isRight (adv m₀ m₁ ann)

section Game

variable [DecidableEq ViewingPub] [DecidableEq EncapsulationKey] [DecidableEq EphemeralPub]
  [DecidableEq KemCiphertext] [DecidableEq EcdhSecret] [DecidableEq KemSecret]
  [SampleableType HybridSecret]

/-- The oracle cache together with a flag recording direct challenge-input queries. -/
abbrev State := (KEM.combinerSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext
  EcdhSecret KemSecret HybridSecret).QueryCache × Bool

/-- One combiner query updates the shared table and records an adversarial hit. -/
noncomputable def directOracle
    (challenge : CombIn (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret)) :
    QueryImpl (KEM.combinerSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret)
      (StateT (State (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
        (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
        (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
        ProbComp) :=
  ⟨fun x => StateT.mk fun s => do
    let (answer, cache) ← ((KEM.combinerSpec ViewingPub EncapsulationKey EphemeralPub
      KemCiphertext EcdhSecret KemSecret HybridSecret).randomOracle x).run s.1
    pure (answer, (cache, s.2 || decide (x = challenge)))⟩

/-- Run the post-announcement adversary with a supplied initial table and hit flag. -/
noncomputable def runAdversary
    (challenge : CombIn (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret))
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (m₀ m₁ : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
    (ann : Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address)
    (initial : State (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret)) :
    ProbComp (Bool × State (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret)) :=
  let impl : QueryImpl
      (KEM.combinerROSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext
        EcdhSecret KemSecret HybridSecret)
      (StateT (State (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
        (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
        (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
        ProbComp) := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (State (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
        (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
        (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
        ProbComp) + directOracle (HybridSecret := HybridSecret) challenge
  (simulateQ impl (adv m₀ m₁ ann)).run initial

/-- The embedded adversary has exactly its original output computation and leaves all
oracle state unchanged, regardless of the initial table. -/
theorem runAdversary_embed
    (challenge : CombIn (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret))
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address))
    (m₀ m₁ : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
    (ann : Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address)
    (initial : State (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret)) :
    runAdversary challenge (embed adv) m₀ m₁ ann initial =
      (fun z => (z, initial)) <$> adv m₀ m₁ ann := by
  unfold runAdversary embed
  dsimp only
  rw [QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget]
  rw [simulateQ_ofLift_eq_self, StateT.run_liftM, bind_pure_comp]

/-- Full passive experiment, returning the guessing verdict and the direct-query hit flag.
The real world seeds the table through the honest combiner call; the ideal world samples only
an independent challenge secret and starts the adversary's table empty. -/
noncomputable def experiment
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (real : Bool) : ProbComp (Bool × Bool) := do
  let sp₀ ← spendingPubGen
  let e₀ ← ecdhKem.keygen
  let p₀ ← mlkem.keygen
  let sp₁ ← spendingPubGen
  let e₁ ← ecdhKem.keygen
  let p₁ ← mlkem.keygen
  let b ← ($ᵗ Bool : ProbComp Bool)
  let m₀ : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey :=
    ⟨sp₀, e₀.1, p₀.1⟩
  let m₁ : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey :=
    ⟨sp₁, e₁.1, p₁.1⟩
  let m := if b then m₁ else m₀
  let ec ← ecdhKem.encaps m.viewingPub
  let pq ← mlkem.encaps m.encapsulationKey
  let challenge := (m.viewingPub, m.encapsulationKey, ec.1, pq.1, ec.2, pq.2)
  let (secret, cache) ← if real then
    ((KEM.combinerSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret).randomOracle challenge).run ∅
    else do
      let secret ← ($ᵗ HybridSecret : ProbComp HybridSecret)
      pure (secret, ∅)
  let ann : Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address :=
    (⟨ec.1, pq.1⟩, (viewTag secret, stealthAddress m.spendingPub secret))
  let (guess, finalState) ← runAdversary challenge adv m₀ m₁ ann (cache, false)
  pure (b == guess, finalState.2)

/-- Without direct oracle queries, the real and ideal experiments coincide exactly. -/
theorem experiment_embed_real_eq_ideal
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address)) :
    experiment spendingPubGen ecdhKem mlkem viewTag stealthAddress
      (embed (EcdhSecret := EcdhSecret) (KemSecret := KemSecret)
        (HybridSecret := HybridSecret) adv) true =
    experiment spendingPubGen ecdhKem mlkem viewTag stealthAddress
      (embed (EcdhSecret := EcdhSecret) (KemSecret := KemSecret)
        (HybridSecret := HybridSecret) adv) false := by
  simp only [experiment, runAdversary_embed, Bool.false_eq_true, ↓reduceIte, randomOracle.run_eq,
    KEM.empty_cache_apply, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]

/-- Probability that the adversary directly queried the exact challenge six-tuple. -/
noncomputable def hitProbability
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (real : Bool) : ℝ≥0∞ :=
  Pr{let result ← experiment spendingPubGen ecdhKem mlkem viewTag stealthAddress adv real}[
    result.2 = true]

/-- An embedded unlinkability adversary never triggers the direct-query hit event. -/
theorem hitProbability_embed_zero
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address))
    (real : Bool) :
    hitProbability spendingPubGen ecdhKem mlkem viewTag stealthAddress
      (embed (EcdhSecret := EcdhSecret) (KemSecret := KemSecret)
        (HybridSecret := HybridSecret) adv) real = 0 := by
  unfold hitProbability
  refine prEvent_eq_zero_of_forall_mem_support _ _ ?_
  intro result hresult hhit
  cases real <;>
    simp only [experiment, Bool.false_eq_true, ↓reduceIte, runAdversary_embed, support_bind,
      support_map, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, Prod.exists]
      at hresult <;>
    aesop

/-- The ideal-world hit test for fixed public inputs and component-secret candidates. -/
noncomputable def idealHit
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (b : Bool) (m₀ m₁ : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
    (ec : EphemeralPub × EcdhSecret) (pq : KemCiphertext × KemSecret) : ProbComp Bool := do
  let m := if b then m₁ else m₀
  let secret ← ($ᵗ HybridSecret : ProbComp HybridSecret)
  let ann : Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address :=
    (⟨ec.1, pq.1⟩, (viewTag secret, stealthAddress m.spendingPub secret))
  let (_, state) ← runAdversary
    (m.viewingPub, m.encapsulationKey, ec.1, pq.1, ec.2, pq.2)
    adv m₀ m₁ ann (∅, false)
  pure state.2

/-- IND-CPA adversary for the ECDH component's ideal-world hit event, for recipient `b`. -/
noncomputable def ecdhHitReduction [SampleableType EcdhSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (b : Bool) : ecdhKem.IND_CPA_Adversary where
  State := Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey ×
    Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey
  preChallenge pk := do
    let other ← ecdhKem.keygen
    let sp₀ ← spendingPubGen
    let sp₁ ← spendingPubGen
    let p₀ ← mlkem.keygen
    let p₁ ← mlkem.keygen
    pure (⟨sp₀, if b then other.1 else pk, p₀.1⟩,
      ⟨sp₁, if b then pk else other.1, p₁.1⟩)
  postChallenge state c k := do
    let m := if b then state.2 else state.1
    let pq ← mlkem.encaps m.encapsulationKey
    idealHit viewTag stealthAddress adv b state.1 state.2 (c, k) pq

/-- IND-CPA adversary for the ML-KEM component's ideal-world hit event, for recipient `b`. -/
noncomputable def mlkemHitReduction [SampleableType KemSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (b : Bool) : mlkem.IND_CPA_Adversary where
  State := Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey ×
    Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey
  preChallenge pk := do
    let other ← mlkem.keygen
    let sp₀ ← spendingPubGen
    let sp₁ ← spendingPubGen
    let e₀ ← ecdhKem.keygen
    let e₁ ← ecdhKem.keygen
    pure (⟨sp₀, e₀.1, if b then other.1 else pk⟩,
      ⟨sp₁, e₁.1, if b then pk else other.1⟩)
  postChallenge state c k := do
    let m := if b then state.2 else state.1
    let ec ← ecdhKem.encaps m.viewingPub
    idealHit viewTag stealthAddress adv b state.1 state.2 ec (c, k)

/-- Generate the two public meta-addresses in the same order as the passive experiment. -/
noncomputable def recipientSetup
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret) :
    ProbComp (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey ×
      Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey) := do
  let sp₀ ← spendingPubGen
  let e₀ ← ecdhKem.keygen
  let p₀ ← mlkem.keygen
  let sp₁ ← spendingPubGen
  let e₁ ← ecdhKem.keygen
  let p₁ ← mlkem.keygen
  pure (⟨sp₀, e₀.1, p₀.1⟩, ⟨sp₁, e₁.1, p₁.1⟩)

/-- The ideal hit experiment with the recipient bit fixed and both actual component secrets. -/
noncomputable def idealRecipientHit
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (b : Bool) : ProbComp Bool := do
  let (m₀, m₁) ← recipientSetup spendingPubGen ecdhKem mlkem
  let m := if b then m₁ else m₀
  let ec ← ecdhKem.encaps m.viewingPub
  let pq ← mlkem.encaps m.encapsulationKey
  idealHit viewTag stealthAddress adv b m₀ m₁ ec pq

/-- The ideal hit probability is the average of the fixed-recipient hit probabilities. -/
theorem hitProbability_ideal_eq_recipient_average
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address) :
    hitProbability spendingPubGen ecdhKem mlkem viewTag stealthAddress adv false =
      (Pr{let hit ← (idealRecipientHit spendingPubGen ecdhKem mlkem viewTag stealthAddress
          adv false)}[hit = true] +
        Pr{let hit ← (idealRecipientHit spendingPubGen ecdhKem mlkem viewTag stealthAddress
          adv true)}[hit = true]) / 2 := by
  rw [← prEvent_uniform_recipient]
  unfold hitProbability experiment idealRecipientHit recipientSetup idealHit
  simp only [Bool.false_eq_true, ↓reduceIte, prEvent_norm, bind_assoc, pure_bind]
  rw [prEvent_def, prEvent_def]
  rw [evalDist_pull₇ spendingPubGen ecdhKem.keygen mlkem.keygen spendingPubGen
    ecdhKem.keygen mlkem.keygen ($ᵗ Bool : ProbComp Bool)]

/-- Fixed-recipient ideal hit branch for the ECDH reduction. The hidden bit selects the
encapsulated ECDH secret or an independent uniform one, without changing its ciphertext. -/
noncomputable def ecdhIdealHitBranch [SampleableType EcdhSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (b hb : Bool) : ProbComp Bool := do
  let chosen ← ecdhKem.keygen
  let other ← ecdhKem.keygen
  let sp₀ ← spendingPubGen
  let sp₁ ← spendingPubGen
  let p₀ ← mlkem.keygen
  let p₁ ← mlkem.keygen
  let m₀ : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey :=
    ⟨sp₀, if b then other.1 else chosen.1, p₀.1⟩
  let m₁ : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey :=
    ⟨sp₁, if b then chosen.1 else other.1, p₁.1⟩
  let ec ← ecdhKem.encaps chosen.1
  let random ← ($ᵗ EcdhSecret : ProbComp EcdhSecret)
  let m := if b then m₁ else m₀
  let pq ← mlkem.encaps m.encapsulationKey
  idealHit viewTag stealthAddress adv b m₀ m₁ (ec.1, if hb then ec.2 else random) pq

/-- Fixed-recipient ideal hit branch for the ML-KEM reduction. Only its secret is
replaced on the random branch; its challenge ciphertext and all other samples are retained. -/
noncomputable def mlkemIdealHitBranch [SampleableType KemSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (b hb : Bool) : ProbComp Bool := do
  let chosen ← mlkem.keygen
  let other ← mlkem.keygen
  let sp₀ ← spendingPubGen
  let sp₁ ← spendingPubGen
  let e₀ ← ecdhKem.keygen
  let e₁ ← ecdhKem.keygen
  let m₀ : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey :=
    ⟨sp₀, e₀.1, if b then other.1 else chosen.1⟩
  let m₁ : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey :=
    ⟨sp₁, e₁.1, if b then chosen.1 else other.1⟩
  let pq ← mlkem.encaps chosen.1
  let random ← ($ᵗ KemSecret : ProbComp KemSecret)
  let m := if b then m₁ else m₀
  let ec ← ecdhKem.encaps m.viewingPub
  idealHit viewTag stealthAddress adv b m₀ m₁ ec (pq.1, if hb then pq.2 else random)

/-- The real ECDH reduction branch has the same distribution as the actual fixed-recipient
ideal hit game. Only independent key-generation draws change order. -/
theorem idealRecipientHit_evalDist_eq_ecdh_real [SampleableType EcdhSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (b : Bool) :
    𝒟[idealRecipientHit spendingPubGen ecdhKem mlkem viewTag stealthAddress adv b] =
      𝒟[ecdhIdealHitBranch spendingPubGen ecdhKem mlkem viewTag stealthAddress adv b true] := by
  cases b with
  | false =>
    simp only [idealRecipientHit, recipientSetup, ecdhIdealHitBranch, Bool.false_eq_true,
      ↓reduceIte, bind_assoc, pure_bind]
    rw [evalDist_bind_bind_swap spendingPubGen ecdhKem.keygen]
    refine evalDist_bind_congr' _ fun e₀ => ?_
    rw [evalDist_pull₄ spendingPubGen mlkem.keygen spendingPubGen ecdhKem.keygen]
    refine evalDist_bind_congr' _ fun e₁ => ?_
    refine evalDist_bind_congr' _ fun sp₀ => ?_
    rw [evalDist_bind_bind_swap mlkem.keygen spendingPubGen]
    refine evalDist_bind_congr' _ fun sp₁ => ?_
    refine evalDist_bind_congr' _ fun p₀ => ?_
    refine evalDist_bind_congr' _ fun p₁ => ?_
    refine evalDist_bind_congr' _ fun ec => ?_
    exact (OracleComp.evalDist_bind_const _ _).symm
  | true =>
    simp only [idealRecipientHit, recipientSetup, ecdhIdealHitBranch, ↓reduceIte,
      bind_assoc, pure_bind]
    rw [evalDist_pull₅ spendingPubGen ecdhKem.keygen mlkem.keygen spendingPubGen ecdhKem.keygen]
    refine evalDist_bind_congr' _ fun e₁ => ?_
    rw [evalDist_bind_bind_swap spendingPubGen ecdhKem.keygen]
    refine evalDist_bind_congr' _ fun e₀ => ?_
    refine evalDist_bind_congr' _ fun sp₀ => ?_
    rw [evalDist_bind_bind_swap mlkem.keygen spendingPubGen]
    refine evalDist_bind_congr' _ fun sp₁ => ?_
    refine evalDist_bind_congr' _ fun p₀ => ?_
    refine evalDist_bind_congr' _ fun p₁ => ?_
    refine evalDist_bind_congr' _ fun ec => ?_
    exact (OracleComp.evalDist_bind_const _ _).symm

/-- The real ML-KEM reduction branch has the distribution of the fixed-recipient ideal hit
game; both the key-generation and encapsulation draws are reordered independently. -/
theorem idealRecipientHit_evalDist_eq_mlkem_real [SampleableType KemSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (b : Bool) :
    𝒟[idealRecipientHit spendingPubGen ecdhKem mlkem viewTag stealthAddress adv b] =
      𝒟[mlkemIdealHitBranch spendingPubGen ecdhKem mlkem viewTag stealthAddress adv b true] := by
  cases b with
  | false =>
    simp only [idealRecipientHit, recipientSetup, mlkemIdealHitBranch, Bool.false_eq_true,
      ↓reduceIte, bind_assoc, pure_bind]
    rw [evalDist_pull₃ spendingPubGen ecdhKem.keygen mlkem.keygen]
    refine evalDist_bind_congr' _ fun p₀ => ?_
    rw [evalDist_pull₅ spendingPubGen ecdhKem.keygen spendingPubGen ecdhKem.keygen mlkem.keygen]
    refine evalDist_bind_congr' _ fun p₁ => ?_
    refine evalDist_bind_congr' _ fun sp₀ => ?_
    rw [evalDist_bind_bind_swap ecdhKem.keygen spendingPubGen]
    refine evalDist_bind_congr' _ fun sp₁ => ?_
    refine evalDist_bind_congr' _ fun e₀ => ?_
    refine evalDist_bind_congr' _ fun e₁ => ?_
    rw [evalDist_bind_bind_swap (ecdhKem.encaps e₀.1) (mlkem.encaps p₀.1)]
    refine evalDist_bind_congr' _ fun pq => ?_
    exact (OracleComp.evalDist_bind_const _ _).symm
  | true =>
    simp only [idealRecipientHit, recipientSetup, mlkemIdealHitBranch, ↓reduceIte,
      bind_assoc, pure_bind]
    rw [evalDist_pull₆ spendingPubGen ecdhKem.keygen mlkem.keygen spendingPubGen
      ecdhKem.keygen mlkem.keygen]
    refine evalDist_bind_congr' _ fun p₁ => ?_
    rw [evalDist_pull₃ spendingPubGen ecdhKem.keygen mlkem.keygen]
    refine evalDist_bind_congr' _ fun p₀ => ?_
    refine evalDist_bind_congr' _ fun sp₀ => ?_
    rw [evalDist_bind_bind_swap ecdhKem.keygen spendingPubGen]
    refine evalDist_bind_congr' _ fun sp₁ => ?_
    refine evalDist_bind_congr' _ fun e₀ => ?_
    refine evalDist_bind_congr' _ fun e₁ => ?_
    rw [evalDist_bind_bind_swap (ecdhKem.encaps e₁.1) (mlkem.encaps p₁.1)]
    refine evalDist_bind_congr' _ fun pq => ?_
    exact (OracleComp.evalDist_bind_const _ _).symm

/-- Each ECDH IND-CPA experiment branch has the fixed-recipient branch distribution. -/
theorem ecdhHitReduction_branch_evalDist [SampleableType EcdhSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (b hb : Bool) :
    𝒟[KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp
      (ecdhHitReduction spendingPubGen ecdhKem mlkem viewTag stealthAddress adv b) hb] =
    𝒟[ecdhIdealHitBranch spendingPubGen ecdhKem mlkem viewTag stealthAddress adv b hb] := by
  simp only [KEMScheme.IND_CPA_Experiment, ecdhHitReduction, ecdhIdealHitBranch,
    ProbCompRuntime.probComp, ProbCompRuntime.liftProbComp, ProbCompLift.id, bind_assoc, pure_bind]
  rfl

/-- Each ML-KEM IND-CPA experiment branch has the fixed-recipient branch distribution. -/
theorem mlkemHitReduction_branch_evalDist [SampleableType KemSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (b hb : Bool) :
    𝒟[KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp
      (mlkemHitReduction spendingPubGen ecdhKem mlkem viewTag stealthAddress adv b) hb] =
    𝒟[mlkemIdealHitBranch spendingPubGen ecdhKem mlkem viewTag stealthAddress adv b hb] := by
  simp only [KEMScheme.IND_CPA_Experiment, mlkemHitReduction, mlkemIdealHitBranch,
    ProbCompRuntime.probComp, ProbCompRuntime.liftProbComp, ProbCompLift.id, bind_assoc, pure_bind]
  rfl

/-- The lazy table paired with every direct query, including repeated queries. -/
abbrev LogState :=
  (KEM.combinerSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext
    EcdhSecret KemSecret HybridSecret).QueryCache ×
      List (CombIn (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
        (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
        (EcdhSecret := EcdhSecret) (KemSecret := KemSecret))

/-- The logging handler uses exactly the same cache as the hit-tracking handler. -/
noncomputable def loggingOracle :
    QueryImpl (KEM.combinerSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret)
      (StateT (LogState (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
        (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
        (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
        ProbComp) :=
  ⟨fun x => StateT.mk fun s => do
    let (answer, cache) ← ((KEM.combinerSpec ViewingPub EncapsulationKey EphemeralPub
      KemCiphertext EcdhSecret KemSecret HybridSecret).randomOracle x).run s.1
    pure (answer, (cache, x :: s.2))⟩

/-- Recover the direct-hit flag from a complete query log. -/
def logProjection
    (challenge : CombIn (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret))
    (s : LogState (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret)) :
    State (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret) :=
  (s.1, decide (challenge ∈ s.2))

/-- A direct logging step projects to the corresponding hit-tracking step. -/
theorem loggingOracle_projection
    (challenge : CombIn (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret))
    (x : CombIn (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret))
    (s : LogState (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret)) :
    Prod.map id (logProjection challenge) <$> (loggingOracle x).run s =
      (directOracle challenge x).run (logProjection challenge s) := by
  dsimp only [loggingOracle, directOracle, StateT.run, StateT.mk, logProjection]
  simp only [map_bind, map_pure]
  apply bind_congr
  intro p
  rcases p with ⟨answer, cache⟩
  simp only [Prod.map_apply, id_eq, logProjection, List.mem_cons]
  by_cases hx : x = challenge
  · subst x
    simp only [true_or, decide_true, Bool.or_true]
  · have hy : challenge ≠ x := Ne.symm hx
    by_cases hm : challenge ∈ s.2 <;>
      simp only [hx, hy, hm, or_true, or_false, decide_true, decide_false, Bool.or_false]

/-- Uniform sampling is forwarded, while direct combiner queries are logged. -/
noncomputable def loggingImpl :
    QueryImpl (KEM.combinerROSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret)
      (StateT (LogState (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
        (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
        (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
        ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (LogState (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
      ProbComp) +
    loggingOracle (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret)

/-- The hit-tracking handler for both uniform and direct combiner queries. -/
noncomputable def trackingImpl
    (challenge : CombIn (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret)) :
    QueryImpl (KEM.combinerROSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret)
      (StateT (State (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
        (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
        (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
        ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (State (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
      ProbComp) +
    directOracle (HybridSecret := HybridSecret) challenge

/-- Projecting the complete log produces the same run as direct hit tracking. -/
theorem loggingImpl_projection
    (challenge : CombIn (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret))
    {α : Type}
    (oa : OracleComp (KEM.combinerROSpec ViewingPub EncapsulationKey EphemeralPub
      KemCiphertext EcdhSecret KemSecret HybridSecret) α)
    (s : LogState (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret)) :
    Prod.map id (logProjection challenge) <$> (simulateQ loggingImpl oa).run s =
      (simulateQ (trackingImpl challenge) oa).run (logProjection challenge s) := by
  apply map_run_simulateQ_eq_of_query_map_eq
  intro t st
  cases t with
  | inl t =>
    simp only [loggingImpl, trackingImpl, QueryImpl.add_apply, QueryImpl.liftTarget_apply,
      QueryImpl.ofLift_apply, StateT.run_liftM]
    simp only [map_bind, map_pure, Prod.map_apply, id_eq]
  | inr t =>
    change Prod.map id (logProjection challenge) <$> (loggingOracle t).run st =
      (directOracle challenge t).run (logProjection challenge st)
    exact loggingOracle_projection challenge t st

/-- Before the challenge is queried, the two tables agree at every other input and
neither world has recorded a hit. -/
def StateRelated
    (challenge : CombIn (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret))
    (s₁ s₂ : State (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret)) :
    Prop :=
  s₁.2 = false ∧ s₂.2 = false ∧ ∀ x, x ≠ challenge → s₁.1 x = s₂.1 x

omit [SampleableType HybridSecret] in
/-- Storing the same answer in both caches preserves agreement away from the challenge. -/
theorem stateRelated_cacheQuery
    (challenge x : CombIn (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret))
    (s₁ s₂ : State (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
    (h : StateRelated challenge s₁ s₂) (v : HybridSecret) :
    StateRelated challenge (s₁.1.cacheQuery x v, false) (s₂.1.cacheQuery x v, false) := by
  refine ⟨rfl, rfl, ?_⟩
  intro y hy
  by_cases heq : y = x
  · subst y
    simp only [QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ heq, QueryCache.cacheQuery_of_ne _ _ heq]
    exact h.2.2 y hy

/-- Once set, a direct-query hit flag remains set under either kind of query. -/
theorem trackingImpl_hit_monotone
    (challenge : CombIn (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret))
    (t : (KEM.combinerROSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret).Domain)
    (s : State (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
    (hs : s.2 = true)
    (z : (KEM.combinerROSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext
        EcdhSecret KemSecret HybridSecret).Range t ×
      State (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
        (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
        (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
    (hz : z ∈ support ((trackingImpl challenge t).run s)) :
    z.2.2 = true := by
  cases t with
  | inl t =>
    simp only [trackingImpl, QueryImpl.add_apply, QueryImpl.liftTarget_apply,
      QueryImpl.ofLift_apply, StateT.run_liftM, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff, exists_prop] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hs
  | inr t =>
    simp only [trackingImpl, QueryImpl.add_apply, directOracle, StateT.run, StateT.mk,
      support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hz
    obtain ⟨_, _, rfl⟩ := hz
    simp only [hs, Bool.true_or]

/-- A direct query at the challenge sets the hit flag, whether or not its cache entry exists. -/
theorem trackingImpl_challenge_hit
    (challenge : CombIn (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret))
    (s : State (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
    (z : HybridSecret × State (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
    (hz : z ∈ support ((trackingImpl challenge (Sum.inr challenge)).run s)) :
    z.2.2 = true := by
  simp only [trackingImpl, QueryImpl.add_apply, directOracle, StateT.run, StateT.mk,
    support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hz
  obtain ⟨_, _, rfl⟩ := hz
  simp only [decide_true, Bool.or_true]

/-- One step of the ideal and real handlers can be coupled while their caches agree away
from the challenge, or the ideal handler records the first challenge query. -/
theorem trackingImpl_step_coupling
    (challenge : CombIn (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret))
    (t : (KEM.combinerROSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret).Domain)
    (s₁ s₂ : State (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
    (hs : StateRelated challenge s₁ s₂) :
    RelTriple ((trackingImpl challenge t).run s₁) ((trackingImpl challenge t).run s₂)
      (fun p₁ p₂ => p₁.2.2 = true ∨
        (p₁.1 = p₂.1 ∧ StateRelated challenge p₁.2 p₂.2)) := by
  cases t with
  | inl t =>
    simp only [trackingImpl, QueryImpl.add_apply, QueryImpl.liftTarget_apply,
      QueryImpl.ofLift_apply, StateT.run_liftM]
    apply relTriple_bind (relTriple_refl _)
    intro a b hab
    subst b
    exact relTriple_pure_pure (Or.inr ⟨rfl, hs⟩)
  | inr x =>
    by_cases hx : x = challenge
    · subst x
      apply relTriple_post_mono
        (relTriple_prod (P := fun p => p.2.2 = true) (Q := fun _ => True)
          (trackingImpl_challenge_hit challenge s₁) (fun _ _ => trivial))
      intro a b hab
      exact Or.inl hab.1
    · have hcache := hs.2.2 x hx
      dsimp only [trackingImpl, QueryImpl.add_apply, directOracle, StateT.run, StateT.mk]
      change RelTriple
        (((KEM.combinerSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext EcdhSecret
          KemSecret HybridSecret).randomOracle x).run s₁.1 >>= fun p =>
            pure (p.1, (p.2, s₁.2 || decide (x = challenge))))
        (((KEM.combinerSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext EcdhSecret
          KemSecret HybridSecret).randomOracle x).run s₂.1 >>= fun p =>
            pure (p.1, (p.2, s₂.2 || decide (x = challenge)))) _
      rw [randomOracle.run_eq, randomOracle.run_eq, hcache]
      simp only [hs.1, hs.2.1, hx, decide_false, Bool.false_or]
      cases hc : s₂.1 x with
      | none =>
        simp only [bind_assoc, pure_bind]
        apply relTriple_bind (relTriple_refl _)
        intro a b hab
        subst b
        exact relTriple_pure_pure (Or.inr ⟨rfl, stateRelated_cacheQuery challenge x s₁ s₂ hs a⟩)
      | some v =>
        simp only [pure_bind]
        exact relTriple_pure_pure (Or.inr ⟨rfl, ⟨rfl, rfl, hs.2.2⟩⟩)

/-- Adaptive executions of the two lazy handlers agree until the challenge query. -/
theorem trackingImpl_coupling
    (challenge : CombIn (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret))
    {α : Type}
    (oa : OracleComp (KEM.combinerROSpec ViewingPub EncapsulationKey EphemeralPub
      KemCiphertext EcdhSecret KemSecret HybridSecret) α)
    (s₁ s₂ : State (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
    (hs : StateRelated challenge s₁ s₂) :
    RelTriple ((simulateQ (trackingImpl challenge) oa).run s₁)
      ((simulateQ (trackingImpl challenge) oa).run s₂)
      (fun p₁ p₂ => p₁.2.2 = true ∨
        (p₁.1 = p₂.1 ∧ StateRelated challenge p₁.2 p₂.2)) := by
  apply relTriple_simulateQ_run_until_bad _ _ (StateRelated challenge)
    (fun s => s.2 = true) oa
  · intro t a b hab _
    exact trackingImpl_step_coupling challenge t a b hab
  · intro t s hb z hz
    exact trackingImpl_hit_monotone challenge t s hb z hz
  · exact Or.inr hs

omit [SampleableType HybridSecret] in
/-- An empty ideal table and a real table seeded only at the challenge start related. -/
theorem stateRelated_empty_seeded
    (challenge : CombIn (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret))
    (secret : HybridSecret) :
    StateRelated challenge
      ((∅ : (KEM.combinerSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext
        EcdhSecret KemSecret HybridSecret).QueryCache), false)
      (((∅ : (KEM.combinerSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext
        EcdhSecret KemSecret HybridSecret).QueryCache).cacheQuery challenge secret), false) := by
  refine ⟨rfl, rfl, ?_⟩
  intro x hx
  rw [QueryCache.cacheQuery_of_ne _ _ hx]

omit [SampleableType HybridSecret] [DecidableEq ViewingPub] [DecidableEq EncapsulationKey]
  [DecidableEq EphemeralPub] [DecidableEq KemCiphertext] [DecidableEq EcdhSecret]
  [DecidableEq KemSecret] in
/-- Cache agreement away from the challenge is symmetric. -/
theorem stateRelated_symm
    (challenge : CombIn (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret))
    (s₁ s₂ : State (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
    (h : StateRelated challenge s₁ s₂) : StateRelated challenge s₂ s₁ := by
  exact ⟨h.2.1, h.1, fun x hx => (h.2.2 x hx).symm⟩

/-- The complete ideal and real experiments can be coupled to agree unless the ideal
adversary queries the challenge tuple. -/
theorem experiment_until_bad_coupling
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address) :
    RelTriple (experiment spendingPubGen ecdhKem mlkem viewTag stealthAddress adv false)
      (experiment spendingPubGen ecdhKem mlkem viewTag stealthAddress adv true)
      (fun i r => i.2 = true ∨ i = r) := by
  simp only [experiment, Bool.false_eq_true, ↓reduceIte, randomOracle.run_eq,
    KEM.empty_cache_apply, bind_assoc, pure_bind]
  repeat' first
    | (apply relTriple_bind (relTriple_refl _); intro a b hab; subst b)
  apply relTriple_bind (trackingImpl_coupling _ _ _ _ (stateRelated_empty_seeded _ _))
  intro i r hir
  apply relTriple_pure_pure
  rcases hir with hb | ⟨heq, hs⟩
  · exact Or.inl hb
  · right
    simp only [heq, hs.1, hs.2.1]

/-- The reverse coupling gives agreement unless the real adversary queries the challenge. -/
theorem experiment_until_bad_coupling_reverse
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address) :
    RelTriple (experiment spendingPubGen ecdhKem mlkem viewTag stealthAddress adv true)
      (experiment spendingPubGen ecdhKem mlkem viewTag stealthAddress adv false)
      (fun r i => r.2 = true ∨ r = i) := by
  simp only [experiment, Bool.false_eq_true, ↓reduceIte, randomOracle.run_eq,
    KEM.empty_cache_apply, bind_assoc, pure_bind]
  repeat' first
    | (apply relTriple_bind (relTriple_refl _); intro a b hab; subst b)
  apply relTriple_bind (trackingImpl_coupling _ _ _ _
    (stateRelated_symm _ _ _ (stateRelated_empty_seeded _ _)))
  intro r i hri
  apply relTriple_pure_pure
  rcases hri with hb | ⟨heq, hs⟩
  · exact Or.inl hb
  · right
    simp only [heq, hs.1, hs.2.1]

/-- The real and ideal direct-query hit probabilities are identical. -/
theorem hitProbability_real_eq_ideal
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address) :
    hitProbability spendingPubGen ecdhKem mlkem viewTag stealthAddress adv true =
      hitProbability spendingPubGen ecdhKem mlkem viewTag stealthAddress adv false := by
  exact pair_until_bad_hit_eq _ _
    (experiment_until_bad_coupling spendingPubGen ecdhKem mlkem viewTag stealthAddress adv)
    (experiment_until_bad_coupling_reverse spendingPubGen ecdhKem mlkem viewTag stealthAddress adv)

/-- The total variation of the complete passive outputs is at most the ideal hit probability. -/
theorem experiment_real_ideal_tv_le_hit
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address) :
    measureETVDist
      (experiment spendingPubGen ecdhKem mlkem viewTag stealthAddress adv true)
      (experiment spendingPubGen ecdhKem mlkem viewTag stealthAddress adv false) ≤
      hitProbability spendingPubGen ecdhKem mlkem viewTag stealthAddress adv false := by
  exact pair_until_bad_tv _ _
    (experiment_until_bad_coupling spendingPubGen ecdhKem mlkem viewTag stealthAddress adv)

/-- Each direct query extends the log once; uniform-sampling queries leave it unchanged. -/
theorem loggingImpl_step_length
    (t : (KEM.combinerROSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret).Domain)
    (s : LogState (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
    (z : (KEM.combinerROSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext
        EcdhSecret KemSecret HybridSecret).Range t ×
      LogState (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
        (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
        (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
    (hz : z ∈ support ((loggingImpl t).run s)) :
    z.2.2.length = s.2.length + if t.isRight then 1 else 0 := by
  cases t with
  | inl t =>
    simp only [loggingImpl, QueryImpl.add_apply, QueryImpl.liftTarget_apply,
      QueryImpl.ofLift_apply, StateT.run_liftM, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff, exists_prop, Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero] at *
    obtain ⟨_, _, rfl⟩ := hz
    rfl
  | inr t =>
    simp only [loggingImpl, QueryImpl.add_apply, loggingOracle, StateT.run, StateT.mk,
      support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
      Sum.isRight_inr, ↓reduceIte] at *
    obtain ⟨_, _, rfl⟩ := hz
    simp only [List.length_cons]

/-- A direct-query budget bounds the length added to the complete log. -/
theorem loggingImpl_length_le
    {α : Type}
    (oa : OracleComp (KEM.combinerROSpec ViewingPub EncapsulationKey EphemeralPub
      KemCiphertext EcdhSecret KemSecret HybridSecret) α)
    (q : ℕ) (hq : IsQueryBoundP oa (fun t => t.isRight) q)
    (s : LogState (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
    (z : α × LogState (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) (HybridSecret := HybridSecret))
    (hz : z ∈ support ((simulateQ loggingImpl oa).run s)) :
    z.2.2.length ≤ s.2.length + q := by
  induction oa using OracleComp.inductionOn generalizing q s z with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact Nat.le_add_right _ _
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    rw [simulateQ_query_bind, StateT.run_bind] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨mid, hmid, hz⟩ := hz
    have hlen := loggingImpl_step_length t s mid hmid
    have hrest := ih mid.1 _ (hq.2 mid.1) mid.2 z hz
    cases t with
    | inl t =>
      simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte] at hlen hrest
      omega
    | inr t =>
      simp only [Sum.isRight_inr, ↓reduceIte, not_true_eq_false, false_or] at hq hlen hrest
      omega

/-- If the challenge's selected component is uniform and independent of an adaptive
oracle computation, a direct-query hit is bounded by the query budget over the key space. -/
theorem trackingImpl_random_component_hit_le
    {K α : Type} [SampleableType K]
    (target : K → CombIn (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret))
    (component : CombIn (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey)
      (EphemeralPub := EphemeralPub) (KemCiphertext := KemCiphertext)
      (EcdhSecret := EcdhSecret) (KemSecret := KemSecret) → K)
    (hcomponent : ∀ k, component (target k) = k)
    (oa : OracleComp (KEM.combinerROSpec ViewingPub EncapsulationKey EphemeralPub
      KemCiphertext EcdhSecret KemSecret HybridSecret) α)
    (q : ℕ) (hq : IsQueryBoundP oa (fun t => t.isRight) q) :
    Pr{let k ← ($ᵗ K : ProbComp K)
       let z ← (simulateQ (trackingImpl (target k)) oa).run (∅, false)}[z.2.2 = true] ≤
      (q : ℝ≥0∞) * (Nat.card K : ℝ≥0∞)⁻¹ := by
  let log := (simulateQ loggingImpl oa).run (∅, [])
  have hlen : ∀ z ∈ support log, z.2.2.length ≤ q := by
    intro z hz
    have h := loggingImpl_length_le oa q hq (∅, []) z hz
    simpa only [List.length_nil, Nat.zero_add] using h
  have hproject (k : K) :
      Pr{let z ← (simulateQ (trackingImpl (target k)) oa).run (∅, false)}[z.2.2 = true] =
        Pr{let z ← log}[target k ∈ z.2.2] := by
    have h := loggingImpl_projection (target k) oa (∅, [])
    have hp := congrArg
      (fun c : ProbComp (α × State (ViewingPub := ViewingPub)
        (EncapsulationKey := EncapsulationKey) (EphemeralPub := EphemeralPub)
        (KemCiphertext := KemCiphertext) (EcdhSecret := EcdhSecret)
        (KemSecret := KemSecret) (HybridSecret := HybridSecret)) =>
          Pr{let z ← c}[z.2.2 = true]) h
    calc
      _ = Pr{let z ← log}[(Prod.map id (logProjection (target k)) z).2.2 = true] := by
        simpa only [prEvent_map, logProjection, List.not_mem_nil, decide_false, log] using hp.symm
      _ = _ := prEvent_congr_of_support log _ _ (by
        intro z _
        change decide (target k ∈ z.2.2) = true ↔ target k ∈ z.2.2
        simp only [decide_eq_true_eq])
  calc
    Pr{let k ← ($ᵗ K : ProbComp K)
       let z ← (simulateQ (trackingImpl (target k)) oa).run (∅, false)}[z.2.2 = true] =
        Pr{let k ← ($ᵗ K : ProbComp K); let z ← log}[target k ∈ z.2.2] :=
      prEvent_bind_congr_of_forall _ _ _ _ _ hproject
    _ = Pr{let z ← log; let k ← ($ᵗ K : ProbComp K)}[target k ∈ z.2.2] :=
      prEvent_bind_map_swap _ _ _
    _ ≤ (q : ℝ≥0∞) * (Nat.card K : ℝ≥0∞)⁻¹ := by
      have hbound :
          Pr{let p ← log >>= fun z =>
            (fun k => (z, k)) <$> ($ᵗ K : ProbComp K)}[target p.2 ∈ p.1.2.2] ≤
              (q : ℝ≥0∞) * (Nat.card K : ℝ≥0∞)⁻¹ := by
        apply prEvent_bind_le_of_forall_le_of_support
        intro z hz
        have hmon :
            Pr{let k ← ($ᵗ K : ProbComp K)}[target k ∈ z.2.2] ≤
              Pr{let k ← ($ᵗ K : ProbComp K)}[k ∈ z.2.2.map component] :=
          prEvent_mono _ _ _ (by
            intro k hk
            exact List.mem_map.mpr ⟨target k, hk, hcomponent k⟩)
        simp only [prEvent_norm] at hmon ⊢
        refine hmon.trans ((component_uniform_mem_list_le _).trans ?_)
        simp only [List.length_map]
        gcongr
        exact_mod_cast hlen z hz
      simpa only [prEvent_norm] using hbound

/-- A uniformly random ECDH secret hits the fixed-input ideal game with probability at
most the direct-query budget divided by the ECDH key-space cardinality. -/
theorem idealHit_random_ecdh_le [SampleableType EcdhSecret]
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (q : ℕ) (hq : MakesAtMostQueries adv q) (b : Bool)
    (m₀ m₁ : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
    (c : EphemeralPub) (pq : KemCiphertext × KemSecret) :
    Pr{let k ← ($ᵗ EcdhSecret : ProbComp EcdhSecret)
       let hit ← idealHit viewTag stealthAddress adv b m₀ m₁ (c, k) pq}[hit = true] ≤
      (q : ℝ≥0∞) * (Nat.card EcdhSecret : ℝ≥0∞)⁻¹ := by
  let m := if b then m₁ else m₀
  let ann : HybridSecret → Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address :=
    fun secret => (⟨c, pq.1⟩, (viewTag secret, stealthAddress m.spendingPub secret))
  let target := fun k : EcdhSecret =>
    (m.viewingPub, m.encapsulationKey, c, pq.1, k, pq.2)
  have hswap :
      Pr{let k ← ($ᵗ EcdhSecret : ProbComp EcdhSecret)
         let hit ← idealHit viewTag stealthAddress adv b m₀ m₁ (c, k) pq}[hit = true] =
      Pr{let secret ← ($ᵗ HybridSecret : ProbComp HybridSecret)
         let k ← ($ᵗ EcdhSecret : ProbComp EcdhSecret)
         let z ← (simulateQ (trackingImpl (target k)) (adv m₀ m₁ (ann secret))).run (∅, false)}[
           z.2.2 = true] := by
    simpa only [idealHit, runAdversary, trackingImpl, m, ann, target, prEvent_norm, bind_assoc,
      pure_bind] using
      (prEvent_bind_bind_swap ($ᵗ EcdhSecret : ProbComp EcdhSecret)
        ($ᵗ HybridSecret : ProbComp HybridSecret)
        (fun k secret => (fun z => z.2.2 = true) <$>
          (simulateQ (trackingImpl (target k)) (adv m₀ m₁ (ann secret))).run (∅, false)))
  rw [hswap]
  have hbound :
      Pr{let hit ← (($ᵗ HybridSecret : ProbComp HybridSecret) >>= fun secret =>
        do let k ← ($ᵗ EcdhSecret : ProbComp EcdhSecret)
           let z ← (simulateQ (trackingImpl (target k)) (adv m₀ m₁ (ann secret))).run (∅, false)
           pure z.2.2)}[hit = true] ≤
        (q : ℝ≥0∞) * (Nat.card EcdhSecret : ℝ≥0∞)⁻¹ := by
    apply prEvent_bind_le_of_forall_le_of_support
    intro secret _
    simp only [prEvent_norm]
    exact trackingImpl_random_component_hit_le target (fun x => x.2.2.2.2.1)
      (fun _ => rfl) (adv m₀ m₁ (ann secret)) q (hq m₀ m₁ (ann secret))
  simpa only [prEvent_norm] using hbound

/-- A uniformly random ML-KEM secret hits the fixed-input ideal game with probability at
most the direct-query budget divided by the ML-KEM key-space cardinality. -/
theorem idealHit_random_mlkem_le [SampleableType KemSecret]
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (q : ℕ) (hq : MakesAtMostQueries adv q) (b : Bool)
    (m₀ m₁ : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
    (ec : EphemeralPub × EcdhSecret) (c : KemCiphertext) :
    Pr{let k ← ($ᵗ KemSecret : ProbComp KemSecret)
       let hit ← idealHit viewTag stealthAddress adv b m₀ m₁ ec (c, k)}[hit = true] ≤
      (q : ℝ≥0∞) * (Nat.card KemSecret : ℝ≥0∞)⁻¹ := by
  let m := if b then m₁ else m₀
  let ann : HybridSecret → Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address :=
    fun secret => (⟨ec.1, c⟩, (viewTag secret, stealthAddress m.spendingPub secret))
  let target := fun k : KemSecret =>
    (m.viewingPub, m.encapsulationKey, ec.1, c, ec.2, k)
  have hswap :
      Pr{let k ← ($ᵗ KemSecret : ProbComp KemSecret)
         let hit ← idealHit viewTag stealthAddress adv b m₀ m₁ ec (c, k)}[hit = true] =
      Pr{let secret ← ($ᵗ HybridSecret : ProbComp HybridSecret)
         let k ← ($ᵗ KemSecret : ProbComp KemSecret)
         let z ← (simulateQ (trackingImpl (target k)) (adv m₀ m₁ (ann secret))).run (∅, false)}[
           z.2.2 = true] := by
    simpa only [idealHit, runAdversary, trackingImpl, m, ann, target, prEvent_norm, bind_assoc,
      pure_bind] using
      (prEvent_bind_bind_swap ($ᵗ KemSecret : ProbComp KemSecret)
        ($ᵗ HybridSecret : ProbComp HybridSecret)
        (fun k secret => (fun z => z.2.2 = true) <$>
          (simulateQ (trackingImpl (target k)) (adv m₀ m₁ (ann secret))).run (∅, false)))
  rw [hswap]
  have hbound :
      Pr{let hit ← (($ᵗ HybridSecret : ProbComp HybridSecret) >>= fun secret =>
        do let k ← ($ᵗ KemSecret : ProbComp KemSecret)
           let z ← (simulateQ (trackingImpl (target k)) (adv m₀ m₁ (ann secret))).run (∅, false)
           pure z.2.2)}[hit = true] ≤
        (q : ℝ≥0∞) * (Nat.card KemSecret : ℝ≥0∞)⁻¹ := by
    apply prEvent_bind_le_of_forall_le_of_support
    intro secret _
    simp only [prEvent_norm]
    exact trackingImpl_random_component_hit_le target (fun x => x.2.2.2.2.2)
      (fun _ => rfl) (adv m₀ m₁ (ann secret)) q (hq m₀ m₁ (ann secret))
  simpa only [prEvent_norm] using hbound

/-- The random ECDH component branch is bounded by the direct-query budget. -/
theorem ecdhIdealHitBranch_random_le [SampleableType EcdhSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (q : ℕ) (hq : MakesAtMostQueries adv q) (b : Bool) :
    Pr{let hit ← (ecdhIdealHitBranch spendingPubGen ecdhKem mlkem viewTag
      stealthAddress adv b false)}[hit = true] ≤
      (q : ℝ≥0∞) * (Nat.card EcdhSecret : ℝ≥0∞)⁻¹ := by
  unfold ecdhIdealHitBranch
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply prEvent_bind_le_of_forall_le_of_support
  intro chosen _
  apply prEvent_bind_le_of_forall_le_of_support
  intro other _
  apply prEvent_bind_le_of_forall_le_of_support
  intro sp₀ _
  apply prEvent_bind_le_of_forall_le_of_support
  intro sp₁ _
  apply prEvent_bind_le_of_forall_le_of_support
  intro p₀ _
  apply prEvent_bind_le_of_forall_le_of_support
  intro p₁ _
  apply prEvent_bind_le_of_forall_le_of_support
  intro ec _
  let m₀ : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey :=
    ⟨sp₀, if b then other.1 else chosen.1, p₀.1⟩
  let m₁ : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey :=
    ⟨sp₁, if b then chosen.1 else other.1, p₁.1⟩
  let m := if b then m₁ else m₀
  have hswap :
      Pr{let k ← ($ᵗ EcdhSecret : ProbComp EcdhSecret)
         let pq ← mlkem.encaps m.encapsulationKey
         let hit ← idealHit viewTag stealthAddress adv b m₀ m₁ (ec.1, k) pq}[hit = true] =
      Pr{let pq ← mlkem.encaps m.encapsulationKey
         let k ← ($ᵗ EcdhSecret : ProbComp EcdhSecret)
         let hit ← idealHit viewTag stealthAddress adv b m₀ m₁ (ec.1, k) pq}[hit = true] := by
    simpa only [prEvent_norm] using
      (prEvent_bind_bind_swap ($ᵗ EcdhSecret : ProbComp EcdhSecret)
        (mlkem.encaps m.encapsulationKey)
        (fun k pq => (fun hit => hit = true) <$> idealHit viewTag stealthAddress adv b m₀ m₁
          (ec.1, k) pq))
  have hbound :
      Pr{let hit ← mlkem.encaps m.encapsulationKey >>= fun pq =>
        ($ᵗ EcdhSecret : ProbComp EcdhSecret) >>= fun k =>
          idealHit viewTag stealthAddress adv b m₀ m₁ (ec.1, k) pq}[hit = true] ≤
        (q : ℝ≥0∞) * (Nat.card EcdhSecret : ℝ≥0∞)⁻¹ := by
    apply prEvent_bind_le_of_forall_le_of_support
    intro pq _
    simpa only [prEvent_norm] using
      idealHit_random_ecdh_le viewTag stealthAddress adv q hq b m₀ m₁ ec.1 pq
  have hbefore :
      Pr{let k ← ($ᵗ EcdhSecret : ProbComp EcdhSecret)
         let pq ← mlkem.encaps m.encapsulationKey
         let hit ← idealHit viewTag stealthAddress adv b m₀ m₁ (ec.1, k) pq}[hit = true] ≤
        (q : ℝ≥0∞) * (Nat.card EcdhSecret : ℝ≥0∞)⁻¹ := by
    rw [hswap]
    simpa only [prEvent_norm] using hbound
  simpa only [prEvent_norm, m, m₀, m₁] using hbefore

/-- The random ML-KEM component branch is bounded by the direct-query budget. -/
theorem mlkemIdealHitBranch_random_le [SampleableType KemSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (q : ℕ) (hq : MakesAtMostQueries adv q) (b : Bool) :
    Pr{let hit ← (mlkemIdealHitBranch spendingPubGen ecdhKem mlkem viewTag
      stealthAddress adv b false)}[hit = true] ≤
      (q : ℝ≥0∞) * (Nat.card KemSecret : ℝ≥0∞)⁻¹ := by
  unfold mlkemIdealHitBranch
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply prEvent_bind_le_of_forall_le_of_support
  intro chosen _
  apply prEvent_bind_le_of_forall_le_of_support
  intro other _
  apply prEvent_bind_le_of_forall_le_of_support
  intro sp₀ _
  apply prEvent_bind_le_of_forall_le_of_support
  intro sp₁ _
  apply prEvent_bind_le_of_forall_le_of_support
  intro e₀ _
  apply prEvent_bind_le_of_forall_le_of_support
  intro e₁ _
  apply prEvent_bind_le_of_forall_le_of_support
  intro pq _
  let m₀ : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey :=
    ⟨sp₀, e₀.1, if b then other.1 else chosen.1⟩
  let m₁ : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey :=
    ⟨sp₁, e₁.1, if b then chosen.1 else other.1⟩
  let m := if b then m₁ else m₀
  have hswap :
      Pr{let k ← ($ᵗ KemSecret : ProbComp KemSecret)
         let ec ← ecdhKem.encaps m.viewingPub
         let hit ← idealHit viewTag stealthAddress adv b m₀ m₁ ec (pq.1, k)}[hit = true] =
      Pr{let ec ← ecdhKem.encaps m.viewingPub
         let k ← ($ᵗ KemSecret : ProbComp KemSecret)
         let hit ← idealHit viewTag stealthAddress adv b m₀ m₁ ec (pq.1, k)}[hit = true] := by
    simpa only [prEvent_norm] using
      (prEvent_bind_bind_swap ($ᵗ KemSecret : ProbComp KemSecret)
        (ecdhKem.encaps m.viewingPub)
        (fun k ec => (fun hit => hit = true) <$> idealHit viewTag stealthAddress adv b m₀ m₁
          ec (pq.1, k)))
  have hbound :
      Pr{let hit ← ecdhKem.encaps m.viewingPub >>= fun ec =>
        ($ᵗ KemSecret : ProbComp KemSecret) >>= fun k =>
          idealHit viewTag stealthAddress adv b m₀ m₁ ec (pq.1, k)}[hit = true] ≤
        (q : ℝ≥0∞) * (Nat.card KemSecret : ℝ≥0∞)⁻¹ := by
    apply prEvent_bind_le_of_forall_le_of_support
    intro ec _
    simpa only [prEvent_norm] using
      idealHit_random_mlkem_le viewTag stealthAddress adv q hq b m₀ m₁ ec pq.1
  have hbefore :
      Pr{let k ← ($ᵗ KemSecret : ProbComp KemSecret)
         let ec ← ecdhKem.encaps m.viewingPub
         let hit ← idealHit viewTag stealthAddress adv b m₀ m₁ ec (pq.1, k)}[hit = true] ≤
        (q : ℝ≥0∞) * (Nat.card KemSecret : ℝ≥0∞)⁻¹ := by
    rw [hswap]
    simpa only [prEvent_norm] using hbound
  simpa only [prEvent_norm, m, m₀, m₁] using hbefore

/-- The real ECDH component branch is bounded by its named IND-CPA reduction and
the direct-query point-mass term. -/
theorem ecdhIdealHitBranch_real_le [SampleableType EcdhSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (q : ℕ) (hq : MakesAtMostQueries adv q) (b : Bool) :
    Pr{let hit ← (ecdhIdealHitBranch spendingPubGen ecdhKem mlkem viewTag
      stealthAddress adv b true)}[hit = true] ≤
      KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
        (ecdhHitReduction spendingPubGen ecdhKem mlkem viewTag stealthAddress adv b) +
        (q : ℝ≥0∞) * (Nat.card EcdhSecret : ℝ≥0∞)⁻¹ := by
  have h := indCpa_real_event_le ecdhKem
    (ecdhHitReduction spendingPubGen ecdhKem mlkem viewTag stealthAddress adv b)
  rw [prEvent_eq_evalDist_singleton, prEvent_eq_evalDist_singleton,
    ecdhHitReduction_branch_evalDist, ecdhHitReduction_branch_evalDist,
    ← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton] at h
  exact h.trans (add_le_add le_rfl
    (ecdhIdealHitBranch_random_le spendingPubGen ecdhKem mlkem viewTag stealthAddress adv q hq b))

/-- The real ML-KEM component branch is bounded by its named IND-CPA reduction and
the direct-query point-mass term. -/
theorem mlkemIdealHitBranch_real_le [SampleableType KemSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (q : ℕ) (hq : MakesAtMostQueries adv q) (b : Bool) :
    Pr{let hit ← (mlkemIdealHitBranch spendingPubGen ecdhKem mlkem viewTag
      stealthAddress adv b true)}[hit = true] ≤
      KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
        (mlkemHitReduction spendingPubGen ecdhKem mlkem viewTag stealthAddress adv b) +
        (q : ℝ≥0∞) * (Nat.card KemSecret : ℝ≥0∞)⁻¹ := by
  have h := indCpa_real_event_le mlkem
    (mlkemHitReduction spendingPubGen ecdhKem mlkem viewTag stealthAddress adv b)
  rw [prEvent_eq_evalDist_singleton, prEvent_eq_evalDist_singleton,
    mlkemHitReduction_branch_evalDist, mlkemHitReduction_branch_evalDist,
    ← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton] at h
  exact h.trans (add_le_add le_rfl
    (mlkemIdealHitBranch_random_le spendingPubGen ecdhKem mlkem viewTag stealthAddress adv q hq b))

/-- The ECDH reduction's fixed-recipient CPA advantage and random-query term. -/
noncomputable def ecdhHitBound [SampleableType EcdhSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (q : ℕ) (b : Bool) : ℝ≥0∞ :=
  KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
    (ecdhHitReduction spendingPubGen ecdhKem mlkem viewTag stealthAddress adv b) +
    (q : ℝ≥0∞) / (Nat.card EcdhSecret : ℝ≥0∞)

/-- The ML-KEM reduction's fixed-recipient CPA advantage and random-query term. -/
noncomputable def mlkemHitBound [SampleableType KemSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (q : ℕ) (b : Bool) : ℝ≥0∞ :=
  KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
    (mlkemHitReduction spendingPubGen ecdhKem mlkem viewTag stealthAddress adv b) +
    (q : ℝ≥0∞) / (Nat.card KemSecret : ℝ≥0∞)

/-- Either recipient's ideal hit probability is bounded by the ECDH component reduction. -/
theorem idealRecipientHit_le_ecdh [SampleableType EcdhSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (q : ℕ) (hq : MakesAtMostQueries adv q) (b : Bool) :
    Pr{let hit ← (idealRecipientHit spendingPubGen ecdhKem mlkem viewTag stealthAddress
      adv b)}[hit = true] ≤
      ecdhHitBound spendingPubGen ecdhKem mlkem viewTag stealthAddress adv q b := by
  rw [prEvent_eq_evalDist_singleton, idealRecipientHit_evalDist_eq_ecdh_real,
    ← prEvent_eq_evalDist_singleton]
  simpa only [ecdhHitBound, div_eq_mul_inv] using
    ecdhIdealHitBranch_real_le spendingPubGen ecdhKem mlkem viewTag stealthAddress adv q hq b

/-- Either recipient's ideal hit probability is bounded by the ML-KEM component reduction. -/
theorem idealRecipientHit_le_mlkem [SampleableType KemSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (q : ℕ) (hq : MakesAtMostQueries adv q) (b : Bool) :
    Pr{let hit ← (idealRecipientHit spendingPubGen ecdhKem mlkem viewTag stealthAddress
      adv b)}[hit = true] ≤
      mlkemHitBound spendingPubGen ecdhKem mlkem viewTag stealthAddress adv q b := by
  rw [prEvent_eq_evalDist_singleton, idealRecipientHit_evalDist_eq_mlkem_real,
    ← prEvent_eq_evalDist_singleton]
  simpa only [mlkemHitBound, div_eq_mul_inv] using
    mlkemIdealHitBranch_real_le spendingPubGen ecdhKem mlkem viewTag stealthAddress adv q hq b

/-- The ideal hit probability is bounded by the average of the two ECDH recipient bounds. -/
theorem hitProbability_ideal_le_ecdh [SampleableType EcdhSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (q : ℕ) (hq : MakesAtMostQueries adv q) :
    hitProbability spendingPubGen ecdhKem mlkem viewTag stealthAddress adv false ≤
      (ecdhHitBound spendingPubGen ecdhKem mlkem viewTag stealthAddress adv q false +
        ecdhHitBound spendingPubGen ecdhKem mlkem viewTag stealthAddress adv q true) / 2 := by
  rw [hitProbability_ideal_eq_recipient_average]
  have h₀ := idealRecipientHit_le_ecdh spendingPubGen ecdhKem mlkem viewTag stealthAddress
    adv q hq false
  have h₁ := idealRecipientHit_le_ecdh spendingPubGen ecdhKem mlkem viewTag stealthAddress
    adv q hq true
  gcongr

/-- The ideal hit probability is bounded by the average of the two ML-KEM recipient bounds. -/
theorem hitProbability_ideal_le_mlkem [SampleableType KemSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (q : ℕ) (hq : MakesAtMostQueries adv q) :
    hitProbability spendingPubGen ecdhKem mlkem viewTag stealthAddress adv false ≤
      (mlkemHitBound spendingPubGen ecdhKem mlkem viewTag stealthAddress adv q false +
        mlkemHitBound spendingPubGen ecdhKem mlkem viewTag stealthAddress adv q true) / 2 := by
  rw [hitProbability_ideal_eq_recipient_average]
  have h₀ := idealRecipientHit_le_mlkem spendingPubGen ecdhKem mlkem viewTag stealthAddress
    adv q hq false
  have h₁ := idealRecipientHit_le_mlkem spendingPubGen ecdhKem mlkem viewTag stealthAddress
    adv q hq true
  gcongr

/-- Either component provides an alternative passive real-versus-ideal total variation bound. -/
theorem experiment_real_ideal_tv_le_min [SampleableType EcdhSecret] [SampleableType KemSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (q : ℕ) (hq : MakesAtMostQueries adv q) :
    measureETVDist
      (experiment spendingPubGen ecdhKem mlkem viewTag stealthAddress adv true)
      (experiment spendingPubGen ecdhKem mlkem viewTag stealthAddress adv false) ≤
      min
        ((ecdhHitBound spendingPubGen ecdhKem mlkem viewTag stealthAddress adv q false +
          ecdhHitBound spendingPubGen ecdhKem mlkem viewTag stealthAddress adv q true) / 2)
        ((mlkemHitBound spendingPubGen ecdhKem mlkem viewTag stealthAddress adv q false +
          mlkemHitBound spendingPubGen ecdhKem mlkem viewTag stealthAddress adv q true) / 2) := by
  refine (experiment_real_ideal_tv_le_hit spendingPubGen ecdhKem mlkem viewTag stealthAddress
    adv).trans ?_
  exact le_min
    (hitProbability_ideal_le_ecdh spendingPubGen ecdhKem mlkem viewTag stealthAddress adv q hq)
    (hitProbability_ideal_le_mlkem spendingPubGen ecdhKem mlkem viewTag stealthAddress adv q hq)

/-- Adapt an adversary to a partial address function without passing a failure to it.
The failed branch performs no oracle queries. -/
def guardAdversary
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address) :
    Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag (Option Address) :=
  fun m₀ m₁ ann =>
    match ann.2.2 with
    | none => pure false
    | some address => adv m₀ m₁ (ann.1, (ann.2.1, address))

omit [DecidableEq ViewingPub] [DecidableEq EncapsulationKey] [DecidableEq EphemeralPub]
  [DecidableEq KemCiphertext] [DecidableEq EcdhSecret] [DecidableEq KemSecret]
  [SampleableType HybridSecret] in
/-- The guarded adapter preserves the original direct-query budget. -/
theorem guardAdversary_makesAtMostQueries
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (q : ℕ) (hq : MakesAtMostQueries adv q) :
    MakesAtMostQueries (guardAdversary adv) q := by
  intro m₀ m₁ ann
  cases h : ann.2.2 with
  | none =>
    simpa only [guardAdversary, h] using
      (isQueryBoundP_pure (spec := KEM.combinerROSpec ViewingPub EncapsulationKey EphemeralPub
        KemCiphertext EcdhSecret KemSecret HybridSecret) (fun t => t.isRight) false q)
  | some address =>
    simpa only [guardAdversary, h] using hq m₀ m₁ (ann.1, (ann.2.1, address))

/-- One-shot passive game with an aborting partial address derivation. Failure is not
shown to the adversary, and success retains both the verdict and the direct-query hit flag. -/
noncomputable def guardedExperiment
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Option Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (real : Bool) : ProbComp (Option (Bool × Bool)) := do
  let sp₀ ← spendingPubGen
  let e₀ ← ecdhKem.keygen
  let p₀ ← mlkem.keygen
  let sp₁ ← spendingPubGen
  let e₁ ← ecdhKem.keygen
  let p₁ ← mlkem.keygen
  let b ← ($ᵗ Bool : ProbComp Bool)
  let m₀ : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey :=
    ⟨sp₀, e₀.1, p₀.1⟩
  let m₁ : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey :=
    ⟨sp₁, e₁.1, p₁.1⟩
  let m := if b then m₁ else m₀
  let ec ← ecdhKem.encaps m.viewingPub
  let pq ← mlkem.encaps m.encapsulationKey
  let challenge := (m.viewingPub, m.encapsulationKey, ec.1, pq.1, ec.2, pq.2)
  let (secret, cache) ← if real then
    ((KEM.combinerSpec ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret).randomOracle challenge).run ∅
    else do
      let secret ← ($ᵗ HybridSecret : ProbComp HybridSecret)
      pure (secret, ∅)
  match stealthAddress m.spendingPub secret with
  | none => pure none
  | some address =>
    let ann : Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address :=
      (⟨ec.1, pq.1⟩, (viewTag secret, address))
    let (guess, finalState) ← runAdversary challenge adv m₀ m₁ ann (cache, false)
    pure (some (b == guess, finalState.2))

/-- The guarded games agree until the ideal adversary hits the challenge; on guard failure
both games abort before running an adversary. -/
theorem guardedExperiment_until_bad_coupling
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Option Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address) :
    RelTriple (guardedExperiment spendingPubGen ecdhKem mlkem viewTag stealthAddress adv false)
      (guardedExperiment spendingPubGen ecdhKem mlkem viewTag stealthAddress adv true)
      (fun i r => (∃ x, i = some x ∧ x.2 = true) ∨ i = r) := by
  simp only [guardedExperiment, Bool.false_eq_true, ↓reduceIte, randomOracle.run_eq,
    KEM.empty_cache_apply, bind_assoc, pure_bind]
  repeat' first
    | (apply relTriple_bind (relTriple_refl _); intro a b hab; subst b)
  split
  · exact relTriple_pure_pure (Or.inr rfl)
  · apply relTriple_bind (trackingImpl_coupling _ _ _ _ (stateRelated_empty_seeded _ _))
    intro i r hir
    apply relTriple_pure_pure
    rcases hir with hb | ⟨heq, hs⟩
    · exact Or.inl ⟨_, rfl, hb⟩
    · right
      simp only [heq, hs.1, hs.2.1]

omit [DecidableEq ViewingPub] [DecidableEq EncapsulationKey] [DecidableEq EphemeralPub]
  [DecidableEq KemCiphertext] [DecidableEq EcdhSecret] [DecidableEq KemSecret]
  [SampleableType HybridSecret] in
/-- Any coupling agreeing outside an ideal bad event bounds the output total variation. -/
theorem until_bad_tv {α : Type} [MeasurableSpace α] (real ideal : ProbComp α) (bad : α → Prop)
    (h : RelTriple ideal real (fun i r => bad i ∨ i = r)) :
    measureETVDist real ideal ≤ Pr{let i ← ideal}[bad i] := by
  refine iSup_le fun A => ?_
  have hA (oa : ProbComp α) :
      𝒟[oa] A.1 = Pr{let z ← oa}[z ∈ A.1] := by
    have he := prEvent_eq_evalDist oa (· ∈ A.1) A.2.mem
    rw [Set.ofPred_mem_eq] at he
    exact he.symm
  rw [hA, hA]
  apply ENNReal.absDiff_le_iff.2
  constructor
  · calc
      Pr{let r ← real}[r ∈ A.1] ≤ Pr{let i ← ideal}[i ∈ A.1 ∨ bad i] :=
        prEvent_le_of_relTriple (relTriple_symm h) (by
          intro r i hri hr
          rcases hri with hi | hir
          · exact Or.inr hi
          · exact Or.inl (hir ▸ hr))
      _ ≤ Pr{let i ← ideal}[i ∈ A.1] + Pr{let i ← ideal}[bad i] :=
        prEvent_or_le ideal _ _
  · have hgood :
        Pr{let i ← ideal}[i ∈ A.1 ∧ ¬ bad i] ≤ Pr{let r ← real}[r ∈ A.1] :=
      prEvent_le_of_relTriple h (by
        intro i r hir hi
        rcases hir with hb | heq
        · exact (hi.2 hb).elim
        · exact heq ▸ hi.1)
    calc
      Pr{let i ← ideal}[i ∈ A.1] ≤
          Pr{let i ← ideal}[(i ∈ A.1 ∧ ¬ bad i) ∨ bad i] :=
        prEvent_mono _ _ _ (by
          intro i hi
          by_cases hb : bad i
          · exact Or.inr hb
          · exact Or.inl ⟨hi, hb⟩)
      _ ≤ Pr{let i ← ideal}[i ∈ A.1 ∧ ¬ bad i] +
            Pr{let i ← ideal}[bad i] := prEvent_or_le ideal _ _
      _ ≤ Pr{let r ← real}[r ∈ A.1] + Pr{let i ← ideal}[bad i] :=
        add_le_add hgood le_rfl

/-- The guarded one-shot game's real/ideal distance is bounded by its ideal hit event. -/
theorem guardedExperiment_real_ideal_tv_le_hit
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Option Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address) :
    measureETVDist
      (guardedExperiment spendingPubGen ecdhKem mlkem viewTag stealthAddress adv true)
      (guardedExperiment spendingPubGen ecdhKem mlkem viewTag stealthAddress adv false) ≤
    Pr{let i ← guardedExperiment spendingPubGen ecdhKem mlkem viewTag stealthAddress adv false}[
      ∃ x, i = some x ∧ x.2 = true] :=
  until_bad_tv _ _ _ (guardedExperiment_until_bad_coupling spendingPubGen ecdhKem mlkem
    viewTag stealthAddress adv)

/-- The guarded game's hit flag has the same law as the total-address game's hit flag
with the zero-query guard adapter. -/
theorem guardedExperiment_hit_eq_wrapped
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Option Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address) (real : Bool) :
    (fun z : Option (Bool × Bool) => z.elim false Prod.snd) <$>
        guardedExperiment spendingPubGen ecdhKem mlkem viewTag stealthAddress adv real =
      Prod.snd <$> experiment spendingPubGen ecdhKem mlkem viewTag stealthAddress
        (guardAdversary adv) real := by
  cases real <;>
    simp only [guardedExperiment, experiment, Bool.false_eq_true, ↓reduceIte,
      randomOracle.run_eq, KEM.empty_cache_apply, map_eq_bind_pure_comp, bind_assoc, pure_bind]
  all_goals
    repeat' first | (apply bind_congr; intro _)
    split <;> simp_all only [guardAdversary, runAdversary, simulateQ_pure, StateT.run_pure,
      bind_assoc, pure_bind, Option.elim_none, Option.elim_some, Function.comp_apply]

/-- The guarded hit event has exactly the probability of the wrapped total game's hit. -/
theorem guardedExperiment_hitProbability_eq
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Option Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address) (real : Bool) :
    Pr{let i ← guardedExperiment spendingPubGen ecdhKem mlkem viewTag stealthAddress adv real}[
      ∃ x, i = some x ∧ x.2 = true] =
    hitProbability spendingPubGen ecdhKem mlkem viewTag stealthAddress (guardAdversary adv)
      real := by
  have hevents (i : Option (Bool × Bool)) :
      (∃ x, i = some x ∧ x.2 = true) ↔ i.elim false Prod.snd = true := by
    cases i with
    | none =>
      constructor
      · rintro ⟨_, h, _⟩
        cases h
      · intro h
        cases h
    | some x =>
      constructor
      · rintro ⟨_, h, hx⟩
        cases h
        exact hx
      · intro hx
        exact ⟨x, rfl, hx⟩
  calc
    _ = Pr{let i ← (guardedExperiment spendingPubGen ecdhKem mlkem viewTag
        stealthAddress adv real)}[i.elim false Prod.snd = true] :=
      prEvent_congr _ _ _ hevents
    _ = Pr{let b ← ((fun z : Option (Bool × Bool) => z.elim false Prod.snd) <$>
        guardedExperiment spendingPubGen ecdhKem mlkem viewTag stealthAddress adv real)}[
        b = true] := by rw [prEvent_map]
    _ = Pr{let b ← (Prod.snd <$> experiment spendingPubGen ecdhKem mlkem viewTag
        stealthAddress (guardAdversary adv) real)}[b = true] := by
      rw [guardedExperiment_hit_eq_wrapped]
    _ = _ := by rw [prEvent_map, hitProbability]

/-- The guarded game's real/ideal distance is bounded by the same minimum of averaged
component hit bounds, for the zero-query guard adapter. -/
theorem guardedExperiment_real_ideal_le_min
    [SampleableType EcdhSecret] [SampleableType KemSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Option Address)
    (adv : Adversary SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address)
    (q : ℕ) (hq : MakesAtMostQueries adv q) :
    measureETVDist
      (guardedExperiment spendingPubGen ecdhKem mlkem viewTag stealthAddress adv true)
      (guardedExperiment spendingPubGen ecdhKem mlkem viewTag stealthAddress adv false) ≤
    min
      ((ecdhHitBound spendingPubGen ecdhKem mlkem viewTag stealthAddress
          (guardAdversary adv) q false +
        ecdhHitBound spendingPubGen ecdhKem mlkem viewTag stealthAddress
          (guardAdversary adv) q true) / 2)
      ((mlkemHitBound spendingPubGen ecdhKem mlkem viewTag stealthAddress
          (guardAdversary adv) q false +
        mlkemHitBound spendingPubGen ecdhKem mlkem viewTag stealthAddress
          (guardAdversary adv) q true) / 2) := by
  refine (guardedExperiment_real_ideal_tv_le_hit spendingPubGen ecdhKem mlkem viewTag
    stealthAddress adv).trans ?_
  rw [guardedExperiment_hitProbability_eq]
  exact le_min
    (hitProbability_ideal_le_ecdh spendingPubGen ecdhKem mlkem viewTag stealthAddress
      (guardAdversary adv) q (guardAdversary_makesAtMostQueries adv q hq))
    (hitProbability_ideal_le_mlkem spendingPubGen ecdhKem mlkem viewTag stealthAddress
      (guardAdversary adv) q (guardAdversary_makesAtMostQueries adv q hq))

end Game
end Scheme3ROSecurity
end PqStealth
