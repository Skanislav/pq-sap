import PqStealth.Foundations.Reorder
import PqStealth.Hybrid.HybridRO
import PqStealth.KEM.KEMAnonymity.Oracle
import PqStealth.KEM.UnintendedKey
import PqStealth.KEM.UpstreamANO
import VCVio.CryptoFoundations.KeyEncapMech.ANO
import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
import VCVio.OracleComp.SimSemantics.StateT.BundledSemantics

/-!
# The random-oracle hybrid in simulator form

This module provides the common machinery for the random-oracle hybrid's simulator-form games:
the oracle world, the stateful `simImpl` answering the second leg's oracle, combiner, and
decapsulation queries over a lazily sampled combiner table, and the events used to bound the game
hops.

## Main definitions

* `PqStealth.KEM.keyCollisionProb`: the probability that two independent key generations of both
  legs agree on both public keys
* `PqStealth.KEM.hybridRO`: the random-oracle hybrid with a second leg over `OracleComp spec₂`
* `PqStealth.KEM.CorrectnessError`: the probability that decapsulation fails to recover the
  encapsulated key is at most `δ`
* `PqStealth.KEM.hybridRuntime`: the runtime of the hybrid: the combiner is a lazily sampled
  random oracle, starting empty
* `PqStealth.KEM.DecapsFn`: the decapsulation of a KEM is a deterministic function `d`
* `PqStealth.KEM.CtSpread`: every ciphertext has probability at most `γ` under encapsulation to
  an honest key
-/

open OracleComp OracleSpec MeasureTheory ENNReal

namespace PqStealth

namespace KEM

variable {PK₁ SK₁ C₁ K₁ PK₂ SK₂ C₂ K₂ K : Type}

/-- The six inputs of one combiner query. -/
abbrev CombIn (PK₁ PK₂ C₁ C₂ K₁ K₂ : Type) := PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂

/-- The lazily sampled combiner table. -/
abbrev CombCache (PK₁ PK₂ C₁ C₂ K₁ K₂ K : Type) :=
  (combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).QueryCache

/-- The random-oracle hybrid with a second leg over `OracleComp spec₂`; at a `ProbComp` second
leg, `spec₂` is `unifSpec`. -/
abbrev hybridRO {ι₂ : Type} {spec₂ : OracleSpec ι₂} [MonadLiftT ProbComp (OracleComp spec₂)]
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEMScheme (OracleComp spec₂) K₂ PK₂ SK₂ C₂)
    (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂) :=
  parallelRO (K := K) (spec₂ := spec₂) kem₁ kem₂ p₁ p₂

/-- The oracle world of the hybrid's anonymity adversary: the second leg's oracle `spec₂`, the
combiner and the decapsulation oracle `(β, c) ↦ decaps` under key `β`. -/
abbrev HybridOracleSpec {ι₂ : Type} (spec₂ : OracleSpec ι₂) (PK₁ PK₂ C₁ C₂ K₁ K₂ K : Type) :=
  withCombiner spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K + ((Bool × (C₁ × C₂)) →ₒ Option K)

section instances

variable [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [SampleableType K]

/-- The runtime of the hybrid: the combiner is a lazily sampled random oracle, starting empty. -/
noncomputable def hybridRuntime :
    ProbCompRuntime (OracleComp (combinerROSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K)) :=
  ProbCompRuntime.withStateOracle (combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).randomOracle ∅

end instances

/-- The decapsulation of a KEM is a deterministic function `d`. -/
def DecapsFn {PK SK C K' : Type} (kem : KEM PK SK C K') (d : SK → C → Option K') : Prop :=
  ∀ sk c, kem.decaps sk c = pure (d sk c)

/-- Every ciphertext has probability at most `γ` under encapsulation to an honest key. -/
def CtSpread {PK SK C K' : Type} (kem : KEM PK SK C K') (γ : ℝ≥0∞) : Prop :=
  ∀ pk sk, (pk, sk) ∈ support kem.keygen → ∀ c : C, Pr{let e ← kem.encaps pk}[e.1 = c] ≤ γ

/-- The probability that decapsulation fails to recover the encapsulated key is at most `δ`. -/
def CorrectnessError {PK SK C K' : Type} [DecidableEq K'] (kem : KEM PK SK C K') (δ : ℝ≥0∞) :
    Prop :=
  𝒟[kem.correctnessExperiment] {false} ≤ δ

/-- The probability that two independent key generations of both legs agree on both public
keys. -/
noncomputable def keyCollisionProb (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) :
    ℝ≥0∞ :=
  Pr{let a₀ ← kem₁.keygen; let b₀ ← kem₂.keygen; let a₁ ← kem₁.keygen; let b₁ ← kem₂.keygen}[
    a₀.1 = a₁.1 ∧ b₀.1 = b₁.1]

/-- The adversary makes at most `qPre` (`qPost`) combiner queries before (after) the challenge and
at most `qDpre` decapsulation queries before the challenge. -/
def MakesAtMostCombinerQueries {ι₂ : Type} {spec₂ : OracleSpec ι₂}
    [MonadLiftT ProbComp (OracleComp spec₂)] (kem₁ : KEM PK₁ SK₁ C₁ K₁)
    (kem₂ : KEMScheme (OracleComp spec₂) K₂ PK₂ SK₂ C₂) (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary) (qPre qPost qDpre : ℕ) : Prop :=
  (∀ pk0 pk1, IsQueryBoundP (A.preChallenge pk0 pk1) (fun i => i matches .inl (.inr _)) qPre) ∧
  (∀ pk0 pk1, IsQueryBoundP (A.preChallenge pk0 pk1) (fun i => i matches .inr _) qDpre) ∧
  (∀ st c k, IsQueryBoundP (A.postChallenge st c k) (fun i => i matches .inl (.inr _)) qPost)

/-- The state of the simulator. -/
structure SimState (PK₁ PK₂ C₁ C₂ K₁ K₂ K : Type) where
  /-- The combiner table. -/
  comb : CombCache PK₁ PK₂ C₁ C₂ K₁ K₂ K
  /-- Answers to `(β, (c₁, c₂*))` once the challenge is fresh. -/
  chal : Bool × C₁ → Option K
  /-- The `(c₂, k₂)` of every direct combiner query, newest first. -/
  dq : List (C₂ × K₂)
  /-- The `c₂` of every pre-challenge decapsulation query. -/
  dpre : List C₂

/-- The empty simulator state. -/
def SimState.init : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K := ⟨∅, fun _ => none, [], []⟩

/-- The parameters of the simulator: the public keys, the leg decapsulation backends, the
challenge ciphertext (`none` before the challenge) and whether the challenge answers are fresh. -/
structure SimCfg {ιS : Type} (S : OracleSpec ιS) (PK₁ PK₂ C₁ C₂ K₁ K₂ : Type) where
  /-- The hybrid public key the combiner is fed for each slot: derived from the slot's secret
  keys in the real game, the generated public keys in the reductions. -/
  pk : Bool → PK₁ × PK₂
  /-- Leg 1 decapsulation under slot `β`. -/
  dec₁ : Bool → C₁ → OracleComp S (Option K₁)
  /-- Leg 2 decapsulation under slot `β`. -/
  dec₂ : Bool → C₂ → OracleComp S (Option K₂)
  /-- The challenge ciphertext, `none` before the challenge. -/
  chall : Option (C₁ × C₂)
  /-- Answer `(β, (c₁, c₂*))` from `chal`. -/
  fresh : Bool

section sim

variable {ιS : Type} {S : OracleSpec ιS} [MonadLiftT ProbComp (OracleComp S)]
  [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [SampleableType K]

/-- One query to the lazily sampled combiner table. -/
noncomputable def roQuery (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂) :
    StateT (SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) (OracleComp S) K :=
  StateT.mk fun st => (fun r => (r.1, { st with comb := r.2 })) <$>
    (liftM (((combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K).randomOracle x).run st.comb) :
      OracleComp S (K × CombCache PK₁ PK₂ C₁ C₂ K₁ K₂ K))

/-- The lazily sampled answer to `(β, (c₁, c₂*))` in the fresh world. -/
noncomputable def chalQuery (i : Bool × C₁) :
    StateT (SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) (OracleComp S) K := do
  let st ← get
  match st.chal i with
  | some k => pure k
  | none =>
    let k ← StateT.lift (liftM ($ᵗ K : ProbComp K) : OracleComp S K)
    set { st with chal := Function.update st.chal i (some k) }
    pure k

/-- A combiner query made directly by the adversary: it is recorded in `dq`. -/
noncomputable def directRO (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂) :
    StateT (SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) (OracleComp S) K := do
  modify fun st => { st with dq := (x.2.2.2.1, x.2.2.2.2.2) :: st.dq }
  roQuery (S := S) x

/-- The simulated decapsulation oracle. -/
noncomputable def decapsQ (cfg : SimCfg S PK₁ PK₂ C₁ C₂ K₁ K₂) (β : Bool) (c : C₁ × C₂) :
    StateT (SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) (OracleComp S) (Option K) := do
  if cfg.chall.isNone then modify fun st => { st with dpre := c.2 :: st.dpre }
  if cfg.chall = some c then pure none
  else if cfg.fresh = true ∧ cfg.chall.map Prod.snd = some c.2 then
    let k₁? ← StateT.lift (cfg.dec₁ β c.1)
    match k₁? with
    | none => pure none
    | some _ => some <$> chalQuery (S := S) (β, c.1)
  else
    let k₁? ← StateT.lift (cfg.dec₁ β c.1)
    let k₂? ← StateT.lift (cfg.dec₂ β c.2)
    match k₁?, k₂? with
    | some k₁, some k₂ => some <$> roQuery (S := S) ((cfg.pk β).1, (cfg.pk β).2, c.1, c.2, k₁, k₂)
    | _, _ => pure none

/-- The simulator: it answers the three oracles of the hybrid adversary, forwarding the second
leg's oracle `spec₂` to the outer oracles `S`. -/
noncomputable def simImpl {ι₂ : Type} {spec₂ : OracleSpec ι₂}
    [MonadLiftT (OracleComp spec₂) (OracleComp S)] (cfg : SimCfg S PK₁ PK₂ C₁ C₂ K₁ K₂) :
    QueryImpl (HybridOracleSpec spec₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K)
      (StateT (SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) (OracleComp S)) :=
  ((⟨fun t => StateT.lift (liftM (query (spec := spec₂) t : OracleComp spec₂ _))⟩ :
      QueryImpl spec₂ (StateT (SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) (OracleComp S))) +
    (⟨fun x => directRO (S := S) x⟩ :
      QueryImpl (combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K)
        (StateT (SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) (OracleComp S)))) +
  (⟨fun βc => decapsQ cfg βc.1 βc.2⟩ :
    QueryImpl ((Bool × (C₁ × C₂)) →ₒ Option K)
      (StateT (SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) (OracleComp S)))

end sim
section games

variable [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [SampleableType K]

/-- The configuration of the simulator when it runs against the honest legs: leg decapsulation is
the legs' own, with the given keys. -/
def realCfg (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)
    (keys₁ : Bool → PK₁ × SK₁) (keys₂ : Bool → PK₂ × SK₂) (chall : Option (C₁ × C₂))
    (fresh : Bool) : SimCfg unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂ where
  pk β := (p₁ (keys₁ β).2, p₂ (keys₂ β).2)
  dec₁ β c := kem₁.decaps (keys₁ β).2 c
  dec₂ β c := kem₂.decaps (keys₂ β).2 c
  chall := chall
  fresh := fresh

/-- The outcome of a full run of a game: the keys, the hidden bit, the adversary's guess, the leg-2
challenge and the final simulator state. -/
structure HybRun (PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K : Type) where
  /-- The leg-1 keys of the two slots. -/
  keys₁ : Bool → PK₁ × SK₁
  /-- The leg-2 keys of the two slots. -/
  keys₂ : Bool → PK₂ × SK₂
  /-- The hidden bit. -/
  b : Bool
  /-- The adversary's guess. -/
  b' : Bool
  /-- The leg-2 challenge ciphertext. -/
  c₂s : C₂
  /-- The leg-2 challenge key. -/
  k₂s : K₂
  /-- The final simulator state. -/
  sim : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K

/-- The outcome of a game up to and including the challenge. -/
structure HybPre (St PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K : Type) where
  /-- The leg-1 keys of the two slots. -/
  keys₁ : Bool → PK₁ × SK₁
  /-- The leg-2 keys of the two slots. -/
  keys₂ : Bool → PK₂ × SK₂
  /-- The adversary's state after the pre-challenge phase. -/
  st : St
  /-- The simulator state after the pre-challenge phase. -/
  sim : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K
  /-- The hidden bit. -/
  b : Bool
  /-- The leg-1 challenge ciphertext. -/
  c₁s : C₁
  /-- The leg-1 challenge key. -/
  k₁s : K₁
  /-- The leg-2 challenge ciphertext. -/
  c₂s : C₂
  /-- The leg-2 challenge key. -/
  k₂s : K₂

section gamesVars

variable (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEM PK₂ SK₂ C₂ K₂) (p₁ : SK₁ → PK₁)
  (p₂ : SK₂ → PK₂) (A : (hybridRO (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary)

/-- The game up to the challenge: key generation, the pre-challenge phase against the simulator,
and the challenge encapsulations. -/
noncomputable def gamePre : ProbComp (HybPre A.State PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) := do
  let a₀ ← kem₁.keygen
  let b₀ ← kem₂.keygen
  let a₁ ← kem₁.keygen
  let b₁ ← kem₂.keygen
  let keys₁ : Bool → PK₁ × SK₁ := fun β => if β then a₁ else a₀
  let keys₂ : Bool → PK₂ × SK₂ := fun β => if β then b₁ else b₀
  let r ← (simulateQ (simImpl (K := K) (realCfg kem₁ kem₂ p₁ p₂ keys₁ keys₂ none false))
    (A.preChallenge (a₀.1, b₀.1) (a₁.1, b₁.1))).run SimState.init
  let b ← ($ᵗ Bool : ProbComp Bool)
  let e₁ ← kem₁.encaps (keys₁ b).1
  let e₂ ← kem₂.encaps (keys₂ b).1
  pure ⟨keys₁, keys₂, r.1, r.2, b, e₁.1, e₁.2, e₂.1, e₂.2⟩

/-- The real tail: the challenge key is one combiner query, and the post-challenge phase runs
against the simulator. -/
noncomputable def realTail (π : HybPre A.State PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) :
    ProbComp (HybRun PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) := do
  let r ← (roQuery (S := unifSpec) (K := K)
    ((π.keys₁ π.b).1, (π.keys₂ π.b).1, π.c₁s, π.c₂s, π.k₁s, π.k₂s)).run π.sim
  let z ← (simulateQ (simImpl (K := K)
      (realCfg kem₁ kem₂ p₁ p₂ π.keys₁ π.keys₂ (some (π.c₁s, π.c₂s)) false))
    (A.postChallenge π.st (π.c₁s, π.c₂s) r.1)).run r.2
  pure ⟨π.keys₁, π.keys₂, π.b, z.1, π.c₂s, π.k₂s, z.2⟩

/-- The fresh tail: the challenge key and the answers to `(β, (c₁, c₂*))` are fresh. -/
noncomputable def freshTail (π : HybPre A.State PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) :
    ProbComp (HybRun PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) := do
  let kStar ← ($ᵗ K : ProbComp K)
  let z ← (simulateQ (simImpl (K := K)
      (realCfg kem₁ kem₂ p₁ p₂ π.keys₁ π.keys₂ (some (π.c₁s, π.c₂s)) true))
    (A.postChallenge π.st (π.c₁s, π.c₂s) kStar)).run π.sim
  pure ⟨π.keys₁, π.keys₂, π.b, z.1, π.c₂s, π.k₂s, z.2⟩

/-- The real hybrid game in simulator form. -/
noncomputable def gameReal : ProbComp (HybRun PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) :=
  gamePre kem₁ kem₂ p₁ p₂ A >>= realTail kem₁ kem₂ p₁ p₂ A

/-- The game with fresh challenge answers. -/
noncomputable def gameFresh : ProbComp (HybRun PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K) :=
  gamePre kem₁ kem₂ p₁ p₂ A >>= freshTail kem₁ kem₂ p₁ p₂ A

end gamesVars

namespace HybRun

variable (r : HybRun PK₁ SK₁ PK₂ SK₂ C₁ C₂ K₁ K₂ K)

/-- The adversary guessed the hidden bit. -/
def win : Bool := r.b == r.b'

/-- The two slots have the same hybrid public key. -/
def keyEq : Prop := (r.keys₁ false).1 = (r.keys₁ true).1 ∧ (r.keys₂ false).1 = (r.keys₂ true).1

/-- A pre-challenge decapsulation query used the challenge's leg-2 ciphertext. -/
def preHit : Prop := r.c₂s ∈ r.sim.dpre

/-- Leg 2's decapsulation of its own challenge does not return the encapsulated key. -/
def decFail (d₂ : SK₂ → C₂ → K₂) : Prop := d₂ (r.keys₂ r.b).2 r.c₂s ≠ r.k₂s

/-- The adversary queried the combiner at the challenge's leg-2 pair. -/
def hitKey : Prop := (r.c₂s, r.k₂s) ∈ r.sim.dq

/-- The adversary queried the combiner at the leg-2 pair of the unintended key. -/
def hitOther (d₂ : SK₂ → C₂ → K₂) : Prop :=
  (r.c₂s, d₂ (r.keys₂ (!r.b)).2 r.c₂s) ∈ r.sim.dq

/-- The bad event of the fresh-answer hop. -/
def bad (d₂ : SK₂ → C₂ → K₂) : Prop :=
  r.keyEq ∨ r.preHit ∨ r.decFail d₂ ∨ r.hitKey ∨ r.hitOther d₂

end HybRun

end games
/-- A stateful handler that raises a counter by at most one per query to an index in `p` makes a
`p`-bounded computation raise it by at most the bound. -/
theorem len_le_of_isQueryBoundP {ι σ α : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (len : σ → ℕ) (p : ι → Prop) [DecidablePred p]
    (hstep : ∀ t s, ∀ z ∈ support ((impl t).run s), len z.2 ≤ len s + if p t then 1 else 0)
    {oa : OracleComp spec α} {n : ℕ} (hq : IsQueryBoundP oa p n) (s : σ) :
    ∀ z ∈ support ((simulateQ impl oa).run s), len z.2 ≤ len s + n := by
  induction oa using OracleComp.inductionOn generalizing s n with
  | pure x =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Nat.le_add_right _ _
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    obtain ⟨hpos, hrest⟩ := hq
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have h1 := hstep t s y hy
    have h2 := ih y.1 (hrest y.1) y.2 z hz
    split_ifs at h1 h2 with hp
    · rcases hpos with hnp | hn
      · exact absurd hp hnp
      · omega
    · omega

section transport

variable {ιS : Type} {S : OracleSpec ιS} [MonadLiftT ProbComp (OracleComp S)]
  [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [SampleableType K]

/-- Transporting the simulator along a handler `outer` of the outer oracles that is a no-op on
lifted `ProbComp` computations and agrees with the configuration on leg decapsulation gives the
simulator of the transported configuration. -/
theorem mapStateTBase_simImpl
    (outer : QueryImpl S ProbComp)
    (hlift : ∀ {α : Type} (pc : ProbComp α), simulateQ outer (liftM pc : OracleComp S α) = pc)
    (cfgS : SimCfg S PK₁ PK₂ C₁ C₂ K₁ K₂) (cfgP : SimCfg unifSpec PK₁ PK₂ C₁ C₂ K₁ K₂)
    (hpk : cfgS.pk = cfgP.pk) (hchall : cfgS.chall = cfgP.chall) (hfresh : cfgS.fresh = cfgP.fresh)
    (hdec₁ : ∀ β c, simulateQ outer (cfgS.dec₁ β c) = cfgP.dec₁ β c)
    (hdec₂ : ∀ β c₂, (cfgS.fresh = true → cfgS.chall.map Prod.snd ≠ some c₂) →
      simulateQ outer (cfgS.dec₂ β c₂) = cfgP.dec₂ β c₂) :
    outer.mapStateTBase (simImpl (K := K) (spec₂ := unifSpec) cfgS) =
      simImpl (K := K) (spec₂ := unifSpec) cfgP := by
  have hro : ∀ (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K),
      simulateQ outer ((roQuery (S := S) (K := K) x).run s) =
      (roQuery (S := unifSpec) (K := K) x).run s := by
    intro x s
    simp only [roQuery, StateT.run_mk, simulateQ_map, hlift]
    rfl
  have hdir : ∀ (x : CombIn PK₁ PK₂ C₁ C₂ K₁ K₂) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K),
      simulateQ outer ((directRO (S := S) (K := K) x).run s) =
      (directRO (S := unifSpec) (K := K) x).run s := by
    intro x s
    simp only [directRO, StateT.run_bind, StateT.run_modify, pure_bind, hro]
  have hdec : ∀ (β : Bool) (c : C₁ × C₂) (s : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K),
      simulateQ outer ((decapsQ cfgS β c).run s) = (decapsQ cfgP β c).run s := by
    intro β c s
    have hd2 : ¬(cfgP.fresh = true ∧ Option.map Prod.snd cfgP.chall = some c.2) →
        simulateQ outer (cfgS.dec₂ β c.2) = cfgP.dec₂ β c.2 := by
      intro hn
      apply hdec₂
      intro hf h
      exact hn ⟨by rw [← hfresh]; exact hf, by rw [← hchall]; exact h⟩
    have hchal : ∀ (i : Bool × C₁) (t : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K),
        simulateQ outer ((chalQuery (S := S) (K := K) i).run t) =
          (chalQuery (S := unifSpec) (K := K) i).run t := by
      intro i t
      unfold chalQuery
      cases hc : t.chal i with
      | some k => simp only [StateT.run_bind, StateT.run_get, pure_bind, hc, StateT.run_pure,
          simulateQ_pure]
      | none =>
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hc, StateT.run_lift,
          StateT.run_set, StateT.run_pure, simulateQ_bind, simulateQ_pure, hlift, bind_assoc]
        rfl
    simp only [decapsQ, hchall, hfresh, hpk]
    split_ifs with h1 h2 h3
    all_goals simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
      simulateQ_bind, simulateQ_pure, hdec₁, pure_bind, bind_assoc]
    · congr 1
      funext x
      rcases x with _ | k₁ <;>
        simp only [simulateQ_pure, StateT.run_pure, StateT.run_map, simulateQ_map, hchal]
    · rw [hd2 ‹¬(cfgP.fresh = true ∧ Option.map Prod.snd cfgP.chall = some c.2)›]
      congr 1
      funext x
      congr 1
      funext x₁
      rcases x with _ | k₁ <;> rcases x₁ with _ | k₂ <;>
        simp only [simulateQ_pure, StateT.run_pure, StateT.run_map, simulateQ_map, hro]
    · congr 1
      funext x
      rcases x with _ | k₁ <;>
        simp only [simulateQ_pure, StateT.run_pure, StateT.run_map, simulateQ_map, hchal]
    · rw [hd2 ‹¬(cfgP.fresh = true ∧ Option.map Prod.snd cfgP.chall = some c.2)›]
      congr 1
      funext x
      congr 1
      funext x₁
      rcases x with _ | k₁ <;> rcases x₁ with _ | k₂ <;>
        simp only [simulateQ_pure, StateT.run_pure, StateT.run_map, simulateQ_map, hro]
  ext t s
  rcases t with (n | x) | ⟨β, c⟩
  · show simulateQ outer ((StateT.lift (liftM (query (spec := unifSpec) n : ProbComp _))).run s) = _
    simp only [StateT.run_lift, simulateQ_bind, hlift, simulateQ_pure]
    rfl
  · exact hdir x s
  · exact hdec β c s

end transport

end KEM

end PqStealth
