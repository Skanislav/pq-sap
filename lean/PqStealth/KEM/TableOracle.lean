import PqStealth.KEM.KEMAnonymity.Oracle
import PqStealth.KEM.UnintendedKey
import PqStealth.KEM.UpstreamANO
import VCVio.CryptoFoundations.KeyEncapMech
import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import VCVio.OracleComp.SimSemantics.StateT.BundledSemantics

/-!
# Oracles in table form

A KEM over `OracleComp spec₂` uses an oracle whose answers are fixed by some hidden state. This
module describes such an oracle in *table form*: draw a table once, then answer every `spec₂`
query from it in `ProbComp`. Binding the table first turns the KEM into one plain `ProbComp` KEM
per table (`TableOracle.kemAt`), and an adversary against it into one plain adversary per table
(`TableOracle.anoAdvAt`, `TableOracle.ukgAdvAt`, `TableOracle.indAdvAt`).

A runtime *realizes* a table oracle (`TableOracle.Realizes`) when its output measure is the
average over the table of the per-table runs and its `ProbComp` lift is the monad lift. Under
such a runtime, each of the ANO-CCA, unintended-key, IND-CCA and correctness games has the output
measure of the per-table game averaged over the table. The averaging is of measures; no
advantage is averaged here.

Two instances are provided. `TableOracle.unit` is the standard-model instance: one trivial table
and plain `ProbComp` queries, realized by `ProbCompRuntime.probComp`.
`TableOracle.uniform hashSpec` draws a uniform full answer table for an oracle `hashSpec` with a
finite domain (`[Finite ι]`); it is a finite-domain random oracle, realized by the lazy
random-oracle runtime `ProbCompRuntime.rom hashSpec` (`TableOracle.uniform_realizes_rom`).
For `uniform`, `Realizes` is proved for `ProbCompRuntime.rom` only; no lemma here relates it to
`FujisakiOkamoto.singleRORuntime`.

## Main definitions

* `PqStealth.KEM.TableOracle`: an oracle for `spec₂` given by a table distribution and a per-table
  `ProbComp` handler
* `PqStealth.KEM.TableOracle.kemAt`: a KEM over `OracleComp spec₂` run against a fixed table
* `PqStealth.KEM.TableOracle.Realizes`: a runtime observes the table average of per-table runs
* `PqStealth.KEM.TableOracle.unit`: the standard-model instance with a trivial table
* `PqStealth.KEM.TableOracle.uniform`: a uniform full table, a finite-domain random oracle
* `PqStealth.KEM.TableOracle.anoAdvAt`, `PqStealth.KEM.TableOracle.ukgAdvAt`,
  `PqStealth.KEM.TableOracle.indAdvAt`: an adversary run against a fixed table
* `PqStealth.KEM.liftToOracle`: a `ProbComp` KEM read as a KEM over `OracleComp spec₂`

## Main statements

* `PqStealth.KEM.TableOracle.unit_realizes`: `ProbCompRuntime.probComp` realizes `unit`
* `PqStealth.KEM.TableOracle.uniform_realizes_rom`: `ProbCompRuntime.rom hashSpec` realizes
  `uniform hashSpec`
* `PqStealth.KEM.TableOracle.ANO_CCA_Game_evalDist`,
  `PqStealth.KEM.TableOracle.IND_CCA_Game_evalDist`, `PqStealth.KEM.TableOracle.UKG_Game_evalDist`,
  `PqStealth.KEM.TableOracle.correctnessExperiment_evalDist`: under a realizing runtime, each game
  has the output measure of the per-table game averaged over the table
* `PqStealth.KEM.TableOracle.kemAt_liftToOracle`: a lifted `ProbComp` KEM is the same KEM at every
  table
-/

open OracleComp OracleSpec MeasureTheory

namespace PqStealth

namespace KEM

/-- An oracle for `spec₂` in table form: a table is drawn once from `sample`, and every `spec₂`
query is then answered from it by the `ProbComp` handler `answer`. Lifted `ProbComp` computations
make no query whose answer depends on the table (`answer_liftM`). The uniform table over a finite
domain is a random oracle (`TableOracle.uniform`). -/
structure TableOracle {ι₂ : Type} (spec₂ : OracleSpec ι₂)
    [MonadLiftT ProbComp (OracleComp spec₂)] where
  /-- The type of tables. -/
  Table : Type
  /-- The distribution of the table, drawn once before the experiment. -/
  sample : ProbComp Table
  /-- The handler answering every `spec₂` query from a fixed table. -/
  answer : Table → QueryImpl spec₂ ProbComp
  /-- A lifted `ProbComp` computation runs unchanged against every table. -/
  answer_liftM : ∀ (g : Table) {α : Type} (pc : ProbComp α),
    simulateQ (answer g) (liftM pc : OracleComp spec₂ α) = pc

/-- A `ProbComp` KEM read as a KEM over `OracleComp spec₂`: each algorithm is lifted, so it makes
no query whose answer depends on a table. -/
def liftToOracle {ι₂ : Type} {spec₂ : OracleSpec ι₂} [MonadLiftT ProbComp (OracleComp spec₂)]
    {PK SK C K : Type} (kem : KEM PK SK C K) : KEMScheme (OracleComp spec₂) K PK SK C where
  keygen := liftM kem.keygen
  encaps pk := liftM (kem.encaps pk)
  decaps sk c := liftM (kem.decaps sk c)

namespace TableOracle

variable {ι₂ : Type} {spec₂ : OracleSpec ι₂} [MonadLiftT ProbComp (OracleComp spec₂)]
  {K PK SK C : Type}

/-! ## Per-table KEMs and realizing runtimes -/

/-- The KEM `kem` run against the fixed table `g`: each algorithm answers its `spec₂` queries
with `L.answer g`. -/
def kemAt (L : TableOracle spec₂) (kem : KEMScheme (OracleComp spec₂) K PK SK C)
    (g : L.Table) : KEM PK SK C K where
  keygen := simulateQ (L.answer g) kem.keygen
  encaps pk := simulateQ (L.answer g) (kem.encaps pk)
  decaps sk c := simulateQ (L.answer g) (kem.decaps sk c)

/-- The runtime `rt` realizes the table oracle `L`: the output measure of every computation is
that of drawing a table and running the computation against it, and `rt` lifts `ProbComp`
computations by the monad lift. -/
structure Realizes (L : TableOracle spec₂) (rt : ProbCompRuntime (OracleComp spec₂)) : Prop where
  /-- The output measure is the table average of the per-table runs. -/
  evalDist_eq : ∀ {α : Type} [MeasurableSpace α] (oa : OracleComp spec₂ α),
    rt.evalDist oa = 𝒟[L.sample >>= fun g => simulateQ (L.answer g) oa]
  /-- The runtime lifts `ProbComp` computations by the monad lift. -/
  liftProbComp_eq : ∀ {α : Type} (pc : ProbComp α),
    rt.liftProbComp pc = (liftM pc : OracleComp spec₂ α)

/-- `Realizes.liftProbComp_eq` stated through the underlying map of the lift, the form a game
shows once unfolded. -/
theorem Realizes.liftProbComp_toFun {L : TableOracle spec₂}
    {rt : ProbCompRuntime (OracleComp spec₂)} (hrt : L.Realizes rt) {α : Type}
    (pc : ProbComp α) : rt.liftProbComp.toFun α pc = (liftM pc : OracleComp spec₂ α) :=
  hrt.liftProbComp_eq pc

/-! ## The standard-model instance -/

/-- The standard-model instance: the table is trivial and `unifSpec` queries are plain `ProbComp`
sampling. -/
def unit : TableOracle unifSpec where
  Table := Unit
  sample := pure ()
  answer _ := HasQuery.toQueryImpl
  answer_liftM _ _ pc := QueryImpl.simulateQ_toQueryImpl pc

/-- The `ProbComp` runtime realizes the standard-model instance. -/
theorem unit_realizes : unit.Realizes ProbCompRuntime.probComp where
  evalDist_eq oa := by
    simp only [ProbCompRuntime.probComp_evalDist, unit, pure_bind,
      QueryImpl.simulateQ_toQueryImpl]
  liftProbComp_eq _ := rfl

/-- A `ProbComp` KEM run against the trivial table is the KEM itself. -/
theorem unit_kemAt (kem : KEM PK SK C K) : unit.kemAt kem () = kem := by
  cases kem
  simp only [kemAt, unit, QueryImpl.simulateQ_toQueryImpl]

/-! ## The uniform table: a finite-domain random oracle -/

/-- The uniform full answer table for an oracle `hashSpec` with a finite domain: a table
`g : (t : ι) → hashSpec.Range t` is drawn uniformly, `hashSpec` queries are answered by `g`, and
`unifSpec` queries are sampled as they come. This is a random oracle on the finite domain `ι`; it
is realized by the lazy random-oracle runtime `ProbCompRuntime.rom hashSpec`
(`uniform_realizes_rom`). -/
noncomputable def uniform {ι : Type} (hashSpec : OracleSpec ι) [DecidableEq ι] [Finite ι]
    [∀ t, SampleableType (hashSpec.Range t)] [SampleableType ((t : ι) → hashSpec.Range t)] :
    TableOracle (unifSpec + hashSpec) where
  Table := (t : ι) → hashSpec.Range t
  sample := $ᵗ ((t : ι) → hashSpec.Range t)
  answer g := unifFwdAnswerImpl (QueryImpl.ofFn g)
  answer_liftM g _ pc := simulateQ_unifFwdAnswerImpl_liftM (QueryImpl.ofFn g) pc

/-- The lazy random-oracle runtime from the empty cache realizes the uniform table: lazy sampling
has the output measure of an eagerly drawn uniform table. -/
theorem uniform_realizes_rom {ι : Type} (hashSpec : OracleSpec ι) [DecidableEq ι] [Finite ι]
    [∀ t, SampleableType (hashSpec.Range t)] [SampleableType ((t : ι) → hashSpec.Range t)] :
    (uniform hashSpec).Realizes (ProbCompRuntime.rom hashSpec) where
  evalDist_eq oa := by
    rw [ProbCompRuntime.rom_evalDist, evalDist_simulateQ_romImpl_run'_eq_completeTable]
    simp only [completeTable_empty, uniform]
  liftProbComp_eq _ := rfl

/-! ## Adversaries against a fixed table -/

/-- The handler that runs a computation over `spec₂ + D` against the fixed table `g`: `spec₂`
queries are answered by `L.answer g`, lifted, and `D` queries are passed through. -/
def liftImpl (L : TableOracle spec₂) (g : L.Table) {κ : Type} (D : OracleSpec κ) :
    QueryImpl (spec₂ + D) (OracleComp (unifSpec + D)) :=
  (L.answer g).liftTarget (OracleComp (unifSpec + D)) +
    (QueryImpl.id' D).liftTarget (OracleComp (unifSpec + D))

/-- A ciphertext-only ANO-CCA adversary run against the fixed table `g`: the same state, with
both phases simulated by `L.liftImpl g`. -/
def anoAdvAt (L : TableOracle spec₂) (g : L.Table) (B : ANO_CCA_Adversary spec₂ PK C K) :
    ANO_CCA_Adversary unifSpec PK C K where
  State := B.State
  preChallenge pk0 pk1 :=
    simulateQ (L.liftImpl g ((Bool × C) →ₒ Option K)) (B.preChallenge pk0 pk1)
  postChallenge st c := simulateQ (L.liftImpl g ((Bool × C) →ₒ Option K)) (B.postChallenge st c)

/-- An unintended-key adversary run against the fixed table `g`: the same state, with both phases
simulated by `L.liftImpl g`. -/
def ukgAdvAt (L : TableOracle spec₂) (g : L.Table) (D : UKG_Adversary spec₂ PK C K) :
    UKG_Adversary unifSpec PK C K where
  State := D.State
  pre pk0 pk1 := simulateQ (L.liftImpl g ((Bool × C) →ₒ Option K)) (D.pre pk0 pk1)
  guess st c := simulateQ (L.liftImpl g ((Bool × C) →ₒ Option K)) (D.guess st c)

/-- An IND-CCA adversary run against the fixed table `g`: the same state, with both phases
simulated by `L.liftImpl g`. -/
def indAdvAt [DecidableEq C] [SampleableType K] (L : TableOracle spec₂) (g : L.Table)
    {kem : KEMScheme (OracleComp spec₂) K PK SK C} (A : kem.IND_CCA_Adversary) :
    (L.kemAt kem g).IND_CCA_Adversary where
  State := A.State
  preChallenge pk := simulateQ (L.liftImpl g (C →ₒ Option K)) (A.preChallenge pk)
  postChallenge st c k := simulateQ (L.liftImpl g (C →ₒ Option K)) (A.postChallenge st c k)

/-! ## Commuting the table with a game handler -/

/-- Running a game handler that passes `spec₂` queries through and then the table `g` is running
the adversary against the table and then the per-table handler, provided the two handlers of the
extra oracle `D` agree after the table is applied. -/
theorem simulateQ_answer_simulateQ_add (L : TableOracle spec₂) (g : L.Table) {κ : Type}
    {D : OracleSpec κ} (implD : QueryImpl D (OracleComp spec₂)) (implD' : QueryImpl D ProbComp)
    (hD : ∀ t, simulateQ (L.answer g) (implD t) = implD' t) {α : Type}
    (oa : OracleComp (spec₂ + D) α) :
    simulateQ (L.answer g) (simulateQ (QueryImpl.id' spec₂ + implD) oa) =
      simulateQ (QueryImpl.id' unifSpec + implD') (simulateQ (L.liftImpl g D) oa) := by
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply
    (impl := (QueryImpl.id' unifSpec + implD') ∘ₛ L.liftImpl g D) ?_ oa,
    QueryImpl.simulateQ_compose]
  rintro (t | t)
  · simp only [QueryImpl.apply_compose, QueryImpl.add_apply_inl, QueryImpl.id'_apply,
      simulateQ_spec_query, liftImpl, QueryImpl.liftTarget_apply,
      QueryImpl.simulateQ_add_liftM_left, simulateQ_id']
  · simp only [QueryImpl.apply_compose, QueryImpl.add_apply_inr, hD, liftImpl,
      QueryImpl.liftTarget_apply, QueryImpl.simulateQ_add_liftM_right, QueryImpl.id'_apply,
      simulateQ_spec_query]

/-- The upstream pre-challenge ANO-CCA handler commutes with the table `g`. -/
theorem simulateQ_answer_ANO_CCA_preChallengeImpl (L : TableOracle spec₂) (g : L.Table)
    (kem : KEMScheme (OracleComp spec₂) K PK SK C) (sk0 sk1 : SK) {α : Type}
    (oa : OracleComp kem.ANO_CCA_oracleSpec α) :
    simulateQ (L.answer g) (simulateQ (kem.ANO_CCA_preChallengeImpl sk0 sk1) oa) =
      simulateQ ((L.kemAt kem g).ANO_CCA_preChallengeImpl sk0 sk1)
        (simulateQ (L.liftImpl g ((Bool × C) →ₒ Option K)) oa) := by
  refine L.simulateQ_answer_simulateQ_add g _ _ ?_ oa
  rintro ⟨b, c⟩
  cases b <;> rfl

/-- The upstream post-challenge ANO-CCA handler commutes with the table `g`. -/
theorem simulateQ_answer_ANO_CCA_postChallengeImpl [DecidableEq C] (L : TableOracle spec₂)
    (g : L.Table) (kem : KEMScheme (OracleComp spec₂) K PK SK C) (sk0 sk1 : SK) (cStar : C)
    {α : Type} (oa : OracleComp kem.ANO_CCA_oracleSpec α) :
    simulateQ (L.answer g) (simulateQ (kem.ANO_CCA_postChallengeImpl sk0 sk1 cStar) oa) =
      simulateQ ((L.kemAt kem g).ANO_CCA_postChallengeImpl sk0 sk1 cStar)
        (simulateQ (L.liftImpl g ((Bool × C) →ₒ Option K)) oa) := by
  refine L.simulateQ_answer_simulateQ_add g _ _ ?_ oa
  rintro ⟨b, c⟩
  dsimp only
  split_ifs <;> rfl

/-- The pre-challenge decapsulation handler of the unintended-key game commutes with the
table `g`. -/
theorem simulateQ_answer_anoPreChallengeImpl (L : TableOracle spec₂) (g : L.Table)
    (kem : KEMScheme (OracleComp spec₂) K PK SK C) (sk0 sk1 : SK) {α : Type}
    (oa : OracleComp (anonOracleSpec spec₂ C K) α) :
    simulateQ (L.answer g) (simulateQ (anoPreChallengeImpl kem sk0 sk1) oa) =
      simulateQ (anoPreChallengeImpl (L.kemAt kem g) sk0 sk1)
        (simulateQ (L.liftImpl g ((Bool × C) →ₒ Option K)) oa) := by
  refine L.simulateQ_answer_simulateQ_add g _ _ ?_ oa
  rintro ⟨b, c⟩
  cases b <;> rfl

/-- The post-challenge decapsulation handler of the unintended-key game commutes with the
table `g`. -/
theorem simulateQ_answer_anoPostChallengeImpl [DecidableEq C] (L : TableOracle spec₂)
    (g : L.Table) (kem : KEMScheme (OracleComp spec₂) K PK SK C) (sk0 sk1 : SK) (cStar : C)
    {α : Type} (oa : OracleComp (anonOracleSpec spec₂ C K) α) :
    simulateQ (L.answer g) (simulateQ (anoPostChallengeImpl kem sk0 sk1 cStar) oa) =
      simulateQ (anoPostChallengeImpl (L.kemAt kem g) sk0 sk1 cStar)
        (simulateQ (L.liftImpl g ((Bool × C) →ₒ Option K)) oa) := by
  refine L.simulateQ_answer_simulateQ_add g _ _ ?_ oa
  rintro ⟨b, c⟩
  dsimp only
  split_ifs <;> rfl

/-- The pre-challenge IND-CCA handler commutes with the table `g`. -/
theorem simulateQ_answer_IND_CCA_preChallengeImpl (L : TableOracle spec₂) (g : L.Table)
    (kem : KEMScheme (OracleComp spec₂) K PK SK C) (sk : SK) {α : Type}
    (oa : OracleComp kem.IND_CCA_oracleSpec α) :
    simulateQ (L.answer g) (simulateQ (kem.IND_CCA_preChallengeImpl sk) oa) =
      simulateQ ((L.kemAt kem g).IND_CCA_preChallengeImpl sk)
        (simulateQ (L.liftImpl g (C →ₒ Option K)) oa) :=
  L.simulateQ_answer_simulateQ_add g _ _ (fun _ => rfl) oa

/-- The post-challenge IND-CCA handler commutes with the table `g`. -/
theorem simulateQ_answer_IND_CCA_postChallengeImpl [DecidableEq C] (L : TableOracle spec₂)
    (g : L.Table) (kem : KEMScheme (OracleComp spec₂) K PK SK C) (sk : SK) (cStar : C)
    {α : Type} (oa : OracleComp kem.IND_CCA_oracleSpec α) :
    simulateQ (L.answer g) (simulateQ (kem.IND_CCA_postChallengeImpl sk cStar) oa) =
      simulateQ ((L.kemAt kem g).IND_CCA_postChallengeImpl sk cStar)
        (simulateQ (L.liftImpl g (C →ₒ Option K)) oa) := by
  refine L.simulateQ_answer_simulateQ_add g _ _ ?_ oa
  intro c
  dsimp only
  split_ifs <;> rfl

/-! ## Each game against a fixed table -/

/-- Against the fixed table `g`, the upstream ANO-CCA game of the key-ignoring embedding of `B`
is the per-table game of the per-table adversary. -/
theorem simulateQ_answer_ANO_CCA_Game [DecidableEq C] {L : TableOracle spec₂}
    {rt : ProbCompRuntime (OracleComp spec₂)} (hrt : L.Realizes rt)
    (kem : KEMScheme (OracleComp spec₂) K PK SK C) (B : ANO_CCA_Adversary spec₂ PK C K)
    (g : L.Table) :
    simulateQ (L.answer g) (kem.ANO_CCA_Game rt (B.toUpstream kem)) =
      KEMScheme.ANO_CCA_Game (kem := L.kemAt kem g) ProbCompRuntime.probComp
        ((L.anoAdvAt g B).toUpstream (L.kemAt kem g)) := by
  unfold KEMScheme.ANO_CCA_Game
  rw [simulateQ_bind]
  refine bind_congr fun p₀ => ?_
  obtain ⟨pk0, sk0⟩ := p₀
  dsimp only
  rw [simulateQ_bind]
  refine bind_congr fun p₁ => ?_
  obtain ⟨pk1, sk1⟩ := p₁
  dsimp only
  rw [simulateQ_bind, L.simulateQ_answer_ANO_CCA_preChallengeImpl]
  refine bind_congr fun st => ?_
  rw [simulateQ_bind, hrt.liftProbComp_toFun, L.answer_liftM]
  refine bind_congr fun b => ?_
  rw [simulateQ_bind]
  refine bind_congr fun p₂ => ?_
  obtain ⟨cStar, kStar⟩ := p₂
  dsimp only
  rw [simulateQ_bind, L.simulateQ_answer_ANO_CCA_postChallengeImpl]
  refine bind_congr fun b' => ?_
  rw [simulateQ_pure]

/-- Against the fixed table `g`, the IND-CCA game of `A` is the per-table game of the per-table
adversary. -/
theorem simulateQ_answer_IND_CCA_Game [DecidableEq C] [SampleableType K] {L : TableOracle spec₂}
    {rt : ProbCompRuntime (OracleComp spec₂)} (hrt : L.Realizes rt)
    {kem : KEMScheme (OracleComp spec₂) K PK SK C} (A : kem.IND_CCA_Adversary) (g : L.Table) :
    simulateQ (L.answer g) (KEMScheme.IND_CCA_Game rt A) =
      KEMScheme.IND_CCA_Game ProbCompRuntime.probComp (L.indAdvAt g A) := by
  unfold KEMScheme.IND_CCA_Game
  rw [simulateQ_bind]
  refine bind_congr fun p₀ => ?_
  obtain ⟨pk, sk⟩ := p₀
  dsimp only
  rw [simulateQ_bind, L.simulateQ_answer_IND_CCA_preChallengeImpl]
  refine bind_congr fun st => ?_
  rw [simulateQ_bind, hrt.liftProbComp_toFun, L.answer_liftM]
  refine bind_congr fun b => ?_
  rw [simulateQ_bind]
  refine bind_congr fun p₁ => ?_
  obtain ⟨cStar, kReal⟩ := p₁
  dsimp only
  rw [simulateQ_bind, hrt.liftProbComp_toFun, L.answer_liftM]
  refine bind_congr fun kRand => ?_
  rw [simulateQ_bind, L.simulateQ_answer_IND_CCA_postChallengeImpl]
  refine bind_congr fun b' => ?_
  rw [simulateQ_pure]

/-- Against the fixed table `g`, the unintended-key game of `D` is the per-table game of the
per-table adversary. -/
theorem simulateQ_answer_UKG_Game [DecidableEq C] [DecidableEq K] {L : TableOracle spec₂}
    {rt : ProbCompRuntime (OracleComp spec₂)} (hrt : L.Realizes rt)
    {kem : KEMScheme (OracleComp spec₂) K PK SK C} (q : ℕ) (D : UKG_Adversary spec₂ PK C K)
    (g : L.Table) :
    simulateQ (L.answer g) (UKG_Game kem rt q D) =
      UKG_Game (L.kemAt kem g) ProbCompRuntime.probComp q (L.ukgAdvAt g D) := by
  unfold UKG_Game
  rw [simulateQ_bind]
  refine bind_congr fun p₀ => ?_
  obtain ⟨pk0, sk0⟩ := p₀
  dsimp only
  rw [simulateQ_bind]
  refine bind_congr fun p₁ => ?_
  obtain ⟨pk1, sk1⟩ := p₁
  dsimp only
  rw [simulateQ_bind, L.simulateQ_answer_anoPreChallengeImpl]
  refine bind_congr fun st => ?_
  rw [simulateQ_bind, hrt.liftProbComp_toFun, L.answer_liftM]
  refine bind_congr fun b => ?_
  rw [simulateQ_bind]
  refine bind_congr fun p₂ => ?_
  obtain ⟨cStar, kStar⟩ := p₂
  dsimp only
  rw [simulateQ_bind, L.simulateQ_answer_anoPostChallengeImpl]
  refine bind_congr fun gs => ?_
  rw [simulateQ_bind]
  refine bind_congr fun other => ?_
  rw [simulateQ_pure]

/-- Against the fixed table `g`, the correctness experiment of `kem` is that of the per-table
KEM. -/
theorem simulateQ_answer_correctnessExperiment [DecidableEq K] (L : TableOracle spec₂)
    (kem : KEMScheme (OracleComp spec₂) K PK SK C) (g : L.Table) :
    simulateQ (L.answer g) kem.correctnessExperiment = (L.kemAt kem g).correctnessExperiment := by
  unfold KEMScheme.correctnessExperiment
  rw [simulateQ_bind]
  refine bind_congr fun p₀ => ?_
  obtain ⟨pk, sk⟩ := p₀
  dsimp only
  rw [simulateQ_bind]
  refine bind_congr fun p₁ => ?_
  obtain ⟨c, k⟩ := p₁
  dsimp only
  rw [simulateQ_bind]
  refine bind_congr fun k' => ?_
  rw [simulateQ_pure]

/-! ## Each game under a realizing runtime -/

/-- Under a runtime realizing `L`, the upstream ANO-CCA game of the key-ignoring embedding of `B`
has the output measure of the per-table game averaged over the table. -/
theorem ANO_CCA_Game_evalDist [DecidableEq C] {L : TableOracle spec₂}
    {rt : ProbCompRuntime (OracleComp spec₂)} (hrt : L.Realizes rt)
    (kem : KEMScheme (OracleComp spec₂) K PK SK C) (B : ANO_CCA_Adversary spec₂ PK C K) :
    rt.evalDist (kem.ANO_CCA_Game rt (B.toUpstream kem)) =
      𝒟[L.sample >>= fun g => KEMScheme.ANO_CCA_Game (kem := L.kemAt kem g)
        ProbCompRuntime.probComp
        ((L.anoAdvAt g B).toUpstream (L.kemAt kem g))] := by
  simp only [hrt.evalDist_eq, simulateQ_answer_ANO_CCA_Game hrt]

/-- Under a runtime realizing `L`, the IND-CCA game of `A` has the output measure of the
per-table game averaged over the table. -/
theorem IND_CCA_Game_evalDist [DecidableEq C] {L : TableOracle spec₂}
    {rt : ProbCompRuntime (OracleComp spec₂)} (hrt : L.Realizes rt) [SampleableType K]
    {kem : KEMScheme (OracleComp spec₂) K PK SK C} (A : kem.IND_CCA_Adversary) :
    rt.evalDist (KEMScheme.IND_CCA_Game rt A) =
      𝒟[L.sample >>= fun g =>
        KEMScheme.IND_CCA_Game ProbCompRuntime.probComp (L.indAdvAt g A)] := by
  simp only [hrt.evalDist_eq, simulateQ_answer_IND_CCA_Game hrt]

/-- Under a runtime realizing `L`, the unintended-key game of `D` has the output measure of the
per-table game averaged over the table. -/
theorem UKG_Game_evalDist [DecidableEq C] [DecidableEq K] {L : TableOracle spec₂}
    {rt : ProbCompRuntime (OracleComp spec₂)} (hrt : L.Realizes rt)
    {kem : KEMScheme (OracleComp spec₂) K PK SK C} (q : ℕ) (D : UKG_Adversary spec₂ PK C K) :
    rt.evalDist (UKG_Game kem rt q D) =
      𝒟[L.sample >>= fun g =>
        UKG_Game (L.kemAt kem g) ProbCompRuntime.probComp q (L.ukgAdvAt g D)] := by
  simp only [hrt.evalDist_eq, simulateQ_answer_UKG_Game hrt]

/-- Under a runtime realizing `L`, the correctness experiment of `kem` has the output measure of
the per-table experiment averaged over the table. -/
theorem correctnessExperiment_evalDist [DecidableEq K] {L : TableOracle spec₂}
    {rt : ProbCompRuntime (OracleComp spec₂)} (hrt : L.Realizes rt)
    (kem : KEMScheme (OracleComp spec₂) K PK SK C) :
    rt.evalDist kem.correctnessExperiment =
      𝒟[L.sample >>= fun g => (L.kemAt kem g).correctnessExperiment] := by
  simp only [hrt.evalDist_eq, simulateQ_answer_correctnessExperiment]

/-- A lifted `ProbComp` KEM is the same KEM at every table. -/
theorem kemAt_liftToOracle (L : TableOracle spec₂) (kem : KEM PK SK C K) (g : L.Table) :
    L.kemAt (liftToOracle kem) g = kem := by
  cases kem
  simp only [kemAt, liftToOracle, L.answer_liftM]

end TableOracle

end KEM

end PqStealth
