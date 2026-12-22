# CCA anonymity of the parallel hybrid: provisional milestone-2 statement

> **Provisional; outside CI.** Stage 1 is an identity for the real
> decapsulation handler, not a simulator-equivalence or anonymity theorem.
> This is not a security result or a shipped claim.

**Status: provisional statement, outside CI; only the handler-only script is proved.** The Lean
below is kept in this note, not in `lean/PqStealth/`. The proposed bound fixes what would have to be
proved; it does not establish that bound. Design background:
`cca-hybrid-anonymity.md`.

The concrete ML-KEM-768 references in this provisional statement describe the
legacy profile, not the active schemeId-3 ML-KEM-1024 target. This note proves
no CCA result for either profile.

## What it says

For an ERC-8441-shaped hybrid (classical leg 1, ML-KEM leg 2, combiner a lazily sampled random
oracle), against any **key-revealing** ANO-CCA adversary `A` (VCVio's `KeyEncapMech.ANO` notion):

```
ANO_CCA(hybrid, A) ≤ ANO_CCA(leg 2, B_A)                  -- ciphertext-only; the ERC's assumption
                   + 2 · IND_CCA(leg 2, C_A)             -- decapsulation substitution
                   + 2 · (qPre + qPost) / |K₂|           -- direct combiner-key hits
                   + 2 · UKG(leg 2, D_A, list length qPre + qPost)
                   + 4 · qDpre · γ
                   + 2 · δ₂                                -- correctness-failure event
                   + 2 · Pr[hybrid public keys collide]   -- separate collision event
```

The IND-CCA term is for the decapsulation substitution hop; it is not the direct
combiner-query hit term. Correctness failure (`δ₂`) and public-key collision are separate,
independently unresolved events; the displayed multipliers are proposed counts, not proved
constants.
`B_A`, `C_A`, `D_A` are named programs in the file below. The query counts are `A`'s own direct
combiner queries before (`qPre`) and after (`qPost`) the challenge, and its hybrid decapsulation
queries before it (`qDpre`).

## Provisional scope and open points

* **`UKG` is a new assumption**, not a consequence of leg-2 IND-CCA: "given both public keys, the
  challenge ciphertext and a decapsulation oracle (challenge masked), a bounded list of guesses
  does not contain the other key's decapsulation of the challenge ciphertext". For ML-KEM that value
  is the implicit-rejection output, a concrete function of the secret `z`. The heuristic
  `q / 2²⁵⁶` treats it as a random function of `z`; it is not proved.
* **`γ` (`CtSpread`)** must hold at every leg-2 oracle state. For ML-KEM it should be about `2⁻²⁵⁶`
  if encapsulation is injective in the message; not checked. This is a separate ciphertext-spread
  event, not the correctness-failure or key-collision event.
* **The constants are unproved.** In particular, the factors on correctness failure and key
  collision are suggested by the hop list, not derived. The `4` on `qDpre·γ` is likewise a
  proposed safe count, not a proved bound.
* **Equal public keys** are a distinct collision event. The claimed zero bias by symmetry still
  requires an explicit proof; the displayed collision term and its factor are not established.
* **Scope.** Upstream's `MLKEM.asKEMScheme` decapsulation is `some (decapsInternal …)`, so H1
  holds, but it skips the checked-interface key-hash test: the statement covers the semantic model,
  not byte-exact FIPS 203. `mlkem768KEM` is a `ProbComp` KEM, so using it as leg 2 needs a lift to
  `OracleComp (unifSpec + h₂)` (not written).
* **ML-KEM and the hypotheses (read from the pinned source).** H3 holds by construction:
  `keygenInternal` builds `dk` with `ekPKE := ek`, so `p₂ := (·.ekPKE)`. H4 is *not* a consequence
  of the semantic model: `c = encrypt ek m (G(m, H(ek))).2` is injective in `m` only if the
  primitives are (a `G`-collision-freeness fact), and then `γ = 2⁻²⁵⁶` since `m` is uniform on 256
  bits. It should be stated as an explicit injectivity hypothesis on the primitives. `UKG`
  concerns the other key's decapsulation of the challenge ciphertext.
* **Witness scope.** The toy witness at the end establishes H1–H4 and `CiphertextFreeRider`
  jointly; it does not witness H5 (`Leg2DeltaCorrect`). No claim of H5 or joint witness coverage
  for all hypotheses is made.
* **Combiner domain.** `Erc8441Concrete.hybridCombine` hashes the encoded
  preimage using deterministic SHA3-256. `HybridCombineLink` supplies
  restricted preimage injectivity; it does not prove a correspondence for
  unrestricted oracle queries or identify the hash with a random oracle.
* `indLiftProb` / `indLiftBase` are global instances in the draft; scope them before it moves to the build.

## Review findings (advisor, 2026-12-15)

**Provisional status:** the code below contains the candidate statement and Stage 1 handler result;
Stages 2–5 and the main theorem remain unproved. Constants on the correctness and collision terms
are not derived. The original findings follow.

The four changes were:

1. **False for an arbitrary stateful `impl₂`.** An FO-style leg 2 whose `decaps` queries `G(m', H ek)`,
   plus an `impl₂` with a "leak" oracle returning repeated inputs, lets `A` see a repeated
   `G(m*, H ek)` in the hybrid game (post-challenge decaps on `c₂*` under the encapsulating key)
   that no leg-2 game runs, so the left side is about 1. Fix: take `h₂ := []ₒ` (a `ProbComp`
   leg 2, which also matches `mlkem768KEM` and removes the `σ₂` state and the `∀ s` in `CtSpread`),
   or restrict `impl₂` to VCVio's lazy random oracle and prove skipped queries do not matter.
2. **Leg-2 decapsulation must be deterministic**, not only total: `∃ f, decaps = pure (some (f sk c))`,
   because `C_A` and `B_A`/`D_A` memoise their answers.
3. **A leg-2 correctness term `2·δ₂` is missing.** `C_A`'s real-key world equals the real game only
   up to decryption failure, where ML-KEM returns the implicit-rejection value.
4. **Equal hybrid public keys break the first hop**, not only the last: add `2·Pr[hybrid keys collide]`.

Corrections to the text below: the factor 2 comes from `boolBias = |2·Pr[win] − 1|`, not from "per
hidden bit"; and `2·qDpre·γ` is a proposed, unproved accounting (split the pre-challenge hit by key
slot). The first stage is only the real game as one stateful handler.

## The handler-only proof script (provisional; outside CI)

`simulateQ_hybridHandler_decaps` says that the real handler combines the two
actual decapsulation outputs in one lazy-combiner lookup, or returns `none`
if either leg rejects. The candidate IND simulation substitutes its challenge
key in the corresponding branch; Stage 1 does not identify that simulated
answer with the real one. Stages 2–5 (hops,
bad-event bounds, and assembly) remain unproved.

```lean
import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import PqStealth.Hybrid.HybridRO
import PqStealth.KEM.UpstreamANO
import PqStealth.Hybrid.HybridKEM.FreeRiderCondition
import VCVio.CryptoFoundations.KeyEncapMech
import VCVio.CryptoFoundations.KeyEncapMech.ANO
import VCVio.OracleComp.SimSemantics.StateT.BundledSemantics

open OracleComp OracleSpec

namespace PqStealth
namespace KEM
variable {PK₁ SK₁ C₁ K₁ PK₂ SK₂ C₂ K₂ K : Type} {ι₂ : Type} {h₂ : OracleSpec ι₂}

/-- the world the runtime needs: uniform + (leg-2 oracles + combiner) -/
abbrev HWorld (h₂ : OracleSpec ι₂) (PK₁ PK₂ C₁ C₂ K₁ K₂ K : Type) :=
  unifSpec + (h₂ + combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K)


/-- the hybrid over the right-associated world: one combiner query per use. -/
def parallelROIn
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEMScheme (OracleComp (unifSpec + h₂)) K₂ PK₂ SK₂ C₂)
    (publicOfSecret₁ : SK₁ → PK₁) (publicOfSecret₂ : SK₂ → PK₂) :
    KEMScheme (OracleComp (HWorld h₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K)) K
      (PK₁ × PK₂) (SK₁ × SK₂) (C₁ × C₂) :=
  parallelROOver (spec₂ := unifSpec + h₂)
    (fun x => (HWorld h₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K).query (Sum.inr (Sum.inr x)))
    kem₁ kem₂ publicOfSecret₁ publicOfSecret₂

section runtime
variable [SampleableType K] [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂]

/-- the lazily sampled combiner cache. -/
abbrev CombCache (PK₁ PK₂ C₁ C₂ K₁ K₂ K : Type) := (PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂) → Option K

/-- lazy random oracle for the combiner, in the product state. -/
noncomputable def lazyCombiner {σ₂ : Type} :
    QueryImpl (combinerSpec PK₁ PK₂ C₁ C₂ K₁ K₂ K)
      (StateT (σ₂ × CombCache PK₁ PK₂ C₁ C₂ K₁ K₂ K) ProbComp) :=
  fun x => StateT.mk fun st => match st.2 x with
    | some k => pure (k, st)
    | none => do
        let k ← ($ᵗ K : ProbComp K)
        pure (k, (st.1, Function.update st.2 x (some k)))

/-- leg-2 handler acting on the first state component. -/
noncomputable def leg2Impl {σ₂ : Type} (impl₂ : QueryImpl h₂ (StateT σ₂ ProbComp)) :
    QueryImpl h₂ (StateT (σ₂ × CombCache PK₁ PK₂ C₁ C₂ K₁ K₂ K) ProbComp) :=
  fun t => StateT.mk fun st => do
    let (u, s') ← (impl₂ t).run st.1
    pure (u, (s', st.2))

/-- the hybrid runtime -/
noncomputable def hybridRuntime {σ₂ : Type} (impl₂ : QueryImpl h₂ (StateT σ₂ ProbComp)) (s₂ : σ₂) :
    ProbCompRuntime (OracleComp (HWorld h₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K)) :=
  ProbCompRuntime.withStateOracle
    (QueryImpl.add (leg2Impl (K := K) impl₂) (lazyCombiner (K := K))) (s₂, fun _ => none)

end runtime


section statement
variable [SampleableType K] [DecidableEq PK₁] [DecidableEq PK₂] [DecidableEq C₁] [DecidableEq C₂]
  [DecidableEq K₁] [DecidableEq K₂] [SampleableType K₂] [MeasurableSpace C₂] {σ₂ : Type}

/-- The leg-2 game's runtime: the same stateful leg-2 oracle, without the combiner. -/
noncomputable def leg2Runtime (impl₂ : QueryImpl h₂ (StateT σ₂ ProbComp)) (s₂ : σ₂) :
    ProbCompRuntime (OracleComp (unifSpec + h₂)) :=
  ProbCompRuntime.withStateOracle impl₂ s₂

/-! ### Hypotheses (predicates, not `∀ adv ≤ ε`) -/

/-- H1, leg-2 totality (implicit rejection): decapsulation never returns `none`. -/
def Leg2Total (kem₂ : KEMScheme (OracleComp (unifSpec + h₂)) K₂ PK₂ SK₂ C₂) : Prop :=
  ∀ sk c, ∀ o ∈ support (kem₂.decaps sk c), o ≠ none

/-- H2, leg-1 decapsulation is a deterministic function of `(sk, c)`. -/
def Leg1Deterministic (kem₁ : KEM PK₁ SK₁ C₁ K₁) : Prop :=
  ∃ f : SK₁ → C₁ → Option K₁, ∀ sk c, kem₁.decaps sk c = pure (f sk c)


/-- H3, public-key consistency: the public key a secret key reconstructs is the one `keygen`
produced it with. Real decapsulation hashes `publicOfSecret sk`, encapsulation hashes `pk`, and
the simulation uses `pk` throughout, so without this `A` can tell the two apart. -/
def PKConsistent₁ (kem₁ : KEM PK₁ SK₁ C₁ K₁) (p₁ : SK₁ → PK₁) : Prop :=
  ∀ pk sk, (pk, sk) ∈ support kem₁.keygen → p₁ sk = pk

def PKConsistent₂ (kem₂ : KEMScheme (OracleComp (unifSpec + h₂)) K₂ PK₂ SK₂ C₂) (p₂ : SK₂ → PK₂) :
    Prop :=
  ∀ pk sk, (pk, sk) ∈ support kem₂.keygen → p₂ sk = pk

/-- H4, ciphertext spread of leg 2: no single ciphertext has probability above `γ` under
encapsulation to a key `keygen` produced. This is the term that pays for `A` guessing the
challenge ciphertext in a pre-challenge decapsulation query (where the real game would answer with
the challenge key itself). -/
def CtSpread (runtime : ProbCompRuntime (OracleComp (unifSpec + h₂)))
    (kem₂ : KEMScheme (OracleComp (unifSpec + h₂)) K₂ PK₂ SK₂ C₂) (γ : ENNReal) : Prop :=
  ∀ pk sk, (pk, sk) ∈ support kem₂.keygen → ∀ c : C₂,
    (runtime.evalDist (Prod.fst <$> kem₂.encaps pk)) {c} ≤ γ

/-- H1', leg-2 decapsulation is a deterministic function of `(sk, c)`. The simulations replay
leg-2 decapsulation, so a randomised one would make the real and simulated answers differ. -/
def Leg2Deterministic (kem₂ : KEMScheme (OracleComp (unifSpec + h₂)) K₂ PK₂ SK₂ C₂) : Prop :=
  ∃ f : SK₂ → C₂ → Option K₂, ∀ sk c, kem₂.decaps sk c = pure (f sk c)

/-- Leg-2 correctness error: with a freshly generated key pair, honest encapsulation followed by
decapsulation fails to return the encapsulated key with probability at most `δ`. (ML-KEM is not
perfectly correct.) The hybrid game answers a decapsulation on the challenge's leg-2 ciphertext
by the encapsulated key; the real decapsulation can differ from it exactly on this event. -/
noncomputable def Leg2DeltaCorrect (runtime : ProbCompRuntime (OracleComp (unifSpec + h₂)))
    (kem₂ : KEMScheme (OracleComp (unifSpec + h₂)) K₂ PK₂ SK₂ C₂) (δ : ENNReal) : Prop :=
  runtime.evalDist (do
    let (pk, sk) ← kem₂.keygen
    let (c, k) ← kem₂.encaps pk
    let o ← kem₂.decaps sk c
    pure (decide (o ≠ some k)) : OracleComp (unifSpec + h₂) Bool) {true} ≤ δ

/-- Probability that two independent hybrid key generations produce the same pair of public
keys. If they collide, the two recipients' combiner tables coincide and the simulations (which
treat the two slots separately) no longer match the real game. -/
noncomputable def keyCollisionProb (runtime : ProbCompRuntime (OracleComp (unifSpec + h₂)))
    (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEMScheme (OracleComp (unifSpec + h₂)) K₂ PK₂ SK₂ C₂) :
    ENNReal :=
  runtime.evalDist (do
    let k0 ← (liftM kem₁.keygen : OracleComp (unifSpec + h₂) _)
    let k1 ← (liftM kem₁.keygen : OracleComp (unifSpec + h₂) _)
    let o0 ← kem₂.keygen
    let o1 ← kem₂.keygen
    pure (decide (k0.1 = k1.1 ∧ o0.1 = o1.1)) : OracleComp (unifSpec + h₂) Bool) {true}

/-! ### The unintended-key guessing game (the `badOther` term) -/

/-- Adversary for the unintended-key game. Like an ANO-CCA adversary it has a decapsulation
oracle for both keys (the challenge ciphertext is masked after the challenge), but instead of a
bit it outputs a list of guesses for what the *other* secret key decapsulates the challenge
ciphertext to. -/
structure UKG_Adversary (kem : KEMScheme (OracleComp (unifSpec + h₂)) K₂ PK₂ SK₂ C₂) where
  State : Type
  pre : PK₂ → PK₂ → OracleComp (anonOracleSpec (unifSpec + h₂) C₂ K₂) State
  guess : State → C₂ → OracleComp (anonOracleSpec (unifSpec + h₂) C₂ K₂) (List K₂)

/-- The hidden bit picks which key encapsulates; the adversary wins if its list has at most `q`
entries and contains the *other* key's decapsulation of the challenge ciphertext. The length cap
is what keeps the game non-trivial: without it the list could be all of `K₂`. For ML-KEM that
decapsulation is the implicit-rejection value `J(z, c)` of the other key's secret `z`. -/
noncomputable def UKG_Game (kem : KEMScheme (OracleComp (unifSpec + h₂)) K₂ PK₂ SK₂ C₂)
    (runtime : ProbCompRuntime (OracleComp (unifSpec + h₂))) (q : ℕ) (adv : UKG_Adversary kem) :
    OracleComp (unifSpec + h₂) Bool := do
  let (pk0, sk0) ← kem.keygen
  let (pk1, sk1) ← kem.keygen
  let st ← simulateQ (anoPreChallengeImpl kem sk0 sk1) (adv.pre pk0 pk1)
  let b ← runtime.liftProbComp ($ᵗ Bool)
  let (cStar, _) ← kem.encaps (if b then pk1 else pk0)
  let gs ← simulateQ (anoPostChallengeImpl kem sk0 sk1 cStar) (adv.guess st cStar)
  let other ← kem.decaps (if b then sk0 else sk1) cStar
  return decide (gs.length ≤ q ∧ ∃ k ∈ gs, other = some k)

noncomputable def UKG_Advantage (kem : KEMScheme (OracleComp (unifSpec + h₂)) K₂ PK₂ SK₂ C₂)
    (runtime : ProbCompRuntime (OracleComp (unifSpec + h₂))) (q : ℕ) (adv : UKG_Adversary kem) :
    ENNReal :=
  (runtime.evalDist (UKG_Game kem runtime q adv)) {true}

/-! ### The simulated hybrid environment shared by the three reductions -/

/-- The interface the hybrid adversary `A` sees: the hybrid world plus the hybrid decapsulation
oracle. -/
abbrev HybridOracle (h₂ : OracleSpec ι₂) (PK₁ PK₂ C₁ C₂ K₁ K₂ K : Type) :=
  HWorld h₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K + ((Bool × (C₁ × C₂)) →ₒ Option K)

/-- State of the simulated environment: the lazily sampled combiner table, the answers given to
decapsulation queries on the challenge's leg-2 ciphertext, and every *direct* combiner query `A`
has made, as its `(c₂, k₂)` fields. -/
structure SimState (PK₁ PK₂ C₁ C₂ K₁ K₂ K : Type) where
  comb : CombCache PK₁ PK₂ C₁ C₂ K₁ K₂ K
  chal : Bool × C₁ → Option K
  dq : List (C₂ × K₂)

/-- What a reduction supplies to simulate `A`'s world: both leg-1 public keys and leg-2 public
keys, the leg decapsulations it can compute, the challenge ciphertext once there is one, and
whether decapsulation queries on the challenge's leg-2 ciphertext are answered with fresh
random values (`fresh`) or through `dec₂`. -/
structure SimCfg {ιS : Type} (S : OracleSpec ιS) (PK₁ PK₂ C₁ C₂ K₁ K₂ : Type) where
  pk₁ : Bool → PK₁
  pk₂ : Bool → PK₂
  dec₁ : Bool → C₁ → OracleComp S (Option K₁)
  dec₂ : Bool → C₂ → OracleComp S (Option K₂)
  cStar : Option (C₁ × C₂)
  fresh : Bool

section sim
variable {ιS : Type} {S : OracleSpec ιS}
  [MonadLiftT ProbComp (OracleComp S)] [MonadLiftT (OracleComp (unifSpec + h₂)) (OracleComp S)]

/-- Lazily sampled combiner, in the simulated state. -/
noncomputable def roQuery (x : PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂) :
    StateT (SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) (OracleComp S) K := do
  let st ← get
  match st.comb x with
  | some k => pure k
  | none =>
    let k ← (liftM ($ᵗ K : ProbComp K) : OracleComp S K)
    set { st with comb := Function.update st.comb x (some k) }
    pure k

/-- A direct combiner query by `A`: recorded, then answered by the table. -/
noncomputable def directRO (x : PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂) :
    StateT (SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) (OracleComp S) K := do
  modify fun st => { st with dq := (x.2.2.2.1, x.2.2.2.2.2) :: st.dq }
  roQuery x

/-- The hybrid decapsulation oracle, simulated. -/
noncomputable def decapsQ (cfg : SimCfg S PK₁ PK₂ C₁ C₂ K₁ K₂) (β : Bool) (c : C₁ × C₂) :
    StateT (SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) (OracleComp S) (Option K) := do
  if cfg.cStar = some c then pure none
  else if cfg.fresh = true ∧ (cfg.cStar.map Prod.snd) = some c.2 then
    -- leg 1 first: the real game answers `none` whenever leg-1 decapsulation rejects
    let k₁? ← StateT.lift (cfg.dec₁ β c.1)
    match k₁? with
    | none => pure none
    | some _ =>
      let st ← get
      match st.chal (β, c.1) with
      | some k => pure (some k)
      | none =>
        let k ← (liftM ($ᵗ K : ProbComp K) : OracleComp S K)
        set { st with chal := Function.update st.chal (β, c.1) (some k) }
        pure (some k)
  else
    let k₁? ← StateT.lift (cfg.dec₁ β c.1)
    let k₂? ← StateT.lift (cfg.dec₂ β c.2)
    match k₁?, k₂? with
    | some k₁, some k₂ => some <$> roQuery (cfg.pk₁ β, cfg.pk₂ β, c.1, c.2, k₁, k₂)
    | _, _ => pure none

/-- The full simulated interface of `A`. -/
noncomputable def simImpl (cfg : SimCfg S PK₁ PK₂ C₁ C₂ K₁ K₂) :
    QueryImpl (HybridOracle h₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K)
      (StateT (SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) (OracleComp S)) :=
  QueryImpl.add
    (QueryImpl.add
      (fun t => StateT.lift (liftM (query (spec := unifSpec) t : ProbComp _)))
      (QueryImpl.add
        (fun t => StateT.lift
          (liftM (query (spec := unifSpec + h₂) (Sum.inr t) : OracleComp (unifSpec + h₂) _)))
        (fun x => directRO x)))
    (fun βc => decapsQ cfg βc.1 βc.2)

end sim


/-! ### Faithfulness table (provisional; decapsulation substitutions and direct-query events are distinct)

`b` is the hidden bit; `c* = (c₁*, c₂*)`; `k₂*` is the leg-2 key encapsulated with `c₂*`;
`k_o` is the *other* key's leg-2 decapsulation of `c₂*`. "pt(x)" is the combiner table entry at
`(pk¹_β, pk²_β, c₁, c₂, k₁, x)`. `fresh` = a table-independent uniform value, memoised on `(β, c₁)`.

| phase | query `(β, (c₁, c₂))` | real game | `B_A`, `D_A` | `C_A` | covered by |
|---|---|---|---|---|---|
| pre | any | `pt(k₂)` | same (own table, own leg-1 keys, oracle leg 2) | same, slot `b` via IND-CCA oracle, slot `¬b` via own key | exact |
| pre | any with `c₂ = c₂*` (a guess of `c₂*`) | `pt(k₂*)` or `pt(k_o)`, and the challenge key when `c = c*` | `pt(k₂)` of the simulated key | as `B_A` | separate pre-hit event, bounded using H4 |
| post | `c = c*` | `none` | `none` | `none` | exact |
| post | `c₁ rejected` (leg 1 `none`) | `none` | `none` (leg 1 runs first) | `none` | exact (H2) |
| post | `c₂ = c₂*`, `c₁ ≠ c₁*`, `β = b` | `pt(k₂*)` | `fresh(β, c₁)` | `pt(k)`, `k` the challenge key | decapsulation substitution: IND-CCA hop; direct combiner hit is separate |
| post | `c₂ = c₂*`, `c₁ ≠ c₁*`, `β ≠ b` | `pt(k_o)` | `fresh(β, c₁)` | `pt(k_o)` (own key) | decapsulation substitution: UKG hop; direct combiner hit is separate |
| post | `c₂ ≠ c₂*` | `pt(k₂)` | same | same | exact |
| post | combiner, direct | `pt(x)` | same, recorded | same, recorded | exact |
| post | challenge key `K*` | `pt(c*, k₁*, k₂*)` | `fresh` uniform | `pt(c*, k₁*, k)` | decapsulation substitution uses IND-CCA hop; direct query hit is separate |
| pre/post | the two public keys are equal | tables coincide | tables differ | | separate public-key collision event; bound and constant remain unproved |

The decapsulation-substitution hops and direct-query events are distinct: IND-CCA and UKG concern
substitutions in simulated decapsulation answers, while `(qPre+qPost)/|K₂|` concerns `A`'s direct
combiner queries. Correctness failure and public-key collision are also separate bad events;
neither displayed multiplier is proved.

Hop list (informal accounting; it does not establish the constants):

* `G0` the real game. `G½`: the `b`-side `c₂*` answers and `K*` replaced by fresh values. `G1`: the
  `¬b`-side `c₂*` answers replaced too. `G1` is `B_A`'s world.
* `G0 → G½` uses `C_A` for decapsulation substitution and separately accounts for the direct-query
  and pre-hit events.
* `G½ → G1` uses `D_A` (`UKG`) for decapsulation substitution and separately accounts for pre-hits.
* `bias(G1) = ANO(B_A)`, by `CiphertextFreeRider`.
* Summing the two hops over `b ∈ {0,1}` motivates displayed factors, but does not derive them.

Assumptions the rows use: H1 (`Leg2Total`: a masked `c₂*` still decapsulates to `some`),
H2 (leg-1 decapsulation is a function), H3 (`p sk = pk`, both legs), H4 (`CtSpread`),
`CiphertextFreeRider` (the marginal of `c₁*` is key-independent, so `B_A`/`D_A` may sample it under
leg-1 key 0). -/

/-! ### The three named reductions -/

variable (kem₁ : KEM PK₁ SK₁ C₁ K₁) (kem₂ : KEMScheme (OracleComp (unifSpec + h₂)) K₂ PK₂ SK₂ C₂)
  (p₁ : SK₁ → PK₁) (p₂ : SK₂ → PK₂)

/-- Hybrid adversary type: upstream's key-revealing ANO-CCA adversary against the hybrid. -/
abbrev HybridAdv := (parallelROIn (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Adversary

/-- The reductions' common state after the pre-challenge phase. -/
structure RedState (A : HybridAdv (K := K) kem₁ kem₂ p₁ p₂) where
  aSt : A.State
  sim : SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K
  keys₁ : Bool → PK₁ × SK₁
  keys₂ : Bool → PK₂

/-! Both phases of `B_A` and `D_A`: leg-1 keys are the reduction's own, leg-2 decapsulation goes
to the leg-2 oracle, and the challenge is `(c₁*, c₂*)` with `c₁*` sampled under the first leg-1
key (its marginal does not depend on the key: `CiphertextFreeRider`) and a fresh random key. -/
section ano
variable [MonadLiftT ProbComp (OracleComp (anonOracleSpec (unifSpec + h₂) C₂ K₂))]
  [MonadLiftT (OracleComp (unifSpec + h₂)) (OracleComp (anonOracleSpec (unifSpec + h₂) C₂ K₂))]

/-- the reduction's simulation config in the leg-2 anonymity world -/
noncomputable def anoCfg (keys₁ : Bool → PK₁ × SK₁) (pk₂ : Bool → PK₂)
    (cStar : Option (C₁ × C₂)) (fresh : Bool) :
    SimCfg (anonOracleSpec (unifSpec + h₂) C₂ K₂) PK₁ PK₂ C₁ C₂ K₁ K₂ where
  pk₁ β := (keys₁ β).1
  pk₂ := pk₂
  dec₁ β c := liftM (kem₁.decaps (keys₁ β).2 c)
  dec₂ β c := query (spec := anonOracleSpec (unifSpec + h₂) C₂ K₂) (Sum.inr (β, c))
  cStar := cStar
  fresh := fresh

noncomputable def anoPre (A : HybridAdv (K := K) kem₁ kem₂ p₁ p₂) (pk0 pk1 : PK₂) :
    OracleComp (anonOracleSpec (unifSpec + h₂) C₂ K₂) (RedState (K := K) kem₁ kem₂ p₁ p₂ A) := do
  let k0 ← (liftM kem₁.keygen : OracleComp (anonOracleSpec (unifSpec + h₂) C₂ K₂) _)
  let k1 ← (liftM kem₁.keygen : OracleComp (anonOracleSpec (unifSpec + h₂) C₂ K₂) _)
  let keys₁ : Bool → PK₁ × SK₁ := fun β => if β then k1 else k0
  let pk₂ : Bool → PK₂ := fun β => if β then pk1 else pk0
  let r ← (simulateQ (simImpl (K := K) (anoCfg kem₁ keys₁ pk₂ none false))
    (A.preChallenge (k0.1, pk0) (k1.1, pk1))).run ⟨fun _ => none, fun _ => none, []⟩
  pure ⟨r.1, r.2, keys₁, pk₂⟩

noncomputable def anoPost (A : HybridAdv (K := K) kem₁ kem₂ p₁ p₂)
    (s : RedState (K := K) kem₁ kem₂ p₁ p₂ A) (c₂ : C₂) :
    OracleComp (anonOracleSpec (unifSpec + h₂) C₂ K₂) (Bool × SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) := do
  let ck ← (liftM (kem₁.encaps (s.keys₁ false).1) :
    OracleComp (anonOracleSpec (unifSpec + h₂) C₂ K₂) _)
  let kStar ← (liftM ($ᵗ K : ProbComp K) : OracleComp (anonOracleSpec (unifSpec + h₂) C₂ K₂) _)
  (simulateQ (simImpl (K := K) (anoCfg kem₁ s.keys₁ s.keys₂ (some (ck.1, c₂)) true))
    (A.postChallenge s.aSt (ck.1, c₂) kStar)).run s.sim

/-- `B_A` is a **ciphertext-only** local ANO-CCA adversary for leg 2: it hands `A` a fresh
random challenge key and never uses the real `k₂*`. So the leg-2 assumption on the right-hand
side is the ERC's (ciphertext-only) one, even though `A` may be key-revealing. It is embedded
upstream by `ANO_CCA_Adversary.toUpstream`.

It generates its own leg-1 keys and runs `A` over a lazy combiner table it keeps itself,
answering hybrid decapsulation queries with leg 1 locally and leg 2 through its own decapsulation
oracle (needs H1), and queries on `(·, (c₁', c₂*))` with fresh samples. -/
noncomputable def reductionB (A : HybridAdv (K := K) kem₁ kem₂ p₁ p₂) :
    ANO_CCA_Adversary (unifSpec + h₂) PK₂ C₂ K₂ where
  State := RedState (K := K) kem₁ kem₂ p₁ p₂ A
  preChallenge := anoPre (K := K) kem₁ kem₂ p₁ p₂ A
  postChallenge s c₂ := (·.1) <$> anoPost (K := K) kem₁ kem₂ p₁ p₂ A s c₂

/-- `D_A`: the same simulation as `B_A`, outputting every `k₂` that `A` fed the combiner together
with the challenge's leg-2 ciphertext. -/
noncomputable def reductionD (A : HybridAdv (K := K) kem₁ kem₂ p₁ p₂) : UKG_Adversary kem₂ where
  State := RedState (K := K) kem₁ kem₂ p₁ p₂ A
  pre := anoPre (K := K) kem₁ kem₂ p₁ p₂ A
  guess s c₂ := (fun r => (r.2.dq.filter (fun x => x.1 = c₂)).map Prod.snd) <$>
    anoPost (K := K) kem₁ kem₂ p₁ p₂ A s c₂

end ano

/-- Leg-2 IND-CCA adversary state. -/
structure CState (A : HybridAdv (K := K) kem₁ kem₂ p₁ p₂) extends RedState (K := K) kem₁ kem₂ p₁ p₂ A where
  b : Bool
  sk₂ : SK₂

section ind
instance indLiftProb : MonadLiftT ProbComp (OracleComp kem₂.IND_CCA_oracleSpec) :=
  inferInstanceAs (MonadLiftT ProbComp (OracleComp ((unifSpec + h₂) + (C₂ →ₒ Option K₂))))

instance indLiftBase : MonadLiftT (OracleComp (unifSpec + h₂)) (OracleComp kem₂.IND_CCA_oracleSpec) :=
  inferInstanceAs
    (MonadLiftT (OracleComp (unifSpec + h₂)) (OracleComp ((unifSpec + h₂) + (C₂ →ₒ Option K₂))))

noncomputable def indCfg (keys₁ : Bool → PK₁ × SK₁) (pk₂ : Bool → PK₂) (b : Bool) (sk₂ : SK₂)
    (override : Option (C₂ × K₂)) (cStar : Option (C₁ × C₂)) :
    SimCfg kem₂.IND_CCA_oracleSpec PK₁ PK₂ C₁ C₂ K₁ K₂ where
  pk₁ β := (keys₁ β).1
  pk₂ := pk₂
  dec₁ β c := liftM (kem₁.decaps (keys₁ β).2 c)
  dec₂ β c :=
    if β = b then
      (match override with
       | some (c', k) => if c = c' then pure (some k) else query (spec := kem₂.IND_CCA_oracleSpec) (Sum.inr c)
       | none => query (spec := kem₂.IND_CCA_oracleSpec) (Sum.inr c))
    else liftM (kem₂.decaps sk₂ c)
  cStar := cStar
  fresh := false

/-- `C_A`: an IND-CCA adversary for leg 2. It places its challenge key at a random slot `b`,
generates the other slot's leg-2 key pair and both leg-1 key pairs itself, and simulates the
hybrid game exactly, using its challenge key as `k₂*`. It outputs whether `A` queried the
combiner directly on the challenge's leg-2 ciphertext paired with that key. -/
noncomputable def reductionC (A : HybridAdv (K := K) kem₁ kem₂ p₁ p₂) : kem₂.IND_CCA_Adversary where
  State := CState (K := K) kem₁ kem₂ p₁ p₂ A
  preChallenge pk := do
    let b ← (liftM ($ᵗ Bool : ProbComp Bool) : OracleComp kem₂.IND_CCA_oracleSpec _)
    let k0 ← (liftM kem₁.keygen : OracleComp kem₂.IND_CCA_oracleSpec _)
    let k1 ← (liftM kem₁.keygen : OracleComp kem₂.IND_CCA_oracleSpec _)
    let o ← (liftM kem₂.keygen : OracleComp kem₂.IND_CCA_oracleSpec _)
    let keys₁ : Bool → PK₁ × SK₁ := fun β => if β then k1 else k0
    let pk₂ : Bool → PK₂ := fun β => if β = b then pk else o.1
    let r ← (simulateQ (simImpl (K := K) (indCfg kem₁ kem₂ keys₁ pk₂ b o.2 none none))
      (A.preChallenge (k0.1, pk₂ false) (k1.1, pk₂ true))).run ⟨fun _ => none, fun _ => none, []⟩
    pure ⟨⟨r.1, r.2, keys₁, pk₂⟩, b, o.2⟩
  postChallenge s c₂ k := do
    let ck ← (liftM (kem₁.encaps (s.keys₁ s.b).1) : OracleComp kem₂.IND_CCA_oracleSpec _)
    let cfg := indCfg kem₁ kem₂ s.keys₁ s.keys₂ s.b s.sk₂ (some (c₂, k)) (some (ck.1, c₂))
    let r ← (do
      let kStar ← roQuery (K := K) ((s.keys₁ s.b).1, s.keys₂ s.b, ck.1, c₂, ck.2, k)
      simulateQ (simImpl (K := K) cfg) (A.postChallenge s.aSt (ck.1, c₂) kStar) :
        StateT (SimState PK₁ PK₂ C₁ C₂ K₁ K₂ K) (OracleComp kem₂.IND_CCA_oracleSpec) Bool).run s.sim
    pure (decide (k ∈ (r.2.dq.filter (fun x => x.1 = c₂)).map Prod.snd))

end ind

/-- `A` makes at most `qPre` direct combiner queries before the challenge and `qPost` after it,
and at most `qDpre` hybrid decapsulation queries before it, whatever it is shown. Queries the
hybrid decapsulation oracle makes internally are *not* `A`'s combiner queries and are not counted. -/
def MakesAtMostCombinerQueries (A : HybridAdv (K := K) kem₁ kem₂ p₁ p₂) (qPre qPost qDpre : ℕ) :
    Prop :=
  (∀ pk0 pk1, OracleComp.IsQueryBoundP (A.preChallenge pk0 pk1)
      (fun i => i matches .inl (.inr (.inr _))) qPre) ∧
  (∀ pk0 pk1, OracleComp.IsQueryBoundP (A.preChallenge pk0 pk1)
      (fun i => i matches .inr _) qDpre) ∧
  (∀ st c k, OracleComp.IsQueryBoundP (A.postChallenge st c k)
      (fun i => i matches .inl (.inr (.inr _))) qPost)

/- **Provisional milestone-2 target; outside CI. Stage 1 only is proved.** The main theorem and
the proposed inequality below are not proved.

`A` is a key-revealing ANO-CCA adversary against the ERC-8441 shape of hybrid, with the combiner a
lazily sampled random oracle. **Leg 2 is a `ProbComp` KEM** (`h₂ := []ₒ`): a leg 2 with its own
stateful oracle makes the statement false (the oracle can leak the challenge key), and
`mlkem768KEM` is a `ProbComp` KEM. The candidate bound separates:
* the leg-2 ANO-CCA advantage of the ciphertext-only `B_A`;
* `2 ×` the leg-2 IND-CCA advantage of `C_A` for decapsulation substitution;
* `2 × (qPre+qPost)/|K₂|` for direct combiner-query hits with the challenge key;
* `2 ×` the advantage of `D_A` in the unintended-key game at list length `qPre+qPost`;
* `4 · qDpre · γ` for pre-challenge hits on the challenge's leg-2 ciphertext;
* `2 · δ₂` for the distinct correctness-failure event;
* `2 ·` the probability that the two hybrid public keys coincide, a distinct collision event.

The multipliers shown for the pre-hit, correctness, and collision terms are candidate counts from
informal hop accounting, not proved constants. H5 (`Leg2DeltaCorrect`) is an unproved hypothesis
and is not witnessed by the toy example below. The `UKG` term is a new assumption about leg 2, not
a consequence of its IND-CCA security. -/
theorem anoCCA_hybrid_le
    (impl₂ : QueryImpl ([]ₒ : OracleSpec PEmpty) (StateT σ₂ ProbComp)) (s₂ : σ₂)
    (kem₂ : KEMScheme (OracleComp (unifSpec + ([]ₒ : OracleSpec PEmpty))) K₂ PK₂ SK₂ C₂)
    (A : HybridAdv (K := K) kem₁ kem₂ p₁ p₂) (qPre qPost qDpre : ℕ) (γ δ₂ : ENNReal)
    (hq : MakesAtMostCombinerQueries (K := K) kem₁ kem₂ p₁ p₂ A qPre qPost qDpre)
    (h1 : Leg2Total kem₂) (h1' : Leg2Deterministic kem₂) (h2 : Leg1Deterministic kem₁)
    (h3₁ : PKConsistent₁ kem₁ p₁) (h3₂ : PKConsistent₂ kem₂ p₂)
    (h4 : ∀ s, CtSpread (leg2Runtime impl₂ s) kem₂ γ)
    (h5 : Leg2DeltaCorrect (leg2Runtime impl₂ s₂) kem₂ δ₂) (hfr : CiphertextFreeRider kem₁) :
    (parallelROIn (K := K) kem₁ kem₂ p₁ p₂).ANO_CCA_Advantage (hybridRuntime (K := K) impl₂ s₂) A
      ≤ kem₂.ANO_CCA_Advantage (leg2Runtime impl₂ s₂)
          ((reductionB (K := K) kem₁ kem₂ p₁ p₂ A).toUpstream kem₂)
        + 2 * kem₂.IND_CCA_Advantage (leg2Runtime impl₂ s₂) (reductionC (K := K) kem₁ kem₂ p₁ p₂ A)
        + 2 * ((qPre + qPost : ℕ) : ENNReal) / (Nat.card K₂ : ENNReal)
        + 2 * UKG_Advantage kem₂ (leg2Runtime impl₂ s₂) (qPre + qPost)
            (reductionD (K := K) kem₁ kem₂ p₁ p₂ A)
        + 4 * (qDpre : ENNReal) * γ + 2 * δ₂
        + 2 * keyCollisionProb (leg2Runtime impl₂ s₂) kem₁ kem₂ := by
  sorry


/-! ### Stage 1: the real game as one stateful handler -/

section stage1

/-- The handler of the real hybrid world: uniform sampling, the leg-2 oracle on the first state
component, and the lazy combiner table on the second. `hybridRuntime` interprets the game with
exactly this handler. -/
noncomputable def hybridHandler (impl₂ : QueryImpl h₂ (StateT σ₂ ProbComp)) :
    QueryImpl (HWorld h₂ PK₁ PK₂ C₁ C₂ K₁ K₂ K)
      (StateT (σ₂ × CombCache PK₁ PK₂ C₁ C₂ K₁ K₂ K) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (σ₂ × CombCache PK₁ PK₂ C₁ C₂ K₁ K₂ K) ProbComp)
    + (QueryImpl.add (leg2Impl (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂) (K₁ := K₁) (K₂ := K₂)
        (K := K) impl₂)
      (lazyCombiner (PK₁ := PK₁) (PK₂ := PK₂) (C₁ := C₁) (C₂ := C₂) (K₁ := K₁) (K₂ := K₂)
        (K := K) (σ₂ := σ₂)))

/-- With both legs' decapsulations deterministic, the real hybrid decapsulation is one lazy
combiner lookup on the leg outputs, and `none` if either leg rejects. -/
theorem simulateQ_hybridHandler_decaps (impl₂ : QueryImpl h₂ (StateT σ₂ ProbComp))
    (f₁ : SK₁ → C₁ → Option K₁) (f₂ : SK₂ → C₂ → Option K₂)
    (hf₁ : ∀ sk c, kem₁.decaps sk c = pure (f₁ sk c))
    (hf₂ : ∀ sk c, kem₂.decaps sk c = pure (f₂ sk c)) (sk : SK₁ × SK₂) (c : C₁ × C₂) :
    simulateQ (hybridHandler (K := K) impl₂)
        ((parallelROIn (K := K) kem₁ kem₂ p₁ p₂).decaps sk c) =
      (match f₁ sk.1 c.1, f₂ sk.2 c.2 with
        | some k₁, some k₂ =>
          some <$> (lazyCombiner (K := K) (σ₂ := σ₂) (p₁ sk.1, p₂ sk.2, c.1, c.2, k₁, k₂))
        | _, _ => pure none) := by
  simp only [parallelROIn, parallelROOver, hf₁, hf₂]
  rcases f₁ sk.1 c.1 with _ | k₁ <;> rcases f₂ sk.2 c.2 with _ | k₂
  all_goals
    simp only [liftM_pure, QueryImpl.add_apply_inr, pure_bind, bind_pure_comp, map_pure,
    simulateQ_pure, simulateQ_map, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, Option.some.injEq, imp_self, implies_true, map_inj_right_of_nonempty]
    try exact rfl

end stage1

/-! ### Inhabitance: the hypotheses are jointly satisfiable (toy `Unit` KEMs, `γ = 1`).
This shows only that H1–H4 and `CiphertextFreeRider` can hold together, not that ERC-8441's legs
meet them. -/
section witness

/-! The toy witness covers H1–H4 and `CiphertextFreeRider` only; H5
(`Leg2DeltaCorrect`) is not witnessed here. -/
open scoped ENNReal

def unitKEM₁ : KEM Unit Unit Unit Unit where
  keygen := pure ((), ())
  encaps := fun _ => pure ((), ())
  decaps := fun _ _ => pure (some ())

def unitKEM₂ : KEMScheme (OracleComp (unifSpec + ([]ₒ : OracleSpec PEmpty))) Unit Unit Unit Unit where
  keygen := pure ((), ())
  encaps := fun _ => pure ((), ())
  decaps := fun _ _ => pure (some ())

example : Leg2Total unitKEM₂ := by
  intro sk c o ho
  have : o = some () := by
    simpa only [unitKEM₂, support_pure, Set.mem_singleton_iff] using ho
  simp only [this, ne_eq, reduceCtorEq, not_false_eq_true]

example : Leg1Deterministic unitKEM₁ := ⟨fun _ _ => some (), fun _ _ => rfl⟩
example : Leg2Deterministic unitKEM₂ := ⟨fun _ _ => some (), fun _ _ => rfl⟩

example : PKConsistent₁ unitKEM₁ (fun _ => ()) := fun _ _ _ => rfl
example : PKConsistent₂ unitKEM₂ (fun _ => ()) := fun _ _ _ => rfl

example : CiphertextFreeRider unitKEM₁ := by
  intro _ pk pk'
  rfl

example [MeasurableSpace Unit] (rt : ProbCompRuntime (OracleComp (unifSpec + ([]ₒ : OracleSpec PEmpty)))) :
    CtSpread rt unitKEM₂ 1 := by
  intro pk sk _ c
  exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans
    (rt.evalDist_apply_univ_le_one _)

end witness

end statement
end KEM
end PqStealth
```

## Leg-1 candidate (compiles, no `sorry`)

```lean
import PqStealth.Hybrid.HybridKEM.FreeRiderCondition

open OracleComp OracleSpec

namespace PqStealth
namespace KEM

/-- Textbook (EC)DH as a KEM: `sk` a scalar, `pk = sk • g`, ciphertext `epk = r • g`, shared secret
`f (r • pk)` (`f` is the coordinate map; ERC-8441 uses the x-coordinate alone). -/
noncomputable def ecdhKEM (F G K : Type) [CommRing F] [AddCommGroup G] [Module F G]
    [SampleableType F] (g : G) (f : G → K) : KEM G F G K where
  keygen := do let sk ← ($ᵗ F : ProbComp F); pure (sk • g, sk)
  encaps := fun pk => do let r ← ($ᵗ F : ProbComp F); pure (r • g, f (r • pk))
  decaps := fun sk c => pure (some (f (sk • c)))

variable {F G K : Type} [CommRing F] [AddCommGroup G] [Module F G] [SampleableType F]
  (g : G) (f : G → K)

/-- decapsulation is a function of `(sk, c)` -/
theorem ecdhKEM_deterministic :
    ∃ d : F → G → Option K, ∀ sk c, (ecdhKEM F G K g f).decaps sk c = pure (d sk c) :=
  ⟨fun sk c => some (f (sk • c)), fun _ _ => rfl⟩

/-- the reconstructed public key is the one `keygen` produced -/
theorem ecdhKEM_pkConsistent :
    ∀ pk sk, (pk, sk) ∈ support (ecdhKEM F G K g f).keygen → sk • g = pk := by
  intro pk sk h
  simp only [ecdhKEM, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    Prod.mk.injEq] at h
  obtain ⟨r, _, h1, h2⟩ := h
  rw [h1, h2]

/-- ciphertext marginal is key-independent -/
theorem ecdhKEM_freeRider : CiphertextFreeRider (ecdhKEM F G K g f) := by
  intro _ pk pk'
  simp only [ecdhKEM, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

omit [SampleableType F] in
/-- correctness: decapsulating an honest encapsulation recovers the key -/
theorem ecdhKEM_correct (sk r : F) :
    f (sk • (r • g)) = f (r • (sk • g)) := by
  rw [smul_comm]

end KEM
end PqStealth
```
