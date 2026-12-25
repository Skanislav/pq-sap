# CCA anonymity of the parallel hybrid — design record

> **Outcome: proved.** The bound this note designs is in the build as
> `hybrid_ANO_CCA_Advantage_le` (`Hybrid/CCAHybridTableBound.lean:382`), with its ERC-8441 schemeId-3
> instance `mlkem1024_hybrid_ANO_CCA_Advantage_le` (`Erc8441/CCAHybridMLKEM1024.lean:241`); the exact
> statement, hypotheses and proof outline are in `cca-hybrid-statement.md`. The proved statement
> differs from the sketch below as the review required: leg 2 is a `ProbComp` KEM, both
> decapsulations are deterministic functions (`DecapsFn`), both public keys are functions of the
> secret keys (`PublicKeyBound`), and the bound carries separate key-collision, pre-challenge
> hit (`qDpre · γ`) and correctness (`δ₂`) terms. The adversary is key-revealing. Names the sketch
> uses that were not built: `DecapsTotal` (the proved form is `DecapsFn kem₂ (some ∘ d₂)`),
> `parallelRO_perfectlyCorrect` (only `parallelROWith_perfectlyCorrect` exists), `ROMUpToBad` and
> `tvDist_run'_roImpl_cacheOr_le_probEvent_bad`; the sketch's constants (`2·IndCCA + qH/|K₂|`,
> for a ciphertext-only adversary) are not the proved ones. The headline
> unlinkability chain still needs only the CPA advantage (`kem-generic-security.md`); the
> residual active threat is the match oracle (`match-oracle-threat-model.md`), bounded by the
> corollary `hybrid_ANO_PCA_Advantage_le` (`Erc8441/CCAHybridMLKEM1024.lean:76`).

The rest of this note is the design record (2026-12-14/15), kept as written. Companion to
`fo-anonymity-lift.md` (the ANO-CPA → ANO-CCA lift for a single KEM) and to `Hybrid/HybridKEM/`
(the CPA-level hybrid results this note extends).

## What exists, and what is missing

`HybridKEM` proves, for ciphertext-only **CPA** anonymity of
`KEM.parallel kem₁ kem₂ … combine`, an upper bound by the two legs
(`anonAdvantage_parallel_le_sum_uncond`), its free-rider collapse, and a lower
bound by leg 2. There is no CCA statement: the anonymity game of
`KEMAnonymity.OracleGames` gives the adversary a decapsulation oracle
`(b : Bool, c : C) ↦ Option K`, and nothing relates that game for the hybrid to
the same game for a leg.

## Why the CPA proof does not lift

A reduction `B` to leg 2's ANO-CCA game generates leg 1's two key pairs itself,
so it can decapsulate leg 1 for either key, and it gets `k₂` from leg 2's
oracle. It can then evaluate `combine` and answer `A`'s hybrid query
`(b, (c₁, c₂))`.

It cannot answer one family of queries. The hybrid game masks only the pair
`(c₁*, c₂*)`. A query `(b, (c₁′, c₂*))` with `c₁′ ≠ c₁*` is therefore legal for
`A`, and its true answer is `combine(…, k₁′, k₂*)` where `k₂*` is leg 2's
decapsulation of the challenge ciphertext. Leg 2's game masks `c₂*` (it returns
`none`), so `B` cannot obtain `k₂*` and cannot compute the answer.

Binding the ciphertexts into the combiner (as X-Wing's does) does not remove
this; it only makes the answer for `(c₁′, c₂*)` independent of the answer for
`(c₁*, c₂*)`. Whether `B` may answer such a query with an unrelated fresh value
is a property of the combiner, so the combiner has to be part of the statement.

## The combiner is a random oracle (decision, 2026-12-14)

Model `combine` as a query to a lazily sampled random oracle
`H : (PK₁ × PK₂ × C₁ × C₂ × K₁ × K₂) →ₒ K`, shared by encapsulation and
decapsulation. The alternative, a dual-PRF hypothesis on a pure `combine`, is a
standard-model route with a weaker result and is not pursued. The idealization
is the same one X-Wing's proof makes, and `ROMUpToBad` already carries the
identical-until-bad machinery (`tvDist_run'_roImpl_cacheOr_le_probEvent_bad`).

Consequence for the code: `KEM.parallel` takes a pure `combine`, but a
random-oracle combiner is a *query*, so the hybrid has to live over
`unifSpec + hashSpec`. This needs a second constructor (`parallelRO`), not a
change to `parallel`, whose CPA theorems stay as they are.

## Statement shape

The naive statement `AnoCCA_hybrid ≤ AnoCCA_leg2 + …` is **false** without
extra hypotheses. `KEM.parallel.decaps` returns `none` when either leg does.
Take a query `(0, (c₁′, c₂*))` with a fresh valid `c₁′`: if the hidden bit is 0,
leg 2 decapsulates `c₂*` and the answer is `some`; if it is 1 and leg 2 rejects
explicitly, the answer is `none`. That reveals the bit, while leg 2's own game
masks `c₂*` under both keys and can be perfectly anonymous. Three hypotheses
repair it.

**H1, leg-2 totality (implicit rejection).** `decaps` of leg 2 never returns
`none`. ML-KEM discharges it (`mlkem768_decaps_total`, on this branch). A
generic predicate `DecapsTotal` is needed in the generic layer.

**H2, leg-1 CCA compatibility.** `B_A` produces `c₁*` without knowing the hidden
bit, then must answer `(b′, (c₁*, c₂′))` with its own `decaps sk_{b′}₁ c₁*`,
matching the real game for both values of the bit, `some` versus `none`
included. A DH leg satisfies it (ciphertext independent of the key, `decaps` a
function of `(sk, c)`). It is stated as a hypothesis alongside
`CiphertextFreeRider`, not derived from it: that predicate constrains only the
ciphertext marginal.

**H3, the combiner is a random oracle** (above).

Under H1–H3, for every ciphertext-only ANO-CCA adversary `A` of
`parallelRO kem₁ kem₂ …`:

```
AnoCCA_hybrid(A) ≤ AnoCCA_leg2(B_A) + Pr[badKey] + Pr[badOther]
Pr[badKey]   ≤ 2 · IndCCA_leg2(C_A) + qH / |K₂|
Pr[badOther] ≤ (named term, see below)
```

- `B_A` simulates `H` lazily, decapsulates leg 1 itself, forwards leg 2
  queries, and answers queries of the form `(·, (c₁′, c₂*))` with fresh `H`
  samples.
- `badKey`: `A` queries `H` at a point whose `k₂` component is the challenge
  key `k₂*`. `C_A` holds one IND-CCA key but `A` sees two leg-2 keys, so `C_A`
  embeds its key as one of them and generates the other: a factor of 2. Checking
  `A`'s `H` queries against the IND-CCA challenge key gives `IndCCA + qH/|K₂|`
  with no `qH ·` multiplier.
- `badOther`: with leg 2 total, `(1−b, (c₁′, c₂*))` returns
  `H(…, decaps sk_{1−b}₂ c₂*)`, which `B_A` also answers with a fresh sample.
  `badOther` is `A` querying `H` at *that* value. IND-CCA of leg 2 does not bound
  it, because it concerns only the key encapsulated under the intended key. For
  ML-KEM that value is the implicit-rejection output derived from the secret
  `z`, so this term needs its own named hypothesis (an unpredictability bound on
  the rejection value under the unintended key). It is the cross-key
  consistency risk, and it is in the statement because it is concrete. The game
  is `UKG_Game` and its ML-KEM-768 bound is `UKG_Advantage_le_jpred`
  (`unintended-key-bound.md`): a reduction to a two-key prediction game on the
  rejection function, plus the wrong-key re-encryption accept probability.
- The decapsulation-query count `qD` enters the leg-2 reduction and the
  consistency of fresh answers across repeated queries; this is where query
  counting does real work (it does not, and cannot, repair the ε forms; see
  `KEM/KEMProfile.lean`).

The result is a reduction (adversary to adversary), in the style of
`HybridMLKEM`, not an ε wrapper.

## What this does not give

- Leg 2's own ANO-CCA and IND-CCA advantages stay open until the FO lift
  (`fo-anonymity-lift.md`) and upstream's FO IND-CCA bound (VCVio #785, not yet
  proved) exist. Until then the theorem cites `AnoCCA_leg2(B_A)` and
  `IndCCA_leg2(C_A)` for the *named* reductions `B_A`, `C_A`, as terms, and does
  not route them through a `∀ adv ≤ ε` predicate (the removed `anoCcaAssumed` and
  `indCcaAssumed` were that): a bound over every
  adversary holds only at trivial ε even under query budgets (VCVio's own
  guide, gotcha 11).
- Leg 1 contributes nothing under `CiphertextFreeRider` (as in the CPA case); a
  CCA version of that collapse needs the decapsulation oracle of leg 1 to be
  simulable, which `B_A` does by holding leg 1's keys.
- QROM. The model is the classical random oracle.

## Milestones

1. **`parallelRO`**: the hybrid with the combiner as a hash query. Leg 1 is a
   `ProbComp` KEM; leg 2 is a KEM over an arbitrary `spec₂ ⊇ unifSpec`, because
   upstream's FO KEM lives over `UTransform.oracleSpec = unifSpec + hashes`, and
   only a ROM-generic leg 2 lets a ROM proof about it discharge the hybrid's
   hypotheses; completeness (`parallelRO_perfectlyCorrect`) so the object is
   known to be well-formed.
2. **The simulator and the game hop**: `B_A`, and the identical-until-bad step
   from the real hybrid game to the one with fresh answers on
   `(c₁′, c₂*)`-queries.
3. **The bad events**: `badKey` and `badOther` as above.
4. **Assemble** the bound; add an inhabitance witness and the axiom guards. The
   witness needs a leg 1 with a real `decaps`: `dhShapeKEM`'s `decaps` is
   `pure none`, so a hybrid on it has a degenerate oracle and fails H2.

Milestone 1 is the first thing to build, and the only one whose cost is
predictable. Milestones 2 and 3 are where a gap in this note, most likely in
how fresh answers stay consistent across the two keys, would show up.

## Where the Lean work goes

`parallelRO`, `DecapsTotal` and the generic theorem are KEM-generic, so they
belong on a branch off `extract-kem-generic` (or `main` once #63 merges), not on
the ERC-8441 branch; building them here would recreate the divergence the merge
of #63 removed. This note lives on the 8441 branch only because it cites
`fo-anonymity-lift.md` and `mlkem768_decaps_total`, which are here.

## Runtime and oracle-world shape (settled before milestone 2)

`ANO_CCA_Game` takes a `ProbCompRuntime (OracleComp spec)`. VCVio's stateful
runtime is `ProbCompRuntime.withStateOracle hashImpl s`, over `unifSpec +
hashSpec` with a hidden handler `hashImpl : QueryImpl hashSpec (StateT σ
ProbComp)`. A generic runtime for leg 2 cannot be extended with a lazy
combiner oracle, so the statement fixes the shape:

- leg 2 lives over `unifSpec + hashSpec₂`, with `impl₂ : QueryImpl hashSpec₂
  (StateT σ₂ ProbComp)` and initial state `s₂` (a `ProbComp` leg is `σ₂ =
  Unit`); its game runs under `withStateOracle impl₂ s₂`;
- the hybrid lives over `unifSpec + (hashSpec₂ + combinerSpec)`, run under
  `withStateOracle (impl₂ on σ₂ + lazy random oracle on the cache) (s₂, ∅)`;
- checked: Lean finds the lifts `ProbComp → unifSpec + (h₂ + c)`,
  `unifSpec + h₂ → unifSpec + (h₂ + c)` and `c → unifSpec + (h₂ + c)`, so
  `parallelRO` can be restated over this world without reassociation lemmas.

`ANO_CCA_Game` also demands `[AnswerMeasure spec]`. An answer measure on the
combiner spec answers queries independently, which is not a random oracle. The
instance is therefore needed only to state the game; every step of the proof
goes through the stateful runtime's `evalDist` and never through `𝒟[…]` of the
raw computation.

## Milestone 2 as two steps

1. **G0 → G1, inside the hybrid game.** G1 answers decapsulation queries of the
   form `(b′, (c₁′, c₂*))` from a separate lazy table keyed by `(b′, c₁′)`, and
   drops the challenge encapsulation's own combiner query at `x*` (the
   reduction cannot make it: it does not know `k₂*`). The patched points depend
   on `A`'s queries, so `ROMUpToBad`'s fixed-up-front point policies do not
   fit; use handler-level identical-until-bad with a bad flag. One bad event
   for now (a combiner query whose `k₂` is the true `k₂*` or the other key's
   value), split into `badKey`/`badOther` in milestone 3.
2. **G1 = leg-2 game against `B_A`, exactly.** Uses H1, H2 and
   `CiphertextFreeRider`. Concretely H1 is `none ∉ support (kem₂.decaps sk c)`,
   and H2 is `kem₁.decaps sk c = pure (f sk c)` (deterministic), so that with
   `c₁*` produced independently of the hidden bit the joint view is identical
   for both values of it. The `dhShapeKEM` witness has `decaps = pure none`
   and does not satisfy H2 meaningfully; a witness needs a leg 1 with a real
   `decaps`.

## Size

This is the largest piece of the programme: the reduction adversary `B_A` (a
stateful simulator of the hybrid oracle world inside leg 2's oracle world), two
game definitions, the identical-until-bad hop, and the exact equality, all
over measure-valued games. Treat it as weeks of work, not a session, and expect
a gap like the one found in the first draft of the statement.
