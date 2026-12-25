# CCA anonymity of the parallel hybrid: the proved statement

**Status: proved, in the build.** The bound for a `ProbComp` leg 2 is `hybrid_ANO_CCA_Advantage_le`
(`Hybrid/CCAHybridTableBound.lean:382`); its ERC-8441 schemeId-3 instance is
`mlkem1024_hybrid_ANO_CCA_Advantage_le` (`Erc8441/CCAHybridMLKEM1024.lean:241`). Both are axiom-guarded
in `Axioms.lean`. The ML-KEM-1024 terms of the bound (leg-2 ANO-CCA, IND-CCA and unintended-key
advantages of named reductions, the correctness error `δ₂`, the ciphertext spread `γ`) are named
terms and hypotheses; none is estimated here. The first bound is an instance of
`hybrid_ANO_CCA_Advantage_le_of_realizes` (`Hybrid/CCAHybridTableBound.lean:319`), which takes a leg 2
with a [table-form oracle](#a-leg-2-with-a-table-form-oracle). Design background:
`cca-hybrid-anonymity.md`.

## What it says

The hybrid is `hybridRO kem₁ kem₂ p₁ p₂`: leg 1 and leg 2 are `ProbComp` KEMs, and the combiner
is a lazily sampled random oracle over the six-field tuple `(pk₁, pk₂, c₁, c₂, k₁, k₂)`, run under
`hybridRuntime`. Against any **key-revealing** ANO-CCA adversary `A` (VCVio's `KeyEncapMech.ANO`
notion): after the challenge, `A` receives the challenge ciphertext and the real hybrid shared
secret `K*` (always the real one, never real-or-random). No secret key and no leg key `k₁`, `k₂`
is revealed. So the bound covers an observer who sees anything derived from `K*`:

```
ANO_CCA(hybrid, A) ≤ ANO_CCA(leg 2, B_A)                 -- ciphertext-only (ERC's assumption)
                   + 2 · ( keyCollisionProb kem₁ kem₂
                         + qDpre · γ
                         + δ₂
                         + IND_CCA(leg 2, C_A) + (qPre + qPost) / |K₂|
                         + UKG(leg 2, D_A, list length qPre + qPost) )
```

All quantities are in `ℝ≥0∞`; the UKG term is `ENNReal.ofReal` of the in-tree `UKG_Advantage`.
`B_A = reductionB` (`Hybrid/CCAHybridBound.lean:977`), `C_A = reductionC` (`Hybrid/CCAHybridBound.lean:1624`)
and `D_A = reductionD` (`Hybrid/CCAHybridBound.lean:985`) are named programs. The query counts are `A`'s
own direct combiner queries before (`qPre`) and after (`qPost`) the challenge, and its hybrid
decapsulation queries before it (`qDpre`), stated as `MakesAtMostCombinerQueries`
(`Hybrid/CCAHybridSim.lean:94`).
`B_A` is ciphertext-only: it discards the encapsulated key its own game hands it and gives `A` a
fresh one. Each reduction makes one leg-2 decapsulation query per hybrid decapsulation query of
`A` whose leg-2 ciphertext is not the challenge's; no declaration records this count.

Hypotheses (all in `Hybrid/CCAHybridSim.lean` or `Hybrid/HybridKEM/`):

* `DecapsFn kem₁ d₁` and `DecapsFn kem₂ (fun sk c => some (d₂ sk c))`
  (`Hybrid/CCAHybridSim.lean:69`): both decapsulations are deterministic functions, and leg 2 is total
  (implicit rejection);
* `PublicKeyBound` for both legs: the public key is a function of the secret key on the support
  of key generation;
* `CtSpread kem₂ γ` (`Hybrid/CCAHybridSim.lean:73`): no leg-2 ciphertext has probability above `γ`
  under encapsulation to an honest key;
* `CorrectnessError kem₂ δ₂` (`Hybrid/CCAHybridSim.lean:77`): honest decapsulation fails with
  probability at most `δ₂`;
* `CiphertextFreeRider kem₁`: the leg-1 ciphertext marginal does not depend on the public key.

## The proof

The games are the simulator-form games of `CCAHybridSim`; stage 1
(`hybrid_ANO_CCA_Game_eq_gameReal`, `Hybrid/CCAHybridReal.lean:344`) identifies the real ANO-CCA game
with `gameReal`. The proof fixes the leg-2 table first, and steps 1–4 state the facts at one table.
For a `ProbComp` leg 2 the table is trivial.

1. **Real → fresh, identical until bad.** `boolDist_gameReal_gameFresh_le`
   (`Hybrid/CCAHybridBound.lean:754`): the win-bit (`b == b'`) distributions of `gameReal` and `gameFresh` differ by
   at most `Pr[HybRun.bad d₂ | gameFresh]`. The post-challenge phases are coupled by
   `relTriple_simulateQ_run_until_bad` (`Relational/SimulateQ/UntilBadCoupling.lean:76`) with the invariant
   `HybPre.Rel` (`Hybrid/CCAHybridBound.lean:235`): the two combiner tables agree off the inputs whose
   leg-2 fields are the challenge ciphertext with the challenge key or the other key's
   decapsulation; the real table holds the challenge key at the challenge input and the fresh
   answer at each real decapsulation input.
2. **Fresh → simulation, equal in law.** `gameFresh_eqd_gameSim` (`Hybrid/CCAHybridBound.lean:867`):
   `gameSim` (`Hybrid/CCAHybridBound.lean:828`) draws the leg-1 challenge ciphertext under the slot-0
   key and uses the generated public keys in the simulator (`CiphertextFreeRider`,
   `PublicKeyBound`).
3. **Simulation = leg-2 anonymity game.** `anoGame_reductionB` (`Hybrid/CCAHybridBound.lean:1313`): the
   win bit of `gameSim` is the local ciphertext-only leg-2 ANO-CCA game of `reductionB`.
   The assembly applies the bias inequality `Measure.boolBias_le_add_two_mul_boolDist`
   (`boolBias ≤ boolBias + 2 · boolDist`) once, to the table-averaged games `gameReal` and `gameSim`,
   which is where the factor 2 comes from. Only game equalities and event bounds are averaged over
   the table; no per-table advantage is averaged.
4. **The bad event of `gameSim`**, split by `HybRun.bad` (`Hybrid/CCAHybridSim.lean:324`):
   * `keyEq` (equal hybrid public keys) = `keyCollisionProb` (`prEvent_keyEq_eq`,
     `Hybrid/CCAHybridBound.lean:1384`);
   * `preHit` (a pre-challenge decapsulation query on the challenge's leg-2 ciphertext)
     `≤ qDpre · γ` (`prEvent_preHit_le`, `Hybrid/CCAHybridBound.lean:1401`);
   * `decFail` (the challenge key does not decapsulate to itself) = the correctness error of leg 2,
     hence `≤ δ₂` (`prEvent_decFail_eq`, `Hybrid/CCAHybridBound.lean:1518`);
   * `hitKey` (a direct combiner query at the challenge ciphertext and key)
     `≤ IND_CCA(C_A) + (qPre + qPost) / |K₂|` (`prEvent_hitKey_le`, `Hybrid/CCAHybridBound.lean:1817`).
     `C_A` places its challenge key at a uniform slot, generates the other slot's key pair, and
     outputs whether `A` queried the combiner at the challenge ciphertext with the key it was
     given; with the random key the hit probability is at most `(qPre + qPost) / |K₂|`;
   * `hitOther` (a direct combiner query at the challenge ciphertext and the other key's
     decapsulation) = the UKG advantage of `D_A` (`prEvent_hitOther_eq`,
     `Hybrid/CCAHybridBound.lean:1356`); `D_A` outputs the leg-2 key fields of `A`'s direct combiner
     queries on the challenge ciphertext.

The constants are proved: `2` on every bad-event term, including `qDpre · γ` (the provisional
statement proposed `4 · qDpre · γ`).

## A leg 2 with a table-form oracle

`hybrid_ANO_CCA_Advantage_le_of_realizes` (`Hybrid/CCAHybridTableBound.lean:319`) states the bound for
a leg 2 over `OracleComp spec₂`. The oracle has a table form `L : TableOracle spec₂`
(`KEM/TableOracle.lean:67`): `L.sample` draws one table, and `L.answer` answers every query from it.
`L.kemAt kem₂ g` is leg 2 run at the table `g`. The adversary, the reductions and the shape of the
bound are those above, with these runtimes:

* The hybrid's advantage is under `L.hybridRuntime` (`Hybrid/CCAHybridTable.lean:364`). This runtime
  is bespoke: it draws one leg-2 table up front and samples the combiner lazily. It is not
  `ProbCompRuntime.rom`.
* The leg-2 ANO-CCA, IND-CCA and unintended-key advantages are under any runtime `rt₂` with
  `L.Realizes rt₂` (`KEM/TableOracle.lean:105`).
* The key-collision term is `L.keyCollisionProb kem₁ kem₂`: both key pairs are generated at one drawn
  table.

Hypotheses:

* `L.Realizes rt₂`;
* `MakesAtMostCombinerQueries` with `qPre`, `qPost` and `qDpre`, which bounds only `A`'s direct
  combiner queries and its pre-challenge decapsulation queries. `A`'s leg-2 oracle queries are
  unbounded in the statement;
* `DecapsFn` and `PublicKeyBound` for leg 1, and for `L.kemAt kem₂ g` at every table `g`;
* `CtSpread (L.kemAt kem₂ g) γ` at every table `g`, so `γ` is a worst case over tables, not an average;
* correctness averaged over the table: `rt₂.evalDist kem₂.correctnessExperiment {false} ≤ δ₂`;
* `CiphertextFreeRider kem₁`.

`TableOracle.uniform hashSpec` (`KEM/TableOracle.lean:149`) is a random oracle with a finite domain,
and `uniform_realizes_rom` (`KEM/TableOracle.lean:159`) proves that `ProbCompRuntime.rom hashSpec`
realizes it. No lemma proves `Realizes` for another random-oracle runtime. `ProbCompRuntime.probComp`
realizes the trivial table `TableOracle.unit`, which gives `hybrid_ANO_CCA_Advantage_le`.

The proof averages the facts of steps 1–4 over the table. The IND-CCA term is not an average of
per-table advantages: `TableOracle.mixed_indAdvantage_eq` (`Hybrid/CCAHybridTableBound.lean:228`)
identifies the advantage of `C_A` under `rt₂` with the distance between its two table-averaged
fixed-branch runs.

`mlkem1024_hybrid_ANO_CCA_table_hypotheses_inhabited` (in `Erc8441/CCAHybridMLKEM1024.lean`) shows only
that the hypotheses can hold together at a uniform table. Its leg 2 is the concrete `mlkem1024KEM`
lifted to the oracle interface, which ignores the table. It takes the query-free adversary and
`γ = δ₂ = 1`, where the right-hand side is at least 2 and the bound is trivial.

## The ERC-8441 schemeId-3 instance

`mlkem1024_hybrid_ANO_CCA_Advantage_le` (`Erc8441/CCAHybridMLKEM1024.lean:241`) fixes
`kem₁ = secp256k1KEM hp hord hn xCoordBytes`, `kem₂ = mlkem1024KEM`, `K = SharedSecret`,
`p₁ = secp256k1PublicOfSecret` (`sk · G`) and `p₂ = (·.ekPKE)`, and discharges every structural
hypothesis: `secp256k1KEM_decapsFn`, `mlkem1024KEM_decapsFn` (from `mlkem1024_decaps_total`),
`secp256k1KEM_publicKeyBound` (`Erc8441/CCAHybridMLKEM1024.lean:164`), `mlkem1024KEM_publicKeyBound`
(`Erc8441/CCAHybridMLKEM1024.lean:183`; FIPS 203 Algorithm 16 stores `ek` in `dk`) and
`secp256k1KEM_freeRider`. What remains are the query bound, `CtSpread mlkem1024KEM γ`,
`CorrectnessError mlkem1024KEM δ₂`, and the secp256k1 inputs `hp`, `hord`, `hn`.
`mlkem1024_hybrid_ANO_CCA_hypotheses_inhabited` (`Erc8441/CCAHybridMLKEM1024.lean:350`) shows they hold
together (the query-free adversary, `γ = δ₂ = 1`); it gives no ML-KEM-1024 value of `γ` or `δ₂`,
and at that witness the right-hand side is at least 2, so the bound itself is trivial there.

## Scope

* **`UKG` is an assumption on leg 2**, not a consequence of its IND-CCA security. For ML-KEM the
  unintended key's decapsulation is the implicit-rejection output, a function of the secret `z`.
* **`γ` and `δ₂` for ML-KEM-1024 are not proved here.** `γ` is about `2⁻²⁵⁶` if encapsulation is
  injective in the message (an injectivity fact on the primitives); `δ₂` is FIPS 203's
  decryption-failure rate. Both belong with the ML-KEM-1024 work upstream.
* **The schemeId-3 instance uses the concrete leg.** Its leg 2 is the `ProbComp` KEM `mlkem1024KEM`,
  which runs its concrete hashes, and its three leg-2 advantages are standard-model quantities under
  `ProbCompRuntime.probComp`. The bound has a random-oracle-leg form
  (`hybrid_ANO_CCA_Advantage_le_of_realizes`), but no random-oracle ML-KEM is instantiated in it. A
  random-oracle result for ML-KEM bounds the leg-2 terms of that form only for a random-oracle ML-KEM
  that meets its hypotheses, under a runtime that realizes its table. It says nothing about the
  concrete leg without a heuristic instantiation step.
* **The model.** The combiner is a classical random oracle on typed tuples; the in-tree byte
  combiner (`Erc8441Concrete.hybridCombine`, deterministic SHA3-256) is not identified with it.
  `MLKEM.asKEMScheme` decapsulation skips the checked-interface key-hash test, so the statement
  covers the semantic model, not byte-exact FIPS 203. No QROM statement.
