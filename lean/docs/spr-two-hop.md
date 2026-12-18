# KEM anonymity from SPR: the two-hop route, and what is missing upstream

Scope: KEM anonymity foundations, relevant to key-exchange review. Dated gap descriptions below are research history; the current declaration map and limits are in the [Lean overview](../README.md).

Background for `PqStealth/KEMAnonymity.lean`, `PqStealth/AnonymityFromSPR.lean`,
`PqStealth/SharedSecretHiding.lean` and the ML-KEM modules. It records the
lattice route the analysis takes, the caveats that route carries, and the exact
shape of the upstream lemma that is not available.

## The teaching point

A stealth scheme's UNLINKABILITY reduces to the KEM's ANONYMITY — does a
ciphertext hide which public key it was encapsulated to — NOT to IND-CCA, which
hides the message. VCVio ships ML-KEM IND-CCA statements (its MLWE reductions
are `sorry` at the pinned commit) but NOT anonymity, so the anonymity
assumption is stated in `KEMAnonymity.lean` in the same shape VCVio uses for
its own games, and the reduction is proved there.

The anonymity game is the hidden-bit game with the bit selecting which of two
public keys the challenge ciphertext is encapsulated to; the adversary sees
both public keys and the ciphertext. The distinguisher is exactly
`StealthScheme.UnlinkAdv PK C` — a key-privacy adversary and an unlinkability
adversary have the same shape.

Still open beyond that file: anonymity → MLWE for ML-KEM, the deeper piece
VCVio does not cover (see `fo-anonymity-lift.md`), which is where the novel work
sits.

## The SPR route (Xagawa EC'22; Maram–Xagawa PKC'23)

Neither VCVio nor FIPS 203 supplies `anonymity → MLWE` for ML-KEM. The route
the literature takes goes through SPR — *strong pseudorandomness* of
ciphertexts: a challenge ciphertext is indistinguishable from one produced by a
key-independent simulator (for ML-KEM: uniform bytes). If ciphertexts are
indistinguishable from key-independent, they cannot reveal which key they were
made for.

The route is Xagawa (ePrint 2021/1323): Theorem 2.5 is the two SPR hops plus one identical-distribution step that `KEM.anonAdvantage_le_sprAdv` and `KEM.ANO_CCA_Advantage_le_of_spr_full` prove, and §4 gives SPR-CCA of the FO variants from strong disjoint-simulatability. Grubbs–Maram–Paterson (EC'22) prove ANON-CCA directly by simulating both decapsulation oracles. That needs `K = H(μ, c)` and collision-freeness of `T[PKE, G]` ([GMP21a] Theorem 5, as cited by Xagawa, whose Theorem 2.4 restates it). Maram–Xagawa (PKC'23, ePrint 2022/1696) carry the SPR route to round-3 Kyber.

`AnonymityFromSPR.lean` machine-checks that implication and leaves the lattice
content as two named per-branch SPR quantities:

```
anonymity   ≤ SPR(branch true) + SPR(branch false)   -- proved, sorry-free
SPR(ML-KEM) ≤ 2 · MLWE                               -- the remaining lattice step
```

`KEM.simBranch sim adv` is the anonymity experiment's branch with the challenge
ciphertext replaced by a simulated one — computable without either public key,
so it carries no information about the hidden bit. `KEM.sprAdv kem sim adv b` is
the advantage of distinguishing the real branch `b` from that simulated branch,
in the full anonymity context. `KEM.anonAdvantage_le_sprAdv` is then one
triangle inequality through the simulated game.

### The two hops

The remaining step is the standard two-hop argument, recorded here for the
paper analysis:

1. Replace the challenge public key `t = A·s + e` by uniform (Decision-MLWE,
   secret `s`).
2. With `t` uniform, the ciphertext `(u, v) = (Aᵀr + e₁, tᵀr + e₂ + m)` is
   itself an MLWE sample with secret `r` over the extended matrix `[A | t]`,
   hence pseudorandom (Decision-MLWE again).

Both hops land on VCVio's `LearningWithErrors.advantage`.

### Caveats for the analysis

* This is the **CPA-level** statement. The lift to a decap-*querying* adversary
  is now `KEM.ANO_CCA_Advantage_le_of_spr_full` (`KEMAnonymity.lean`) with the
  concrete instance `mlkem768_ANO_CCA_Advantage_le_sprTerms` (`SPRTwoHop.lean`);
  what it consumes is exactly the two per-branch SPR terms computed here, so the
  residual is this file's named terms, not a new game. Bounding those CCA-context terms at ML-KEM-768 is the open step; `SPRCCA` restates them as SPR-CCA advantages of named reductions, and `fo-anonymity-lift.md` records what the literature proves and what closing it here takes.
* FIPS 203 sets `K = G₀(m ‖ H(ek))` and rejects with `J(z ‖ c)`, so the key does not hash the ciphertext.
* That is the SXY shape of Xagawa's Theorem 4.1, which reaches SPR-CCA from strong disjoint-simulatability and δ-correctness with one decapsulation oracle.
* GMP's two-oracle simulation needs `K = H(μ, c)` and does not apply.
* Round-3 Kyber's `K = H(K̄, H'(c))` is the pre-key / nested-RO case that Xagawa's Appendix L leaves open in the QROM; FIPS 203 removed it. Maram–Xagawa (PKC'23, Theorem 2) later proved it SPR-CCA in the QROM.

## The capstone

`unlinkAdvantage_ofKEMFull_le_full_decomposition` chains the SPR bound into
`unlinkAdvantage_ofKEMFull_le`, so stealth unlinkability with the complete
announcement decomposes into five named advantages:

* two shared-secret-hiding terms — each a KEM IND-CPA advantage
  (`SharedSecretHiding`; → MLWE is paper-level, VCVio's own K-PKE lemma being a
  `sorry` placeholder);
* the auxiliary-data key-independence term — the blinding argument
  (a term of the earlier scheme-2 design, whose module is no longer in this repository);
* two SPR terms — each → 2·MLWE by the two-hop argument above.

No unnamed slack: this is the complete reduction skeleton of the scheme's
privacy.

## Shared-secret hiding IS VCVio's KEM IND-CPA advantage

`unlinkAdvantage_ofKEMFull_le` bounds unlinkability by the anonymity advantage
plus two shared-secret-hiding terms. Those terms are exactly the KEM's IND-CPA
(real-or-random shared secret) advantage: the auxiliary announcement data hides
the recipient because the shared secret is pseudorandom.
`SharedSecretHiding.lean` proves that identity, sorry-free, in two steps.

1. Each hiding term is the bias of a real-or-random guessing game —
   `sharedSecretHiding_eq_rorBias`, where `rorGame kem auxGen adv b` is the KEM
   IND-CPA experiment restricted to the announcement adversary.
2. That bias equals VCVio's own `KEMScheme.IND_CPA_Advantage` of a concrete
   reduction adversary — `sharedSecretHiding_eq_indCpaAdvantage`.

### Why step 2 needs distribution-level reasoning

The two experiments draw the same independent samples (two keypairs, the hidden
bit, the encapsulation, an idealized shared secret) in different orders, and
one branch leaves one draw unused. `OracleComp`'s `bind` is a syntactic
free-monad constructor, so neither reordering nor dropping holds on the nose;
both hold after `evalDist`, which is all an advantage sees. The bridges are

* `evalDist_uniformSample_bind_const` — an unused uniform draw does not change
  the output distribution;
* `evalDist_bind_pull_front` — an independent draw may be pulled to the front
  of the prefix;
* `boolBiasAdvantage_congr` — equal output distributions, equal bias.

Both sides are put in a common normal form (`rorNormalForm kem auxGen adv b`):
hidden bit first, then the two keypairs in the order recipient 0, recipient 1,
then the challenge encapsulation, then the idealized shared secret. VCVio's
game draws the challenge keypair first and the hidden bit after the adversary's
pre-challenge phase; the real-or-random game draws the bit first and never
draws the idealized secret on the real branch.

`indCpaAdv kem auxGen adv b` is the reduction adversary: a VCVio
`KEMScheme.IND_CPA_Adversary` with `State := PK × PK`. The IND-CPA challenge
key is embedded as recipient `b`; the reduction generates the other recipient
itself, then feeds `auxGen (challenge key)` to the unlink distinguisher. The
state carries both public keys because the auxiliary data must be rebuilt from
the same key the real announcement used.

The orientation is uniform in `b`: the real shared secret sits on hidden bit
`true` on both branches, matching VCVio's convention.

Net effect: the shared-secret-hiding half of the unlinkability bound IS a KEM
IND-CPA advantage in VCVio's own formulation, so any bound proved for
`KEMScheme.IND_CPA_Advantage` transfers to it verbatim.

## What is NOT proved, because VCVio does not supply it

A bound on `KEMScheme.IND_CPA_Advantage` for ML-KEM in terms of MLWE.

At the pinned VCVio revision (`1f43ff5`) `LatticeCrypto/MLKEM/Security.lean`
carries **no** KEM-level reduction. Older revisions had `kpke_ind_cpa_security`,
about `AsymmEncAlg.IND_CPA_advantage` of **K-PKE** — the underlying public-key
encryption scheme — rather than `KEMScheme.IND_CPA_Advantage` of the KEM, and it
was `sorry` there, as were `kpke_delta_correct` and `ind_cca_security`. Those
lemmas are absent at the pin, so the bridge is blocked on upstream not having
written it rather than on a specific outstanding `sorry`.

The step between the two is the T-transform half of Fujisaki–Okamoto: the KEM's
shared secret is derived from a uniformly random message via a hash modelled as
a random oracle, so KEM IND-CPA follows from K-PKE IND-CPA plus message
entropy. Neither that reduction nor `kpke_ind_cpa_security` itself is in scope
here, so the ML-KEM modules state equalities and restated bounds, never an MLWE
bound; importing one would import `sorryAx`.

### The exact missing lemma

The statement below elaborates as written against the pinned VCVio, under
`import LatticeCrypto.HardnessAssumptions.LearningWithErrors` and `open MLKEM`:

```lean
theorem MLKEM.kem_ind_cpa_security {params : Params} (ring : NTTRingOps)
    (encoding : Encoding params) (prims : Primitives params encoding)
    [DecidableEq encoding.EncodedTHat] [DecidableEq encoding.EncodedU]
    [DecidableEq encoding.EncodedV] [SampleableType SharedSecret] :
    ∃ mlwe : LearningWithErrors.Problem
        (TqMatrix params.k params.k) (TqVec params.k) (TqVec params.k),
      ∀ cpaAdv : (MLKEM.asKEMScheme ring encoding prims).IND_CPA_Adversary,
        ∃ mlweAdv : LearningWithErrors.Adversary mlwe,
          KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp cpaAdv ≤
            |LearningWithErrors.advantage mlwe mlweAdv|
```

The day it lands, composing it with `sharedSecretHiding_eq_indCpaAdvantage` is
a one-line `calc`.

## The ML-KEM instantiation

VCVio ships a concrete ML-KEM whose checked interface is packaged as
`MLKEM.asKEMScheme : KEMScheme ProbComp …`, over the same `ProbComp` monad the
game layer uses — so it *is* a `KEM` in this development's sense, with no
bridge. `mlkem768StealthScheme` is `ofKEMFull` at it: discovery via real
ML-KEM, announcement = ciphertext plus auxiliary data derived from the shared
secret and the recipient's encapsulation key.

What this buys: the terms of `unlinkAdvantage_ofKEMFull_le`, specialized, are
now about VCVio's ML-KEM. The shared-secret-hiding terms are exactly its KEM
IND-CPA advantage; the anonymity term is the one link neither VCVio nor FIPS
203 supplies.

### Two facts about the concrete encoding

* **`DecidableEq` is not synthesizable through the encoding.**
  `MLKEM.Concrete.concreteEncoding` sets all three encoded types
  (`EncodedTHat`, `EncodedU`, `EncodedV`) to `ByteArray`, but it is a plain
  `def`, so instance search cannot see through it. Three
  `inferInstanceAs (DecidableEq ByteArray)` transports close that; they are
  definitionally `ByteArray.instDecidableEq`. They are what lets
  `MLKEM.asKEMScheme` and everything built on it elaborate at
  `mlkem768Encoding`.

* **The concrete ciphertext type admits NO uniform distribution.**
  `SampleableType β` bundles a `ProbComp β` whose support is all of `β`, and
  supports of `ProbComp`s are finite, so a `SampleableType` instance forces `β`
  finite. `ByteArray` is unbounded, hence infinite (`infinite_byteArray`: the
  all-zero arrays have pairwise distinct lengths), hence so is the ciphertext
  type (`infinite_mlkem768Ciphertext`). Therefore
  `isEmpty_sampleableType_mlkem768Ciphertext`: `$ᵗ (Ciphertext params encoding)`
  is unavailable at this parameter set. That is why the generic ML-KEM capstone
  takes its simulator as an explicit argument rather than as a uniform sample
  over the ciphertext type.

### The simulator: compressed-uniform, not uniform bytes

Two key-independent simulators exist in `MLKEM.lean`, and only one is admissible.

`mlkem768CompressedUniformCiphertext` (= `randCt mlkem768Encoding`) is the one
every capstone uses. It draws uniform `(u, v)` in `R_q^k × R_q` and applies FIPS
203's own `compressDU`/`compressDV` then byte encoding, which is exactly the
distribution of the last idealized game — so its encoding residual is *zero*.

`mlkem768UniformCiphertext` is uniform over the fixed-length byte strings of the
FIPS 203 layout: `32 · du · k = 960` bytes of `u` followed by `32 · dv = 128`
bytes of `v`, 1088 bytes in total. That is what the SPR literature means by
"uniform ciphertext bytes", and it is a *sharper* simulator than
uniform-over-the-encoded-type would be, since the latter ranges over byte arrays
of every length. It is nevertheless **inadmissible here**: it sits at total
variation `0.9262656353` from the honest compressed-ciphertext distribution (see
`The SPR route` below for the arithmetic). It is retained only as the object
that fact is stated about.

`size_uEncoded_encrypt_mlkem768` checks the `u` half of that layout against
what honest K-PKE encryption actually emits. The layout fact is still needed:
it is what makes the 960/128 split of the uniform-byte simulator well defined,
and what the `0.9262656353` figure is computed over.

**Documented gap:** the matching `v`-half check is not machine-checked. VCVio
proves it (`byteEncode_size`,
`.lake/packages/VCVio/LatticeCrypto/MLKEM/Concrete/Encoding.lean:242`) but that theorem and the
`bitsToBytes` definition it rests on are `private`, so the fact is unavailable
outside that module and the goal cannot even be stated in terms one can unfold.
The `32 · dv` figure is therefore taken from FIPS 203 Algorithm 5 on the
strength of the specification alone;
`uEncodedBytes_add_vEncodedBytes_eq_ciphertextBytes` confirms only that the two
figures chosen sum to VCVio's `Params.ciphertextBytes`, which is arithmetic and
corroborates neither summand.

### Upstream asks

Three things would shorten this file if VCVio provided them: `DecidableEq`
instances (or a structure-eta-friendly encoding) for the concrete encoded
types, a public `byteEncode_size`, and `MLKEM.kem_ind_cpa_security` in the
shape given above.

## What is now in Lean

`PqStealth/SPRTwoHop.lean` machine-checks the *shape* of the two-hop argument
and the two lattice hops themselves. What it does **not** do is prove
`SPR ≤ 2·MLWE` outright: the honest headline is a **four-term** bound, of which
two terms are decision-MLWE advantages and two are named, unbounded,
non-lattice terms.

```
KEM.sprAdv (asKEMScheme ring encoding prims) sim adv b
  ≤ primitiveIdealization … adv b                                -- ROM/PRF step
  + LearningWithErrors.advantage (keyHopProblem …) (keyHopAdv … adv b)   -- MLWE
  + LearningWithErrors.advantage (ctHopProblem …) (ctHopAdv … adv b)     -- MLWE
  + simulatorGap … adv sim b                                     -- encoding + keys
```

`sprAdv_le_two_hop_decomposition` is the generic statement;
`mlkem768_sprAdv_le_two_hop_decomposition` is it at `mlkem768KEM` and
`mlkem768CompressedUniformCiphertext` (not the uniform-byte simulator — see
`## The simulator` below), with no instance hypotheses left open, so it plugs
straight into the SPR terms of
`mlkem768_unlinkAdvantage_le_full_decomposition`. Neither name claims
`SPR ≤ 2·MLWE`: the bound has four terms, two of which are not lattice terms.

The `## The capstone` section above still reads
as if the SPR terms were already `2·MLWE`; with this file landed they are
`2·MLWE + 2 named non-lattice terms` per branch, so that section should be
corrected.

### The two problems

Both are VCVio `LearningWithErrors.Problem`s and both are **seeded**: the
challenge sample is `rho`, not the matrix, because the reduction must hand the
distinguisher a genuine encapsulation key and cannot invert `SampleNTT`. This is
the same choice `ConstructionA.blindingProblem` makes, and it differs from the
shape `kpke_ind_cpa_security` announces upstream (`TqMatrix params.k params.k`
as the sample), which no reduction can actually use for a key hop.

* `keyHopProblem : Problem Seed32 (TqVec k) (TqVec k)` —
  `noiseless ŝ rho = Â(rho) · ŝ`, secret and error the `PRF_η₁` distributions,
  uniform side `$ᵗ (TqVec k)`.
* `ctHopProblem : Problem (Seed32 × TqVec k) (TqVec k) (RqVec k × Rq)` — sample
  `(rho, t̂)` with `t̂` already uniform, secret `ŷ`, error `(e₁, e₂)` from
  `PRF_η₂`, `noiseless ŷ (rho, t̂) = (Âᵀŷ, t̂ᵀŷ)`. That is the MLWE instance over
  the module-dimension-`k+1` matrix `[Âᵀ | t̂ᵀ]`; VCVio's `Problem` shape carries
  it as a product-typed output rather than a `k+1` vector, which is the same
  thing with the last coordinate named.

Uniform sampling on `R_q` and `T_q` had to be supplied: VCVio's `MLDSA` files
take `SampleableType (RqVec …)` as a hypothesis and never construct it.
`instSampleableTypeRq` goes through `Vector Coeff 256` (`LatticeCrypto.Poly` is
a plain `def`, invisible to instance search) and `instSampleableTypeTq`
transports it along the `TransformPoly` newtype; both need
`instNeZeroMlkemModulus`, since `MLKEM.modulus` is a `def` and hides `NeZero`
from `FinEnum (ZMod n)`. **Fourth upstream ask:** these three instances beside
`MLKEM.Arithmetic`.

### The two reduction adversaries

`keyHopAdv adv b` plants the challenge `(rho, t̂)` as recipient `b`'s
encapsulation key, encrypts honestly to it, then generates the other recipient
itself. `ctHopAdv adv b` plants `(rho, t̂)` as recipient `b`'s key and the noisy
part as the challenge ciphertext, adding the message contribution `μ` it samples
itself — legitimate, since `μ` is independent of everything the challenger
draws.

### Why the hop identities are equalities, not distribution arguments

Every game in the chain draws the **challenge key first, then the ciphertext,
then the other recipient's key**, and `idealEncrypt` draws `(ŷ, e₁, e₂, m)` in
that order. With that layout each reduction's `game0` / `game1` is the
corresponding game *on the nose*: `game0_keyHopProblem`, `game1_keyHopProblem`,
`game0_ctHopProblem`, `game1_ctHopProblem` are all
`simp only [bind_assoc, pure_bind, …]`, with no `evalDist` reordering anywhere.
The only non-syntactic step is `idealEncrypt_pkOf`, the
`byteDecode12Vec ∘ byteEncode12Vec` roundtrip — and that is an `Encoding`
*field*, not a `Laws` hypothesis, so it costs nothing.

The bridge from VCVio's hidden-bit `LearningWithErrors.advantage` to a game
distance is `LearningWithErrors.advantage_eq_boolDistAdvantage`
(`advantage problem adv = (game0 …).boolDistAdvantage (game1 …)`), proved from
`boolBiasAdvantage_bind_uniformBool_eq_boolDistAdvantage` with the empty prefix.
Without it the MLWE terms could not enter a triangle-inequality chain at all.

### Exactly where this stops

**`primitiveIdealization`** — the distance between the real ML-KEM anonymity
branch and its idealized form. Real ML-KEM is *deterministic given the seeds*:
`keygenFromSeed` derives `(rho, sigma)` from one `d` and then `s`, `e` from that
one `sigma`; `encapsInternal` derives the encryption coins `r` from
`G(m ‖ H(ek))`, so the ciphertext randomness is a function of the message **and
of the challenge key**. The idealized games draw `rho`, `ŝ`, `ê`, `ŷ`, `e₁`,
`e₂`, `m` independently. Closing this gap is the ROM/PRF step (`G` a random
oracle, `PRF_η` a PRF; `SampleNTT` stays concrete, since both MLWE problems are
seeded on `rho`) — the same modelling
`ConstructionA.ExpandIsIdeal` names for the blinding argument, and not an MLWE
statement. It is deliberately **not** a `PRFScheme.prfAdvantage`: VCVio's PRF
game is a keyed-oracle distinguishing game, whereas this gap bundles `G` as a
random oracle with the CBD pushforward of `PRF_η`, which no single PRF query
game expresses. Naming it as a game distance keeps it honest. It is measured from the
*reordered* real branch `KEM.anonBranchReordered` (challenge key, its
encapsulation, then the other key): the reorder itself is free —
`KEM.evalDist_anonSetup_bind_anonBranch`, proved with VCVio's relational
tactics (`by_equiv`, `rvcstep swap left`, `rvcgen`) — so the term contains
nothing but the primitive idealization.

**`simulatorGap`** — the distance from the last idealized game to the SPR
simulated branch. `simulatorGap_le` splits it, by one triangle inequality, into

* `encodingRegularity` — `compressDU`/`compressDV` followed by `byteEncodeDUVec`
  / `byteEncodeDV` applied to *uniform ring elements*, against `sim`. For
  ML-KEM-768 it is not a small gap against uniform 1088-byte output. The
  arithmetic matters, because the conclusion is that a uniform-byte simulator
  is **not admissible at all**, not merely loose.

  `Compress₁₀ : ZMod 3329 → ZMod 1024` and `3329 = 3·1024 + 257`, so 257 output
  values have four preimages and 767 have three. A uniform coefficient lands on
  a four-preimage output with probability `1028/3329 ≈ 0.3088` instead of
  `257/1024 ≈ 0.250977`. One coefficient's total-variation distance from uniform
  10-bit output is `197119/3408896 ≈ 0.0578248794`; over the 768 independent `u`
  coefficients it is `0.9262656353`, the exact product distance computed by
  binning on the number of four-preimage coordinates. The `v` half adds
  `0.0073880701` (256 coefficients at `dv = 4`, preimage counts 209 and 208), so
  the whole 1 088-byte ciphertext sits at `0.9262656353` from the honest
  compressed distribution. The residual is a **constant**: no theorem of the
  form `SPR ≤ MLWE + negligible` can hold with that simulator.

  `scripts/check_simulator_distances.py` recomputes every figure above from the
  compression definition and fails CI if any drifts from the values quoted
  here, in `MLKEM.lean`, or in the review package.

  The same trap applies to scheme 3's `epk`. A 33-byte SEC1-compressed
  secp256k1 point is one of `2^264` 33-byte strings, but only `p − 1` decode:
  two parity tags per on-curve x-coordinate, and `x³ + 7 = 0` has no solution
  mod `p`, so no x contributes both. A uniform-33-byte `epk` simulator is
  therefore at `1 − (p−1)/2^264 = 255/256 ≈ 0.99609375` — it fails to parse 255
  times out of 256. Scheme 3's ECDH leg must be simulated with a *real curve
  point* (free, since an honestly generated `epk` is recipient-independent),
  never with uniform bytes. Same class of error, 256 times more violent;
  `docs/research/xwing-hybrid-kem.md` records the X-Wing instance.

* `keyRestoration` — putting the honest key distribution back once the challenge
  ciphertext is key-independent. Bounded by the same primitive-idealization and
  key-hop content applied to a ciphertext-blind distinguisher; naming it
  separately keeps the encoding claim clean.

`keyRestoration` is no longer an opaque epsilon in the strongest in-tree
statement. `keyRestorationAdv` is a third explicit seeded-MLWE adversary, and
`keyRestoration_le_mlwe_add_keyIdealization` proves its bound by that advantage
plus `keyIdealization`. Consequently `sprAdv_le_three_mlwe` and its
ML-KEM-768 specialization `mlkem768_sprAdv_le_three_mlwe_compressed` state:

```text
SPR ≤ ε_prim + MLWE_key + MLWE_ciphertext
      + ε_encoding + MLWE_restore + ε_key-idealization.
```

This is not a two-MLWE theorem: the three epsilon terms retain exactly the
non-lattice claims that still require a ROM/PRF or encoding argument.

`mlkem768CompressedUniformCiphertext` is the simulator every ML-KEM-768
capstone now uses — it is the final ideal game's own `randCt` distribution.
`encodingRegularity_mlkem768CompressedUniformCiphertext` proves the resulting
encoding term is exactly zero, and
`mlkem768_sprAdv_le_three_mlwe_compressed` removes `ε_encoding` from the
concrete ML-KEM-768 bound.

There is deliberately no `mlkem768_sprAdv_le_three_mlwe` (the uniform-byte
specialization): with the constant encoding residual above it could only be
instantiated at `ε_encoding ≥ Θ(1)`, which states nothing. `mlkem768UniformCiphertext`
survives in `MLKEM.lean` purely so that its inadmissibility is documented next
to the definition.


`sprAdv_le_three_mlwe_hypotheses_inhabited` also witnesses that the generic
conditional theorem is non-vacuous: each residual bound can be the maximum of
its two Boolean-branch distances.

**Implicit rejection is irrelevant here.** SPR is a CPA-level notion: the
distinguisher gets two public keys and one ciphertext and no decapsulation
oracle, so `decapsInternal`, `jReject` and the `c = c'` re-encryption check never
appear in any game of the chain. The implicit-rejection caveat belongs to the
ANO-CCA lift (Maram–Xagawa), not to this file.

`ClosedUnlinkability.lean` proves the full composition:
`mlkem768_unlinkAdvantage_le_three_mlwe_compressed` chains the per-branch
SPR bound into `unlinkAdvantage_ofKEMFull_le_full_decomposition` against the
compressed-uniform simulator, so the ML-KEM-768 stealth unlinkability advantage
is bounded by the two hiding terms, key independence, both named
idealizations, and six seeded-MLWE advantages (keyHopAdv/ctHopAdv per branch,
keyRestorationAdv per restoration). The encoding term vanishes by
`encodingRegularity_mlkem768CompressedUniformCiphertext`.

`Scheme3.scheme3_unlinkAdvantage_le_of_sprTerms` is the ERC-8441 scheme-3
instance of the same shape: the four-term unlinkability bound with the
anonymity slot replaced by the SPR-decomposed form above.
