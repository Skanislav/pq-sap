# Decisions & Findings (ADR-style log)

Reading guide (2026-09-14): D-024/D-025 define the current key-exchange focus.
Earlier entries preserve dated research decisions and measurements. The
[current technical reference](TECHNICAL_SPEC.md) and [ERC evidence](ERC_EVIDENCE.md)
separate those from spending/tooling work. Detailed former technical sections
are retained in [Construction A](construction-a.md). The cohort's end-of-work
revision of the proposal, and the closure of its spend stretch goal, are D-038
(the proposal is revised into the retrospective; the spend stretch goal is closed).

Locked decisions and empirical findings for the post-quantum ERC-5564 stealth
address project. Each entry is dated and states the rationale so the reasoning
survives, not just the conclusion. Newest context wins; superseded entries are
marked.

Status legend: **LOCKED** (decided) · **FINDING** (measured/verified fact) ·
**OPEN** (owed to a later phase).

---

## D-001 — Key exchange is post-quantum; spending is configurable — **LOCKED**

The KEM (detection/viewing) **must** be post-quantum (ML-KEM); the spend
authorization is a configurable security level, not necessarily PQ.

**Why.** The two quantum threats are not equally urgent. Harvest-now-decrypt-later
(HNDL) attacks *confidentiality*: announcements are public and permanent, so a
classical key exchange can be broken retroactively to link every past payment to
its recipient. Spend authentication is a *live* threat — forging a signature needs
a quantum computer to exist *now*, and only touches funds still parked. Ethereum's
own roadmap states this directly: "in blockchains, this risk mainly affects
confidentiality, not ownership… recording transactions today does not enable
retroactive theft" (pq.ethereum.org, 2026-06-27), and lists "privacy-preserving
transaction systems" among the HNDL-sensitive categories — which is exactly where
stealth addresses sit. So ML-KEM detection is the urgent, non-negotiable core;
spend-side PQ is future-proofing.

## D-002 — Alignment with Ethereum's PQ roadmap — **FINDING**

pq.ethereum.org and ethereum.org/roadmap/security/quantum-resistance (April 2026)
designate **account abstraction** as the mechanism for the PQ signature
transition ("transition to quantum-safe authentication through account abstraction,
without a disruptive flag day"), with post-quantum signature schemes expected to
become available following the Hegotá hard fork and EIP-8141. Our ERC-4337
stealth-account spend path uses the same mechanism — the project maps onto the
official roadmap rather than beside it. The roadmap's execution milestone **J\***
is a **vector-math precompile** that will make on-chain lattice signature
verification cheap; the target is core PQ infrastructure by approximately 2029,
with full execution-layer migration extending beyond that. Application-layer
ZK-proof migration is **not** covered by the roadmap — the ZK direction here
(D-008) is genuinely novel territory.

**Watch item (2026-08-26):** the ACDE call on 2026-08-27 is expected to decide
between EIP-8141 and EIP-8130 for Hegotá account abstraction. Update this entry
and `plan.md` once the call minutes land.

## D-003 — Construction A (blinded ML-DSA) is the ownership mechanism — **LOCKED**

"Prove ownership from the main account" and "derive a per-address key" are the same
thing: the blinded ML-DSA signature is a proof of ownership derived from the master
key (producible only from `master_secret + shared_secret`), and blinding keeps the
per-address key statistically independent, so it doesn't link. You cannot spend from
your public EOA (links every stealth account) and you cannot skip derivation (that
*is* the unlinkability). What's optional is whether the derived key is PQ (D-001).
Default fresh error term `e'` per stealth key (closes the pq-sap v2 reused-`s2`
linkability vector).

## D-004 — Gas sponsoring via paymaster + lazy initCode — **LOCKED (design)**

The live demo pre-funded the stealth account with ETH so it could pay its own gas —
a UX burden and a linkability leak (the funding tx is visible). Fix: an ERC-4337
**paymaster** pays gas so the stealth account holds zero ETH, and `initCode` lets the
account **deploy-and-spend in one sponsored UserOp** submitted by a **bundler**. Then
the chain sees only: a bundler submitted a UserOp, a paymaster paid, a valid ML-DSA
signature authorized it — no funding tx, no main-EOA footprint. Caveat: the paymaster
must be neutral (third-party or indirectly funded), else it re-links.

## D-005 — ZKNOX account is limited to ONE large PQ key (EIP-3860) — **FINDING**

The ZKNOX ERC-4337 account bakes both public keys into constructor initcode. Measured:
account creationCode 4,705 B + two 22.4 kB ML-DSA keys as args = **49,729 B initcode,
over the EIP-3860 cap of 49,152 B by 577 B** → `CREATE2` reverts. The hybrid (ECDSA +
one ML-DSA) is 27,361 B and deploys fine. Consequence: a **dual-PQ** ZKNOX account
(two ML-DSA keys, no ECDSA) is **undeployable** on any post-Shanghai chain. The second
slot must be a small key. Genuine PQ-only via ZKNOX would need a compact second PQ
scheme (Falcon-512 pk ≈ 897 B) or an account that sets keys post-deploy.

## D-006 — ZKNOX verifier is hardcoded to level-2 Dilithium2 — **FINDING**

`ZKNOX_dilithium.verify` slices signatures at fixed Dilithium2 offsets:
`cTilde=32, z=2304, h=84` → 2,420-byte sig, 1,312-byte pk. Our scheme's default
**ML-DSA-65** (level 3) is `cTilde=48, z=3200, h=61` → 3,309-byte sig, 1,952-byte pk,
which does **not** fit those slices — the deployed verifier would reject it. The live
Sepolia spend therefore used a purpose-built **level-2 Dilithium2** blinded key
(~128-bit PQ, round-3 non-FIPS). Spending our default ML-DSA-65 key on-chain needs a
deployed ML-DSA-65 verifier, which does not exist on Sepolia. This is why the spec
stays parameter-agile; the blinding algebra itself is level-agnostic.

## D-007 — On-chain: cheap OR post-quantum, not both (today) — **FINDING**

Every cheap EVM verification primitive (BN254 pairing precompiles) is classical.
Measured/cited costs: PlonK/Groth16 verify <300k gas but **not** PQ; STARK (PQ-sound)
~5M gas; direct ML-DSA verify ~8M gas. Groth16 is the far-cheap, far-classical corner
— Vitalik's roadmap explicitly lists "application-layer ZK proofs (KZG or groth16)" as
quantum-vulnerable. **Wrapping a STARK in a SNARK for cheap on-chain verification
destroys its post-quantum soundness** (a16z: the wrap "destroys transparency and
post-quantum security"), because the on-chain verifier only checks the classical outer
proof. So a PQ-sound *statement* proven with a classical proof system is only
classically sound — the proof system, not the statement, sets the security. D-001's
"proof system is a detail of implementation" holds for *modularity*, never for
*security*.

## D-008 — ZK ownership proof: decode-in-reverse relation, pluggable backend — **LOCKED (direction)**

Prove control of a stealth address by proving the MLWE relation "I know short `(s, e)`
with `A·s + e = t (mod q)`" bound to the userOpHash — **not** a full ML-DSA signature.
This is the spec's own parsing trick (subtract with the secret, the small error falls
out) as a ZK statement. It skips SHAKE/rejection/hints and is dramatically cheaper
in-circuit. Binding the message makes it a lattice signature-of-knowledge (Dilithium-
*like*), so it needs its own security analysis — it does not inherit FIPS-204's.

**PoC built** (`noir/`, UltraHonk): proves + verifies end to end; **2,168,651 gates**
at full ML-DSA-65 (schoolbook), projecting to **~100–200k gates** with NTT-domain
convolution. Confirms the ownership statement is practical. But per D-007 the UltraHonk
backend is classical, so this PoC delivers Direction A (gas/privacy), not PQ soundness.

**Architecture:** define the relation, treat the proof backend as per-user config, and
surface each backend's concrete security/cost level. Genuine PQ soundness = a FRI/STARK
or lattice-SNARK backend (Noir's only PQ path today is Noirky2/Plonky2 — a fork,
u32-limited, no EVM verifier). The elegant end state is "lattice all the way down":
MLWE statement + a lattice ZK proof (LNP/LaBRADOR), PQ-sound and native — blocked only
by the absence of an on-chain EVM verifier.

## D-009 — Two scheme variants, stated with threat models — **LOCKED**

The spec ships two variants, not one, each honest about what it protects:

| Variant | Detection | Spend auth | On-chain cost | Protects |
|---|---|---|---|---|
| PQ-detect / classical-spend (pq-sap v1) | ML-KEM | secp256k1 EOA | cheap, today | privacy (HNDL) |
| Full PQ (construction A) | ML-KEM | blinded ML-DSA + 4337 | ~6M deploy + ~8M verify | privacy + long-term funds |
| ~~(Direction A) PQ-detect / ZK-spend~~ — **retired**, see below | ML-KEM | ZK ownership proof | ~300k verify (classical) | privacy; funds until QC |

Given D-001, the **PQ-detect core is the urgent, differentiated deliverable**; the
spend-side variants are future-proofing that ride the account-abstraction rails the EF
is building (D-002).

*Status (2026-10-29).* The third row is **retired**, not a live option: after D-024 the
address form is the commitment meta-address and the spend proof is whatever the account
bound to the commitment accepts, and D-025's browser preimage proof is explicitly not
PQ-sound. The C13 commit route (D-018) and the ML-DSA-44 committed-key route (D-027)
replaced it; `docs/SPENDING_RESEARCH.md` is the current map. D-024's format `0x02` also
supersedes this entry's "two variants" framing on the spend axis.

## D-010 — Three algebra invariants machine-checked (Lean items 1–3) — **FINDING**

`lean/PqStealth/Invariants.lean`, sorry-free, `lake build` green (2,717 jobs):

- **Widened-bound (item 1):** `cInfNorm_add_le` — centered infinity norm is
  sub-additive (via mathlib `natAbs_valMinAbs_add_le`); hence `blinded_norm_bound`
  (`s₁+s'` is 2η-bounded) and `beta_blinded_eq_two_beta` (β' = τ·2η = 2·β against
  VCVio's `beta`). Machine-checks the D-006-adjacent spec finding.
- **Ownership↔signing (item 2):** `ownership_iff_signing` — the MLWE relation the
  Noir circuit (D-008) proves is definitionally signing-key possession;
  `blinded_is_ownership_witness` derives the witness from the correctness identity.
  Formally ties the ZK PoC to the scheme.
- **Encoding (item 3):** `stealth_pk_roundtrips` (via VCVio's encoding `Laws`) and
  `meta_address_roundtrips` (the wrapper roundtrips whenever inner packing does).

## D-012 — Discovery-only scope with ZK spend decouples the KEM; lattice wins discovery on decaps — **FINDING / stretch**

Reframe (2026-07-29): the scheme's core is **discovery/detection**; spending is
a **ZK ownership proof** (D-008), not a blinded ML-DSA signature. Two
consequences, the second measured in `benchmarks/discovery_kem_bench.py`:

- **The KEM is decoupled from spend.** Construction A's key-homomorphism
  requirement (D-003) is what locked us to lattices; with ZK-spend it's gone,
  so discovery can use any PQ KEM/NIKE, chosen on scan speed + footprint +
  assumption. The ownership statement need not be MLWE either — a hash-preimage
  in a FRI/STARK is PQ-sound from hashes alone (D-007), so the scheme *can* be
  lattice-free end to end if desired.
- **ZK-spend shrinks the meta-address by itself.** It sheds the 4,416-B
  full-precision ML-DSA `t`; meta-address becomes `version + 32-B commitment +
  KEM pk`. ML-KEM-768: **5,633 B → 1,217 B (4.6×)**, before touching the KEM.
  Softens the D-011 ~61× meta-address registration finding substantially.
- **Lattice still wins *discovery*, on decaps.** A scanner decaps every
  announcement, so decaps latency is the scan bottleneck. Measured spread
  ~1,570×: ML-KEM-512 0.011 ms → Classic-McEliece 17.9 ms; every code decoder
  (HQC 2.5, BIKE 5.2, McEliece 17.9 ms) is a scanning tax, and even NTRU
  (sntrup761 0.147 ms) is ~8× slower than Module-LWE. So the lattice choice for
  discovery holds up on performance, independent of standardization.
- **Footprint outliers.** Classic-McEliece inverts it (261 kB pk kills the
  meta-address, but 96-B ct → cheapest announcement 28k gas). CSIDH (isogeny
  NIKE, not in liboqs; ~64-B keys, ~80 ms/op, contested params) would give a
  97-B meta-address — the one real footprint alternative, at a speed/assumption
  cost. Practical shortlist: **ML-KEM (default) or CSIDH (footprint play)**.
- **Matched-level sweep update (2026-08-01, full design space at L1+L3):**
  **NTRU is the one genuinely competitive alternative** — the earlier
  sntrup761-only row (8× slower) understated it. At matched L3,
  NTRU-HPS-2048-677 scans 80k in 4.2 s (3× ML-KEM, usable) with a *smaller*
  footprint than ML-KEM (930-B pk, 61,680-gas announcement, ~9% cheaper);
  NTRU-HRSS-701 is equivalent. Code KEMs are disqualifying at L3 (HQC-3
  9.5 min, BIKE-L3 21.5 min, McEliece-460896 58 min per 80k; spread ~3,770×).
  Shortlist becomes: **ML-KEM (default), NTRU (credible hedge with real
  numbers), CSIDH (footprint-only, low-volume recipients)**. Frodo at L3 is
  a 15.7 kB meta-address and 60 s scans — the conservative-assumption tax,
  quantified.

Status (2026-08-26): parked as **future work**. The exact ZK-spend
address-binding that lets the meta-address drop the `t` is unproven, so the
compact `version ‖ commitment ‖ ek` format is not normative for this ERC. The
Lean roundtrip for that format stays in `Invariants.lean` as a documented
variant.

## D-013 — Security games machine-checked in VCVio; the reduction skeleton is complete — **FINDING**

The security analysis's game layer is now formalized in Lean on VCVio
(2026-07-31, five new modules in `lean/PqStealth/`, all sorry-free, full
`lake build` green at 2,762 jobs, every theorem depending only on the three
standard axioms). This extends the plan's "Lean = algebra only" scope to
*game definitions + structural reductions*; the computational assumptions at
the bottom remain paper-level, exactly as scoped.

**The proved chain.** With the announcement modelled faithfully as
`(ciphertext, aux(sharedSecret))` — view tag and stealth address included:

```
unlinkability ≤ ssHidingTrue + (sprTrue + sprFalse) + ssHidingFalse   [Lean]
  ssHiding  = KEM IND-CPA (real-or-random)  → MLWE  [Lean bridge + VCVio]
  SPR       ≤ epsilonPrim + 3 seeded-MLWE advantages + epsilonEnc  (SPRTwoHop.lean)
  spend     ≤ relatedSpendAdvantage_le_mul  (SpendSecurity.lean)
spend forgery ≤ MSIS  (honest witness always valid)                   [Lean]
all of it instantiated on VCVio's concrete ML-KEM                     [Lean]
```

Key findings along the way:

- **Unlinkability is KEM *anonymity* (key privacy), not IND-CCA** — the hidden
  bit picks the recipient, not the message. VCVio (and FIPS 203's own proof
  chain) stops at IND-CCA; anonymity is absent. That gap is the novel piece.
- **VCVio already ships the assumption layer definitions**: `LearningWithErrors`
  (LWE/MLWE, decision + search), `ShortIntegerSolution` (MSIS +
  SelfTargetMSIS), and a `K-PKE IND-CPA ≤ MLWE` lemma. The latter is a
  `sorry` placeholder at the pinned VCVio commit — see `lean/README.md` and
  `lean/PqStealth/MLKEM.lean`. No new MLWE formalization was needed for our
  reductions to land on VCVio's definitions. (Their `ind_cca_security` is
  also a self-flagged placeholder; we do not lean on it.)
- **The tag/address caveat is a theorem, not a hope**: the auxiliary data
  hides the recipient *exactly insofar as* the shared secret is pseudorandom
  (`unlinkAdvantage_ofKEMFull_le`, proved via triangle inequality over
  real-vs-random-key intermediate games).
- **The open arrow is structured**: `anonymity ≤ SPR(b=1) + SPR(b=0)` is
  proved (GMP/Maram–Xagawa route); what remains is `SPR(K-PKE) ≤ 2·MLWE` —
  key hop (`t = A·s+e` → uniform) then ciphertext hop (`(u,v)` is an MLWE
  sample over `[A|t]`) — plus the ANO-CCA lift through the implicit-rejection
  FO transform. Both are documented in `AnonymityFromSPR.lean`.

Module map (`lean/PqStealth/`): `Games` (StealthScheme + unlinkability game),
`KEMAnonymity` (anonymity game, `ofKEM`/`ofKEMFull`, the bound),
`SharedSecretHiding` (hiding = real-or-random bias, typed IND-CPA reduction
adversaries), `MLKEMInstance` (bridge to VCVio's concrete ML-KEM),
`AnonymityFromSPR` (SPR games + full decomposition capstone),
`Ownership` (spend forgery as VCVio `SIS.Problem`, honest-witness validity).

**Update (2026-08-26).** The game layer expanded from the original five
modules to 18 content modules plus the root and `Axioms.lean`; `lake build`
green and sorry-free. That round added `MultiUnlink`, `MultiRecipient`,
`KEMAnonymity`, `ConstructionA`, `BlindingROM`, `ROMUpToBad`,
`SharedSecretHiding`, `AnonymityFromSPR`, `MLKEM`, `SPRTwoHop`, `Ownership`,
`Soundness`, `DKSAPOracle`, `Controls` and `Demo`, and the renamed theorems.
A `sorry` under any headline theorem's dependency cone turns the axiom guard
into a compile error. A full module map and the iteration queue live in
`docs/lean-iterations.md`.

**Update (2026-08-27).** Added `Soundness.UniformCoordinate` with `card_fiber_eval'`
and `probOutput_map_get_uniformSample_vector`: a coordinate projection of a uniform
vector is uniform, giving a generic `1/|α|` view-tag fallback when the tag is a direct
function of a vector-shaped shared secret. `Axioms.lean` froze **118**
`#print axioms` blocks at that point. Full `lake build` green and sorry-free.

**Update (2026-09-01).** Closed the four remaining Construction A gaps:
widened-signature leakage (`WidenedSigning.lean`, acceptance probability
`(1047791/1048576)^1280` for ML-DSA-65); ROM bad-query bound for the address hash
(`BlindingROM.lean` + `BlindingEntropy.lean`, `blindBadProb_le_queryBound`);
SPR-to-MLWE/ANO-CCA (`SPRTwoHop.lean`, `sprAdv_le_mlwe` with three named
seeded-MLWE advantages plus `epsilonPrim`/`epsilonEnc`, and ANO-CCA kept as a
separate literature note); and related-key spend extraction
(`SpendSecurity.lean`, `ConstructionASecurity.lean`). Added D-021 selecting
Construction A and rejecting Construction B for the ERC-5564 sender-address
flow. The headline theorems temporarily carried `sorryAx` for the proof
obligations scheduled in `docs/lean-iterations.md`.

**Update (2026-09-02).** All of those obligations are discharged; `lean/PqStealth/` is sorry-free
again and every new theorem is guarded. Along the way several of the frozen statements turned out
to be false or vacuous and were corrected rather than proven: the widened-signing mask was ring-uniform
(now a FIPS 204 cube sampler), the widened key relation lacked the public-key identity and the `r₀`
gate was too narrow for a `2η`-short `s₂`, the key-restoration game identities were swapped, the
related-key spend game was a unit stub with advantage `0` (now a real search-witness game with a
proven `q`-fold offset-subtraction reduction), the ROM bad-query bound had no query bound on the
adversary, and the ML-DSA point-mass bound was unprovable for an opaque `Prims`. See
`docs/construction-a-security.md` for the current statements and their hypotheses.

**Current guard count (2026-12-03).** `Axioms.lean` freezes **230**
`#guard_msgs … in #print axioms …` blocks (counted: 229 lines; the file's 230th
`#guard_msgs` is the module-docstring mention). The counts in the dated updates above
are the totals at that date; the file is the ground truth and `lake build` is the
check that they all still pass.

## D-014 — Spend and registry authentication standardize on ERC-7913 signers — **LOCKED (interim; re-scoped by D-020)**

*Scope update (2026-08-31):* with EIP-8141 frame transactions SFI'd for
Hegotá, ERC-7913 is the **interim** spend/registry encoding (pre-Hegotá
chains and L2s without type `0x06`), not the destination — see D-020. The
measurements and the EIP-3860 finding below stand.

*Scope update (2026-09-28, user, after the ethresear.ch discussion
"PQ anonymity for stealth address protocol"):* the **ERC-6538 registry is out
of scope for the proposal.** The registry-authentication ratchet recommended
below (an ERC-7913-authorized update path so the old ecrecover key cannot
overwrite a PQ meta-address) is withdrawn from the ERC text: binding a PQ key
to a registry entry that is still governed by ecrecover does not close the
overwrite hole, and fixing the registry is a separate contract with its own
migration. Meta-addresses are distributed through naming services (ENS and
the `.gwei`/`.wei` names the demo already uses) or shared off chain; a wallet
may still read ERC-6538 as one source among others but the proposal makes no
claim about it. The ERC-5564 announcer stays in scope. Follow-up in issue #36.

ERC-7913 (Signature Verifiers, Final 2025) represents a signer as the byte
string `verifier || key` and checks it via
`IERC7913SignatureVerifier(verifier).verify(key, bytes32 hash, signature) → 0x024ad318`;
an empty key falls back to ERC-1271/ecrecover. Decision (2026-08-10): the
spend route and the registry-authentication recommendation in the ERC draft
are expressed in this encoding — informative in the draft (`requires` stays
`5564, 6538`), demonstrated in `js-client/test/e2e-7913.test.ts`.

**Why.** One shared stateless verifier serves every stealth account, so the
per-account cost collapses to storing signer bytes; both spend modes fit the
same interface (blinded ML-DSA signature with `key` = stealth pk, or the
D-012 ZK ownership proof with `key` = the 32 B commitment); and the empty-key
fallback makes the hybrid ECDSA-co-signer account (D-002's AA migration rail)
a configuration, not a custom contract. It is also the standardized remedy
for the ERC-6538 overwrite hole our draft flags: registries accepting
ERC-7913 authorization from the registered PQ key turn TOFU-plus-PoP into an
enforceable update ratchet.

**Upstream finding.** ZKNOX's ETHDILITHIUM at HEAD (`df999ed`) is already
ERC-7913-native: `ZKNOX_dilithium`/`ZKNOX_ethdilithium` implement
`IERC7913SignatureVerifier`, `setKey` is **removed**, and `key` is a 20-byte
pointer to a `PKContract` (SSTORE2, `getPublicKey()`), so a full signer is
**40 bytes**. The Sepolia-deployed v0.0.10 (`0x092c…21ef`) predates this and
still uses the `setKey` flow. OpenZeppelin mainline 5.5.0 ships the account
side (`SignerERC7913`, `MultiSignerERC7913{,Weighted}`, `ERC7913Utils`) plus
P256/RSA/WebAuthn verifiers — no PQ verifier among them.

**What this dissolves.** D-005's EIP-3860 wall was an artifact of baking
keys into initcode (49,729 B > 49,152 B cap). With signer bytes in storage
and keys behind pointers, account initcode is small regardless of how many
PQ keys the account holds; dual-PQ accounts stop being undeployable.

**Measured (e2e-7913, anvil, 2026-08-10).** Account initcode **2,952 B**
(cap 49,152 B), account deploy **620,750** gas (vs 6.17 M via the old
factory+embedded-key route); PKContract deploy **5,324,168** gas (the 22.4 kB
expanded pk, one-time per stealth key, replaces the deployed v0.0.10's 5.2 M
`setKey`); ERC-7913 verify **~14.97 M** gas — *higher* than the old ~8.15 M
because df999ed stores `t1` plain and recomputes `NTT(t1·2^d)` inside every
`verify` (work the old flow did once at key-setup time). ERC-7913 is an
interface, not an accelerator, and this revision trades per-verify gas for
cheaper storage.

**Caveats.** The deployed verifier profile is still level-2 round-3
Dilithium, not ML-DSA-65 (D-006); the pythonref at df999ed hardwires
`pk_for_eth` to the keccak-PRNG variant, so the fixture generator inlines the
SHAKE/NIST expansion (plain `t1`); and the 3-arg `verify` forces an empty
FIPS 204 context (`M' = 0x00 || 0x00 || m`, `m` a bytes32), so PoP-style ctx
binding must move into the signed hash or a wrapper verifier.

**Open.** No published *stateless raw-key* ML-DSA-65 ERC-7913 verifier
exists anywhere (pk in calldata, no PKContract) — an unclaimed deliverable.
A ctx-binding PoP wrapper verifier and registry-v2 contract changes are
likewise deferred.

## D-015 — Hash policy: standard hashes everywhere, no arithmetization-oriented hash — **LOCKED**

Decision (2026-08-15): every hash site in the discovery design uses standard
bit-oriented hashes — **SHA-256 normative** for tag chains, announcement
accumulators and completeness proofs (EIP-8304-aligned); **SHAKE256 unchanged**
for KEM-side KDF/domain separation (FIPS 203/204 stack); BLAKE3/BLAKE2s
permitted as prover- or indexer-internal choices. No arithmetization-oriented
hash (Poseidon/Poseidon2, Vision Mark-32, Skyscraper, Monolith, Grøstl, …)
anywhere, including the circuit-heavy spend-membership path. The dual-root
accumulator of the 2026-08-05 discovery memo is dropped.

**Why.** Trigger: 2026-08-13, the EF announced it is abandoning Poseidon for
L1 ("pivoting to SHA or BLAKE", J. Drake — "the key was not SNARK-friendly
hashes, but hash-friendly SNARKs"). Two legs, both load-bearing for us:
(1) Flock-class binary-field provers (Flock eprint 2026/1329; Binius64;
binary GKR) collapsed the ~100× in-circuit penalty for standard hashes to a
single-digit per-core factor (82k BLAKE3 / 42k SHA-256 compressions/s on one
M4 Max core; 660k BLAKE3/s on 10 cores), removing Poseidon2's only advantage;
(2) the Poseidon Cryptanalysis Initiative's 2026 results (full-round CICO-2
on the KoalaBear instance via Slipway eprint 2026/1579; collision prize
paused 2026-08-01) plus resultant/FreeLunch attacks across the wider AO-hash
family (Griffin/Anemoi/Arion variants, a Rescue set — eprint 2025/259) make
any AO hash a research liability. Poseidon2 was never normative here, so this
resolves the "monitored risk" of D-013-era docs at zero code cost and makes
the discovery pipeline single-hash-family, PQ-sound from standard hashes
alone — the same assumption set lean Ethereum converges on. Full analysis:
`docs/research/hash-migration-blake2-binius.md`.

## D-016 — Hash-based commitments cannot replace the discovery KEM; the lattice (or another structured PQ KEM) is load-bearing — **FINDING**

Question (2026-08-25): can a SHA-256 / BLAKE3 commitment scheme stand in for
ML-KEM so the scheme needs no lattice assumption? Answer: **no, by theorem**,
and the argument for a structured assumption in discovery is closed.

- **Wrong shape.** A commitment's opening stays with the committer; a
  discovery step needs the *recipient* to recover a secret from a message the
  *sender* built from public data alone — a trapdoor, i.e. public-key
  structure. Any hash-only protocol is a random-oracle key exchange, and those
  are capped: n honest queries ⇒ O(n²)-query break (Barak–Mahmoody CRYPTO'09,
  tightening Impagliazzo–Rudich STOC'89); Merkle puzzles already sit at the cap.
  The cap is about the access model, so SHA-256 vs BLAKE3 is irrelevant to it.
- **Quantum makes it worse, not better.** Against a quantum eavesdropper
  Merkle's scheme with classical parties has **no gap** (Grover); the best
  known classical-party hash-only family only approaches n^{3/2}
  (Brassard–Høyer–Kalach–Kaplan–Laplante–Salvail CRYPTO'11). Hash-only key
  exchange is the one KEX family that gets *less* secure post-quantum.
- **Measured (`benchmarks/hash_kex_bench.py`, 2026-08-25).** Classical-attacker
  2^128 needs 2^64 hashes per party and a **738 EB** recipient key; even a
  2^80 budget (~17 min of the 2026 Bitcoin network) needs a 44 TB key and 64
  GPU-s per payment, with zero quantum security. ML-KEM-768: 1,184-B key,
  17.2 µs decaps, 67,700 gas, L3 against both. Scan-side hashing is 0.3–1.7 µs
  per announcement — the hash choice moves scan time <5%; the KEM decides it.
- **What hashes legitimately do.** (a) *Amortize* the KEM: pre-shared-secret
  tag chains (our §2.2 design, SHA-256 per D-015) pay the 1,088-B ciphertext
  once per relationship; the root secret still needs one PQ handshake — or an
  out-of-band channel, which is the honest "hash-only end to end" opt-out for
  pairs that have one. (b) Own spend/KDF/tags (D-008/D-012/D-015). A published
  one-time-address list is hash-only but has no unlinkability — not a stealth
  address.
- **The real comparison is ML-KEM vs structured non-lattice KEMs** (D-012):
  HQC (NIST backup, 2025-03-11; 2,241/4,433 B at L1, 2.37 ms decaps, 190 s
  per 80k scan, 201k-gas announcement), NTRU, Frodo, McEliece, CSIDH. ML-KEM
  wins on decaps and footprint. The assumption-diversity hedge, if wanted, is
  an **optional hybrid ML-KEM‖HQC parameter set** (additive cost, secure if
  either holds), not a hash construction.

Follow-ups: one Rationale sentence in the ERC citing Barak–Mahmoody so "why not
hashes" stays closed; permit out-of-band `cs` for tag chains; decide whether
to offer the hybrid set (→ resolved in D-017: yes, and it is X-Wing, not
ML-KEM‖HQC). Full analysis: `docs/research/hash-based-key-exchange.md`.

## D-017 — Optional PQ/T hybrid parameter set: X-Wing replaces NTRU/HQC as the named hedge; default stays ML-KEM-768 — **LOCKED**

Question (2026-08-27): should the ERC offer a hybrid (PQ/T) discovery-KEM
parameter set against a *classical* break of Module-LWE, and which one?
Decision (user, 2026-08-27): **yes, as optional** — X-Wing
(X25519 + ML-KEM-768, bit-identical to CFRG's MLKEM768-X25519). The default
set is unchanged.

- **Best-value second assumption, measured** (`benchmarks/xwing_bench.py`,
  validated against the official draft test vectors byte-identically):
  hybrid decaps 48 µs (ML-KEM 17.2 + native X25519 30.2 + SHA3-256 0.6) →
  3.84 s per 80k scan — a 2.8× tax that is still *faster than every
  non-MLWE family we measured*, including the previous NTRU hedge
  (NTRU-HPS-2048-677: 4.19 s). Footprint: pk 1,216 B (+32), ct 1,120 B
  (+32, announce ≈ +1.8% gas at the EIP-7623 floor), decapsulation key =
  one 32-byte seed. The classical leg dominates the hybrid's scan cost —
  X25519 is ~1.8× the ML-KEM decapsulation.
- **Honest security scope (the reason the pitch must be worded carefully).**
  For parallel hybrids, ciphertext ANONYMITY is an AND of the components
  (both ciphertexts are visible), unlike IND-CCA's OR — stated explicitly
  in Bao–Pan, "Anonymity of X-Wing and its Variants" (PKC 2026, eprint
  2026/396), the first anonymity analysis of X-Wing. The X25519 ciphertext
  is an ephemeral public key — unconditionally weakly anonymous, an
  anonymity free-rider — so X-Wing's anonymity *equals ML-KEM's, full
  stop*. Consequence for us: the hybrid hedges the **shared-secret-hiding
  terms** of the Lean decomposition (view tag + derived stealth address
  become "MLWE OR strong-DH", per X-Wing's IND-CCA theorems, eprint
  2024/039) but **not the SPR/anonymity term** — announcement↔meta-address
  unlinkability keeps its single point of failure in ML-KEM ciphertext
  anonymity. Not "DKSAP-grade privacy if lattices fall." Against the HNDL
  quantum adversary the hybrid is exactly neutral (Shor kills the X25519
  leg; degrades to the default scheme).
- **Why X-Wing and not ML-KEM‖HQC** (corrects D-016's closing suggestion):
  the QSF combiner shape requires the PQ leg to be C2PRI (ciphertext
  second-preimage resistant), which **HQC fails** (Starfighters, eprint
  2025/1397; Krämer et al. 2025/1416) — HQC cannot be the second leg of an
  X-Wing-style combiner, on top of its 138× scan tax. NTRU keeps only a
  footprint edge and has no combiner spec, no anonymity analysis, and
  slower scans.
- **Standards/deployment footing**: draft-connolly-cfrg-xwing-kem-10 (not
  an RFC), but bit-identical MLKEM768-X25519 sits in
  draft-irtf-cfrg-concrete-hybrid-kems and draft-ietf-hpke-pq (IANA HPKE
  KEM 0x647a); Apple CryptoKit ships it (iOS/macOS 26); BoringSSL, CIRCL,
  filippo.io, RustCrypto, libcrux implement it; NIST SP 800-227 (final,
  2025-09) blesses the combiner shape. Not in liboqs/OpenSSL — irrelevant
  to us; both our stacks compose it from parts we already carry.
- **Normative consequences imported into the ERC**: hybrid meta-address
  version `0x02` with the 1,216-B X-Wing encapsulation key *(superseded:
  D-024 assigned `0x02` to the commitment form, and D-028 makes the version
  byte name the layout — `0x01` Construction A, `0x02` commitment — with the
  KEM typed by total length, so X-Wing needs no version byte of its own; the
  hybrid itself remains unimplemented, issue #37)*;
  `ephemeralPubKey` = 1,120-B X-Wing ciphertext; the decapsulation key
  MUST be stored/exchanged only as the 32-byte seed (X-Wing's
  MAL-BIND-K-{PK,CT} properties fail for expanded keys — Schmieg, eprint
  2024/523); the ML-KEM encapsulation-key check MUST run (X-Wing draft
  §Encapsulation). Everything downstream of `ss` (blinding derivation,
  view tag, scanning) is unchanged.
- OR-anonymity hybrids exist (nested/obfuscated combiner, Günther et al.
  CRYPTO 2025, eprint 2025/408: Elligator/Kemeleon encodings) but are
  research-grade with no spec — documented, not offered.

Follow-ups: add the hybrid vectors to the conformance set when the set is
implemented; Lean instantiation note — an SPR simulator for the X25519
component must sample a random *curve point*, not uniform bytes (curve
membership is distinguishable at ~1/2). Full analysis:
`docs/research/xwing-hybrid-kem.md`.

## D-018 — SPHINCS- C13 (hash-based) as an ERC-7913 spend signer: Verity-verified verifier vendored, two signer forms, spend-time linkability stated — **FINDING / option**

Question (2026-08-27, user): implement the Verity Labs SPHINCS- verifier
(https://veritylabs.dev/research/sphincs-minus-verifier) for spending.
Done (branch `worktree-sphincs-minus`): what was vendored, what it costs,
and where a hash-based key can honestly sit in this scheme.
*(Scope update 2026-08-31, D-020: the ERC-7913 wrapper is the interim
carrier; under EIP-8141 the same C13 verifier is called from the account's
VERIFY frame code. The commitment construction and the linkability finding
are carrier-independent and stand.)*

- **What was vendored.** `lfglabs-dev/SPHINCS-` `src/SPHINCs-C13Asm.sol`
  @ `2a40d0a` — byte-identical, sha256 recorded in
  `js-client/contracts/src/vendor/sphincs-minus/VENDORED_REV.txt` (the
  write-up prints the commit hash with a typo in its tail; the repo's HEAD
  is the object we pin). SPHINCS+ "+C" variant (WOTS+C / FORS+C grinding,
  ePrint 2025/2203): n=16, h=22, d=2, a=19, k=7, w=8, l=43, target sum 208,
  keccak256 over the FIPS 205 §11.2.2 uncompressed ADRS, 3,688-B signature,
  128-bit up to a 2^22-signatures-per-key cap (upstream's table). Verity
  Labs' Lean refinement (`c13_refines_spec`: EVM model → `verifyBytes` →
  `verifyParsed`; `propext`/`Classical.choice`/`Quot.sound` plus the
  residual assembly bridges in their AXIOMS.md) covers exactly this file.
  Compiled under upstream's settings (via-IR, 200 runs) through a per-path
  `compilation_restrictions` profile; nothing else in the tree changes
  profile. Upstream posture: research prototype, not audited; its own
  agent-assisted review flags a public-grindable message randomizer `R`
  (the few-time bound is unproven in-repo). Not FIPS 205.
- **Two ERC-7913 signers** (`js-client/contracts/src/SphincsC13Signer7913.sol`),
  both stateless, 52-byte signer strings (`verifier || key`), never
  reverting on well-typed input (lengths checked, key words built
  top-aligned so the verifier's two revert paths are unreachable; every
  soundness failure is a uniform `0xffffffff`):
  - **raw key**: `key = pkSeed[0:16] || pkRoot[0:16]`, `sig` = the 3,688-B
    C13 signature. For keys that are public anyway — the D-014 registry-
    authentication ratchet, an account co-signer / recovery key, or the
    key behind a D-012 ZK-bound stealth address.
  - **commit**: `key = keccak256("pq-stealth/sphincs-c13/commit/v0" || pk || opener)`,
    `sig = pk || opener || c13sig` (3,752 B),
    `opener = SHA-256("pq-stealth/sphincs-c13/open/v0" || ss)` (a
    derivative of the shared secret, never `ss` itself, so opening leaks
    no view-tag material). This is the form that gives a hash-based key a
    **sender-derivable** stealth address: the sender knows `pk` (a
    hash-based-spend meta-address would carry the 32-B key) and `ss`, so
    it can form the commitment → account initcode → CREATE2 address.
- **Measured (anvil, `npm run e2e-7913-sphincs`, 2026-08-27).** Verifier
  deploy 310,750 gas; raw C13 `verify` ≈ **188,092** tx-level (upstream's
  Sepolia figure: 188,278 — the vendored bytecode behaves as documented);
  ERC-7913 raw-key wrapper ≈ 194,768; commit form ≈ 196,973; account
  deploy 620,894 (initcode ≈ 2,984 B). Against the ML-DSA ERC-7913 route
  (D-014, ≈ 14.97 M): **≈ 77× cheaper per verify**, and no PKContract
  (the 5.3 M one-time key deploy disappears — the key is 32 bytes in the
  signer string). Signature 3,688 B vs 3,309 B (+11 %); signer 52 B vs 40 B.
- **The finding that governs placement.** Hash-based keys have no key
  homomorphism, so the sender cannot derive a per-payment public key
  (D-016; `hash-based-key-exchange.md` row B). The commit form recovers
  sender-side address derivation, but a spend *opens* the commitment on
  chain: `pk` is the recipient's registered key, so from the first spend
  every **spent** address of that recipient is linkable to the recipient
  (unspent addresses stay unlinkable — `ss` is 256 bits of KEM output and
  the commitment hides). Blinded ML-DSA has no such identifying event.
  *(Correction 2026-09-22, D-027: that last sentence holds only while no
  blinded stealth public key is revealed. `stealth_pk = pack_pk(rho, t1')`
  carries the recipient's meta-address `rho` verbatim, so any route that
  discloses the full key — an on-chain ML-DSA verify, a `PKContract`, a
  pointer-signature key table — is an identifying event for Construction A
  too; see `python/tests/test_construction_a_rho.py`.)*
  So SPHINCS- is the right spend signer for (a) registry authentication,
  (b) co-signer / recovery, (c) the key *behind* a D-012 ZK ownership
  proof — where a keccak/hash-preimage STARK is what makes the spend side
  lattice-free end to end — and (d) a documented **linkable-on-spend
  option** for users who take ≈ 77× cheaper spends over spend-time
  unlinkability. It is not a replacement for construction A as the
  default. The ERC draft's informative spend section now says this.
- **Conventions and reproducibility.** Byte conventions live in
  `js-client/src/sphincs.ts` and `python/scripts/sphincs_c13_7913_demo.py`
  (fixture generator: a real ML-KEM-768 exchange with fixed seeds, the
  recipient's C13 seed material = `SHA-256("pq-stealth/sphincs-c13/keygen/v0" || spend_seed)`
  fed to upstream's Rust `signer-c13 keygen` (0.2 s) and `sign-with`;
  the R / counter grinds are deterministic in `sk_seed`, verified
  byte-identical on re-run). The e2e re-derives opener and commitment in
  TypeScript, asserts equality with the fixture and with the contract's
  `commitment()`, and runs the negative cases (wrong hash, tampered `R`,
  tampered auth path, short sig, wrong root, wrong key length, wrong
  opener, cross-form signatures) expecting `0xffffffff`, never a revert.
- **Caveats carried.** One C13 key across all of a recipient's stealth
  addresses draws on one 2^22 budget — a wallet MUST count signatures;
  the bare ERC-7913 `verify` has no ctx (as in D-014, PoP binding goes in
  the hash); H_msg takes the 32-byte hash directly (no envelope); the
  Verity proof is of the Solidity/Yul model, not of solc's output.

- **Pointer-signature form (same day, user: "pack the key as ecrecover").**
  Because the C13 key is one word, the `(v, r, s)` pointer trick of
  `docs/pointer-signatures-poc.md` needs no key table: `v = 0x52`, `r` = the
  key, `s` = signature index → address `keccak256(r)[12:]`; `v = 0x53`,
  `r` = the commitment above → a stealth address in plain address shape
  that the sender computes without any account. Measured
  (`npm run e2e-pointer-sig`): `withdrawWithSig` 0x52 **182,799** / 0x53
  183,237 vs classic 92,555 (2.0×) and ML-DSA `recover` ≈ 15.19 M;
  publishing the signature ≈ 0.9 M. **Constraint stated late and now
  written into the POC doc:** `recover` authorizes spends *inside adopting
  contracts*; `keccak256(r)[12:]` cannot hold ETH or tokens itself, so this
  is a spend-authorization shim for value already held by pointer-aware
  contracts, not a stealth-receive mechanism — an ERC-5564 payment to a
  bare address still needs the CREATE2 account route. The user reads the
  spend-time linkability as a feature (the spend is an explicit, auditable
  identification event) rather than a defect; recorded as such.

Follow-ups: a meta-address version carrying the 32-B C13 key (hash-based-
spend variant); link the Lean side — Verified-zkEVM/VCVio main ships a
pure-Lean C13 (`HashSig/SLHDSA/C13`) with a KAT against this very verifier,
which would let `lean/` state the spend-side assumption as a hash-only
EUF-CMA term; decide whether the linkable-on-spend option is offered in
the ERC beyond the informative paragraph.

## D-020 — Spend targets EIP-8141 frame transactions; ERC-7913/ERC-4337 become the interim route — **LOCKED**

Decision (2026-08-31, user): stop designing the spend path around ERC-7913
signer contracts and ERC-4337 accounts as the destination. EIP-8141
("Frame Transactions", tx type `0x06`) was moved from CFI to **SFI for
Hegotá** on ACDE #244 (2026-08-27), so protocol-native account abstraction
is the scheduled substrate and the spend design is expressed against it.
(D-019 is allocated on the tagchain branch — SHAKE256 tag chains.)

**What EIP-8141 gives this scheme natively.** A frame transaction splits
into VERIFY frames (read-only validation run as the sender) and EXECUTE
frames; the account is literally an address with code, and validation is
arbitrary EVM code ending in `APPROVE` (opcode `0xaa`). The pieces that map
onto our stack:

- **Signature carriage.** The `ARBITRARY (0x0)` signature scheme carries
  the PQ signature in the transaction's `signatures` array (100 gas
  intrinsic; raw bytes are EVM-introspectable via `SIGDATACOPY` *only* for
  arbitrary-scheme entries). The account's VERIFY code calls the same
  vendored verifiers we already measure — `SPHINCs-C13Asm` or
  ETHDILITHIUM — directly. The ERC-7913 `verifier || key` indirection
  stops being load-bearing; the verifiers survive as libraries.
- **Counterfactual receive.** The mempool-recognized validation prefix
  `[deploy, self_verify]` deploys the account at `tx.sender` in the same
  transaction (deterministic factory, e.g. the EIP-7997 predeploy) — the
  announced stealth address is the counterfactual frame-tx account
  address. This replaces the CREATE2 + EntryPoint + bundler dance;
  `ENTRY_POINT (0xaa)` is a protocol constant, not deployed code.
- **Native sponsorship.** `[deploy, only_verify, pay]` is a recognized
  prefix: a paymaster frame pays gas so the stealth account spends only
  the value it holds. This natively removes both the AA21-prefund problem
  and the privacy leak of funding gas from a linkable EOA — the whole
  reason the Pimlico integration exists.

**What survives from D-014/D-018.** The EIP-3860 lesson stands (keys never
go in initcode; the deploy frame stays small, key or pointer in account
state). The D-018 commit-signer construction and its linkable-on-spend
trade-off are unchanged — they are about key derivation, not the account
standard. ERC-7913/4337 remain the *interim* route: chains before Hegotá,
and L2s that do not adopt type `0x06`. D-014 is re-scoped accordingly.

**The new hard constraint — validation gas.** Public-mempool admission
simulates the validation prefix under `MAX_VERIFY_GAS = 100,000` execution
gas (500,000 state gas), with storage reads limited to the sender.
Measured against that budget: C13 verify is 188,092 gas tx-level (≈166k
net of intrinsic + calldata) — **even the cheapest PQ verifier we have
does not fit the default mempool prefix**, and ML-DSA at ~15 M is out by
two orders of magnitude. Protocol-validated schemes exist for SECP256K1
(2,800 gas) and P256 (6,700 gas) but no PQ scheme has an identifier.
Consequences: (a) near-term PQ frame-tx spends ride builder/private
inclusion, not the public mempool; (b) **WG feedback item the user can
bring**: a protocol-validated PQ signature id (SLH-DSA/ML-DSA) or a
raised/negotiable verify budget is what makes PQ stealth spends
first-class citizens of the `0x06` mempool. Also to check against the
final spec: whether `EXTCODECOPY` of an immutable key blob at another
address (the SSTORE2/PKContract pattern) is admissible in the validation
prefix, or whether key material must live in the sender's own code/storage.

**Repo impact.** `docs/erc-draft.md` spend sections reframed: frame-tx
account model is the target, ERC-7913 demoted to the interim expression
(still informative, `requires` unchanged). The 4337 contracts, EntryPoint
wiring, bundler/Pimlico paths in `js-client/` and `ui/` are kept as the
working interim demo, not extended further. Open: a `Stealth8141Account`
sketch (VERIFY code calling C13/ML-DSA + APPROVE) once client devnets
expose type `0x06`.

## D-011 — On-chain cost is data, not compute; announce hits the EIP-7623 floor — **FINDING**

Cost model in `python/benchmarks/onchain_cost.py`, anchored to the measured
67,580-gas Sepolia-fork announcement and reproducing it to **0.04%** (see the
provenance correction below).

*(Provenance correction, 2026-10-29.)* The 67,580 measurement stands, at scheme
ID `2`. Re-run on today's committed vectors the model gives **67,550** (−0.04%):
the residual is the zero/nonzero byte split of the encoded arguments, so the
model is anchored to 0.04%, not exact. The same re-run showed `announce_dksap`
had been reporting the PQ row's measurement as its own (`measured_gas` 67,580,
`error_pct` −59.54) because the field was set unconditionally; DKSAP is
**modelled only** and now records `null`. The finding in this entry — the floor
binds, PQ is 2.5× DKSAP on L1 — is unaffected. See
[stretch-goal report](research/stretch-goal-report.md) §6.

- **The announce tx pays the EIP-7623 calldata floor.** Its exact
  `announce(uint256,address,bytes,bytes)` calldata is 1,316 B → 4,658 tokens;
  floor `21,000 + 10·4,658 = 67,580` beats the standard cost (52,446), so the
  floor is binding. Post-Pectra, a PQ announcement is priced as *bytes*, not
  execution. EC-DKSAP (33 B point) models at 27,342 gas in the standard regime
  → PQ is **2.5× on L1** (the 21k base compresses the raw ~33× data ratio).
- **L2 dissolves the footprint tax.** Marginal L1 data cost per PQ
  announcement (dated 2026-07-28: ETH $3,200, L1 8 gwei, blob 1 gwei):
  ~$1.35 as calldata vs **~$0.004 as an EIP-4844 blob** (~320× cheaper).
  These are marginal L1 costs, not per-rollup fees (compression/margin float).
- **Meta-address registration** (ERC-6538, one-time): 5,633 B ≈ 3.79M gas
  naive SSTORE vs ~62k for EC (~61×); SSTORE2/code-blob (~200 gas/B) is the
  recommended store for a payload this size.
- **Blinded signing costs ~6× the rejection rounds** of stock ML-DSA-65
  (mean ≈30 vs ≈5, N=200, `op_bench.py`) — the `2η`-widened secrets dominate
  the `r0` check. Corrects the earlier "a handful of extra rounds" claim; a
  tighter probabilistic norm bound than worst-case `2η` would recover most.

Security-level sweep (`benchmarks/param_sweep.py`, 2026-07-28) adds a
non-obvious finding: **the blinding penalty is not monotone in the NIST
level.** Because `β' = τ·2η` and `η` is 2/4/2 across ML-DSA-44/65/87, the
**default L3 set pays the worst penalty** (blinded ≈24.8 rejection rounds,
4.5× stock) — worse than L5 (15.3, 4.0×) or L1 (14.4, 3.1×). Sizes scale
cleanly (meta-addr 3,777 / 5,633 / 7,489 B; sig 2,420 / 3,309 / 4,627 B) and
scan cost tracks ciphertext size (27.8 / 43.7 / 66.5 µs/ann). A view-tag
sweep (`viewtag_sweep.py`) confirms 1 byte is near-optimal for native
clients: at 1/256 the false-positive derivations are negligible in native
code (~µs each); longer tags only pay off when derivation is the bottleneck
(slow/pure-Python scanners), and cost ~nothing on-chain.

Baseline decision: **DKSAP is the only EC baseline; Curvy is dropped.** DKSAP
(plain-ECDH secp256k1) is the EC scheme ERC-5564 actually deploys, so it is
the honest apples-to-apples bar for detection cost. The paper's 66.8% headline
is vs Curvy (pairing-based), which nobody runs — comparing to it flatters the
result. We measure against DKSAP everywhere (scanning `scan_bench.py`, on-chain
`onchain_cost.py`) and do not carry a Curvy number.

## Open items — **OPEN**

- Security analysis of construction A (widened-`z` leakage; unlinkability;
  the Dilithium-like signature-of-knowledge in D-008). Fellow A's core work.
- Spec freeze + ERC draft + declared scheme ID `2`.
- Cost report: **L2 pricing + ~5.6 kB meta-address story DONE (D-011)**;
  DKSAP is the single EC baseline (Curvy dropped, D-011).
- NTT-domain + negacyclic + centered-range version of the ownership circuit.
- Hash-based spend (D-018): remove spend-time linkability by binding the
  SPHINCS- key through the D-012 ZK ownership proof instead of an opened
  commitment; meta-address variant carrying the 32-B C13 key.

## D-021 — Construction A retained for the ERC-5564 sender-address flow; Construction B documented as a separate account-transfer design — **LOCKED (2026-09-01)**

Construction A is the only implemented branch in which the **sender** computes the
destination address from the recipient's meta-address and the shared secret.  It
is therefore the normative ownership mechanism for the ERC-5564 scheme ID under
this project.  Construction B, which would require recipient-assisted key
generation, changes who can compute the destination and is documented only as a
separate account-transfer protocol; it does not share the Construction A scheme
ID or claim.

The security argument for Construction A is recorded in `docs/construction-a-security.md`
and in `lean/PqStealth/ConstructionASecurity.lean`.  It is contingent on the
explicit named assumptions listed there (ROM/PRF, seeded-MLWE, SelfTargetMSIS,
XOF idealization, widened-transcript distance, CMA-to-NMA, and unbounded-signing
bridge), not on any unconditional theorem.

D-008's custom ZK ownership authorization remains experimental and is not used
as evidence for Construction A's spend theorem.

## D-022 — ML-DSA spend cost: deployless code passing rejected, verify profiled, pre-frame deploy is designator-only, EIP-8164 native keys tracked as the target address form — **FINDING / tracked target (2026-09-02)**

Full analysis: `docs/research/prefix-deploy-native-keys.md`. Companion code:
`python/pq_stealth/native_key.py`, `js-client/src/native-key.ts`,
`python/vectors/v0/native_key.json`; `js-client/contracts/src/ntt/` with
`contracts/test/{NttPrecompute,DilithiumProfile}.t.sol`.

**Rejected: the deployless `eth_call` trick for verification.** Passing the
verifier bytecode along with the call is a simulation feature (`eth_call`
creation semantics, state overrides); on chain it can only skip code deposit.
EIP-8141 has no CREATE frame and no access list, wipes transient storage
between frames, and caps the *sum* of frame execution gas (EIP-7825, 2^24), so
neither carrying code nor splitting the verify across frames or transactions
changes the per-spend cost. Cross-transaction splitting would persist ≈ 3 KB of
intermediates (≈ 2 M state gas) to save less than that in compute.

**Measured (corrects D-014 / TECHNICAL_SPEC §7).** The df999ed ERC-7913 verify
on the blinded level-2 fixture is 14,911,249 gas and breaks down as: signature
slicing 0.59 M, core1 1.39 M, SampleInBall (SHAKE256) 0.94 M, NTT(c) 0.26 M,
key-dependent `NTT(t1·2^d)` 1.41 M, core2 (matrix product, 8 NTTs, hints, w1)
5.69 M, final SHAKE256 4.05 M. The earlier claim that the per-verify NTT alone
explains the 1.8× over 8.18 M was an inference and is wrong: precomputing it at
key setup (`PKContractNtt` + `ZKNOX_dilithium_ntt`) yields 13,678,091 (−8 %),
at 7,310,211 for the one-time key contract instead of 5,145,320. SHAKE256 in
the EVM is the largest single cost (≈ 5.0 M, 34 %); it is the whole gap to the
keccak-XOF `ZKNOX_ethdilithium` (4.9 M), which is not ML-DSA. The 8.18 M
figure came from an earlier upstream revision and does not reproduce at df999ed.

**Pre-frame deploy (EIP-8141 validation prefix).** Only a delegation designator
fits: `SETDELEGATE` (EIP-7819, Draft) + one `SSTORE` (≈ 30 k exec, ≪ 500 k
state), giving an EIP-7819 counterfactual address. Full account code does not
(our SPHINCS- in-frame deploy needs ≈ 5.7 M state gas vs `MAX_VERIFY_STATE_GAS
= 500 k`), and `self_verify` never fits `MAX_VERIFY_GAS = 100 k`, so the prefix
stays `[deploy, sponsor VERIFY]` with the PQ verify post-prefix (D-020 pattern).

**Tracked target: EIP-8164 native keys + pointer signatures.** EIP-8164 (Draft,
no client code) makes an account's code `0xef0101 ‖ ML-DSA-44 pk`, validated by
the client at 50 k intrinsic gas with ECDSA permanently rejected, installable by
any party from a `native_key_authorization_list` tuple, and it specifies a
crafted rootless authorization. For this scheme that yields a second address
form: **stealth address = ecrecover of the crafted tuple over the blinded
ML-DSA-44 stealth pk**, no factory or initcode, sender-computable; the sender's
payment carries the tuple so funds and PQ key land atomically; the recipient
spends with a plain native-key transaction — no sponsor, no `PKContract`, no
EVM verifier. The Circle ecrecover-pointer proposal (ethresear.ch 25844) is the
complementary contract-side half; it does not move value at a bare address.
Implemented now: the address derivation with cross-checked vectors, pinning the
encoding choices the draft leaves open (chain_id as 32-byte big-endian inside
`r_seed`, `y_parity = 0`, `s = 1`, `r < n`).

**Open (user decisions).** (1) Whether client-validated native schemes pass the
"no precompiles" bar. (2) ML-DSA-44 as the native-key parameter set versus the
scheme's ML-DSA-65 default. (3) Recording the in-flight CRQC race on the
crafted ECDSA key (mitigation: private inclusion or an atomic
`EXTCODEHASH` check frame if 8164 folds into 8141) and the "all 8164 accounts"
anonymity set in the ERC draft.

## D-023 — SPHINCS- C13 verification proven in-circuit; ZK-authorized, key-hiding spend over one frame transaction on the frames testnet — **FINDING / spike (2026-09-03)**

Decision context (user): prove the post-quantum check inside a ZK circuit and
spend with the proof; SPHINCS- C13 as the statement; pairing-based backend now
with a designed swap to a hash-based one later; measure on the frames testnet.
Full write-up: `docs/research/zk-sphincs-frames.md`. Artifacts:
`noir/sphincs-c13-verify/`, `js-client/contracts/src/frames/{Stealth8141ZkAccount,
Stealth8141ZkFactory}.sol`, `frames/zk/SphincsC13HonkVerifier.sol`,
`contracts/test/ZkAccount.t.sol`, `ui/scripts/{deploy-frames-zk.mjs,e2e-frames-zk.ts}`.

**What was built.** A Noir port of the Verity-refined `SPHINCs-C13Asm.sol` (335
keccak calls; WOTS+C chains flattened to 93 hint-driven steps per layer with the
digit-sum and per-chain step-count asserted), public inputs `(message,
commitment)` as 128-bit halves, everything else private — so the D-018 commit
form's spend-time linkability disappears: no key on chain, ever. An account
variant whose `executeFrame` verifies the proof carried as the ARBITRARY
signature over TXPARAM(0x08), with the verifier as a rotatable pointer swapped
only by the account itself through an authorized spend. A CREATE2 factory keyed
by the commitment.

**Measured.** keccak ≈ 14.5 k UltraHonk gates per call; circuit 6,382,753 gates
(2^23); proving 8.4 GB peak, ~4 min wall on a laptop including the one-time
512 MB CRS fetch; proof 11,456 B (ZK flavour), 4 public inputs; bb Solidity
verifier 26,318 B runtime plus a 6,577 B external `ZKTranscriptLib`;
`executeFrame` with proof verification **3,526,632 gas** in forge. The **frames
testnet accepted the 26.3 kB verifier**, so it does not enforce EIP-170's
24,576 B (mainnet would need EIP-7907). Live: verifier
`0xF01ecC1dF1868C3B15f0edC4768812b9c435BBfb`, factory
`0x303CB317624c74bB20Acbb9E13c8D745C6379826` (`ui/public/frames-zk-deployment.json`).
**Verified live end to end** (`npm run e2e:frames-zk`): receive+announce
`0xe1df05ee…b6cdb` (295,489), scan match, C13 sign 3.3 s, prove 50.4 s (10.9 GB),
spend `0x0fef8acd…2bc1e` status 1 — one frame transaction carrying the in-frame
account deploy (37,001 exec gas) and the proof-verified transfer (4,174,008),
9,249,124 total; the first attempt with a 4 M frame died at 63/64 (out of gas
inside the verifier), so live cost exceeds forge's 3.53 M by ~18 %.

**Findings.** (1) For SPHINCS- the proof buys *unlinkability*, not cost: ≈ 3.5 M
per spend against 188 k for the direct verify; against ML-DSA's 13.7 M it is
4× cheaper but that comparison is between different statements. (2) UltraHonk
on BN254/KZG is not quantum-sound: a Honk-authorized account is as exposed at
rest as an ECDSA one, and the swap must precede a CRQC — an attacker who can
forge proofs can also authorize the swap. (3) Wrapping a hash-based proof in a
pairing-based EVM proof inherits the wrapper's soundness; the on-chain verifier
is the trust root, so "migrate to any STARK backend" means an EVM STARK
verifier (1–5 M+ gas with standard hashes, and it must fit the code-size
limit), not a recursion trick. (4) Flock (Succinct; R1CS over GF(2), Ligerito
PCS, SHA-256/BLAKE3 batched hashing, Rust API, no keccak encoder, no EVM
verifier, research stage) has the right shape for the hash-based target but is
not pluggable today. (5) Prover cost is laptop-class (2^23, 8 GB); browser
proving needs the no-ZK flavour or recursion.

**Status.** Spike; not a route decision. The direct C13 verify (D-018) stays the
reference hash-based spend; this becomes the named answer to D-018's
linkability item, gated on a hash-based EVM verifier.

## D-024 — The scheme is key exchange: commitment meta-address (format 0x02, 1,217 B) adopted; Construction A becomes one address form; spending is delegated to the account model — **LOCKED (2026-09-04)**

Decision (user, 2026-09-04): the ERC's subject is the post-quantum key
exchange and address derivation, not signatures. "In the original proposal I
didn't want to focus on the signatures much and make the main area to be
about key-exchange." The spend-side measurements of D-022/D-023 (ML-DSA
13.7 M, proof-verified SPHINCS- 4.2 M, both needing a sponsor) and the
protocol's own direction (EIP-8288 aggregation at 3–30 k per dependency,
EIP-8164 native keys) settle that spending is the protocol's problem and will
be solved there. The ERC draft (`docs/erc-draft.md`) is emptied and from now on
**human-written only**; agents must not generate or restore it.

**What is adopted.** The commitment meta-address D-012 sketched, now
implemented and vectored (`python/pq_stealth/commit.py`,
`js-client/src/commit-scheme.ts`, `python/vectors/v0/commit_vectors.json`,
13 + 6 tests, CI):

```
meta-address = 0x02 || spend_key(32) || ML-KEM-768 ek(1184)     = 1,217 B
opener       = SHA-256("pq-stealth/sphincs-c13/open/v0" || ss)
commitment   = keccak256("pq-stealth/sphincs-c13/commit/v0" || spend_key || opener)
address      = CREATE2(factory, 0, initcode(commitment, verifier, frameCtx))
```

`spend_key` is a 32-byte commitment to the spending public key — the key itself
for SPHINCS- C13 (D-018), a hash of it for anything larger. The sender needs
only the shared secret and a deployment binding (factory, creation code,
constructor args); the scanner needs the viewing key. The derivation is
byte-identical to the deployed C13 commit signer and the D-023 ZK circuit
(checked against the fixture), so the live `Stealth8141ZkFactory` accepts it
unchanged, and the Lean roundtrip `meta_address_commit_roundtrips_1217`
(`Invariants.lean`) already covers the encoding.

**What changes.** The meta-address shrinks 5,633 → 1,217 B (4.6×): the
full-precision `t` existed only for Construction A's key homomorphism, which a
commitment-bound account does not need. D-011's registration finding
(3.79 M gas naive, ~61× EC) shrinks with it. Construction A (format 0x01)
stays as an address form for accounts that want a per-address standard ML-DSA
key, not as the mechanism; its security freeze (D-021, Lean) is unaffected.
Nothing about the spending scheme leaks at receive time; what a spend reveals
is the account model's choice (revealed C13 key, ZK proof, native key,
aggregated dependency).

**Not decided here.** The domain strings still carry the C13 name (a rename
once a second spend scheme exists); whether format 0x02 becomes the *only*
normative meta-address for the scheme ID is for the hand-written draft.

## D-025 — Demo spend proves the spending secret, not a signature; the proof is made in the browser — **LOCKED for the demo (2026-09-04)**

Decision (user): "we'd want to prove the secret, not the signature, for that
demo" and "we need to generate the proof on the client side for the ZK
example." The D-023 C13-in-circuit statement (6.4 M gates, 8–11 GB, ~1 min
natively) cannot be proven in a browser: bb.js is wasm32, capped at 4 GB. The
key-exchange design of D-024 makes the signature unnecessary anyway: the
meta-address carries a 32-byte commitment to the spending key, so spending can
prove knowledge of what that key commits to.

**Statement** (`noir/preimage-ownership`, 2 keccak calls, **40,626 UltraHonk
gates**, 2^16): with `spend_key = keccak256("pq-stealth/preimage/key/v0" ‖ sk)`
and `commitment = keccak256("pq-stealth/preimage/commit/v0" ‖ spend_key ‖
opener)`, prove knowledge of `(sk, opener)` for the public `commitment`, with
the frame tx `sig_hash` as the other public input (same
`[message_hi, message_lo, commitment_hi, commitment_lo]` layout as D-023, so
`Stealth8141ZkAccount` is unchanged). Opener/commitment domains
`pq-stealth/preimage/{open,commit}/v0`; the demo secret is
`SHA-256("pq-stealth/preimage/keygen/v0" ‖ spend_seed)`. Python
(`pq_stealth.commit`: `PREIMAGE_DOMAINS`, `spend_key_from_secret`), TS
(`commit-scheme.ts`: `PREIMAGE_DOMAINS`, `spendKeyFromSecret`, domains threaded
through send/scan) and vectors (recipient `c`) cover it.

**Measured.** forge: `executeFrame` with the preimage proof **2,942,272 gas**,
proof 8,768 B, verifier 26,317 B (+ 6,577 B `ZKTranscriptLib`). Client-side
(`ui/src/lib/preimage-prover.ts` = noir_js 1.0.0-beta.19 + bb.js 4.2.0, WASM):
witness 42–61 ms, **prove 0.65–1.3 s**, bb.js verifies its own proof and its
verification key is byte-identical to the bb CLI's, i.e. to the deployed
verifier. Live on the frames testnet: `PreimageHonkVerifier`
`0xaDe68b4b…6b01`, `Stealth8141ZkFactory` `0x86A0679C…88ff`
(`ui/public/frames-zk-deployment.json`, now carrying `creationCode` so the
browser computes CREATE2 without an RPC); receive `0xe6e86ece…523ee` (295,489),
spend `0xa598ec41…1fe65` status 1, frames [100, deploy 37,001, **proof verify
+ transfer 3,544,107**], 8,576,431 total. The demo UI's key-exchange route
(`ui/src/components/FramesZkSpend.tsx`) proves in a web worker
(`preimage-worker.ts`; COOP/COEP headers in `vite.config.ts` for threads) and
needs no signer service. The C13 statement and its signer-service prover stay
as the signature variant (`frames-zk-c13-deployment.json`, `ZK_CIRCUIT=c13`).

**What this is and is not.** Ownership by hash preimage is post-quantum by
assumption (D-007 / D-012's "lattice-free end to end"); the proof system is the
non-PQ part, exactly as in D-023, and the rotatable verifier is the swap seam.
A revealed secret would be catastrophic, so the secret is only ever a witness;
the demo derives it from a seed in the page and never transmits it. This is the
demo's spend route, not a normative choice for the ERC — that text is
hand-written.

## D-026 — Frame-tx nonce independence: expiring nonces for the spend, keyed nonces only where a nullifier is real — **FINDING / direction (2026-09-03; renumbered from a second D-021 and updated against D-024/D-025 on 2026-09-09)**

Two Draft EIPs landed after D-020 and change its inherited replay model —
EIP-8141's single linear sender nonce. Full analysis and citations in
`docs/research/keyed-nonces-as-nullifiers.md`.

- **EIP-8250 (Keyed Nonces, Draft 2026-04-16)** replaces `nonce` with
  `(nonce_keys, nonce_seq)`; non-zero keys get permanent slots in the
  `NONCE_MANAGER` predeploy at `keccak(pad32(sender) ‖ bytes32(key))`, and
  consumption is tied to EIP-8141's payment-approval step. Its own Rationale
  offers this to "single-use-key applications, such as nullifiers" as an
  atomic spent-once guarantee.
- **EIP-8266 (Expiring Nonces, Draft 2026-05-15)** replaces the nonce with a
  ≤60 s deadline plus a `2^18`-slot ring buffer: `EXPIRING_NONCE_GAS = 13,000`
  flat, **zero net state growth**, and nodes MAY admit multiple pending
  transactions per sender.

**Finding: we need freshness, not a nullifier.** A nullifier exists because a
note is a commitment nothing on-chain stops you presenting twice. pq-sap has no
notes — value is native ETH at an account, and the balance is the double-spend
defence. So the mainline construction-A spend should take **8266** (13,000 gas,
no permanent state) rather than **8250** (`KEYED_NONCE_FIRST_USE_STATE_GAS =
97,920` state gas and one permanent slot *per payment, forever* — the wrong
direction for a project whose headline cost finding is D-011's "cost is data").
8250 is the fallback if the 60 s deadline is too tight for pre-signed spends,
and the right tool only where the authorization is detachable from the balance.

**What it fixes: the sponsor.** `Stealth8141Account` is not the tx `sender` — a
sponsor EOA is (the demo's in-page throwaway key), so today's spend carries a
unique public sender that must be funded from somewhere, and every sponsored
spend serializes on one nonce (`ui/src/lib/frames.ts` `pendingNonce`, "rapid
back-to-back frame txs collide on `latest`"). EIP-8250's Rationale names this
case exactly. Either EIP unblocks a **shared public sponsor**: one funded
account carrying every stealth spend, each in its own replay domain, nothing for
the recipient to fund. This completes D-020's gas-funding-privacy item —
paymaster frames fix *who pays*, nonce independence fixes *whose nonce orders
the transaction*. Note what happened: ERC-4337 got this free (the bundler is the
on-chain sender), EIP-8141 gave it up with the bundler, and these EIPs give it
back. No contract change is needed for binding — EIP-8141's `sig_hash` is keccak
over the RLP body and 8250 replaces the `nonce` field *inside* it, so
`executeFrame`'s existing `FRAME_CTX.sigHash()` check already authenticates
`(sender, nonce_keys_hash, nonce_seq)` as 8250 asks. `frame-tx/serialize.ts`
would need the new body layout, but it tracks *deployed* ethrex, so not yet.

**What it does for generation.** A ZK spend (D-008/D-012) owes (a) address
binding and (b) non-replay. Under construction A (b) was free and invisible — the
one-time account's own nonce serialized it. A keyed nonce discharges (b) at the
protocol layer for the price of picking a key. This does **not** unpark D-012:
(a) is the harder half and is untouched. But the variant should now be costed as
"binding + one `nonce_key`", not "binding + a nullifier subsystem", with D-012's
prize unchanged (meta-address 5,633 B → 1,217 B; KEM decoupled from spend).

*Update 2026-09-09.* D-024 has since adopted that 1,217-byte commitment
meta-address (format `0x02`) and D-025 made the ZK-authorized spend the demo
mainline, so the variant this paragraph costs is no longer parked: (a) is
discharged by the commitment binding (the proof is bound to the frame tx's
`sig_hash` and the account to the commitment), and (b) is discharged today by
the *sponsor's* legacy nonce, since `Stealth8141ZkAccount` is not the tx
sender. The shared-sponsor shape below is therefore what D-025's spend grows
into once either EIP ships, with one `nonce_key` per payment replacing the
sponsor's serial nonce.

**Security rule — nonce keys MUST NOT derive from `ss`.** `nonce_keys` are public
payload fields (`TXPARAM 0x0F`/`0x10`) and consumed slots are permanent public
state. In a stealth scheme the *sender* computes `ss`, so `k = H(ss)` hands every
payer a permanent, publicly checkable "has my payment been spent, and where"
oracle. Scoped honestly: in today's construction-A shape this is *cheaper*
lookup, not new information — the payer knows the stealth address and watches
value leave it, and a shared sponsor mixes the `sender` field without hiding
that value edge. It becomes decisive where the nonce key is the **only** public
per-payment tag: a pooled variant, or any separate entitlement draw (a gas-bank
draw is exactly this shape). D-025's spend does not change this scoping: its
payer computes the commitment and the CREATE2 address (D-024), so the address
is still a known tag and the value edge is still visible. The rule is free, so adopt it
unconditionally rather than when the variant that needs it arrives. Required
derivation:

```
k = SHAKE256("PQSAP-nonce-key-v1" ‖ K_null ‖ ct)  truncated to 256 bits, k != 0
```

with `K_null` a **nullifying key** from the recipient's master seed under its own
domain separator (sender-uncomputable), and `ct` the announcement ciphertext
(public, per-payment, no new bytes). Domain separation and `k != 0` are 8250's
own MUSTs; **sender-uncomputable is ours** — 8250 has no party that knows the
payment secret and is not the spender, so its Security Considerations do not
state it. Spec consequence: a third key beside detection (`dk`) and spend, with
viewing-key disclosure semantics — anyone holding `K_null` can read every
payment's spent flag retroactively; a watch-only export must omit it. Free side
effect for the owner: `slot(sender, k)` answers "which payments are unspent" with
a storage read instead of a transfer scan.

**Budget impact on the D-020 ask.** Neither EIP touches `MAX_VERIFY_GAS`
(100,000 execution), but 8250 spends 97,920 of the prefix's 500,000 **state** gas
per fresh key — a fifth, before validation begins, capping the prefix at ≤5 fresh
keys. The working-group ask therefore grows a second half: alongside a
protocol-validated PQ signature identifier or a raised execution budget, the
*state* budget must accommodate a first-use keyed nonce next to a PQ verification.

**Not fixed:** verification cost (D-007/D-020), announcement size (D-011), the
value graph (a shared sponsor mixes sender and gas-funding edges only — value
still leaves a unique stealth address), per-address deployment (D-014/D-020).
Both EIPs are Draft and unscheduled; EIP-8141 itself is only SFI for Hegotá.

Follow-ups (tracked in issue #15): hand the derivation rule and `K_null` to the
author of the hand-written ERC draft (D-024: agents do not write
`docs/erc-draft.md`) and fold them into the key hierarchy in
`docs/TECHNICAL_SPEC.md` before the ERC freeze; adopt the shared-sponsor shape in
`ui/`/`js-client/` when a chain exposes either mode; carry both WG items
(sender-uncomputable in 8250's Security Considerations; state gas in the D-020
ask) to the authors.

## D-027 — Explicit account profiles over format 0x02; ML-DSA-44 committed-key profile implemented with a trusted-registrar key setup; Construction A `rho` exposure confirmed — **FINDING / implementation (2026-09-22)**

Full record: `docs/ml-dsa-commit-profile.md`. Code: `python/pq_stealth/profiles.py`,
`js-client/src/profiles.ts`, `python/vectors/v0/mldsa44_commit_vectors.json`,
`js-client/contracts/src/{MlDsa44CommitSigner7913,MlDsa44KeyRegistry}.sol`,
`js-client/contracts/src/frames/MlDsa44CommitFrameVerifier.sol`,
`contracts/test/MlDsa44CommitAccount.t.sol`, `js-client/test/e2e-mldsa44-commit.test.ts`.

**Profiles are explicit.** The `0x02` layout is unchanged (1,217 B). The 32-byte
`spend_key` stays opaque — no scheme flag inside it, no repurposed version byte,
no new or reused ERC-5564 scheme ID. What interprets it is a typed *account
profile* (`profile_id/vN`: KEM, hash domains, authorization scheme and message
convention, deployment-binding layout, spend-route status) that the application
selects before send/scan from trusted configuration; `select_profile` accepts
only `sphincs-c13-commit/v0`, `preimage/v0`, `ml-dsa-44-commit/v0`, validates
the binding's shape, and fails closed on chain conflicts. A profile ID is not
an authentication of the factory/verifier behind it. The C13 and preimage
profiles keep their exact domains and fixtures; `0x01` support is untouched.

**ML-DSA-44, named as such.** `spend_key = keccak256("pq-stealth/ml-dsa-44/key/v0"
‖ pk)` for the canonical 1,312-byte FIPS 204 key; opener/commitment under
`pq-stealth/ml-dsa-44/{open,commit}/v0`; the same CREATE2 binding as the ZK
account. Authorization payload `pk ‖ opener ‖ sig` (3,764 B), pure ML-DSA-44,
empty context, over the account's 32-byte digest (frame `sig_hash` /
`userOpHash`), never hashed twice. ML-DSA-44 because the only executable
on-chain verifier in the tree is ZKNOX `df999ed` (`k = l = 4`, D-006); the
profile rejects 65-sized inputs by length and no 65 claim is made. Python
(`dilithium-py` 1.4.0) and TypeScript (`@noble/post-quantum` 0.6.1) agree byte
for byte on meta-address, key commitment, opener, commitment, tag, address and
deterministic signatures; 2 valid and 12 invalid authorization vectors cover
wrong digest / commitment / opener / signature / key / lengths / domain profile
and sender-derived keys.

**Verifier identity (measured, local).** `ZKNOX_dilithium` at `df999ed`
(NIST/SHAKE profile) accepts stock FIPS 204 ML-DSA-44 signatures with `tr` and
`t1` derived on chain from the key bytes: signer verify 14,966,788 (forge) /
15,038,028 tx-level (anvil); `executeFrame` through the unchanged
`Stealth8141ZkAccount` 15,013,931 / 15,291,722; account deploy 704,195; key
setup 10.8–11.8 M once per recipient key. forge/anvil 1.4.1, solc 0.8.30,
prague. Nothing deployed.

**Blocked: trustless key setup.** The verifier reads an expanded key
`(aHat, tr, t1)`; binding it to the committed `pk` needs `ExpandA(rho)` on
chain, ≈ 40 M gas with the vendored Keccak-f (one SHAKE256 over 1,312 B is
4.4 M). `TrustedMlDsa44KeyRegistry` therefore recomputes `tr` and `t1` on chain
but trusts its REGISTRAR for `aHat`. The contract path is a reviewed-registrar
local integration behind a clean adapter boundary (`IMlDsa44ExpandedKeys`), not
a working trustless spend route. D-014's stateless raw-key verifier remains the
unclaimed deliverable.

*(Review follow-ups, same day.)* The registry gained a registrar-only
`replace(pk, aHat)`: without it a registrar *bug* would strand every account
committed to a key (signer, adapter and account addresses all pin the registry,
so a fresh registry means fresh addresses). The cost is stated in the contract:
registrar trust becomes ongoing rather than one-shot. `MlDsa44CommitSigner7913`
now reverts with `VerifierCallFailed` when the ~15 M-gas inner verify does not
complete (out of gas, malformed return) instead of answering `0xffffffff`, so a
gas-capped ERC-1271 caller sees exhaustion, not "invalid", and gas estimation
lands on the real cost; OpenZeppelin's `ERC7913Utils` and
`Stealth8141ZkAccount._verify` still swallow reverts into "not authorized" by
their own design. The adapter's public-input guards are unit-tested directly.
Unrelated but in the same change set: `js-client/scripts/rpc-proxy.mjs` answers
a replay miss on `eth_getBalance`/`eth_getTransactionCount`/`eth_getCode` from
the recorded `eth_getAccountInfo` entry (and vice versa), because anvil picks
between the two fetch shapes non-deterministically and CI replays failed on it.

**Privacy.** Direct ML-DSA spends reveal `pk`, whose hash is the published
`spend_key`: spent addresses of one recipient are linkable from the first spend
(same boundary as D-018's C13 commit form; demonstrated in tests and vectors).
Construction A: `stealth_pk` carries the recipient's `rho` verbatim (test
`test_construction_a_rho.py`), so full-key disclosure at spend or `PKContract`
deployment identifies the recipient of a `0x01` meta-address; D-018's "no such
identifying event" is corrected in place. Receive-time hiding, key disclosure,
signing security, proof-system soundness and account safety are documented as
separate properties. The D-025 preimage demo is untouched and remains the
browser route; it is not an ML-DSA demo and its UltraHonk backend is not
PQ-sound. Per-address key rotation and a PQ-sound proof backend are separate
work.

**Not decided here.** Sole-normative `0x02` / retirement of `0x01`; whether a
linkable direct-ML-DSA route belongs in the ERC; scheme IDs; whether `0x01` is
kept with the `rho` linkability stated or reworked (no algebraic repair was
attempted). The ERC text stays human-written.

## D-028 — The on-chain key exchange is a shape-checking announcer with a Lean model; the version byte names the layout and the KEM is typed by length; the viewing-key registry is an experiment outside the proposal — **FINDING (2026-09-07; renumbered from D-021 on 2026-09-09 and from D-027 on 2026-09-29; reconciled with D-024 and D-014's scope update on 2026-09-29)**

Question (2026-09-07, user): can the key exchange be separated into the
Solidity code, and can Lean be set up to verify that contract? Landed via
PR #22's successor (this record's earlier text is in that PR's history).

**What "the key exchange on-chain" can be.** The EVM computes in public. An
on-chain `ML-KEM.Encaps` would publish the shared secret `ss` in the
transaction trace, and with it the view tag and every derivation downstream
of `ss` — the announcement would name its recipient to anyone reading the
chain. So encapsulation and decapsulation are off-chain by necessity, and the
chain's whole share of the handshake is (a) the recipient's encapsulation key
and (b) the sender's ciphertext riding as the ERC-5564 `ephemeralPubKey`.
`js-client/contracts/src/StealthKeyExchange.sol` carries that share,
separated from the spend side (accounts, verifiers, factories):

- `announce(stealthAddress, ciphertext, metadata)`: checks the announcement's
  SHAPE — a ciphertext of a supported set's length (768 / 1,088 / 1,568 B for
  ML-KEM-512/768/1024, 1,120 B for X-Wing; pairwise distinct, so the
  ciphertext types itself) and `metadata[0]` present — and forwards it byte
  for byte under scheme ID `2` to the ERC-5564 singleton. Scanners reading
  the singleton with `caller == StealthKeyExchange` see only well-formed
  announcements; the truncated-ciphertext vector is rejected on chain
  (`UnsupportedCiphertextLength(1087)`) instead of being skipped by every
  scanner. `announce` takes no recipient-identifying input by construction.
  A format-`0x02` payment (D-024) produces the same 1,088-byte ML-KEM-768
  ciphertext, so the announcement path serves both meta-address layouts.
  Cost: 2,065 gas over a direct singleton call (`test_announce_overhead_gas`),
  ~3 % of D-011's 67,580-gas EIP-7623 floor. Wallets may keep calling the
  singleton directly; nothing about the scheme changes.
- the pure parameter table (`ciphertextBytes`, `encapsulationKeyBytes`,
  `metaAddressBytes(kem, form)`, `kemOfMetaAddress`, `isValidAnnouncement`)
  wallets can call to pre-check what the contract will accept.
- a write-once, index-referenced registry of encapsulation keys (SSTORE2,
  typed by length). **This is an implementation experiment, not part of the
  proposal**: meta-address distribution and the ERC-6538 registry are out of
  the ERC's scope (D-014 scope update, 2026-09-28; issue #36). It stays only
  as an implementation experiment whose Lean model (`js-client/contracts/lean/`)
  covers its announce/registry theorems; **that model is not an argument for its
  inclusion in the proposal** — nothing in the ERC's claim set, vectors, or
  security analysis depends on it (D-032).

**Reconciliation with D-024 (done).** The record's earlier table followed
D-017 (`0x01` for Construction A, `0x02` for the X-Wing hybrid) and rejected
every D-024 meta-address with `UnsupportedMetaAddress(1217, 0x02)`. The
table now follows what D-024 and D-027 already imply: **the version byte
names the layout** — `0x01` is Construction A (`version ‖ rho ‖ pack23(t) ‖
ek`), `0x02` the commitment form (`version ‖ spend_key(32) ‖ ek`) — and
**within a layout the KEM is typed by total length**. The eight lengths
(3,777 / 5,633 / 7,489 / 5,665 and 833 / 1,217 / 1,601 / 1,249) are pairwise
distinct (`Kem.metaAddressBytes_injective`), so the length alone identifies
both set and layout and the version byte is a consistency check; a
commitment-length string under `0x01`, or a Construction A length under
`0x02`, is rejected. X-Wing therefore needs no version byte of its own
(D-017's `0x02` note is superseded in place); the hybrid remains
unimplemented off chain (issue #37). Format `0x02` still does not say which
KEM it carries by any field — only by length — which is the point issue #37
has to settle before a second KEM is offered.

**Lean verification of the contract.** `js-client/contracts/lean/` is a
second, dependency-free Lean package (`StealthKeyExchange`, the `lean/`
toolchain pin, no Mathlib, no VCVio; seconds on x86): a functional model of
the contract with one line per `if`/`revert`, and theorems over all inputs —
`announce_toBool` (succeeds iff `isValidAnnouncement`), `announce_ok`
(exactly one log entry appended, scheme ID 2, address / ciphertext / metadata
unchanged, registry untouched), `announce_no_registry_read` (the announcement
path is the same function for every registry content), `registerViewingKey_ok`
/ `viewingKeyOf_after_register` (append-only, read-back),
`kemOfMetaAddress_ok_iff` (typed exactly by layout byte and length), the
table's injectivity, and an axiom audit (`Axioms.lean`, `#guard_msgs` on
`#print axioms`). Model and bytecode are tied three ways: `Vectors.lean`
(generated from the v0 and commitment vectors) replays every conformance
case through the model as build-checked `#guard`s, the Foundry suite replays
the same vectors and fuzzes `announce` against `isValidAnnouncement` on the
real contract, and `scripts/check_constants.py` fails CI if the parameter
table drifts between Solidity, Lean, the TS client and both vector files.

**What is and is not claimed.** The proofs are about the model; its
faithfulness rests on line-by-line correspondence plus the shared tests — the
same footing as `lean/` vs. `python/`. A mechanized link to the compiled
bytecode (Nethermind's Clear, Yul → Lean 4, or an EVM semantics such as
EvmYul) is the upgrade path; both need Mathlib and belong in the multi-hour
`lean.yml` lane, not the seconds-fast `ci.yml` job this package runs in.
Nothing here is deployed.


## D-029 — The opener and view tag hash only the shared secret; a KEM is admissible to a profile only if its own derivation binds the encapsulation key and ciphertext — **FINDING / direction (2026-09-29; issue #38)**

Question (issue #38): the ethresear.ch hybrid combiner derives its per-payment
secret from `SHA3-256(DS ‖ r_ec ‖ r_pq ‖ epk ‖ ct ‖ viewing_pk_ec ‖ ek)`,
hashing the ciphertext and both public keys into the transcript. Here the
opener is `SHA-256(open_domain ‖ ss)` and the view tag is `SHA-256(ss)[0:1]`;
neither includes `ct` or `ek`. Should they?

**No — but the reason is weaker than a general transcript-binding formula.**
FIPS 203 (Algorithms 17–18) does **not** hash the ciphertext into a successful
shared secret: encapsulation derives `(K, r) ← G(m ‖ H(ek))` with a random `m`,
sets `c ← K-PKE.Encrypt(ek, m, r)` and returns `(K, c)` — the successful `ss`
contains `H(ek)` through `G`, but **not** `H(ct)`. What decapsulation *does*
guarantee is the other direction: a length-valid but modified `ct′` fails the
re-encryption check and yields the implicit-rejection secret `J(z ‖ c′)` (a
pseudorandom function of the recipient secret and the received ciphertext),
not `ss` and not an explicit error. A substituted ciphertext therefore does
**not** "fail before the opener is derived" — it silently derives a different,
attacker-unpredictable opener, so the recipient binding rests on the implicit
rejection secret being computationally indistinguishable from a real one
(IND-CCA of ML-KEM), **not** on `ct` appearing in a transcript hash.

Consequences for the opener/tag design:

- The opener and view tag hash only `ss`; whether that omits an external
  transcript binding the way X-Wing's combiner does is a **construction-
  specific question, not a settled one**. X-Wing (draft-10 §5.3/§6) omits the
  ML-KEM ciphertext from its combiner *deliberately*, and its security rests
  on a construction-specific argument (MAL-BIND-K/CT properties of the
  combined key plus the X25519 leg), explicitly not on a general
  "hash everything into the KDF" principle. We cite X-Wing as precedent for
  *omission being permissible*, not as a proof that applies to this profile.
- **Open obligation (recorded, not resolved):** no reduction is on file that
  says omitting `H(ct)` from the opener/tag derivation in *this* construction
  preserves recipient anonymity under ciphertext-substitution experiments
  (e.g. an active sender re-encrypting to the same `ek` and presenting a
  modified `ct`; the recipient's view is then `J(z ‖ c′)`-derived, which the
  sender cannot compute, so the practical question is whether any
  distinguishing advantage arises from the substitution itself). Until such
  an argument exists, omitting external transcript hashing is an explicit,
  reviewed assumption of the profile — not a derived property.
- **Derivation bytes are unchanged by this correction.** The implemented
  `ss` handling already matches FIPS 203 (the python/TS layers call the
  library's Encaps/Decaps and hash their output); the error here was in the
  *documentation's formula*, not in any derived address, vector, or Lean
  size check. External re-hashing would change all of those, and this
  decision does not authorize it; see the open obligation above for what a
  future revision would have to prove.

**Admissibility requirement (normative for profiles).** A KEM is admissible
to a profile on stated *security properties*, not on a syntactic formula:

1. **Confidentiality:** IND-CCA under the standard experiment for the KEM's
   parameter set (ML-KEM-768 is FIPS 203's NIST security category 3 parameter
   set). Implicit rejection must be part of
   the KEM's specification — a decapsulated-but-invalid ciphertext yields a
   pseudorandom secret, never an explicit failure observable to the sender.
2. **Recipient binding under substitution:** decapsulation of any ciphertext
   other than the one the honest encapsulator produced must derive a secret
   the sender cannot predict. For ML-KEM this holds via implicit rejection
   (`J(z ‖ c′)`) *for ciphertexts decapsulated under the honest `dk`*; it is
   a KEM property, and this profile additionally accepts the open obligation
   above rather than claiming a transcript-hash proof.
3. **Binding properties (MAL-BIND-K-PK / MAL-BIND-K-CT, in the X-Wing
   sense):** a malicious encapsulator cannot produce `(ek, ct)` pairs that
   decapsulate to a shared secret of its choosing under two different
   encapsulation keys, nor make one `ct` decapsulate inconsistently. X-Wing
   names and relies on these; ML-KEM's re-encryption check provides the
   ciphertext- binding; both are *construction-specific arguments*, and each
   profile must cite where its own binding comes from.

A KEM lacking these properties is not made admissible by re-hashing its
outputs; a profile that wants external transcript binding designs it in from
the start — a new profile revision, not an edit of existing ones, since
changing a domain moves funds. Stated in `docs/TECHNICAL_SPEC.md` §4 so ERC
reviewers' "why isn't the ciphertext in the transcript" has a canonical,
honest answer: *because the profile's admissibility argument for its KEM
does not need it, and the residual question is recorded as open, not
asserted as solved*.

**View tag.** The thread's naive-view-tag attack (tag as a prefix of the
address scalar) does not apply: the tag and the address inputs are different
hashes of `ss`, and a format-`0x02` address has no EC scalar. The one-byte
tag is a post-decapsulation filter, not a soundness surface — a tag match
alone proves nothing, and a false positive falls through to the full address
comparison (`check_commit_announcement` returns `None`).

## D-030 — Registry trust is deployment policy, not ERC scope; direct-signature spend routes are informative, and their linkability is a stated property — **FINDING (2026-09-30; issues #28, #33, #29)**

Three questions arrived together and are decided together, because they are
one question: how much of the spend side belongs in the ERC, and what the
ERC says about the parts that stay out.

**Registry trust (#28) is deployment policy.** `MlDsa44KeyRegistry.sol` (the
issue title says `TrustedMlDsa44KeyRegistry`; the contract is named
`MlDsa44KeyRegistry`) has an immutable-set `REGISTRAR`, recomputes `tr` and
`t1` from the key bytes on chain, and trusts the registrar only for
`aHat = ExpandA(rho)` — the ~40 M-gas operation that is issue #27's unsolved
problem. `register` binds once; registrar-only `replace(pk, aHat)` re-binds
(`KeyRegistered`, `KeyReplaced` events). Two failures to avoid, and they pull
opposite ways: removing `replace` strands every account already committed to
a key (signer, adapter and account addresses all pin the registry instance,
so a wrong first `aHat` is permanent for funds already at a counterfactual
address), while blessing `replace` unconditionally hides that registrar
trust is ongoing rather than one-shot. The decision: **keep `replace`, and
take the whole question out of normative scope** — exactly as D-014 took
meta-address distribution out. Registry mechanics are profile-deployment
policy. What a compliant registry must still do: emit both events so
observers can audit re-binds, and the deployment must document who holds the
role and how it is retired (multisig or time-lock; retire by transferring
the role to an address that never calls it once #27 removes the need).
§7 of `docs/ml-dsa-commit-profile.md` already describes the registrar as a
live trust assumption with a correction path; this record upgrades that to
the ERC-facing answer. No contract change.

**Direct-signature spend routes (#33) are informative, not normative.**
Every direct ML-DSA spend reveals `pk`, whose `keccak256(KEY ‖ pk)` is the
published `spend_key`: all spent addresses of one recipient link to each
other and to the meta-address from the first spend
(`python/tests/test_profiles.py::test_two_direct_spends_are_linkable`, the
vectors' `linkage` block, profile doc §5). Making that route normative
would force every conforming wallet to implement a route that breaks the
scheme's headline property for anyone who uses it. The repository already
separates receive/scan conformance from optional spend-profile conformance
(profile doc §6); the ERC mirrors that split: **normative = receive/scan**
(announcement handling, view tag, address derivation, profile dispatch);
**informative annex = direct-signature spend** (ML-DSA-44 commit signer,
C13 commit signer), with the linkability property stated in the annex's
first paragraph: revealing the key links all spent addresses of the
recipient to the meta-address; unlinkable spending requires routes that
never reveal the key (ZK / preimage). The contracts and vectors stay as
they are — they are the evidence the annex describes; the UI does not
expose the route. No code change.

**Construction A's `rho` (#29) is a property, not a defect; `0x01` stays.**
`stealth_pk = pack_pk(rho, t1')` carries the recipient's matrix seed
verbatim, and `rho` is the first 32 bytes of the `0x01` meta-address
(construction-a.md §4.1, pinned by `python/tests/test_construction_a_rho.py`).
Announcements expose only `keccak256(stealth_pk)[12:]`, so receive-time
privacy is unaffected; the exposure is at disclosure — on-chain ML-DSA
verify, a deployed `PKContract`, pointer-signature key tables. Repairs
considered and rejected here: per-stealth-key `rho' = H(rho ‖ ss)` breaks
the correctness identity unless the recipient's key is re-derived per
payment (a different scheme; it also re-opens the D-021 security freeze
that `lean/` binds `pack rho` injectivity into), and a common-seed `rho`
kills the per-recipient partition at the cost of making `ExpandA` global
state and weakening the MLWE instance argument. Decision: keep `0x01` with
post-disclosure linkability stated as a property, and note that it
composes with #33 — a revealed `0x01` direct spend is linkable twice over
(`rho` + spend-key hash), which is exactly what the informative annex says.
If a repaired `0x01` is ever wanted, that is a new version byte / new
profile with its own analysis, under the same new-domain-strings rule as
D-029.

**ERC text.** The one shared security-considerations paragraph covering
both linkability channels is left for the human-authored `erc-draft.md`
(D-024); the wording above is the record's language, not the draft's.
Cross-links on issues #28, #33 and #29 are the remaining GitHub action,
pending the maintainer's OK.
## D-031 — Gas-exhaustion semantics across the spend wrappers: verifier failures surface, underfunding fails fast at a floor, and only a completed `false` is forgery — **FINDING / implementation (2026-09-30)**

Issue #32 (from PR #26 review). `MlDsa44CommitSigner7913.verify` had already
stopped collapsing inner failures into "invalid": a gas-capped caller sees
`VerifierCallFailed`, so exhaustion and forgery are distinguishable there.
The layers above still swallowed every revert:

- OpenZeppelin's `ERC7913Utils.isValidSignatureNow` (under
  `SignerERC7913`, i.e. `Stealth7913Account`, `Stealth7913Account4337`,
  `Stealth8141Account`) treats any inner revert as "not authorized".
- `Stealth8141ZkAccount._verify` treated `ok == false` as `verify == false`.

An integrator calling under a gas cap could not distinguish resource
exhaustion from forgery, and gas estimation settles on the cheap failure
path (a revert reads as "signature invalid" → wallet retries with the same
underfunded budget, or silently misreports).

**The fix, three layers.**

1. `Pq7913Signer` (new, `js-client/contracts/src/Pq7913Signer.sol`):
   `SignerERC7913` with the swallow removed. A verifier call that does not
  complete — out of gas under the caller's cap, or a malformed return —
   reverts `VerifierCallFailed(bytes returnData)`; a completed call that
   answers anything but the magic is "invalid" (unchanged). All three
   ERC-7913 account wrappers now inherit it (`Stealth7913Account`,
   `Stealth7913Account4337`, `Stealth8141Account` — the frame route now
   validates through `_validate7913` instead of
   `SignatureChecker.isValidSignatureNow`). The plain-address branch
   (`signer.length == 20`, ECDSA/ERC-1271) is delegated unchanged.
   No floor is checkable here: the verifier is caller-chosen at deployment
   (`verifier || key` bytes), so the contract cannot know a backend's cost.
   Consumers that catch reverts still see a failure — now an honest
   "underfunded", not a forged verdict.
2. `Stealth8141ZkAccount.executeFrame` checks `MIN_PROOF_GAS = 4_000_000`
   before the verifier call and reverts `GasFloorExceeded(floor, available)`
   (both values in the payload, so the sponsor sees exactly what to
   resupply). The shipped backends measure (whole call, forge, solc
   0.8.30/prague): preimage-ownership ~3.0 M, UltraHonk C13 ~3.6 M — 4 M
   leaves headroom for larger proofs of the same statements; a cheaper
   replacement backend is unaffected (the floor is a caller budget, not a
   verifier cost). Above the floor, a backend revert surfaces as
   `ProofCallFailed(bytes returnData)`; a completed call with a malformed
   return is a malfunction (`ProofCallFailed`), not a bad proof; only a
   completed `verify == false` is `NotAuthorized`. The tooling surface
   `isValidProof` keeps the bool contract.
3. Documented minimum gas table (in `Pq7913Signer`): C13 verify ~110 k
   exec / ~188 k tx-level (D-019's anvil figure), preimage ~3.0 M, Honk C13
   ~3.6 M, ML-DSA-44 ~16 M (D-027 route), ML-DSA-65 ~15 M (frames route).

**What changed observably.** `Stealth8141ZkAccount` rejection tests
(`ZkAccount.t.sol`, `PreimageZkAccount.t.sol`) previously expected
`NotAuthorized` for wrong digest / tampered proof / other commitment: the
Honk backends revert on those (they never answer `false`), and the old
`_verify` collapsed the revert. Those tests now expect `ProofCallFailed`
(partial selector match — the error carries the backend's own revert data).
The account's own surface is unchanged for the accept path and the
completed-`false` path; only the failure taxonomy changed. ERC-4337: a
reverted `validateUserOp` is still a time-0 validation failure to the
EntryPoint; the difference is decodable, not behavioral, at that layer.

**What is and is not claimed.** The window fixed is the practical one: the
account has gas for its own logic, the verifier does not. A frame so
gas-starved that even the account's revert cannot be paid for still reverts
generically — no contract can make an exhausted-gas revert
self-describing. The floors and the no-swallow rule are about the
integrator's diagnosis, not about new authorization power: nothing here
changes what a valid proof or signature authorizes. Gas figures are
measured on the shipped forge/solc stack and will drift with the toolchain;
the assert bounds in `GasExhaustion.t.sol` are deliberately loose (C13
< 2 M, i.e. 10× the measured figure) so the tests document rather than
brittle-pin. Nothing is deployed.

## D-032 — ML-KEM-768 ANO-CCA is a named, stated assumption matching ERC-8441's Security Considerations; the hybrid-anonymity reduction is the explicit open arrow — **FINDING / Lean (2026-10-17)**

ERC-8441's Security Considerations already stake scheme 3's announcement
privacy on a stated assumption — "assumes that ML-KEM-768 is ANO-CCA (anonymous
under chosen-ciphertext attack) as well as IND-CCA. FIPS 203 does not claim
anonymity" — and cites CRYPTREC (PQShield, CRYPTREC-EX-3502-2025 §4) for the
QROM conclusion under three side conditions. The question this session settled
is whether the Lean development should try to *prove* that anonymity (the
FO/ROM lift, Maram–Xagawa shape) or *match the ERC's own contract* by stating
it as an assumption.

**Decision: state it as a named assumption, and make the open reduction
explicit rather than prove Maram–Xagawa.** Two reasons. First, the ERC assumes
the conclusion; proving it is open research the proposal does not depend on.
Second, the naive FO anonymity lift is *false* — under implicit rejection the
decapsulation oracle's re-encryption consistency check leaks which key a crafted
ciphertext is valid under (Maram–Xagawa's counterexample), so `ANO-CCA ≤
ANO-CPA + ε` cannot be had; the honest route needs the extended-anonymity
hypothesis plus a named bad event, which is precisely milestone 1 of
`lean/docs/fo-anonymity-lift.md`.

What landed in `lean/PqStealth/ANOAssumption.lean` (no `sorry`; the assumption
travels as a hypothesis — and note the axiom audit does **not** display
hypotheses: `#print axioms` lists only axioms in the proof term's dependency
cone, so a `Prop` taken as a binder is invisible to it. `ANOAssumption.lean`'s
module docstring says this correctly; an earlier revision of this entry did
not):

- `mlkem768ANOCCA_assumed epsilonANO : Prop` — every ANO-CCA adversary against
  the concrete `mlkem768KEM` (the two-key, Bool-keyed decap oracle of
  `KEMAnonymity.OracleGames`, at `unifSpec`/`ProbCompRuntime.probComp`) has
  advantage ≤ `epsilonANO`. Mirrors the ERC wording.
- `CRYPTREC_ANOCCA_Bundle` — the named side conditions (strong
  collision-freeness, K-PKE strong disjoint-simulatability, correctness) plus
  the conclusion; the three conditions are abstract named arrows (`True`
  placeholders by design) so a future VCVio-security-lemmas discharge is a
  one-line substitution, not a consumer change.
- `scheme3ParallelHybrid768` — the ERC-8441 parallel hybrid at the concrete
  ML-KEM-768 leg; `hybrid768AnonAdvantage` — the advantage the assumption must
  bound.
- `hybrid768_anonAdvantage_le_assumed` — the hybrid-anonymity reduction stated
  as an *assumed implication*: `mlkem768ANOCCA_assumed` ⇒ hybrid anonymity ≤
  `epsilonANO + epsilonBad`. Its obligations are the AND-collapse of Bao–Pan
  (PKC 2026, eprint 2026/396, Remark 1 + Lemma 4 — the ephemeral classical leg
  is recipient-independent) **plus** the CCA decap-simulation bad event; the
  latter is the open ROM-programming hop, so the implication is taken as a
  hypothesis, not a proof.

And the capstone fold-in `Scheme3.scheme3_unlinkAdvantage_le_of_anonAdvantage_le`
(proved, `sorry`-free): the four-term unlinkability bound with the hybrid
anonymity term replaced by any supplied bound — the abstract slot the ERC
assumption plugs into. Axiom guards freeze all of the above at
`[propext, Classical.choice, Quot.sound]` (no `sorryAx`); verification:
`lake build` green (2886 jobs), axiom audit in-build clean.

**Update (`e9b11ee`, `ebaba13` — the full-CCA lift, same branch).** The
statement above is not the whole story, and the entry's own "naive lift is
false" line needs its companion. `KEMAnonymity.lean` now proves
`KEM.ANO_CCA_Advantage_le_of_spr_full`: an adversary that *does* query
decapsulation has ANO-CCA advantage at most the two per-branch SPR terms
against a key-independent ciphertext simulator. That is the extended-anonymity
route D-032 described, not the false `ANO-CPA + ε` step — the bad event is
discharged inside the game decomposition, and the simulator is the
compressed-uniform one (`mlkem768CompressedUniformCiphertext`) so the FIPS-203
compression residual is not re-assumed. The runtime-coherence bundle the
reduction had carried as four hypotheses is discharged once at `probComp`
(`probComp_heval_pure`/`_bind`/`_liftProbComp`, `probComp_hnf`,
`neverFail_of_unifSpec`), which gives the hypothesis-free concrete
`mlkem768_ANO_CCA_Advantage_le_sprTerms` (`SPRTwoHop.lean`) and the scheme-3
fold-in `Scheme3.scheme3_unlinkAdvantage_le_of_sprTerms`. So the ERC-facing
assumption `mlkem768ANOCCA_assumed` stays a *named* term, but the proved chain
reaching it is now complete end to end; the residual is exactly the SPR terms
in the CCA context (Maram–Xagawa Theorem 2), not the ANO-CCA game itself.

**Superseded by the 2026-12-04 update below:** the hybrid reduction is no longer
assumed. What remains assumed is `mlkem768ANOCCA_assumed`, and — importantly —
that predicate quantifies over adversaries with no computational resource bound,
so it cannot be satisfied by any useful `epsilonANO`; every theorem taking it as
a hypothesis is consequently vacuous. The meaningful result is the
per-adversary reduction `KEM.anonAdvantage_parallel_le_of_freeRider₁`.

**Deliberately not done:** the three CRYPTREC conditions are named, not proved
(their concrete FIPS-203 forms belong with VCVio's ML-KEM security lemmas); both
Python checkers were run on the
branch — `check_sizes.py` reports 6 rows, 0 mismatches, and
`check_citations.py` needed two stale `improvements.md` rows
(`KEMAnonymity.lean:226-230`, `:123-126`) refreshed to `733-737` / `629-632`,
which is line drift from this branch's own additions, not a spec change. The
`ui/package-lock.json` lockfile churn is pre-existing workspace state,
untouched by this work.

**Update (2026-12-04, `erc8441/vcvio-port`) — the hybrid arrow is proved.**
*(Caveat added 2026-12-05: the arrow is proved, but its `epsilonANO` is only as
meaningful as `mlkem768ANOCCA_assumed`, which quantifies over adversaries with
no resource bound and therefore cannot hold for any useful ε — so this
inequality is vacuous in practice. The tight statement is the per-adversary
reduction `HybridKEM.anonAdvantage_parallel_le_of_freeRider₁`; see the
2026-12-05 entry and that predicate's docstring.)*

`hybrid768_anonAdvantage_le_assumed` now holds at `epsilonBad = 0`
(`ANOAssumption.hybrid768_anonAdvantage_le_assumed_zero`), via
`hybrid768_anonAdvantage_le_epsANO`: `CiphertextFreeRider ecdhKem` and
`mlkem768ANOCCA_assumed εANO` give hybrid `anonAdvantage ≤ εANO`. The route is
the three-hybrid sum bound (`HybridKEM.anonAdvantage_parallel_le_sum`) with
the free-riding leg-1 term zero, collapsed in
`HybridKEM.anonAdvantage_parallel_le_of_freeRider₁`, then the CPA → CCA bridge
`KEMProfile.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO`. No hybrid-to-leg
projection is used. The bound is on the CPA hybrid game the scheme-3 capstone
consumes; `mlkem768ANOCCA_assumed` itself is still an assumption.

**Update (2026-12-05) — the ANO-CCA assumption is vacuous as stated.**

The 2026-12-04 arrow above is correct but its `epsilonANO` has no content.
`mlkem768ANOCCA_assumed ε` quantifies over *every* `ANO_CCA_Adversary`, and
`ProbCompRuntime.probComp` is the identity runtime with no cost model
(`VCVio/OracleComp/ProbCompLift.lean:126` sets `evalDist = 𝒟` definitionally), so
an "adversary" is any Lean function of unbounded power. Such an adversary can
decide membership in `encaps pk₀`'s image and win with advantage near 1, so no
useful `ε` satisfies the predicate and every theorem taking it as a hypothesis
is empty. The earlier defence that the fixed-ε form "is not asymptotic" was
itself the error: a concrete assumption must bound resources.

**What remains meaningful.** `KEM.anonAdvantage_parallel_le_of_freeRider₁` is a
per-adversary reduction — for every hybrid adversary it exhibits a concrete
leg-2 adversary with at least that advantage. It needs no `ε` and is tight.
Quote that one when the claim has to hold up.

**The fix, scoped as its own item.** Restate the anonymity assumptions with an
adversary budget. The in-tree idiom is a `WriterT` cost oracle
(`VCVio.HashSig.SLHDSA.countAllHashes`, `.../Statement/Game.lean:122`), which
would put a query cap on the `Profile` layer's `indCcaAssumed` /
`anoCcaAssumed` / `mlkem768ANOCCA_assumed` uniformly. That is a research-sized
port, not a doc change.

**Also corrected here.** `Scheme3.lean` no longer claims the collapse "plugs
into" the capstone's `hAnon` slot by itself: `scheme3HybridKEM` additionally
samples a spending public key, so a lemma connecting it to
`scheme3ParallelHybrid768` was needed. *(That lemma has since landed, same day:
`Scheme3.scheme3HybridKEM_anonAdvantage_reduce` is an exact equality
`(scheme3HybridKEM spendingPubGen hk).anonAdvantage adv =
hk.anonAdvantage (scheme3AdvReduce spendingPubGen adv)` for every adversary,
and `ANOAssumption.scheme3_unlinkAdvantage_le_of_hybrid768` uses it to fill
the slot with `epsilonANO`. The slot is closed; the result inherits the
vacuity of `mlkem768ANOCCA_assumed` described above.)* And the claim that ML-KEM
correctness is an "upstream VCVio placeholder" is withdrawn: `PerfectlyCorrect`
is *false* at ML-KEM, since `decapsInternal` re-encrypts and Kyber's compression
is lossy (failure ≈2^-164.8, not 0), so no lemma will ever fill it and
completeness theorems stated under that hypothesis are vacuous at the instance.

## D-034 — Scheme-3 wire-format and fail-closed-scanning invariants machine-checked unconditionally; agreement/completeness ride the existing correctness theorems — **Lean (2026-10-17)**

Following D-032 (the anonymity *assumption*), this entry records the
*unconditional* invariants — facts true by construction, no cryptographic
assumption, no probability — that pin scheme 3's interop contract and its
fail-closed scan behaviour. Recon first: two of the four candidate invariants
were already proved and needed no new work.

**Already proved (not re-done):** sender/scanner shared-secret agreement is
`KEM.parallel_correctOnSupport` / `scheme3HybridKEM_correctOnSupport` — both
KEM legs decapsulate to the component secrets the sender encapsulated, so the
combiner sees identical inputs on both sides; "same `ss` ⇒ same stealth
address" and "`stealth_sk` controls the address" are the detection-completeness
theorems `perfectlyComplete_ofKEMFull` / `scheme3_perfectlyComplete`, each
*conditional* on `PerfectlyCorrect` of the underlying KEM. **That hypothesis is
false at ML-KEM, not merely unproved**: `decapsInternal` re-encrypts the
recovered message and Kyber's compression is lossy, so decapsulation of an
honest encapsulation can fail with probability ≈2^-164.8, whereas
`PerfectlyCorrect` demands probability 1. No upstream lemma will ever fill it —
a δ-correctness restatement is the fix. Completeness theorems stated under
`PerfectlyCorrect` are therefore vacuous at the concrete instance.

**Newly proved (`lean/PqStealth/Scheme3Wire.lean`, all `sorry`-free, axiom
audit `[propext, Classical.choice, Quot.sound]`, no `sorryAx`):**

- `scheme3EphemeralPubKey_roundtrips` — the ERC-8441 §3 `ephemeralPubKey =
  epk ‖ ct` field decodes back to its two components byte-for-byte (built on
  `Invariants.splitBytes_append`). The interop invariant a port must not break.
- `scheme3EphemeralPubKeyEncode_length` — the field is exactly `nepk + nct`
  bytes, *generic in the component packers* (the encoder's codomain is
  `Bytes (nepk + nct)`). This is the load-bearing length fact; the two numeral
  theorems `scheme3_ephemeralPubKey_length_eq_1121` (33 + 1 088) and
  `scheme3_metaAddress_length_eq_1250` (33 + 33 + 1 184) are `rfl` arithmetic over
  the ERC-8441 constants and do **not** by themselves tie those numerals to the
  encoder — which is why the generic statement is the one to cite. The decoder is
  total on fixed-length input: a wrong-length field does not have the type, so
  length rejection is *structural*, never a runtime crash.
- `mlkem768_decaps_total` — ML-KEM decapsulation is total: implicit rejection
  returns a pseudorandom secret, never an error (FIPS 203; ERC-8441 §2.7), by
  `rfl` on `MLKEM.asKEMScheme.decaps`.
- `mlkem768_scan_is_total_and_pure` — `ofKEMFull`'s scan of *any* announcement
  against *any* tracking key is a pure, total check with no failure path; the
  match verdict is decided by the auxiliary comparison alone. This is the
  machine-check of ERC-8441 §2.7's "a scanner MUST NOT treat a successful
  decapsulation as a match": a foreign ciphertext yields `false`, not an
  exception — the DoS-resilience property.

Verification: `lake build` green (2886 jobs), axiom audit in-build clean.
Wired into `PqStealth.lean` and guarded in `Axioms.lean`. `check_sizes.py`
reports 6 rows, 0 mismatches — this entry changes no byte size — and
`check_citations.py` is clean after the D-032 refresh noted above. The
`ui/package-lock.json` churn is pre-existing and untouched.

## D-035 — A uniform 1,088-byte ciphertext simulator is inadmissible for ML-KEM-768: the encoding residual is a constant, so every capstone now uses the compressed-uniform simulator — **FINDING / Lean (2026-10-28)**

The SPR route needs a *key-independent* ciphertext simulator, and the textbook
pick — uniform over the FIPS 203 ciphertext layout — was used by the ML-KEM-768
decompositions since D-013. It is not merely loose: it is **invalid**, and the
number is computable.

**The arithmetic.** `Compress₁₀ : ZMod 3329 → ZMod 1024`, and
`3329 = 3·1024 + 257`. So 257 output values have four preimages and 767 have
three, and a uniform coefficient lands on a four-preimage output with
probability `1028/3329 ≈ 0.3088` rather than `257/1024 ≈ 0.250977`. Exact
total-variation distances, recomputed by `lean/scripts/check_simulator_distances.py`:

| object | distance from uniform |
|---|---|
| one `u` coefficient (`du = 10`) | `197119/3408896 ≈ 0.0578248794` |
| 768 `u` coefficients | `0.9262656353` |
| 256 `v` coefficients (`dv = 4`) | `0.0073880701` |
| the whole 1 088-byte ciphertext | `0.9262656353` |

A residual of `0.93` is a constant, so `SPR ≤ MLWE + ε_encoding` with a
negligible `ε_encoding` is **false** against that simulator. The earlier
statements were true but vacuous: they could only be instantiated at
`ε_encoding ≥ Θ(1)`.

**What changed in Lean.**

- `mlkem768CompressedUniformCiphertext` (now defined in `MLKEM.lean`, as
  `randCt`) is the simulator on every ML-KEM-768 capstone. It draws uniform
  `(u, v)` in `R_q^k × R_q` and applies FIPS 203's own `compressDU`/`compressDV`
  then byte encoding — the last idealized game's own distribution — so
  `encodingRegularity_mlkem768CompressedUniformCiphertext` proves the residual
  is exactly `0`.
- `mlkem768_unlinkAdvantage_le_full_decomposition` and
  `mlkem768_sprAdv_le_two_hop_decomposition` are retargeted to it.
- `mlkem768_sprAdv_le_mlwe` and `mlkem768_sprAdv_le_three_mlwe` (the uniform-byte
  specializations) are **deleted**, with their axiom guards. They had no
  consumers.
- `pkOf`/`ctOf`/`uniformKeygen`/`randCt` and the three ring `SampleableType`
  instances moved from `SPRTwoHop.lean` down to `MLKEM.lean`, so each thing has
  one definition; `SPRTwoHop` keeps only what needs `LearningWithErrors`.
- `mlkem768UniformCiphertext` survives, documented as inadmissible, so the
  reason is stated where the number is.

**Why machine-checking the distance was dropped.** The fibre histogram is
`decide`-provable but costs minutes per goal at `maxRecDepth 10^6`, and
`native_decide` would inject `Lean.ofReduceBool` into the axiom audit — a
weakening of the `[propext, Classical.choice, Quot.sound]` policy for one
arithmetic fact. The figures are instead recomputed by
`lean/scripts/check_simulator_distances.py` (stdlib only, 21 checks: the fibre
histograms, both halves' exact product distances, the joint distance, the
`epk` count, the coefficient counts, and a presence check that the numbers
quoted in `MLKEM.lean` and `lean/docs/spr-two-hop.md` still match), wired into
`.github/workflows/lean.yml`. Doc drift is now a CI failure.

**The same trap in scheme 3's `epk`, 256× worse.** A 33-byte SEC1-compressed
secp256k1 point is one of `2^264` strings; exactly `p − 1` of them decode (two
parity tags per on-curve x-coordinate, and `x³ + 7 = 0` is unsolvable mod `p`, so
no x contributes both). A uniform-33-byte `epk` simulator is therefore at
`1 − (p−1)/2^264 = 255/256 = 0.99609375`: it fails to parse 255 times in 256.
The ECDH leg of the scheme-3 hybrid must be simulated with a real curve point —
free, since an honestly generated `epk` is recipient-independent (Bao–Pan
PKC 2026 Remark 1 + Lemma 4, the `AND`-collapse cited in D-032). Recorded before
for X-Wing (`docs/research/xwing-hybrid-kem.md`); this entry ties it to scheme 3.

**Boundary, unchanged.** This is a proof-engineering result, not a protocol
result. ERC-8441's own text assumes ML-KEM-768 is ANO-CCA against *real*
ciphertexts; the simulator is internal to the reduction, so the ERC's assumption
and every byte of scheme 3 are unaffected. What the finding buys is that the
reduction no longer carries a vacuous term — and that the naive simulator can be
ruled out on paper with a two-line argument.

Verification: `lake build` green (2886 jobs), axiom audit clean, no `sorryAx`;
`check_citations.py` 35 citations / 0 problems; `check_sizes.py` 6 rows /
0 mismatches; `check_simulator_distances.py` 21 checks / 0 failures.

## D-036 — ERC-8441 stays outside this repository; the repo is the EPF cohort artifact and decision log for our own scheme — **LOCKED (2026-10-28)**

External work converged on the same design space: a stealth-address proposal
for post-quantum recipients with an ML-KEM-768 (and hybrid) discovery layer. Its
first public text was the author's draft repository, opened **2026-08-27**; its
PQ-anonymity design was posted on ethresear.ch on **2026-09-28** (topic 26094 by
`namnc` — this repository replied the same day), and its ERC text was opened as
`ethereum/ERCs#2059` on 2026-10-09 and merged as **ERC-8441** on 2026-10-29 —
concurrent with this work, not earlier than it (see "Not prior art" below). It
is similar to, and in places ahead of, what this project specifies. It is
**not** merged into, cited as normative by, or vendored into
this repository, and it is not a dependency of any implementation here.

**Decision.** This repository stays the record of *our* EPF cohort work: the
scheme we specify, the vectors it generates, the proofs we checked, the
decisions we made and the reasons for them. ERC-8441 is at most material for a
human comparison — never a second scheme compiled, mirrored, or re-exported from
here.

**Not prior art (user, 2026-10-29; sources verified 2026-10-29).** The claim
holds, but three public artifacts precede the post that a reader is most likely
to cite, and the earlier "around 2026-10-01" figure matched none of them:

1. **Public draft repo — 2026-08-27.** `namnc/pq-stealth-scheme3-public` was
   created `2026-08-27T12:33:38Z`; its first commit (`e6dcba0`,
   `spec/ERC-VVVV-schemeid3.md`) is `2026-08-30T03:22:05Z`. This is the earliest
   *public* text of the proposal.
2. **Design disclosure — 2026-09-28.** "PQ anonymity for Stealth Address
   Protocol", ethresear.ch topic
   [26094](https://ethresear.ch/t/pq-anonymity-for-stealth-address-protocol/26094),
   created `2026-09-28T01:05:52Z` by `namnc`; the sibling spending post (topic
   26095) is `2026-09-28T01:09:06Z`. This repository replied in that thread the
   same day (`2026-09-28T08:54:43Z`), and D-029 (2026-09-29) argues against the
   thread's combiner — the engagement is on our own record, not reconstructed.
3. **Normative text — 2026-10-09 → 2026-10-29.** Opened as
   `ethereum/ERCs#2059` on 2026-10-09, Magicians thread
   ([29923](https://ethereum-magicians.org/t/29923)) the same day, merged as
   ERC-8441 on 2026-10-29 (commit `4878022`). The frontmatter's `created:
   2026-08-28` is the authors' self-reported drafting start (consistent with
   artifact 1), **not** a disclosure date; quote artifact 1 instead.

Every artifact postdates our implementation, vectors, contracts and proofs:
first commits 2026-08-06/07, JS client 2026-08-14, Lean core 2026-08-17, and the
target scheme ID `2` chosen 2026-08-26 06:18Z (`c9fc5b9`) — i.e. **~30 h before
the author's public repo existed**. D-013's game layer is 2026-07-31 and
D-024's format-`0x02` commitment 2026-09-04. It is therefore a **concurrent**
design that converged on the same space, not an earlier disclosure we built on
or failed to precede. Nothing in this repo is derived from it, and no claim of
priority either way should be read into this record.

**Scope of the claim.** "Not prior art" is about *this repository's* derivation
history, not a legal priority position. The honest statement is narrow and
checkable: our scheme-ID-`2` selection (`c9fc5b9`, 2026-08-26 06:18Z) predates
the author's public repo by ~30 h; the format-`0x02` commitment (D-024) is
2026-09-04; and the `ml-dsa-44-commit/v0` profile (`f8b0f77`, 2026-09-27
23:28Z) predates the 09-28 ethresear.ch post (01:05Z) by 1 h 37 min — with the
post's own first reply from this repository at 08:54Z the same morning. Date a
specific artifact rather than the project. Quote the dates above; never "around
October 1".

Concretely:

1. No ERC-8441 modules, pages, or decision records land on `main`. The
   `feat/erc-8441-scheme3-lean` branch carries that work (hybrid-KEM
   constructor, scheme-3 wire model, ANO-CCA capstones) and stays out; its
   `docs/DECISIONS.md` numbers D-036–D-038 are therefore **not** part of this
   log, and a future merge would have to renumber them against this entry.
2. Review scratch — notes, PR comment drafts, anonymity supplements under
   `docs-review-ws/` — is untracked and now gitignored. It is working material
   for reviewing somebody else's proposal, not an artifact of ours.
3. The generated proof browser must never publish a module the repository does
   not contain. `lean/scripts/gen_browser.py` previously only ever added
   pages, so pages generated on a branch survived its removal and
   `wiki/scripts/sync.mjs` (which mirrors `lean/docs-proofs/*.md` wholesale)
   would publish them. It now prunes pages with no matching
   `lean/PqStealth/<Module>.lean`, which is what removed the leftover
   scheme-3/ANO-CCA pages from a local tree.

**Why record it at all.** Because "we did not do this" is itself a decision
with a reason, and this repository is the place the reasoning survives
alongside the work that was done. Anyone reading the log should not have to
reconstruct from an absent branch whether the omission was an oversight or a
choice.

**Enforcement (2026-10-29).** The rule is now mechanical rather than a review
habit: `scripts/check_scope.py` scans every file that would land on `main`
(tracked, plus untracked and not gitignored) for identifiers that only exist in
that work tree — `Scheme3Wire`, `ANOAssumption`, `ClosedUnlinkability`,
`HybridKEM`, `fo-rom`, `scheme3-…`/`scheme-3-…` — and the `scope` job in
`.github/workflows/ci.yml` runs it. The bare string `8441` is deliberately not
matched: prose that records the separation must stay legal, and four hex digits
occur inside vector constants by chance. A planted `Scheme3Wire` was verified to
fail the check. *(Amended 2026-11-25, D-040: the scheme-3 work tree is
in-repo on its gated branch; the prohibition now applies to `main` only.)*

**What it does not change.** Scope under D-024/D-025 is unaffected: the
key-exchange ERC remains the deliverable, spending stays supporting research.
No vector, contract, proof, or measurement in this repo depends on ERC-8441.

## D-037 — The in-repo cohort proposal is the canonical text; the upstream cohort copy is refreshed from it — **LOCKED (2026-10-29)**

Question (audit B01-F1, 2026-10-29): two copies of the cohort proposal exist — this
repository's `projects/pq-sap.md` and
`eth-protocol-fellows/cohort-seven/projects/pq-sap.md` — and they have diverged, so
every "the proposal says" statement in outside communication is ambiguous.

**Measured drift (2026-10-29).** 86 diff lines, 47 changed lines, all in the
repository's favour. The repo copy carries: the Hegotá/EIP-8141 roadmap reference;
"we dropped the Curvy run on purpose" with the measured 67,580-gas announcement
(anchored at D-011 and `python/benchmarks/onchain_results.json`); construction-A
pseudocode with the ML-DSA spending keypair rather than a second ML-KEM keypair;
and the cost-report status. The cohort copy still says "The Curvy run and the L2
pricing are still to do" and keeps the `prooving` / `existiing` typos.

**Decision.** `projects/pq-sap.md` is canonical. The cohort PR is refreshed *from*
it; the cohort copy is never edited in place, because the next refresh would
overwrite those edits. The tracked copy now carries that instruction in a header
comment so the split cannot silently re-form.

**What this does not settle.** Pushing the refresh needs credentials this session
did not have (`git push --dry-run` to `Skanislav/pq-sap` failed authentication);
until the upstream PR is updated, the safe wording in outside communication is "our
repository's proposal text", with the commit hash, not "the cohort proposal".

*(Superseded, 2026-10-30 — see D-039.)* The refresh never happened: the cohort PR
**was** merged on 2026-10-30 as `c392779`, carrying the pre-retrospective text, so
the divergence this entry describes is now permanent upstream and cannot be
resolved by refreshing it. The in-repo copy has moved out of `projects/` and the
two-copy arrangement is retired. The measurement above stands.

## D-038 — The cohort proposal is revised into a retrospective; the spend stretch goal is closed and the successor-work rule is recorded — **LOCKED (2026-10-29)**

End of cohort. Two editorial decisions and one factual one.

**The tracked proposal becomes a retrospective.** [`PROJECT_RETROSPECTIVE.md`](PROJECT_RETROSPECTIVE.md)
keeps the proposal's structure (motivation, research question, deliverables, roadmap,
challenges, success criteria, resources) but each section now separates **"As
proposed"** from **"Outcome"**. This is deliberate: the value of a cohort artifact
at the end is the delta between what was planned and what exists, and rewriting
the text into a pure post-hoc description would delete the evidence that the
plan was ever different. The success criteria are scored rather than restated —
four of five met, the first (a frozen ERC draft with normative text) explicitly
partial, with the reason named. (Path updated 2026-10-30; the file left
`projects/` under D-039.)

**The spend stretch goal closes as delivered, not as required.** The
[stretch-goal report](research/stretch-goal-report.md) assembles the requested
measurements — speed, gas, end-to-end implementation, ZK ownership proof — and
keeps them outside the ERC's conformance surface. The verdict it records is that
post-quantum spending is possible today at 0.19 M (direct C13) to 3.54 M (ZK
proof) gas per spend versus 13.68 M for an on-chain ML-DSA verify, but that the
ZK route is a *privacy* purchase rather than a cost saving, and the genuinely
cheap routes (EIP-8164 native keys at 50 k, EIP-8288 aggregation at a proposed
3 k/30 k per dependency) are protocol changes a scheme ID cannot deliver. No
claim in the ERC package depends on any of it.

**If a similar proposal arises, contribute to the existing effort.** Recorded
because it is a judgement about where effort is worth spending, not a
description of this repository: the remaining risk in PQ stealth addresses is
the concrete commitment/address privacy composition, the normative text and its
review, and protocol-native spending — not the absence of an implementation.
New work should adopt this repository's vectors, deployment binding and per-route
gas table and target the open security composition, rather than produce a
seventh independent design.

**Two provenance defects fixed while assembling the report.** Both are in
living documents; the dated entries keep their text and gain a correction note
(D-011).

- `onchain_cost.py` reported `measured_gas` on *every* row it modelled, so
  `announce_dksap` carried the PQ row's 67,580 with a `-59.54%` "error". DKSAP
  was never measured on chain. `measured_gas`/`error_pct` are now `None` unless a
  measurement is passed in explicitly.
- The model reproduces the measurement to 0.04%, not to the gas: 67,550 on the
  committed vectors against 67,580 measured, the residual being the
  zero/nonzero-byte split of the encoded arguments. Every "0.00% error" claim is
  now ≤0.04%.
- The native scan slope in circulation had two values; 22.6 µs
  (1,809 ms / 80,000) is the one that reproduces from the committed row, and the
  cost report and benchmarks README now quote it and say so.
## D-039 — The cohort proposal leaves `projects/`; the retrospective is the single copy, filed with the docs — **LOCKED (2026-10-30)**

Question. The cohort PR merged on 2026-10-30 as `c392779` carrying the
pre-retrospective text, so D-037's "refresh the upstream copy from ours" is dead:
the public cohort artifact states the 5,633-byte Construction A meta-address as
the default and lists ERC-6538 in scope, which no longer matches what this
repository implements. A file that (a) restates a design decision the project
overturned, (b) duplicates content already in `docs/`, and (c) exists only to be
copied upstream is a liability in the artifact trail.

**Decision.** `projects/pq-sap.md` → [`docs/PROJECT_RETROSPECTIVE.md`](PROJECT_RETROSPECTIVE.md).
`projects/` is emptied and removed. The document is kept — it is the only record
of the planned-versus-delivered delta (D-038) — but it is filed with the
decision log and the specs, where a reader looking for "why does this repository
look like this" is already standing, rather than under a directory whose entire
purpose was to hold a copy of someone else's artifact. Its 18 former
`../docs/…` links became same-directory links, and the header no longer claims
canonical-source status it cannot enforce.

**Not done, deliberately.** No history rewrite: `git log --diff-filter=D --
projects/pq-sap.md` still recovers the old path, and the merged cohort commit is
permanent. Deleting the text from this repository would also delete the only
copy of the retrospective, since the cohort repo has the plan and not the work.

**What this does not change.** No vector, contract, proof, measurement, or claim
in the ERC package referenced `projects/pq-sap.md`; `README.md` is the only
inbound link and it is updated in the same change.

## D-040 — The D-032/D-036 boundary is amended in one direction: scheme-3 work is in-repo on its gated branch, and ERC-8441 remains unmerged, uncited as normative, and un-vendored — **AMENDMENT (2026-11-25; branch `erc8441/vcvio-port`)**

D-036 (ERC-8441 stays outside this repository) records the 2026-10-28 separation,
enforced mechanically since 2026-10-29 by `scripts/check_scope.py` and its `scope`
CI job. That entry was written when the scheme-3 layer lived only on
`feat/erc-8441-scheme3-lean`, outside this repository's history. It now lives on the
gated branch `erc8441/vcvio-port` (PR 60): the same work this repository authored and
proved — the scheme-3 wire model, the ANO-CCA capstones, the concrete ERC-8441
scheme layer with its own hash modules and known-answer tests — brought in-repo under
a decision-numbering scheme agreed in advance with the main-side log (this entry).

**Amended: D-032/D-036's "stays out of the repository" clause.** From 2026-11-25 the
scheme-3/ERC-8441 work tree is part of this repository on its gated branch. The
`scope` job's prohibition applies to `main` only; it red-fails the PR until merge, and
the checker's identifier and path list stays authoritative as written. `check_scope.py`
itself needs no change: it already scans exactly the tree that would land on `main`,
which is unchanged by an out-of-scope branch.

**Not amended: everything else.** D-024/D-025 scope is unaffected — the key-exchange
ERC remains the deliverable. ERC-8441 remains *not* a dependency of any implementation
here: it is still not merged into, cited as normative by, or vendored into any
implementation surface; its text and vectors enter the repo only as SHA-256-pinned
conformance data behind the second-implementation harness
(`python/erc8441_ref/`, pins in `lean/docs/pins-2026-11-17.md`), and the Lean modules
name the ERC constants as checked conformance data, not imported design. The Lean
G6 layer (`Erc8441Concrete`, `Crypto/Keccak`, `Crypto/Sha256`, `Crypto/KAT`) is
compiled against upstream's own `SLHDSA.Concrete` SHA-2/Keccak implementations —
upstream code, not ERC-8441 work. The "not prior art" record stands unchanged.

**Why an amendment rather than a silent merge.** D-036's own text predicts the
collision ("a future merge would have to renumber them against this entry"). The
numbering was instead fixed in advance: the scheme-3 entries travel renumbered
(D-032 ANO-CCA, D-034 scheme-3 wire invariants, D-035 compressed-uniform simulator,
splice-resolved against main's log), D-036 keeps its number and its meaning as the
boundary record, and this entry is the dated marker that the boundary moved. Nothing
renumbers D-036 itself; `check_scope.py` keeps red-failing every PR that would carry
scheme-3 identifiers to `main` — including this branch, until the merge it gates.
## D-041 — The scheme-3 scope gate is retired now that the cohort is complete — **AMENDMENT (2026-12-11)**

D-032 kept ERC-8441 / scheme-3 work off `main`, enforced by a mechanical check
(`scripts/check_scope.py` and its `scope` CI job). That boundary existed to keep
this repository the record of *our* EPF cohort artifact while it was being
delivered. The cohort is over and its results are posted; the rationale for the
boundary no longer holds, and the check is now dead weight that would reject
the scheme-3 work it was built to hold back.

**Amended.** `scripts/check_scope.py` and the `scope` CI job are removed. There
is no longer a mechanical prohibition on scheme-3 / ERC-8441 identifiers or
paths on `main`; the scheme-3 layer may land on `main` like any other change.

**Not changed here.** D-032 keeps its text and its number; this entry is the
dated marker that the boundary is lifted. `docs-review-ws/` stays gitignored
scratch. Whether and how the scheme-3 work merges is a separate change, not
implied by removing the gate.
