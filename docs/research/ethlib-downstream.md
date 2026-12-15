# EthLib: what it is, what it does not cover, and how this repo relates to it

*2026-12-06, trimmed 2026-12-15. Answers the working-group action item from the
2026-11-16 call ("rewrite the stealth address specification assumptions from
scratch into the EthLib library"). The item cannot be done as written; this note
records why, and what a downstream relationship would and would not give us.
Companions: `flexible-kem-schema.md` (what a scheme needs from a KEM),
`kem-agility.md` (what a swap can and cannot buy), `vcvio-mlkem-gap-analysis.md`
(the shipping-side gap analysis).*

## 1. The short answer

**EthLib does not accept this work, by its own rule, and that rule is about
scope rather than about Lean.** Three facts settle it:

- **An Ethereum application ERC is out of scope.** `ARCHITECTURE.md` decides
  where a specification lives by the EIP-7723 upgrade stages: "An EIP that no
  upgrade has yet considered stays outside EthLib", and such work should either
  live in a fork or be done by "another project [that] can also import a pinned
  revision of EthLib and build on it". ERC-5564 and ERC-8441 are application-layer
  standards with no upgrade slot, so no version of this material enters `master`.
- **The exception route is closed.** A standard outside the EIP process can enter
  only as an exception the maintainers pick and record in an issue, and "No
  component is on the list today."
- **The KEM layer would not fit even as a model.** EthLib's models cover
  questions about primitives the protocol already uses (signature unforgeability,
  commitment binding). A KEM-anonymity game for an unreferenced application ERC
  has neither a specification to attach to nor a layer to sit in.

So the correct response to the action item is not a partial rewrite. It is a
stated reason plus a delivered contribution along the route EthLib itself names:
**be the downstream project that pins EthLib.**

## 2. What EthLib has that this repo lacks

EthLib is `ethereum/EthLib`, "formally verified Ethereum primitives, written in
Lean", CC0, default branch `master`. The foundations match ours exactly — Lean
`v4.36.0`, Mathlib `fc4f59e5` — so there is no toolchain migration.

Its `EthLib/Cryptography/Secp256k1/` specification covers the curve to a depth
this repo does not attempt: `Field`, `Montgomery`, `Inverse`, `Sqrt`, `Curve`
(the SEC 1 §2.2.1 group law), `MulAdd`, `Encoding`, `Ecdsa`, `Recovery`, `Sign`
(RFC 6979), `Ecdh`, `Address`. The proofs cover the fields by Pratt certificate,
the group order (`card_point`), that every on-curve point is a multiple of the
generator, encoding round-trips, ECDSA correctness and low-s malleability,
recovery both ways, and, for ECDH, `ecdh_comm` plus `exists_ecdh_eq_ok` for two
nonzero keys.

Two consequences for us:

- **The EC leg could be stated on the real curve.** EthLib supplies a
  `Module (ZMod Fn.modulus) curve.Point` (`Order.lean:126`, over `card_point`), so
  the ECDH leg of scheme 3 could be an instantiation on secp256k1 instead of an
  abstract model. Nothing here does that yet.
- **The byte layer would shrink.** `Fn.ofBytes?` rejects out-of-range values rather
  than reducing them, matching ERC-8441's `offsetScalar` rule, and `ByteOrder`'s
  `ofBE_toBE_of_lt` covers what our `natOfBE_bytesBE_32` re-proves by hand.

## 3. What EthLib does not have, and we must keep

| Needed by us | Status in EthLib |
|---|---|
| SHA3-256 | **Absent.** `Hash/Keccak.lean` defines `keccak256`/`keccak512` only. SHA3-256 appears solely as a padding contrast at line 455. The ERC-8441 combiner needs it, so it stays ours. |
| ML-KEM / any PQ primitive | Absent entirely. No KEM module, no PQ content. |
| Stealth-address offset derivation | Absent. EthLib has SEC 1 ECDH, which returns the x-coordinate; the offset construction is not in it. |
| Constant-time guarantee | **Explicitly disclaimed.** `SOUNDNESS.md` gap A3: "no constant-time claim". Fine for a Lean model; not fine as a path for real spending or viewing secrets. Those keep the libsecp256k1 FFI route. |
| `native_decide` | Rejected outright (`check-decls` fails on any new use). Our eight hash KATs could not move upstream as they stand. |

## 4. Correcting the free-rider intuition

An earlier draft of this note proposed sending EthLib a lemma to the effect that
a KEM whose ciphertext embeds the recipient public key makes anonymity free to
win, treating EthLib's ECDH as such a KEM. **That is backwards, and the mistake
is worth recording because it is easy to make.**

`CiphertextFreeRider` (`ANOAssumption.lean:211`) requires the leg's *ciphertext
marginal* to be **independent** of the recipient public key:

```
∀ pk pk', 𝒟[Prod.fst <$> ecdhKem.encaps pk] = 𝒟[Prod.fst <$> ecdhKem.encaps pk']
```

A KEM that embeds the public key in its ciphertext is the **counterexample** to
this hypothesis, not an instance of it. The free rider is the good case: a leg
whose ciphertext reveals nothing about the recipient contributes exactly zero
anonymity advantage (`anonAdvantage_eq_zero_of_freeRider`). ECDH with
`R = r·G` as the ciphertext is a free rider; ECDH with `pk` inside the
ciphertext is not.

Two further points follow. EthLib has no "secp256k1 offset construction" to
criticise — it has SEC 1 ECDH and nothing stealth-shaped. And a KEM framing of
it would have no published source, failing EthLib's rule that every definition
names the document it implements. **No free-rider lemma goes upstream.**

The generic results themselves — `anonAdvantage_eq_zero_of_freeRider`,
`anonAdvantage_parallel_le_sum` — belong in VCVio's
`CryptoFoundations/KeyEncapMech/`, where `ANO.lean` already lives, not in EthLib.

## 5. What we do not do: contribute upstream

**No contribution to EthLib is planned.** This section records the reasoning so
it is not re-litigated.

A curve-only lemma would fit — uniqueness of the private key for a public key,
i.e. injectivity of `k ↦ k • G`, filling a gap between the docstring of
`exists_eq_mul_generator` ("for one scalar `k`") and its statement (existence
only). It would need no new imports and no VCVio. We are still not sending it:

- The action item is about *our* assumptions, not about EthLib's backlog. Adding
  a lemma we happen to want is a favour to us, and it costs EthLib's maintainers
  review time for something no protocol rule needs.
- EthLib accepts a specification contribution when a rule the protocol uses is
  missing. Nothing in the protocol uses this.
- It is not a prerequisite for anything here. Section 7 items 2 and 4 depend on
  EthLib's *existing* lemmas; none of them needs one we would add.

If this changes, the note will say so explicitly. Until then, treat any mention
of an EthLib pull request in this repository as stale.

## 6. Dependency direction and pins

Becoming a downstream consumer is the supported route: EthLib's `ARCHITECTURE.md`
names it, `tests/downstream/Consumer.lean` exercises it, and CC0 places no
obligations on this repo.

EthLib pins VCVio at `de1c84d6` (2026-11-29), the same revision this repo uses
(`lean/docs/vcvio-pin.md` has the bump record and the PolyFun coupling). Treat
EthLib, VCVio and Mathlib as **one pin**: pin EthLib by commit, never by `master`,
and take VCVio from whatever that commit pins. Do not run a split pin.

Build with bounded parallelism (`LEAN_NUM_THREADS=3 lake build`). At the default
this tree can exhaust file descriptors and report failures that are not code
errors (`Too many open files`, `failed to load header ... unexpected end of input`).

## 7. Not started

Nothing below is done, and none of it is on the critical path of the current PRs.

1. Add a pinned `require EthLib` and prove that a scratch file imports
   `EthLib.Cryptography.Proofs.Secp256k1.Order` from our non-module package.
2. Move `Erc8441Concrete` onto EthLib's `Fn`, `Fn.ofBytes?`, `ByteOrder` and
   `encodeCompressed`, and keep our SHA3-256.
3. State the refinement from concrete `ecdh` to the scheme-3 EC leg. This is the
   real missing link: `Erc8441Concrete` is imported only by the root module and
   `Axioms.lean`, so no theorem connects the byte layer to `Scheme3`'s abstract
   model.
4. Report back to the working group: quote the scope rule and state that the KEM
   assumptions' home is VCVio. No upstream PR is offered.
