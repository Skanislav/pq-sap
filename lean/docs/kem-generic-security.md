# KEM-generic stealth-address security

Status: describes `PqStealth/KEMProfile.lean` and `PqStealth/MLKEMProfile.lean`
as landed. Companion to [`announcement-model.md`](announcement-model.md) (the
`ofKEMFull` decomposition this layer parameterises) and
[`../../docs/SECURITY_ANALYSIS.md`](../../docs/SECURITY_ANALYSIS.md).

## Why a KEM-agnostic layer

The stealth-address construction is not special to ML-KEM. Mikić–Srbakoski–Praška,
*Post-Quantum Stealth Address Protocols* (ePrint 2025/112, arXiv 2501.13733),
present three schemes — **LWE SAP** over FrodoKEM, **RLWE SAP** over NewHope,
and **MLWE SAP** over Kyber — whose only difference is the KEM they
encapsulate under. The recipient's stealth public key is

```
P = A·XOF(S) + e₁          (RLWE/LWE and, in Kyber's terms, MLWE)
```

and the security argument is identical: `S` is hidden by the KEM, the address
`P` is unlinkable because the mask `XOF(S)` is pseudorandom, and discovery is
complete because the KEM is correct. Swapping Frodo for NewHope for Kyber
changes parameters, not proofs.

This tree had the same structure scattered through it: `KEMAnonymity` and
`HybridKEM` are already KEM-generic, but the capstones and the ERC-8441
assumption were written at ML-KEM-768's concrete FIPS-203 types, so reusing the
argument for another KEM meant re-deriving the chain. `KEMProfile` extracts the
generic half; `MLKEMProfile` is its single KEM-specific consumer.

## The interface

`KEMProfile.lean`, all over an arbitrary `KEMScheme (OracleComp unifSpec) K PK SK C`:

| Name | Statement |
| --- | --- |
| `KEM.indCcaAssumed kem ε` | every decapsulation-querying IND-CCA adversary has advantage `≤ ε` (VCVio's `KEMScheme.IND_CCA_Advantage`, read as a `Prop`) |
| `KEM.anoCcaAssumed kem ε` | every ciphertext-only, decapsulation-querying ANO-CCA adversary has advantage `≤ ε` (the game of `KEMAnonymity.OracleGames`) |
| `KEM.StealthProfile K PK SK C` | a KEM bundled with both bounds: `kem`, `εIND`, `εANO`, `indCca`, `anoCca` |
| `KEM.StealthProfile.ofAssumed` | package a KEM from the two bounds |
| `KEM.unlinkAdvantage_le_of_profile` | profile-parametric four-term unlinkability bound |
| `KEM.perfectlyComplete_of_profile` | detection completeness from KEM correctness, KEM-agnostic |

`MLKEMProfile.lean` then proves

```
KEM.mlkem768AnoCcaAssumed_eq : mlkem768ANOCCA_assumed ε = anoCcaAssumed mlkem768KEM ε
```

by `rfl`: the ERC-8441 assumption is *definitionally* the generic one, because
the generic definition was written to reproduce the concrete statement's shape.
`KEM.mlkem768Profile` packages ML-KEM-768 as a `StealthProfile` from its two
bounds.

## What the generalisation buys, precisely

A consumer that needs stealth unlinkability now states

```
(P : StealthProfile K PK SK C) (auxGen) (adv)
  : (ofKEMFull P.kem auxGen).unlinkAdvantage adv ≤ sshP true + auxKeyIndep + P.εANO + sshP false
```

No anonymity hypothesis appears at the call site: the `εANO` slot is filled by
`KEM.anonAdvantage_le_epsilonANO`, which derives it from the profile's own
`anoCca` field.

and never mentions ML-KEM, Kyber, lattices, or a parameter set. Supplying
`P` for a new KEM is `StealthProfile.ofAssumed` applied to that KEM's two
bounds; the bound itself is proved once, here. The tests that this really is
generic:

- an arbitrary **parallel hybrid** of two abstract KEMs is a `StealthProfile`
  as soon as its two bounds are supplied (no new proof — this is
  `StealthProfile.ofAssumed (parallel kem₁ kem₂ …)`);
- the generic capstone applies verbatim at `mlkem768KEM`, and the ML-KEM-768
  assumption that a consumer holds is the generic one by `rfl`. This is landed
  as `KEM.mlkem768_unlinkAdvantage_le_ofProfile`, the end-to-end witness: the
  only anonymity input is `anoCcaAssumed mlkem768KEM εANO`, with no separate
  CPA-anonymity hypothesis at the call site.

## What it does NOT do

The generic layer proves *no KEM secure*. It proves that the stealth-address
argument depends on a KEM only through IND-CCA and ANO-CCA, and it exposes
exactly those two as the interface a new KEM must meet. The concrete
reductions — seeded-MLWE decomposition of the SPR terms (`SPRTwoHop`,
`ClosedUnlinkability`), the implicit-rejection FO lift of ANO-CPA to ANO-CCA
(`docs/fo-anonymity-lift.md`), the CRYPTREC side conditions (`ANOAssumption`) —
stay KEM-specific and stay where they were. A FrodoKEM or NewHope instantiation
would bring its own IND-CCA and ANO-CCA analyses; this layer is what they plug
into.

## The CPA → CCA anonymity bridge

`unlinkAdvantage_ofKEMFull_le` names the **CPA** anonymity game
(`anonAdvantage`: no decapsulation oracle), while a `StealthProfile` carries the
**CCA** bound. Those are different games, so the CCA field cannot be dropped
into the CPA slot without justification. `KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO`
supplies it: the one-phase `UnlinkAdv` embeds into the two-phase CCA adversary
via `ANO_Adversary.toANO_CCA` (which never queries the oracle), the
pre-challenge phase is `pure`, and the post-challenge `simulateQ` collapses by
`simulateQ_toANO_CCA`. The two games are then **equal**, not merely close, so
no cryptographic loss enters the bridge — the cost of the CCA notion is already
inside `εANO`'s value.

That equality is what lets `unlinkAdvantage_le_of_profile` discharge its
anonymity slot with `P.epsilonANO` and no extra hypothesis.
