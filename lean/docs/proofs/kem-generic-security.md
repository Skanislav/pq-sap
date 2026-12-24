# KEM-generic stealth-address security

Status: describes `PqStealth/KEM/KEMProfile.lean` as landed. It parameterises the `ofKEMFull`
decomposition in `PqStealth/KEM/KEMAnonymity/`.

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
`HybridKEM` are already KEM-generic, but the security assumptions were written
at ML-KEM-768's concrete FIPS-203 types, so reusing the argument for another KEM
meant re-deriving the chain. `KEMProfile` extracts the generic half.

## The interface

`KEM/KEMProfile.lean`, all over an arbitrary `KEMScheme (OracleComp unifSpec) K PK SK C`:

| Name | Statement |
| --- | --- |
| `KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO` | the CPA anonymity advantage of a one-phase adversary **equals** the ANO-CCA advantage of its oracle-ignoring embedding `unlinkToANO` |
| `KEM.unlinkAdvantage_le_of_anoCca` | four-term unlinkability bound for `ofKEMFull`, with the anonymity slot the ANO-CCA advantage of the named adversary `(unlinkToANO (adv.cipherOf auxGen)).toANO_CCA` |
| `KEM.perfectlyComplete_ofKEMFull` (`KEMAnonymity`) | detection completeness from KEM correctness, KEM-agnostic |

There is no bundle of the form "a KEM plus two `ε` bounds". An earlier version had
`indCcaAssumed`, `anoCcaAssumed` and `StealthProfile`; they were removed because they
state "every adversary has advantage at most `ε`", which no real KEM satisfies at a
useful `ε` (see "What it does NOT do"). A concrete KEM's anonymity is cited as the value
`ANO_CCA_Advantage kem runtime (R adv)` for a named adversary, and bounded by a
reduction to MLWE once that reduction exists.

## What the generalisation buys, precisely

A consumer that needs stealth unlinkability states

```
(kem : KEMScheme (OracleComp unifSpec) K PK SK C) (auxGen) (adv)
  : (ofKEMFull kem auxGen).unlinkAdvantage adv
      ≤ sshP true + auxKeyIndep
        + ANO_CPA_Advantage kem rt (namedAnonReduction adv) + sshP false
```

The decomposition contains two shared-secret hiding terms (IND-CPA
advantages), the separate `auxKeyIndependence` term, and passive anonymity.
There is no generic confidentiality-OR theorem. The anonymity reductions are
passive: the adversary sees announcements and has no decapsulation oracle.
The statement never mentions ML-KEM, Kyber, lattices, or a parameter set. The
CPA result is generic, while active SPR is not bounded by the passive proof.
The concrete ML-KEM-768 result has two further, explicit idealization
residuals, `primitiveIdealization` and `keyIdealization`; they are not absorbed
into the MLWE terms or claimed small.

## What it does NOT do

The generic layer proves no concrete KEM secure. It gives the passive
decomposition above; the IND-CPA and ANO-CPA terms need concrete bounds, and
the auxiliary-data term must be handled for the scheme using the KEM. The
passive ML-KEM decomposition is KEM-specific and gives no active SPR bound.

The statements use the advantages of named adversaries. A query budget alone
does not bound computation, so a blanket `∀ adv, Adv adv ≤ ε` does not express
a computational security assumption in this model.

## The CPA → CCA anonymity bridge

`unlinkAdvantage_ofKEMFull_le` names the **CPA** anonymity game (`anonAdvantage`: no
decapsulation oracle). `KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO` shows it is the
ANO-CCA game for a particular adversary: the one-phase `UnlinkAdv` embeds into the
two-phase CCA adversary via `ANO_Adversary.toANO_CCA` (which never queries the oracle),
the pre-challenge phase is `pure`, and the post-challenge `simulateQ` collapses by
`simulateQ_toANO_CCA`. The two games are **equal**, not merely close, so no
cryptographic loss enters the bridge.

That equality is what lets `unlinkAdvantage_le_of_anoCca` state its anonymity term as an
ANO-CCA advantage with no extra hypothesis. **So the "ANO-CCA" in our passive unlinkability
theorems is, numerically, the CPA advantage of an oracle-ignoring adversary.** The hybrid
ANO-CCA bound `KEM.hybrid_ANO_CCA_Advantage_le` is different: its adversary has a real
decapsulation oracle ([`cca-hybrid-statement.md`](../active-security/cca-hybrid-statement.md)). The ERC
names ANO-CCA / IND-CCA as its stated assumption, which is stronger than what these proofs
consume: a real decapsulation oracle is not available to an outsider who only sees
announcements. The residual active threat, a match / no-match signal, is a weaker
plaintext-checking oracle; see `match-oracle-threat-model.md`. A further bridge, `UpstreamANO`, relates our
ciphertext-only ANO games to VCVio's key-revealing `KeyEncapMech.ANO`.
