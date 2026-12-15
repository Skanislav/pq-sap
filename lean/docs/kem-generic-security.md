# KEM-generic stealth-address security

Status: describes `PqStealth/KEMProfile.lean` as landed. It parameterises the `ofKEMFull`
decomposition in `PqStealth/KEMAnonymity.lean`.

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

`KEMProfile.lean`, all over an arbitrary `KEMScheme (OracleComp unifSpec) K PK SK C`:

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
      ≤ sshP true + auxKeyIndep + ANO_CCA_Advantage kem rt ((unlinkToANO (adv.cipherOf auxGen)).toANO_CCA) + sshP false
```

The anonymity term is the advantage of one concrete adversary, derived from `adv`, and
the statement never mentions ML-KEM, Kyber, lattices, or a parameter set. The test that
this is generic: the same theorem applies to an arbitrary **parallel hybrid** of two
abstract KEMs (`KEM.parallel`), with no new proof. An end-to-end ML-KEM-768 instance
that bounds the anonymity term by MLWE is **not landed**: the CPA part is
`HybridMLKEM`, and the CCA part waits on the FO lift.

## What it does NOT do

The generic layer proves *no KEM secure*. It proves that the stealth-address
argument depends on a KEM only through its IND-CCA and ANO-CCA advantages, and it
exposes the ANO-CCA one as the term a new KEM must bound. The concrete reductions
(seeded-MLWE decomposition of the SPR terms in `SPRTwoHop` and `ClosedUnlinkability`, the implicit-rejection FO
lift of ANO-CPA to ANO-CCA) stay KEM-specific and stay where they were. A FrodoKEM or
NewHope instantiation would bring its own analyses.

**Why there is no `∀ adv, Adv adv ≤ ε` form.** An unbounded adversary can test whether
the challenge ciphertext lies in the encapsulation image of one recipient's key, or
recover a secret key from its public key. A query budget does not help: VCVio's cost
models charge oracle queries only, and the attack needs almost none. MLWE hardness is a
computational assumption, so the meaningful form is a reduction.

## The CPA → CCA anonymity bridge

`unlinkAdvantage_ofKEMFull_le` names the **CPA** anonymity game (`anonAdvantage`: no
decapsulation oracle). `KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO` shows it is the
ANO-CCA game for a particular adversary: the one-phase `UnlinkAdv` embeds into the
two-phase CCA adversary via `ANO_Adversary.toANO_CCA` (which never queries the oracle),
the pre-challenge phase is `pure`, and the post-challenge `simulateQ` collapses by
`simulateQ_toANO_CCA`. The two games are **equal**, not merely close, so no
cryptographic loss enters the bridge.

That equality is what lets `unlinkAdvantage_le_of_anoCca` state its anonymity term as an
ANO-CCA advantage with no extra hypothesis. **So the "ANO-CCA" in our unlinkability and
hybrid theorems is, numerically, the CPA advantage of an oracle-ignoring adversary.** The ERC
names ANO-CCA / IND-CCA as its stated assumption, which is stronger than what these proofs
consume: a real decapsulation oracle is not available to an outsider who only sees
announcements. The residual active threat, a match / no-match signal, is a weaker
plaintext-checking oracle; see `match-oracle-threat-model.md`. A further bridge, `UpstreamANO`, relates our
ciphertext-only ANO games to VCVio's key-revealing `KeyEncapMech.ANO`.
