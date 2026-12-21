# The flexible-KEM schema, in plain English

What a stealth-address scheme needs from *a* key-encapsulation mechanism, stated
so that swapping the KEM is a matter of supplying answers rather than redoing
the argument. Written to be read without the Lean: every clause names what it
buys, and the Lean counterpart is cited where one exists.

Motivation: Mikić–Srbakoski–Praška (ePrint 2025/112) present LWE, Ring-LWE and
Module-LWE stealth address protocols that differ *only* in the KEM — FrodoKEM,
NewHope, Kyber. The stealth-key formula `P = A·XOF(S) + e₁` and the security
argument are identical across the three. That is the schema this document
describes, and it is the shape `lean/PqStealth/KEMProfile.lean` implements.

## 1. The four questions a KEM must answer to receive

A stealth-address scheme uses its KEM for exactly four things in order to
*receive*. Each is a question with a precise answer, and each answer can be
*supplied* by any KEM meeting the corresponding condition. (A fifth question
arises on the spend side for schemes that derive a lattice key — see the scope
caveat at the end of §2.)

| Question | Answer | Why it is needed |
|---|---|---|
| Can two parties agree on a secret? | `keygen`, `encaps(pk) → (ct, ss)`, `decaps(sk, ct) → ss` | The announcement carries `ct`; the scanner recovers `ss`. |
| Does decapsulation actually work? | correctness, ideally *up to δ* | Scan completeness: a recipient must detect their own payments. |
| Is the shared secret hidden? | IND-CPA for the named reduction | The shared secret drives the view tag and address. |
| Is the ciphertext anonymous? | Ciphertext-only ANO-CPA for the named reduction | A ciphertext that identifies its recipient links the announcement. |

Those are KEM-side obligations. Passive unlinkability also has a separate
auxiliary-data independence term for the scheme's view tags and addresses.

## 2. What the schema does *not* require

Worth stating explicitly, because it is what makes the schema portable:

- **No specific hardness assumption.** The decomposition names the reduction
  advantages, not a particular computational assumption.
- **Passive is not active.** The unlinkability adversary gets no decapsulation
  oracle. The ANO-CCA notation in the bound is equal to ANO-CPA for the named
  oracle-ignoring reduction. The ERC names stronger CCA assumptions; they are
  not supplied by this proof. A match/no-match signal is a separate active
  model (`lean/docs/match-oracle-threat-model.md`).
- **No algebraic structure *for receiving*.** LWE over `ℤ_q^n`, RLWE over `R_q`,
  MLWE over `R_q^k` all present the same `keygen`/`encaps`/`decaps` interface,
  and detection works for all three.
- **No curve.** A classical ECDH leg is a KEM too; it just happens to satisfy
  the anonymity condition for free (see §4).

### Scope caveat: receiving versus spending

The four-obligation interface above is the **receiving** half — agreement,
correctness, confidentiality, anonymity. A KEM that meets all four still may
not support the *spend* side, and the difference is algebraic.

Construction A derives the stealth key by masking a lattice public key:
`expandBlind : K → (Fin l → R) × (Fin k → R)` (`ConstructionA.Prims`), and the
blinded-key identity is stated over an arbitrary **commutative ring**
(`Blinding.blinded_key_correctness`). So the shared secret must yield `η`-short
ring elements — a KEM whose secret is an opaque hash output meets the four
receiving obligations and still cannot instantiate Construction A.

The commitment format (`0x02`) is different: `opener = SHA-256(OPEN ‖ ss)`
and `commitment = keccak256(COMMIT ‖ spend_key ‖ opener)` need only hashes, no
ring. That is why the format question and the spending question are separate —
and why "KEM-agnostic" should be read as *agnostic for detection and
addressing*, not as "any KEM works with any derived account".

Adding a fifth obligation row is the honest generalisation:

| # | Obligation | Statement | Applies to |
|---|---|---|---|
| 5 | **Spend compatibility** | the shared secret must yield ring-shaped material for the blinded-key derivation | only schemes whose account derives a lattice key (Construction A); **not** the hash-only commitment format |

## 3. The five obligations, and which are already generic

Instantiation means discharging these. The Lean column says where.

| # | Obligation | Plain-English statement | Lean status |
|---|---|---|---|
| 1 | **KEM interface** | provide `keygen`/`encaps`/`decaps` | `KEMScheme`; nothing to prove |
| 2 | **Correctness** | honest decapsulation returns the encapsulated secret — **or fails with probability ≤ δ** | generic composition proved for perfect correctness; δ-version is **open** |
| 3 | **Shared-secret hiding** | distinguish the shared secret from uniform | Two named IND-CPA reductions (`SharedSecretHiding`) |
| 4 | **Ciphertext anonymity** | distinguish which recipient the ciphertext is for | Passive ANO-CPA; the CCA notation is an exact equality for the oracle-ignoring reduction (`KEMProfile`) |
| 5 | **Free-riding** (hybrids only) | a component whose ciphertext does not depend on the recipient contributes *zero* anonymity | `CiphertextFreeRider`, **proved** it holds for a DH-shaped leg and **proved** it fails for a recipient-embedding one |

The decomposition does not discharge the two hiding terms, anonymity, or the
separate `auxKeyIndependence` term for a concrete instantiation.

## 4. Why hybrids behave differently from plain KEMs

Composing two KEMs by *parallel concatenation* — X-Wing's shape, both
ciphertexts published — splits the four requirements in an asymmetric way:

- **No generic confidentiality-OR theorem is proved here.** This documentation
  concerns the ciphertext-anonymity result; it does not establish that either
  leg's shared-secret confidentiality suffices for a hybrid.
- **Anonymity composes by explicit reductions.** The upper bound has two
  ciphertext-anonymity terms evaluated at `redAdv₁` and `redAdv₂`. A free-rider
  first leg contributes zero. The lower bound from leg 2 is exact for its
  embedded adversary.

The operational reading: **a parallel hybrid cannot manufacture unlinkability.**
The proved result is passive ciphertext anonymity, not an active SPR bound.

## 5. What a second KEM instantiation must actually prove

Given the schema, adding (say) FrodoKEM alongside ML-KEM-768 requires:

**Re-established per KEM.** Supply correctness and bounds for the named
passive hiding and anonymity reductions. For the scheme, discharge the
auxiliary-data independence term. An active guarantee needs its own theorem.

**Already generic.** The announcement decomposition, conditional correctness
composition, and passive hybrid ciphertext bounds can be reused where their
premises apply. They do not prove conformance of a concrete encoder or scanner.

**Additionally required, and easy to overlook.** A second KEM means a second
meta-address shape. The on-chain contract currently identifies the KEM **by
total length alone**, over four parameter sets whose sizes are pairwise
distinct. A fifth shape, or two KEMs colliding in length, breaks that silently.
The announcer already carries a `schemeId` and indexes it in the event, but
nothing dispatches on it. Settling that is a prerequisite for agility, and it is
protocol work, not proof work (see `kem-agility.md`, issue #37).

**Not supplied by any of this.** What the KEM's actual ε values are. For ML-KEM
that remains the ERC's own stated assumption; for Frodo it would be Frodo's.

## 6. The one gap that makes the current schema weaker than it reads

Obligations 3 and 4 cannot be stated as "every adversary's advantage ≤ ε". The
Lean runtime has **no notion of computational cost** — an "adversary" is any
function. Under that reading an unbounded adversary wins, so no useful ε
satisfies the predicate, and any theorem concluding in ε is vacuously true. An earlier
version of this development had such wrappers (`indCcaAssumed`, `anoCcaAssumed`); they
were removed.

Counting oracle queries alone does not bound internal computation. Cite the
per-adversary reductions (`anonAdvantage_parallel_le_of_freeRider₁`,
`anonAdvantage_parallel_le_sum_uncond`), with the model's explicit assumptions.

A faithful schema needs obligations 3 and 4 to read:

> for every adversary **making at most `q` queries and running in time `t`**,
> the advantage is at most `ε(q, t)`.

That is the sentence this document would like to end on, and does not yet.

## 7. Summary

KEM swaps can reuse the generic passive decomposition. Each instantiation
still needs its own correctness and security bounds and must account for
auxiliary data; a confidentiality guarantee for a hybrid also depends on the
combiner. None of those claims follows merely from matching the KEM interface.
