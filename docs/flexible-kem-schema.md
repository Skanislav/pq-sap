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
| Is the ciphertext confidential? | IND-CCA to `εIND` | The shared secret drives the view tag and the address; if `ss` leaks, so does everything derived from it. |
| Is the ciphertext anonymous? | ANO-CCA to `εANO` | The announcement is public. If `ct` reveals which key it is for, the payment is linked. |

Nothing else about the KEM is used. In particular the schema never asks the KEM
to sign, to hold funds, or to be reversible.

## 2. What the schema does *not* require

Worth stating explicitly, because it is what makes the schema portable:

- **No specific hardness assumption.** The schema asks for IND-CCA and ANO-CCA
  as *outcomes*. Whether a given KEM reaches them via module-LWE, plain LWE,
  ring-LWE, or a classical/quantum hybrid is the KEM's business.
- **CCA is what the schema asks for, CPA is what the proofs consume.** The unlinkability game
  gives the adversary only announcements, no decapsulation oracle, so its anonymity term is the
  CPA advantage (see `lean/docs/kem-generic-security.md`, "The CPA → CCA anonymity bridge").
  A one-bit match / no-match signal is the residual active case
  (`lean/docs/match-oracle-threat-model.md`).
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
| 3 | **Confidentiality** | no adversary distinguishes the real shared secret from random: `IND-CCA ≤ εIND` | the advantage `IND_CCA_Advantage kem rt adv` of a named adversary; no bound for a real KEM yet (see §6) |
| 4 | **Anonymity** | no adversary tells which recipient a ciphertext is for: `ANO-CCA ≤ εANO` | `KEMProfile.unlinkAdvantage_le_of_anoCca`: the anonymity slot is the ANO-CCA advantage of a named adversary. Bounded for ML-KEM-768 at the CPA level only (`HybridMLKEM`) |
| 5 | **Free-riding** (hybrids only) | a component whose ciphertext does not depend on the recipient contributes *zero* anonymity | `CiphertextFreeRider`, **proved** it holds for a DH-shaped leg and **proved** it fails for a recipient-embedding one |

A KEM meets this schema by bounding the advantage terms of rows 3 and 4 for the named
adversaries; every theorem in the generic chain then applies to it with no further work.

## 4. Why hybrids behave differently from plain KEMs

Composing two KEMs by *parallel concatenation* — X-Wing's shape, both
ciphertexts published — splits the four requirements in an asymmetric way:

- **Confidentiality composes as an OR.** The shared secret stays unpredictable
  if *either* component's does. This is the hedge people mean by "PQ/T hybrid".
- **Anonymity composes as an AND.** Both ciphertexts are on-chain, so breaking
  *either* component's anonymity breaks the hybrid's. A classical leg cannot
  hide the post-quantum ciphertext that sits beside it.

Both halves are now machine-checked, and they are the sharpest thing the
formalization contributes here:

- `anonAdvantage_parallel_eq₂` — a hybrid is **at least** as linkable as its
  second leg: an adversary that ignores the first ciphertext has exactly leg 2's
  advantage. (Only the leg-2 projection is proved; there is no leg-1 analogue.)
- `anonAdvantage_parallel_le_sum_uncond` — and **at most** the sum of its legs'
  advantages against the reduction adversaries `redAdv₁`/`redAdv₂`, not against
  the hybrid adversary itself. No side conditions.
- `anonAdvantage_eq_zero_of_freeRider` — under the free-rider hypothesis, a leg
  whose ciphertext does not depend on the recipient contributes **exactly
  zero**, so the hybrid's anonymity is bounded by the post-quantum leg's, up to
  the cost of the reduction `redAdv₂` (equality only as a supremum over
  adversaries).

The operational reading: **a parallel hybrid cannot manufacture unlinkability.**
It is a hedge on confidentiality, not on privacy.

## 5. What a second KEM instantiation must actually prove

Given the schema, adding (say) FrodoKEM alongside ML-KEM-768 requires:

**Re-established per KEM.** Obligations 2–4 from §3: correctness or δ-correctness,
an IND-CCA bound, an ANO-CCA bound. These are properties of the KEM, and no
amount of generic machinery supplies them.

**Already generic — no work.** The announcement model, the four-term
unlinkability decomposition, the wire invariants (`epk ‖ ct` round-trips,
fixed lengths, total decapsulation, pure scanning), hybrid correctness
composition, and the AND structure above all hold for any KEM meeting the
schema.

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

See the `KEMProfile.lean` module docstring and `docs/swappable-kem-review.md` §3. A query budget (VCVio's `countAllHashes`, a
`WriterT` cost oracle) would not fix it: VCVio charges oracle queries only, and
the attack — enumerate ML-KEM's small secret `s` from `(ρ, t)`, then decrypt —
needs almost none. MLWE is a computational assumption, so the meaningful form
is a reduction. **Cite the per-adversary reductions** (`anonAdvantage_parallel_le_of_freeRider₁`,
`anonAdvantage_parallel_le_sum_uncond`), which compare adversaries to
adversaries and are tight without any ε at all.

A faithful schema needs obligations 3 and 4 to read:

> for every adversary **making at most `q` queries and running in time `t`**,
> the advantage is at most `ε(q, t)`.

That is the sentence this document would like to end on, and does not yet.

## 7. Summary

A stealth-address scheme is KEM-agnostic exactly to the extent that it depends
on the KEM only through: a working `decaps`, an IND-CCA bound, and an ANO-CCA
bound — plus, for hybrids, the free-riding condition, and, if the account
derives a lattice key rather than a hash commitment, ring-shaped shared-secret
material (§2's scope caveat). Everything else in this
repository's scheme layer is either proved unconditionally or parameterised over
an arbitrary ring. Swapping the KEM therefore means answering four questions
afresh and re-using the entire argument; the one thing that must *not* be
re-used is a claim that a parallel composition buys privacy, which is now a
theorem rather than an opinion.
