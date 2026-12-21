# KEM agility: what "swap the KEM if something breaks" actually requires

*2026-12-06. Answers the question the formalization kept circling: if a KEM
breaks, can we swap it? The cryptographic half is now machine-checked and is
cited below; most of the answer, though, is protocol mechanics, and none of it
depends on the proof. Companion: `xwing-hybrid-kem.md` (what a PQ/T hybrid does
and does not hedge), and the earlier scheme-2 decision log (removed; `docs/DECISIONS.md` at
`c8aa14f`), whose entries D-017, D-024, D-032 and D-014 are cited below.*

## 1. The short answer

**Not retroactively, and not for privacy.** Two facts settle it:

- **Announcements are permanent.** The ERC-5564 log is append-only and public.
  Once a KEM's anonymity fails, every announcement already made under it can be
  linked — by anyone, later. Swapping protects announcements made *after* the
  swap. There is no migration that repairs published history.
- **For this scheme the KEM is privacy-only.** The spending secret lives outside
  the KEM, so a KEM break cannot move funds. It can only destroy unlinkability.
  So the usual "confidentiality is the thing we must not lose" framing does not
  apply here: confidentiality of the *payload* is not what the KEM is for in
  this design.

What a swap *does* buy is a survivable transition and a hedge against a break
that has not happened yet. That is worth having. It is just not what "if
something breaks" usually implies.

## 2. What the mechanism actually is

The announcer is content-agnostic: `announce(schemeId, stealthAddress, caller,
ephemeralPubKey, metadata)` (`ERC5564Announcer.sol:8-21`). It stores nothing and
interprets nothing. So "swapping the KEM" is not a contract upgrade — it is:

| Step | Concretely |
|---|---|
| 1. Name the new scheme | a new EC-5564 `schemeId` value. `StealthKeyExchange.sol:61` pins `SCHEME_ID = 2` today. |
| 2. Ship the sender | senders must know which scheme a meta-address uses and encapsulate accordingly. |
| 3. Ship the scanner | recipients must scan **both** schemes during the transition — old announcements remain theirs. |
| 4. Re-publish meta-addresses | recipients register new meta-addresses under the new scheme; the old ones stay valid. |
| 5. Retire the old scheme | only once nothing needs to be received under it. |

None of that needs a proof, and none of it is blocked by anything in this
repository. It is ordinary multi-scheme deployment.

## 3. The one design question this repository must answer first

`StealthKeyExchange.sol` types an announcement **by total length alone**
(`:192-194`), because the eight meta-address sizes are pairwise distinct
(`Kem.metaAddressBytes_injective`). That works for one KEM and is fragile for
two: the length identifies the parameter set, but nothing in the announcement
says which scheme it belongs to. A second KEM with a colliding length, or a
change of parameter set, breaks the identification silently.

This is issue #37, and it is the real prerequisite for agility — not the
cryptography. The table already carries four parameter sets
(`MLKEM768`/`XWING`/`MLKEM512`/`MLKEM1024`), so length-typing is doing real work
today; it is the arrival of a *fifth* shape, or a parameter change, that it will
not survive. Note the version byte is not free either: the earlier D-032 reconciliation
already settled that `0x01`/`0x02` name the *layout* and the KEM is typed by
length **within** a layout, so X-Wing needs no byte of its own. That decision
holds until two KEMs in one layout collide in length.

The choice is between (a) extending the version byte's meaning, (b) deriving the
KEM from `schemeId`, which the announcer already carries for free, or (c) keeping
length-typing and enforcing that parameter sets never collide. **(b) is the
cheapest**: `announce` already takes a `schemeId` and the contract pins it to a
constant, so nothing currently reads it for dispatch — but the field is there,
it is indexed in the event, and using it removes length as a load-bearing
assumption.

## 4. What the formalization contributes, and what it does not

**Contributes — a tight, non-vacuous statement about hybrids.** If a hybrid KEM
is composed by *parallel concatenation* (X-Wing's shape: both ciphertexts
published), then for every adversary against the hybrid there is a concrete
adversary against the post-quantum leg with at least as much advantage:

```
KEM.anonAdvantage_parallel_le_of_freeRider₁ :
  (free rider on leg 1) → anonAdvantage (parallel kem₁ kem₂ …) adv
                            ≤ anonAdvantage kem₂ (redAdv₂ kem₁ adv)
```

plus `KEM.anonAdvantage_eq_zero_of_freeRider` — a leg whose ciphertext does not
depend on the recipient contributes **exactly zero** anonymity. Together these
are the whole operational content: a parallel hybrid is at least as linkable
as its second leg (only the leg-2 projection is proved), and at most the sum of
its legs' advantages against the reduction adversaries `redAdv₁`/`redAdv₂`.

The operational reading: **a parallel hybrid cannot manufacture unlinkability.**
It is bounded below by its second leg and above by the sum of its legs, up to
the cost of the reductions; the free-rider results need their hypothesis. So
adding a classical leg to the announcement does not let you weaken the ML-KEM
anonymity assumption, and it does not protect privacy if ML-KEM's ciphertext
anonymity fails.

**Does not contribute — the ε.** An earlier version of the theorems concluded
with an `epsilonANO` drawn from an `anoCcaAssumed` predicate that quantified
over adversaries with no computational resource bound, so no useful ε satisfied
it; it has been removed. The per-adversary reduction above is the statement with
content; an ε wrapper would be vacuous, and a query budget would not repair it (VCVio charges
oracle queries only; see `docs/swappable-kem-review.md` §3). Cite the reduction,
not the wrapper.

**Does not contribute — the confidentiality hedge.** The claim that a PQ/T hybrid
hedges *confidentiality* (the OR of assumptions) is prose, sourced to the earlier D-017 and
the X-Wing literature. Nothing in Lean proves it, and — worth stating plainly —
it would not help this scheme much even if proved: the view tag and stealth
address derive from the shared secret, so they are privacy terms; but a realistic
ML-KEM break is key recovery, which breaks the anonymity term too. The hedge is
real for payload confidentiality, which this design does not rely on the KEM for.

## 5. The recommendation

1. **Answer agility at the protocol layer, not the proof layer.** Steps 1–5 of
   §2 are the deliverable. Nothing there is research.
2. **Settle issue #37 with option (b)** — dispatch on the `schemeId` the
   announcer already carries. Length-typing works today and will not survive a
   second KEM.
3. **Do not market the hybrid as privacy agility.** It is a confidentiality
   hedge on a component this design does not use for confidentiality, and for
   anonymity it is strictly no better than ML-KEM alone — which is now a theorem
   (`anonAdvantage_parallel_le_of_freeRider₁`), not an opinion.
4. **Accept that a break is retroactive.** The honest user-facing sentence is:
   "if the KEM's anonymity fails, past announcements can be linked; we can stop
   making new ones under it, and funds are unaffected." Anything stronger is
   false.

## 6. What is *not* answered here

- Whether a given replacement KEM actually provides ANO-CCA at a concrete bound.
  That is per-KEM analysis, and for ML-KEM it remains the ERC's own stated
  assumption (earlier D-032), with the resource-bound caveat above.
- Whether a non-parallel combiner (nested, outer-encrypts-inner) would give a
  genuine OR for anonymity. It would in principle — it hides the inner
  ciphertext behind the outer one — but it is a different wire format, needs an
  inner encoding whose ciphertexts are *uniform* rather than merely anonymous
  (raw ML-KEM fails this: measured total-variation distance 0.926), and is not
  what X-Wing or ERC-8441 specify.
- Migration mechanics for ERC-6538 meta-address registries. Out of the ERC's
  scope per the earlier D-014; the deployment binding decides it.
