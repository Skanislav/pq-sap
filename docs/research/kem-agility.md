# Reusing KEM proofs across stealth-address profiles

The goal is to reuse the Lean receiving-side proofs when implementing new
stealth-address schemes. The active target is ERC-8441 schemeId 3 → ML-KEM-1024,
per the confirmed forthcoming update. The currently published
[EIP-8441 draft](https://eips.ethereum.org/EIPS/eip-8441) still specifies
ML-KEM-768; this checkout targets that forthcoming change, not currently
deployed 1024 behavior or current wire conformance. The
[post-quantum stealth-address research series](https://ethresear.ch/t/pq-anonymity-for-stealth-address-protocol/26094)
discusses six schemes and motivates the shared proof layer; this repository
does not claim coverage of all six.

## Wire dispatch

For ERC-5564 traffic, select the profile from the explicitly bound announcement
`schemeId` before inspecting the payload. Under the target binding, schemeId 3
selects ML-KEM-1024. Unknown IDs and wrong-profile payloads fail closed; never
infer a KEM from length or try another parser. ML-KEM-768 is retained as legacy
reference evidence, not as the active schemeId-3 binding.

A configuration can support multiple explicitly bound profiles for future
traffic, without changing the announcer. Registry migration and deployed
behavior remain distinct from this checkout's target.

## What the proof layer contributes

The [generic receiving-side proofs](../design/flexible-kem-schema.md) provide
conditional correctness composition and a passive unlinkability
decomposition. For a parallel hybrid with both ciphertexts public, the
[hybrid review](../design/swappable-kem-review.md) distinguishes the leg-2 projection
from the upper bound that applies when leg 1 is a free rider. Reusing these
arguments does not establish wire conformance, a concrete decapsulation
failure bound, or an active ANO-CCA guarantee for a new profile.

## What changing profiles cannot repair

Announcements remain public. If viewing anonymity fails, previously
published announcements may become linkable. Senders can stop using that
profile for future payments, but a new binding does not repair published
history. Failure of viewing anonymity alone does not grant spending
authorization.
