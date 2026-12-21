# Reusing KEM proofs across stealth-address profiles

The goal is to reuse the Lean receiving-side proofs when implementing new
stealth-address schemes. The first target is the
[ML-KEM-1024 research reference profile](https://github.com/Skanislav/pq-sap/pull/76),
not the published ERC-8441 schemeId 3 profile, which uses ML-KEM-768. The
[post-quantum stealth-address research series](https://ethresear.ch/t/pq-anonymity-for-stealth-address-protocol/26094)
discusses six schemes and motivates the shared proof layer; this repository
does not claim coverage of all six.

## Wire dispatch: Option B

Use the [ERC-5564](https://eips.ethereum.org/EIPS/eip-5564) announcement
`schemeId` to select the wire profile before inspecting the payload. A sender
encodes with its configured profile and publishes the ID bound to that
profile. A scanner chooses the IDs it supports and skips unsupported IDs.
For a supported ID, it checks length and parses only with the selected
profile. A length mismatch is rejected, not used to infer a KEM or try
another parser.

A configuration can support multiple explicitly bound profiles for future
traffic, without changing the announcer. An ID has only one meaning within
a binding: the separate research reference context must not reinterpret
existing published schemeId 3 announcements as ML-KEM-1024. Registry
migration is outside this work.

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
