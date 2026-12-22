# Composable Scheme 3 and Scheme 5 models

This note describes typed Lean models and their boundaries. The Scheme 5 and
Scheme 3-to-Scheme 5 workflows are motivated by public drafts; these models do
not establish adoption, full wire conformance, or a concrete security guarantee.

## Shared Scheme 3 observation

[`PaymentObservation`](../PqStealth/Scheme/PaymentObservation.lean) represents the
announced view tag and address. Recognition requires both values to match and
represents failed address derivation with `Option`, rather than a sentinel
address. [`Scheme3Observation`](../PqStealth/Scheme/Scheme3Observation.lean) connects
that predicate to the existing Scheme 3 scanner's Boolean verdict. This is a
logical equivalence, not a claim that the existing scanner short-circuits
address derivation after a tag mismatch.

## Scheme 5 scanner

[`Scheme5`](../PqStealth/Scheme/Scheme5.lean) models one channel's typed candidate
scan. Derivations and cryptographic functions are injected; the model fixes the
counter window and replay state, and treats multiple matching candidates as
ambiguous without updating state. Its completeness claims require explicit
premises, including a unique eligible match. It does not prove raw wire parsing,
sender persistence, wallet-wide ordering, or unconditional completion outside
the scan window.

## Scheme 3 payment to Scheme 5 channel

[`Scheme3ToScheme5Channel`](../PqStealth/Scheme/Scheme3ToScheme5Channel.lean) takes
the six reconstructed hybrid-exchange inputs and injects the combiner. It uses
separate domain-separated derivations for the Scheme 3 payment secret and the
Scheme 5 channel key; domain separation alone is not a proof of cryptographic
independence. `recognizeChannelPayment` requires the full Scheme 3 tag/address
match, and `openMatchedChannel` models report-once state plus channel opt-in.
The state transition assumes its `MatchedChannelPayment` input came from the
recognizer; this typed model is not an application authorization boundary.

## Carrier-agnostic Scheme 3 transport

[`Scheme3Transport`](../PqStealth/Scheme/Scheme3Transport.lean) models transport
results as available, absent, or unavailable payloads, corresponding to
resolved, skip, and held outcomes. It does not choose or require a data carrier;
carrier-specific representation and checks belong in a separate adapter.

`reportScheme3MatchedTransport` runs the Scheme 3 matcher on the supplied
resolved outcome and observation. It takes no caller-supplied Boolean verdict
or constructible matched-witness object. A held or failed match cannot report;
a successful match reports once when the caller threads the returned latch and
retains the original announcement block for a rescan consumer. The model does
not authenticate carrier data, bind an expected recovery payload to wire data,
perform chain access, schedule retries, or execute the rescan itself.

## Scope

These adapters prove properties of their typed transitions and explicit
premises. They do not prove draft wire interoperability, concrete cryptographic
instantiation, anonymity, or a deployed end-to-end implementation. Any
carrier-specific or wire-specific extension should remain a separate adapter
with its own assumptions and proof boundary.
