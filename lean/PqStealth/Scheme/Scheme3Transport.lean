import PqStealth.Scheme.Scheme3Observation

/-!
# Scheme 3 transport refinement

Typed transport refinement for schemeId 3 announcements. The carrier is
abstract; carrier-specific availability/authenticity checks, parsing, chain access, and scheduling are external.

## Main definitions

* `PqStealth.reportScheme3MatchedTransport`: runs the Scheme 3 matcher on this outcome and
  observation before reporting a payment
-/

namespace PqStealth

/-- Carrier-independent result of looking up an announcement's typed payload. -/
inductive PayloadCheck (Payload : Type) where
  /-- The carrier adapter supplied an available payload. -/
  | available (payload : Payload)
  /-- The carrier was checked and no payload was named or present. -/
  | absent
  /-- The payload could not be obtained, so the announcement remains unresolved. -/
  | unavailable
  deriving DecidableEq, Repr

/-- Held announcement provenance and its local report-once latch. -/
structure PendingAnnouncement (Block : Type) where
  /-- Original block of this announcement, not a later recovery block. -/
  originalBlock : Block
  /-- Whether this announcement has already produced a matched-payment report. -/
  reported : Bool
  deriving DecidableEq, Repr

/-- Typed transport result: resolved payload, checked absence, or unresolved announcement. -/
inductive TransportOutcome (Payload Block : Type) where
  /-- Payload is ready for the ordinary Scheme 3 matcher, with its announcement state. -/
  | resolved (payload : Payload) (pending : PendingAnnouncement Block)
  /-- Carrier lookup was checked and the named payload was absent. -/
  | skip
  /-- Payload is unavailable; no payment verdict is yet possible. -/
  | held (pending : PendingAnnouncement Block)
  deriving DecidableEq, Repr

/-- Report action and rescan origin for a matched resolved announcement. -/
structure TransportReport (Block : Type) where
  /-- Whether this call emits a new payment report. -/
  reportedNow : Bool
  /-- Original announcement block from which a consumer may request a rescan. -/
  rescanFrom : Option Block
  deriving DecidableEq, Repr

/-- The typed Scheme 3 tag/address matcher, independent of payload carrier. -/
def scheme3MatchVerdict {Payload Tag Address : Type} [DecidableEq Tag] [DecidableEq Address]
    (viewTag : Payload → Tag) (offsetAddress : Payload → Option Address)
    (payload : Payload) (observation : PaymentObservation Tag Address) : Bool :=
  recognizesPayment viewTag offsetAddress payload observation

/-- A checked absence skips; unavailability is held; an available payload enters resolution. -/
def resolvePayload {Payload Block : Type} (block : Block) (checked : PayloadCheck Payload) :
    TransportOutcome Payload Block :=
  match checked with
  | .available payload => .resolved payload ⟨block, false⟩
  | .absent => .skip
  | .unavailable => .held ⟨block, false⟩

/-- Accept a delayed payload only if it equals the expected typed payload for this announcement.
This equality check does not model carrier authentication or bind the expected value to wire data. -/
def recoverPayload {Payload Block : Type} [DecidableEq Payload]
    (pending : PendingAnnouncement Block) (expected delivered : Payload) :
    TransportOutcome Payload Block :=
  if delivered = expected then .resolved delivered pending else .held pending

/-- Run the same matcher on resolved transport data; unresolved and skipped outcomes do not match. -/
def resolvedTransportMatch {Payload Block Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (viewTag : Payload → Tag) (offsetAddress : Payload → Option Address)
    (outcome : TransportOutcome Payload Block) (observation : PaymentObservation Tag Address) : Bool :=
  match outcome with
  | .resolved payload _ => scheme3MatchVerdict viewTag offsetAddress payload observation
  | .skip => false
  | .held _ => false

/-- Internal result handling; the public report path computes the verdict itself. -/
private def reportResolvedPayload {Payload Block : Type} (payload : Payload)
    (pending : PendingAnnouncement Block) (matched : Bool) :
    TransportReport Block × TransportOutcome Payload Block :=
  match matched with
  | false => (⟨false, none⟩, .resolved payload pending)
  | true =>
    match pending.reported with
    | false => (⟨true, some pending.originalBlock⟩, .resolved payload { pending with reported := true })
    | true => (⟨false, none⟩, .resolved payload pending)

/-- Run the Scheme 3 matcher on this outcome and observation before reporting a payment.
Callers supply matcher functions and typed data, never a caller-constructed match verdict. -/
def reportScheme3MatchedTransport {Payload Block Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (viewTag : Payload → Tag) (offsetAddress : Payload → Option Address)
    (outcome : TransportOutcome Payload Block) (observation : PaymentObservation Tag Address) :
    TransportReport Block × TransportOutcome Payload Block :=
  match outcome with
  | .resolved payload pending =>
    reportResolvedPayload payload pending (scheme3MatchVerdict viewTag offsetAddress payload observation)
  | .skip => (⟨false, none⟩, .skip)
  | .held pending => (⟨false, none⟩, .held pending)


/-- Checked absence maps to Skip. -/
theorem checked_absence_skips {Payload Block : Type} (block : Block) :
    resolvePayload block (PayloadCheck.absent : PayloadCheck Payload) = .skip := by
  rfl

/-- Unavailable payload maps to Held. -/
theorem unavailable_is_held {Payload Block : Type} (block : Block) :
    resolvePayload block (PayloadCheck.unavailable : PayloadCheck Payload) =
      .held ⟨block, false⟩ := by
  rfl

/-- Mismatching delayed data leaves the held announcement unchanged. -/
theorem invalid_recovery_identity {Payload Block : Type} [DecidableEq Payload]
    (pending : PendingAnnouncement Block) (expected wrong : Payload) (hwrong : wrong ≠ expected) :
    recoverPayload pending expected wrong = .held pending := by
  simp only [recoverPayload, hwrong, ite_false]

/-- Matching delayed data resolves at the original announcement block. -/
theorem valid_recovery_preserves_original_block {Payload Block : Type} [DecidableEq Payload]
    (payload : Payload) (block : Block) :
    recoverPayload ⟨block, false⟩ payload payload = .resolved payload ⟨block, false⟩ := by
  simp only [recoverPayload, ite_true]

/-- Resolved payloads go through the same Scheme 3 matcher as direct payloads. -/
theorem resolved_transport_uses_scheme3_matcher {Payload Block Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (viewTag : Payload → Tag) (offsetAddress : Payload → Option Address)
    (payload : Payload) (pending : PendingAnnouncement Block)
    (observation : PaymentObservation Tag Address) :
    resolvedTransportMatch viewTag offsetAddress (.resolved payload pending) observation =
      scheme3MatchVerdict viewTag offsetAddress payload observation := by
  rfl

/-- Held data cannot report before its payload is resolved and matched. -/
theorem held_transport_cannot_report {Payload Block Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (viewTag : Payload → Tag) (offsetAddress : Payload → Option Address)
    (pending : PendingAnnouncement Block) (observation : PaymentObservation Tag Address) :
    reportScheme3MatchedTransport viewTag offsetAddress (.held pending) observation =
      (⟨false, none⟩, .held pending) := by
  rfl

/-- A failed Scheme 3 verdict cannot produce a payment report. -/
theorem failed_match_does_not_report {Payload Block Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (viewTag : Payload → Tag) (offsetAddress : Payload → Option Address)
    (payload : Payload) (pending : PendingAnnouncement Block)
    (observation : PaymentObservation Tag Address)
    (hfailed : scheme3MatchVerdict viewTag offsetAddress payload observation = false) :
    reportScheme3MatchedTransport viewTag offsetAddress (.resolved payload pending) observation =
      (⟨false, none⟩, .resolved payload pending) := by
  change reportResolvedPayload payload pending
    (scheme3MatchVerdict viewTag offsetAddress payload observation) =
      reportResolvedPayload payload pending false
  exact congrArg (reportResolvedPayload payload pending) hfailed

/-- A successful delayed match reports once and carries the original block to the rescan consumer. -/
theorem scheme3_match_reports_once {Payload Block Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (viewTag : Payload → Tag) (offsetAddress : Payload → Option Address)
    (payload : Payload) (block : Block) (observation : PaymentObservation Tag Address)
    (hmatch : scheme3MatchVerdict viewTag offsetAddress payload observation = true) :
    reportScheme3MatchedTransport viewTag offsetAddress
      (.resolved payload ⟨block, false⟩) observation =
        (⟨true, some block⟩, .resolved payload ⟨block, true⟩) := by
  change reportResolvedPayload payload ⟨block, false⟩
    (scheme3MatchVerdict viewTag offsetAddress payload observation) =
      reportResolvedPayload payload ⟨block, false⟩ true
  exact congrArg (reportResolvedPayload payload ⟨block, false⟩) hmatch

/-- Replaying a successful match does not report again or request another rescan. -/
theorem scheme3_match_replay_is_noop {Payload Block Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (viewTag : Payload → Tag) (offsetAddress : Payload → Option Address)
    (payload : Payload) (block : Block) (observation : PaymentObservation Tag Address)
    (hmatch : scheme3MatchVerdict viewTag offsetAddress payload observation = true) :
    reportScheme3MatchedTransport viewTag offsetAddress
      (.resolved payload ⟨block, true⟩) observation =
        (⟨false, none⟩, .resolved payload ⟨block, true⟩) := by
  change reportResolvedPayload payload ⟨block, true⟩
    (scheme3MatchVerdict viewTag offsetAddress payload observation) =
      reportResolvedPayload payload ⟨block, true⟩ true
  exact congrArg (reportResolvedPayload payload ⟨block, true⟩) hmatch


end PqStealth
