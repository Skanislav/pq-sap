import PqStealth.Scheme.PaymentObservation

/-!
# Scheme 5 candidate scanner

Typed Scheme 5 candidate scanner; cryptography and wire parsing are injected/out of scope.
-/

namespace PqStealth

/-- Memo counter type. -/
abbrev Scheme5Counter := Nat

/-- Number of counters searched on either side of the high-water mark. -/
def SCAN_LOOKAHEAD : Scheme5Counter := 20

/-- Exclusive upper bound on valid memo counters. -/
def SCHEME5_COUNTER_LIMIT : Scheme5Counter := 2 ^ 128 - 1

/-- Inputs to the injected Scheme 5 derivations. -/
structure Scheme5Derivation (ChannelKey Secret Tag Address : Type) where
  /-- Derive the payment secret for a channel key and memo counter. -/
  paymentSecret : ChannelKey → Scheme5Counter → Secret
  /-- Derive the view tag from a payment secret. -/
  viewTag : Secret → Tag
  /-- Derive the offset address; invalid scalar derivation is `none`. -/
  offsetAddress : Secret → Option Address

/-- Typed announcement fields consumed by the scanner model. -/
structure Scheme5Observation (Tag Address : Type) where
  /-- Metadata; only its first element is interpreted as the view tag. -/
  metadata : List Tag
  /-- Whether the ephemeral-key field is occupied. -/
  ephemeralKeyOccupied : Bool
  /-- Announced stealth address. -/
  address : Address
  deriving DecidableEq, Repr

/-- Require nonempty metadata and an unoccupied ephemeral-key field. -/
def Scheme5Observation.validShape {Tag Address : Type} (o : Scheme5Observation Tag Address) : Bool :=
  decide (o.metadata ≠ []) && !o.ephemeralKeyOccupied

/-- Per-channel scanner state and replay history. -/
structure Scheme5ChannelState (ChannelKey SpendingKey : Type) where
  /-- Key used for candidate derivation. -/
  channelKey : ChannelKey
  /-- Spending public key retained with the channel. -/
  spendingPublicKey : SpendingKey
  /-- Largest uniquely matched counter. -/
  highWater : Scheme5Counter
  /-- Counters already consumed (initially includes zero). -/
  matched : List Scheme5Counter
  /-- Scheme 5 channels in this typed model are receive-only. -/
  receiveOnly : Bool := true
  deriving DecidableEq, Repr

/-- Scanner verdict; ambiguity deliberately does not choose a candidate. -/
inductive Scheme5ScanResult (Secret : Type) where
  /-- Announcement shape was invalid and state was preserved. -/
  | invalidShape
  /-- No eligible counter matched and state was preserved. -/
  | noMatch
  /-- Exactly one candidate matched. -/
  | unique (counter : Scheme5Counter) (secret : Secret)
  /-- Multiple candidates matched; state was preserved. -/
  | ambiguous (candidates : List (Scheme5Counter × Secret))
  deriving DecidableEq, Repr

/-- Positive, representable, unmatched counters in `(h−20, h+20]`. -/
def scheme5InCandidateWindow {ChannelKey SpendingKey : Type}
    (state : Scheme5ChannelState ChannelKey SpendingKey) (c : Scheme5Counter) : Bool :=
  decide (1 ≤ c ∧ c < SCHEME5_COUNTER_LIMIT ∧ c ∉ state.matched ∧
    state.highWater < c + SCAN_LOOKAHEAD ∧ c ≤ state.highWater + SCAN_LOOKAHEAD)

/-- Test one candidate, checking the tag before fallible address derivation. -/
def scheme5CandidateMatches {ChannelKey SpendingKey Secret Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (d : Scheme5Derivation ChannelKey Secret Tag Address)
    (state : Scheme5ChannelState ChannelKey SpendingKey)
    (o : Scheme5Observation Tag Address) (c : Scheme5Counter) : Bool :=
  match scheme5InCandidateWindow state c with
  | false => false
  | true =>
    match o.metadata.head? with
    | none => false
    | some tag =>
      let secret := d.paymentSecret state.channelKey c
      recognizesPayment d.viewTag d.offsetAddress secret (tag, o.address)
/-- Enumerate matching candidates without aborting at a failed candidate. -/
def scheme5MatchingCandidates {ChannelKey SpendingKey Secret Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (d : Scheme5Derivation ChannelKey Secret Tag Address)
    (state : Scheme5ChannelState ChannelKey SpendingKey)
    (o : Scheme5Observation Tag Address) : List (Scheme5Counter × Secret) :=
  (List.range (state.highWater + SCAN_LOOKAHEAD + 1)).filterMap fun c =>
    if scheme5CandidateMatches d state o c then
      some (c, d.paymentSecret state.channelKey c)
    else none

/-- Advance replay state only when exactly one candidate matches. -/
def scheme5ScanTransition {ChannelKey SpendingKey Secret Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (d : Scheme5Derivation ChannelKey Secret Tag Address)
    (state : Scheme5ChannelState ChannelKey SpendingKey)
    (o : Scheme5Observation Tag Address) :
    Scheme5ScanResult Secret × Scheme5ChannelState ChannelKey SpendingKey :=
  match o.validShape with
  | true =>
    match scheme5MatchingCandidates d state o with
    | [] => (.noMatch, state)
    | [(c, secret)] =>
      (.unique c secret,
        { state with highWater := max state.highWater c, matched := c :: state.matched })
    | candidates => (.ambiguous candidates, state)
  | false => (.invalidShape, state)

/-- Add a channel once; never replace state for an already-held key. -/
def addScheme5Channel {ChannelKey SpendingKey : Type} [BEq ChannelKey]
    (channels : List (Scheme5ChannelState ChannelKey SpendingKey))
    (channel : Scheme5ChannelState ChannelKey SpendingKey) :
    List (Scheme5ChannelState ChannelKey SpendingKey) :=
  if channels.any (fun held => held.channelKey == channel.channelKey) then channels
  else channels ++ [channel]

/-! ## Typed scanner properties -/

/-- A successful offset and matching tag/address are accepted by the shared matcher. -/
theorem scheme5_accepts_successful_observation {Secret Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (viewTag : Secret → Tag) (offsetAddress : Secret → Option Address)
    (secret : Secret) (address : Address)
    (hoffset : offsetAddress secret = some address) :
    recognizesPayment viewTag offsetAddress secret (viewTag secret, address) = true := by
  exact recognizesPayment_same_secret viewTag offsetAddress secret address hoffset

/-- A matching tag cannot compensate for a failed offset-address derivation. -/
theorem scheme5_failed_offset_rejected {ChannelKey SpendingKey Secret Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (d : Scheme5Derivation ChannelKey Secret Tag Address)
    (state : Scheme5ChannelState ChannelKey SpendingKey)
    (o : Scheme5Observation Tag Address) (c : Scheme5Counter)
    (hwindow : scheme5InCandidateWindow state c = true)
    (htag : o.metadata.head? = some (d.viewTag (d.paymentSecret state.channelKey c)))
    (hoffset : d.offsetAddress (d.paymentSecret state.channelKey c) = none) :
    scheme5CandidateMatches d state o c = false := by
  simp only [scheme5CandidateMatches, hwindow, htag, recognizesPayment, hoffset,
    decide_true, Option.map_none, Option.getD_none, Bool.and_false]

/-- In-window derivations with the announced tag and successful matching address are accepted. -/
theorem scheme5_candidate_matches_from_conditions
    {ChannelKey SpendingKey Secret Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (d : Scheme5Derivation ChannelKey Secret Tag Address)
    (state : Scheme5ChannelState ChannelKey SpendingKey)
    (o : Scheme5Observation Tag Address) (c : Scheme5Counter) (secret : Secret) (address : Address)
    (hwindow : scheme5InCandidateWindow state c = true)
    (hsecret : d.paymentSecret state.channelKey c = secret)
    (htag : o.metadata.head? = some (d.viewTag secret))
    (hoffset : d.offsetAddress secret = some address)
    (haddress : o.address = address) :
    scheme5CandidateMatches d state o c = true := by
  simp only [scheme5CandidateMatches, hwindow, hsecret, htag, recognizesPayment,
    hoffset, decide_true, Option.map_some, Option.getD_some, haddress]
  rfl

/-- A singleton candidate enumeration reports its exact counter and updates replay state. -/
theorem scheme5_unique_updates_state {ChannelKey SpendingKey Secret Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (d : Scheme5Derivation ChannelKey Secret Tag Address)
    (state : Scheme5ChannelState ChannelKey SpendingKey)
    (o : Scheme5Observation Tag Address) (c : Scheme5Counter) (secret : Secret)
    (hshape : o.validShape = true)
    (hcandidates : scheme5MatchingCandidates d state o = [(c, secret)]) :
    (scheme5ScanTransition d state o).1 = .unique c secret ∧
    (scheme5ScanTransition d state o).2.highWater = max state.highWater c ∧
    (scheme5ScanTransition d state o).2.matched = c :: state.matched := by
  simp only [scheme5ScanTransition, hshape, hcandidates]
  exact ⟨trivial, trivial, trivial⟩

/-- Under exact derivation premises and a unique enumeration, scanning recovers that payment
and records its counter. The singleton enumeration is the explicit no-other-candidate premise. -/
theorem scheme5_complete_for_unique_candidate
    {ChannelKey SpendingKey Secret Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (d : Scheme5Derivation ChannelKey Secret Tag Address)
    (state : Scheme5ChannelState ChannelKey SpendingKey)
    (o : Scheme5Observation Tag Address) (c : Scheme5Counter) (secret : Secret) (address : Address)
    (hshape : o.validShape = true)
    (hwindow : scheme5InCandidateWindow state c = true)
    (hsecret : d.paymentSecret state.channelKey c = secret)
    (htag : o.metadata.head? = some (d.viewTag secret))
    (hoffset : d.offsetAddress secret = some address)
    (haddress : o.address = address)
    (hunique : scheme5MatchingCandidates d state o = [(c, secret)]) :
    scheme5CandidateMatches d state o c = true ∧
      (scheme5ScanTransition d state o).1 = .unique c secret ∧
      (scheme5ScanTransition d state o).2.highWater = max state.highWater c ∧
      (scheme5ScanTransition d state o).2.matched = c :: state.matched := by
  have hmatch := scheme5_candidate_matches_from_conditions d state o c secret address
    hwindow hsecret htag hoffset haddress
  have htransition := scheme5_unique_updates_state d state o c secret hshape hunique
  exact ⟨hmatch, htransition.1, htransition.2.1, htransition.2.2⟩

/-- No candidate, including a replayed counter, reports or updates state. -/
theorem scheme5_no_match_preserves_state {ChannelKey SpendingKey Secret Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (d : Scheme5Derivation ChannelKey Secret Tag Address)
    (state : Scheme5ChannelState ChannelKey SpendingKey)
    (o : Scheme5Observation Tag Address) (hshape : o.validShape = true)
    (hcandidates : scheme5MatchingCandidates d state o = []) :
    (scheme5ScanTransition d state o).1 = .noMatch ∧
    (scheme5ScanTransition d state o).2 = state := by
  simp only [scheme5ScanTransition, hshape, hcandidates]
  exact ⟨trivial, trivial⟩


/-- Re-adding an already-held channel preserves all of its accumulated state. -/
theorem add_scheme5_channel_idempotent {ChannelKey SpendingKey : Type} [BEq ChannelKey]
    (channels : List (Scheme5ChannelState ChannelKey SpendingKey))
    (channel : Scheme5ChannelState ChannelKey SpendingKey)
    (hheld : channels.any (fun held => held.channelKey == channel.channelKey) = true) :
    addScheme5Channel channels channel = channels := by
  unfold addScheme5Channel
  rw [hheld]
  rfl

/-! ## Deterministic semantic fixtures -/

/-- Concrete derivation used only for typed sequence fixtures. -/
def scheme5FixtureDerivation : Scheme5Derivation Nat Nat Nat Nat where
  paymentSecret _ c := c
  viewTag secret := secret
  offsetAddress secret := some secret

/-- Fixture announcement; trailing metadata is ignored by the scanner. -/
def scheme5FixtureObservation (c : Scheme5Counter) : Scheme5Observation Nat Nat :=
  { metadata := [c, 999], ephemeralKeyOccupied := false, address := c }

/-- Initial fixture state: high-water zero and counter zero reserved. -/
def scheme5FixtureInitialState : Scheme5ChannelState Nat Nat :=
  { channelKey := 0, spendingPublicKey := 0, highWater := 0, matched := [0] }

/-- V5-07 sequence with exact results and replay-state after all eight observations. -/
theorem scheme5_v507_sequence :
    let s0 := scheme5FixtureInitialState
    let (r1, s1) := scheme5ScanTransition scheme5FixtureDerivation s0 (scheme5FixtureObservation 21)
    let (r2, s2) := scheme5ScanTransition scheme5FixtureDerivation s1 (scheme5FixtureObservation 20)
    let (r3, s3) := scheme5ScanTransition scheme5FixtureDerivation s2 (scheme5FixtureObservation 1)
    let (r4, s4) := scheme5ScanTransition scheme5FixtureDerivation s3 (scheme5FixtureObservation 1)
    let (r5, s5) := scheme5ScanTransition scheme5FixtureDerivation s4 (scheme5FixtureObservation 21)
    let (r6, s6) := scheme5ScanTransition scheme5FixtureDerivation s5 (scheme5FixtureObservation 41)
    let (r7, s7) := scheme5ScanTransition scheme5FixtureDerivation s6 (scheme5FixtureObservation 2)
    let (r8, s8) := scheme5ScanTransition scheme5FixtureDerivation s7 (scheme5FixtureObservation 22)
    r1 = .noMatch ∧ s1 = s0 ∧
    r2 = .unique 20 20 ∧ s2.highWater = 20 ∧ s2.matched = [20, 0] ∧
    r3 = .unique 1 1 ∧ s3.highWater = 20 ∧ s3.matched = [1, 20, 0] ∧
    r4 = .noMatch ∧ s4 = s3 ∧
    r5 = .unique 21 21 ∧ s5.highWater = 21 ∧ s5.matched = [21, 1, 20, 0] ∧
    r6 = .unique 41 41 ∧ s6.highWater = 41 ∧ s6.matched = [41, 21, 1, 20, 0] ∧
    r7 = .noMatch ∧ s7 = s6 ∧
    r8 = .unique 22 22 ∧ s8.highWater = 41 ∧ s8.matched = [22, 41, 21, 1, 20, 0] := by
  decide

/-- Window boundary fixture: `h−20` is excluded and `h+20` included. -/
theorem scheme5_window_boundaries :
    scheme5InCandidateWindow
      { channelKey := 0, spendingPublicKey := 0, highWater := 30, matched := [0] } 10 = false ∧
    scheme5InCandidateWindow
      { channelKey := 0, spendingPublicKey := 0, highWater := 30, matched := [0] } 50 = true ∧
    scheme5InCandidateWindow
      { channelKey := 0, spendingPublicKey := 0, highWater := 30, matched := [0] } 0 = false := by
  decide

/-- A failed first candidate does not stop enumeration from finding a later valid candidate. -/
theorem scheme5_failed_then_later_candidate :
    let derivation : Scheme5Derivation Nat Nat Nat Nat :=
      { paymentSecret := fun _ c => c, viewTag := fun secret => secret,
        offsetAddress := fun secret => if secret = 1 then none else some secret }
    let state : Scheme5ChannelState Nat Nat :=
      { channelKey := 0, spendingPublicKey := 0, highWater := 0, matched := [0] }
    let observation : Scheme5Observation Nat Nat :=
      { metadata := [2, 1], ephemeralKeyOccupied := false, address := 2 }
    scheme5ScanTransition derivation state observation = (.unique 2 2,
      { state with highWater := 2, matched := [2, 0] }) := by
  decide

/-- A tag match with an address mismatch is rejected in the concrete fixture. -/
theorem scheme5_address_mismatch_rejected :
    scheme5CandidateMatches scheme5FixtureDerivation scheme5FixtureInitialState
      { metadata := [1], ephemeralKeyOccupied := false, address := 2 } 1 = false := by
  decide

/-- Multiple matching counters produce ambiguity without state mutation. -/
theorem scheme5_ambiguity_preserves_fixture_state :
    let derivation : Scheme5Derivation Nat Nat Nat Nat :=
      { paymentSecret := fun _ _ => 7, viewTag := fun _ => 1, offsetAddress := fun _ => some 9 }
    let state : Scheme5ChannelState Nat Nat :=
      { channelKey := 0, spendingPublicKey := 0, highWater := 0, matched := [0] }
    let observation : Scheme5Observation Nat Nat :=
      { metadata := [1], ephemeralKeyOccupied := false, address := 9 }
    scheme5ScanTransition derivation state observation =
      (.ambiguous ((List.range 20).map (fun c => (c + 1, 7))), state) := by
  decide

end PqStealth
