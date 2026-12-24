import PqStealth.Scheme.Scheme3Observation

/-!
# Scheme 3 to Scheme 5 channel derivation

Typed schemeId 5 channel derivation from matched schemeId 3 payments. Serialization and SHA3 are injected.

## Main definitions

* `PqStealth.MatchedChannelPayment`: a schemeId 3 payment fully recognized by its view tag and
  address
* `PqStealth.recognizeChannelPayment`: records a payment; derives its schemeId 5 channel key only
  after full schemeId 3 recognition
* `PqStealth.openMatchedChannel`: reports a recognized payment once; installs a channel only with
  CHANNEL opt-in
-/

namespace PqStealth

/-- The six hybrid-exchange values bound by the opening derivations. -/
structure HybridExchangeInputs (Input : Type) where
  /-- secp256k1 ECDH shared secret (32-byte x-coordinate). -/
  ecdhSharedSecret : Input
  /-- ML-KEM shared secret. -/
  kemSharedSecret : Input
  /-- Compressed ephemeral public key. -/
  ephemeralPublicKey : Input
  /-- ML-KEM ciphertext. -/
  kemCiphertext : Input
  /-- Registered viewing public key. -/
  viewingPublicKey : Input
  /-- Registered ML-KEM encapsulation public key. -/
  kemPublicKey : Input

/-- SchemeId 3 payment-secret domain separator. -/
def scheme3PaymentDomain : String := "pq-stealth/hybrid-payment/v1"

/-- SchemeId 5 pairwise-channel domain separator. -/
def scheme5ChannelDomain : String := "pq-stealth/pairwise/v1"

/-- Injected hybrid combiner with the domain separator prepended to the six inputs. -/
structure ChannelOpeningDerivation (Input Digest : Type) where
  /-- Compute the hybrid digest for the supplied domain and six values. -/
  hybridCombine : String → HybridExchangeInputs Input → Digest

/-- SchemeId 3 payment secret derived from an opening's six hybrid inputs. -/
def openingPaymentSecret {Input Digest : Type} (d : ChannelOpeningDerivation Input Digest)
    (inputs : HybridExchangeInputs Input) : Digest :=
  d.hybridCombine scheme3PaymentDomain inputs

/-- SchemeId 5 channel key, independently domain-separated from the payment secret. -/
def openingChannelKey {Input Digest : Type} (d : ChannelOpeningDerivation Input Digest)
    (inputs : HybridExchangeInputs Input) : Digest :=
  d.hybridCombine scheme5ChannelDomain inputs

/-- A schemeId 3 payment fully recognized by its view tag and address. -/
structure MatchedChannelPayment (Digest : Type) where
  /-- SchemeId 3 payment secret. -/
  paymentSecret : Digest
  /-- Separately derived schemeId 5 channel key. -/
  channelKey : Digest

/-- Record a payment and derive its schemeId 5 channel key only after full schemeId 3 recognition. -/
def recognizeChannelPayment {Input Digest Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (derivation : ChannelOpeningDerivation Input Digest)
    (viewTag : Digest → Tag) (offsetAddress : Digest → Option Address)
    (inputs : HybridExchangeInputs Input) (observation : PaymentObservation Tag Address) :
    Option (MatchedChannelPayment Digest) :=
  let payment := openingPaymentSecret derivation inputs
  if recognizesPayment viewTag offsetAddress payment observation then
    some ⟨payment, openingChannelKey derivation inputs⟩
  else none

/-- Persistent opening state records reported payments and installed channel keys. -/
structure ChannelOpeningState (Digest : Type) where
  /-- Payment secrets already reported. -/
  reportedPayments : List Digest
  /-- Channel keys already installed for memo scanning. -/
  installedChannels : List Digest
  deriving DecidableEq, Repr

/-- Report a recognized payment once; install a channel only with CHANNEL opt-in.
A replay is a no-op and cannot reset an installed channel. -/
def openMatchedChannel {Digest : Type} [DecidableEq Digest]
    (state : ChannelOpeningState Digest) (channelOptIn : Bool)
    (matched : MatchedChannelPayment Digest) : ChannelOpeningState Digest :=
  match decide (matched.paymentSecret ∈ state.reportedPayments) with
  | true => state
  | false =>
    { reportedPayments := matched.paymentSecret :: state.reportedPayments
      installedChannels :=
        match channelOptIn, decide (matched.channelKey ∈ state.installedChannels) with
        | true, false => matched.channelKey :: state.installedChannels
        | _, _ => state.installedChannels }

/-- A rejected full matcher cannot register an opening or derive an installed channel. -/
theorem no_channel_payment_without_full_match {Input Digest Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (derivation : ChannelOpeningDerivation Input Digest)
    (viewTag : Digest → Tag) (offsetAddress : Digest → Option Address)
    (inputs : HybridExchangeInputs Input) (observation : PaymentObservation Tag Address)
    (hreject : recognizesPayment viewTag offsetAddress
      (openingPaymentSecret derivation inputs) observation = false) :
    recognizeChannelPayment derivation viewTag offsetAddress inputs observation = none := by
  change (if recognizesPayment viewTag offsetAddress
      (openingPaymentSecret derivation inputs) observation then
    some (MatchedChannelPayment.mk (openingPaymentSecret derivation inputs)
      (openingChannelKey derivation inputs))
    else none) = none
  rw [hreject]
  rfl
/-- Opt-out still reports a matched payment but installs no channel. -/
theorem channel_opt_out_retains_payment {Digest : Type} [DecidableEq Digest]
    (state : ChannelOpeningState Digest) (matched : MatchedChannelPayment Digest)
    (hnew : matched.paymentSecret ∉ state.reportedPayments) :
    (openMatchedChannel state false matched).reportedPayments =
      matched.paymentSecret :: state.reportedPayments ∧
    (openMatchedChannel state false matched).installedChannels = state.installedChannels := by
  have hreportedDec : decide (matched.paymentSecret ∈ state.reportedPayments) = false := by
    cases hval : decide (matched.paymentSecret ∈ state.reportedPayments) with
    | false => rfl
    | true => exact False.elim (hnew (of_decide_eq_true hval))
  simp only [openMatchedChannel, hreportedDec]
  exact ⟨trivial, trivial⟩

/-- Opt-in reports a fresh payment and installs its derived channel key. -/
theorem channel_opt_in_installs {Digest : Type} [DecidableEq Digest]
    (state : ChannelOpeningState Digest) (matched : MatchedChannelPayment Digest)
    (hnew : matched.paymentSecret ∉ state.reportedPayments)
    (hchannel : matched.channelKey ∉ state.installedChannels) :
    (openMatchedChannel state true matched).reportedPayments =
      matched.paymentSecret :: state.reportedPayments ∧
    (openMatchedChannel state true matched).installedChannels =
      matched.channelKey :: state.installedChannels := by
  have hreportedDec : decide (matched.paymentSecret ∈ state.reportedPayments) = false := by
    cases hval : decide (matched.paymentSecret ∈ state.reportedPayments) with
    | false => rfl
    | true => exact False.elim (hnew (of_decide_eq_true hval))
  have hchannelDec : decide (matched.channelKey ∈ state.installedChannels) = false := by
    cases hval : decide (matched.channelKey ∈ state.installedChannels) with
    | false => rfl
    | true => exact False.elim (hchannel (of_decide_eq_true hval))
  simp only [openMatchedChannel, hreportedDec, hchannelDec]
  exact ⟨trivial, trivial⟩

/-- Replaying an opening does not report again or change channel state. -/
theorem channel_open_replay_is_noop {Digest : Type} [DecidableEq Digest]
    (state : ChannelOpeningState Digest) (matched : MatchedChannelPayment Digest)
    (hreported : matched.paymentSecret ∈ state.reportedPayments) :
    openMatchedChannel state true matched = state := by
  have hreportedDec : decide (matched.paymentSecret ∈ state.reportedPayments) = true := by
    cases hval : decide (matched.paymentSecret ∈ state.reportedPayments) with
    | true => rfl
    | false => exact False.elim ((of_decide_eq_false hval) hreported)
  simp only [openMatchedChannel, hreportedDec]

/-- The two schemeId 3 → schemeId 5 derivations use distinct domain separators. -/
theorem scheme3_to_scheme5_domain_separation {Input Digest : Type}
    (d : ChannelOpeningDerivation Input Digest) (inputs : HybridExchangeInputs Input) :
    openingPaymentSecret d inputs = d.hybridCombine "pq-stealth/hybrid-payment/v1" inputs ∧
    openingChannelKey d inputs = d.hybridCombine "pq-stealth/pairwise/v1" inputs := by
  constructor <;> rfl

/-- Typed fixture: opt-out retains the payment and a replay does not install a channel. -/
theorem channel_open_opt_out_and_replay_fixture :
    let matched : MatchedChannelPayment Nat := ⟨7, 11⟩
    let initial : ChannelOpeningState Nat := ⟨[], []⟩
    let once := openMatchedChannel initial false matched
    once = ⟨[7], []⟩ ∧ openMatchedChannel once true matched = once := by
  decide

end PqStealth
