
/-!
# Typed payment observations

## Main definitions

* `PqStealth.PaymentObservation`: the public tag/address pair carried by a payment announcement
-/

namespace PqStealth

/-- The public tag/address pair carried by a payment announcement. -/
abbrev PaymentObservation (Tag Address : Type) := Tag × Address

/-- Recognize an observation from a secret, requiring both the tag and the
successfully derived address to agree. -/
def recognizesPayment {Secret Tag Address : Type} [DecidableEq Tag] [DecidableEq Address]
    (viewTag : Secret → Tag) (offsetAddress : Secret → Option Address)
    (secret : Secret) (observation : PaymentObservation Tag Address) : Bool :=
  decide (observation.1 = viewTag secret) &&
    ((offsetAddress secret).map (fun address => decide (observation.2 = address))).getD false

/-- A secret recognizes its own successfully derived observation. -/
theorem recognizesPayment_same_secret {Secret Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (viewTag : Secret → Tag) (offsetAddress : Secret → Option Address)
    (secret : Secret) (address : Address) (hoffset : offsetAddress secret = some address) :
    recognizesPayment viewTag offsetAddress secret (viewTag secret, address) = true := by
  simp only [recognizesPayment, hoffset, Option.map_some, Option.getD_some, decide_true]
  rfl

/-- A mismatched announced tag is rejected, irrespective of address derivation. -/
theorem recognizesPayment_mismatched_tag {Secret Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (viewTag : Secret → Tag) (offsetAddress : Secret → Option Address)
    (secret : Secret) (tag : Tag) (address : Address) (htag : tag ≠ viewTag secret) :
    recognizesPayment viewTag offsetAddress secret (tag, address) = false := by
  simp only [recognizesPayment, htag, decide_false, Bool.false_and]

end PqStealth
