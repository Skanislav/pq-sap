import PqStealth.KEM.KEMAnonymity.StealthScheme
import PqStealth.Scheme.PaymentObservation
import PqStealth.Scheme.Scheme3

/-! # Scheme 3 payment-observation bridge -/

namespace PqStealth

/-- The typed observation recognizer agrees with `ofKEMFull.scan` when
`scheme3Aux` is supplied as the full auxiliary-data generator. -/
theorem scheme3Observation_scan_eq
    {SpendingPub ViewingPub EncapsulationKey SK EphemeralPub KemCiphertext Secret Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (kem : KEM (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey) SK
      (Scheme3Ciphertext EphemeralPub KemCiphertext) Secret)
    (viewTag : Secret → Tag) (stealthAddress : SpendingPub → Secret → Address)
    (sk : SK × Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
    (ciphertext : Scheme3Ciphertext EphemeralPub KemCiphertext)
    (observation : PaymentObservation Tag Address)
    (secret : Secret)
    (hdecaps : kem.decaps sk.1 ciphertext = pure (some secret)) :
    (StealthScheme.ofKEMFull kem
      (fun secret metaAddress => scheme3Aux viewTag stealthAddress secret metaAddress)).scan sk
        (ciphertext, observation) = pure
      (recognizesPayment viewTag (some ∘ stealthAddress sk.2.spendingPub) secret observation) := by
  simp only [StealthScheme.ofKEMFull, hdecaps, scheme3Aux, recognizesPayment]
  rfl

/-- Failed decapsulation is rejected by the full-announcement scanner. -/
theorem scheme3Observation_scan_none
    {SpendingPub ViewingPub EncapsulationKey SK EphemeralPub KemCiphertext Secret Tag Address : Type}
    [DecidableEq Tag] [DecidableEq Address]
    (kem : KEM (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey) SK
      (Scheme3Ciphertext EphemeralPub KemCiphertext) Secret)
    (viewTag : Secret → Tag) (stealthAddress : SpendingPub → Secret → Address)
    (sk : SK × Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
    (ciphertext : Scheme3Ciphertext EphemeralPub KemCiphertext)
    (observation : PaymentObservation Tag Address)
    (hdecaps : kem.decaps sk.1 ciphertext = pure none) :
    (StealthScheme.ofKEMFull kem
      (fun secret metaAddress => scheme3Aux viewTag stealthAddress secret metaAddress)).scan sk
        (ciphertext, observation) = pure false := by
  simp only [StealthScheme.ofKEMFull, hdecaps, pure_bind]
  rfl

end PqStealth
