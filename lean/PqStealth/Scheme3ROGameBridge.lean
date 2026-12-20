import PqStealth.Scheme3

/-! Scheme-3 game transport for a fixed combiner-oracle answer. -/

open OracleComp OracleSpec

namespace PqStealth

/-- Fixing the combiner oracle transports the entire typed scheme-3 unlinkability
experiment, including announcements, auxiliary data, and the adversary, to the
pure parallel-combiner experiment. This is a fixed-function identity, not a
random-oracle security claim. -/
theorem scheme3ROWith_unlinkExp_eq_parallel
    {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret ViewTag Address : Type}
    [DecidableEq ViewTag] [DecidableEq Address]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewingPublicOfSecret : ViewingSecret → ViewingPub)
    (encapsulationPublicOfSecret : DecapsulationKey → EncapsulationKey)
    (h : ViewingPub × EncapsulationKey × EphemeralPub × KemCiphertext × EcdhSecret × KemSecret →
      HybridSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address)) :
    (StealthScheme.scheme3
      (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem viewingPublicOfSecret
        encapsulationPublicOfSecret h) viewTag stealthAddress).UnlinkExp adv =
    (StealthScheme.scheme3
      (scheme3HybridKEMOfComponents spendingPubGen ecdhKem mlkem viewingPublicOfSecret
        encapsulationPublicOfSecret (fun a b c d e f => h (a, b, c, d, e, f)))
      viewTag stealthAddress).UnlinkExp adv := by
  rw [scheme3HybridKEMROWith_eq]

/-- The fixed-oracle scheme-3 ciphertext-anonymity term is exactly the
ordinary parallel hybrid's anonymity against the spending-key reduction. -/
theorem scheme3ROWith_anonAdvantage_eq_parallel_reduced
    {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret : Type}
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewingPublicOfSecret : ViewingSecret → ViewingPub)
    (encapsulationPublicOfSecret : DecapsulationKey → EncapsulationKey)
    (h : ViewingPub × EncapsulationKey × EphemeralPub × KemCiphertext × EcdhSecret × KemSecret →
      HybridSecret)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3Ciphertext EphemeralPub KemCiphertext)) :
    (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem viewingPublicOfSecret
      encapsulationPublicOfSecret h).anonAdvantage adv =
    (KEM.parallel ecdhKem mlkem viewingPublicOfSecret encapsulationPublicOfSecret
      (fun a b c d e f => h (a, b, c, d, e, f))).anonAdvantage
      (scheme3AdvReduce spendingPubGen adv) := by
  rw [scheme3HybridKEMROWith_eq]
  exact scheme3HybridKEM_anonAdvantage_reduce spendingPubGen _ adv

end PqStealth
