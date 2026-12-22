import PqStealth.Hybrid.EcdhKEM
import PqStealth.Hybrid.HybridKEM.SumBound
import PqStealth.KEM.KEMAnonymity.Oracle
import PqStealth.Scheme.ANOAssumption

/-!
# The hybrid collapse with a concrete first leg

`hybrid768_anonAdvantage_le_anoCca` takes `CiphertextFreeRider ecdhKem` as a hypothesis. This
module discharges it with the textbook DH leg `ecdhKEM`, so the hypothesis is shown to be
satisfiable by a real first leg and the theorem is not vacuous in that argument.

Scope: `ecdhKEM` is generic over any `Module` group; it is not instantiated at secp256k1 and
does no point validation. The ML-KEM leg's ANO-CCA advantage is still an assumption.
-/

open OracleComp OracleSpec
open MLKEM MLKEM.Concrete

namespace PqStealth

/-- The hybrid collapse theorem with the first leg fixed to `ecdhKEM`: the free-rider
hypothesis is discharged by `ecdhKEM_freeRider`. -/
theorem ecdh_hybrid768_anonAdvantage_le_anoCca
    {F G K : Type} [CommRing F] [AddCommGroup G] [Module F G] [SampleableType F]
    (g : G) (f : G → K)
    (viewingPublicOfSecret : F → G)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem768 mlkem768Encoding → EncapsulationKey mlkem768 mlkem768Encoding)
    (combine : G → EncapsulationKey mlkem768 mlkem768Encoding → G →
      Ciphertext mlkem768 mlkem768Encoding → K → SharedSecret → SharedSecret)
    (adv : StealthScheme.UnlinkAdv
      (G × EncapsulationKey mlkem768 mlkem768Encoding)
      (G × Ciphertext mlkem768 mlkem768Encoding)) :
    hybrid768AnonAdvantage (KEM.ecdhKEM F G K g f) viewingPublicOfSecret
      encapsulationPublicOfSecret combine adv ≤
      KEM.ANO_CCA_Advantage mlkem768KEM ProbCompRuntime.probComp
        ((KEM.unlinkToANO (KEM.redAdv₂ (KEM.ecdhKEM F G K g f) adv)).toANO_CCA
          (K := SharedSecret)) :=
  hybrid768_anonAdvantage_le_anoCca (KEM.ecdhKEM F G K g f) viewingPublicOfSecret
    encapsulationPublicOfSecret combine (KEM.ecdhKEM_freeRider g f) adv

end PqStealth
