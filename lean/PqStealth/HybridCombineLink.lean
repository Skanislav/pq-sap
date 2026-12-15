import PqStealth.HybridCombineInj
import PqStealth.MLKEM
import PqStealth.Secp256k1KEM

/-!
# The byte-level combiner as an instance of the abstract `combine`

The hybrid theorems take `combine : ViewingPub → EncapsulationKey → EphemeralPub → Ciphertext →
EcdhSecret → MLKEM.SharedSecret → MLKEM.SharedSecret` as an abstract function, and model it as a random
oracle on its six inputs (`combinerSpec`). ERC-8441 instead hashes a byte string:
`hybridCombine ds ssEc ssPq epk ct viewingPkEc ek = SHA3-256 (ds ‖ …)`.

This module connects the two. `concreteCombine` is `hybridCombine` composed with fixed-width
packers, with the type of the abstract `combine`; `concreteCombine_eq` says it factors through the
byte preimage; and `combineInput_injective` says that preimage determines the six inputs when the
packers are injective. So distinct tuples have distinct preimages, which is the fact the
identification of a random oracle on bytes with one on the six-tuple needs.

The hybrid theorem restated at the end does not use that fact: `hybrid768_anonAdvantage_le_anoCca`
holds for every `combine`, so `secp256k1_concrete_hybrid768_anonAdvantage_le_anoCca` is that
theorem specialised, not a bound that depends on the combiner.

Taken as given: the packers and SHA3-256 as a random oracle. `CombinerPackers.Injective` cannot
hold at the concrete ML-KEM-768 key and ciphertext types: they are backed by `ByteArray` and are
infinite (`infinite_mlkem768Ciphertext`), so no map into a fixed-width vector is injective. The
statement is vacuous there; an honest version needs injectivity on well-formed values only. Not proved here: the compressed-point
encoding itself, and the game-level step that replaces a random oracle on bytes by one on tuples.
-/

namespace PqStealth.Erc8441

/-- A fixed-width byte vector as a `ByteArray`. -/
def vecToByteArray {n : Nat} (v : Vector UInt8 n) : ByteArray := ⟨v.toArray⟩

/-- The `ByteArray` of a width-`n` vector has `n` bytes. -/
theorem vecToByteArray_size {n : Nat} (v : Vector UInt8 n) : (vecToByteArray v).size = n := by
  exact v.size_toArray

/-- Distinct width-`n` vectors give distinct byte arrays. -/
theorem vecToByteArray_injective {n : Nat} : Function.Injective (vecToByteArray (n := n)) := by
  intro v w h
  have h1 : v.toArray = w.toArray := congrArg ByteArray.data h
  exact Vector.toArray_inj.mp h1

/-- The fixed-width encodings of the combiner's inputs, at the ERC-8441 widths: compressed points
33 B, the ML-KEM-768 key 1184 B and ciphertext 1088 B, the ECDH x-coordinate 32 B. -/
structure CombinerPackers (ViewingPub EncKey EphemeralPub KemCt EcdhSecret : Type) where
  /-- The recipient's compressed viewing key. -/
  viewing : ViewingPub → Vector UInt8 33
  /-- The ML-KEM-768 encapsulation key. -/
  encKey : EncKey → Vector UInt8 1184
  /-- The ephemeral compressed public key. -/
  ephemeral : EphemeralPub → Vector UInt8 33
  /-- The ML-KEM-768 ciphertext. -/
  kemCt : KemCt → Vector UInt8 1088
  /-- The ECDH shared secret, the x-coordinate alone. -/
  ecdhSecret : EcdhSecret → Vector UInt8 32

/-- The packers are injective: the encodings lose no information. -/
def CombinerPackers.Injective {V E P C S : Type} (pk : CombinerPackers V E P C S) : Prop :=
  Function.Injective pk.viewing ∧ Function.Injective pk.encKey ∧
    Function.Injective pk.ephemeral ∧ Function.Injective pk.kemCt ∧
    Function.Injective pk.ecdhSecret

variable {V E P C S : Type}

/-- The byte string `hybridCombine` hashes, for the six abstract inputs. -/
def combineInput (pk : CombinerPackers V E P C S) (ds : ByteArray)
    (v : V) (e : E) (p : P) (c : C) (s : S) (q : MLKEM.SharedSecret) : ByteArray :=
  ds ++ vecToByteArray (pk.ecdhSecret s) ++ vecToByteArray q ++ vecToByteArray (pk.ephemeral p) ++
    vecToByteArray (pk.kemCt c) ++ vecToByteArray (pk.viewing v) ++ vecToByteArray (pk.encKey e)

/-- The ERC-8441 combiner at the type of the abstract `combine`. -/
def concreteCombine (pk : CombinerPackers V E P C S) (ds : ByteArray)
    (v : V) (e : E) (p : P) (c : C) (s : S) (q : MLKEM.SharedSecret) : MLKEM.SharedSecret :=
  ⟨(hybridCombine ds (vecToByteArray (pk.ecdhSecret s)) (vecToByteArray q)
      (vecToByteArray (pk.ephemeral p)) (vecToByteArray (pk.kemCt c))
      (vecToByteArray (pk.viewing v)) (vecToByteArray (pk.encKey e))).data,
    by
      have h := hybridCombine_length ds (vecToByteArray (pk.ecdhSecret s)) (vecToByteArray q)
        (vecToByteArray (pk.ephemeral p)) (vecToByteArray (pk.kemCt c))
        (vecToByteArray (pk.viewing v)) (vecToByteArray (pk.encKey e))
      exact h⟩

/-- `concreteCombine` is SHA3-256 of the byte preimage `combineInput`. -/
theorem concreteCombine_eq (pk : CombinerPackers V E P C S) (ds : ByteArray)
    (v : V) (e : E) (p : P) (c : C) (s : S) (q : MLKEM.SharedSecret) :
    (concreteCombine pk ds v e p c s q).toArray = (PqStealth.Crypto.Keccak.sha3_256 (combineInput pk ds v e p c s q)).data
      := rfl

/-- **The preimage determines the six inputs** when the packers are injective, so a random oracle
on the bytes is a random oracle on the tuple. -/
theorem combineInput_injective {pk : CombinerPackers V E P C S} (hpk : pk.Injective)
    (ds : ByteArray) {v v' : V} {e e' : E} {p p' : P} {c c' : C} {s s' : S}
    {q q' : MLKEM.SharedSecret}
    (h : combineInput pk ds v e p c s q = combineInput pk ds v' e' p' c' s' q') :
    v = v' ∧ e = e' ∧ p = p' ∧ c = c' ∧ s = s' ∧ q = q' := by
  obtain ⟨hv, he, hp, hc, hs⟩ := hpk
  have sz : ∀ {n : Nat} (x : Vector UInt8 n), (vecToByteArray x).size = n := vecToByteArray_size
  obtain ⟨-, hs₁, hq₁, hp₁, hc₁, hv₁, he₁⟩ :=
    hybridCombine_preimage_injective (by rfl) (by rw [sz, sz]) (by rw [sz, sz])
      (by rw [sz, sz]) (by rw [sz, sz]) (by rw [sz, sz]) h
  exact ⟨hv (vecToByteArray_injective hv₁), he (vecToByteArray_injective he₁),
    hp (vecToByteArray_injective hp₁), hc (vecToByteArray_injective hc₁),
    hs (vecToByteArray_injective hs₁), vecToByteArray_injective hq₁⟩

/-- The hybrid collapse theorem over secp256k1 with the ERC-8441 byte combiner as `combine`. The
packers must be injective for the tuple-oracle reading of `combine` to be faithful
(`combineInput_injective`); the bound itself holds for any packers. -/
theorem secp256k1_concrete_hybrid768_anonAdvantage_le_anoCca {K : Type}
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp) (f : Secp256k1Point → K)
    (pk : CombinerPackers Secp256k1Point
      (MLKEM.EncapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding) Secp256k1Point
      (MLKEM.Ciphertext MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding) K)
    (ds : ByteArray)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret :
      MLKEM.DecapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding →
        MLKEM.EncapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding)
    (adv : StealthScheme.UnlinkAdv
      (Secp256k1Point × MLKEM.EncapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding)
      (Secp256k1Point × MLKEM.Ciphertext MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding)) :
    hybrid768AnonAdvantage (secp256k1KEM hp hord f) viewingPublicOfSecret
      encapsulationPublicOfSecret (concreteCombine pk ds) adv ≤
      KEM.ANO_CCA_Advantage mlkem768KEM ProbCompRuntime.probComp
        ((KEM.unlinkToANO (KEM.redAdv₂ (secp256k1KEM hp hord f) adv)).toANO_CCA
          (K := MLKEM.SharedSecret)) :=
  secp256k1_hybrid768_anonAdvantage_le_anoCca hp hord f viewingPublicOfSecret
    encapsulationPublicOfSecret (concreteCombine pk ds) adv

end PqStealth.Erc8441
