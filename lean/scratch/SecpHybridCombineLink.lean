import PqStealth.Secp256k1Codec

/-! Typed SHA3-256 combiner for the secp256k1/ML-KEM-768 hybrid. -/

open MLKEM MLKEM.Concrete
namespace PqStealth.Erc8441

/-- The bytes underlying a fixed-size ML-KEM shared secret. -/
def secretBytes (s : SharedSecret) : ByteArray := ⟨s.toArray⟩

/-- A byte array known to contain exactly 32 bytes as a ML-KEM shared secret. -/
def secretOfBytes (b : ByteArray) (h : b.size = 32) : SharedSecret :=
  ⟨b.data, h⟩

/-- Rendering a fixed-size byte array after conversion preserves every byte. -/
theorem secretBytes_secretOfBytes (b : ByteArray) (h : b.size = 32) :
    secretBytes (secretOfBytes b h) = b := by
  cases b
  rfl

/-- The 32-byte x-only ECDH result; the identity has no affine x-coordinate and maps to empty bytes. -/
def xOnlyBytes (p : Secp256k1Point) : ByteArray :=
  match p with
  | .zero => ByteArray.empty
  | .some x _ _ => bytesBE x.val 32

/-- SEC compressed encoding is defined for nonidentity points; the identity maps to empty bytes. -/
def pointBytes (p : Secp256k1Point) : ByteArray :=
  if h : p ≠ 0 then encodeSecp256k1Point p h else ByteArray.empty

/-- The point rendering agrees with the validated SEC codec whenever the point is nonidentity. -/
theorem pointBytes_nonzero (p : Secp256k1Point) (hp : p ≠ 0) :
    pointBytes p = encodeSecp256k1Point p hp := by
  unfold pointBytes
  simp only [dite_eq_left hp]

/-- The x-only rendering of an affine point is the canonical 32-byte big-endian coordinate. -/
theorem xOnlyBytes_affine (x y : Fp) (h : secp256k1Curve.Nonsingular x y) :
    xOnlyBytes (.some x y h) = bytesBE x.val 32 := rfl

/-- The exact ERC-8441 combiner, with its domain separator and seven ordered fields. -/
def typedHybridCombine (encodeEcSecret : Secp256k1Point → ByteArray)
    (encodePqSecret : SharedSecret → ByteArray)
    (encodeEphemeral : Secp256k1Point → ByteArray)
    (encodeCiphertext : Ciphertext mlkem768 mlkem768Encoding → ByteArray)
    (encodeViewing : Secp256k1Point → ByteArray)
    (encodeKey : EncapsulationKey mlkem768 mlkem768Encoding → ByteArray)
    (viewing : Secp256k1Point) (ek : EncapsulationKey mlkem768 mlkem768Encoding)
    (ephemeral : Secp256k1Point) (ct : Ciphertext mlkem768 mlkem768Encoding)
    (ecSecret : Secp256k1Point) (pqSecret : SharedSecret) : SharedSecret :=
  let ds := asciiBytes domainSeparator
  let digest := hybridCombine ds (encodeEcSecret ecSecret) (encodePqSecret pqSecret)
    (encodeEphemeral ephemeral) (encodeCiphertext ct) (encodeViewing viewing) (encodeKey ek)
  secretOfBytes digest (hybridCombine_length _ _ _ _ _ _ _)

/-- The typed combiner's bytes are precisely ERC-8441 SHA3-256 in protocol field order. -/
theorem typedHybridCombine_bytes (encodeEcSecret : Secp256k1Point → ByteArray)
    (encodePqSecret : SharedSecret → ByteArray)
    (encodeEphemeral : Secp256k1Point → ByteArray)
    (encodeCiphertext : Ciphertext mlkem768 mlkem768Encoding → ByteArray)
    (encodeViewing : Secp256k1Point → ByteArray)
    (encodeKey : EncapsulationKey mlkem768 mlkem768Encoding → ByteArray)
    (viewing : Secp256k1Point) (ek : EncapsulationKey mlkem768 mlkem768Encoding)
    (ephemeral : Secp256k1Point) (ct : Ciphertext mlkem768 mlkem768Encoding)
    (ecSecret : Secp256k1Point) (pqSecret : SharedSecret) :
    secretBytes (typedHybridCombine encodeEcSecret encodePqSecret encodeEphemeral
      encodeCiphertext encodeViewing encodeKey viewing ek ephemeral ct ecSecret pqSecret) =
      hybridCombine (asciiBytes domainSeparator) (encodeEcSecret ecSecret)
        (encodePqSecret pqSecret) (encodeEphemeral ephemeral) (encodeCiphertext ct)
        (encodeViewing viewing) (encodeKey ek) := by
  exact secretBytes_secretOfBytes _ _

/-- The concrete byte-combiner instantiates the secp256k1/ML-KEM anonymity reduction. -/
theorem typedHybrid_anonAdvantage_le_anoCca
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
    (hn : Nat.Prime Secp256k1.n)
    (f : Secp256k1Point → Secp256k1Point)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem768 mlkem768Encoding → EncapsulationKey mlkem768 mlkem768Encoding)
    (encodeEcSecret : Secp256k1Point → ByteArray)
    (encodePqSecret : SharedSecret → ByteArray)
    (encodeEphemeral : Secp256k1Point → ByteArray)
    (encodeCiphertext : Ciphertext mlkem768 mlkem768Encoding → ByteArray)
    (encodeViewing : Secp256k1Point → ByteArray)
    (encodeKey : EncapsulationKey mlkem768 mlkem768Encoding → ByteArray)
    (adv : StealthScheme.UnlinkAdv
      (Secp256k1Point × EncapsulationKey mlkem768 mlkem768Encoding)
      (Secp256k1Point × Ciphertext mlkem768 mlkem768Encoding)) :
    hybrid768AnonAdvantage (secp256k1KEM hp hord hn f) viewingPublicOfSecret
      encapsulationPublicOfSecret
      (typedHybridCombine encodeEcSecret encodePqSecret encodeEphemeral encodeCiphertext
        encodeViewing encodeKey) adv ≤
      KEM.ANO_CCA_Advantage mlkem768KEM ProbCompRuntime.probComp
        ((KEM.unlinkToANO (KEM.redAdv₂ (secp256k1KEM hp hord hn f) adv)).toANO_CCA
          (K := SharedSecret)) :=
  secp256k1_hybrid768_anonAdvantage_le_anoCca hp hord hn f viewingPublicOfSecret
    encapsulationPublicOfSecret _ adv

/-- The typed combiner using the actual x-coordinate, fixed-size secret bytes and SEC point
codec. External ML-KEM serialization remains explicit rather than silently guessed. -/
def secpMlkemCombine
    (encodeCiphertext : Ciphertext mlkem768 mlkem768Encoding → ByteArray)
    (encodeKey : EncapsulationKey mlkem768 mlkem768Encoding → ByteArray) :
    Secp256k1Point → EncapsulationKey mlkem768 mlkem768Encoding → Secp256k1Point →
      Ciphertext mlkem768 mlkem768Encoding → Secp256k1Point → SharedSecret → SharedSecret :=
  typedHybridCombine xOnlyBytes secretBytes pointBytes encodeCiphertext pointBytes encodeKey

/-- The specialized typed secret projects to the byte-level ERC-8441 combiner. -/
theorem secpMlkemCombine_bytes
    (encodeCiphertext : Ciphertext mlkem768 mlkem768Encoding → ByteArray)
    (encodeKey : EncapsulationKey mlkem768 mlkem768Encoding → ByteArray)
    (viewing : Secp256k1Point) (ek : EncapsulationKey mlkem768 mlkem768Encoding)
    (ephemeral : Secp256k1Point) (ct : Ciphertext mlkem768 mlkem768Encoding)
    (ecSecret : Secp256k1Point) (pqSecret : SharedSecret) :
    secretBytes (secpMlkemCombine encodeCiphertext encodeKey
      viewing ek ephemeral ct ecSecret pqSecret) =
      hybridCombine (asciiBytes domainSeparator) (xOnlyBytes ecSecret)
        (secretBytes pqSecret) (pointBytes ephemeral) (encodeCiphertext ct)
        (pointBytes viewing) (encodeKey ek) :=
  typedHybridCombine_bytes _ _ _ _ _ _ _ _ _ _ _ _

/-- The secp256k1/ML-KEM reduction instantiated with the byte-exact SHA3 combiner.
FIPS serialization of the two ML-KEM fields remains an external obligation. -/
theorem secpMlkem_anonAdvantage_le_anoCca
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
    (hn : Nat.Prime Secp256k1.n)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem768 mlkem768Encoding → EncapsulationKey mlkem768 mlkem768Encoding)
    (encodeCiphertext : Ciphertext mlkem768 mlkem768Encoding → ByteArray)
    (encodeKey : EncapsulationKey mlkem768 mlkem768Encoding → ByteArray)
    (adv : StealthScheme.UnlinkAdv
      (Secp256k1Point × EncapsulationKey mlkem768 mlkem768Encoding)
      (Secp256k1Point × Ciphertext mlkem768 mlkem768Encoding)) :
    hybrid768AnonAdvantage (secp256k1KEM hp hord hn id) viewingPublicOfSecret
      encapsulationPublicOfSecret (secpMlkemCombine encodeCiphertext encodeKey) adv ≤
      KEM.ANO_CCA_Advantage mlkem768KEM ProbCompRuntime.probComp
        ((KEM.unlinkToANO (KEM.redAdv₂ (secp256k1KEM hp hord hn id) adv)).toANO_CCA
          (K := SharedSecret)) :=
  secp256k1_hybrid768_anonAdvantage_le_anoCca hp hord hn id viewingPublicOfSecret
    encapsulationPublicOfSecret _ adv

end PqStealth.Erc8441
