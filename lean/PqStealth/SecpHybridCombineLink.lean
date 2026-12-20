import PqStealth.Scheme3ROSecurityJoin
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
def typedHybridCombine768 (encodeEcSecret : Secp256k1Point → ByteArray)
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
theorem typedHybridCombine768_bytes (encodeEcSecret : Secp256k1Point → ByteArray)
    (encodePqSecret : SharedSecret → ByteArray)
    (encodeEphemeral : Secp256k1Point → ByteArray)
    (encodeCiphertext : Ciphertext mlkem768 mlkem768Encoding → ByteArray)
    (encodeViewing : Secp256k1Point → ByteArray)
    (encodeKey : EncapsulationKey mlkem768 mlkem768Encoding → ByteArray)
    (viewing : Secp256k1Point) (ek : EncapsulationKey mlkem768 mlkem768Encoding)
    (ephemeral : Secp256k1Point) (ct : Ciphertext mlkem768 mlkem768Encoding)
    (ecSecret : Secp256k1Point) (pqSecret : SharedSecret) :
    secretBytes (typedHybridCombine768 encodeEcSecret encodePqSecret encodeEphemeral
      encodeCiphertext encodeViewing encodeKey viewing ek ephemeral ct ecSecret pqSecret) =
      hybridCombine (asciiBytes domainSeparator) (encodeEcSecret ecSecret)
        (encodePqSecret pqSecret) (encodeEphemeral ephemeral) (encodeCiphertext ct)
        (encodeViewing viewing) (encodeKey ek) := by
  exact secretBytes_secretOfBytes _ _

/-- The concrete byte-combiner instantiates the secp256k1/ML-KEM anonymity reduction. -/
theorem typedHybrid768_anonAdvantage_le_anoCca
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
      (typedHybridCombine768 encodeEcSecret encodePqSecret encodeEphemeral encodeCiphertext
        encodeViewing encodeKey) adv ≤
      KEM.ANO_CCA_Advantage mlkem768KEM ProbCompRuntime.probComp
        ((KEM.unlinkToANO (KEM.redAdv₂ (secp256k1KEM hp hord hn f) adv)).toANO_CCA
          (K := SharedSecret)) :=
  secp256k1_hybrid768_anonAdvantage_le_anoCca hp hord hn f viewingPublicOfSecret
    encapsulationPublicOfSecret _ adv

/-- The typed combiner using the actual x-coordinate, fixed-size secret bytes and SEC point
codec. External ML-KEM serialization remains explicit rather than silently guessed. -/
def secpMlkem768Combine
    (encodeCiphertext : Ciphertext mlkem768 mlkem768Encoding → ByteArray)
    (encodeKey : EncapsulationKey mlkem768 mlkem768Encoding → ByteArray) :
    Secp256k1Point → EncapsulationKey mlkem768 mlkem768Encoding → Secp256k1Point →
      Ciphertext mlkem768 mlkem768Encoding → Secp256k1Point → SharedSecret → SharedSecret :=
  typedHybridCombine768 xOnlyBytes secretBytes pointBytes encodeCiphertext pointBytes encodeKey

/-- The specialized typed secret projects to the byte-level ERC-8441 combiner. -/
theorem secpMlkem768Combine_bytes
    (encodeCiphertext : Ciphertext mlkem768 mlkem768Encoding → ByteArray)
    (encodeKey : EncapsulationKey mlkem768 mlkem768Encoding → ByteArray)
    (viewing : Secp256k1Point) (ek : EncapsulationKey mlkem768 mlkem768Encoding)
    (ephemeral : Secp256k1Point) (ct : Ciphertext mlkem768 mlkem768Encoding)
    (ecSecret : Secp256k1Point) (pqSecret : SharedSecret) :
    secretBytes (secpMlkem768Combine encodeCiphertext encodeKey
      viewing ek ephemeral ct ecSecret pqSecret) =
      hybridCombine (asciiBytes domainSeparator) (xOnlyBytes ecSecret)
        (secretBytes pqSecret) (pointBytes ephemeral) (encodeCiphertext ct)
        (pointBytes viewing) (encodeKey ek) :=
  typedHybridCombine768_bytes _ _ _ _ _ _ _ _ _ _ _ _

/-- The secp256k1/ML-KEM reduction instantiated with the byte-exact SHA3 combiner.
FIPS serialization of the two ML-KEM fields remains an external obligation. -/
theorem secpMlkem768_anonAdvantage_le_anoCca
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
      encapsulationPublicOfSecret (secpMlkem768Combine encodeCiphertext encodeKey) adv ≤
      KEM.ANO_CCA_Advantage mlkem768KEM ProbCompRuntime.probComp
        ((KEM.unlinkToANO (KEM.redAdv₂ (secp256k1KEM hp hord hn id) adv)).toANO_CCA
          (K := SharedSecret)) :=
  secp256k1_hybrid768_anonAdvantage_le_anoCca hp hord hn id viewingPublicOfSecret
    encapsulationPublicOfSecret _ adv

/-- The reference-profile combiner with explicit ML-KEM-1024 serialization functions. -/
def typedHybridCombine1024 (encodeEcSecret : Secp256k1Point → ByteArray)
    (encodePqSecret : SharedSecret → ByteArray)
    (encodeEphemeral : Secp256k1Point → ByteArray)
    (encodeCiphertext : Ciphertext mlkem1024 mlkem1024Encoding → ByteArray)
    (encodeViewing : Secp256k1Point → ByteArray)
    (encodeKey : EncapsulationKey mlkem1024 mlkem1024Encoding → ByteArray)
    (viewing : Secp256k1Point) (ek : EncapsulationKey mlkem1024 mlkem1024Encoding)
    (ephemeral : Secp256k1Point) (ct : Ciphertext mlkem1024 mlkem1024Encoding)
    (ecSecret : Secp256k1Point) (pqSecret : SharedSecret) : SharedSecret :=
  let digest := hybridCombine (asciiBytes domainSeparator) (encodeEcSecret ecSecret)
    (encodePqSecret pqSecret) (encodeEphemeral ephemeral) (encodeCiphertext ct)
    (encodeViewing viewing) (encodeKey ek)
  secretOfBytes digest (hybridCombine_length _ _ _ _ _ _ _)

/-- The reference-profile typed combiner renders exactly the protocol SHA3 input order. -/
theorem typedHybridCombine1024_bytes (encodeEcSecret : Secp256k1Point → ByteArray)
    (encodePqSecret : SharedSecret → ByteArray)
    (encodeEphemeral : Secp256k1Point → ByteArray)
    (encodeCiphertext : Ciphertext mlkem1024 mlkem1024Encoding → ByteArray)
    (encodeViewing : Secp256k1Point → ByteArray)
    (encodeKey : EncapsulationKey mlkem1024 mlkem1024Encoding → ByteArray)
    (viewing : Secp256k1Point) (ek : EncapsulationKey mlkem1024 mlkem1024Encoding)
    (ephemeral : Secp256k1Point) (ct : Ciphertext mlkem1024 mlkem1024Encoding)
    (ecSecret : Secp256k1Point) (pqSecret : SharedSecret) :
    secretBytes (typedHybridCombine1024 encodeEcSecret encodePqSecret encodeEphemeral
      encodeCiphertext encodeViewing encodeKey viewing ek ephemeral ct ecSecret pqSecret) =
      hybridCombine (asciiBytes domainSeparator) (encodeEcSecret ecSecret)
        (encodePqSecret pqSecret) (encodeEphemeral ephemeral) (encodeCiphertext ct)
        (encodeViewing viewing) (encodeKey ek) :=
  secretBytes_secretOfBytes _ _

/-- SEC point and x-coordinate encoding with explicit ML-KEM-1024 serialization. -/
def secpMlkem1024Combine
    (encodeCiphertext : Ciphertext mlkem1024 mlkem1024Encoding → ByteArray)
    (encodeKey : EncapsulationKey mlkem1024 mlkem1024Encoding → ByteArray) :
    Secp256k1Point → EncapsulationKey mlkem1024 mlkem1024Encoding → Secp256k1Point →
      Ciphertext mlkem1024 mlkem1024Encoding → Secp256k1Point → SharedSecret → SharedSecret :=
  typedHybridCombine1024 xOnlyBytes secretBytes pointBytes encodeCiphertext pointBytes encodeKey

/-- The typed secp256k1/ML-KEM-1024 combiner has the specified byte-level output. -/
theorem secpMlkem1024Combine_bytes
    (encodeCiphertext : Ciphertext mlkem1024 mlkem1024Encoding → ByteArray)
    (encodeKey : EncapsulationKey mlkem1024 mlkem1024Encoding → ByteArray)
    (viewing : Secp256k1Point) (ek : EncapsulationKey mlkem1024 mlkem1024Encoding)
    (ephemeral : Secp256k1Point) (ct : Ciphertext mlkem1024 mlkem1024Encoding)
    (ecSecret : Secp256k1Point) (pqSecret : SharedSecret) :
    secretBytes (secpMlkem1024Combine encodeCiphertext encodeKey
      viewing ek ephemeral ct ecSecret pqSecret) =
      hybridCombine (asciiBytes domainSeparator) (xOnlyBytes ecSecret)
        (secretBytes pqSecret) (pointBytes ephemeral) (encodeCiphertext ct)
        (pointBytes viewing) (encodeKey ek) :=
  typedHybridCombine1024_bytes _ _ _ _ _ _ _ _ _ _ _ _

/-- The ciphertext anonymity residual is bounded by the two ML-KEM-1024 SPR terms for an
explicit simulator. No bound on those terms is asserted. -/
theorem secpMlkem1024_anonAdvantage_le_spr
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
    (hn : Nat.Prime Secp256k1.n)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem1024 mlkem1024Encoding → EncapsulationKey mlkem1024 mlkem1024Encoding)
    (encodeCiphertext : Ciphertext mlkem1024 mlkem1024Encoding → ByteArray)
    (encodeKey : EncapsulationKey mlkem1024 mlkem1024Encoding → ByteArray)
    (sim : ProbComp (Ciphertext mlkem1024 mlkem1024Encoding))
    (adv : StealthScheme.UnlinkAdv
      (Secp256k1Point × EncapsulationKey mlkem1024 mlkem1024Encoding)
      (Secp256k1Point × Ciphertext mlkem1024 mlkem1024Encoding)) :
    (KEM.parallel (secp256k1KEM hp hord hn id) mlkem1024KEM viewingPublicOfSecret
      encapsulationPublicOfSecret (secpMlkem1024Combine encodeCiphertext encodeKey)).anonAdvantage
        adv ≤
      mlkem1024KEM.sprAdv sim (KEM.redAdv₂ (secp256k1KEM hp hord hn id) adv) true +
      mlkem1024KEM.sprAdv sim (KEM.redAdv₂ (secp256k1KEM hp hord hn id) adv) false :=
  (KEM.anonAdvantage_parallel_le_of_freeRider₁
    (secp256k1KEM hp hord hn id) mlkem1024KEM viewingPublicOfSecret
    encapsulationPublicOfSecret (secpMlkem1024Combine encodeCiphertext encodeKey) adv
    (secp256k1KEM_freeRider hp hord hn id)).trans
    (KEM.anonAdvantage_le_sprAdv mlkem1024KEM sim
      (KEM.redAdv₂ (secp256k1KEM hp hord hn id) adv))

/-- The tuple interface to the typed reference-profile combiner. -/
def secpMlkem1024TupleCombine
    (encodeCiphertext : Ciphertext mlkem1024 mlkem1024Encoding → ByteArray)
    (encodeKey : EncapsulationKey mlkem1024 mlkem1024Encoding → ByteArray)
    (x : Secp256k1Point × EncapsulationKey mlkem1024 mlkem1024Encoding × Secp256k1Point ×
      Ciphertext mlkem1024 mlkem1024Encoding × Secp256k1Point × SharedSecret) : SharedSecret :=
  secpMlkem1024Combine encodeCiphertext encodeKey
    x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2

/-- The fixed-function reference-profile hybrid used by the passive announcement experiment. -/
noncomputable def secpMlkem1024AnnouncementKEM {SpendingPub : Type}
    (spendingPubGen : ProbComp SpendingPub)
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
    (hn : Nat.Prime Secp256k1.n)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem1024 mlkem1024Encoding → EncapsulationKey mlkem1024 mlkem1024Encoding)
    (encodeCiphertext : Ciphertext mlkem1024 mlkem1024Encoding → ByteArray)
    (encodeKey : EncapsulationKey mlkem1024 mlkem1024Encoding → ByteArray) :=
  scheme3HybridKEMROWith spendingPubGen (secp256k1KEM hp hord hn id) mlkem1024KEM
    viewingPublicOfSecret encapsulationPublicOfSecret
    (secpMlkem1024TupleCombine encodeCiphertext encodeKey)

/-- Passive fixed-function bound for the typed secp256k1/ML-KEM-1024 hybrid. The two
hybrid IND-CPA terms, auxiliary-key dependence and ciphertext anonymity remain explicit. -/
theorem secpMlkem1024_announcement_unlinkAdvantage_le_indCpa
    {SpendingPub ViewTag Address : Type} [DecidableEq ViewTag] [DecidableEq Address]
    (spendingPubGen : ProbComp SpendingPub)
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
    (hn : Nat.Prime Secp256k1.n)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem1024 mlkem1024Encoding → EncapsulationKey mlkem1024 mlkem1024Encoding)
    (encodeCiphertext : Ciphertext mlkem1024 mlkem1024Encoding → ByteArray)
    (encodeKey : EncapsulationKey mlkem1024 mlkem1024Encoding → ByteArray)
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress SpendingPub Secp256k1Point
        (EncapsulationKey mlkem1024 mlkem1024Encoding))
      (Scheme3Announcement Secp256k1Point (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address)) :
    let kem := secpMlkem1024AnnouncementKEM spendingPubGen hp hord hn viewingPublicOfSecret
      encapsulationPublicOfSecret encodeCiphertext encodeKey
    (StealthScheme.scheme3 kem viewTag stealthAddress).unlinkAdvantage adv ≤
      (KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
        (indCpaAdv kem (scheme3Aux viewTag stealthAddress) adv true)).toReal +
      auxKeyIndependence kem (scheme3Aux viewTag stealthAddress) adv +
      kem.anonAdvantage (adv.cipherOf (scheme3Aux viewTag stealthAddress)) +
      (KEMScheme.IND_CPA_Advantage ProbCompRuntime.probComp
        (indCpaAdv kem (scheme3Aux viewTag stealthAddress) adv false)).toReal :=
  Scheme3ROSecurityJoin.announcement_unlinkAdvantage_le_indCpa_1024 spendingPubGen
    (secp256k1KEM hp hord hn id) viewingPublicOfSecret encapsulationPublicOfSecret
    (secpMlkem1024TupleCombine encodeCiphertext encodeKey) viewTag stealthAddress adv

end PqStealth.Erc8441
