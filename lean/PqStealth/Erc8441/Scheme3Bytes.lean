import PqStealth.Erc8441.Scheme3Secp256k1Concrete
import PqStealth.Erc8441.Secp256k1ScalarMul

/-!
# ERC-8441 schemeId 3 byte layer: codecs, checks and the scanner

The executable byte functions of ERC-8441 schemeId 3 (ML-KEM-1024 profile) that sit between the
wire and the typed scheme-3 model of `Scheme3` / `Scheme3Secp256k1Concrete`:

* The meta-address codec (§2.2): exactly 1634 bytes, split 33 / 33 / 1568, both points through
  the SEC1 decoder `decompressPoint`, the encapsulation key as `t̂ ‖ ρ` (1536 + 32 bytes). Under
  `Nat.Prime p` the decoder `decodeMetaAddress` accepts exactly the encodings of meta-addresses
  with two affine points and a size-correct key.
* The modulus check on an encapsulation key (FIPS 203 §7.2): VCVio's `encapsulationKeyCheck` at
  ML-KEM-1024, which re-encodes the decoded `t̂` and compares (FFI-free); honest keys pass it.
  Nothing in this layer applies it: `decodeMetaAddress` checks lengths and points only, so a
  decoded key may fail the check, where the reference sender rejects such a key.
* The seed envelope (§2.1): 128 bytes, with its length, equality and scalar-range rejections, in
  the reference implementation's order.
* The offset range check on a supplied base (§1), tied to `offsetScalar` without changing that
  definition.
* The announcement codec (§2.3): the 1601-byte `ephemeralPubKey = epk ‖ ct`, the view tag as
  `metadata[0]`, the 20-byte address (`decodeAnnouncement`).
* The recipient's scanner (§2.5, §2.7). It dispatches on the announcement's schemeId before
  parsing anything and never infers the KEM from a length; then entry checks, ECDH, ML-KEM
  decapsulation (a parameter `decapsPq`), the combiner, the view tag, the range-checked offset
  and the address, with a distinct skip per stage (a wrong length and an invalid `epk` are both
  `skipEntry`; an identity stealth point and an address mismatch are both `skipAddress`).

Points are computed on coordinates (`Secp256k1ScalarMul.addC`, `mulC`), which the kernel can
evaluate; `Scheme3BytesGame` carries them to Mathlib's group law. ML-KEM decapsulation is a
parameter because the pinned hashes are FFI `@[extern] opaque`: the game bridge instantiates it
with `MLKEM.decapsInternal`, the fixture replay with the fixture's `ss_pq`. Nothing here claims
full ERC wire conformance.

## Main definitions

* `PqStealth.Erc8441.scanBytes`: the ERC-8441 scheme-3 scanner on bytes.
* `PqStealth.Erc8441.ekCheck`: the FIPS 203 modulus check on an encapsulation key: every 12-bit
  coefficient is below `q`.
* `PqStealth.Erc8441.offsetOfBase`: the ERC's scalar range check on a big-endian base:
  `0 < base < n`, otherwise a failure.
* `PqStealth.Erc8441.seedSplit`: the seed envelope (§2.1):
  `seed = spending_seed ‖ viewing_ec_seed ‖ d ‖ z`, 32 bytes each.
* `PqStealth.Erc8441.encodeEphemeralPubKey`: `ephemeralPubKey = epk ‖ ct`: 33 + 1568 bytes.
* `PqStealth.Erc8441.encodeAnnouncement`: the scheme-3 wire form of a typed announcement:
  schemeId 3, the view tag as the whole metadata.
* `PqStealth.Erc8441.scanFromSecret`: the stages after the entry checks: view tag, range-checked
  offset, stealth point and address.
* `PqStealth.Erc8441.encodeMetaAddress`: `spending_pk ‖ viewing_pk_ec ‖ ek`, 33 + 33 + 1568
  bytes.

## Main statements

* `PqStealth.Erc8441.decodeMetaAddress_size`: whatever `decodeMetaAddress` accepts has exactly
  1634 bytes.
* `PqStealth.Erc8441.decodeMetaAddress_eq_some_iff`: under `Nat.Prime p`, the decoder accepts
  exactly the canonical encodings (two affine points, a size-correct key).
* `PqStealth.Erc8441.ekCheck_keygenInternal`: honestly generated keys pass `ekCheck`.
* `PqStealth.Erc8441.extract_ephemeralPubKey`: for a size-correct ciphertext, bytes `[0, 33)` of
  `encodeEphemeralPubKey c` are `compressBytes c.ephemeralPub` and bytes `[33, 1601)` are
  `ctBytes c.kemCiphertext`.
* `PqStealth.Erc8441.scanBytes_of_schemeId_ne`: any schemeId other than 3 is rejected whatever
  the bytes.
* `PqStealth.Erc8441.offsetScalar_eq_offsetOfBase`: `offsetScalar` is the range check applied to
  the SHA-256 base.
* `PqStealth.Erc8441.seedSplit_eq_ok`: accepted seeds have 128 bytes and secrets in
  `[1, n − 1]`.
* `PqStealth.Erc8441.encodeEphemeralPubKey_size`: for a size-correct ciphertext,
  `encodeEphemeralPubKey c` has 1601 bytes.

## References

* [FIPS203]: the encapsulation-key modulus check and the ML-KEM-1024 sizes.
* [SEC1]: the compressed encoding of the two public keys and `epk`.
-/

open MLKEM MLKEM.Concrete

namespace PqStealth.Erc8441

/-! ## Types at the ERC-8441 profile -/

/-- The ML-KEM-1024 encapsulation key. -/
abbrev Ek1024 : Type := EncapsulationKey mlkem1024 mlkem1024Encoding

/-- The ML-KEM-1024 ciphertext. -/
abbrev Ct1024 : Type := Ciphertext mlkem1024 mlkem1024Encoding

/-- The typed ERC-8441 meta-address over secp256k1 and ML-KEM-1024. -/
abbrev Erc8441MetaAddress : Type := Scheme3MetaAddress Secp256k1Point Secp256k1Point Ek1024

/-- The typed ERC-8441 announcement: `(epk, ct)`, the view tag and the stealth address. -/
abbrev Erc8441Announcement : Type :=
  Scheme3Announcement Secp256k1Point Ct1024 ByteArray ByteArray

/-! ## Fixed-width slices -/

/-- A byte array of exactly `n` bytes as a fixed-width vector. -/
def toVec? (n : Nat) (b : ByteArray) : Option (Vector UInt8 n) :=
  if h : b.size = n then some ⟨b.data, h⟩ else none

theorem toVec?_eq_some_iff {n : Nat} {b : ByteArray} {v : Vector UInt8 n} :
    toVec? n b = some v ↔ vecToByteArray v = b := by
  unfold toVec?
  constructor
  · intro h
    split_ifs at h with hs
    cases h
    rfl
  · intro h
    have hs : b.size = n := h ▸ vecToByteArray_size v
    rw [dite_eq_left hs]
    subst h
    rfl

/-- `toVec?` reads back a vector's bytes. -/
theorem toVec?_vecToByteArray {n : Nat} (v : Vector UInt8 n) : toVec? n (vecToByteArray v) = some v :=
  toVec?_eq_some_iff.mpr rfl

/-- The compressed encoding as a vector is the compressed encoding as bytes. -/
theorem vecToByteArray_compressPoint (P : Secp256k1Point) :
    vecToByteArray (compressPoint P) = compressBytes P := rfl

/-- SEC1 decoding of a byte array: exactly 33 bytes, then `decompressPoint`. -/
def decodePoint (b : ByteArray) : Option Secp256k1Point := (toVec? 33 b).bind decompressPoint

theorem decodePoint_sound {b : ByteArray} {P : Secp256k1Point} (h : decodePoint b = some P) :
    P ≠ .zero ∧ compressBytes P = b := by
  unfold decodePoint at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, hP⟩ := h
  obtain ⟨hz, hc⟩ := decompressPoint_sound hP
  have hb := toVec?_eq_some_iff.mp hv
  rw [← hc] at hb
  exact ⟨hz, hb⟩

/-- **The point decoder accepts exactly the compressed encodings of affine points.** -/
theorem decodePoint_eq_some_iff (hp : Nat.Prime Secp256k1.p) {b : ByteArray} {P : Secp256k1Point} :
    decodePoint b = some P ↔ P ≠ .zero ∧ compressBytes P = b := by
  refine ⟨decodePoint_sound, ?_⟩
  rintro ⟨hz, rfl⟩
  unfold decodePoint
  rw [← vecToByteArray_compressPoint, toVec?_vecToByteArray, Option.bind_some]
  exact (decompressPoint_eq_some_iff hp).mpr ⟨hz, rfl⟩

/-! ## ML-KEM-1024 key and ciphertext bytes -/

/-- The encoded `t̂` of an encapsulation key. -/
def tHatBytes (e : Ek1024) : ByteArray := e.tHatEncoded

/-- The 1568-byte encapsulation key `t̂ ‖ ρ` (FIPS 203 `ek`). -/
def ekBytes (e : Ek1024) : ByteArray := tHatBytes e ++ vecToByteArray e.rho

/-- Reads a 1568-byte encapsulation key as `t̂ ‖ ρ`. -/
def ekOfBytes? (b : ByteArray) : Option Ek1024 :=
  if b.size = 1568 then
    (toVec? 32 (b.extract 1536 1568)).map fun rho => ⟨b.extract 0 1536, rho⟩
  else none

/-- The encoded `u` of a ciphertext. -/
def uBytes (c : Ct1024) : ByteArray := c.uEncoded

/-- The encoded `v` of a ciphertext. -/
def vBytes (c : Ct1024) : ByteArray := c.vEncoded

/-- The 1568-byte ciphertext `u ‖ v` (FIPS 203 `c`). -/
def ctBytes (c : Ct1024) : ByteArray := uBytes c ++ vBytes c

/-- Reads ciphertext bytes as `u ‖ v`, split at 1408. Total: the caller checks the length. -/
def ctOfBytes (b : ByteArray) : Ct1024 := ⟨b.extract 0 1408, b.extract 1408 1568⟩

theorem ekBytes_size {e : Ek1024} (he : e ∈ mlkem1024WellFormedEk) : (ekBytes e).size = 1568 := by
  have h : (tHatBytes e).size = 1536 := he
  rw [ekBytes, ByteArray.size_append, h, vecToByteArray_size]

theorem ctBytes_size {c : Ct1024} (hc : c ∈ mlkem1024WellFormedCt) : (ctBytes c).size = 1568 := by
  have h : (uBytes c).size = 1408 ∧ (vBytes c).size = 160 := hc
  rw [ctBytes, ByteArray.size_append, h.1, h.2]

/-- `(a ++ b).extract 0 a.size` and `(a ++ b).extract a.size (a.size + b.size)` give back the
parts. -/
theorem extract_append_parts {a b : ByteArray} {i j : Nat} (hi : i = a.size) (hj : j = a.size + b.size) :
    (a ++ b).extract 0 i = a ∧ (a ++ b).extract i j = b :=
  ⟨ByteArray.extract_append_eq_left hi, ByteArray.extract_append_eq_right hi hj⟩

/-- A byte array is its own prefix of its full length. -/
theorem extract_zero_of_size {b : ByteArray} {n : Nat} (h : b.size = n) : b.extract 0 n = b := by
  rw [← h]
  exact ByteArray.extract_zero_size

/-- Adjacent slices join. -/
theorem extract_join {b : ByteArray} {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k) :
    b.extract i j ++ b.extract j k = b.extract i k := by
  rw [ByteArray.extract_append_extract, Nat.min_eq_left hij, Nat.max_eq_right hjk]

theorem ekOfBytes?_ekBytes {e : Ek1024} (he : e ∈ mlkem1024WellFormedEk) :
    ekOfBytes? (ekBytes e) = some e := by
  have h : (tHatBytes e).size = 1536 := he
  have hs := ekBytes_size he
  obtain ⟨h1, h2⟩ := extract_append_parts (a := tHatBytes e)
    (b := vecToByteArray e.rho) (i := 1536) (j := 1568) h.symm
    (by rw [h, vecToByteArray_size])
  unfold ekOfBytes?
  rw [ite_eq_left hs]
  simp only [ekBytes] at h1 h2 ⊢
  rw [h2, toVec?_vecToByteArray, Option.map_some, h1]
  rfl

theorem ekOfBytes?_sound {b : ByteArray} {e : Ek1024} (h : ekOfBytes? b = some e) :
    e ∈ mlkem1024WellFormedEk ∧ ekBytes e = b := by
  unfold ekOfBytes? at h
  split_ifs at h with hs
  rw [Option.map_eq_some_iff] at h
  obtain ⟨rho, hrho, rfl⟩ := h
  have hrho' := toVec?_eq_some_iff.mp hrho
  refine ⟨?_, ?_⟩
  · show (b.extract 0 1536).size = 1536
    rw [ByteArray.size_extract, hs]
    rfl
  · show b.extract 0 1536 ++ vecToByteArray rho = b
    rw [hrho', extract_join (by decide) (by decide), extract_zero_of_size hs]

theorem ctOfBytes_mem {b : ByteArray} (hb : b.size = 1568) : ctOfBytes b ∈ mlkem1024WellFormedCt := by
  show (b.extract 0 1408).size = 1408 ∧ (b.extract 1408 1568).size = 160
  rw [ByteArray.size_extract, ByteArray.size_extract, hb]
  exact ⟨rfl, rfl⟩

theorem ctBytes_ctOfBytes {b : ByteArray} (hb : b.size = 1568) : ctBytes (ctOfBytes b) = b := by
  show b.extract 0 1408 ++ b.extract 1408 1568 = b
  rw [extract_join (by decide) (by decide), extract_zero_of_size hb]

theorem ctOfBytes_ctBytes {c : Ct1024} (hc : c ∈ mlkem1024WellFormedCt) :
    ctOfBytes (ctBytes c) = c := by
  have h : (uBytes c).size = 1408 ∧ (vBytes c).size = 160 := hc
  obtain ⟨h1, h2⟩ := extract_append_parts (a := uBytes c)
    (b := vBytes c) (i := 1408) (j := 1568) h.1.symm (by rw [h.1, h.2])
  rcases c with ⟨u, v⟩
  simp only [ctOfBytes, ctBytes] at h1 h2 ⊢
  rw [h1, h2]
  rfl

/-- Appending an array to `Array.ofFn` of its own padded reads: the packers produce `a ++ b`. -/
theorem vecToByteArray_ofFn_getD {n : Nat} (a : Array UInt8) (ha : a.size = n) :
    vecToByteArray (Vector.ofFn fun i : Fin n => a.getD i.val 0) = ⟨a⟩ := by
  apply ByteArray.ext
  show (Vector.ofFn fun i : Fin n => a.getD i.val 0).toArray = a
  apply Array.ext
  · simp only [Vector.toArray_ofFn, Array.size_ofFn, ha]
  · intro i h1 h2
    simp only [Vector.toArray_ofFn, Array.getElem_ofFn, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem h2, Option.getD_some]

/-- On size-correct keys the combiner's key packer emits the key's bytes. -/
theorem vecToByteArray_mlkem1024EkPacker {e : Ek1024} (he : e ∈ mlkem1024WellFormedEk) :
    vecToByteArray (mlkem1024EkPacker e) = ekBytes e := by
  have h : (tHatBytes e).data.size = 1536 := he
  unfold mlkem1024EkPacker
  rw [vecToByteArray_ofFn_getD _ (by
    rw [Array.size_append]
    exact (show (tHatBytes e).data.size + e.rho.toArray.size = 1568 by
      rw [h, Vector.size_toArray]))]
  apply ByteArray.ext
  simp only [ekBytes, ByteArray.data_append]
  rfl

/-- On size-correct ciphertexts the combiner's ciphertext packer emits the ciphertext's bytes. -/
theorem vecToByteArray_mlkem1024CtPacker {c : Ct1024} (hc : c ∈ mlkem1024WellFormedCt) :
    vecToByteArray (mlkem1024CtPacker c) = ctBytes c := by
  have h : (uBytes c).data.size = 1408 ∧ (vBytes c).data.size = 160 :=
    hc
  unfold mlkem1024CtPacker
  rw [vecToByteArray_ofFn_getD _ (by
    rw [Array.size_append]
    exact (show (uBytes c).data.size + (vBytes c).data.size = 1568 by rw [h.1, h.2]))]
  apply ByteArray.ext
  simp only [ctBytes, ByteArray.data_append]
  rfl

/-! ## The meta-address (§2.2) -/

/-- `spending_pk ‖ viewing_pk_ec ‖ ek`, 33 + 33 + 1568 bytes. -/
def encodeMetaAddress (m : Erc8441MetaAddress) : ByteArray :=
  compressBytes m.spendingPub ++ compressBytes m.viewingPub ++ ekBytes m.encapsulationKey

/-- **The meta-address decoder (§2.2).** Exactly 1634 bytes; both 33-byte points must decode
(`decompressPoint`); the remaining 1568 bytes are the key `t̂ ‖ ρ`. The key's FIPS 203 modulus
check is the separate `ekCheck`. -/
def decodeMetaAddress (b : ByteArray) : Option Erc8441MetaAddress :=
  if b.size = 1634 then
    (decodePoint (b.extract 0 33)).bind fun s =>
      (decodePoint (b.extract 33 66)).bind fun v =>
        (ekOfBytes? (b.extract 66 1634)).map fun e => ⟨s, v, e⟩
  else none

/-- Splitting `a ‖ b ‖ c` at 33 and 66 when `a` and `b` have 33 bytes and `c` has 1568. -/
theorem extract_meta_parts {a b c : ByteArray} (ha : a.size = 33) (hb : b.size = 33)
    (hc : c.size = 1568) :
    (a ++ b ++ c).extract 0 33 = a ∧ (a ++ b ++ c).extract 33 66 = b ∧
      (a ++ b ++ c).extract 66 1634 = c := by
  have hab : (a ++ b).size = 66 := by rw [ByteArray.size_append, ha, hb]
  obtain ⟨h1, h2⟩ := extract_append_parts (a := a) (b := b) (i := 33) (j := 66) ha.symm
    (by rw [ha, hb])
  obtain ⟨h3, h4⟩ := extract_append_parts (a := a ++ b) (b := c) (i := 66) (j := 1634) hab.symm
    (by rw [hab, hc])
  refine ⟨?_, ?_, h4⟩
  · rw [ByteArray.append_assoc, ByteArray.extract_append_eq_left ha.symm]
  · have h5 := congrArg (fun y : ByteArray => y.extract 33 66) h3
    simp only [ByteArray.extract_extract] at h5
    rw [h2] at h5
    exact h5

theorem decodeMetaAddress_sound {b : ByteArray} {m : Erc8441MetaAddress}
    (h : decodeMetaAddress b = some m) :
    m.spendingPub ≠ .zero ∧ m.viewingPub ≠ .zero ∧ m.encapsulationKey ∈ mlkem1024WellFormedEk ∧
      encodeMetaAddress m = b := by
  unfold decodeMetaAddress at h
  split_ifs at h with hs
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨s, hs', h⟩ := h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨v, hv', h⟩ := h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨e, he', rfl⟩ := h
  obtain ⟨hs0, hsb⟩ := decodePoint_sound hs'
  obtain ⟨hv0, hvb⟩ := decodePoint_sound hv'
  obtain ⟨hwf, heb⟩ := ekOfBytes?_sound he'
  refine ⟨hs0, hv0, hwf, ?_⟩
  show compressBytes s ++ compressBytes v ++ ekBytes e = b
  rw [hsb, hvb, heb, extract_join (by decide) (by decide), extract_join (by decide) (by decide),
    extract_zero_of_size hs]

/-- The decoder accepts only canonical encodings: decoding then re-encoding gives the input. -/
theorem encodeMetaAddress_of_decode {b : ByteArray} {m : Erc8441MetaAddress}
    (h : decodeMetaAddress b = some m) : encodeMetaAddress m = b :=
  (decodeMetaAddress_sound h).2.2.2

/-- Whatever the decoder accepts has exactly 1634 bytes. -/
theorem decodeMetaAddress_size {b : ByteArray} {m : Erc8441MetaAddress}
    (h : decodeMetaAddress b = some m) : b.size = 1634 := by
  unfold decodeMetaAddress at h
  split_ifs at h with hs
  exact hs

theorem encodeMetaAddress_size {m : Erc8441MetaAddress}
    (he : m.encapsulationKey ∈ mlkem1024WellFormedEk) : (encodeMetaAddress m).size = 1634 := by
  rw [encodeMetaAddress, ByteArray.size_append, ByteArray.size_append, compressBytes_size,
    compressBytes_size, ekBytes_size he]

/-- **Round trip.** Under `Nat.Prime p` the decoder inverts the encoder on meta-addresses with
two affine points and a size-correct key. -/
theorem decodeMetaAddress_encodeMetaAddress (hp : Nat.Prime Secp256k1.p) {m : Erc8441MetaAddress}
    (hs : m.spendingPub ≠ .zero) (hv : m.viewingPub ≠ .zero)
    (he : m.encapsulationKey ∈ mlkem1024WellFormedEk) :
    decodeMetaAddress (encodeMetaAddress m) = some m := by
  obtain ⟨h1, h2, h3⟩ := extract_meta_parts (compressBytes_size m.spendingPub)
    (compressBytes_size m.viewingPub) (ekBytes_size he)
  unfold decodeMetaAddress
  rw [ite_eq_left (encodeMetaAddress_size he)]
  simp only [encodeMetaAddress] at h1 h2 h3 ⊢
  rw [h1, h2, h3, (decodePoint_eq_some_iff hp).mpr ⟨hs, rfl⟩, Option.bind_some,
    (decodePoint_eq_some_iff hp).mpr ⟨hv, rfl⟩, Option.bind_some, ekOfBytes?_ekBytes he,
    Option.map_some]

/-- **The decoder accepts exactly the canonical encodings** of meta-addresses with two affine
points and a size-correct key (under `Nat.Prime p`). -/
theorem decodeMetaAddress_eq_some_iff (hp : Nat.Prime Secp256k1.p) {b : ByteArray}
    {m : Erc8441MetaAddress} :
    decodeMetaAddress b = some m ↔
      m.spendingPub ≠ .zero ∧ m.viewingPub ≠ .zero ∧ m.encapsulationKey ∈ mlkem1024WellFormedEk ∧
        encodeMetaAddress m = b := by
  refine ⟨decodeMetaAddress_sound, ?_⟩
  rintro ⟨hs, hv, he, rfl⟩
  exact decodeMetaAddress_encodeMetaAddress hp hs hv he

/-! ## The encapsulation-key check (FIPS 203 §7.2) -/

/-- The FIPS 203 modulus check on an encapsulation key: decoding `t̂` and re-encoding it gives the
same bytes, that is, every 12-bit coefficient is below `q`. FFI-free. `decodeMetaAddress` does not
apply it. -/
def ekCheck (e : Ek1024) : Bool := MLKEM.encapsulationKeyCheck mlkem1024Encoding e

/-- Honestly generated keys pass the check. -/
theorem ekCheck_keygenInternal (d z : MLKEM.Seed32) :
    ekCheck (MLKEM.keygenInternal concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives d z).1 =
      true :=
  MLKEM.encapsulationKeyCheck_keygenInternal_eq_true _ _ _ d z

/-! ## Scalars from bytes and the seed envelope (§1, §2.1) -/

/-- The ERC's scalar range check on a big-endian base: `0 < base < n`, otherwise a failure (never
a reduction mod `n`). -/
def offsetOfBase (b : ByteArray) : Option Scalar :=
  let t := natOfBE b
  if h : 0 < t ∧ t < Secp256k1.n then some ⟨t, h.2⟩ else none

/-- `offsetScalar` is the range check applied to the SHA-256 base. -/
theorem offsetScalar_eq_offsetOfBase (ss : ByteArray) : offsetScalar ss =
    offsetOfBase (EthLib.Cryptography.Hash.sha256 (asciiBytes offsetDomain ++ ss)) := rfl

/-- A scalar that passes the range check is positive. -/
theorem offsetOfBase_pos {b : ByteArray} {t : Scalar} (h : offsetOfBase b = some t) : 0 < t.val := by
  unfold offsetOfBase at h
  dsimp only at h
  split_ifs at h with hh
  cases h
  exact hh.1

/-- **The private-scalar decoder (§1).** Exactly 32 bytes, read big-endian, in `[1, n − 1]`. Any
other length is a failure whatever its value, so a padded or truncated encoding is not a
scalar. -/
def decodeScalar (b : ByteArray) : Option Scalar :=
  if b.size = 32 then offsetOfBase b else none

/-- A byte array of any length other than 32 is not a private scalar. -/
theorem decodeScalar_eq_none_of_size_ne {b : ByteArray} (h : b.size ≠ 32) :
    decodeScalar b = none :=
  ite_eq_right h

/-- On 32 bytes the decoder is the range check. -/
theorem decodeScalar_eq_offsetOfBase {b : ByteArray} (h : b.size = 32) :
    decodeScalar b = offsetOfBase b :=
  ite_eq_left h

/-- The decoder accepts the 32-byte big-endian encoding of every scalar in `[1, n − 1]`. -/
theorem decodeScalar_bytesBE (t : Scalar) (ht : 0 < t.val) :
    decodeScalar (bytesBE t.val 32) = some t := by
  have hnat : natOfBE (bytesBE t.val 32) = t.val :=
    natOfBE_bytesBE_32 t.val (lt_trans t.isLt (by decide))
  rw [decodeScalar_eq_offsetOfBase (bytesBE_size t.val 32)]
  unfold offsetOfBase
  simp only [hnat]
  exact dite_eq_left ⟨ht, t.isLt⟩

/-- A key-generation error (§2.7). -/
inductive KeygenError where
  /-- The seed is not exactly 128 bytes. -/
  | seedLength
  /-- `spending_seed` equals `viewing_ec_seed`, `d` or `z`. -/
  | equalComponent
  /-- `spending_seed` is not a scalar in `[1, n − 1]`. -/
  | spendingScalar
  /-- `viewing_ec_seed` is not a scalar in `[1, n − 1]`. -/
  | viewingScalar
  deriving DecidableEq, Repr

/-- The seed envelope's parts: the two secp256k1 secrets and the ML-KEM seeds `d`, `z`. -/
structure Scheme3Seeds where
  /-- The spending secret. -/
  spendingSk : Scalar
  /-- The ECDH viewing secret. -/
  viewingSk : Scalar
  /-- The ML-KEM key-generation seed `d`. -/
  d : MLKEM.Seed32
  /-- The ML-KEM implicit-rejection seed `z`. -/
  z : MLKEM.Seed32

theorem extract_size_of_size {b : ByteArray} (hb : b.size = 128) {i : Nat} (hi : i + 32 ≤ 128) :
    (b.extract i (i + 32)).data.size = 32 := by
  rw [ByteArray.data_extract, Array.size_extract, ByteArray.size_data, hb]
  omega

/-- **The seed envelope (§2.1).** `seed = spending_seed ‖ viewing_ec_seed ‖ d ‖ z`, 32 bytes
each. Rejects any length other than 128 (no padding or truncation), then a `spending_seed`
equal to any other component, then either secret outside `[1, n − 1]`. -/
def seedSplit (seed : ByteArray) : Except KeygenError Scheme3Seeds :=
  if hs : seed.size = 128 then
    if seed.extract 0 32 = seed.extract 32 64 ∨ seed.extract 0 32 = seed.extract 64 96 ∨
        seed.extract 0 32 = seed.extract 96 128 then
      .error .equalComponent
    else
      match offsetOfBase (seed.extract 0 32), offsetOfBase (seed.extract 32 64) with
      | none, _ => .error .spendingScalar
      | some _, none => .error .viewingScalar
      | some s, some v =>
        .ok ⟨s, v, ⟨(seed.extract 64 96).data, extract_size_of_size hs (i := 64) (by omega)⟩,
          ⟨(seed.extract 96 128).data, extract_size_of_size hs (i := 96) (by omega)⟩⟩
  else .error .seedLength

/-- Whether key generation accepts the seed. -/
def seedSplitOk (seed : ByteArray) : Bool := (seedSplit seed).toOption.isSome

/-- Accepted seeds have 128 bytes and secrets in `[1, n − 1]`. -/
theorem seedSplit_eq_ok {seed : ByteArray} {s : Scheme3Seeds} (h : seedSplit seed = .ok s) :
    seed.size = 128 ∧ 0 < s.spendingSk.val ∧ 0 < s.viewingSk.val := by
  unfold seedSplit at h
  split_ifs at h with hs heq
  refine ⟨hs, ?_⟩
  cases h1 : offsetOfBase (seed.extract 0 32) with
  | none =>
    rw [h1] at h
    cases h
  | some s' =>
    cases h2 : offsetOfBase (seed.extract 32 64) with
    | none =>
      rw [h1, h2] at h
      cases h
    | some v' =>
      rw [h1, h2] at h
      cases h
      exact ⟨offsetOfBase_pos h1, offsetOfBase_pos h2⟩

/-! ## The announcement (§2.3) -/

/-- `ephemeralPubKey = epk ‖ ct`: 33 + 1568 bytes. -/
def encodeEphemeralPubKey (c : Scheme3Ciphertext Secp256k1Point Ct1024) : ByteArray :=
  compressBytes c.ephemeralPub ++ ctBytes c.kemCiphertext

/-- The fields of an ERC-5564 announcement that scheme 3 reads. -/
structure WireAnnouncement where
  /-- The announcement's explicit scheme identifier. -/
  schemeId : Nat
  /-- The announced stealth address. -/
  stealthAddress : ByteArray
  /-- `epk ‖ ct`. -/
  ephemeralPubKey : ByteArray
  /-- `metadata[0]` is the view tag; later bytes are not scheme 3's. -/
  metadata : ByteArray

/-- The scheme-3 wire form of a typed announcement: schemeId 3, the view tag as the whole
metadata. -/
def encodeAnnouncement (a : Erc8441Announcement) : WireAnnouncement :=
  ⟨3, a.2.2, encodeEphemeralPubKey a.1, a.2.1⟩

/-- The length-checked announcement decoder: schemeId 3, a 1601-byte `ephemeralPubKey` whose
first 33 bytes are a point, nonempty metadata (view tag `metadata[0]`), a 20-byte address. -/
def decodeAnnouncement (w : WireAnnouncement) : Option Erc8441Announcement :=
  if w.schemeId = 3 ∧ w.ephemeralPubKey.size = 1601 ∧ 1 ≤ w.metadata.size ∧
      w.stealthAddress.size = 20 then
    (decodePoint (w.ephemeralPubKey.extract 0 33)).map fun P =>
      (⟨P, ctOfBytes (w.ephemeralPubKey.extract 33 1601)⟩, (w.metadata.extract 0 1, w.stealthAddress))
  else none

/-- For a size-correct ciphertext, `encodeEphemeralPubKey c` has 1601 bytes. -/
theorem encodeEphemeralPubKey_size {c : Scheme3Ciphertext Secp256k1Point Ct1024}
    (hc : c.kemCiphertext ∈ mlkem1024WellFormedCt) : (encodeEphemeralPubKey c).size = 1601 := by
  rw [encodeEphemeralPubKey, ByteArray.size_append, compressBytes_size, ctBytes_size hc]

/-- For a size-correct ciphertext, bytes `[0, 33)` of `encodeEphemeralPubKey c` are
`compressBytes c.ephemeralPub` and bytes `[33, 1601)` are `ctBytes c.kemCiphertext`. -/
theorem extract_ephemeralPubKey {c : Scheme3Ciphertext Secp256k1Point Ct1024}
    (hc : c.kemCiphertext ∈ mlkem1024WellFormedCt) :
    (encodeEphemeralPubKey c).extract 0 33 = compressBytes c.ephemeralPub ∧
      (encodeEphemeralPubKey c).extract 33 1601 = ctBytes c.kemCiphertext :=
  extract_append_parts (compressBytes_size _).symm
    (by rw [compressBytes_size, ctBytes_size hc])

/-- **Announcement round trip** for an affine `epk`, a size-correct ciphertext, a one-byte view
tag and a 20-byte address. -/
theorem decodeAnnouncement_encodeAnnouncement (hp : Nat.Prime Secp256k1.p)
    {a : Erc8441Announcement} (hP : a.1.ephemeralPub ≠ .zero)
    (hc : a.1.kemCiphertext ∈ mlkem1024WellFormedCt) (htag : a.2.1.size = 1)
    (haddr : a.2.2.size = 20) :
    decodeAnnouncement (encodeAnnouncement a) = some a := by
  obtain ⟨h1, h2⟩ := extract_ephemeralPubKey hc
  unfold decodeAnnouncement encodeAnnouncement
  dsimp only
  rw [ite_eq_left ⟨rfl, encodeEphemeralPubKey_size hc, htag ▸ Nat.le_refl 1, haddr⟩, h1, h2,
    (decodePoint_eq_some_iff hp).mpr ⟨hP, rfl⟩, Option.map_some, ctOfBytes_ctBytes hc,
    extract_zero_of_size htag]

/-! ## The scanner (§2.5, §2.7) -/

/-- What one scan of one announcement concludes, by the stage that decided it. -/
inductive ScanOutcome where
  /-- The schemeId is not 3: not this scheme's announcement; nothing was parsed. -/
  | notScheme3
  /-- Entry checks failed: lengths, or `epk` is not a point. -/
  | skipEntry
  /-- The view tag does not match. -/
  | skipTag
  /-- The offset digest is `0` or `≥ n`. -/
  | skipOffset
  /-- The stealth point is the identity, or its address is not the announced one. -/
  | skipAddress
  /-- The announcement is ours. -/
  | matched
  deriving DecidableEq, Repr

/-- `xCoordBytes` on coordinates: the identity gives 32 zero bytes. -/
def xCoordBytesC : XY → ByteArray
  | none => vecToByteArray (Vector.replicate 32 (0 : UInt8))
  | some (x, _) => fpBytes x

/-- `ethAddress` on coordinates. -/
def ethAddressC : XY → ByteArray
  | none => ByteArray.mk (Array.replicate 20 0)
  | some (x, y) => (Crypto.Keccak.keccak256 (fpBytes x ++ fpBytes y)).extract 12 32

/-- The compressed encoding on coordinates. -/
def compressBytesC : XY → ByteArray
  | none => ByteArray.mk (Array.replicate 33 0)
  | some (x, y) => ByteArray.mk (#[tagByte y] ++ (fpBytes x).data)

theorem xCoordBytesC_toXY (P : Secp256k1Point) :
    xCoordBytesC (toXY P) = vecToByteArray (xCoordBytes P) := by
  cases P <;> rfl

theorem ethAddressC_toXY (P : Secp256k1Point) : ethAddressC (toXY P) = ethAddress P := by
  cases P <;> rfl

theorem compressBytesC_toXY (P : Secp256k1Point) : compressBytesC (toXY P) = compressBytes P := by
  cases P <;> rfl

/-- The hybrid shared secret the scanner derives (§2.5): ECDH of the viewing secret with `epk`
(its `x` coordinate), the ML-KEM secret `decapsPq dk ct`, and the combiner over the raw `epk`
and `ct` bytes and the recipient's own registered `viewing_pk_ec` and `ek`.

`viewingSk = 0` is accepted: the ECDH point is then the identity and `ss_ec` is the 32 zero
bytes of `xCoordBytesC`, where the reference implementation raises an error. `seedSplit` never
returns a zero viewing secret (`seedSplit_eq_ok`). -/
def scanSecret {DK : Type} (decapsPq : DK → Ct1024 → MLKEM.SharedSecret)
    (viewingSk : ZMod Secp256k1.n) (dk : DK) (metaAddr : Erc8441MetaAddress) (E : Secp256k1Point)
    (epkRaw ctRaw : ByteArray) : ByteArray :=
  hybridCombine erc8441Ds (xCoordBytesC (mulC viewingSk.val (toXY E)))
    (vecToByteArray (decapsPq dk (ctOfBytes ctRaw))) epkRaw ctRaw (compressBytes metaAddr.viewingPub)
    (ekBytes metaAddr.encapsulationKey)

/-- The stages after the entry checks: view tag, range-checked offset, stealth point and
address. -/
def scanFromSecret (metaAddr : Erc8441MetaAddress) (stealthAddress tag ss : ByteArray) :
    ScanOutcome :=
  if viewTag ss = tag then
    match offsetScalar ss with
    | none => .skipOffset
    | some t =>
      match addC (toXY metaAddr.spendingPub) (mulC t.val (toXY generator)) with
      | none => .skipAddress
      | some Q => if ethAddressC (some Q) = stealthAddress then .matched else .skipAddress
  else .skipTag

/-- **The ERC-8441 scheme-3 scanner on bytes.** In order: dispatch on the announcement's
schemeId before parsing (anything but 3 is `notScheme3`; the KEM is never inferred from a
length); entry checks (a 1601-byte `ephemeralPubKey`, nonempty metadata, a 20-byte address,
`epk` a valid point); then `scanSecret` and `scanFromSecret`. Every failure after dispatch is a
skip, never an error, and the skips are distinct per stage, not per cause: `skipEntry` covers
every entry check, `skipAddress` both an identity stealth point and an address mismatch. A zero
`viewingSk` is not rejected (see `scanSecret`). -/
def scanBytes {DK : Type} (decapsPq : DK → Ct1024 → MLKEM.SharedSecret)
    (viewingSk : ZMod Secp256k1.n) (dk : DK) (metaAddr : Erc8441MetaAddress) (schemeId : Nat)
    (stealthAddress ephemeralPubKey metadata : ByteArray) : ScanOutcome :=
  if schemeId = 3 then
    if ephemeralPubKey.size = 1601 ∧ 1 ≤ metadata.size ∧ stealthAddress.size = 20 then
      match decodePoint (ephemeralPubKey.extract 0 33) with
      | none => .skipEntry
      | some E =>
        scanFromSecret metaAddr stealthAddress (metadata.extract 0 1)
          (scanSecret decapsPq viewingSk dk metaAddr E (ephemeralPubKey.extract 0 33)
            (ephemeralPubKey.extract 33 1601))
    else .skipEntry
  else .notScheme3

variable {DK : Type} (decapsPq : DK → Ct1024 → MLKEM.SharedSecret) (viewingSk : ZMod Secp256k1.n)
  (dk : DK) (metaAddr : Erc8441MetaAddress)

/-- **Dispatch before parsing.** Any schemeId other than 3 is rejected whatever the bytes. -/
theorem scanBytes_of_schemeId_ne {schemeId : Nat} (h : schemeId ≠ 3)
    (stealthAddress ephemeralPubKey metadata : ByteArray) :
    scanBytes decapsPq viewingSk dk metaAddr schemeId stealthAddress ephemeralPubKey metadata =
      .notScheme3 := by
  unfold scanBytes
  rw [ite_eq_right h]

/-- The scheme-3 entry checks, which decide `skipEntry`. -/
def entryOk (stealthAddress ephemeralPubKey metadata : ByteArray) : Bool :=
  decide (ephemeralPubKey.size = 1601 ∧ 1 ≤ metadata.size ∧ stealthAddress.size = 20) &&
    (decodePoint (ephemeralPubKey.extract 0 33)).isSome

/-- The stages after the entry checks never report `skipEntry`. -/
theorem scanFromSecret_ne_skipEntry (stealthAddress tag ss : ByteArray) :
    scanFromSecret metaAddr stealthAddress tag ss ≠ .skipEntry := by
  unfold scanFromSecret
  split_ifs
  · split
    · exact nofun
    · split
      · exact nofun
      · split_ifs <;> exact nofun
  · exact nofun

/-- At schemeId 3 the scanner skips at entry exactly when the entry checks fail. -/
theorem scanBytes_eq_skipEntry_iff (stealthAddress ephemeralPubKey metadata : ByteArray) :
    scanBytes decapsPq viewingSk dk metaAddr 3 stealthAddress ephemeralPubKey metadata =
        .skipEntry ↔
      entryOk stealthAddress ephemeralPubKey metadata = false := by
  unfold scanBytes entryOk
  rw [ite_eq_left rfl]
  by_cases h1 : ephemeralPubKey.size = 1601 ∧ 1 ≤ metadata.size ∧ stealthAddress.size = 20
  · rw [ite_eq_left h1, decide_eq_true h1, Bool.true_and]
    cases hd : decodePoint (ephemeralPubKey.extract 0 33) with
    | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | some E =>
      rw [Option.isSome_some]
      exact ⟨fun h => absurd h (scanFromSecret_ne_skipEntry metaAddr _ _ _), nofun⟩
  · rw [ite_eq_right h1, decide_eq_false h1, Bool.false_and]
    exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- **Only `metadata[0]` is read.** Two nonempty metadata fields with the same first byte give
the same outcome (ERC §2.3: later bytes are ignored). -/
theorem scanBytes_metadata_congr (schemeId : Nat) (stealthAddress ephemeralPubKey : ByteArray)
    {m₁ m₂ : ByteArray} (h₁ : 1 ≤ m₁.size) (h₂ : 1 ≤ m₂.size) (h : m₁.extract 0 1 = m₂.extract 0 1) :
    scanBytes decapsPq viewingSk dk metaAddr schemeId stealthAddress ephemeralPubKey m₁ =
      scanBytes decapsPq viewingSk dk metaAddr schemeId stealthAddress ephemeralPubKey m₂ := by
  unfold scanBytes
  simp only [h₁, h₂, h, true_and]

end PqStealth.Erc8441
