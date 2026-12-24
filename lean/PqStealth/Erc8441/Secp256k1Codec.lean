import Mathlib.FieldTheory.Finite.Basic
import PqStealth.Erc8441.Secp256k1KEM

/-!
# secp256k1 point codec and Ethereum address (ERC-8441 §1, §2.2, §2.4)

Byte encodings of field elements, the Ethereum address of a point (`ethAddress`), a
kernel-evaluable modular exponentiation (`powMod`), and the SEC1 compressed point encoding
(`compressPoint`) with its decoder (`decompressPoint`). Under `Nat.Prime p` the encoding is
injective and the decoder accepts exactly the canonical encodings of affine points
(`decompressPoint_eq_some_iff`). The identity, which has no SEC1 encoding, maps to zero bytes in
both `ethAddress` and `compressPoint`.

## Main definitions

* `PqStealth.Erc8441.ethAddress`: the Ethereum address of a point (ERC-8441 §2.4):
  `keccak256(uncompressed(P)[1..65])[12..32]`.
* `PqStealth.Erc8441.powMod`: square-and-multiply modular exponentiation, evaluable by the kernel
  for exponents `< 2^256`.
* `PqStealth.Erc8441.compressPoint`: the compressed encoding as a fixed-width vector.
* `PqStealth.Erc8441.tagByte`: the SEC1 tag byte: `0x02` for even `y`, `0x03` for odd `y`.
* `PqStealth.Erc8441.compressBytes`: the 33-byte compressed encoding.
* `PqStealth.Erc8441.decompressPoint`: the decoder (ERC-8441 §2.2), which accepts exactly the
  canonical 33-byte compressed encodings of affine curve points.

## Main statements

* `PqStealth.Erc8441.compressPoint_injective`: under `Nat.Prime p`, the compressed encoding is
  injective on all points, the identity included.
* `PqStealth.Erc8441.decompressPoint_eq_some_iff`: under `Nat.Prime p`, the decoder accepts
  exactly the canonical encodings of affine points.
* `PqStealth.Erc8441.ethAddress_size`: `ethAddress P` has 20 bytes for every point `P`.
* `PqStealth.Erc8441.bytesBE_size`: big-endian rendering of a natural number into `w` bytes has
  `w` bytes.
* `PqStealth.Erc8441.keccak256_length`: `keccak256` has a 32-byte digest.
* `PqStealth.Erc8441.tagByte_toNat`: the tag byte of `y` has value `2 + y.val % 2`.
* `PqStealth.Erc8441.compressBytes_size`: `compressBytes P` has 33 bytes for every point `P`.
* `PqStealth.Erc8441.eq_of_sq_eq_of_val_mod_two`: under `Nat.Prime p`, elements of `Fp` with
  equal squares and equal parity of `val` are equal.

## References

* [SEC1]: the compressed point encoding and its tag byte.
-/

open PqStealth.Erc8441 PqStealth.Crypto.Keccak

namespace PqStealth.Erc8441

instance : NeZero Secp256k1.p := ⟨by decide⟩

/-- Big-endian rendering of a natural number into `w` bytes has `w` bytes. -/
theorem bytesBE_size (x w : Nat) : (bytesBE x w).size = w := by
  rw [bytesBE_eq_bytesBE_F]
  induction w generalizing x with
  | zero => rfl
  | succ w ih => rw [bytesBE_F_succ', ByteArray.size_push, ih]

/-- The 32-byte big-endian encoding of a field element. -/
def fpBytes (x : Fp) : ByteArray := bytesBE x.val 32

theorem fpBytes_size (x : Fp) : (fpBytes x).size = 32 := bytesBE_size _ _

theorem natOfBE_fpBytes (x : Fp) : natOfBE (fpBytes x) = x.val := by
  have h : x.val < 2 ^ 256 :=
    lt_trans (ZMod.val_lt x) (by decide : Secp256k1.p < 2 ^ 256)
  exact natOfBE_bytesBE_32 _ h

theorem fpBytes_injective : Function.Injective fpBytes := by
  intro x y h
  have := congrArg natOfBE h
  rw [natOfBE_fpBytes, natOfBE_fpBytes] at this
  exact ZMod.val_injective _ this

/-- `keccak256` has a 32-byte digest. -/
theorem keccak256_length (b : ByteArray) : (keccak256 b).size = 32 := by
  show (squeeze (absorb b 136 0x01) 32).size = 32
  rw [squeeze_eq_pushLoop]
  exact pushLoop_size
    (fun i => (((absorb b 136 0x01)[i / 8]! >>> ((i % 8) * 8).toUInt64) &&& 0xFF).toUInt8) 32

/-- The Ethereum address of a point (ERC-8441 §2.4):
`keccak256(uncompressed(P)[1..65])[12..32]`: the last 20 bytes of the hash of `x ‖ y`.
The identity has no encoding; it maps to 20 zero bytes, which the ERC never uses. -/
def ethAddress : Secp256k1Point → ByteArray
  | .zero => ByteArray.mk (Array.replicate 20 0)
  | .some x y _ => (keccak256 (fpBytes x ++ fpBytes y)).extract 12 32

/-- `ethAddress P` has 20 bytes for every point `P`. -/
theorem ethAddress_size (P : Secp256k1Point) : (ethAddress P).size = 20 := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [ethAddress, ByteArray.size_extract, keccak256_length]
    rfl

/-! ## Kernel-evaluable modular exponentiation -/

/-- Right-to-left square-and-multiply with a fuel bound. -/
def powModAux (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else powModAux m fuel (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

theorem powModAux_cast (m : Nat) : ∀ (fuel b e acc : Nat), e < 2 ^ fuel →
    ((powModAux m fuel b e acc : Nat) : ZMod m) = (acc : ZMod m) * (b : ZMod m) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have he0 : e = 0 := by omega
    subst he0
    simp only [powModAux, pow_zero, mul_one]
  | succ fuel ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0
      simp only [powModAux, ite_true, pow_zero, mul_one]
    · have he2 : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      simp only [powModAux, h0, ite_false]
      rw [ih _ _ _ he2, ZMod.natCast_mod, Nat.cast_mul]
      have hdecomp : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ite_true, ZMod.natCast_mod, Nat.cast_mul]
        conv_rhs => rw [hdecomp, hodd]
        rw [pow_add, pow_mul]
        ring
      · have hev : e % 2 = 0 := by omega
        simp only [hodd, ite_false]
        conv_rhs => rw [hdecomp, hev]
        rw [pow_add, pow_mul]
        ring

/-- Square-and-multiply modular exponentiation, evaluable by the kernel for exponents `< 2^256`. -/
def powMod (a e m : Nat) : Nat := powModAux m 256 (a % m) e (1 % m)

theorem powMod_cast (a e m : Nat) (he : e < 2 ^ 256) :
    ((powMod a e m : Nat) : ZMod m) = (a : ZMod m) ^ e := by
  unfold powMod
  rw [powModAux_cast m 256 _ _ _ he, ZMod.natCast_mod, ZMod.natCast_mod]
  simp only [Nat.cast_one, one_mul]

/-! ## Curve membership -/

theorem curve_equation_iff (x y : Fp) : secp256k1Curve.Equation x y ↔ y ^ 2 = x ^ 3 + 7 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [secp256k1Curve, zero_mul, add_zero]

theorem curve_Δ_ne_zero : secp256k1Curve.Δ ≠ 0 := by
  unfold WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
    WeierstrassCurve.b₈ secp256k1Curve
  decide +kernel

/-- Every solution of `y² = x³ + 7` is a nonsingular point of secp256k1. -/
theorem curve_nonsingular {x y : Fp} (h : y ^ 2 = x ^ 3 + 7) :
    secp256k1Curve.Nonsingular x y :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero curve_Δ_ne_zero).mp
    ((curve_equation_iff x y).mpr h)

/-- The affine point with the given coordinates. -/
def curvePoint (x y : Fp) (h : y ^ 2 = x ^ 3 + 7) : Secp256k1Point :=
  .some x y (curve_nonsingular h)

theorem sq_eq_of_point {x y : Fp} (h : secp256k1Curve.Nonsingular x y) : y ^ 2 = x ^ 3 + 7 :=
  (curve_equation_iff x y).mp h.1

/-! ## Compressed encoding -/

/-- The SEC1 tag byte: `0x02` for even `y`, `0x03` for odd `y`. -/
def tagByte (y : Fp) : UInt8 := 2 + UInt8.ofNat (y.val % 2)

/-- The tag byte of `y` has value `2 + y.val % 2`. -/
theorem tagByte_toNat (y : Fp) : (tagByte y).toNat = 2 + y.val % 2 := by
  have h : y.val % 2 < 2 := Nat.mod_lt _ (by decide)
  have h2 : (2 : UInt8).toNat = 2 := rfl
  have hc : (UInt8.ofNat (y.val % 2)).toNat = y.val % 2 := by
    rw [UInt8.toNat_ofNat']
    omega
  unfold tagByte
  rw [UInt8.toNat_add, h2, hc]
  omega

/-- The 33-byte compressed encoding. The identity has no SEC1 point encoding; it maps to 33 zero
bytes, whose tag `0x00` lies outside `{0x02, 0x03}`. -/
def compressBytes : Secp256k1Point → ByteArray
  | .zero => ByteArray.mk (Array.replicate 33 0)
  | .some x y _ => ByteArray.mk (#[tagByte y] ++ (fpBytes x).data)

/-- `compressBytes P` has 33 bytes for every point `P`. -/
theorem compressBytes_size (P : Secp256k1Point) : (compressBytes P).size = 33 := by
  cases P with
  | zero => rfl
  | some x y h =>
    have h32 : (fpBytes x).data.size = 32 := fpBytes_size x
    show (#[tagByte y] ++ (fpBytes x).data).size = 33
    rw [Array.size_append, h32]
    rfl

/-- The compressed encoding as a fixed-width vector. -/
def compressPoint (P : Secp256k1Point) : Vector UInt8 33 :=
  ⟨(compressBytes P).data, compressBytes_size P⟩

/-- Under `Nat.Prime p`, elements of `Fp` with equal squares and equal parity of `val` are
equal. -/
theorem eq_of_sq_eq_of_val_mod_two (hp : Nat.Prime Secp256k1.p) {y y' : Fp}
    (hs : y' ^ 2 = y ^ 2) (hpar : y'.val % 2 = y.val % 2) : y' = y := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨hp⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact h
  · by_cases hy : y = 0
    · subst hy
      simpa only [neg_zero] using h
    · exfalso
      have hv : y'.val = Secp256k1.p - y.val := by
        rw [h]
        have : NeZero y := ⟨hy⟩
        exact ZMod.val_neg_of_ne_zero y
      have hlt : y.val < Secp256k1.p := ZMod.val_lt y
      have hodd : Secp256k1.p % 2 = 1 := by decide
      omega

theorem compressBytes_injective (hp : Nat.Prime Secp256k1.p) :
    Function.Injective compressBytes := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y hxy =>
      exfalso
      have h0 := congrArg (fun b : ByteArray => b.data.toList) h
      simp only [compressBytes, Array.toList_append] at h0
      simp only [Array.toList_replicate] at h0
      have hc := List.cons.inj (by simpa only [List.cons.injEq, List.replicate, List.cons_append, List.nil_append] using h0)
      have ht := congrArg UInt8.toNat hc.1
      have h1 := tagByte_toNat y
      have h0n : (0 : UInt8).toNat = 0 := rfl
      omega
  | some x y hxy =>
    cases Q with
    | zero =>
      exfalso
      have h0 := congrArg (fun b : ByteArray => b.data.toList) h
      simp only [compressBytes, Array.toList_append] at h0
      simp only [Array.toList_replicate] at h0
      have hc := List.cons.inj (by simpa only [List.cons.injEq, List.replicate, List.cons_append, List.nil_append] using h0.symm)
      have ht := congrArg UInt8.toNat hc.1
      have h1 := tagByte_toNat y
      have h0n : (0 : UInt8).toNat = 0 := rfl
      omega
    | some x' y' hxy' =>
      have h0 := congrArg (fun b : ByteArray => b.data.toList) h
      simp only [compressBytes, Array.toList_append] at h0
      have hc := List.cons.inj h0
      have hx : fpBytes x = fpBytes x' := by
        apply ByteArray.ext
        exact Array.toList_inj.mp hc.2
      have hxe : x = x' := fpBytes_injective hx
      subst hxe
      have hpar : y'.val % 2 = y.val % 2 := by
        have ht := congrArg UInt8.toNat hc.1
        have h1 := tagByte_toNat y
        have h2 := tagByte_toNat y'
        omega
      have hs : y' ^ 2 = y ^ 2 := by
        rw [sq_eq_of_point hxy, sq_eq_of_point hxy']
      have hye : y' = y := eq_of_sq_eq_of_val_mod_two hp hs hpar
      subst hye
      rfl

/-- The compressed encoding is injective on all points, the identity included. -/
theorem compressPoint_injective (hp : Nat.Prime Secp256k1.p) :
    Function.Injective compressPoint := by
  intro P Q h
  apply compressBytes_injective hp
  exact congrArg (fun v : Vector UInt8 33 => ByteArray.mk v.toArray) h

/-! ## Decoding -/

/-- The parity bit of the tag byte of a compressed encoding. -/
def tagParity (b : Vector UInt8 33) : Nat := (b.toArray.getD 0 0).toNat % 2

/-- The `x` coordinate read from bytes `1..33`, reduced into the field. The decoder re-encodes
and compares, so a value `≥ p` is rejected. -/
def decodeX (b : Vector UInt8 33) : Fp :=
  ((natOfBE (ByteArray.mk (b.toArray.extract 1 33)) : Nat) : Fp)

/-- The candidate square root `r ^ ((p + 1) / 4)` (valid because `p ≡ 3 (mod 4)`). -/
def sqrtFp (r : Fp) : Fp :=
  ((powMod r.val ((Secp256k1.p + 1) / 4) Secp256k1.p : Nat) : Fp)

/-- Pick the root whose parity matches the tag. -/
def pickY (y0 : Fp) (par : Nat) : Fp := if y0.val % 2 = par then y0 else -y0

/-- **Decoder** (ERC-8441 §2.2). Accepts exactly the canonical 33-byte compressed encodings of
affine curve points: it reads `x`, takes the square root of `x³ + 7` with the tag's parity,
requires the result to lie on the curve, and requires re-encoding it to give back the input. That
last check rejects tags outside `{0x02, 0x03}`, `x ≥ p`, and the parity of a zero `y` mismatching
the tag. -/
def decompressPoint (b : Vector UInt8 33) : Option Secp256k1Point :=
  let x := decodeX b
  let y := pickY (sqrtFp (x ^ 3 + 7)) (tagParity b)
  if h : y ^ 2 = x ^ 3 + 7 then
    if compressPoint (curvePoint x y h) = b then some (curvePoint x y h) else none
  else none

/-- Whatever the decoder accepts is a non-identity point whose compressed encoding is the input. -/
theorem decompressPoint_sound {b : Vector UInt8 33} {P : Secp256k1Point}
    (h : decompressPoint b = some P) : P ≠ .zero ∧ compressPoint P = b := by
  unfold decompressPoint at h
  dsimp only at h
  split_ifs at h with h1 h2
  · cases h
    exact ⟨(fun h0 => nomatch h0), h2⟩

theorem tagParity_compressPoint {x y : Fp} (h : secp256k1Curve.Nonsingular x y) :
    tagParity (compressPoint (.some x y h)) = y.val % 2 := by
  have h1 := tagByte_toNat y
  have : (compressPoint (.some x y h)).toArray.getD 0 0 = tagByte y := by
    simp only [compressPoint, compressBytes, Array.getD_eq_getD_getElem?, Array.size_append,
      List.size_toArray, List.length_cons, List.length_nil, zero_add, ByteArray.size_data,
      add_pos_iff, Order.lt_one_iff, true_or, getElem?_pos, Array.getElem_append_left,
      List.getElem_toArray, List.getElem_cons_zero, Option.getD_some]
  unfold tagParity
  rw [this, h1]
  omega

theorem decodeX_compressPoint {x y : Fp} (h : secp256k1Curve.Nonsingular x y) :
    decodeX (compressPoint (.some x y h)) = x := by
  have h32 : (fpBytes x).data.size = 32 := fpBytes_size x
  have hext : (compressPoint (.some x y h)).toArray.extract 1 33 = (fpBytes x).data := by
    simp only [compressPoint, compressBytes]
    apply Array.ext
    · simp only [Array.extract_append, List.size_toArray, List.length_cons, List.length_nil,
        zero_add, Nat.one_lt_ofNat, Array.extract_of_size_lt, Array.extract_empty_of_start_eq_stop,
        tsub_self, Nat.add_one_sub_one, Array.take_eq_extract, Array.empty_append,
        Array.size_extract, h32, min_self, tsub_zero]
    · intro i h1 h2
      simp only [h32, Array.extract_append, List.size_toArray, List.length_cons, List.length_nil,
        zero_add, Nat.one_lt_ofNat, Array.extract_of_size_lt, Array.extract_empty_of_start_eq_stop,
        tsub_self, Nat.add_one_sub_one, Array.take_eq_extract, Array.empty_append,
        Array.getElem_extract] at *
  unfold decodeX
  rw [hext]
  show ((natOfBE (fpBytes x) : Nat) : Fp) = x
  rw [natOfBE_fpBytes, ZMod.natCast_zmod_val]

theorem sqrtFp_sq (hp : Nat.Prime Secp256k1.p) (y : Fp) : (sqrtFp (y ^ 2)) ^ 2 = y ^ 2 := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨hp⟩
  have he : (Secp256k1.p + 1) / 4 < 2 ^ 256 := by decide
  have h4 : 4 * ((Secp256k1.p + 1) / 4) = Secp256k1.p + 1 := by decide
  have h : sqrtFp (y ^ 2) = (y ^ 2) ^ ((Secp256k1.p + 1) / 4) := by
    unfold sqrtFp
    rw [powMod_cast _ _ _ he, ZMod.natCast_zmod_val]
  rw [h, ← pow_mul, ← pow_mul]
  have : 2 * ((Secp256k1.p + 1) / 4 * 2) = Secp256k1.p + 1 := by omega
  rw [this, pow_succ, ZMod.pow_card]
  ring

theorem pickY_val_mod_two (hp : Nat.Prime Secp256k1.p) {y0 y : Fp} (hs : y0 ^ 2 = y ^ 2) :
    (pickY y0 (y.val % 2)).val % 2 = y.val % 2 := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨hp⟩
  unfold pickY
  split_ifs with h
  · exact h
  · by_cases h0 : y0 = 0
    · exfalso
      subst h0
      have hy : y = 0 := by
        have : y ^ 2 = 0 := by rw [← hs]; ring
        exact pow_eq_zero_iff (by decide) |>.mp this
      subst hy
      apply h
      simp only [ZMod.val_zero, Nat.zero_mod]
    · have hn : NeZero y0 := ⟨h0⟩
      have hv : (-y0).val = Secp256k1.p - y0.val := ZMod.val_neg_of_ne_zero y0
      have hlt : y0.val < Secp256k1.p := ZMod.val_lt y0
      have hodd : Secp256k1.p % 2 = 1 := by decide
      have hy2 : y.val % 2 < 2 := Nat.mod_lt _ (by decide)
      omega

theorem pickY_eq (hp : Nat.Prime Secp256k1.p) {y0 y : Fp} (hs : y0 ^ 2 = y ^ 2) :
    pickY y0 (y.val % 2) = y := by
  apply eq_of_sq_eq_of_val_mod_two hp
  · unfold pickY
    split_ifs
    · exact hs
    · rw [neg_sq]; exact hs
  · exact pickY_val_mod_two hp hs

/-- **Round trip.** The decoder inverts the encoder on every affine point. -/
theorem decompressPoint_compressPoint (hp : Nat.Prime Secp256k1.p) {x y : Fp}
    (h : secp256k1Curve.Nonsingular x y) :
    decompressPoint (compressPoint (.some x y h)) = some (.some x y h) := by
  have hsq : y ^ 2 = x ^ 3 + 7 := sq_eq_of_point h
  have hx := decodeX_compressPoint h
  have ht := tagParity_compressPoint h
  unfold decompressPoint
  dsimp only
  rw [hx, ht]
  have hr : sqrtFp (x ^ 3 + 7) ^ 2 = y ^ 2 := by
    rw [← hsq]
    exact sqrtFp_sq hp y
  have hy : pickY (sqrtFp (x ^ 3 + 7)) (y.val % 2) = y := pickY_eq hp (by rw [hr])
  rw [hy]
  split_ifs with h1 h2 <;> first | rfl | exact absurd rfl ‹_›

/-- **The decoder accepts exactly the canonical encodings of affine points.** -/
theorem decompressPoint_eq_some_iff (hp : Nat.Prime Secp256k1.p) {b : Vector UInt8 33}
    {P : Secp256k1Point} :
    decompressPoint b = some P ↔ P ≠ .zero ∧ compressPoint P = b := by
  constructor
  · exact decompressPoint_sound
  · rintro ⟨hz, rfl⟩
    cases P with
    | zero => exact absurd rfl hz
    | some x y h => exact decompressPoint_compressPoint hp h

end PqStealth.Erc8441
