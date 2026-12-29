import Batteries.Tactic.OpenPrivate
import PqStealth.Erc8441.ErcModelMetaAddress

/-!
# The encapsulation-key check of the ERC-8441 Lean package agrees with `ekCheck`

FIPS 203 §7.2 rejects an encapsulation key whose encoded vector has a coefficient that is not below
`q = 3329`. The two models of ERC-8441 state the check in different ways:

* `ERC8441.ek_check`, in the Lean package in the assets of the ERC, reads the 12-bit coefficients
  and compares each with `q`;
* `ekCheck`, in the byte layer of this repository, is VCVio's `encapsulationKeyCheck`: it decodes
  the vector modulo `q`, encodes it again and compares the bytes, as FIPS 203 does.

This module proves that the two agree on every byte string. No statement here is a security
statement.

## Main definitions

* `PqStealth.Erc8441.ErcModel.CoeffsBelow`: the two coefficients in three bytes are below `q`.

## Main statements

* `PqStealth.Erc8441.ErcModel.ek_check_bytes`: the two checks agree on every byte string.
* `PqStealth.Erc8441.ErcModel.reencode_eq_iff`: decoding modulo `q` and encoding again gives the
  same bytes exactly when every coefficient is below `q`.
* `PqStealth.Erc8441.ErcModel.ek_check_of_decodeMetaAddress`: they agree on the key of a decoded
  meta-address.

## Implementation notes

VCVio states what `byteEncode12Vec` and `byteDecode12Vec` do to single bytes in private
declarations. `open private` names them, so a VCVio pin bump that renames one fails here by name.

## References

* [FIPS203]: the modulus check on an encapsulation key, `ByteEncode` and `ByteDecode`.
-/

open MLKEM MLKEM.Concrete
open private getByteD getByteD_eq_getElem getByteD_byteEncode12Vec byteEncode12PolyByte
  byteDecode12VecPoly from LatticeCrypto.MLKEM.Concrete.Encoding

namespace PqStealth.Erc8441.ErcModel

/-! ## Coefficients in bytes -/

/-- Byte `i` of a string as a number, or `0` past its end. -/
def byteNat (b : ByteArray) (i : Nat) : Nat := ((bytes b).getD i 0).toNat

/-- The two 12-bit coefficients in bytes `3 * i` to `3 * i + 2` are below `q = 3329`. -/
def CoeffsBelow (b : ByteArray) (i : Nat) : Prop :=
  byteNat b (3 * i) + 256 * (byteNat b (3 * i + 1) % 16) < 3329 ∧
    byteNat b (3 * i + 1) / 16 + 16 * byteNat b (3 * i + 2) < 3329

/-- `ERC8441.coefficients_ok` compares the coefficients of every whole group of three bytes. -/
theorem coefficients_ok_iff (l : ERC8441.Bytes) :
    ERC8441.coefficients_ok l = true ↔ ∀ i, 3 * i + 2 < l.length →
      (l.getD (3 * i) 0).toNat + 256 * ((l.getD (3 * i + 1) 0).toNat % 16) < 3329 ∧
        (l.getD (3 * i + 1) 0).toNat / 16 + 16 * (l.getD (3 * i + 2) 0).toNat < 3329 := by
  induction l using ERC8441.coefficients_ok.induct with
  | case1 b₀ b₁ b₂ rest ih =>
    rw [ERC8441.coefficients_ok, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff,
      decide_eq_true_iff, ih]
    constructor
    · rintro ⟨h, hr⟩ i hi
      cases i with
      | zero => exact h
      | succ i => exact hr i (by simp only [List.length_cons] at hi; omega)
    · intro h
      refine ⟨h 0 (by simp only [List.length_cons]; omega), fun i hi => ?_⟩
      exact h (i + 1) (by simp only [List.length_cons]; omega)
  | case2 l h =>
    have hl : l.length < 3 := by
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
      · exact Nat.zero_lt_succ _
      · exact Nat.succ_lt_succ (Nat.zero_lt_succ _)
      · exact Nat.lt_succ_self _
      · exact absurd rfl (h a b c r)
    refine ⟨fun _ i hi => by omega, fun _ => ?_⟩
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · exact absurd rfl (h a b c r)

theorem toNat_getByteD (b : ByteArray) (i : Nat) : (getByteD b i).toNat = byteNat b i := by
  rw [byteNat, bytes, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  by_cases h : i < b.size
  · rw [getByteD_eq_getElem h, Array.getElem?_eq_getElem h, Option.getD_some]
    rfl
  · have h' : b.data[i]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt h)
    rw [h', getByteD, getElem?_neg b i h]

/-! ## Decoding and encoding again -/

/-- The bytes that `byteEncode12Vec` writes for one pair of coefficients. -/
theorem byteEncode12Vec_bytes {k : Nat} (v : TqVec k) {p j : Nat} (hp : p < k) (hj : j < 128) :
    byteNat (byteEncode12Vec v) (p * 384 + 3 * j) =
        ((v[p]).coeffs[2 * j]'(show 2 * j < 256 by omega)).val % 256 ∧
      byteNat (byteEncode12Vec v) (p * 384 + (3 * j + 1)) =
        (((v[p]).coeffs[2 * j]'(show 2 * j < 256 by omega)).val / 256 +
          16 * (((v[p]).coeffs[2 * j + 1]'(show 2 * j + 1 < 256 by omega)).val % 16)) % 256 ∧
      byteNat (byteEncode12Vec v) (p * 384 + (3 * j + 2)) =
        ((v[p]).coeffs[2 * j + 1]'(show 2 * j + 1 < 256 by omega)).val / 16 % 256 := by
  have d₀ : 3 * j / 3 = j := by omega
  have d₁ : (3 * j + 1) / 3 = j := by omega
  have d₂ : (3 * j + 2) / 3 = j := by omega
  have m₀ : 3 * j % 3 = 0 := by omega
  have m₁ : (3 * j + 1) % 3 = 1 := by omega
  have m₂ : (3 * j + 2) % 3 = 2 := by omega
  rw [← toNat_getByteD, ← toNat_getByteD, ← toNat_getByteD,
    getByteD_byteEncode12Vec v hp (show 3 * j < 384 by omega),
    getByteD_byteEncode12Vec v hp (show 3 * j + 1 < 384 by omega),
    getByteD_byteEncode12Vec v hp (show 3 * j + 2 < 384 by omega)]
  refine ⟨?_, ?_, ?_⟩
  · simp only [byteEncode12PolyByte, d₀, m₀]
    rfl
  · simp only [byteEncode12PolyByte, d₁, m₁]
    rfl
  · simp only [byteEncode12PolyByte, d₂, m₂]
    rfl

/-- The coefficients that `byteDecode12Vec` reads from three bytes. -/
theorem byteDecode12Vec_coeffs (k : Nat) (b : ByteArray) {p j : Nat} (hp : p < k) (hj : j < 128) :
    ((byteDecode12Vec k b)[p]).coeffs[2 * j]'(show 2 * j < 256 by omega) =
        ((byteNat b (p * 384 + 3 * j) + 256 * (byteNat b (p * 384 + (3 * j + 1)) % 16) : Nat) :
          Coeff) ∧
      ((byteDecode12Vec k b)[p]).coeffs[2 * j + 1]'(show 2 * j + 1 < 256 by omega) =
        ((byteNat b (p * 384 + (3 * j + 1)) / 16 + 16 * byteNat b (p * 384 + (3 * j + 2)) : Nat) :
          Coeff) := by
  have d₀ : 2 * j / 2 = j := by omega
  have d₁ : (2 * j + 1) / 2 = j := by omega
  have m₀ : 2 * j % 2 = 0 := by omega
  have m₁ : (2 * j + 1) % 2 ≠ 0 := by omega
  constructor
  · simp only [byteDecode12Vec, byteDecode12VecPoly, Vector.getElem_ofFn, toNat_getByteD]
    refine (Vector.getElem_ofFn (show 2 * j < 256 by omega)).trans ?_
    simp only [d₀, m₀, ite_true]
  · simp only [byteDecode12Vec, byteDecode12VecPoly, Vector.getElem_ofFn, toNat_getByteD]
    refine (Vector.getElem_ofFn (show 2 * j + 1 < 256 by omega)).trans ?_
    simp only [d₁, m₁, ite_false]

/-- Three bytes are the encoding of their own coefficients modulo `q` exactly when the
coefficients are below `q`. -/
theorem triple_iff {b₀ b₁ b₂ : Nat} (h₀ : b₀ < 256) (h₁ : b₁ < 256) (h₂ : b₂ < 256) :
    ((b₀ + 256 * (b₁ % 16)) % 3329 % 256 = b₀ ∧
      ((b₀ + 256 * (b₁ % 16)) % 3329 / 256 + 16 * ((b₁ / 16 + 16 * b₂) % 3329 % 16)) % 256 = b₁ ∧
      (b₁ / 16 + 16 * b₂) % 3329 / 16 % 256 = b₂) ↔
    (b₀ + 256 * (b₁ % 16) < 3329 ∧ b₁ / 16 + 16 * b₂ < 3329) := by
  constructor
  · intro h
    have ha := Nat.mod_lt (b₀ + 256 * (b₁ % 16)) (show 0 < 3329 by decide)
    have hc := Nat.mod_lt (b₁ / 16 + 16 * b₂) (show 0 < 3329 by decide)
    generalize (b₀ + 256 * (b₁ % 16)) % 3329 = a at h ha
    generalize (b₁ / 16 + 16 * b₂) % 3329 = c at h hc
    omega
  · rintro ⟨ha, hc⟩
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]
    omega

theorem byteNat_lt (b : ByteArray) (i : Nat) : byteNat b i < 256 := UInt8.toNat_lt _

theorem byteArray_ext {a b : ByteArray} (hs : a.size = b.size)
    (h : ∀ i, i < a.size → byteNat a i = byteNat b i) : a = b := by
  apply bytes_injective
  apply List.ext_getElem
  · rw [bytes_length, bytes_length, hs]
  · intro i h₁ h₂
    have := h i (by rwa [bytes_length] at h₁)
    rw [byteNat, byteNat, List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] at this
    exact UInt8.toNat_inj.mp this

/-- **The FIPS 203 modulus check in coefficients.** Decoding `k` encoded polynomials modulo `q` and
encoding them again gives the same bytes exactly when every 12-bit coefficient is below `q`. -/
theorem reencode_eq_iff {k : Nat} {b : ByteArray} (hb : b.size = 384 * k) :
    byteEncode12Vec (byteDecode12Vec k b) = b ↔ ∀ i, 3 * i + 2 < b.size → CoeffsBelow b i := by
  have hval : ∀ a : Nat, ((a : Nat) : Coeff).val = a % 3329 := fun a => ZMod.val_natCast _ a
  have key : ∀ p j, p < k → j < 128 →
      ((byteNat (byteEncode12Vec (byteDecode12Vec k b)) (p * 384 + 3 * j) =
          byteNat b (p * 384 + 3 * j) ∧
        byteNat (byteEncode12Vec (byteDecode12Vec k b)) (p * 384 + (3 * j + 1)) =
          byteNat b (p * 384 + (3 * j + 1)) ∧
        byteNat (byteEncode12Vec (byteDecode12Vec k b)) (p * 384 + (3 * j + 2)) =
          byteNat b (p * 384 + (3 * j + 2))) ↔ CoeffsBelow b (128 * p + j)) := by
    intro p j hp hj
    obtain ⟨e₀, e₁, e₂⟩ := byteEncode12Vec_bytes (byteDecode12Vec k b) hp hj
    obtain ⟨c₀, c₁⟩ := byteDecode12Vec_coeffs k b hp hj
    rw [e₀, e₁, e₂, c₀, c₁, hval, hval, triple_iff (byteNat_lt _ _) (byteNat_lt _ _)
      (byteNat_lt _ _), CoeffsBelow, show 3 * (128 * p + j) = p * 384 + 3 * j by omega,
      Nat.add_assoc, Nat.add_assoc]
  constructor
  · intro h i hi
    have := (key (i / 128) (i % 128) (by omega) (by omega)).1 (by rw [h]; exact ⟨rfl, rfl, rfl⟩)
    rwa [show 128 * (i / 128) + i % 128 = i by omega] at this
  · intro h
    have hs : (byteEncode12Vec (byteDecode12Vec k b)).size = b.size :=
      (byteEncode12Vec_size _).trans hb.symm
    refine byteArray_ext hs fun i hi => ?_
    rw [hs, hb] at hi
    obtain ⟨k₀, k₁, k₂⟩ := (key (i / 384) (i % 384 / 3) (by omega) (by omega)).2
      (h _ (by omega))
    have hr : i % 384 % 3 = 0 ∨ i % 384 % 3 = 1 ∨ i % 384 % 3 = 2 := by omega
    rcases hr with hr | hr | hr
    · rwa [show i / 384 * 384 + 3 * (i % 384 / 3) = i by omega] at k₀
    · rwa [show i / 384 * 384 + (3 * (i % 384 / 3) + 1) = i by omega] at k₁
    · rwa [show i / 384 * 384 + (3 * (i % 384 / 3) + 2) = i by omega] at k₂

/-! ## The two checks -/

/-- `ekCheck` decodes the encoded vector, encodes it again and compares. -/
theorem ekCheck_eq_true_iff (e : Ek1024) :
    ekCheck e = true ↔ byteEncode12Vec (byteDecode12Vec 4 (tHatBytes e)) = tHatBytes e := by
  unfold ekCheck encapsulationKeyCheck Encoding.publicKeyCanonical
  exact beq_iff_eq

/-- **The two checks of the encapsulation key agree**, on every key of 1568 bytes. -/
theorem ek_check_ekBytes {e : Ek1024} (he : e ∈ mlkem1024WellFormedEk) :
    ERC8441.ek_check (bytes (ekBytes e)) = ekCheck e := by
  have ht : (tHatBytes e).size = 1536 := he
  have hl : (bytes (ekBytes e)).length = ERC8441.ekLength :=
    (bytes_length _).trans (ekBytes_size he)
  have hslice : ERC8441.slice (bytes (ekBytes e)) 0 ERC8441.ekVectorLength =
      bytes (tHatBytes e) := by
    rw [ekBytes, bytes_append]
    exact ERC8441.slice_append_left _ _ ((bytes_length _).trans ht).symm
  rw [ERC8441.ek_check, hslice, decide_eq_true hl, Bool.true_and, Bool.eq_iff_iff,
    coefficients_ok_iff, ekCheck_eq_true_iff, reencode_eq_iff (k := 4) ht, bytes_length]
  simp only [CoeffsBelow, byteNat]

/-- **The two checks agree on every byte string.** `ekOfBytes?` accepts exactly the strings of
1568 bytes. -/
theorem ek_check_bytes (b : ByteArray) :
    ERC8441.ek_check (bytes b) = (ekOfBytes? b).any ekCheck := by
  cases h : ekOfBytes? b with
  | some e =>
    obtain ⟨he, hb⟩ := ekOfBytes?_sound h
    rw [← hb, ek_check_ekBytes he, Option.any_some]
  | none =>
    have hs : b.size ≠ 1568 := by
      intro hs
      have hrho : (b.extract 1536 1568).size = 32 := by
        rw [ByteArray.size_extract, hs]
        rfl
      unfold ekOfBytes? toVec? at h
      rw [ite_eq_left hs, dite_eq_left hrho] at h
      cases h
    have hl : (bytes b).length ≠ ERC8441.ekLength := by
      rw [bytes_length]
      exact hs
    rw [ERC8441.ek_check, decide_eq_false hl]
    rfl

/-- The checks agree on the key of a decoded meta-address. -/
theorem ek_check_of_decodeMetaAddress {b : ByteArray} {m : Erc8441MetaAddress}
    (h : decodeMetaAddress b = some m) :
    ERC8441.ek_check (metaAddress m).ek = ekCheck m.encapsulationKey :=
  ek_check_ekBytes (decodeMetaAddress_sound h).2.2.1

end PqStealth.Erc8441.ErcModel
