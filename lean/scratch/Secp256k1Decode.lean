import PqStealth.Secp256k1KEM

open PqStealth.Erc8441

namespace PqStealth.Erc8441

/-- A validated affine coordinate pair recovered from a compressed secp256k1 byte string. -/
structure ValidatedSecp256k1Coords (hp : Nat.Prime Secp256k1.p) where
  x : Fp
  y : Fp
  onCurve : y ^ 2 = x ^ 3 + 7
  nonsingular : secp256k1Curve.Nonsingular x y
  oddTag : Bool
  parity : decide (y.val % 2 = 1) = oddTag

/-- The validated coordinates packaged as Mathlib's nonsingular secp256k1 point. -/
def toPoint (d : ValidatedSecp256k1Coords hp) : Secp256k1Point :=
  .some d.x d.y d.nonsingular

/-- The compressed-point validator and coordinate decoder. The prefix selects the parity of the
square root; the x-coordinate must be a canonical 32-byte big-endian field element. -/
noncomputable def decodeCompressedCoords (hp : Nat.Prime Secp256k1.p) (b : ByteArray) :
    Option (ValidatedSecp256k1Coords hp) := by
  letI : Fact (Nat.Prime Secp256k1.p) := ⟨hp⟩
  classical
  exact if hsize : b.size = 33 then
    if hprefix : b.get! 0 = 2 ∨ b.get! 0 = 3 then
      let xNat := natOfBE (b.extract 1 33)
      if hx : xNat < Secp256k1.p then
        let x : Fp := xNat
        let odd := decide (b.get! 0 = 3)
        if hroot : ∃ y : Fp, y ^ 2 = x ^ 3 + 7 ∧ decide (y.val % 2 = 1) = odd ∧
            secp256k1Curve.Nonsingular x y then
          some ⟨x, Classical.choose hroot, hroot.choose_spec.1, hroot.choose_spec.2.2,
            odd, hroot.choose_spec.2.1⟩
        else none
      else none
    else none
  else none

/-- A byte string is valid exactly when decoding its compressed secp256k1 coordinates succeeds. -/
def validCompressedPoint (hp : Nat.Prime Secp256k1.p) (b : ByteArray) : Prop :=
  (decodeCompressedCoords hp b).isSome

/-- A decoded compressed point satisfies the curve equation and the encoded parity. -/
theorem decodeCompressedCoords_sound (hp : Nat.Prime Secp256k1.p) (b : ByteArray)
    {d : ValidatedSecp256k1Coords hp} (_h : decodeCompressedCoords hp b = some d) :
    d.y ^ 2 = d.x ^ 3 + 7 ∧ secp256k1Curve.Nonsingular d.x d.y ∧
      decide (d.y.val % 2 = 1) = d.oddTag :=
  ⟨d.onCurve, d.nonsingular, d.parity⟩

/-- Compressed point decoding rejects byte strings of any length other than 33. -/
theorem decodeCompressedCoords_wrong_size (hp : Nat.Prime Secp256k1.p) (b : ByteArray)
    (hsize : b.size ≠ 33) : decodeCompressedCoords hp b = none := by
  unfold decodeCompressedCoords
  rw [dite_eq_right hsize]

/-- Compressed point decoding rejects any prefix other than `0x02` or `0x03`. -/
theorem decodeCompressedCoords_bad_prefix (hp : Nat.Prime Secp256k1.p) (b : ByteArray)
    (hsize : b.size = 33) (hprefix : b.get! 0 ≠ 2 ∧ b.get! 0 ≠ 3) :
    decodeCompressedCoords hp b = none := by
  unfold decodeCompressedCoords
  rw [dite_eq_left hsize]
  by_cases hp : b.get! 0 = 2 ∨ b.get! 0 = 3
  · rcases hp with h | h
    · exact (hprefix.1 h).elim
    · exact (hprefix.2 h).elim
  · rw [dite_eq_right hp]

/-- Compressed point decoding rejects a 32-byte x-coordinate outside the field range. -/
theorem decodeCompressedCoords_x_out_of_range (hp : Nat.Prime Secp256k1.p) (b : ByteArray)
    (hsize : b.size = 33) (hprefix : b.get! 0 = 2 ∨ b.get! 0 = 3)
    (hx : Secp256k1.p ≤ natOfBE (b.extract 1 33)) :
    decodeCompressedCoords hp b = none := by
  unfold decodeCompressedCoords
  rw [dite_eq_left hsize, dite_eq_left hprefix]
  dsimp only
  rw [dite_eq_right (not_lt.mpr hx)]

/-- A compressed point is rejected when its x-coordinate and prefix have no parity-matching
square root on the curve. -/
theorem decodeCompressedCoords_no_root (hp : Nat.Prime Secp256k1.p) (b : ByteArray)
    (hsize : b.size = 33) (hprefix : b.get! 0 = 2 ∨ b.get! 0 = 3)
    (hx : natOfBE (b.extract 1 33) < Secp256k1.p)
    (hroot : ¬ ∃ y : Fp,
      y ^ 2 = (natOfBE (b.extract 1 33) : Fp) ^ 3 + 7 ∧
        decide (y.val % 2 = 1) = decide (b.get! 0 = 3) ∧
        secp256k1Curve.Nonsingular (natOfBE (b.extract 1 33) : Fp) y) :
    decodeCompressedCoords hp b = none := by
  unfold decodeCompressedCoords
  rw [dite_eq_left hsize, dite_eq_left hprefix]
  dsimp only
  rw [dite_eq_left hx, dite_eq_right hroot]

end PqStealth.Erc8441
