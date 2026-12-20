import PqStealth.Secp256k1KEM

open PqStealth.Erc8441

namespace PqStealth.Erc8441

private theorem foldlRangeSize (g : Nat → UInt8) : ∀ n : Nat,
    (List.foldl (fun (b : ByteArray) (a : Nat) => b.push (g a))
      (ByteArray.emptyWithCapacity 0) (List.range' 0 n)).size = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have hr : List.range' 0 (n+1) = List.range' 0 n ++ List.range' n 1 := by
      have h := List.range'_append_1 (s := 0) (m := n) (n := 1)
      simp only [Nat.zero_add] at h
      exact h.symm
    have hlast : List.range' n 1 = [n] := rfl
    rw [hr, hlast, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ByteArray.size_push, ih]

/-- The big-endian renderer produces its requested number of bytes. -/
theorem bytesBE_size_codec (x w : Nat) : (bytesBE x w).size = w := by
  unfold bytesBE
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Nat.div_one, Nat.add_sub_cancel_right, Nat.sub_zero]
  show (List.foldl (fun (b : ByteArray) (a : Nat) => b.push
      (UInt8.ofNat (x / 2 ^ (8 * (w - 1 - a)) % 256))) (ByteArray.emptyWithCapacity w)
      (List.range' 0 w)).size = w
  have h := foldlRangeSize (fun a => UInt8.ofNat (x / 2 ^ (8 * (w - 1 - a)) % 256)) w
  simpa only [ByteArray.emptyWithCapacity, ByteArray.size, Array.size, List.length_nil] using h

/-- The SEC compressed encoding of a nonidentity affine point. -/
def encodeCompressedCoords (x y : Fp) : ByteArray :=
  ByteArray.mk #[if y.val % 2 = 1 then 3 else 2] ++ bytesBE x.val 32

/-- The SEC encoding has a one-byte prefix and a 32-byte coordinate. -/
theorem encodeCompressedCoords_size (x y : Fp) : (encodeCompressedCoords x y).size = 33 := by
  unfold encodeCompressedCoords
  rw [ByteArray.size_append, bytesBE_size_codec]
  rfl

/-- The encoded prefix selects precisely the parity of the affine ordinate. -/
theorem encodeCompressedCoords_prefix (x y : Fp) :
    (encodeCompressedCoords x y).get! 0 = (if y.val % 2 = 1 then 3 else 2) := by
  unfold encodeCompressedCoords
  rfl

/-- Extracting the encoded 32-byte coordinate discards only the prefix. -/
theorem encodeCompressedCoords_payload (x y : Fp) :
    (encodeCompressedCoords x y).extract 1 33 = bytesBE x.val 32 := by
  unfold encodeCompressedCoords
  apply ByteArray.extract_append_eq_right
  · rfl
  · rw [bytesBE_size_codec]
    rfl

/-- Reading an encoded coordinate returns the canonical integer representative. -/
theorem natOfBE_encodeCompressedCoords (x y : Fp) :
    natOfBE ((encodeCompressedCoords x y).extract 1 33) = x.val := by
  rw [encodeCompressedCoords_payload]
  apply natOfBE_bytesBE_32
  exact lt_of_lt_of_le x.isLt (by decide : Secp256k1.p ≤ 2 ^ 256)

/-- Distinct square roots in the secp256k1 field have opposite SEC parity. -/
theorem secp_square_root_parity_unique (hp : Nat.Prime Secp256k1.p) (a b : Fp)
    (hsq : a ^ 2 = b ^ 2)
    (hpar : decide (a.val % 2 = 1) = decide (b.val % 2 = 1)) : a = b := by
  let _ : Fact (Nat.Prime Secp256k1.p) := ⟨hp⟩
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with h | h
  · exact h
  · by_cases hb : b = 0
    · simpa only [hb, neg_zero] using h
    · have hpodd : Secp256k1.p % 2 = 1 := by decide
      have hbval : b.val < Secp256k1.p := b.val_lt
      have hapos : 0 < b.val := Nat.pos_of_ne_zero (by
        intro hz
        apply hb
        apply (ZMod.val_injective Secp256k1.p)
        simpa only [ZMod.val_zero] using hz)
      rw [h, ZMod.neg_val, ite_eq_right hb] at hpar
      have heq : (Secp256k1.p - b.val) % 2 = b.val % 2 := by
        cases h1 : (Secp256k1.p - b.val) % 2 <;> cases h2 : b.val % 2 <;>
          simp only [decide_eq_decide] at hpar <;> omega
      omega

/-- A nonidentity secp256k1 point has a genuine 33-byte compressed representation. -/
def encodeSecp256k1Point (P : Secp256k1Point) (hP : P ≠ 0) : ByteArray :=
  match P with
  | .zero => (hP rfl).elim
  | .some x y _ => encodeCompressedCoords x y

/-- Coordinate decoding rejects a canonical x without a matching nonsingular square root. -/
theorem decodeCompressedCoords_rootless (hp : Nat.Prime Secp256k1.p) (b : ByteArray)
    (hsize : b.size = 33) (hprefix : b.get! 0 = 2 ∨ b.get! 0 = 3)
    (hx : natOfBE (b.extract 1 33) < Secp256k1.p)
    (hroot : ¬ ∃ y : Fp,
      y ^ 2 = (natOfBE (b.extract 1 33) : Fp) ^ 3 + 7 ∧
        decide (y.val % 2 = 1) = decide (b.get! 0 = 3) ∧
        secp256k1Curve.Nonsingular (natOfBE (b.extract 1 33) : Fp) y) :
    decodeCompressedCoords hp b = none :=
  decodeCompressedCoords_no_root hp b hsize hprefix hx hroot

/-- A canonical compressed string with an admissible root decodes successfully. -/
private theorem decodeCompressedCoords_exists (hp : Nat.Prime Secp256k1.p) (b : ByteArray)
    (hs : b.size = 33) (ht : b.get! 0 = 2 ∨ b.get! 0 = 3)
    (hn : natOfBE (b.extract 1 33) < Secp256k1.p)
    (hr : ∃ z : Fp,
      z ^ 2 = (natOfBE (b.extract 1 33) : Fp) ^ 3 + 7 ∧
      decide (z.val % 2 = 1) = decide (b.get! 0 = 3) ∧
      secp256k1Curve.Nonsingular (natOfBE (b.extract 1 33) : Fp) z) :
    ∃ d : ValidatedSecp256k1Coords hp, decodeCompressedCoords hp b = some d := by
  unfold decodeCompressedCoords
  rw [dite_eq_left hs, dite_eq_left ht]
  dsimp only
  rw [dite_eq_left hn, dite_eq_left hr]
  exact ⟨_, rfl⟩

/-- A compressed affine point decodes to its original coordinates. -/
theorem decodeCompressedCoords_encode_coords (hp : Nat.Prime Secp256k1.p)
    (x y : Fp) (hxy : secp256k1Curve.Nonsingular x y) :
    ∃ d : ValidatedSecp256k1Coords hp,
      decodeCompressedCoords hp (encodeCompressedCoords x y) = some d ∧
        d.x = x ∧ d.y = y := by
  let _ : Fact (Nat.Prime Secp256k1.p) := ⟨hp⟩
  have heq : y ^ 2 = x ^ 3 + 7 := by
    have hc := hxy.1
    rw [WeierstrassCurve.Affine.equation_iff] at hc
    simpa only [secp256k1Curve, zero_mul, zero_add, add_zero] using hc
  have hs := encodeCompressedCoords_size x y
  have hpfx : (encodeCompressedCoords x y).get! 0 = 2 ∨
      (encodeCompressedCoords x y).get! 0 = 3 := by
    rw [encodeCompressedCoords_prefix]
    split_ifs <;> simp only [or_true, true_or]
  have hx := natOfBE_encodeCompressedCoords x y
  have htag : decide (y.val % 2 = 1) =
      decide ((encodeCompressedCoords x y).get! 0 = 3) := by
    rw [encodeCompressedCoords_prefix]
    split_ifs with h
    · simp only [h, decide_true]
    · simp only [h, decide_false]
      decide
  have hroot : ∃ z : Fp,
      z ^ 2 = (natOfBE ((encodeCompressedCoords x y).extract 1 33) : Fp) ^ 3 + 7 ∧
      decide (z.val % 2 = 1) =
        decide ((encodeCompressedCoords x y).get! 0 = 3) ∧
      secp256k1Curve.Nonsingular
        (natOfBE ((encodeCompressedCoords x y).extract 1 33) : Fp) z := by
    rw [hx, ZMod.natCast_zmod_val]
    exact ⟨y, heq, htag, hxy⟩
  obtain ⟨d, hd⟩ := decodeCompressedCoords_exists hp _ hs hpfx
    (by rw [hx]; exact x.isLt) hroot
  refine ⟨d, hd, ?_, ?_⟩
  · calc
      d.x = (d.xNat : Fp) := d.xOfNat
      _ = (natOfBE ((encodeCompressedCoords x y).extract 1 33) : Fp) :=
        congrArg Nat.cast (decodeCompressedCoords_sound hp _ hd).2.2.1
      _ = x := by rw [hx, ZMod.natCast_zmod_val]
  · have hsnd := (decodeCompressedCoords_sound hp _ hd).2.2
    have hdx : d.x = x := by
      calc
        d.x = (d.xNat : Fp) := d.xOfNat
        _ = (natOfBE ((encodeCompressedCoords x y).extract 1 33) : Fp) :=
          congrArg Nat.cast hsnd.1
        _ = x := by rw [hx, ZMod.natCast_zmod_val]
    apply secp_square_root_parity_unique hp d.y y
    · calc
        d.y ^ 2 = d.x ^ 3 + 7 := hsnd.2.2.2.2.1
        _ = x ^ 3 + 7 := by rw [hdx]
        _ = y ^ 2 := heq.symm
    · exact hsnd.2.2.2.2.2.2.trans htag.symm

/-- Decompression after compression recovers each nonidentity curve point. -/
theorem decodeCompressedCoords_encode_point (hp : Nat.Prime Secp256k1.p)
    (P : Secp256k1Point) (hP : P ≠ 0) :
    ∃ d : ValidatedSecp256k1Coords hp,
      decodeCompressedCoords hp (encodeSecp256k1Point P hP) = some d ∧
        toPoint hp d = P := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y hxy =>
    obtain ⟨d, hd, hx, hy⟩ := decodeCompressedCoords_encode_coords hp x y hxy
    refine ⟨d, hd, ?_⟩
    change WeierstrassCurve.Affine.Point.some d.x d.y d.nonsingular =
      WeierstrassCurve.Affine.Point.some x y hxy
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx, hy⟩
 
/-- The generator admits a lossless compressed encoding. -/
theorem generator_codec_roundtrip (hp : Nat.Prime Secp256k1.p) :
    ∃ d : ValidatedSecp256k1Coords hp,
      decodeCompressedCoords hp (encodeSecp256k1Point generator generator_ne_zero) = some d ∧
        toPoint hp d = generator :=
  decodeCompressedCoords_encode_point hp generator generator_ne_zero

end PqStealth.Erc8441
