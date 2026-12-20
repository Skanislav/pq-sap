import PqStealth.Erc8441Concrete

open PqStealth.Erc8441

private theorem foldlRangeSize (g : Nat → UInt8) : ∀ n : ℕ,
    (List.foldl (fun (b : ByteArray) (a : Nat) => b.push (g a)) (ByteArray.emptyWithCapacity 0)
      (List.range' 0 n)).size = n := by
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

theorem bytesBE_size_probe (x w : ℕ) : (bytesBE x w).size = w := by
  unfold bytesBE
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Nat.div_one, Nat.add_sub_cancel_right, Nat.sub_zero]
  show (List.foldl (fun (b : ByteArray) (a : Nat) => b.push
      (UInt8.ofNat (x / 2 ^ (8 * (w - 1 - a)) % 256))) (ByteArray.emptyWithCapacity w)
      (List.range' 0 w)).size = w
  have h := foldlRangeSize (fun a => UInt8.ofNat (x / 2 ^ (8 * (w - 1 - a)) % 256)) w
  simpa only [ByteArray.emptyWithCapacity, ByteArray.size, Array.size, List.length_nil] using h
/-- Encode a one-byte prefix followed by an unsigned 32-byte big-endian word. -/
def encodeProbe (x : ℕ) (tag : UInt8) : ByteArray :=
  ByteArray.mk #[tag] ++ bytesBE x 32

/-- The payload begins immediately after the prefix. -/
theorem encodeProbe_tail (x : ℕ) (tag : UInt8) :
    (encodeProbe x tag).extract 1 33 = bytesBE x 32 := by
  unfold encodeProbe
  apply ByteArray.extract_append_eq_right
  · rfl
  · rw [bytesBE_size_probe]
    rfl
