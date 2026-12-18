import LatticeCrypto.MLKEM.Params

/-!
# Fixed-offset byte splitting

Fixed-offset splitting of byte vectors, used by the scheme-3 wire format and the scheme-2
meta-address.
-/

namespace PqStealth

/-- Split a byte string of length `m + n` at offset `m`. -/
def splitBytes {m n : ℕ} (v : Vector UInt8 (m + n)) : Vector UInt8 m × Vector UInt8 n :=
  ((v.extract 0 m).cast (by omega), (v.extract m (m + n)).cast (by omega))

/-- Splitting a concatenation at the seam returns the two halves — the only
byte-level fact the wire-format roundtrips need. -/
theorem splitBytes_append {m n : ℕ} (a : Vector UInt8 m) (b : Vector UInt8 n) :
    splitBytes (a ++ b) = (a, b) := by
  have h₁ : ((a ++ b).extract 0 m).cast (by omega) = a := by
    refine Vector.ext fun i hi => ?_
    simp only [Vector.getElem_cast, Vector.getElem_extract, Nat.zero_add,
      Vector.getElem_append]
    rw [dite_eq_left hi]
  have h₂ : ((a ++ b).extract m (m + n)).cast (by omega) = b := by
    refine Vector.ext fun i hi => ?_
    simp only [Vector.getElem_cast, Vector.getElem_extract, Vector.getElem_append,
      Nat.add_sub_cancel_left]
    rw [dite_eq_right (by omega)]
  rw [splitBytes, h₁, h₂]

end PqStealth
