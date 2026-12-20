import PqStealth.Erc8441VectorReplay

namespace PqStealth.Erc8441.VectorReplay

/-- Validates a supplied 32-byte big-endian scalar without modular reduction. -/
def validateBase (base : ByteArray) : Option Scalar :=
  if h : base.size = 32 ∧ 0 < natOfBE base ∧ natOfBE base < Secp256k1.n then
    some ⟨natOfBE base, h.2.2⟩
  else none

/-- Every accepted base has the prescribed width and lies strictly inside the scalar range. -/
theorem validateBase_sound (base : ByteArray) (s : Scalar)
    (h : validateBase base = some s) :
    base.size = 32 ∧ 0 < s.val ∧ s.val < Secp256k1.n := by
  unfold validateBase at h
  split at h
  · obtain ⟨hw, hp, hn⟩ := ‹base.size = 32 ∧ 0 < natOfBE base ∧ natOfBE base < Secp256k1.n›
    cases Option.some.inj h
    exact ⟨hw, hp, hn⟩
  · cases h

/-- V1-03 rejects the published all-zero 32-byte supplied base. -/
theorem v103_base_zero_rejected :
    validateBase (hexBA "0000000000000000000000000000000000000000000000000000000000000000") = none := by
  native_decide

/-- V1-04 rejects the published supplied base equal to the secp256k1 order. -/
theorem v104_base_order_rejected :
    validateBase (hexBA "fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141") = none := by
  native_decide

/-- V1-05 accepts the published supplied base one below the secp256k1 order. -/
theorem v105_base_order_minus_one_accepted :
    (validateBase (hexBA "fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364140")).map
      (fun s => bytesBE s.val 32) =
        some (hexBA "fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364140") := by
  native_decide

end PqStealth.Erc8441.VectorReplay
