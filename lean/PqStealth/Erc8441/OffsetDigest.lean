import PqStealth.Erc8441.OffsetRetry

/-!
# The exact count behind the offset rejection rate

`OffsetRetry` takes the per-key rejection probability bound `pBad` as a hypothesis (`hbad`). This
module proves the one exact fact available about it without a hash assumption.

The ERC rejects an announcement when the offset digest `t = SHA-256(offsetDomain ‖ ss)`, read
big-endian, is `0` or `≥ n`. For a digest uniform on `[0, 2^256)` that happens with probability
exactly `(2^256 − n + 1) / 2^256` (`offsetBadRate`, `prEvent_uniform_offsetBad`, proved by
counting); the ERC's "below 2^-127" is this value rounded up. `offsetValid_eq` ties the retry
module's `offsetValid` to the same digest test.

Nothing here bounds the rejection probability of an honest shared secret. That probability is a
fixed statistical number for the fixed SHA-256 and the hybrid's output distribution, and `hbad`
assumes it is at most `pBad`; choosing `pBad = offsetBadRate + slack` only names the assumption
that it is close to the uniform value. Proving that needs a model of the hash that this
repository does not have.

## Main definitions

* `PqStealth.Erc8441.offsetBadRate`: the probability that a uniform digest on `[0, 2^256)` is
  unusable, as a real number

## Main statements

* `PqStealth.Erc8441.prEvent_uniform_offsetBad`: a uniform digest on `[0, 2^256)` is unusable with
  probability `offsetBadRate`
-/

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace PqStealth

namespace Erc8441

/-- The offset digest value is unusable: `0` or `≥ n`. -/
def offsetBad (t : Nat) : Bool := !decide (0 < t ∧ t < Secp256k1.n)

/-- The offset digest of a shared secret, read big-endian. -/
def offsetDigest {K : Type} (ssBytes : K → ByteArray) (ss : K) : Nat :=
  natOfBE (EthLib.Cryptography.Hash.sha256 (asciiBytes offsetDomain ++ ssBytes ss))

/-- The ERC's validity test is the negation of `offsetBad` on the offset digest. -/
theorem offsetValid_eq {K : Type} (ssBytes : K → ByteArray) (ss : K) :
    offsetValid ssBytes ss = !offsetBad (offsetDigest ssBytes ss) := by
  unfold offsetValid offsetBad offsetDigest offsetScalar
  dsimp only
  split_ifs with h
  · simp only [h, and_self, decide_true, Bool.not_true, Bool.not_false, Option.isSome_some]
  · simp only [h, decide_false, Bool.not_false, Bool.not_true, Option.isSome_none]

/-- Counting: among the `N` values below `N`, exactly `N − n + 1` are `0` or `≥ n`, when
`1 ≤ n ≤ N`. -/
theorem card_bad_fin (N n : Nat) (h1 : 1 ≤ n) (hN : n ≤ N) :
    (Finset.univ.filter (fun t : Fin N => (!decide (0 < t.val ∧ t.val < n)) = true)).card =
      N - n + 1 := by
  have hset : (Finset.univ.filter (fun t : Fin N => (!decide (0 < t.val ∧ t.val < n)) = true)) =
      (Finset.univ.filter (fun t : Fin N => t.val = 0)) ∪
        (Finset.univ.filter (fun t : Fin N => n ≤ t.val)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega
  have hdisj : Disjoint (Finset.univ.filter (fun t : Fin N => t.val = 0))
      (Finset.univ.filter (fun t : Fin N => n ≤ t.val)) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ht'
    omega
  have hzero : (Finset.univ.filter (fun t : Fin N => t.val = 0)).card = 1 := by
    have hNpos : 0 < N := lt_of_lt_of_le h1 hN
    rw [Finset.card_eq_one]
    exact ⟨⟨0, hNpos⟩, by ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff]⟩
  have hge : (Finset.univ.filter (fun t : Fin N => n ≤ t.val)).card = N - n := by
    have hmap : (Finset.univ.filter (fun t : Fin N => n ≤ t.val)).map Fin.valEmbedding =
        Finset.Ico n N := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_Ico]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨ht, t.isLt⟩
      · rintro ⟨hx, hxN⟩
        exact ⟨⟨x, hxN⟩, hx, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Ico]
  rw [hset, Finset.card_union_of_disjoint hdisj, hzero, hge]
  omega

/-- The probability that a uniform digest on `[0, 2^256)` is unusable, as a real number: exactly
`(2^256 − n + 1) / 2^256`. -/
noncomputable def offsetBadRate : ℝ := ((2 ^ 256 - Secp256k1.n + 1 : Nat) : ℝ) / 2 ^ 256

/-- **The exact count.** A uniform digest on `[0, 2^256)` is unusable with probability
`offsetBadRate`. -/
theorem prEvent_uniform_offsetBad :
    (prEvent ((fun t : Fin (2 ^ 256) => offsetBad t.val = true) <$>
      ($ᵗ (Fin (2 ^ 256)) : ProbComp (Fin (2 ^ 256))))).toReal = offsetBadRate := by
  have hn1 : 1 ≤ Secp256k1.n := by decide
  have hnN : Secp256k1.n ≤ 2 ^ 256 := by decide +kernel
  have h := SampleableType.prEvent_uniformSample (α := Fin (2 ^ 256))
    (fun t => offsetBad t.val = true)
  have hc : (Finset.univ.filter (fun t : Fin (2 ^ 256) => offsetBad t.val = true)).card =
      2 ^ 256 - Secp256k1.n + 1 := card_bad_fin (2 ^ 256) Secp256k1.n hn1 hnN
  unfold offsetBadRate
  rw [h, hc]
  simp only [Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.cast_pow,
    Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

end Erc8441

end PqStealth
