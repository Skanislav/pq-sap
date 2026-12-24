import PqStealth.Erc8441.Erc8441Concrete

/-!
# Injectivity of the ERC-8441 combiner preimage

`hybridCombine` hashes the concatenation `ds ‖ ssEc ‖ ssPq ‖ epk ‖ ct ‖ viewingPkEc ‖ ek`.
The tuple-oracle model of the combiner (`combinerSpec`) is faithful only if that concatenation
determines its fields. It does when the first six fields have fixed lengths: the seventh is then
fixed by the total length. This module proves exactly that, for the preimage. It does not model
SHA3-256 as a random oracle, which stays an assumption.

## Main statements

* `PqStealth.Erc8441.hybridCombine_preimage_injective`: the combiner preimage determines all seven
  fields once the first six have fixed lengths
-/

namespace PqStealth.Erc8441

/-- Appending to equal-length prefixes is injective in both arguments. -/
theorem byteArray_append_inj {a b a' b' : ByteArray} (h : a.size = a'.size)
    (he : a ++ b = a' ++ b') : a = a' ∧ b = b' := by
  have h1 := congrArg ByteArray.data he
  have h2 := congrArg Array.toList h1
  simp only [ByteArray.data_append, Array.toList_append] at h2
  have hs : a.data.toList.length = a'.data.toList.length := by
    simp only [Array.length_toList, ByteArray.size_data] at *; exact h
  obtain ⟨e1, e2⟩ := List.append_inj h2 hs
  exact ⟨ByteArray.ext (Array.ext' e1), ByteArray.ext (Array.ext' e2)⟩

/-- The combiner preimage `ds ‖ ssEc ‖ ssPq ‖ epk ‖ ct ‖ viewingPkEc ‖ ek` determines all seven
fields once the first six have fixed lengths. -/
theorem hybridCombine_preimage_injective
    {ds ssEc ssPq epk ct vk ek ds' ssEc' ssPq' epk' ct' vk' ek' : ByteArray}
    (h₁ : ds.size = ds'.size) (h₂ : ssEc.size = ssEc'.size) (h₃ : ssPq.size = ssPq'.size)
    (h₄ : epk.size = epk'.size) (h₅ : ct.size = ct'.size) (h₆ : vk.size = vk'.size)
    (he : ds ++ ssEc ++ ssPq ++ epk ++ ct ++ vk ++ ek =
      ds' ++ ssEc' ++ ssPq' ++ epk' ++ ct' ++ vk' ++ ek') :
    ds = ds' ∧ ssEc = ssEc' ∧ ssPq = ssPq' ∧ epk = epk' ∧ ct = ct' ∧ vk = vk' ∧ ek = ek' := by
  have sz : ∀ x y : ByteArray, (x ++ y).size = x.size + y.size := fun x y => ByteArray.size_append
  obtain ⟨e6, e7⟩ := byteArray_append_inj (by simp only [sz]; omega) he
  obtain ⟨e5, f6⟩ := byteArray_append_inj (by simp only [sz]; omega) e6
  obtain ⟨e4, f5⟩ := byteArray_append_inj (by simp only [sz]; omega) e5
  obtain ⟨e3, f4⟩ := byteArray_append_inj (by simp only [sz]; omega) e4
  obtain ⟨e2, f3⟩ := byteArray_append_inj (by simp only [sz]; omega) e3
  obtain ⟨f1, f2⟩ := byteArray_append_inj h₁ e2
  exact ⟨f1, f2, f3, f4, f5, f6, e7⟩

end PqStealth.Erc8441
