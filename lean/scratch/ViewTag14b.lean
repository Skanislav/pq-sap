import PqStealth.Erc8441VectorReplay

/-! V3-14b byte-layer replay: a supplied combined secret selects the replacement
metadata byte. ECDH, ML-KEM decapsulation, and secp256k1 address derivation are
not implemented by this byte-layer theorem. -/

namespace PqStealth.Erc8441.ViewTag14b

open PqStealth.Erc8441 PqStealth.Erc8441.VectorReplay

/-- The expected combined secret from ACVP decapsulation case 88 and the ECDH leg. -/
def combinedSecret : ByteArray :=
  hexBA "ae2a96babff39ac65256532fd1a335a2ecf80b89b2b02d87457e2f4b5738ff72"

/-- The tag announced in V3-14. -/
def announcedMetadata : ByteArray := hexBA "1b"

/-- The replacement metadata supplied to the second scan in V3-14b. -/
def replacedMetadata : ByteArray := viewTag combinedSecret

/-- The scanner's first-byte view-tag comparison, after the cryptographic secret is available. -/
def tagMatches (ss metadata : ByteArray) : Bool :=
  metadata.size > 0 && viewTag ss == metadata.extract 0 1

/-- The derived tag differs from the original metadata but equals the replacement. -/
theorem derived_tag_and_replacement :
    replacedMetadata = hexBA "1a" ∧
      tagMatches combinedSecret announcedMetadata = false ∧
      tagMatches combinedSecret replacedMetadata = true := by
  native_decide

/-- Once a valid address has independently been computed, replacement metadata permits a match. -/
theorem metadata_gate_of_address (derivedAddress announcedAddress : ByteArray)
    (haddress : derivedAddress = announcedAddress) :
    tagMatches combinedSecret replacedMetadata && (derivedAddress == announcedAddress) = true := by
  obtain ⟨_, _, htag⟩ := derived_tag_and_replacement
  rw [haddress, htag]
  simp only [beq_self_eq_true, decide_true, Bool.and_self]

end PqStealth.Erc8441.ViewTag14b
