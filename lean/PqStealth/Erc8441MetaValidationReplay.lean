import PqStealth.Erc8441EcReplay
import PqStealth.Erc8441EnvelopeReplay
import PqStealth.Erc8441MLKEMValidationReplay

/-! Executable ERC-8441 meta-address receive-gate conformance checks.

These replays exercise the actual byte envelope, SEC1 parser, and ML-KEM public-key
check. They are executable evidence, not a security proof. The fixture checks use
`native_decide` and its native evaluation axiom.
-/

namespace PqStealth.Erc8441.VectorReplay

open MLKEM MLKEM.Concrete

/-- The parsed components of a meta-address accepted by the replay receive gate. -/
structure ValidatedMeta where
  /-- Parsed spending point. -/
  spending : Ec.Point
  /-- Parsed viewing point. -/
  viewing : Ec.Point
  /-- Parsed and canonicality-checked ML-KEM encapsulation key. -/
  ek : EncapsulationKey mlkem1024 mlkem1024Encoding

/-- Check the complete envelope and all three public-key fields before returning them. -/
def validateMeta (raw : ByteArray) : Option ValidatedMeta := do
  let (spendingBytes, viewingBytes, ekBytes) ← parseMeta raw
  let spending ← Ec.parseCompressed spendingBytes
  let viewing ← Ec.parseCompressed viewingBytes
  let ek ← PqStealth.Erc8441MLKEMValidationReplay.parseEK ekBytes
  pure ⟨spending, viewing, ek⟩

/-- Run a receive continuation only after the entire meta-address has passed validation. -/
def checkedMeta {α : Type} (raw : ByteArray) (receive : ValidatedMeta → α) : Option α :=
  (validateMeta raw).map receive

/-- Failure of validation prevents every continuation from producing a result. -/
theorem checkedMeta_rejects {α : Type} (raw : ByteArray) (receive : ValidatedMeta → α)
    (h : validateMeta raw = none) : checkedMeta raw receive = none := by
  simp only [checkedMeta, h, Option.map_none]

-- The published V3-03 and V3-12 inputs are V3-11 with only the viewing field replaced.
private def withViewing (viewing : ByteArray) : ByteArray :=
  metaV311.extract 0 33 ++ viewing ++ metaV311.extract 66 1634

private def badTag : ByteArray :=
  hexBA "053c72addb4fdf09af94f0c94d7fe92a386a7e70cf8a1d85916386bb2535c7b1b1"

private def nonpoint : ByteArray :=
  hexBA "020000000000000000000000000000000000000000000000000000000000000005"

/-- V3-03 rejects the 0x05 viewing tag at the complete receive gate. -/
theorem v303_bad_viewing_tag :
    (validateMeta (withViewing badTag)).isNone = true ∧
    checkedMeta (withViewing badTag) (fun _ => true) = none := by
  native_decide

/-- V3-12 rejects the correctly sized, correctly tagged, rootless viewing point. -/
theorem v312_nonpoint_viewing :
    (validateMeta (withViewing nonpoint)).isNone = true ∧
    checkedMeta (withViewing nonpoint) (fun _ => true) = none := by
  native_decide

/-- V3-11 accepts the full published envelope and exposes both parsed points and the EK. -/
theorem v311_valid_meta :
    checkedMeta metaV311 (fun validated =>
      (Ec.compressed validated.spending, Ec.compressed validated.viewing,
        (show ByteArray from validated.ek.tHatEncoded), vectorToByteArray validated.ek.rho)) =
      some (hexBA "034f355bdcb7cc0af728ef3cceb9615d90684bb5b2ca5f859ab0f0b704075871aa",
        hexBA "023c72addb4fdf09af94f0c94d7fe92a386a7e70cf8a1d85916386bb2535c7b1b1",
        metaV311.extract 66 1602, metaV311.extract 1602 1634) := by
  native_decide

/-- The full gate rejects wrong lengths, an invalid spending point, and a noncanonical EK. -/
theorem malformed_meta_rejected :
    (validateMeta (metaV311.extract 0 1633)).isNone = true ∧
    (validateMeta (metaV311.push 0)).isNone = true ∧
    (validateMeta (nonpoint ++ metaV311.extract 33 1634)).isNone = true ∧
    (validateMeta (metaV311.extract 0 66 ++
      PqStealth.Erc8441MLKEMValidationReplay.invalidEK)).isNone = true := by
  native_decide

end PqStealth.Erc8441.VectorReplay
