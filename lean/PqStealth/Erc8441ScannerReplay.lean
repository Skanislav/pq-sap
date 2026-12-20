import PqStealth.Erc8441MetaValidationReplay
import PqStealth.Erc8441KEMHashReplay
import PqStealth.Erc8441ScannerFixtureReplay

/-! Executable ERC-8441 scanner entry and metadata parsing conformance evidence.

The fixture checks execute local decapsulation and scanner decisions for conformance
only. They use `native_decide`, are not security proofs, and do not provide client
decapsulation or match/no-match feedback.
-/

namespace PqStealth.Erc8441.VectorReplay.Scanner

/-- The entry gate's result, distinct from later scanner outcomes. -/
inductive EntryResult where
  /-- Malformed announcement: skip before validating the meta-address. -/
  | entrySkip
  /-- A well-formed announcement encountered an invalid meta-address. -/
  | invalidMeta
  /-- The point, ciphertext, and first metadata byte available to later scan stages. -/
  | processed (epk : Ec.Point) (ciphertext : ByteArray) (tag : UInt8)
  deriving DecidableEq

/-- Parse the announcement in scanner order, then validate the registered meta-address.

The returned metadata byte is the announced tag, not a derived tag. No decapsulation,
tag comparison, or address matching is performed by this entry gate. -/
def receiveEntry (metaBytes ephemeralPubKey metadata : ByteArray) : EntryResult := Id.run do
  if ephemeralPubKey.size != 1121 || metadata.size == 0 then return .entrySkip
  let some point := Ec.parseCompressed (ephemeralPubKey.extract 0 33)
    | return .entrySkip
  if (validateMeta metaBytes).isNone then return .invalidMeta
  return .processed point (ephemeralPubKey.extract 33 1121) metadata[0]!

private def fixtureEphemeral : ByteArray := epkV306 ++ ctV306

private def longMetadata : ByteArray :=
  hexBA "02eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0000000000000000000000000000000000000000000000000de0b6b3a7640000"

private def longMetadata15 : ByteArray :=
  hexBA "021111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111"

private def processedTag (r : EntryResult) : Option UInt8 :=
  match r with
  | .processed _ _ tag => some tag
  | _ => none

private def isProcessed (r : EntryResult) : Bool :=
  match r with
  | .processed .. => true
  | _ => false

/-- V3-08a: both published metadata forms pass the gate with byte zero as the tag.
This does not assert the later, decapsulation-dependent tag-stage skip. -/
theorem v308a_metadata_entry :
    let short := receiveEntry metaV311 fixtureEphemeral (hexBA "02")
    let long := receiveEntry metaV311 fixtureEphemeral longMetadata
    isProcessed short = true ∧ short = long ∧ processedTag long = some 2 ∧
    longMetadata[longMetadata.size - 1]! = 0 ∧
    processedTag (receiveEntry metaV311 fixtureEphemeral (hexBA "03")) = some 3 := by
  native_decide

/-- V3-15: four malformed lengths skip at entry and three cases pass the entry gate. -/
theorem v315_entry_lengths :
    let ep := fixtureEphemeral
    let tag := hexBA "02"
    receiveEntry metaV311 (ep.extract 0 33) tag = .entrySkip ∧
    receiveEntry metaV311 (ep.extract 0 1120) tag = .entrySkip ∧
    isProcessed (receiveEntry metaV311 ep tag) = true ∧
    receiveEntry metaV311 (ep.push 0x11) tag = .entrySkip ∧
    receiveEntry metaV311 ep ByteArray.empty = .entrySkip ∧
    isProcessed (receiveEntry metaV311 ep tag) = true ∧
    isProcessed (receiveEntry metaV311 ep longMetadata15) = true := by
  native_decide

private def withPoint (point : ByteArray) : ByteArray := point ++ ctV306

/-- V3-18: all five published invalid compressed points skip; the honest point passes. -/
theorem v318_ephemeral_points :
    let tag := hexBA "02"
    receiveEntry metaV311 (withPoint
      (hexBA "05466d7fcae563e5cb09a0d1870bb580344804617879a14949cf22285f1bae3f27")) tag =
        .entrySkip ∧
    receiveEntry metaV311 (withPoint
      (hexBA "04466d7fcae563e5cb09a0d1870bb580344804617879a14949cf22285f1bae3f27")) tag =
        .entrySkip ∧
    receiveEntry metaV311 (withPoint
      (hexBA "00466d7fcae563e5cb09a0d1870bb580344804617879a14949cf22285f1bae3f27")) tag =
        .entrySkip ∧
    receiveEntry metaV311 (withPoint
      (hexBA "020000000000000000000000000000000000000000000000000000000000000005")) tag =
        .entrySkip ∧
    receiveEntry metaV311 (withPoint
      (hexBA "02fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc30")) tag =
        .entrySkip ∧
    isProcessed (receiveEntry metaV311 fixtureEphemeral tag) = true := by
  native_decide

/-- Malformed announcement checks precede meta validation; valid announcements reach it. -/
theorem meta_gate_order :
    receiveEntry ByteArray.empty ByteArray.empty ByteArray.empty = .entrySkip ∧
    receiveEntry ByteArray.empty fixtureEphemeral (hexBA "02") = .invalidMeta ∧
    receiveEntry (metaV311.extract 0 1249) fixtureEphemeral (hexBA "02") = .invalidMeta ∧
    isProcessed (receiveEntry metaV311 fixtureEphemeral (hexBA "02")) = true := by
  native_decide

open MLKEM MLKEM.Concrete ScannerFixture

/-- Intermediate bytes computed by the replay, before any tag or address decision. -/
structure Derived where
  /-- ECDH shared x-coordinate. -/
  ssEc : ByteArray
  /-- ML-KEM shared secret. -/
  ssPq : ByteArray
  /-- Hybrid shared secret. -/
  ss : ByteArray
  /-- Derived view tag. -/
  tag : ByteArray
  /-- Recipient spending point. -/
  spending : Ec.Point

/-- Derive scanner inputs from validated wire bytes and an expanded decapsulation key. -/
def derive (metaBytes dkBytes viewing ep metadata : ByteArray) : Option Derived := do
  let .processed point ct _ := receiveEntry metaBytes ep metadata | none
  let (_, viewingPk, ekBytes) ← parseMeta metaBytes
  let validated ← validateMeta metaBytes
  let dk ← PqStealth.Erc8441MLKEMValidationReplay.parseDK dkBytes ekBytes
  let ciphertext ← PqStealth.Erc8441MLKEMValidationReplay.parseCT ct
  let scalar ← Ec.parseScalar viewing
  let shared ← Ec.scalarMult scalar point
  let pq := vectorToByteArray (decapsInternal concreteNTTRingOps mlkem768Encoding
    KEMHash.primitives dk ciphertext)
  let ec := bytesBE shared.x 32
  let ss := hybridCombine (asciiBytes domainSeparator) ec pq (ep.extract 0 33) ct
    viewingPk ekBytes
  some ⟨ec, pq, ss, viewTag ss, validated.spending⟩

/-- Compute the stealth point and address from a derived hybrid secret. -/
def stealth (d : Derived) : Option (ByteArray × ByteArray) := do
  let tweak ← offsetScalar d.ss
  let point ← Ec.scalarMult tweak.val Ec.generator
  let result ← Ec.pointAdd d.spending point
  let address ← addressFromUncompressed (Ec.uncompressed result)
  some (Ec.compressed result, address)

/-- Replay-only scanner outcome after successful derivation. -/
inductive Outcome where
  /-- The first metadata byte disagrees with the derived tag. -/
  | tagSkip
  /-- The derived address is invalid or differs from the announcement. -/
  | addressSkip
  /-- The tag and derived address both match. -/
  | matched
  deriving DecidableEq

/-- Compare the first metadata byte before performing address derivation. -/
def classify (d : Derived) (metadata announced : ByteArray) : Outcome :=
  if metadata.size == 0 || metadata.extract 0 1 != d.tag then .tagSkip
  else match stealth d with
    | some (_, address) => if address == announced then .matched else .addressSkip
    | none => .addressSkip

private def meta14 : ByteArray := spendingPk14 ++ viewingPk14 ++ ek14
private def meta17 : ByteArray := spendingPk17 ++ viewingPk17 ++ ek17

/-- The scanner inputs contain the independently published ACVP ciphertexts and EKs. -/
theorem scanner_fixture_layout :
    ephemeral14.extract 33 1121 = ciphertext14 ∧
    ephemeral17.extract 33 1121 = ciphertext17 ∧
    dk14.extract 1152 2336 = ek14 ∧ dk17.extract 1152 2336 = ek17 := by
  native_decide

/-- V3-14 derives all secrets before the tag skip; V3-14b checks the actual address. -/
theorem v314_and_v314b_scanner :
    (derive meta14 dk14 viewing14 ephemeral14 metadata14).map (fun d =>
      decide (d.ssEc = hexBA
        "9110f8760a37d96052e3dcaf14862a147654f49f722cf213568ccef1eca2ec71") &&
      decide (d.ssPq = hexBA
        "2cfb695710a6c4377f46c20c13480aef7ac56030d47a0ab5af07ddd6062c28f4") &&
      decide (d.ss = hexBA
        "ae2a96babff39ac65256532fd1a335a2ecf80b89b2b02d87457e2f4b5738ff72") &&
      decide (d.tag = hexBA "1a") &&
      decide (classify d metadata14
        (hexBA "66bb3f50a0799f6b2e780c39190b59e79454e7f9") = .tagSkip) &&
      decide ((stealth d).map Prod.snd =
        some (hexBA "66bb3f50a0799f6b2e780c39190b59e79454e7f9")) &&
      decide (classify d d.tag
        (hexBA "66bb3f50a0799f6b2e780c39190b59e79454e7f9") = .matched)) = some true := by
  native_decide

/-- V3-17 derives the key and address, matching the honest address but skipping the lie. -/
theorem v317_scanner :
    (derive meta17 dk17 viewing17 ephemeral17 metadata17).map (fun d =>
      decide (d.ssEc = hexBA
        "9110f8760a37d96052e3dcaf14862a147654f49f722cf213568ccef1eca2ec71") &&
      decide (d.ssPq = hexBA
        "34cfae7f2ca3b0b9c3e06afeed554c053f6e51d875d3bd3ff0eda2086ee79f3a") &&
      decide (d.ss = hexBA
        "ae3ad7fc5a4ca198f2865aa5fcd3fd126861a3e491e262e8007848badbb47acf") &&
      decide (d.tag = hexBA "7c") &&
      decide (stealth d = some
        (hexBA "0254ec0d7c3715d48463a4c1f3f1fe24837ef0a6a2c53aa51d9743171c3a02f92f",
         hexBA "ed80a9a400c7748dbfde1143791e12f89a4a3bb0")) &&
      decide (classify d metadata17
        (hexBA "ed80a9a400c7748dbfde1143791e12f89a4a3bb0") = .matched) &&
      decide (classify d metadata17
        (hexBA "24ae37f14858f293822c7fcc3fb78eb93bd9b1aa") = .addressSkip)) = some true := by
  native_decide

/-- Trailing metadata does not alter a tag-stage decision for an actual decapsulation. -/
theorem trailing_metadata_tag_stage :
    (derive meta14 dk14 viewing14 ephemeral14 metadata14).map (fun d =>
      (classify d metadata14 ByteArray.empty,
       classify d (metadata14 ++ longMetadata) ByteArray.empty,
       classify d d.tag ByteArray.empty,
       classify d (d.tag ++ longMetadata) ByteArray.empty)) =
      some (.tagSkip, .tagSkip, .addressSkip, .addressSkip) := by
  native_decide

end PqStealth.Erc8441.VectorReplay.Scanner
