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
  if ephemeralPubKey.size != 1601 || metadata.size == 0 then return .entrySkip
  let some point := Ec.parseCompressed (ephemeralPubKey.extract 0 33)
    | return .entrySkip
  if (validateMeta metaBytes).isNone then return .invalidMeta
  return .processed point (ephemeralPubKey.extract 33 1601) metadata[0]!

private def fixtureEphemeral : ByteArray := epkV306 ++ ctV306

private def longMetadata : ByteArray :=
  hexBA "72eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0000000000000000000000000000000000000000000000000de0b6b3a7640000"

private def longMetadata15 : ByteArray :=
  hexBA "721111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111"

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
    let short := receiveEntry metaV311 fixtureEphemeral (hexBA "72")
    let long := receiveEntry metaV311 fixtureEphemeral longMetadata
    isProcessed short = true ∧ short = long ∧ processedTag long = some 0x72 ∧
    longMetadata[longMetadata.size - 1]! = 0 ∧
    processedTag (receiveEntry metaV311 fixtureEphemeral (hexBA "03")) = some 3 := by
  native_decide

/-- V3-15: four malformed lengths skip at entry and three cases pass the entry gate. -/
theorem v315_entry_lengths :
    let ep := fixtureEphemeral
    let tag := hexBA "72"
    receiveEntry metaV311 (ep.extract 0 33) tag = .entrySkip ∧
    receiveEntry metaV311 (ep.extract 0 1600) tag = .entrySkip ∧
    receiveEntry metaV311 (ep.extract 0 1121) tag = .entrySkip ∧
    isProcessed (receiveEntry metaV311 ep tag) = true ∧
    receiveEntry metaV311 (ep.push 0x11) tag = .entrySkip ∧
    receiveEntry metaV311 ep ByteArray.empty = .entrySkip ∧
    isProcessed (receiveEntry metaV311 ep tag) = true ∧
    isProcessed (receiveEntry metaV311 ep longMetadata15) = true := by
  native_decide

private def withPoint (point : ByteArray) : ByteArray := point ++ ctV306

/-- V3-18: all five published invalid compressed points skip; the honest point passes. -/
theorem v318_ephemeral_points :
    let tag := hexBA "72"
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
    receiveEntry ByteArray.empty fixtureEphemeral (hexBA "72") = .invalidMeta ∧
    receiveEntry (metaV311.extract 0 1633) fixtureEphemeral (hexBA "72") = .invalidMeta ∧
    isProcessed (receiveEntry metaV311 fixtureEphemeral (hexBA "72")) = true := by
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
  let pq := vectorToByteArray (decapsInternal concreteNTTRingOps mlkem1024Encoding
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

/-- The ACVP expanded keys have the 1024 layout, including EK, H(EK), and the final z.
These checks do not claim that EK or its hash binds z. -/
theorem scanner_fixture_layout :
    ephemeral14.extract 33 1601 = ciphertext14 ∧
    ephemeral17.extract 33 1601 = ciphertext17 ∧
    dk14.size = 3168 ∧ dk17.size = 3168 ∧
    dk14.extract 1536 3104 = ek14 ∧ dk17.extract 1536 3104 = ek17 ∧
    dk14.extract 3104 3136 = PqStealth.Crypto.Keccak.sha3_256 ek14 ∧
    dk17.extract 3104 3136 = PqStealth.Crypto.Keccak.sha3_256 ek17 ∧
    dk14.extract 3136 3168 = hexBA "a5974575a6bf6092188d1ce6d9023abdd8d72be708d0d78323daa2417bc95c24" ∧
    dk17.extract 3136 3168 = hexBA "3343fe23c919babf3ed53d70464ce127b9df750e9f8b55d6be70e26494f696f7" := by
  native_decide

/-- V3-14 derives all secrets before the tag skip; the derived-tag control checks the actual address. -/
theorem v314_scanner :
    (derive meta14 dk14 viewing14 ephemeral14 metadata14).map (fun d =>
      decide (d.ssEc = hexBA
        "9110f8760a37d96052e3dcaf14862a147654f49f722cf213568ccef1eca2ec71") &&
      decide (d.ssPq = hexBA
        "5fb73bd81ac6b226b45d6d11f2c16e43cd072ba39f7cee52a3bf409fd17a839c") &&
      decide (d.ss = hexBA
        "19404ce3ef100375644132494d21954e4f72cfe2cf76aa915b8d4735c4b3ce18") &&
      decide (d.tag = hexBA "d5") &&
      decide (classify d metadata14
        (hexBA "6c8a8802a27f9790f4fe44e725ad31f761c56df6") = .tagSkip) &&
      decide ((stealth d).map Prod.snd =
        some (hexBA "6c8a8802a27f9790f4fe44e725ad31f761c56df6")) &&
      decide (classify d d.tag
        (hexBA "6c8a8802a27f9790f4fe44e725ad31f761c56df6") = .matched)) = some true := by
  native_decide

/-- V3-17 derives the key and address, matching the honest address but skipping the lie. -/
theorem v317_scanner :
    (derive meta17 dk17 viewing17 ephemeral17 metadata17).map (fun d =>
      decide (d.ssEc = hexBA
        "9110f8760a37d96052e3dcaf14862a147654f49f722cf213568ccef1eca2ec71") &&
      decide (d.ssPq = hexBA
        "91506f4450236174dcb806f20cff58cf9682fcafa08a86c49757763ecf9a5483") &&
      decide (d.ss = hexBA
        "849562c7fb2328bcc41ffa90b239ee68f146015a2338efbf83ac8f05243bd09c") &&
      decide (d.tag = hexBA "1d") &&
      decide (stealth d = some
        (hexBA "030d07dc749a0e02d6bf60c4f2745a570cdcf91a02878407be1170813fd12b1783",
         hexBA "502faa334a2fa7570b9b6d52f0b7ecc2468e521c")) &&
      decide (classify d metadata17
        (hexBA "502faa334a2fa7570b9b6d52f0b7ecc2468e521c") = .matched) &&
      decide (classify d metadata17
        (hexBA "05a8c8c8711e35f0e2ead12dad3a4eb124221f0f") = .addressSkip)) = some true := by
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
