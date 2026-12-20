import PqStealth.Erc8441Concrete

/-! Shared byte-level helpers for replaying ERC-8441 published vectors. -/
namespace PqStealth.Erc8441.VectorReplay

open PqStealth.Crypto.Keccak

/-- Value of one ASCII hex digit (test-vector transport only). -/
def hexNibble (c : Char) : UInt8 :=
  if c.isDigit then (c.toNat - '0'.toNat).toUInt8
  else (c.toLower.toNat - 'a'.toNat + 10).toUInt8

/-- Decodes consecutive hex digit pairs into bytes. -/
def hexPairs : List Char → List UInt8
  | a :: b :: rest => (hexNibble a * 16 + hexNibble b) :: hexPairs rest
  | _ => []

/-- Decodes a hex string into a byte array (test-vector transport only). -/
def hexBA (s : String) : ByteArray := ByteArray.mk (hexPairs s.toList).toArray

/-- Accept exactly 128-byte seed envelopes and split spending, viewing, `d`, and `z`. -/
def parseSeed (b : ByteArray) : Option (ByteArray × ByteArray × ByteArray × ByteArray) :=
  if b.size = 128 then
    some (b.extract 0 32, b.extract 32 64, b.extract 64 96, b.extract 96 128)
  else none

/-- Accept exactly 1634-byte meta-address envelopes, splitting spending, viewing, and EK. -/
def parseMeta (b : ByteArray) : Option (ByteArray × ByteArray × ByteArray) :=
  if b.size = 1634 then
    some (b.extract 0 33, b.extract 33 66, b.extract 66 1634)
  else none

/-- Keccak-derived address from a 65-byte uncompressed point, checking width and prefix only. -/
def addressFromUncompressed (point : ByteArray) : Option ByteArray :=
  if point.size = 65 && point[0]?.getD 0 == 4 then
    some ((keccak256 (point.extract 1 point.size)).extract 12 32)
  else none

/-- Lowercase hexadecimal digit for a nibble. -/
def lowerHexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then '0'.toNat + n else 'a'.toNat + n - 10)

/-- Lowercase hexadecimal representation of bytes. -/
def lowerHex (bytes : ByteArray) : String :=
  String.ofList (bytes.data.toList.flatMap fun b =>
    [lowerHexDigit (b.toNat / 16), lowerHexDigit (b.toNat % 16)])

/-- EIP-55 checksum casing for a twenty-byte address. -/
def eip55 (address : ByteArray) : String := Id.run do
  let lowercase := lowerHex address
  let digest := keccak256 (PqStealth.Erc8441.asciiBytes lowercase)
  let mut result := "0x"
  for i in [0:lowercase.length] do
    let c := lowercase.toList[i]!
    let byte := digest[i / 2]!.toNat
    let nibble := if i % 2 = 0 then byte / 16 else byte % 16
    result := result.push (if nibble ≥ 8 then c.toUpper else c)
  return result

end PqStealth.Erc8441.VectorReplay
