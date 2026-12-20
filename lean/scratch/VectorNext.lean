import PqStealth.Erc8441VectorReplay

/-! Full V3-13 address and EIP-55 replay from the published uncompressed point. -/

namespace PqStealth.Erc8441.VectorNext

open PqStealth.Erc8441.VectorReplay PqStealth.Crypto.Keccak

/-- The Ethereum address is the final twenty bytes of Keccak over the uncompressed point without its prefix. -/
def addressFromUncompressed (point : ByteArray) : ByteArray :=
  ((keccak256 (point.extract 1 point.size)).extract 12 32)

/-- The lowercase hexadecimal digit for a nibble. -/
def lowerHexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then '0'.toNat + n else 'a'.toNat + n - 10)

/-- Lowercase hexadecimal representation of bytes. -/
def lowerHex (bytes : ByteArray) : String :=
  String.ofList (bytes.data.toList.flatMap fun b =>
    [lowerHexDigit (b.toNat / 16), lowerHexDigit (b.toNat % 16)])

/-- EIP-55 checksum casing of a twenty-byte address. -/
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

/-- V3-13 derives the exact twenty-byte address and EIP-55 rendering from its supplied point. -/
theorem v313_full_address :
    let point := hexBA "049941deafc792c5eb388cc67340915f641ab29bff4c4ca0858254d14035e613f58b23892ee88f15989458410af6a706ca87c1571f3e368160aab09ccbf809dee8"
    addressFromUncompressed point = hexBA "1c41f46a98415cd7d6db5d3dc110f658ab04ef22" ∧
      eip55 (addressFromUncompressed point) = "0x1c41F46a98415CD7d6dB5d3dc110F658AB04ef22" := by
  native_decide

end PqStealth.Erc8441.VectorNext
