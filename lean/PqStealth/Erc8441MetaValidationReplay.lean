import PqStealth.Erc8441EnvelopeReplay

/-!
# ERC-8441 meta-address validation vectors

These checks replay the V3-03 and V3-12 byte fixtures against a small
validation model. They do not establish soundness of a general secp256k1 point
decoder: the Euler criterion used below requires primality of the field modulus,
which is not proved here. Nor does this model validate the ML-KEM key bytes.
-/

namespace PqStealth.Erc8441.MetaValidationReplay

open PqStealth.Erc8441.VectorReplay

/-- The secp256k1 base-field modulus. -/
def fieldPrime : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f

/-- Interpret a byte string as an unsigned big-endian integer. -/
def bigEndian (bs : ByteArray) : Nat :=
  bs.data.foldl (fun n b => n * 256 + b.toNat) 0

/-- Square-and-multiply modulo a positive modulus, with logarithmic recursion depth. -/
def modularPower (p : Nat) (base exponent : Nat) : Nat := Id.run do
  let mut result := 1
  let mut factor := base % p
  let mut e := exponent
  while e > 0 do
    if e % 2 = 1 then result := result * factor % p
    factor := factor * factor % p
    e := e / 2
  return result

/-- Check the compressed-point tag, coordinate range and Euler criterion for a curve y-coordinate. -/
def validCompressedPoint (bytes : ByteArray) : Bool :=
  if bytes.size != 33 then false
  else if bytes[0]! != 2 && bytes[0]! != 3 then false
  else
    let x := bigEndian (bytes.extract 1 33)
    let rhs := (x * x % fieldPrime * x + 7) % fieldPrime
    x < fieldPrime && (rhs == 0 || modularPower fieldPrime rhs ((fieldPrime - 1) / 2) == 1)

/-- Check both compressed points and return the remaining 1184 bytes without validating the ML-KEM key. -/
def decodeMetaAddress (bytes : ByteArray) : Option (ByteArray × ByteArray × ByteArray) :=
  if bytes.size != 1250 then none
  else
    let spending := bytes.extract 0 33
    let viewing := bytes.extract 33 66
    if validCompressedPoint spending && validCompressedPoint viewing then
      some (spending, viewing, bytes.extract 66 1250)
    else none

/-- V3-03 rejects the fixture with its viewing-point tag changed from 0x02 to 0x05. -/
theorem v303_bad_tag :
    decodeMetaAddress (metaV311.extract 0 33 ++ hexBA "05" ++ metaV311.extract 34 1250) = none := by
  native_decide

/-- V3-12 rejects the fixture with its viewing point changed to tag 0x02 and x = 5. -/
theorem v312_nonpoint :
    decodeMetaAddress (metaV311.extract 0 33 ++
      hexBA "020000000000000000000000000000000000000000000000000000000000000005" ++
      metaV311.extract 66 1250) = none := by
  native_decide

/-- V3-12 accepts the unmodified positive-control fixture and preserves its three byte fields. -/
theorem v312_valid :
    decodeMetaAddress metaV311 =
      some (metaV311.extract 0 33, metaV311.extract 33 66, metaV311.extract 66 1250) := by
  native_decide

end PqStealth.Erc8441.MetaValidationReplay
