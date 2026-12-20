import PqStealth.Erc8441ReplayBytes

/-! Executable secp256k1 arithmetic for ERC-8441 conformance replays.
This backend is independent of the formal curve development and is not constant-time. -/

namespace PqStealth.Erc8441.VectorReplay.Ec

open PqStealth.Erc8441

/-- An affine secp256k1 point. Public inputs should be obtained with `parseCompressed`. -/
structure Point where
  /-- Affine x-coordinate. -/
  x : Nat
  /-- Affine y-coordinate. -/
  y : Nat
  deriving DecidableEq, Repr

private def p : Nat := Secp256k1.p
private def n : Nat := Secp256k1.n
private def add (a b : Nat) : Nat := (a + b) % p
private def sub (a b : Nat) : Nat := (a + p - b % p) % p
private def mul (a b : Nat) : Nat := (a * b) % p

private def pow (a e : Nat) : Nat := Id.run do
  let mut base := a % p
  let mut exponent := e
  let mut result := 1
  for _ in [0:256] do
    if exponent % 2 = 1 then result := mul result base
    base := mul base base
    exponent := exponent / 2
  return result

/-- Parse a compressed SEC1 point, rejecting noncanonical coordinates and nonpoints. -/
def parseCompressed (bytes : ByteArray) : Option Point := do
  if bytes.size != 33 then none else
  let tag := bytes[0]!.toNat
  if tag != 2 && tag != 3 then none else
  let x := natOfBE (bytes.extract 1 33)
  if x ≥ p then none else
  let y2 := add (mul (mul x x) x) 7
  let root := pow y2 ((p + 1) / 4)
  if mul root root != y2 then none else
  let y := if root % 2 == tag % 2 then root else p - root
  if y ≥ p || y % 2 != tag % 2 then none else
  some ⟨x, y⟩

/-- Encode an affine point in compressed SEC1 form. -/
def compressed (point : Point) : ByteArray :=
  (ByteArray.empty.push (UInt8.ofNat (2 + point.y % 2))) ++ bytesBE point.x 32

/-- Encode an affine point in uncompressed SEC1 form. -/
def uncompressed (point : Point) : ByteArray :=
  (ByteArray.empty.push 4) ++ bytesBE point.x 32 ++ bytesBE point.y 32

/-- Standard secp256k1 generator. -/
def generator : Point :=
  ⟨0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798,
   0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8⟩

-- Jacobian coordinates represent (X/Z²,Y/Z³); Z=0 represents infinity.
private structure Jacobian where
  x : Nat
  y : Nat
  z : Nat

private def infinity : Jacobian := ⟨0, 1, 0⟩
private def project (a : Point) : Jacobian := ⟨a.x, a.y, 1⟩

private def double (a : Jacobian) : Jacobian := Id.run do
  if a.z == 0 || a.y == 0 then return infinity
  let yy := mul a.y a.y
  let s := mul 4 (mul a.x yy)
  let m := mul 3 (mul a.x a.x)
  let x := sub (mul m m) (mul 2 s)
  let y := sub (mul m (sub s x)) (mul 8 (mul yy yy))
  return ⟨x, y, mul 2 (mul a.y a.z)⟩

private def plus (a b : Jacobian) : Jacobian := Id.run do
  if a.z == 0 then return b
  if b.z == 0 then return a
  let z1z1 := mul a.z a.z
  let z2z2 := mul b.z b.z
  let u1 := mul a.x z2z2
  let u2 := mul b.x z1z1
  let s1 := mul a.y (mul b.z z2z2)
  let s2 := mul b.y (mul a.z z1z1)
  if u1 == u2 then
    if s1 == s2 then return double a else return infinity
  let h := sub u2 u1
  let r := sub s2 s1
  let hh := mul h h
  let hhh := mul h hh
  let v := mul u1 hh
  let x := sub (sub (mul r r) hhh) (mul 2 v)
  let y := sub (mul r (sub v x)) (mul s1 hhh)
  return ⟨x, y, mul h (mul a.z b.z)⟩

private def affine (a : Jacobian) : Option Point := do
  if a.z == 0 then none else
  let zi := pow a.z (p - 2)
  let zi2 := mul zi zi
  some ⟨mul a.x zi2, mul a.y (mul zi2 zi)⟩

/-- Add affine points; `none` is the group identity. -/
def pointAdd (a b : Point) : Option Point := affine (plus (project a) (project b))

/-- Multiply a checked, nonzero scalar by an affine point; invalid scalars are rejected. -/
def scalarMult (scalar : Nat) (point : Point) : Option Point := Id.run do
  if scalar == 0 || scalar ≥ n then return none
  let mut k := scalar
  let mut acc := infinity
  let mut base := project point
  for _ in [0:256] do
    if k % 2 == 1 then acc := plus acc base
    base := double base
    k := k / 2
  return affine acc

/-- Parse a 32-byte nonzero scalar, without reducing an invalid input. -/
def parseScalar (bytes : ByteArray) : Option Nat :=
  let k := natOfBE bytes
  if bytes.size == 32 && k > 0 && k < n then some k else none

/-- ECDH's 32-byte x-coordinate, with checked scalar and compressed point inputs. -/
def ecdhX (scalarBytes pointBytes : ByteArray) : Option ByteArray := do
  let k ← parseScalar scalarBytes
  let point ← parseCompressed pointBytes
  let shared ← scalarMult k point
  some (bytesBE shared.x 32)

/-- Derive the recipient scalar and point, rejecting zero after modular addition. -/
def stealthKey (spending : Nat) (ss : ByteArray) : Option (Nat × Point) := do
  if spending == 0 || spending ≥ n then none else
  let tweak ← offsetScalar ss
  let sk := (spending + tweak.val) % n
  let point ← scalarMult sk generator
  some (sk, point)

/-- V3-04 computes the ECDH shared point and serializes only its x-coordinate. -/
theorem v304_ecdh :
    ecdhX (hexBA "2222222222222222222222222222222222222222222222222222222222222222")
      (hexBA "023c72addb4fdf09af94f0c94d7fe92a386a7e70cf8a1d85916386bb2535c7b1b1") =
      some (hexBA "9110f8760a37d96052e3dcaf14862a147654f49f722cf213568ccef1eca2ec71") := by
  native_decide

/-- Compressed inputs enforce width, tag, canonical x, curve membership, and root parity. -/
theorem compressed_controls :
    parseCompressed (hexBA "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798") =
      some generator ∧
    (parseCompressed (hexBA "0379be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798")).map
      compressed = some (hexBA "0379be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798") ∧
    parseCompressed (hexBA "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f817") = none ∧
    parseCompressed (hexBA "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f8179800") = none ∧
    parseCompressed (hexBA "0579be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798") = none ∧
    parseCompressed (hexBA "02fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f") = none ∧
    parseCompressed (hexBA "020000000000000000000000000000000000000000000000000000000000000005") = none := by
  native_decide

/-- Scalar parsing rejects zero, the group order, and incorrectly sized encodings. -/
theorem scalar_controls :
    parseScalar (bytesBE 0 32) = none ∧
    parseScalar (bytesBE Secp256k1.n 32) = none ∧
    parseScalar (bytesBE 1 31) = none ∧
    parseScalar (bytesBE 1 32) = some 1 ∧
    scalarMult 1 generator = some generator ∧
    scalarMult (Secp256k1.n - 1) generator =
      some ⟨generator.x, Secp256k1.p - generator.y⟩ := by
  native_decide

/-- V3-16 checks the actual offset, both keypairs, address, and public-key addition. -/
theorem v316_stealth_keypairs :
    let ss := hexBA "7ae80633e684e840812f564d69fee6e33e61b213a7d48c83f52920b40745ccf6"
    let spending := 0x1111111111111111111111111111111111111111111111111111111111111111
    let spk := hexBA "034f355bdcb7cc0af728ef3cceb9615d90684bb5b2ca5f859ab0f0b704075871aa"
    (offsetScalar ss).map (fun t => bytesBE t.val 32) =
      some (hexBA "c501747dcccfa828e8054d1a984a5532b811b637de79935b74a499eb353a1c4f") ∧
    (do let (sk, pk) ← stealthKey spending ss
        let input ← parseCompressed spk
        let tweak ← offsetScalar ss
        let tweakPoint ← scalarMult tweak.val generator
        let sum ← pointAdd input tweakPoint
        let address ← addressFromUncompressed (uncompressed pk)
        pure (bytesBE sk 32, compressed pk, address, compressed sum,
          (scalarMult spending generator).map compressed)) =
      some (hexBA "d612858edde0b939f9165e2ba95b6643c922c748ef8aa46c85b5aafc464b2d60",
        hexBA "029941deafc792c5eb388cc67340915f641ab29bff4c4ca0858254d14035e613f5",
        hexBA "1c41f46a98415cd7d6db5d3dc110f658ab04ef22",
        hexBA "029941deafc792c5eb388cc67340915f641ab29bff4c4ca0858254d14035e613f5",
        some spk) ∧
    (stealthKey (Secp256k1.n - 1) ss).map (fun (sk, pk) => (bytesBE sk 32, compressed pk)) =
      some (hexBA "c501747dcccfa828e8054d1a984a5532b811b637de79935b74a499eb353a1c4e",
        hexBA "0355f5b492e9e4027df3f060d250eb4c08cbef171d74c319ce436c6171a3a8d527") := by
  native_decide

end PqStealth.Erc8441.VectorReplay.Ec
