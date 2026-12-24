import PqStealth.Erc8441.Secp256k1Sec2
import PqStealth.Erc8441.Erc8441VectorReplay
import PqStealth.Erc8441.Scheme3Secp256k1Concrete

/-!
# Replay of the ERC-8441 point-codec vectors (section 2)

Runs `decompressPoint`, `compressPoint` and `ethAddress` on the pinned fixtures in
`python/erc8441_ref/data/1024/section-2.json`. The codec proofs in `Secp256k1Codec` hold for any
self-consistent encoding; these rows pin the encoding itself (tag byte, `x ‖ y` order, the
`[12..32]` address slice, and the parity of the decoded `y`).

* V3-12 (point validation only): `02 00..05` (x = 5, `x³ + 7` a non-residue) is rejected; the
  valid `viewing_pk_ec` is accepted. The fixture's outcome is a meta-address decode, which is not
  replayed (no meta-address decoder exists).
* V3-13 and V3-16: the compressed `stealth_pk` decodes to the fixture's uncompressed `x ‖ y`,
  re-encodes to itself, and has the fixture's address; `offsetScalar ss` is `H_ss`.
* V3-03 and V3-18 (point validation only): tags `0x05`, `0x04` and `0x00`, `x = 5` and
  `x = p + 1` are rejected; the honest `epk` and the registered `spending_pk` are accepted. The
  meta-address outcome of V3-03 and the scanner outcome of V3-18 are not replayed.
* V3-16 and V3-04 on the capstone's definitions: `erc8441StealthAddress` (the address
  `erc8441_scheme3_mlkem1024_unlinkAdvantage_le` publishes) of `spending_pk` and `ss` is the
  fixture's address, and `xCoordBytes` (the capstone's `f`) of `esk • viewing_pk_ec`, with the
  scalar in `ZMod n`, is the fixture's `ss_ec`.
* V3-16 (scalar multiplication): `stealth_pk = spending_pk + H(ss)·G`; `spending_sk·G` is
  `spending_pk`; `stealth_sk = (spending_sk + H(ss)) mod n` and `stealth_sk·G` is `stealth_pk`,
  for both the main and the `near_n` keys.
* V3-04: `ss_ec` is the `x` coordinate of `esk·viewing_pk_ec`.

Every row is checked by `decide +kernel`, including the hash (keccak256, SHA-256) and
scalar-multiplication rows, so none carries a native axiom and all are axiom-guarded. Each
scalar-multiplication row is evaluated on `Secp256k1ScalarMul`'s coordinate arithmetic and then
carried to Mathlib's `+` and `•` by its bridge theorems. The Mathlib-level rows use the proved
SEC 2 facts of `Secp256k1Sec2` (`Secp256k1.p_prime`, `secp256k1_pointOrderDividesN`) and take no
hypotheses.

## References

* [SEC2]: the secp256k1 facts that the Mathlib-level rows use, proved in `Secp256k1Sec2`.
-/

namespace PqStealth.Erc8441.CodecVectors

open PqStealth.Erc8441 PqStealth.Erc8441.VectorReplay

/-- A 33-byte hex string as a fixed-width vector (test-vector transport only). -/
def vec33 (s : String) : Option (Vector UInt8 33) :=
  let b := hexBA s
  if h : b.data.size = 33 then some ⟨b.data, h⟩ else none

/-- `uncompressed(P)[1..65]`, which is `x ‖ y` (test-vector transport only). -/
def xyBytes : Secp256k1Point → ByteArray
  | .zero => .empty
  | .some x y _ => fpBytes x ++ fpBytes y

/-- Decode a hex string as a compressed point. -/
def decodeHex (s : String) : Option Secp256k1Point := (vec33 s).bind decompressPoint

/-! ## Decoder acceptance and rejection (kernel-checked) -/

/-- V3-12: the 33-byte non-point `02 00..05` is rejected. -/
theorem v312_nonpoint_rejected :
    (decodeHex "020000000000000000000000000000000000000000000000000000000000000005").isSome
      = false := by
  decide +kernel

/-- V3-12: the valid `viewing_pk_ec` is accepted. -/
theorem v312_valid_accepted :
    (decodeHex "023c72addb4fdf09af94f0c94d7fe92a386a7e70cf8a1d85916386bb2535c7b1b1").isSome
      = true := by
  decide +kernel

/-- V3-03: the `viewing_pk_ec` with tag `0x05` is rejected; the `spending_pk` is accepted. -/
theorem v303_points :
    (decodeHex "053c72addb4fdf09af94f0c94d7fe92a386a7e70cf8a1d85916386bb2535c7b1b1").isSome
      = false ∧
    (decodeHex "034f355bdcb7cc0af728ef3cceb9615d90684bb5b2ca5f859ab0f0b704075871aa").isSome
      = true := by
  decide +kernel

/-- V3-18: each malformed `epk` (tags `0x05`, `0x04`, `0x00`; `x = 5`; `x = p + 1`) is rejected,
and the honest `epk` is accepted. The 33-byte points are the leading bytes of the fixture's
`ephemeralPubKey` values. -/
theorem v318_epk :
    -- fixture-slice
    (decodeHex "05466d7fcae563e5cb09a0d1870bb580344804617879a14949cf22285f1bae3f27").isSome
      = false ∧
    -- fixture-slice
    (decodeHex "04466d7fcae563e5cb09a0d1870bb580344804617879a14949cf22285f1bae3f27").isSome
      = false ∧
    -- fixture-slice
    (decodeHex "00466d7fcae563e5cb09a0d1870bb580344804617879a14949cf22285f1bae3f27").isSome
      = false ∧
    (decodeHex "020000000000000000000000000000000000000000000000000000000000000005").isSome
      = false ∧
    -- fixture-slice
    (decodeHex "02fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc30").isSome
      = false ∧
    (decodeHex "02466d7fcae563e5cb09a0d1870bb580344804617879a14949cf22285f1bae3f27").isSome
      = true := by
  decide +kernel

/-- V3-13: the compressed `stealth_pk` decodes to the fixture's `x ‖ y` (the uncompressed
encoding without its `0x04` prefix) and re-encodes to itself. -/
theorem v313_decode_uncompressed :
    (decodeHex "02f9a19084947b2e9d7ff76e2fe04657f7add01b6816cf5cf904064459e2d677df").map xyBytes
      -- fixture-slice: `x ‖ y` of the uncompressed encoding
      = some (hexBA ("f9a19084947b2e9d7ff76e2fe04657f7add01b6816cf5cf904064459e2d677df" ++
          "b51f7b778392cdab010c0343e28b4f4cb7eb5d2f58e69f2ec254ae4ae26e8262")) ∧
    (decodeHex "02f9a19084947b2e9d7ff76e2fe04657f7add01b6816cf5cf904064459e2d677df").map
        compressPoint
      = vec33 "02f9a19084947b2e9d7ff76e2fe04657f7add01b6816cf5cf904064459e2d677df" := by
  decide +kernel

/-! ## Hash rows (kernel-checked) -/

/-- V3-13: the address of `stealth_pk` is `keccak256(x ‖ y)[12..32]`. -/
theorem v313_address :
    (decodeHex "02f9a19084947b2e9d7ff76e2fe04657f7add01b6816cf5cf904064459e2d677df").map ethAddress
      = some (hexBA "ab406ee684c8c7c1df9bc48f1704a1de3cc0b5b7") := by
  decide +kernel

/-- V3-16: `H(ss)` is the fixture's `H_ss`, and the fixture's `stealth_pk` has the fixture's
address. The `near_n` `stealth_pk` is a valid point. -/
theorem v316_offset_and_address :
    (offsetScalar (hexBA "36d2e223ec5427f889e1fb976edd11fd0643fbdcb005305c31c3372a466a4a8b")).map
        (fun t => bytesBE t.val 32)
      = some (hexBA "77a1eb0808fc3ffc86822d9e2515e1554f4b3304208bf3f54a72d46c424f89b7") ∧
    (decodeHex "02f9a19084947b2e9d7ff76e2fe04657f7add01b6816cf5cf904064459e2d677df").map ethAddress
      = some (hexBA "ab406ee684c8c7c1df9bc48f1704a1de3cc0b5b7") ∧
    (decodeHex "0338f3a09c2609a94bd98e9fb192ef4c1956d86f88fb30180ce6404f19c22fe080").isSome
      = true := by
  decide +kernel

/-! ## Scalar multiplication (kernel-checked on coordinates, bridged to Mathlib) -/

/-- `stealth_pk` of V3-16, compressed. -/
def stealthPkV316 : String := "02f9a19084947b2e9d7ff76e2fe04657f7add01b6816cf5cf904064459e2d677df"

/-- `spending_pk` of V3-16, compressed. -/
def spendingPkV316 : String := "034f355bdcb7cc0af728ef3cceb9615d90684bb5b2ca5f859ab0f0b704075871aa"

/-- `ss` of V3-16. -/
def ssV316 : ByteArray := hexBA "36d2e223ec5427f889e1fb976edd11fd0643fbdcb005305c31c3372a466a4a8b"

/-- `viewing_pk_ec` of V3-04, compressed. -/
def viewingPkV304 : String := "023c72addb4fdf09af94f0c94d7fe92a386a7e70cf8a1d85916386bb2535c7b1b1"

/-- V3-16 on coordinates: `spending_pk + H(ss)·G` is `stealth_pk`. -/
theorem v316_stealth_pk_coords :
    (decodeHex spendingPkV316).bind
        (fun S => (offsetScalar ssV316).map fun t => addC (toXY S) (mulC t.val (toXY generator)))
      = (decodeHex stealthPkV316).map toXY := by
  decide +kernel

/-- V3-16 on coordinates: the secret keys and their public keys. -/
theorem v316_key_pairs_coords :
    some (mulC 0x1111111111111111111111111111111111111111111111111111111111111111
        (toXY generator)) = (decodeHex spendingPkV316).map toXY ∧
    (offsetScalar ssV316).map
        (fun t => (0x1111111111111111111111111111111111111111111111111111111111111111 + t.val) %
          Secp256k1.n)
      = some 0x88b2fc191a0d510d97933eaf3626f266605c4415319d05065b83e57d53609ac8 ∧
    some (mulC 0x88b2fc191a0d510d97933eaf3626f266605c4415319d05065b83e57d53609ac8
        (toXY generator)) = (decodeHex stealthPkV316).map toXY ∧
    (offsetScalar ssV316).map
        (fun t => (0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364140 + t.val) %
          Secp256k1.n)
      = some 0x77a1eb0808fc3ffc86822d9e2515e1554f4b3304208bf3f54a72d46c424f89b6 ∧
    some (mulC 0x77a1eb0808fc3ffc86822d9e2515e1554f4b3304208bf3f54a72d46c424f89b6
        (toXY generator))
      = (decodeHex "0338f3a09c2609a94bd98e9fb192ef4c1956d86f88fb30180ce6404f19c22fe080").map
          toXY := by
  decide +kernel

/-- V3-04 on coordinates: `ss_ec` is the `x` coordinate of `esk·viewing_pk_ec`. -/
theorem v304_ecdh_coords :
    (decodeHex viewingPkV304).map
        (fun V => xBytesC
          (mulC 0x2222222222222222222222222222222222222222222222222222222222222222 (toXY V)))
      = some (some (hexBA "9110f8760a37d96052e3dcaf14862a147654f49f722cf213568ccef1eca2ec71")) := by
  decide +kernel

/-- **V3-16, additive tweak.** With Mathlib's group law, `spending_pk + H(ss)·G` is the fixture's
`stealth_pk`. -/
theorem v316_stealth_pk :
    letI := pointGroup Secp256k1.p_prime
    (decodeHex spendingPkV316).bind
        (fun S => (offsetScalar ssV316).map fun t => S + t.val • generator)
      = decodeHex stealthPkV316 := by
  let _ := pointGroup Secp256k1.p_prime
  apply eq_of_map_toXY
  refine Eq.trans ?_ v316_stealth_pk_coords
  rcases decodeHex spendingPkV316 with _ | S
  · rfl
  · rcases offsetScalar ssV316 with _ | t
    · rfl
    · show some (toXY (S + t.val • generator)) = some (addC (toXY S) (mulC t.val (toXY generator)))
      rw [toXY_add Secp256k1.p_prime, toXY_nsmul Secp256k1.p_prime _ (lt_trans t.isLt (by decide))]

/-- **V3-16, key pair.** With Mathlib's group law, `stealth_sk·G` is the fixture's `stealth_pk`
and `spending_sk·G` is its `spending_pk`. -/
theorem v316_key_pairs :
    letI := pointGroup Secp256k1.p_prime
    some ((0x1111111111111111111111111111111111111111111111111111111111111111 : Nat) • generator)
      = decodeHex spendingPkV316 ∧
    some ((0x88b2fc191a0d510d97933eaf3626f266605c4415319d05065b83e57d53609ac8 : Nat) • generator)
      = decodeHex stealthPkV316 := by
  let _ := pointGroup Secp256k1.p_prime
  obtain ⟨h1, -, h3, -, -⟩ := v316_key_pairs_coords
  refine ⟨eq_of_map_toXY ?_, eq_of_map_toXY ?_⟩
  · refine Eq.trans ?_ h1
    show some (toXY _) = _
    rw [toXY_nsmul Secp256k1.p_prime _ (by decide)]
  · refine Eq.trans ?_ h3
    show some (toXY _) = _
    rw [toXY_nsmul Secp256k1.p_prime _ (by decide)]

/-- **V3-04, ECDH.** With Mathlib's group law, `ss_ec` is the 32-byte `x` coordinate of
`esk·viewing_pk_ec`. -/
theorem v304_ecdh :
    letI := pointGroup Secp256k1.p_prime
    (decodeHex viewingPkV304).map
        (fun V => xBytesC
          (toXY ((0x2222222222222222222222222222222222222222222222222222222222222222 : Nat) • V)))
      = some (some (hexBA "9110f8760a37d96052e3dcaf14862a147654f49f722cf213568ccef1eca2ec71")) := by
  let _ := pointGroup Secp256k1.p_prime
  refine Eq.trans ?_ v304_ecdh_coords
  rcases decodeHex viewingPkV304 with _ | V
  · show (none : Option (Option ByteArray)) = none
    rfl
  · show some (xBytesC (toXY _)) = some (xBytesC _)
    rw [toXY_nsmul Secp256k1.p_prime _ (by decide)]

/-- V3-16's `ss` as an ML-KEM shared secret. -/
def ssVecV316 : MLKEM.SharedSecret := ⟨ssV316.data, by decide +kernel⟩

/-- **V3-16 on the capstone's own definition.** `erc8441StealthAddress`, the address the
`erc8441_scheme3_mlkem1024_unlinkAdvantage_le` game publishes, gives the fixture's address for
the fixture's `spending_pk` and `ss`. -/
theorem v316_erc8441StealthAddress :
    (decodeHex spendingPkV316).map
        (fun S => erc8441StealthAddress Secp256k1.p_prime secp256k1_pointOrderDividesN S ssVecV316)
      = some (hexBA "ab406ee684c8c7c1df9bc48f1704a1de3cc0b5b7") := by
  let _ := pointGroup Secp256k1.p_prime
  let _ := scalarModule Secp256k1.p_prime secp256k1_pointOrderDividesN
  have hpk : (decodeHex spendingPkV316).bind
      (fun S => (offsetScalar ssV316).map fun t => S + t.val • generator)
      = decodeHex stealthPkV316 := v316_stealth_pk
  have haddr : (decodeHex stealthPkV316).map ethAddress
      = some (hexBA "ab406ee684c8c7c1df9bc48f1704a1de3cc0b5b7") := v313_address
  rw [← hpk] at haddr
  cases hS : decodeHex spendingPkV316 with
  | none =>
    rw [hS] at haddr
    cases haddr
  | some S =>
    rw [hS] at haddr
    cases ht : offsetScalar ssV316 with
    | none =>
      rw [ht] at haddr
      cases haddr
    | some t =>
      rw [ht] at haddr
      rw [← haddr]
      show some (ethAddress (S + offsetTotal vecToByteArray ssVecV316 • generator))
        = some (ethAddress (S + t.val • generator))
      rw [offsetTotal_of_offsetScalar_eq_some vecToByteArray
        (show offsetScalar (vecToByteArray ssVecV316) = some t from ht), Nat.cast_smul_eq_nsmul]

/-- `xCoordBytes` agrees with the replay's `x`-coordinate reading wherever the latter is
defined. -/
theorem vecToByteArray_xCoordBytes_of_xBytesC {P : Secp256k1Point} {b : ByteArray}
    (h : xBytesC (toXY P) = some b) : vecToByteArray (xCoordBytes P) = b := by
  cases P with
  | zero => cases h
  | some x y hxy =>
    cases h
    rfl

/-- **V3-04 on the capstone's own definition.** `xCoordBytes (esk • viewing_pk_ec)`, with the
scalar in `ZMod n` as `secp256k1KEM` computes `f (r • pk)`, is the fixture's `ss_ec`. -/
theorem v304_xCoordBytes :
    letI := pointGroup Secp256k1.p_prime
    letI := scalarModule Secp256k1.p_prime secp256k1_pointOrderDividesN
    (decodeHex viewingPkV304).map
        (fun V => vecToByteArray (xCoordBytes
          (((0x2222222222222222222222222222222222222222222222222222222222222222 : Nat) :
            ZMod Secp256k1.n) • V)))
      = some (hexBA "9110f8760a37d96052e3dcaf14862a147654f49f722cf213568ccef1eca2ec71") := by
  let _ := pointGroup Secp256k1.p_prime
  let _ := scalarModule Secp256k1.p_prime secp256k1_pointOrderDividesN
  have h := v304_ecdh
  cases hV : decodeHex viewingPkV304 with
  | none =>
    rw [hV] at h
    cases h
  | some V =>
    rw [hV] at h
    have h' : xBytesC (toXY
        ((0x2222222222222222222222222222222222222222222222222222222222222222 : Nat) • V))
        = some (hexBA "9110f8760a37d96052e3dcaf14862a147654f49f722cf213568ccef1eca2ec71") :=
      Option.some.inj h
    show some (vecToByteArray (xCoordBytes
      (((0x2222222222222222222222222222222222222222222222222222222222222222 : Nat) :
        ZMod Secp256k1.n) • V))) = _
    rw [Nat.cast_smul_eq_nsmul, vecToByteArray_xCoordBytes_of_xBytesC h']

end PqStealth.Erc8441.CodecVectors
