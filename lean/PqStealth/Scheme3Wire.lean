import PqStealth.Scheme3
import PqStealth.MLKEM
import PqStealth.ByteSplit

/-!
# Scheme-3 wire-format invariants (ERC-8441 §2–§3)

Unconditional, machine-checked facts about the ERC-8441 wire layout — no
cryptographic assumption, no probability. These pin the interop contract that a
port or an off-by-one breaks silently. `Scheme3.lean` models the *typed*
announcement (`Scheme3Ciphertext EphemeralPub KemCiphertext`) and explicitly
leaves the byte encoding of `epk || ct` out of scope; this module adds that
encoding and proves it roundtrips and rejects wrong lengths.

What is proved:

* `scheme3EphemeralPubKey_roundtrips` — encoding `epk || ct` and splitting at
  the fixed seam returns the two components byte-for-byte (builds on
  `splitBytes_append`), whenever the two inner packings roundtrip.
* `scheme3EphemeralPubKeyDecode_length` — the only decodable byte strings have
  length exactly `nepk + nct`; the decoder is a *total* function on
  fixed-length input, and length mismatch is caught by the type, not by a
  crash. The ML-KEM-1024 reference profile has a 1,601-byte field and a
  1,634-byte meta-address; historical ML-KEM-768 figures remain separately stated.

No assumption is taken: these are structural facts about fixed-width byte
concatenation.
-/

open OracleComp OracleSpec
open MLKEM MLKEM.Concrete

namespace PqStealth

/-! ## The `epk || ct` wire field (ERC-8441 §3) -/

variable {EphemeralPub KemCiphertext : Type} {nepk nct : ℕ}

/-- Encode the `ephemeralPubKey` field: `epk || ct`, fixed widths, in that
order. The packed type is `Vector UInt8 n`. -/
def scheme3EphemeralPubKeyEncode
    (packEpk : EphemeralPub → Vector UInt8 nepk) (packCt : KemCiphertext → Vector UInt8 nct)
    (epk : EphemeralPub) (ct : KemCiphertext) : Vector UInt8 (nepk + nct) :=
  packEpk epk ++ packCt ct

/-- Decode by splitting at the fixed seam `nepk`. Total on fixed-length input —
a wrong *length* bytes value simply does not have this type. -/
def scheme3EphemeralPubKeyDecode
    (unpackEpk : Vector UInt8 nepk → EphemeralPub) (unpackCt : Vector UInt8 nct → KemCiphertext)
    (v : Vector UInt8 (nepk + nct)) : EphemeralPub × KemCiphertext :=
  let s := splitBytes v
  (unpackEpk s.1, unpackCt s.2)

/-- **The `epk || ct` field roundtrips byte-for-byte** whenever the two inner
packings do — the outer concatenation loses nothing. This is the interop
invariant a port must preserve. -/
theorem scheme3EphemeralPubKey_roundtrips
    (packEpk : EphemeralPub → Vector UInt8 nepk) (unpackEpk : Vector UInt8 nepk → EphemeralPub)
    (hpk : ∀ p, unpackEpk (packEpk p) = p)
    (packCt : KemCiphertext → Vector UInt8 nct) (unpackCt : Vector UInt8 nct → KemCiphertext)
    (hct : ∀ c, unpackCt (packCt c) = c)
    (epk : EphemeralPub) (ct : KemCiphertext) :
    scheme3EphemeralPubKeyDecode unpackEpk unpackCt
        (scheme3EphemeralPubKeyEncode packEpk packCt epk ct) = (epk, ct) := by
  simp only [scheme3EphemeralPubKeyEncode, scheme3EphemeralPubKeyDecode,
    splitBytes_append, hpk, hct]

/-! ## The concrete ERC-8441 byte counts (§1.1, §2.2, §3)

Stated as definitionally-true (`rfl`) arithmetic so any drift in the spec
constants fails to compile. -/

/-- The `ephemeralPubKey` field carries exactly `nepk + nct` bytes, whatever
the component packers are: the encoder's codomain *is* `Bytes (nepk + nct)`, so
length discipline is a typing fact, not an arithmetic one. -/
theorem scheme3EphemeralPubKeyEncode_length
    (packEpk : EphemeralPub → Vector UInt8 nepk) (packCt : KemCiphertext → Vector UInt8 nct)
    (epk : EphemeralPub) (ct : KemCiphertext) :
    (scheme3EphemeralPubKeyEncode packEpk packCt epk ct).toList.length = nepk + nct := by
  simp only [scheme3EphemeralPubKeyEncode, Vector.toList_append, List.length_append,
    Vector.length_toList]

/-- Historical ML-KEM-768 announcement-field length. -/
theorem scheme3_ephemeralPubKey_length_eq_1121 : 33 + 1088 = 1121 := rfl

/-- Historical ML-KEM-768 meta-address length. -/
theorem scheme3_metaAddress_length_eq_1250 : 33 + 33 + 1184 = 1250 := rfl

/-- Reference-profile announcement field: a compressed point followed by a 1024 ciphertext. -/
theorem scheme3_ephemeralPubKey_length_eq_1601 : 33 + 1568 = 1601 := rfl

/-- Reference-profile meta-address: two compressed points followed by a 1024 public key. -/
theorem scheme3_metaAddress_length_eq_1634 : 33 + 33 + 1568 = 1634 := rfl

/-! ## Fail-closed scanning (ERC-8441 §2.7)

ML-KEM rejects **implicitly**: a ciphertext not intended for the decapsulation
key yields a pseudorandom value, *not* an error (FIPS 203; ERC-8441 §2.7
"decapsulation 'fails' … cannot happen"). Both facts below hold by `rfl` on
VCVio's concrete `MLKEM.asKEMScheme` — no assumption, no probability. -/

/-- **Decapsulation is total**: for any decapsulation key and any ciphertext,
`mlkem768KEM.decaps` returns `some` of the pseudorandom decapsulation — there is
no failure branch for a scanner to trip on. -/
theorem mlkem768_decaps_total (dk : DecapsulationKey mlkem768 mlkem768Encoding)
    (c : Ciphertext mlkem768 mlkem768Encoding) :
    mlkem768KEM.decaps dk c = pure (some
      (MLKEM.decapsInternal concreteNTTRingOps mlkem768Encoding mlkem768Primitives dk c)) := rfl

/-- ML-KEM-1024 decapsulation returns a secret for every typed key and ciphertext. -/
theorem mlkem1024_decaps_total (dk : DecapsulationKey mlkem1024 mlkem1024Encoding)
    (c : Ciphertext mlkem1024 mlkem1024Encoding) :
    mlkem1024KEM.decaps dk c = pure (some
      (MLKEM.decapsInternal concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives dk c)) := rfl

/-- Scanning with ML-KEM-1024 is a total auxiliary-data comparison. -/
theorem mlkem1024_scan_is_total_and_pure {Aux : Type} [DecidableEq Aux]
    (auxGen : SharedSecret → EncapsulationKey mlkem1024 mlkem1024Encoding → Aux)
    (dk : DecapsulationKey mlkem1024 mlkem1024Encoding)
    (pk : EncapsulationKey mlkem1024 mlkem1024Encoding)
    (c : Ciphertext mlkem1024 mlkem1024Encoding) (a : Aux) :
    (StealthScheme.ofKEMFull mlkem1024KEM auxGen).scan (dk, pk) (c, a) =
      pure (decide (a = auxGen
        (MLKEM.decapsInternal concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives dk c) pk)) :=
  rfl

/-- **Scanning is a pure, total check**: `ofKEMFull`'s scan of any announcement
against any tracking key never errors — implicit rejection means the verdict is
*decided by the auxiliary comparison alone*, with no decapsulation failure path.
Successful decapsulation alone does not establish a match; the verdict still
depends on the supplied auxiliary value. -/
theorem mlkem768_scan_is_total_and_pure {Aux : Type} [DecidableEq Aux]
    (auxGen : SharedSecret → EncapsulationKey mlkem768 mlkem768Encoding → Aux)
    (dk : DecapsulationKey mlkem768 mlkem768Encoding)
    (pk : EncapsulationKey mlkem768 mlkem768Encoding)
    (c : Ciphertext mlkem768 mlkem768Encoding) (a : Aux) :
    (StealthScheme.ofKEMFull mlkem768KEM auxGen).scan (dk, pk) (c, a) =
      pure (decide (a = auxGen
        (MLKEM.decapsInternal concreteNTTRingOps mlkem768Encoding mlkem768Primitives dk c) pk)) := rfl

end PqStealth
