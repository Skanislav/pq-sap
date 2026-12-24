import PqStealth.Foundations.ByteSplit
import PqStealth.KEM.KEMAnonymity.StealthScheme
import PqStealth.MLKEM.MLKEM
import PqStealth.Scheme.Scheme3

/-!
# Scheme-3 wire-format invariants (ML-KEM-1024 profile)

The active repository target binds explicit schemeId 3 announcements to the
ML-KEM-1024 profile of ERC-8441 (ethereum/ERCs `c5fab622`, 2026-12-22); these
facts are not claims of wire conformance or deployed behavior. Dispatch is by the explicit profile, never by
payload length.

`Scheme3.lean` models the typed announcement. This module adds fixed-width
packing facts. Its decoder is total only on values of the fixed-length vector
type; rejecting wrong-length bytes is a surrounding parse/type boundary, not a
rejection proved by this decoder. These are structural byte-layout facts, not
claims about KEM correctness or security.

## Main definitions

* `PqStealth.scheme3EphemeralPubKeyEncode`: packs the fixed-width ephemeral public key followed by
  the KEM ciphertext

## Main statements

* `PqStealth.mlkem768_decaps_total`: legacy ML-KEM-768 decapsulation returns `pure (some k)` for
  every key `dk` and ciphertext `c`
-/

open OracleComp OracleSpec
open MLKEM MLKEM.Concrete

namespace PqStealth

/-! ## The `epk || ct` wire field -/

variable {EphemeralPub KemCiphertext : Type} {nepk nct : ℕ}

/-- Packs the fixed-width ephemeral public key followed by the KEM ciphertext. -/
def scheme3EphemeralPubKeyEncode
    (packEpk : EphemeralPub → Vector UInt8 nepk) (packCt : KemCiphertext → Vector UInt8 nct)
    (epk : EphemeralPub) (ct : KemCiphertext) : Vector UInt8 (nepk + nct) :=
  packEpk epk ++ packCt ct

/-- Decodes a fixed-width `epk || ct` vector using the matching unpackers. -/
def scheme3EphemeralPubKeyDecode
    (unpackEpk : Vector UInt8 nepk → EphemeralPub) (unpackCt : Vector UInt8 nct → KemCiphertext)
    (v : Vector UInt8 (nepk + nct)) : EphemeralPub × KemCiphertext :=
  let s := splitBytes v
  (unpackEpk s.1, unpackCt s.2)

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

theorem scheme3EphemeralPubKeyEncode_length
    (packEpk : EphemeralPub → Vector UInt8 nepk) (packCt : KemCiphertext → Vector UInt8 nct)
    (epk : EphemeralPub) (ct : KemCiphertext) :
    (scheme3EphemeralPubKeyEncode packEpk packCt epk ct).toList.length = nepk + nct := by
  simp only [scheme3EphemeralPubKeyEncode, Vector.toList_append, List.length_append,
    Vector.length_toList]

/-! ## Active ML-KEM-1024 target byte counts -/

theorem scheme3_ephemeralPubKey_length_eq_1601 : 33 + 1568 = 1601 := rfl

theorem scheme3_metaAddress_length_eq_1634 : 33 + 33 + 1568 = 1634 := rfl

theorem scheme3_mlkem1024_sizes :
    (MLKEM.Params.publicKeyBytes mlkem1024,
      MLKEM.Params.secretKeyBytes mlkem1024,
      MLKEM.Params.ciphertextBytes mlkem1024) = (1568, 3168, 1568) := rfl

/-! The following concrete decapsulation facts are retained only as
ML-KEM-768 legacy/reference facts; they are not the active schemeId-3 profile. -/

/-- Legacy ML-KEM-768 decapsulation returns `pure (some k)` for every key `dk` and ciphertext `c`,
where `k` is `MLKEM.decapsInternal` on `dk` and `c`. -/
theorem mlkem768_decaps_total (dk : DecapsulationKey mlkem768 mlkem768Encoding)
    (c : Ciphertext mlkem768 mlkem768Encoding) :
    mlkem768KEM.decaps dk c = pure (some
      (MLKEM.decapsInternal concreteNTTRingOps mlkem768Encoding mlkem768Primitives dk c)) := rfl

theorem mlkem768_scan_is_total_and_pure {Aux : Type} [DecidableEq Aux]
    (auxGen : SharedSecret → EncapsulationKey mlkem768 mlkem768Encoding → Aux)
    (dk : DecapsulationKey mlkem768 mlkem768Encoding)
    (pk : EncapsulationKey mlkem768 mlkem768Encoding)
    (c : Ciphertext mlkem768 mlkem768Encoding) (a : Aux) :
    (StealthScheme.ofKEMFull mlkem768KEM auxGen).scan (dk, pk) (c, a) =
      pure (decide (a = auxGen
        (MLKEM.decapsInternal concreteNTTRingOps mlkem768Encoding mlkem768Primitives dk c) pk)) := rfl

end PqStealth
