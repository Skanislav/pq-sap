import ERC8441.Proof.Agreement
import PqStealth.Erc8441.ErcModelScan

/-!
# The meta-address decoder of the ERC-8441 Lean package agrees with `decodeMetaAddress`

`ERC8441.decode_meta`, in the Lean package in the assets of the ERC, and `decodeMetaAddress`, in the
byte layer of this repository, accept the same byte strings and split them into the same fields.
There is no hypothesis: the statement covers every input.

A scanner of the package that is bound to a registered meta-address therefore holds the keys that
`outcome_scan` speaks of, with a nonzero viewing secret and an affine spending point. For such a
scanner the agreement with `scanBytes` needs only a 20-byte address and the same decapsulation.

Neither decoder applies the modulus check of FIPS 203 to `ek`, and nothing here compares
`ERC8441.ek_check` with `ekCheck`. No statement here is a security statement.

## Main definitions

* `PqStealth.Erc8441.ErcModel.metaAddress`: a typed meta-address as `ERC8441.MetaAddress`.

## Main statements

* `PqStealth.Erc8441.ErcModel.decode_meta_bytes`: the two decoders agree on every input.
* `PqStealth.Erc8441.ErcModel.bind_scanner_eq_scannerKeys`: what a bound scanner holds, in the
  terms of `scanBytes`.
* `PqStealth.Erc8441.ErcModel.outcome_scan_of_bind_scanner`: `outcome_scan` for a bound scanner.
* `PqStealth.Erc8441.ErcModel.outcome_scan_of_bind_scanner_hypotheses_inhabited`: its hypotheses
  hold together.
-/

open MLKEM MLKEM.Concrete

namespace PqStealth.Erc8441.ErcModel

/-! ## The decoders -/

/-- A typed meta-address as the ERC package's three byte strings. -/
def metaAddress (m : Erc8441MetaAddress) : ERC8441.MetaAddress where
  spending_pk := bytes (compressBytes m.spendingPub)
  viewing_pk_ec := bytes (compressBytes m.viewingPub)
  ek := bytes (ekBytes m.encapsulationKey)

theorem bytes_encodeMetaAddress (m : Erc8441MetaAddress) :
    bytes (encodeMetaAddress m) = (metaAddress m).spending_pk ++ (metaAddress m).viewing_pk_ec ++
      (metaAddress m).ek := by
  rw [encodeMetaAddress, bytes_append, bytes_append]
  rfl

/-- The package's decoder returns the coordinates of an affine point from its encoding. -/
theorem decompress_compressBytes {P : Secp256k1Point} (hP : P ≠ .zero) :
    ERC8441.decompress (bytes (compressBytes P)) = some (affine P) := by
  rw [decompress_bytes, (decodePoint_eq_some_iff Secp256k1.p_prime).2 ⟨hP, rfl⟩, Option.bind_some,
    some_affine hP]

/-- The two point decoders accept the same inputs. -/
theorem decompress_bytes_isSome (b : ByteArray) :
    (ERC8441.decompress (bytes b)).isSome = (decodePoint b).isSome := by
  rw [decompress_bytes]
  cases hd : decodePoint b with
  | none => rfl
  | some P => rw [Option.bind_some, ← some_affine (decodePoint_sound hd).1]; rfl

/-- A 1634-byte string whose first two fields are points decodes. -/
theorem decodeMetaAddress_isSome {b : ByteArray} (hs : b.size = 1634)
    (h₁ : (decodePoint (b.extract 0 33)).isSome) (h₂ : (decodePoint (b.extract 33 66)).isSome) :
    (decodeMetaAddress b).isSome := by
  obtain ⟨S, hS⟩ := Option.isSome_iff_exists.1 h₁
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.1 h₂
  have hek : (b.extract 66 1634).size = 1568 := by
    rw [ByteArray.size_extract, hs]
    rfl
  have hrho : ((b.extract 66 1634).extract 1536 1568).size = 32 := by
    rw [ByteArray.size_extract, hek]
    rfl
  unfold decodeMetaAddress ekOfBytes? toVec?
  rw [ite_eq_left hs, hS, hV, ite_eq_left hek, dite_eq_left hrho]
  rfl

/-- **The two meta-address decoders agree**, on every input. -/
theorem decode_meta_bytes (b : ByteArray) :
    ERC8441.decode_meta (bytes b) = (decodeMetaAddress b).map metaAddress := by
  cases hd : decodeMetaAddress b with
  | some m =>
    obtain ⟨hS, hV, hek, hb⟩ := decodeMetaAddress_sound hd
    rw [Option.map_some]
    refine (ERC8441.decode_meta_eq_some_iff' _ _).2 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hb, bytes_encodeMetaAddress]
    · exact (bytes_length _).trans (compressBytes_size _)
    · exact (bytes_length _).trans (compressBytes_size _)
    · exact (bytes_length _).trans (ekBytes_size hek)
    · exact Option.isSome_iff_exists.2 ⟨_, decompress_compressBytes hS⟩
    · exact Option.isSome_iff_exists.2 ⟨_, decompress_compressBytes hV⟩
  | none =>
    rw [Option.map_none]
    refine ite_eq_right ?_
    rintro ⟨hs, h₁, h₂⟩
    rw [bytes_length] at hs
    rw [← bytes_extract, decompress_bytes_isSome] at h₁ h₂
    have h := decodeMetaAddress_isSome hs h₁ h₂
    rw [hd] at h
    cases h

/-! ## A scanner bound to a registered meta-address -/

variable {DK : Type} {decapsPq : DK → Ct1024 → MLKEM.SharedSecret} {kem : ERC8441.Kem}

/-- **What a bound scanner holds.** If the package's `bind_scanner` accepts a tracking key and a
registered meta-address, then `decodeMetaAddress` accepts the meta-address, the viewing secret is
not zero, and the scanner's keys are `scannerKeys` of the two. -/
theorem bind_scanner_eq_scannerKeys {trackingKey : ERC8441.Bytes} {metaBytes : ByteArray}
    {k : ERC8441.ScannerKeys}
    (hbind : ERC8441.bind_scanner kem trackingKey (bytes metaBytes) = some k) :
    ∃ m, decodeMetaAddress metaBytes = some m ∧ (k.viewing_ec : ZMod Secp256k1.n) ≠ 0 ∧
      k = scannerKeys (k.viewing_ec : ZMod Secp256k1.n) k.dk m := by
  obtain ⟨d, z, ma, V, htr, hma, hS, -, -, -, -, hkv, hke⟩ := ERC8441.bind_scanner_eq_some hbind
  rw [decode_meta_bytes, Option.map_eq_some_iff] at hma
  obtain ⟨m, hm, rfl⟩ := hma
  have hscalar : ERC8441.scalar_valid k.viewing_ec := by
    unfold ERC8441.decode_tracking at htr
    split at htr
    · next hc =>
      have hv := congrArg Prod.fst (Option.some.inj htr)
      dsimp only at hv
      rw [← hv]
      exact hc.2
    · cases htr
  have hval : (k.viewing_ec : ZMod Secp256k1.n).val = k.viewing_ec :=
    ZMod.val_cast_of_lt hscalar.2
  have hsp : k.spending_pk = affine m.spendingPub :=
    Option.some.inj (hS.symm.trans (decompress_compressBytes (decodeMetaAddress_sound hm).1))
  refine ⟨m, hm, fun h => ?_, ?_⟩
  · rw [h, ZMod.val_zero] at hval
    exact absurd hscalar.1 (by omega)
  · obtain ⟨viewing_ec, dk, spending_pk, viewing_pk_ec, ek⟩ := k
    dsimp only at hval hsp hkv hke
    rw [scannerKeys, hval, hsp, hkv, hke]
    rfl

/-- **The two scanners agree for a bound scanner**, on every announcement with a 20-byte address.
`hdecaps` says that they use the same decapsulation. -/
theorem outcome_scan_of_bind_scanner {trackingKey : ERC8441.Bytes} {metaBytes : ByteArray}
    {k : ERC8441.ScannerKeys} {m : Erc8441MetaAddress} {dk : DK}
    (hbind : ERC8441.bind_scanner kem trackingKey (bytes metaBytes) = some k)
    (hm : decodeMetaAddress metaBytes = some m)
    (hdecaps : ∀ ct : ByteArray, ct.size = 1568 →
      kem.Decaps_internal k.dk (bytes ct) = bytes (vecToByteArray (decapsPq dk (ctOfBytes ct))))
    (schemeId : Nat) (stealthAddress ephemeralPubKey metadata : ByteArray)
    (haddr : stealthAddress.size = 20) :
    outcome (ERC8441.scan repoHashes kem k
        ⟨schemeId, bytes stealthAddress, bytes ephemeralPubKey, bytes metadata⟩) =
      scanBytes decapsPq (k.viewing_ec : ZMod Secp256k1.n) dk m schemeId stealthAddress
        ephemeralPubKey metadata := by
  obtain ⟨m', hm', hv, hk⟩ := bind_scanner_eq_scannerKeys hbind
  cases hm.symm.trans hm'
  have h := outcome_scan hv (decodeMetaAddress_sound hm).1 hdecaps schemeId stealthAddress
    ephemeralPubKey metadata haddr
  rw [← hk] at h
  exact h

/-- `1·G` is the generator. -/
theorem mul_one_G : ERC8441.mul 1 ERC8441.G = some (affine generator) := by
  rw [some_affine generator_ne_zero, xyNat_generator, mul_G, one_nsmul, coords_g]

/-- The hypotheses of `outcome_scan_of_bind_scanner` hold together for every decapsulation function:
the witness is a scanner with viewing secret 1, bound to a meta-address whose two points are the
generator, with a `kem` that returns a constant key and calls the decapsulation function. -/
theorem outcome_scan_of_bind_scanner_hypotheses_inhabited
    (decapsPq : DK → Ct1024 → MLKEM.SharedSecret) (dk : DK) :
    ∃ (kem : ERC8441.Kem) (trackingKey : ERC8441.Bytes) (metaBytes : ByteArray)
      (k : ERC8441.ScannerKeys) (m : Erc8441MetaAddress) (stealthAddress : ByteArray),
      ERC8441.bind_scanner kem trackingKey (bytes metaBytes) = some k ∧
      decodeMetaAddress metaBytes = some m ∧
      (∀ ct : ByteArray, ct.size = 1568 → kem.Decaps_internal k.dk (bytes ct) =
        bytes (vecToByteArray (decapsPq dk (ctOfBytes ct)))) ∧ stealthAddress.size = 20 := by
  let e : Ek1024 := ⟨⟨Array.replicate 1536 0⟩, Vector.replicate 32 0⟩
  have he : e ∈ mlkem1024WellFormedEk := Array.size_replicate
  let m : Erc8441MetaAddress := ⟨generator, generator, e⟩
  let kem : ERC8441.Kem := ⟨fun _ _ => (bytes (ekBytes e), []), fun _ _ => ([], []),
    fun _ ct => bytes (vecToByteArray (decapsPq dk (ctOfBytes ⟨ct.toArray⟩)))⟩
  have hm : decodeMetaAddress (encodeMetaAddress m) = some m :=
    decodeMetaAddress_encodeMetaAddress Secp256k1.p_prime generator_ne_zero generator_ne_zero he
  have hdm : ERC8441.decode_meta (bytes (encodeMetaAddress m)) = some (metaAddress m) := by
    rw [decode_meta_bytes, hm, Option.map_some]
  have htr : ERC8441.decode_tracking (ERC8441.be 32 1 ++ List.replicate 64 0) =
      some (1, List.replicate 32 0, List.replicate 32 0) := by decide +kernel
  have hG := decompress_compressBytes generator_ne_zero
  have hbind : ERC8441.bind_scanner kem (ERC8441.be 32 1 ++ List.replicate 64 0)
      (bytes (encodeMetaAddress m)) = some ⟨1, [], affine generator,
        (metaAddress m).viewing_pk_ec, (metaAddress m).ek⟩ := by
    simp only [ERC8441.bind_scanner, htr, hdm, mul_one_G]
    rw [show (metaAddress m).spending_pk = bytes (compressBytes generator) from rfl, hG]
    exact ite_eq_left ⟨(ERC8441.decompress_sound' hG).1, rfl⟩
  exact ⟨kem, _, _, _, m, ⟨Array.replicate 20 0⟩, hbind, hm, fun _ _ => rfl, rfl⟩

end PqStealth.Erc8441.ErcModel
