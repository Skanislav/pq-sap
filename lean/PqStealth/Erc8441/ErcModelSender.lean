import PqStealth.Erc8441.Erc8441Methods
import PqStealth.Erc8441.ErcModelEkCheck

/-!
# The sender of the ERC-8441 Lean package agrees with `generateStealthAddress`

`ERC8441.sender`, in the Lean package in the assets of the ERC, and `generateStealthAddress`, in
the byte layer of this repository, model one attempt of the ERC-8441 §2.4 sender. This module
proves that they give the same announcement, and fail on the same inputs, when both use the hash
functions of this repository and the same encapsulation.

The statement covers every string of bytes as meta-address and as ephemeral scalar. The package
returns `none` for every failure, and `generateStealthAddress` names the failure, so the comparison
forgets the name. The encapsulation randomness is the argument `m` of the package and is fixed in
`KemOps.encaps` here. No statement here is a security statement.

## Main definitions

* `PqStealth.Erc8441.ErcModel.announcement`: a `WireAnnouncement` as `ERC8441.Announcement`.

## Main statements

* `PqStealth.Erc8441.ErcModel.sender_bytes`: the two senders agree.
* `PqStealth.Erc8441.ErcModel.generateStealthAddress_bytes`: the package's §2.8 method returns the
  three fields of that announcement.
* `PqStealth.Erc8441.ErcModel.sender_bytes_hypothesis_inhabited`: for every encapsulation function
  there is a `kem` that satisfies the hypothesis.

## Implementation notes

`sender_of` and `generate_of` state each sender after its checks. The proofs hide `offsetScalar`
behind a variable, because `dsimp` and `rfl` otherwise try to evaluate the hash.
-/

open MLKEM MLKEM.Concrete

namespace PqStealth.Erc8441.ErcModel

/-! ## Points and addresses -/

/-- A valid scalar times the generator is an affine point. -/
theorem exists_mulC_generator {t : Scalar} (ht : 0 < t.val) :
    ∃ E : Secp256k1Point, E ≠ .zero ∧ mulC t.val (toXY generator) = toXY E := by
  have h256 : t.val < 2 ^ 256 := t.isLt.trans (by decide)
  let _ := pointGroup Secp256k1.p_prime
  refine ⟨t.val • generator, fun h => ?_, (toXY_nsmul Secp256k1.p_prime _ h256 generator).symm⟩
  obtain ⟨Q, hQ⟩ := exists_mul_G (k := t.val) ⟨ht, t.isLt⟩
  rw [← xyNat_generator, mul_xyNat h256, ← toXY_nsmul Secp256k1.p_prime _ h256 generator, h] at hQ
  cases hQ

/-- The package's encoding of an affine point. -/
theorem compress_affine {P : Secp256k1Point} (hP : P ≠ .zero) :
    ERC8441.compress (affine P) = bytes (compressBytes P) :=
  (ERC8441.decompress_sound' (decompress_compressBytes hP)).1

/-- The package's stealth address, in the terms of this repository. -/
theorem stealth_address_bytes {S : Secp256k1Point} (hS : S ≠ .zero) (ss : ByteArray) :
    ERC8441.stealth_address repoHashes (affine S) (bytes ss) =
      (offsetScalar ss).bind fun t =>
        (addC (toXY S) (mulC t.val (toXY generator))).map fun Q =>
          bytes (ethAddressC (some Q)) := by
  rw [ERC8441.stealth_address, H_bytes]
  cases offsetScalar ss with
  | none => rfl
  | some t =>
    have h256 : t.val < 2 ^ 256 := t.isLt.trans (by decide)
    have hpk : ERC8441.stealth_pk (affine S) t.val =
        xyNat (addC (toXY S) (mulC t.val (toXY generator))) := by
      rw [ERC8441.stealth_pk, some_affine hS, ← xyNat_generator, mul_xyNat h256,
        ← toXY_nsmul Secp256k1.p_prime _ h256 generator, add_xyNat]
    rw [Option.map_some, Option.bind_some]
    dsimp only
    rw [hpk]
    cases addC (toXY S) (mulC t.val (toXY generator)) with
    | none => rfl
    | some Q => exact congrArg some (address_bytes Q.1 Q.2)

/-! ## The ephemeral scalar -/

/-- `decodeScalar` accepts exactly what the package's sender accepts as `esk`. -/
theorem decodeScalar_eq_some {b : ByteArray} {t : Scalar} (h : decodeScalar b = some t) :
    (bytes b).length = 32 ∧ ERC8441.u256be (bytes b) = t.val ∧ 0 < t.val := by
  by_cases hs : b.size = 32
  · rw [decodeScalar_eq_offsetOfBase hs] at h
    refine ⟨(bytes_length b).trans hs, ?_, offsetOfBase_pos h⟩
    unfold offsetOfBase at h
    dsimp only at h
    split_ifs at h with hv
    cases h
    exact u256be_bytes b
  · rw [decodeScalar_eq_none_of_size_ne hs] at h
    cases h

theorem decodeScalar_eq_none {b : ByteArray} (h : decodeScalar b = none) :
    ¬((bytes b).length = 32 ∧ ERC8441.scalar_valid (ERC8441.u256be (bytes b))) := by
  rintro ⟨hs, hv⟩
  rw [bytes_length] at hs
  rw [u256be_bytes] at hv
  rw [decodeScalar_eq_offsetOfBase hs, offsetOfBase] at h
  have hv' : 0 < natOfBE b ∧ natOfBE b < Secp256k1.n := hv
  rw [dite_eq_left hv'] at h
  cases h

/-! ## The senders -/

/-- An announcement of this repository as the ERC package's. -/
def announcement (w : WireAnnouncement) : ERC8441.Announcement where
  schemeId := w.schemeId
  stealthAddress := bytes w.stealthAddress
  ephemeralPubKey := bytes w.ephemeralPubKey
  metadata := bytes w.metadata

variable {DK : Type} {ops : KemOps DK} {kem : ERC8441.Kem} {m : ERC8441.Bytes}

/-- The package's sender, once its checks pass. -/
theorem sender_of {hs : ERC8441.Hashes} {metaB esk : ERC8441.Bytes} {ma : ERC8441.MetaAddress}
    {S V E : Nat × Nat} {ssEc : ERC8441.Bytes} (hd : ERC8441.decode_meta metaB = some ma)
    (hc : ERC8441.ek_check ma.ek = true ∧ esk.length = 32 ∧
      ERC8441.scalar_valid (ERC8441.u256be esk))
    (hS : ERC8441.decompress ma.spending_pk = some S)
    (hV : ERC8441.decompress ma.viewing_pk_ec = some V)
    (hE : ERC8441.mul (ERC8441.u256be esk) ERC8441.G = some E)
    (hec : ERC8441.ecdh_x (ERC8441.u256be esk) V = some ssEc) :
    ERC8441.sender hs kem metaB esk m =
      (ERC8441.stealth_address hs S (ERC8441.hybrid_combine hs ERC8441.DS ssEc
        (kem.Encaps_internal ma.ek m).2 (ERC8441.compress E) (kem.Encaps_internal ma.ek m).1
        ma.viewing_pk_ec ma.ek)).map fun addr =>
        ⟨3, addr, ERC8441.compress E ++ (kem.Encaps_internal ma.ek m).1,
          ERC8441.view_tag hs (ERC8441.hybrid_combine hs ERC8441.DS ssEc
            (kem.Encaps_internal ma.ek m).2 (ERC8441.compress E) (kem.Encaps_internal ma.ek m).1
            ma.viewing_pk_ec ma.ek)⟩ := by
  simp only [ERC8441.sender, hd, hS, hV, hE, hec]
  exact ite_eq_left hc

/-- `generateStealthAddress`, once its checks pass. -/
theorem generate_of {esk : Scalar} {metaBytes : ByteArray} {ma : Erc8441MetaAddress}
    {E : Secp256k1Point} {ss : ByteArray} (hd : decodeMetaAddress metaBytes = some ma)
    (hck : ekCheck ma.encapsulationKey = true) (hpt : pointOfScalar esk = some E)
    (hss : hybridCombine erc8441Ds (xCoordBytesC (mulC esk.val (toXY ma.viewingPub)))
      (vecToByteArray (ops.encaps ma.encapsulationKey).2)
      (compressBytesC (mulC esk.val (toXY generator))) (ctBytes (ops.encaps ma.encapsulationKey).1)
      (compressBytes ma.viewingPub) (ekBytes ma.encapsulationKey) = ss) :
    (generateStealthAddress ops esk metaBytes).toOption =
      (offsetScalar ss).bind fun t =>
        (addC (toXY ma.spendingPub) (mulC t.val (toXY generator))).map fun Q =>
          ⟨3, ethAddressC (some Q), compressBytesC (mulC esk.val (toXY generator)) ++
            ctBytes (ops.encaps ma.encapsulationKey).1, viewTag ss⟩ := by
  unfold generateStealthAddress
  obtain ⟨g, hg⟩ : ∃ g : ByteArray → Option Scalar, offsetScalar = g := ⟨_, rfl⟩
  rw [hg, hd]
  dsimp only
  rw [hck, ite_eq_right (fun h => nomatch h), hpt]
  dsimp only
  rw [hss]
  cases g ss with
  | none => rfl
  | some t =>
    rw [Option.bind_some]
    dsimp only
    cases addC (toXY ma.spendingPub) (mulC t.val (toXY generator)) <;> rfl

/-- **The two senders agree**, for every meta-address and every ephemeral scalar, as strings of
bytes: they fail on the same inputs, and otherwise return the same announcement. `hencaps` says that
they use the same encapsulation, on the keys that pass the FIPS 203 modulus check. -/
theorem sender_bytes
    (hencaps : ∀ e : Ek1024, e ∈ mlkem1024WellFormedEk → ekCheck e = true →
      kem.Encaps_internal (bytes (ekBytes e)) m =
        (bytes (ctBytes (ops.encaps e).1), bytes (vecToByteArray (ops.encaps e).2)))
    (metaBytes eskBytes : ByteArray) :
    ERC8441.sender repoHashes kem (bytes metaBytes) (bytes eskBytes) m =
      (decodeScalar eskBytes).bind fun esk =>
        (generateStealthAddress ops esk metaBytes).toOption.map announcement := by
  cases hd : decodeMetaAddress metaBytes with
  | none =>
    have hl : ERC8441.sender repoHashes kem (bytes metaBytes) (bytes eskBytes) m = none := by
      rw [ERC8441.sender, decode_meta_bytes, hd]
      rfl
    rw [hl]
    cases decodeScalar eskBytes with
    | none => rfl
    | some esk =>
      rw [Option.bind_some, generateStealthAddress, hd]
      rfl
  | some ma =>
    obtain ⟨hS, hV, hek, -⟩ := decodeMetaAddress_sound hd
    have hdm : ERC8441.decode_meta (bytes metaBytes) = some (metaAddress ma) := by
      rw [decode_meta_bytes, hd, Option.map_some]
    cases hs : decodeScalar eskBytes with
    | none =>
      rw [ERC8441.sender, hdm]
      exact ite_eq_right fun h => decodeScalar_eq_none hs h.2
    | some esk =>
      obtain ⟨hlen, hval, hpos⟩ := decodeScalar_eq_some hs
      rw [Option.bind_some]
      cases hck : ekCheck ma.encapsulationKey with
      | false =>
        have hr : generateStealthAddress ops esk metaBytes = .error .ekRejected := by
          rw [generateStealthAddress, hd]
          exact ite_eq_left hck
        rw [hr, ERC8441.sender, hdm]
        refine ite_eq_right fun h => ?_
        rw [ek_check_of_decodeMetaAddress hd, hck] at h
        exact nomatch h.1
      | true =>
        obtain ⟨E, hE, hmul⟩ := exists_mulC_generator hpos
        have h256 : esk.val < 2 ^ 256 := esk.isLt.trans (by decide)
        have hG : ERC8441.mul esk.val ERC8441.G = some (affine E) := by
          rw [← xyNat_generator, mul_xyNat h256, hmul, some_affine hE]
        have hpt : pointOfScalar esk = some E := by
          rw [pointOfScalar, hmul, compressBytesC_toXY]
          exact (decodePoint_eq_some_iff Secp256k1.p_prime).2 ⟨hE, rfl⟩
        have hzval : ((esk.val : ZMod Secp256k1.n)).val = esk.val := ZMod.val_cast_of_lt esk.isLt
        have hz : (esk.val : ZMod Secp256k1.n) ≠ 0 := fun h => by
          rw [h, ZMod.val_zero] at hzval
          omega
        have hec := ecdh_x_bytes hz hV
        rw [hzval] at hec
        have hen := hencaps ma.encapsulationKey hek hck
        rw [sender_of (ma := metaAddress ma) hdm
            ⟨by rw [ek_check_of_decodeMetaAddress hd, hck], hlen,
              by rw [hval]; exact ⟨hpos, esk.isLt⟩⟩
            (decompress_compressBytes hS) (decompress_compressBytes hV) (by rw [hval]; exact hG)
            (by rw [hval]; exact hec),
          generate_of hd hck hpt rfl]
        dsimp only [metaAddress]
        rw [hen, hmul, compressBytesC_toXY, compress_affine hE]
        dsimp only
        rw [hybrid_combine_bytes]
        generalize hybridCombine erc8441Ds _ _ _ _ _ _ = ss
        rw [stealth_address_bytes hS, view_tag_bytes, ← bytes_append]
        obtain ⟨g, hg⟩ : ∃ g : ByteArray → Option Scalar, offsetScalar = g := ⟨_, rfl⟩
        rw [hg]
        cases g ss with
        | none => rfl
        | some t =>
          rw [Option.bind_some, Option.bind_some]
          cases addC (toXY ma.spendingPub) (mulC t.val (toXY generator)) <;> rfl

/-- The package's `generateStealthAddress` returns the address, `epk ‖ ct` and the view tag of that
announcement. -/
theorem generateStealthAddress_bytes
    (hencaps : ∀ e : Ek1024, e ∈ mlkem1024WellFormedEk → ekCheck e = true →
      kem.Encaps_internal (bytes (ekBytes e)) m =
        (bytes (ctBytes (ops.encaps e).1), bytes (vecToByteArray (ops.encaps e).2)))
    (metaBytes eskBytes : ByteArray) :
    ERC8441.generateStealthAddress repoHashes kem (bytes metaBytes) (bytes eskBytes) m =
      (decodeScalar eskBytes).bind fun esk =>
        (generateStealthAddress ops esk metaBytes).toOption.map fun w =>
          (bytes w.stealthAddress, bytes w.ephemeralPubKey, bytes w.metadata) := by
  rw [ERC8441.generateStealthAddress, sender_bytes hencaps]
  cases decodeScalar eskBytes with
  | none => rfl
  | some esk =>
    rw [Option.bind_some, Option.bind_some, Option.map_map]
    rfl

/-- For every encapsulation function there is a `kem` that satisfies the hypothesis of
`sender_bytes`: it reads the key with `ekOfBytes?` and calls the function. -/
theorem sender_bytes_hypothesis_inhabited (ops : KemOps DK) (m : ERC8441.Bytes) :
    ∃ kem : ERC8441.Kem, ∀ e : Ek1024, e ∈ mlkem1024WellFormedEk → ekCheck e = true →
      kem.Encaps_internal (bytes (ekBytes e)) m =
        (bytes (ctBytes (ops.encaps e).1), bytes (vecToByteArray (ops.encaps e).2)) := by
  refine ⟨⟨fun _ _ => ([], []), fun ek _ => match ekOfBytes? ⟨ek.toArray⟩ with
    | some e => (bytes (ctBytes (ops.encaps e).1), bytes (vecToByteArray (ops.encaps e).2))
    | none => ([], []), fun _ _ => []⟩, fun e he _ => ?_⟩
  dsimp only
  rw [mk_bytes, ekOfBytes?_ekBytes he]

end PqStealth.Erc8441.ErcModel
