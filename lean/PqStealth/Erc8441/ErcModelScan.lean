import ERC8441.Proof.Model
import PqStealth.Erc8441.ErcModelCurve
import PqStealth.Erc8441.Scheme3Bytes
import PqStealth.Erc8441.Secp256k1Sec2

/-!
# The scanner of the ERC-8441 Lean package agrees with `scanBytes`

Two Lean models of the ERC-8441 scanner exist: `ERC8441.scan`, in the Lean package in the assets of
the ERC, and `scanBytes`, which the byte layer of this repository uses. This module proves that they
give the same outcome, stage by stage, when both use the hash functions of this repository and the
same decapsulation.

The two differ outside two conditions, and the theorem assumes both:

* the announced `stealthAddress` has 20 bytes: `scanBytes` skips any other length at the entry, and
  `ERC8441.scan` skips it later, at the view tag, the offset or the address;
* the viewing secret is not zero: `scanBytes` then takes 32 zero bytes as `ss_ec`, and
  `ERC8441.scan` skips at the entry.

An ABI `address` has 20 bytes, and neither key generation returns a zero viewing secret. The theorem
does not compare the hash functions of the two packages, and it is not a security statement.

## Main definitions

* `PqStealth.Erc8441.ErcModel.bytes`: a `ByteArray` as the ERC package's list of bytes.
* `PqStealth.Erc8441.ErcModel.repoHashes`: this repository's hash functions, as `ERC8441.Hashes`.
* `PqStealth.Erc8441.ErcModel.scannerKeys`: what `scanBytes` holds, as `ERC8441.ScannerKeys`.
* `PqStealth.Erc8441.ErcModel.outcome`: a result of `ERC8441.scan` as a `ScanOutcome`.

## Main statements

* `PqStealth.Erc8441.ErcModel.outcome_scan`: the two scanners agree on every announcement with a
  20-byte address.
* `PqStealth.Erc8441.ErcModel.scan_found_iff_scanBytes_matched`: they report the same matches, for
  an address of any length.
* `PqStealth.Erc8441.ErcModel.decompress_bytes`: the two point decoders agree on every input.
-/

namespace PqStealth.Erc8441.ErcModel

/-! ## Bytes -/

/-- A `ByteArray` as the ERC package's list of bytes. -/
def bytes (b : ByteArray) : ERC8441.Bytes := b.data.toList

theorem bytes_injective : Function.Injective bytes := fun _ _ h =>
  ByteArray.ext (Array.toList_inj.mp h)

theorem bytes_length (b : ByteArray) : (bytes b).length = b.size := Array.length_toList

theorem bytes_append (a b : ByteArray) : bytes (a ++ b) = bytes a ++ bytes b := by
  rw [bytes, ByteArray.data_append, Array.toList_append]
  rfl

theorem bytes_push (b : ByteArray) (x : UInt8) : bytes (b.push x) = bytes b ++ [x] := by
  rw [bytes, ByteArray.data_push, Array.toList_push]
  rfl

theorem bytes_extract (b : ByteArray) (i j : Nat) :
    bytes (b.extract i j) = ERC8441.slice (bytes b) i j := by
  rw [bytes, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  rfl

theorem bytes_bytesBE (x w : Nat) : bytes (bytesBE x w) = ERC8441.be w x := by
  rw [bytesBE_eq_bytesBE_F]
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    rw [bytesBE_F_succ', bytes_push, ih, ERC8441.be, ERC8441.be, ERC8441.digits,
      List.reverse_cons, u8, Nat.mod_mod]

theorem u256be_concat (l : ERC8441.Bytes) (x : UInt8) :
    ERC8441.u256be (l ++ [x]) = ERC8441.u256be l * 256 + x.toNat := by
  rw [ERC8441.u256be, List.reverse_concat, ERC8441.ofDigits, ERC8441.u256be]
  omega

theorem u256be_bytes (b : ByteArray) : ERC8441.u256be (bytes b) = natOfBE b := by
  have h : ∀ l : List UInt8, ERC8441.u256be l = natOfBE ⟨l.toArray⟩ := by
    intro l
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l x ih =>
      have hp : (⟨(l ++ [x]).toArray⟩ : ByteArray) = ByteArray.push ⟨l.toArray⟩ x := by
        apply ByteArray.ext
        rw [ByteArray.data_push, List.push_toArray]
      rw [u256be_concat, ih, hp, natOfBE_push]
  exact h b.data.toList

/-! ## The hash functions -/

/-- This repository's SHA-256, SHA3-256 and Keccak-256, on lists of bytes. -/
def repoHashes : ERC8441.Hashes where
  SHA256 x := bytes (EthLib.Cryptography.Hash.sha256 ⟨x.toArray⟩)
  SHA3_256 x := bytes (Crypto.Keccak.sha3_256 ⟨x.toArray⟩)
  keccak256 x := bytes (Crypto.Keccak.keccak256 ⟨x.toArray⟩)

theorem mk_bytes (b : ByteArray) : (⟨(bytes b).toArray⟩ : ByteArray) = b := rfl

theorem view_tag_bytes (ss : ByteArray) :
    ERC8441.view_tag repoHashes (bytes ss) = bytes (viewTag ss) := by
  have hd : ERC8441.DS_view_tag = bytes (asciiBytes viewTagDomain) := by decide +kernel
  rw [viewTag, bytes_extract, ERC8441.view_tag, hd, ← bytes_append]
  rfl

theorem H_bytes (ss : ByteArray) :
    ERC8441.H repoHashes (bytes ss) = (offsetScalar ss).map Fin.val := by
  have hd : ERC8441.DS_offset = bytes (asciiBytes offsetDomain) := by decide +kernel
  have hb : repoHashes.SHA256 (ERC8441.DS_offset ++ bytes ss) =
      bytes (EthLib.Cryptography.Hash.sha256 (asciiBytes offsetDomain ++ ss)) := by
    rw [hd, ← bytes_append]
    rfl
  rw [ERC8441.H, hb, ERC8441.offset, u256be_bytes, offsetScalar]
  by_cases h : 0 < natOfBE (EthLib.Cryptography.Hash.sha256 (asciiBytes offsetDomain ++ ss)) ∧
      natOfBE (EthLib.Cryptography.Hash.sha256 (asciiBytes offsetDomain ++ ss)) < Secp256k1.n
  · rw [dite_eq_left h]
    exact ite_eq_left h
  · rw [dite_eq_right h]
    exact ite_eq_right h

theorem hybrid_combine_bytes (ssEc ssPq epk ct viewingPk ek : ByteArray) :
    ERC8441.hybrid_combine repoHashes ERC8441.DS (bytes ssEc) (bytes ssPq) (bytes epk) (bytes ct)
        (bytes viewingPk) (bytes ek) =
      bytes (hybridCombine erc8441Ds ssEc ssPq epk ct viewingPk ek) := by
  have hd : ERC8441.DS = bytes erc8441Ds := by decide +kernel
  rw [ERC8441.hybrid_combine, hd]
  simp only [← bytes_append]
  rfl

/-! ## Points -/

/-- Coordinates in `Fp` as the ERC package's pair of numbers. -/
def xyNat : XY → ERC8441.Point := Option.map fun xy => (xy.1.val, xy.2.val)

theorem coords_eq_xyNat (P : Secp256k1Point) : coords P = xyNat (toXY P) := by
  cases P <;> rfl

theorem mul_xyNat {k : Nat} (hk : k < 2 ^ 256) (P : Secp256k1Point) :
    ERC8441.mul k (xyNat (toXY P)) = xyNat (mulC k (toXY P)) := by
  rw [← toXY_nsmul Secp256k1.p_prime k hk P, ← coords_eq_xyNat, ← coords_eq_xyNat]
  exact mul_coords k P

theorem add_xyNat (P Q : Secp256k1Point) :
    ERC8441.add (xyNat (toXY P)) (xyNat (toXY Q)) = xyNat (addC (toXY P) (toXY Q)) := by
  rw [← toXY_add Secp256k1.p_prime P Q, ← coords_eq_xyNat, ← coords_eq_xyNat, ← coords_eq_xyNat]
  exact add_coords P Q

theorem xyNat_generator : xyNat (toXY generator) = ERC8441.G := by decide +kernel

/-- The compressed encodings agree. -/
theorem compress_bytes {x y : Fp} (h : secp256k1Curve.Nonsingular x y) :
    ERC8441.compress (x.val, y.val) = bytes (compressBytes (.some x y h)) := by
  have ht : UInt8.ofNat (2 + y.val % 2) = tagByte y := by
    apply UInt8.toNat_inj.mp
    rw [tagByte_toNat, UInt8.toNat_ofNat']
    omega
  rw [ERC8441.compress, ← bytes_bytesBE, ht]
  exact (Array.toList_append (xs := #[tagByte y]) (ys := (fpBytes x).data)).symm

/-- **The point decoders agree**, on every input. -/
theorem decompress_bytes (b : ByteArray) :
    ERC8441.decompress (bytes b) = (decodePoint b).bind fun P => xyNat (toXY P) := by
  cases hd : decodePoint b with
  | some P =>
    obtain ⟨hz, hb⟩ := decodePoint_sound hd
    cases P with
    | zero => exact absurd rfl hz
    | some x y h =>
      rw [← hb, ← compress_bytes h]
      exact decompress_compress (P := .some x y h) rfl
  | none =>
    rw [Option.bind_none]
    cases he : ERC8441.decompress (bytes b) with
    | none => rfl
    | some Q =>
      exfalso
      obtain ⟨hc, h₁, h₂, heq⟩ := ERC8441.decompress_sound' he
      obtain ⟨x, y⟩ := Q
      have hx : ((x : Fp)).val = x := ZMod.val_cast_of_lt h₁
      have hy : ((y : Fp)).val = y := ZMod.val_cast_of_lt h₂
      have hcurve : (y : Fp) ^ 2 = (x : Fp) ^ 3 + 7 := by
        have := congrArg (Nat.cast : Nat → Fp) heq
        rw [show ERC8441.p = Secp256k1.p from rfl, ZMod.natCast_mod, ZMod.natCast_mod] at this
        push_cast at this
        rw [pow_two, this]
        ring
      have hP := compress_bytes (curve_nonsingular hcurve)
      rw [hx, hy, hc] at hP
      have := (decodePoint_eq_some_iff Secp256k1.p_prime
        (P := .some (x : Fp) (y : Fp) (curve_nonsingular hcurve))).2
        ⟨(fun h0 => nomatch h0), (bytes_injective hP).symm⟩
      rw [hd] at this
      cases this

/-- The addresses agree. -/
theorem address_bytes (x y : Fp) :
    ERC8441.address repoHashes (x.val, y.val) = bytes (ethAddressC (some (x, y))) := by
  have hu : ERC8441.slice (ERC8441.uncompressed (x.val, y.val)) 1 65 =
      bytes (fpBytes x ++ fpBytes y) := by
    rw [bytes_append, fpBytes, fpBytes, bytes_bytesBE, bytes_bytesBE]
    exact ERC8441.slice_append_right [0x04] (ERC8441.be 32 x.val ++ ERC8441.be 32 y.val) rfl
      (by rw [List.length_append, ERC8441.be_length, ERC8441.be_length]; rfl)
  rw [ERC8441.address, hu, ethAddressC, bytes_extract]
  rfl

/-! ## The scanners -/

/-- The coordinates of an affine point as a pair of numbers. The identity, which no decoded
meta-address holds, gives `(0, 0)`. -/
def affine (P : Secp256k1Point) : Nat × Nat := (xyNat (toXY P)).getD (0, 0)

theorem some_affine {P : Secp256k1Point} (h : P ≠ .zero) : some (affine P) = xyNat (toXY P) := by
  cases P with
  | zero => exact absurd rfl h
  | some x y hxy => rfl

/-- What `scanBytes` holds, as the keys of `ERC8441.scan`. `dkBytes` is the decapsulation key. -/
def scannerKeys (viewingSk : ZMod Secp256k1.n) (dkBytes : ERC8441.Bytes)
    (metaAddr : Erc8441MetaAddress) : ERC8441.ScannerKeys where
  viewing_ec := viewingSk.val
  dk := dkBytes
  spending_pk := affine metaAddr.spendingPub
  viewing_pk_ec := bytes (compressBytes metaAddr.viewingPub)
  ek := bytes (ekBytes metaAddr.encapsulationKey)

/-- A result of `ERC8441.scan` as the outcome that `scanBytes` reports. -/
def outcome : ERC8441.ScanResult → ScanOutcome
  | .not_processed => .notScheme3
  | .skip .entry => .skipEntry
  | .skip .view_tag => .skipTag
  | .skip .offset => .skipOffset
  | .skip .address => .skipAddress
  | .found _ => .matched

variable {DK : Type} {decapsPq : DK → Ct1024 → MLKEM.SharedSecret} {kem : ERC8441.Kem}
  {viewingSk : ZMod Secp256k1.n} {dk : DK} {dkBytes : ERC8441.Bytes}
  {metaAddr : Erc8441MetaAddress}

/-- The ECDH gives the same `ss_ec`, for a viewing secret that is not zero. -/
theorem ecdh_x_bytes (hv : viewingSk ≠ 0) {E : Secp256k1Point} (hE : E ≠ .zero) :
    ERC8441.ecdh_x viewingSk.val (affine E) =
      some (bytes (xCoordBytesC (mulC viewingSk.val (toXY E)))) := by
  have hlt : viewingSk.val < Secp256k1.n := ZMod.val_lt viewingSk
  have h256 : viewingSk.val < 2 ^ 256 := hlt.trans (by decide)
  rw [ERC8441.ecdh_x, some_affine hE, mul_xyNat h256]
  cases hm : mulC viewingSk.val (toXY E) with
  | none =>
    exfalso
    let _ := pointGroup Secp256k1.p_prime
    rw [← toXY_nsmul Secp256k1.p_prime _ h256 E] at hm
    have h0 : viewingSk.val • E = 0 := toXY_injective hm
    have hcop : Nat.Coprime viewingSk.val Secp256k1.n :=
      (Nat.coprime_of_lt_prime (fun h => hv ((ZMod.val_eq_zero _).1 h)) hlt
        Secp256k1.n_prime).symm
    have h1 := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h0)
      (addOrderOf_dvd_of_nsmul_eq_zero (secp256k1_pointOrderDividesN E))
    rw [hcop, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h1
    exact hE h1
  | some xy =>
    obtain ⟨x, y⟩ := xy
    exact congrArg some (bytes_bytesBE x.val 32).symm

/-- **The two scanners agree**, on every announcement with a 20-byte address, for a decoded
meta-address and a viewing secret that is not zero. `hdecaps` says that they use the same
decapsulation. -/
theorem outcome_scan (hv : viewingSk ≠ 0) (hS : metaAddr.spendingPub ≠ .zero)
    (hdecaps : ∀ ct : ByteArray, ct.size = 1568 →
      kem.Decaps_internal dkBytes (bytes ct) =
        bytes (vecToByteArray (decapsPq dk (ctOfBytes ct))))
    (schemeId : Nat) (stealthAddress ephemeralPubKey metadata : ByteArray)
    (haddr : stealthAddress.size = 20) :
    outcome (ERC8441.scan repoHashes kem (scannerKeys viewingSk dkBytes metaAddr)
        ⟨schemeId, bytes stealthAddress, bytes ephemeralPubKey, bytes metadata⟩) =
      scanBytes decapsPq viewingSk dk metaAddr schemeId stealthAddress ephemeralPubKey
        metadata := by
  unfold ERC8441.scan scanBytes
  simp only [ERC8441.ephemeralPubKeyLength_eq]
  by_cases h3 : schemeId = 3
  swap
  · rw [ite_eq_left h3, ite_eq_right h3]
    rfl
  rw [ite_eq_right (not_not.2 h3), ite_eq_left h3, bytes_length]
  have hmd : bytes metadata = [] ↔ ¬ 1 ≤ metadata.size := by
    rw [← List.length_eq_zero_iff, bytes_length]
    omega
  by_cases hshape : ephemeralPubKey.size = 1601 ∧ 1 ≤ metadata.size
  swap
  · rw [ite_eq_left (by rw [hmd]; omega), ite_eq_right (by tauto)]
    rfl
  rw [ite_eq_right (by rw [hmd]; omega), ite_eq_left ⟨hshape.1, hshape.2, haddr⟩]
  unfold ERC8441.payment_secret
  simp only [ERC8441.pointLength_eq, ERC8441.ephemeralPubKeyLength_eq]
  rw [← bytes_extract, ← bytes_extract, decompress_bytes]
  cases hd : decodePoint (ephemeralPubKey.extract 0 33) with
  | none => rfl
  | some E =>
    have hE := (decodePoint_sound hd).1
    have hct : (ephemeralPubKey.extract 33 1601).size = 1568 := by
      rw [ByteArray.size_extract, hshape.1]
      rfl
    rw [Option.bind_some, ← some_affine hE]
    dsimp only [scannerKeys]
    rw [ecdh_x_bytes hv hE]
    dsimp only
    rw [hdecaps _ hct, hybrid_combine_bytes]
    change _ = scanFromSecret metaAddr stealthAddress (metadata.extract 0 1)
      (scanSecret decapsPq viewingSk dk metaAddr E (ephemeralPubKey.extract 0 33)
        (ephemeralPubKey.extract 33 1601))
    rw [← scanSecret]
    generalize scanSecret decapsPq viewingSk dk metaAddr E (ephemeralPubKey.extract 0 33)
      (ephemeralPubKey.extract 33 1601) = ss
    unfold scanFromSecret
    rw [view_tag_bytes, ← bytes_extract, H_bytes]
    by_cases ht : viewTag ss = metadata.extract 0 1
    swap
    · rw [ite_eq_left (fun h => ht (bytes_injective h)), ite_eq_right ht]
      rfl
    rw [ite_eq_right (not_not.2 (congrArg bytes ht)), ite_eq_left ht]
    cases offsetScalar ss with
    | none => rfl
    | some t =>
      have h256 : t.val < 2 ^ 256 := t.isLt.trans (by decide)
      have hpk : ERC8441.stealth_pk (affine metaAddr.spendingPub) t.val =
          xyNat (addC (toXY metaAddr.spendingPub) (mulC t.val (toXY generator))) := by
        rw [ERC8441.stealth_pk, some_affine hS, ← xyNat_generator, mul_xyNat h256,
          ← toXY_nsmul Secp256k1.p_prime _ h256 generator, add_xyNat]
      dsimp only [Option.map_some]
      rw [hpk]
      cases addC (toXY metaAddr.spendingPub) (mulC t.val (toXY generator)) with
      | none => rfl
      | some Q =>
        obtain ⟨x, y⟩ := Q
        dsimp only [xyNat, Option.map_some]
        rw [address_bytes]
        by_cases ha : ethAddressC (some (x, y)) = stealthAddress
        · rw [ite_eq_left (congrArg bytes ha), ite_eq_left ha]
          rfl
        · rw [ite_eq_right (fun h => ha (bytes_injective h)), ite_eq_right ha]
          rfl

/-- **The two scanners report the same matches**, for an announced address of any length: an address
that does not have 20 bytes matches in neither. -/
theorem scan_found_iff_scanBytes_matched (hv : viewingSk ≠ 0) (hS : metaAddr.spendingPub ≠ .zero)
    (hdecaps : ∀ ct : ByteArray, ct.size = 1568 →
      kem.Decaps_internal dkBytes (bytes ct) =
        bytes (vecToByteArray (decapsPq dk (ctOfBytes ct))))
    (schemeId : Nat) (stealthAddress ephemeralPubKey metadata : ByteArray) :
    (∃ ss, ERC8441.scan repoHashes kem (scannerKeys viewingSk dkBytes metaAddr)
        ⟨schemeId, bytes stealthAddress, bytes ephemeralPubKey, bytes metadata⟩ = .found ss) ↔
      scanBytes decapsPq viewingSk dk metaAddr schemeId stealthAddress ephemeralPubKey
        metadata = .matched := by
  by_cases haddr : stealthAddress.size = 20
  · rw [← outcome_scan hv hS hdecaps schemeId _ _ _ haddr]
    constructor
    · rintro ⟨ss, h⟩
      rw [h]
      rfl
    · intro h
      cases hs : ERC8441.scan repoHashes kem (scannerKeys viewingSk dkBytes metaAddr)
          ⟨schemeId, bytes stealthAddress, bytes ephemeralPubKey, bytes metadata⟩ with
      | found ss => exact ⟨ss, rfl⟩
      | not_processed =>
        rw [hs] at h
        cases h
      | skip stage =>
        rw [hs] at h
        cases stage <;> cases h
  · constructor
    · rintro ⟨ss, h⟩
      exfalso
      obtain ⟨_, _, _, _, _, ha⟩ := (ERC8441.scan_eq_found_iff' _ _ _).1 h
      obtain ⟨_, Q, _, _, hQ⟩ := ERC8441.stealth_address_eq_some ha
      replace hQ : ERC8441.address repoHashes Q = bytes stealthAddress := hQ
      apply haddr
      rw [← bytes_length, ← hQ, ERC8441.address, ERC8441.slice_length]
      exact (bytes_length _).trans (keccak256_length _) |>.ge
    · intro h
      exfalso
      unfold scanBytes at h
      split_ifs at h with h₁ h₂
      exact haddr h₂.2.2

/-- The hypotheses of `outcome_scan` hold together for every decapsulation function, with a `kem`
that calls it. -/
theorem outcome_scan_hypotheses_inhabited (decapsPq : DK → Ct1024 → MLKEM.SharedSecret) (dk : DK)
    (dkBytes : ERC8441.Bytes) :
    ∃ (kem : ERC8441.Kem) (viewingSk : ZMod Secp256k1.n) (metaAddr : Erc8441MetaAddress)
      (stealthAddress : ByteArray),
      viewingSk ≠ 0 ∧ metaAddr.spendingPub ≠ .zero ∧
      (∀ ct : ByteArray, ct.size = 1568 → kem.Decaps_internal dkBytes (bytes ct) =
        bytes (vecToByteArray (decapsPq dk (ctOfBytes ct)))) ∧ stealthAddress.size = 20 :=
  ⟨⟨fun _ _ => ([], []), fun _ _ => ([], []),
      fun _ ct => bytes (vecToByteArray (decapsPq dk (ctOfBytes ⟨ct.toArray⟩)))⟩,
    1, ⟨generator, generator, ⟨ByteArray.empty, Vector.replicate 32 0⟩⟩,
    ⟨Array.replicate 20 0⟩, by decide +kernel, generator_ne_zero, fun _ _ => rfl, rfl⟩

end PqStealth.Erc8441.ErcModel
