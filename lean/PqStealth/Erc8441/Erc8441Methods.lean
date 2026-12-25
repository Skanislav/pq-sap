import PqStealth.Erc8441.Scheme3Bytes
import PqStealth.Erc8441.Secp256k1Sec2

/-!
# The three ERC-5564 methods of ERC-8441 §2.8

The three methods of §2.8 at the ERC's byte interface: the caller's keys and the announcement
fields are `ByteArray`s, and the methods keep the ERC's distinction between a skip-like `false`
and an error.

ML-KEM-1024 is not executable in Lean (the pinned hashes are FFI `opaque`), so the three ML-KEM
operations the methods need are a parameter, `KemOps`: expanding `(d, z)` into `(ek, dk)`,
decapsulation, and the encapsulation the sender's randomness fixes. Every theorem that relates
the methods to each other states the agreement it needs of those three as a hypothesis.

## Main definitions

* `PqStealth.Erc8441.generateStealthAddress`: takes the 1634-byte meta-address and the
  announcement's randomness, and returns the wire announcement of §3
* `PqStealth.Erc8441.computeStealthKey`: returns the one-time secret key of §2.6; fails on a
  malformed announcement or address mismatch
* `PqStealth.Erc8441.KemOps`: the ML-KEM-1024 operations the methods need, as a parameter
* `PqStealth.Erc8441.checkStealthAddress`: returns whether the announcement is the caller's, from
  the tracking key and spending public key
* `PqStealth.Erc8441.decodeTrackingKey`: the decoder of the 96-byte tracking key
  `viewing_ec ‖ d ‖ z`
* `PqStealth.Erc8441.metaOfKeys`: the meta-address a tracking key and a spending public key
  determine

## Main statements

* `PqStealth.Erc8441.decodeTrackingKey_eq_error_of_size_ne`: a tracking key of any length other
  than 96 bytes is an error
* `PqStealth.Erc8441.decodeTrackingKey_eq_error_of_scalar`: a tracking key whose `viewing_ec` is
  outside `[1, n − 1]` is an error
* `PqStealth.Erc8441.checkStealthAddress_eq_error_of_viewingKey`: a malformed caller key is an
  error, never a `false`
* `PqStealth.Erc8441.checkStealthAddress_eq_error_of_spendingPubKey`: a `spendingPubKey` that is
  not a valid compressed point is an error
* `PqStealth.Erc8441.checkStealthAddress_isOk`: with well-formed caller keys the method answers,
  for every announcement field
* `PqStealth.Erc8441.checkStealthAddress_eq_ok_false_of_size_ne`: an `ephemeralPubKey` of the wrong
  length is `false`, not an error
* `PqStealth.Erc8441.scanBytes_eq_matched_iff_checkStealthAddress`: the scanner matches exactly
  when `checkStealthAddress` returns `true`, on metadata carrying the derived view tag
* `PqStealth.Erc8441.computeStealthKey_eq_error_spendingScalar`: a `spendingKey` that is not the
  32-byte encoding of a scalar in `[1, n − 1]` is an error

## References

* [ERC5564]: the three method signatures that §2.8 uses unchanged
-/

open MLKEM MLKEM.Concrete

namespace PqStealth.Erc8441

/-! ## Errors and the tracking key -/

/-- A method error (§2.7, §2.8): the caller's own key is malformed, the meta-address is not
usable, or the method must fail rather than return a value. -/
inductive MethodError where
  /-- `viewingKey` is not 96 bytes. -/
  | viewingKeySize
  /-- The tracking key's `viewing_ec` is not a scalar in `[1, n − 1]`. -/
  | viewingScalar
  /-- `spendingPubKey` is not a valid compressed point. -/
  | spendingPubKey
  /-- `spendingKey` is not the 32-byte encoding of a scalar in `[1, n − 1]`. -/
  | spendingScalar
  /-- The meta-address is not 1634 bytes, or either point is invalid (§2.2). -/
  | metaAddress
  /-- `ek` fails FIPS 203's encapsulation input check (§2.7, "error, at encapsulation"). -/
  | ekRejected
  /-- The ephemeral scalar `esk` is not in `[1, n − 1]`, so the sender must draw again (§2.4). -/
  | ephemeralScalar
  /-- `H(ss)` failed its range check, so the sender must draw again (§2.4). -/
  | offsetFailed
  /-- The stealth point is the identity. -/
  | stealthPoint
  /-- `ephemeralPubKey` is malformed, so `computeStealthKey` must fail (§2.8). -/
  | ephemeralPubKey
  /-- The derived address is not the announced one, so `computeStealthKey` must fail (§2.6). -/
  | addressMismatch
  deriving DecidableEq, Repr

/-- The 96-byte tracking key `viewing_ec ‖ d ‖ z` of §2.1. -/
structure TrackingKey where
  /-- The ECDH viewing secret. -/
  viewingSk : Scalar
  /-- The ML-KEM key-generation seed `d`. -/
  d : MLKEM.Seed32
  /-- The ML-KEM implicit-rejection seed `z`. -/
  z : MLKEM.Seed32

theorem extract_size_of_size96 {b : ByteArray} (hb : b.size = 96) {i : Nat} (hi : i + 32 ≤ 96) :
    (b.extract i (i + 32)).data.size = 32 := by
  rw [ByteArray.data_extract, Array.size_extract, ByteArray.size_data, hb]
  omega

/-- **The tracking-key decoder (§2.8).** `viewingKey` is the 96-byte tracking key
`viewing_ec ‖ d ‖ z`; any other length is an error, and so is a `viewing_ec` outside
`[1, n − 1]`. Neither is a `false`. -/
def decodeTrackingKey (b : ByteArray) : Except MethodError TrackingKey :=
  if hb : b.size = 96 then
    match h : offsetOfBase (b.extract 0 32) with
    | none => .error .viewingScalar
    | some v =>
      .ok ⟨v, ⟨(b.extract 32 64).data, extract_size_of_size96 hb (i := 32) (by omega)⟩,
        ⟨(b.extract 64 96).data, extract_size_of_size96 hb (i := 64) (by omega)⟩⟩
  else .error .viewingKeySize

/-- The ML-KEM-1024 operations the methods need, as a parameter: expanding a tracking key's
`(d, z)` into `(ek, dk)`, decapsulation, and the encapsulation fixed by the sender's randomness.
VCVio's pinned ML-KEM hashes are FFI `opaque`, so none of the three is executable here. -/
structure KemOps (DK : Type) where
  /-- `(ek, dk) = ML-KEM.KeyGen_internal(d, z)`. -/
  expand : MLKEM.Seed32 → MLKEM.Seed32 → Ek1024 × DK
  /-- `ML-KEM.Decaps(dk, ct)`. -/
  decaps : DK → Ct1024 → MLKEM.SharedSecret
  /-- `ML-KEM.Encaps(ek)` at the randomness the sender drew. -/
  encaps : Ek1024 → Ct1024 × MLKEM.SharedSecret

variable {DK : Type}

/-- The point of a scalar, obtained through its compressed encoding, so that no group instance
is needed at the byte interface. -/
def pointOfScalar (t : Scalar) : Option Secp256k1Point :=
  decodePoint (compressBytesC (mulC t.val (toXY generator)))

/-- The meta-address a tracking key and a spending public key determine: the scanner's
"recompute `viewing_pk_ec` and `ek` from the tracking key" of §2.5. -/
def metaOfKeys (ops : KemOps DK) (tk : TrackingKey) (S : Secp256k1Point) :
    Option Erc8441MetaAddress :=
  (pointOfScalar tk.viewingSk).map fun V =>
    { spendingPub := S, viewingPub := V, encapsulationKey := (ops.expand tk.d tk.z).1 }

/-! ## `generateStealthAddress` (§2.4, §2.8) -/

/-- **§2.8 `generateStealthAddress`.** The meta-address is decoded and its `ek` checked (§2.2),
then the announcement of §2.4 is computed from the ephemeral scalar and the encapsulation
`ops.encaps` returns. A failing offset or an identity stealth point is an error: the ERC's sender
draws fresh randomness and calls again, and so is an ephemeral scalar outside `[1, n − 1]`
(§1: `esk · G` is then the identity, which has no compressed encoding). -/
def generateStealthAddress (ops : KemOps DK) (esk : Scalar) (metaBytes : ByteArray) :
    Except MethodError WireAnnouncement :=
  match decodeMetaAddress metaBytes with
  | none => .error .metaAddress
  | some m =>
    if ekCheck m.encapsulationKey = false then .error .ekRejected
    else match pointOfScalar esk with
    | none => .error .ephemeralScalar
    | some _ =>
      let epkRaw := compressBytesC (mulC esk.val (toXY generator))
      let ck := ops.encaps m.encapsulationKey
      let ctRaw := ctBytes ck.1
      let ss := hybridCombine erc8441Ds (xCoordBytesC (mulC esk.val (toXY m.viewingPub)))
        (vecToByteArray ck.2) epkRaw ctRaw (compressBytes m.viewingPub)
        (ekBytes m.encapsulationKey)
      match offsetScalar ss with
      | none => .error .offsetFailed
      | some t =>
        match addC (toXY m.spendingPub) (mulC t.val (toXY generator)) with
        | none => .error .stealthPoint
        | some Q =>
          .ok ⟨3, ethAddressC (some Q), epkRaw ++ ctRaw, viewTag ss⟩

/-! ## `checkStealthAddress` (§2.5, §2.8) -/

/-- **§2.8 `checkStealthAddress`.** The caller's own keys are checked first and a malformed one
is an error, never a `false`: a broken key must not look like a scan that finds nothing. With
well-formed keys the method answers `true` or `false` for every announcement field, including a
malformed `ephemeralPubKey`, a failing offset and an address mismatch. It receives neither the
schemeId nor the metadata, so it performs no view-tag check; a scanner checks those separately
(`scanBytes`). -/
def checkStealthAddress (ops : KemOps DK) (stealthAddress ephemeralPubKey viewingKey
    spendingPubKey : ByteArray) : Except MethodError Bool :=
  match decodeTrackingKey viewingKey with
  | .error e => .error e
  | .ok tk =>
    match decodePoint spendingPubKey with
    | none => .error .spendingPubKey
    | some S =>
      match metaOfKeys ops tk S with
      | none => .error .spendingPubKey
      | some m =>
        if ephemeralPubKey.size = 1601 ∧ stealthAddress.size = 20 then
          match decodePoint (ephemeralPubKey.extract 0 33) with
          | none => .ok false
          | some E =>
            let ss := scanSecret ops.decaps (tk.viewingSk.val : ZMod Secp256k1.n)
              (ops.expand tk.d tk.z).2 m E (ephemeralPubKey.extract 0 33)
              (ephemeralPubKey.extract 33 1601)
            match offsetScalar ss with
            | none => .ok false
            | some t =>
              match addC (toXY m.spendingPub) (mulC t.val (toXY generator)) with
              | none => .ok false
              | some Q => .ok (decide (ethAddressC (some Q) = stealthAddress))
        else .ok false

/-! ## `computeStealthKey` (§2.6, §2.8) -/

/-- **§2.8 `computeStealthKey`.** The one-time secret `(spending_sk + H(ss)) mod n` of §2.6.
`spendingKey` is the 32-byte encoding of §1 (`decodeScalar`); any other length is an error, as
is a value outside `[1, n − 1]`. The method fails rather than returning a key when
`ephemeralPubKey` is malformed, when the offset fails, or when the address of the derived key is
not the announced one — the check of §2.6, and the reason ERC-5564 passes `stealthAddress` in. -/
def computeStealthKey (ops : KemOps DK) (stealthAddress ephemeralPubKey viewingKey
    spendingKey : ByteArray) : Except MethodError (ZMod Secp256k1.n) :=
  match decodeTrackingKey viewingKey with
  | .error e => .error e
  | .ok tk =>
    match decodeScalar spendingKey with
    | none => .error .spendingScalar
    | some s =>
      match pointOfScalar s with
      | none => .error .spendingScalar
      | some S =>
        match metaOfKeys ops tk S with
        | none => .error .spendingPubKey
        | some m =>
          if ephemeralPubKey.size = 1601 ∧ stealthAddress.size = 20 then
            match decodePoint (ephemeralPubKey.extract 0 33) with
            | none => .error .ephemeralPubKey
            | some E =>
              let ss := scanSecret ops.decaps (tk.viewingSk.val : ZMod Secp256k1.n)
                (ops.expand tk.d tk.z).2 m E (ephemeralPubKey.extract 0 33)
                (ephemeralPubKey.extract 33 1601)
              match offsetScalar ss with
              | none => .error .offsetFailed
              | some t =>
                let sk : ZMod Secp256k1.n := (s.val : ZMod Secp256k1.n) + (t.val : ZMod Secp256k1.n)
                match mulC sk.val (toXY generator) with
                | none => .error .stealthPoint
                | some Q =>
                  if ethAddressC (some Q) = stealthAddress then .ok sk
                  else .error .addressMismatch
          else .error .ephemeralPubKey

/-- The master spending key is recovered from a one-time key and the payment secret, which is
why §2.6 forbids disclosing both: `spending_sk = (stealth_sk − H(ss)) mod n`. -/
def masterOfStealthKey (sk : ZMod Secp256k1.n) (ss : ByteArray) : Option (ZMod Secp256k1.n) :=
  (offsetScalar ss).map fun t => sk - (t.val : ZMod Secp256k1.n)

/-! ## The caller's own keys decide error versus `false` -/

section Theorems

variable (ops : KemOps DK)

/-- A tracking key of any length other than 96 bytes is an error. -/
theorem decodeTrackingKey_eq_error_of_size_ne {b : ByteArray} (h : b.size ≠ 96) :
    decodeTrackingKey b = .error .viewingKeySize := by
  unfold decodeTrackingKey
  rw [dite_eq_right h]

/-- A tracking key whose `viewing_ec` is outside `[1, n − 1]` is an error. -/
theorem decodeTrackingKey_eq_error_of_scalar {b : ByteArray} (hb : b.size = 96)
    (h : offsetOfBase (b.extract 0 32) = none) :
    decodeTrackingKey b = .error .viewingScalar := by
  unfold decodeTrackingKey
  rw [dite_eq_left hb]
  split
  · rfl
  · next v hv =>
    rw [h] at hv
    cases hv

/-- A decoded tracking key has a positive viewing secret and comes from 96 bytes. -/
theorem decodeTrackingKey_eq_ok {b : ByteArray} {tk : TrackingKey}
    (h : decodeTrackingKey b = .ok tk) : b.size = 96 ∧ 0 < tk.viewingSk.val := by
  unfold decodeTrackingKey at h
  by_cases hb : b.size = 96
  · rw [dite_eq_left hb] at h
    refine ⟨hb, ?_⟩
    split at h
    · cases h
    · next v hv =>
      cases h
      exact offsetOfBase_pos hv
  · rw [dite_eq_right hb] at h
    cases h

/-- **A malformed caller key is an error, never a `false`.** -/
theorem checkStealthAddress_eq_error_of_viewingKey {stealthAddress ephemeralPubKey viewingKey
    spendingPubKey : ByteArray} (h : (decodeTrackingKey viewingKey).toOption = none) :
    ∃ e, checkStealthAddress ops stealthAddress ephemeralPubKey viewingKey spendingPubKey =
      .error e := by
  unfold checkStealthAddress
  cases hd : decodeTrackingKey viewingKey with
  | error e => exact ⟨e, rfl⟩
  | ok tk =>
    rw [hd] at h
    cases h

/-- A `spendingPubKey` that is not a valid compressed point is an error. -/
theorem checkStealthAddress_eq_error_of_spendingPubKey {stealthAddress ephemeralPubKey viewingKey
    spendingPubKey : ByteArray} (h : decodePoint spendingPubKey = none) :
    (decodeTrackingKey viewingKey).toOption ≠ none →
      checkStealthAddress ops stealthAddress ephemeralPubKey viewingKey spendingPubKey =
        .error .spendingPubKey := by
  intro hne
  unfold checkStealthAddress
  cases hd : decodeTrackingKey viewingKey with
  | error e =>
    rw [hd] at hne
    exact absurd rfl hne
  | ok tk =>
    dsimp only
    rw [h]

/-- A cascade of three `Option` matches whose every exit is an answer returns an answer. The
functions are parameters, so that checking the case analysis never unfolds the scanner's hashes
or the curve arithmetic. -/
private theorem exists_eq_ok_of_cascade (o : Option Secp256k1Point)
    (offset : ByteArray → Option Scalar)
    (secret : Secp256k1Point → ByteArray → ByteArray → ByteArray) (epkRaw ctRaw : ByteArray)
    (add : XY → XY → XY) (P : XY) (mul : Nat → XY → XY) (G : XY) (addr : XY → ByteArray)
    (stealthAddress : ByteArray) :
    ∃ b, (match o with
      | none => Except.ok false
      | some E =>
        match offset (secret E epkRaw ctRaw) with
        | none => Except.ok false
        | some t =>
          match add P (mul t.val G) with
          | none => Except.ok false
          | some Q => Except.ok (decide (addr (some Q) = stealthAddress)) :
        Except MethodError Bool) = Except.ok b := by
  cases o with
  | none => exact ⟨false, rfl⟩
  | some E =>
    dsimp only
    cases offset (secret E epkRaw ctRaw) with
    | none => exact ⟨false, rfl⟩
    | some t =>
      dsimp only
      cases add P (mul t.val G) with
      | none => exact ⟨false, rfl⟩
      | some Q => exact ⟨_, rfl⟩

/-- **With well-formed caller keys the method answers, for every announcement field.** A
malformed `ephemeralPubKey`, a failing offset and an address mismatch are all `false`. -/
theorem checkStealthAddress_isOk {stealthAddress ephemeralPubKey viewingKey spendingPubKey :
    ByteArray} {tk : TrackingKey} {S : Secp256k1Point} {m : Erc8441MetaAddress}
    (htk : decodeTrackingKey viewingKey = .ok tk) (hS : decodePoint spendingPubKey = some S)
    (hm : metaOfKeys ops tk S = some m) :
    ∃ b, checkStealthAddress ops stealthAddress ephemeralPubKey viewingKey spendingPubKey =
      .ok b := by
  unfold checkStealthAddress
  rw [htk]
  dsimp only
  rw [hS]
  dsimp only
  rw [hm]
  dsimp only
  by_cases hc : ephemeralPubKey.size = 1601 ∧ stealthAddress.size = 20
  · rw [ite_eq_left hc]
    exact exists_eq_ok_of_cascade (decodePoint (ephemeralPubKey.extract 0 33)) offsetScalar
      (scanSecret ops.decaps (tk.viewingSk.val : ZMod Secp256k1.n) (ops.expand tk.d tk.z).2 m)
      (ephemeralPubKey.extract 0 33) (ephemeralPubKey.extract 33 1601) addC (toXY m.spendingPub)
      mulC (toXY generator) ethAddressC stealthAddress
  · rw [ite_eq_right hc]
    exact ⟨false, rfl⟩

/-- An `ephemeralPubKey` of the wrong length is `false`, not an error. -/
theorem checkStealthAddress_eq_ok_false_of_size_ne {stealthAddress ephemeralPubKey viewingKey
    spendingPubKey : ByteArray} {tk : TrackingKey} {S : Secp256k1Point} {m : Erc8441MetaAddress}
    (htk : decodeTrackingKey viewingKey = .ok tk) (hS : decodePoint spendingPubKey = some S)
    (hm : metaOfKeys ops tk S = some m) (h : ephemeralPubKey.size ≠ 1601) :
    checkStealthAddress ops stealthAddress ephemeralPubKey viewingKey spendingPubKey =
      .ok false := by
  unfold checkStealthAddress
  rw [htk]
  dsimp only
  rw [hS]
  dsimp only
  rw [hm]
  dsimp only
  rw [ite_eq_right (fun hc => h hc.1)]

/-! ## The methods and the scanner agree -/

/-- The address stage on an arbitrary stealth point: the scanner reports `matched` exactly when
the method answers `true`. -/
private theorem addressStage_eq_matched_iff (o : XY) (stealthAddress : ByteArray) :
    (match o with
      | none => ScanOutcome.skipAddress
      | some Q =>
        if ethAddressC (some Q) = stealthAddress then ScanOutcome.matched
        else ScanOutcome.skipAddress) = ScanOutcome.matched ↔
      (match o with
        | none => (Except.ok false : Except MethodError Bool)
        | some Q => Except.ok (decide (ethAddressC (some Q) = stealthAddress))) =
        Except.ok true := by
  cases o with
  | none => exact ⟨nofun, nofun⟩
  | some Q =>
    show (if ethAddressC (some Q) = stealthAddress then ScanOutcome.matched
        else ScanOutcome.skipAddress) = ScanOutcome.matched ↔
      (Except.ok (decide (ethAddressC (some Q) = stealthAddress)) : Except MethodError Bool) =
        Except.ok true
    by_cases hA : ethAddressC (some Q) = stealthAddress
    · rw [ite_eq_left hA, decide_eq_true hA]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rw [ite_eq_right hA, decide_eq_false hA]
      exact ⟨nofun, nofun⟩

/-- The entry stage on an arbitrary decoding `d` of `epk`: a point that does not decode is a
skip for the scanner and `false` for the method, and on a decoded point the two agree when
their later stages `F` and `G` do. -/
private theorem decodeStage_eq_matched_iff (d : Option Secp256k1Point)
    (F : Secp256k1Point → ScanOutcome) (G : Secp256k1Point → Except MethodError Bool) :
    (∀ E, d = some E → (F E = ScanOutcome.matched ↔ G E = Except.ok true)) →
      ((match d with
        | none => ScanOutcome.skipEntry
        | some E => F E) = ScanOutcome.matched ↔
        (match d with
          | none => (Except.ok false : Except MethodError Bool)
          | some E => G E) = Except.ok true) := by
  intro h
  cases d with
  | none => exact ⟨nofun, nofun⟩
  | some E => exact h E rfl

/-- **`checkStealthAddress` is the scanner without the schemeId and the view tag.** On an
announcement whose metadata carries the view tag the scanner derives, the two agree: the scanner
matches exactly when the method returns `true`. -/
theorem scanBytes_eq_matched_iff_checkStealthAddress {stealthAddress ephemeralPubKey metadata
    viewingKey spendingPubKey : ByteArray} {tk : TrackingKey} {S : Secp256k1Point}
    {m : Erc8441MetaAddress}
    (htk : decodeTrackingKey viewingKey = .ok tk) (hS : decodePoint spendingPubKey = some S)
    (hm : metaOfKeys ops tk S = some m) (hsize : ephemeralPubKey.size = 1601)
    (haddr : stealthAddress.size = 20) (hmeta : 1 ≤ metadata.size)
    (htag : ∀ E, decodePoint (ephemeralPubKey.extract 0 33) = some E →
      metadata.extract 0 1 = viewTag (scanSecret ops.decaps (tk.viewingSk.val : ZMod Secp256k1.n)
        (ops.expand tk.d tk.z).2 m E (ephemeralPubKey.extract 0 33)
        (ephemeralPubKey.extract 33 1601))) :
    (scanBytes ops.decaps (tk.viewingSk.val : ZMod Secp256k1.n) (ops.expand tk.d tk.z).2 m 3
        stealthAddress ephemeralPubKey metadata = .matched) ↔
      checkStealthAddress ops stealthAddress ephemeralPubKey viewingKey spendingPubKey =
        .ok true := by
  unfold scanBytes checkStealthAddress
  rw [ite_eq_left rfl, ite_eq_left (And.intro hsize (And.intro hmeta haddr))]
  simp only [htk, hS, hm]
  rw [ite_eq_left (And.intro hsize haddr)]
  refine decodeStage_eq_matched_iff _ _ _ fun E hE => ?_
  have htag' := htag E hE
  generalize scanSecret ops.decaps (tk.viewingSk.val : ZMod Secp256k1.n)
    (ops.expand tk.d tk.z).2 m E (ephemeralPubKey.extract 0 33)
    (ephemeralPubKey.extract 33 1601) = ss at htag' ⊢
  unfold scanFromSecret
  rw [ite_eq_left htag'.symm]
  generalize offsetScalar ss = o
  generalize toXY m.spendingPub = P
  cases o with
  | none => exact ⟨nofun, nofun⟩
  | some t =>
    exact addressStage_eq_matched_iff (addC P (mulC t.val (toXY generator))) stealthAddress

/-! ## `computeStealthKey` fails rather than returning a key -/

/-- A `spendingKey` that is not the 32-byte encoding of a scalar in `[1, n − 1]` is an error, not
a `false` and not a key (§2.8). -/
theorem computeStealthKey_eq_error_spendingScalar {stealthAddress ephemeralPubKey viewingKey
    spendingKey : ByteArray} {tk : TrackingKey} (htk : decodeTrackingKey viewingKey = .ok tk)
    (hs : decodeScalar spendingKey = none) :
    computeStealthKey ops stealthAddress ephemeralPubKey viewingKey spendingKey =
      .error .spendingScalar := by
  unfold computeStealthKey
  obtain ⟨g, hg⟩ : ∃ g : ByteArray → Option Scalar, offsetScalar = g := ⟨_, rfl⟩
  rw [hg, htk]
  dsimp only
  rw [hs]

/-- **A `spendingKey` of any length other than 32 bytes is an error (§1, §2.8)**, whatever its
value: `00 ‖ spending_sk` and a key with its leading zero byte dropped are both rejected. -/
theorem computeStealthKey_eq_error_of_spendingKey_size_ne {stealthAddress ephemeralPubKey
    viewingKey spendingKey : ByteArray} {tk : TrackingKey}
    (htk : decodeTrackingKey viewingKey = .ok tk) (h : spendingKey.size ≠ 32) :
    computeStealthKey ops stealthAddress ephemeralPubKey viewingKey spendingKey =
      .error .spendingScalar :=
  computeStealthKey_eq_error_spendingScalar ops htk (decodeScalar_eq_none_of_size_ne h)

/-- **A malformed `ephemeralPubKey` is an error, not a key (§2.8).** The caller's own keys are
checked first, so they are given here as well formed; a malformed one gives its own error
(`computeStealthKey_eq_error_spendingScalar`, `computeStealthKey_eq_error_of_spendingKey_size_ne`,
`decodeTrackingKey_eq_error_of_size_ne`). -/
theorem computeStealthKey_eq_error_of_size_ne {stealthAddress ephemeralPubKey viewingKey
    spendingKey : ByteArray} {tk : TrackingKey} {s : Scalar} {S : Secp256k1Point}
    {m : Erc8441MetaAddress} (htk : decodeTrackingKey viewingKey = .ok tk)
    (hs : decodeScalar spendingKey = some s) (hSs : pointOfScalar s = some S)
    (hm : metaOfKeys ops tk S = some m) (h : ephemeralPubKey.size ≠ 1601) :
    computeStealthKey ops stealthAddress ephemeralPubKey viewingKey spendingKey =
      .error .ephemeralPubKey := by
  unfold computeStealthKey
  obtain ⟨g, hg⟩ : ∃ g : ByteArray → Option Scalar, offsetScalar = g := ⟨_, rfl⟩
  rw [hg, htk]
  dsimp only
  rw [hs]
  dsimp only
  rw [hSs]
  dsimp only
  rw [hm]
  dsimp only
  exact ite_eq_right fun hc => h hc.1

/-- A key `computeStealthKey` returns is `s + t`, for the spending scalar `s` and the offset `t`
of the secret `ss` the method derived, and the point of that key has the announced address. -/
private theorem computeStealthKey_eq_ok {stealthAddress ephemeralPubKey viewingKey spendingKey :
    ByteArray} {sk : ZMod Secp256k1.n}
    (h : computeStealthKey ops stealthAddress ephemeralPubKey viewingKey spendingKey = .ok sk) :
    ∃ (s t : Scalar) (ss : ByteArray) (Q : Fp × Fp), decodeScalar spendingKey = some s ∧
      offsetScalar ss = some t ∧
      sk = (s.val : ZMod Secp256k1.n) + (t.val : ZMod Secp256k1.n) ∧
      mulC sk.val (toXY generator) = some Q ∧ ethAddressC (some Q) = stealthAddress := by
  unfold computeStealthKey at h
  obtain ⟨g, hg⟩ : ∃ g : ByteArray → Option Scalar, offsetScalar = g := ⟨_, rfl⟩
  rw [hg] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i s hs
  split at h
  · cases h
  split at h
  · cases h
  by_cases hsz : ephemeralPubKey.size = 1601 ∧ stealthAddress.size = 20
  swap
  · rw [ite_eq_right hsz] at h
    cases h
  rw [ite_eq_left hsz] at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  rename_i t ht
  split at h
  · cases h
  rename_i Q hQ
  by_cases haddr : ethAddressC (some Q) = stealthAddress
  swap
  · rw [ite_eq_right haddr] at h
    cases h
  rw [ite_eq_left haddr] at h
  cases h
  exact ⟨s, t, _, Q, hs, (congrFun hg _).trans ht, rfl, hQ, haddr⟩

/-- **The returned key's address is the announced one.** `computeStealthKey` performs the check
of §2.6, so whenever it returns a key, that key's address is `stealthAddress`. -/
theorem computeStealthKey_address_eq {stealthAddress ephemeralPubKey viewingKey spendingKey :
    ByteArray} {sk : ZMod Secp256k1.n}
    (h : computeStealthKey ops stealthAddress ephemeralPubKey viewingKey spendingKey = .ok sk) :
    ∃ Q, mulC sk.val (toXY generator) = some Q ∧ ethAddressC (some Q) = stealthAddress := by
  obtain ⟨_, _, _, Q, -, -, -, hQ, haddr⟩ := computeStealthKey_eq_ok ops h
  exact ⟨Q, hQ, haddr⟩

/-- **The returned key minus the payment's offset is the master key** (§2.6). For the secret `ss`
that `computeStealthKey` derives from the announcement, the expression `checkStealthAddress` and
`scanBytes` also hash, `masterOfStealthKey sk ss` is the spending scalar:
`spending_sk = (stealth_sk − H(ss)) mod n`. The hypotheses name the decoded tracking key, spending
point, meta-address and `epk`; a call that returns a key determines all four. -/
theorem masterOfStealthKey_computeStealthKey {stealthAddress ephemeralPubKey viewingKey
    spendingKey : ByteArray} {sk : ZMod Secp256k1.n} {tk : TrackingKey} {s : Scalar}
    {S E : Secp256k1Point} {m : Erc8441MetaAddress}
    (htk : decodeTrackingKey viewingKey = .ok tk) (hs : decodeScalar spendingKey = some s)
    (hSs : pointOfScalar s = some S) (hm : metaOfKeys ops tk S = some m)
    (hE : decodePoint (ephemeralPubKey.extract 0 33) = some E)
    (h : computeStealthKey ops stealthAddress ephemeralPubKey viewingKey spendingKey = .ok sk) :
    masterOfStealthKey sk (scanSecret ops.decaps (tk.viewingSk.val : ZMod Secp256k1.n)
      (ops.expand tk.d tk.z).2 m E (ephemeralPubKey.extract 0 33)
      (ephemeralPubKey.extract 33 1601)) = some (s.val : ZMod Secp256k1.n) := by
  unfold computeStealthKey at h
  unfold masterOfStealthKey
  obtain ⟨g, hg⟩ : ∃ g : ByteArray → Option Scalar, offsetScalar = g := ⟨_, rfl⟩
  rw [hg]
  rw [hg, htk] at h
  dsimp only at h
  rw [hs] at h
  dsimp only at h
  rw [hSs] at h
  dsimp only at h
  rw [hm] at h
  dsimp only at h
  by_cases hsz : ephemeralPubKey.size = 1601 ∧ stealthAddress.size = 20
  swap
  · rw [ite_eq_right hsz] at h
    cases h
  rw [ite_eq_left hsz, hE] at h
  dsimp only at h
  split at h
  · cases h
  rename_i t ht
  split at h
  · cases h
  rename_i Q _
  by_cases haddr : ethAddressC (some Q) = stealthAddress
  swap
  · rw [ite_eq_right haddr] at h
    cases h
  rw [ite_eq_left haddr] at h
  cases h
  rw [ht, Option.map_some, add_sub_cancel_right]

/-- **The one-time key's point is the blinded spending key, on coordinates.** For a spending
scalar `s` whose point decodes to `S`, `((s + t) mod n) · G = S + t · G`. The two inputs are the
SEC 2 facts this needs: `p` is prime, and `n · G` is the identity. -/
private theorem mulC_add_eq_addC_of_pointOfScalar (hp : Nat.Prime Secp256k1.p)
    (hG : mulC Secp256k1.n (toXY generator) = none) {s : Scalar} (t : Scalar)
    {S : Secp256k1Point} (hSs : pointOfScalar s = some S) :
    mulC ((s.val : ZMod Secp256k1.n) + (t.val : ZMod Secp256k1.n)).val (toXY generator) =
      addC (toXY S) (mulC t.val (toXY generator)) := by
  let _ := pointGroup hp
  have hlt : ∀ k : Nat, k < Secp256k1.n → k < 2 ^ 256 := fun k hk => lt_trans hk (by decide)
  have hnG : Secp256k1.n • generator = 0 := by
    apply toXY_injective
    rw [toXY_nsmul hp _ (by decide), hG]
    rfl
  have hS : S = s.val • generator := by
    unfold pointOfScalar at hSs
    have hc := (decodePoint_sound hSs).2
    rw [← toXY_nsmul hp _ (hlt _ s.isLt), compressBytesC_toXY] at hc
    exact compressBytes_injective hp hc
  have hmod : ((s.val + t.val) % Secp256k1.n) • generator =
      s.val • generator + t.val • generator := by
    rw [← add_nsmul]
    conv_rhs => rw [← Nat.mod_add_div (s.val + t.val) Secp256k1.n]
    rw [add_nsmul, mul_nsmul, hnG, nsmul_zero, add_zero]
  rw [hS, ← toXY_nsmul hp _ (hlt _ t.isLt), ← toXY_add hp,
    ← toXY_nsmul hp _ (hlt _ (ZMod.val_lt _)), ZMod.val_add, ZMod.val_natCast,
    ZMod.val_natCast, Nat.mod_eq_of_lt s.isLt, Nat.mod_eq_of_lt t.isLt, hmod]

/-- `computeStealthKey_isOk_iff_checkStealthAddress` from the two SEC 2 facts it needs: `p` is
prime, and `n · G` is the identity. -/
private theorem computeStealthKey_isOk_iff_checkStealthAddress_of_prime
    (hp : Nat.Prime Secp256k1.p) (hG : mulC Secp256k1.n (toXY generator) = none)
    {stealthAddress ephemeralPubKey viewingKey spendingKey spendingPubKey : ByteArray}
    {tk : TrackingKey} {s : Scalar} {S : Secp256k1Point} {m : Erc8441MetaAddress}
    (htk : decodeTrackingKey viewingKey = .ok tk) (hs : decodeScalar spendingKey = some s)
    (hSs : pointOfScalar s = some S) (hS : decodePoint spendingPubKey = some S)
    (hm : metaOfKeys ops tk S = some m) :
    (∃ sk, computeStealthKey ops stealthAddress ephemeralPubKey viewingKey spendingKey =
        .ok sk) ↔
      checkStealthAddress ops stealthAddress ephemeralPubKey viewingKey spendingPubKey =
        .ok true := by
  have key : ∀ t : Scalar,
      mulC ((s.val : ZMod Secp256k1.n) + (t.val : ZMod Secp256k1.n)).val (toXY generator) =
        addC (toXY S) (mulC t.val (toXY generator)) :=
    fun t => mulC_add_eq_addC_of_pointOfScalar hp hG t hSs
  have hmS : m.spendingPub = S := by
    unfold metaOfKeys at hm
    rw [Option.map_eq_some_iff] at hm
    obtain ⟨V, -, rfl⟩ := hm
    rfl
  unfold computeStealthKey checkStealthAddress
  obtain ⟨g, hg⟩ : ∃ g : ByteArray → Option Scalar, offsetScalar = g := ⟨_, rfl⟩
  rw [hg, htk]
  dsimp only
  rw [hs, hS]
  dsimp only
  rw [hSs]
  dsimp only
  rw [hm]
  dsimp only
  rw [hmS]
  by_cases hsz : ephemeralPubKey.size = 1601 ∧ stealthAddress.size = 20
  swap
  · rw [ite_eq_right hsz, ite_eq_right hsz]
    exact ⟨fun ⟨_, h⟩ => (by cases h), fun h => (by cases h)⟩
  rw [ite_eq_left hsz, ite_eq_left hsz]
  cases hE : decodePoint (ephemeralPubKey.extract 0 33) with
  | none =>
    dsimp only
    exact ⟨fun ⟨_, h⟩ => (by cases h), fun h => (by cases h)⟩
  | some E =>
    dsimp only
    cases ht : g (scanSecret ops.decaps (tk.viewingSk.val : ZMod Secp256k1.n)
        (ops.expand tk.d tk.z).2 m E (ephemeralPubKey.extract 0 33)
        (ephemeralPubKey.extract 33 1601)) with
    | none =>
      dsimp only
      exact ⟨fun ⟨_, h⟩ => (by cases h), fun h => (by cases h)⟩
    | some t =>
      dsimp only
      rw [key t]
      cases hQ : addC (toXY S) (mulC t.val (toXY generator)) with
      | none =>
        dsimp only
        exact ⟨fun ⟨_, h⟩ => (by cases h), fun h => (by cases h)⟩
      | some Q =>
        dsimp only
        by_cases haddr : ethAddressC (some Q) = stealthAddress
        · rw [ite_eq_left haddr, decide_eq_true haddr]
          exact ⟨fun _ => rfl, fun _ => ⟨_, rfl⟩⟩
        · rw [ite_eq_right haddr, decide_eq_false haddr]
          exact ⟨fun ⟨_, h⟩ => (by cases h), fun h => (by cases h)⟩

/-- **The method returns a key exactly when the check returns `true`**, for a caller whose
spending public key is the encoding of its spending key. -/
theorem computeStealthKey_isOk_iff_checkStealthAddress {stealthAddress ephemeralPubKey viewingKey
    spendingKey spendingPubKey : ByteArray} {tk : TrackingKey} {s : Scalar} {S : Secp256k1Point}
    {m : Erc8441MetaAddress} (htk : decodeTrackingKey viewingKey = .ok tk)
    (hs : decodeScalar spendingKey = some s) (hSs : pointOfScalar s = some S)
    (hS : decodePoint spendingPubKey = some S) (hm : metaOfKeys ops tk S = some m) :
    (∃ sk, computeStealthKey ops stealthAddress ephemeralPubKey viewingKey spendingKey =
        .ok sk) ↔
      checkStealthAddress ops stealthAddress ephemeralPubKey viewingKey spendingPubKey =
        .ok true :=
  computeStealthKey_isOk_iff_checkStealthAddress_of_prime ops Secp256k1.p_prime
    mulC_n_generator htk hs hSs hS hm

/-! ## The sender's announcement is the recipient's match -/

/-- The point of a scalar is that scalar's multiple of the generator. -/
private theorem pointOfScalar_eq (hp : Nat.Prime Secp256k1.p) {s : Scalar} {S : Secp256k1Point}
    (h : pointOfScalar s = some S) :
    letI := pointGroup hp
    S = s.val • generator := by
  let _ := pointGroup hp
  unfold pointOfScalar at h
  have hc := (decodePoint_sound h).2
  rw [← toXY_nsmul hp _ (lt_trans s.isLt (by decide)), compressBytesC_toXY] at hc
  exact compressBytes_injective hp hc

/-- **The two ECDH computations agree.** The sender's `esk · (v · G)` and the scanner's
`v · (esk · G)` have the same `x` coordinate, so neither side's `ss_ec` has to be assumed. -/
private theorem xCoordBytesC_ecdh_comm (hp : Nat.Prime Secp256k1.p) {esk v : Scalar}
    {E V : Secp256k1Point} (hE : pointOfScalar esk = some E) (hV : pointOfScalar v = some V) :
    xCoordBytesC (mulC esk.val (toXY V)) = xCoordBytesC (mulC v.val (toXY E)) := by
  let _ := pointGroup hp
  have hlt : ∀ k : Nat, k < Secp256k1.n → k < 2 ^ 256 := fun k hk => lt_trans hk (by decide)
  have hE' : E = esk.val • generator := pointOfScalar_eq hp hE
  have hV' : V = v.val • generator := pointOfScalar_eq hp hV
  have hcomm : esk.val • v.val • generator = v.val • esk.val • generator := by
    rw [← mul_nsmul, ← mul_nsmul, Nat.mul_comm]
  rw [hE', hV', ← toXY_nsmul hp _ (hlt _ esk.isLt), ← toXY_nsmul hp _ (hlt _ v.isLt), hcomm]

/-- **§2.4 and §2.5 agree at the byte level.** An announcement that `generateStealthAddress`
produces for a recipient is matched by that recipient's scanner and accepted by
`checkStealthAddress`. The remaining hypotheses are the ones Lean cannot discharge here:
decapsulation returns the encapsulated secret (`hdec`) and the encapsulated ciphertext is
size-correct (`hct`), both about the `KemOps` parameter, plus the meta-address being the one the
tracking key determines (`hm`, `hdecode`). The ECDH agreement is proved, not assumed. -/
theorem scanBytes_generateStealthAddress {metaBytes viewingKey spendingPubKey : ByteArray}
    {esk : Scalar} {w : WireAnnouncement} {tk : TrackingKey} {S : Secp256k1Point}
    {m : Erc8441MetaAddress}
    (htk : decodeTrackingKey viewingKey = .ok tk) (hS : decodePoint spendingPubKey = some S)
    (hm : metaOfKeys ops tk S = some m) (hdecode : decodeMetaAddress metaBytes = some m)
    (hdec : ops.decaps (ops.expand tk.d tk.z).2 (ops.encaps m.encapsulationKey).1 =
      (ops.encaps m.encapsulationKey).2)
    (hct : (ops.encaps m.encapsulationKey).1 ∈ mlkem1024WellFormedCt)
    (hgen : generateStealthAddress ops esk metaBytes = .ok w) :
    scanBytes ops.decaps (tk.viewingSk.val : ZMod Secp256k1.n) (ops.expand tk.d tk.z).2 m 3
        w.stealthAddress w.ephemeralPubKey w.metadata = .matched ∧
      checkStealthAddress ops w.stealthAddress w.ephemeralPubKey viewingKey spendingPubKey =
        .ok true := by
  have hV : pointOfScalar tk.viewingSk = some m.viewingPub := by
    unfold metaOfKeys at hm
    rw [Option.map_eq_some_iff] at hm
    obtain ⟨V, hV, rfl⟩ := hm
    exact hV
  unfold generateStealthAddress at hgen
  obtain ⟨g, hg⟩ : ∃ g : ByteArray → Option Scalar, offsetScalar = g := ⟨_, rfl⟩
  rw [hg, hdecode] at hgen
  dsimp only at hgen
  split_ifs at hgen with hek
  cases hEs : pointOfScalar esk with
  | none =>
    rw [hEs] at hgen
    cases hgen
  | some E =>
    rw [hEs] at hgen
    dsimp only at hgen
    have hE : decodePoint (compressBytesC (mulC esk.val (toXY generator))) = some E := hEs
    have hecdh : xCoordBytesC (mulC esk.val (toXY m.viewingPub)) =
        xCoordBytesC (mulC (tk.viewingSk.val : ZMod Secp256k1.n).val (toXY E)) := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt tk.viewingSk.isLt]
      exact xCoordBytesC_ecdh_comm Secp256k1.p_prime hEs hV
    have hepk : (compressBytesC (mulC esk.val (toXY generator))).size = 33 := by
      rw [← (decodePoint_sound hE).2, compressBytes_size]
    have hctsz := ctBytes_size hct
    have hsize : (compressBytesC (mulC esk.val (toXY generator)) ++
        ctBytes (ops.encaps m.encapsulationKey).1).size = 1601 := by
      rw [ByteArray.size_append, hepk, hctsz]
    obtain ⟨hx0, hx1⟩ := extract_append_parts
      (a := compressBytesC (mulC esk.val (toXY generator)))
      (b := ctBytes (ops.encaps m.encapsulationKey).1) (i := 33) (j := 1601) hepk.symm
      (by rw [hepk, hctsz])
    generalize hss : hybridCombine erc8441Ds (xCoordBytesC (mulC esk.val (toXY m.viewingPub)))
        (vecToByteArray (ops.encaps m.encapsulationKey).2)
        (compressBytesC (mulC esk.val (toXY generator)))
        (ctBytes (ops.encaps m.encapsulationKey).1) (compressBytes m.viewingPub)
        (ekBytes m.encapsulationKey) = ss at hgen
    have hsec : scanSecret ops.decaps (tk.viewingSk.val : ZMod Secp256k1.n)
        (ops.expand tk.d tk.z).2 m E (compressBytesC (mulC esk.val (toXY generator)))
        (ctBytes (ops.encaps m.encapsulationKey).1) = ss := by
      unfold scanSecret
      rw [ctOfBytes_ctBytes hct, hdec, ← hecdh, hss]
    cases ht : g ss with
    | none =>
      rw [ht] at hgen
      cases hgen
    | some t =>
      rw [ht] at hgen
      dsimp only at hgen
      cases hQ : addC (toXY m.spendingPub) (mulC t.val (toXY generator)) with
      | none =>
        rw [hQ] at hgen
        cases hgen
      | some Q =>
        rw [hQ] at hgen
        dsimp only at hgen
        cases hgen
        subst hg
        have haddr : (ethAddressC (some Q)).size = 20 := by
          obtain ⟨x, y⟩ := Q
          show ((Crypto.Keccak.keccak256 (fpBytes x ++ fpBytes y)).extract 12 32).size = 20
          rw [ByteArray.size_extract, keccak256_length]
          rfl
        dsimp only
        have hscan : scanBytes ops.decaps (tk.viewingSk.val : ZMod Secp256k1.n)
            (ops.expand tk.d tk.z).2 m 3 (ethAddressC (some Q))
            (compressBytesC (mulC esk.val (toXY generator)) ++
              ctBytes (ops.encaps m.encapsulationKey).1) (viewTag ss) = .matched := by
          unfold scanBytes
          rw [ite_eq_left rfl, ite_eq_left ⟨hsize, by rw [viewTag_length], haddr⟩, hx0, hx1, hE]
          dsimp only
          rw [hsec]
          unfold scanFromSecret
          rw [extract_zero_of_size (viewTag_length ss), ite_eq_left rfl, ht]
          dsimp only
          rw [hQ]
          dsimp only
          rw [ite_eq_left rfl]
        refine ⟨hscan, (scanBytes_eq_matched_iff_checkStealthAddress ops htk hS hm hsize haddr
          (by rw [viewTag_length]) ?_).mp hscan⟩
        intro E' hE'
        rw [hx0, hE] at hE'
        cases hE'
        rw [hx0, hx1, hsec, extract_zero_of_size (viewTag_length ss)]

/-! ## The hypotheses are jointly satisfiable -/

/-- A 96-byte tracking key whose `viewing_ec` passes the range check decodes, to a key with that
viewing secret. -/
private theorem exists_decodeTrackingKey_eq_ok {b : ByteArray} {v : Scalar} (hb : b.size = 96)
    (h : offsetOfBase (b.extract 0 32) = some v) :
    ∃ tk, decodeTrackingKey b = .ok tk ∧ tk.viewingSk = v := by
  unfold decodeTrackingKey
  rw [dite_eq_left hb]
  split
  · next hnone =>
    rw [h] at hnone
    cases hnone
  · next w hw =>
    rw [h] at hw
    cases hw
    exact ⟨_, rfl, rfl⟩

/-- The 32-byte big-endian encoding of `1` passes the scalar range check, as the scalar `1`. -/
private theorem offsetOfBase_bytesBE_one (h1 : 1 < Secp256k1.n) :
    offsetOfBase (bytesBE 1 32) = some ⟨1, h1⟩ := by
  have hnat : natOfBE (bytesBE 1 32) = 1 := natOfBE_bytesBE_32 1 (by decide)
  unfold offsetOfBase
  simp only [hnat]
  exact dite_eq_left ⟨Nat.one_pos, h1⟩

/-- The scalar `1` has the generator as its point. -/
private theorem pointOfScalar_one (hp : Nat.Prime Secp256k1.p) (h1 : 1 < Secp256k1.n) :
    pointOfScalar ⟨1, h1⟩ = some generator := by
  let _ := pointGroup hp
  unfold pointOfScalar
  rw [← toXY_nsmul hp 1 (by decide), one_nsmul, compressBytesC_toXY]
  exact (decodePoint_eq_some_iff hp).mpr ⟨generator_ne_zero, rfl⟩

/-- **An inhabitance witness for the sender/scanner agreement.** The hypotheses of
`scanBytes_generateStealthAddress` other than `hgen` hold together: there are a tracking key, a
spending public key, a meta-address and a `KemOps` whose decapsulation inverts its encapsulation
on a size-correct ciphertext. `hgen` itself cannot be witnessed here, because deciding it would
need ML-KEM-1024 and SHA-256 evaluation. -/
theorem scanBytes_generateStealthAddress_hypotheses_inhabited (hp : Nat.Prime Secp256k1.p) :
    ∃ (ops : KemOps Unit) (tk : TrackingKey) (S : Secp256k1Point) (m : Erc8441MetaAddress)
      (viewingKey spendingPubKey metaBytes : ByteArray),
      decodeTrackingKey viewingKey = .ok tk ∧ decodePoint spendingPubKey = some S ∧
      metaOfKeys ops tk S = some m ∧ decodeMetaAddress metaBytes = some m ∧
      ops.decaps (ops.expand tk.d tk.z).2 (ops.encaps m.encapsulationKey).1 =
        (ops.encaps m.encapsulationKey).2 ∧
      (ops.encaps m.encapsulationKey).1 ∈ mlkem1024WellFormedCt := by
  have h1 : 1 < Secp256k1.n := by decide
  have hvkSize : (bytesBE 1 32 ++ ByteArray.mk (Array.replicate 64 0)).size = 96 := by
    rw [ByteArray.size_append, bytesBE_size]
    exact congrArg (32 + ·) Array.size_replicate
  have hvkScalar : offsetOfBase
      ((bytesBE 1 32 ++ ByteArray.mk (Array.replicate 64 0)).extract 0 32) = some ⟨1, h1⟩ := by
    rw [(extract_append_parts (bytesBE_size 1 32).symm rfl).1]
    exact offsetOfBase_bytesBE_one h1
  obtain ⟨tk, htk, hv⟩ := exists_decodeTrackingKey_eq_ok hvkSize hvkScalar
  have hct : (ByteArray.mk (Array.replicate 1568 0)).size = 1568 := Array.size_replicate
  refine ⟨{ expand := fun d z => ((MLKEM.keygenInternal concreteNTTRingOps mlkem1024Encoding
              mlkem1024Primitives d z).1, ())
            decaps := fun _ _ => Vector.replicate 32 0
            encaps := fun _ => (ctOfBytes (ByteArray.mk (Array.replicate 1568 0)),
              Vector.replicate 32 0) },
    tk, generator,
    { spendingPub := generator, viewingPub := generator,
      encapsulationKey := (MLKEM.keygenInternal concreteNTTRingOps mlkem1024Encoding
        mlkem1024Primitives tk.d tk.z).1 },
    _, compressBytes generator, encodeMetaAddress _, htk,
    (decodePoint_eq_some_iff hp).mpr ⟨generator_ne_zero, rfl⟩, ?_,
    decodeMetaAddress_encodeMetaAddress hp generator_ne_zero generator_ne_zero
      (keygenInternal_mlkem1024_mem tk.d tk.z), rfl, ctOfBytes_mem hct⟩
  unfold metaOfKeys
  rw [hv, pointOfScalar_one hp h1]
  rfl

end Theorems

end PqStealth.Erc8441
