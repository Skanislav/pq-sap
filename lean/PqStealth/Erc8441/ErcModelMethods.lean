import PqStealth.Erc8441.ErcModelSender

/-!
# The recipient methods of the ERC-8441 Lean package agree with this repository's

`ERC8441.checkStealthAddress` and `ERC8441.computeStealthKey`, in the Lean package in the assets of
the ERC, and the methods of the same names in `Erc8441Methods` model the ERC-8441 §2.8 methods of a
recipient. This module proves that they agree on every input, as strings of bytes, when both use the
hash functions of this repository, the same key expansion and the same decapsulation.

The package returns `none` for every failure, and this repository names the failure, so the
comparison forgets the name. No statement here is a security statement.

## Main definitions

* `PqStealth.Erc8441.ErcModel.SameRecipientKem`: a `kem` of the package expands seeds and
  decapsulates as a `KemOps` does.

## Main statements

* `PqStealth.Erc8441.ErcModel.decode_tracking_bytes`: the tracking-key decoders agree.
* `PqStealth.Erc8441.ErcModel.checkStealthAddress_bytes`: the two checks agree.
* `PqStealth.Erc8441.ErcModel.computeStealthKey_bytes`: the two key derivations agree.
* `PqStealth.Erc8441.ErcModel.sameRecipientKem_inhabited`: every `KemOps` has such a `kem`.

## Implementation notes

`check_of`, `compute_of` and `computeStealthKey_of` state each method after its key checks. As in
`ErcModelSender`, the proofs keep the hash functions behind a variable, so that `dsimp` does not
evaluate them.
-/

open MLKEM MLKEM.Concrete

namespace PqStealth.Erc8441.ErcModel

variable {DK : Type} {ops : KemOps DK} {kem : ERC8441.Kem}

/-! ## Keys -/

/-- `kem` expands every pair of seeds to the encapsulation key of `ops`, and decapsulates every
1568-byte ciphertext under the expanded key as `ops` does. -/
def SameRecipientKem (ops : KemOps DK) (kem : ERC8441.Kem) : Prop :=
  ∀ d z : Seed32,
    (kem.KeyGen_internal (bytes (vecToByteArray d)) (bytes (vecToByteArray z))).1 =
        bytes (ekBytes (ops.expand d z).1) ∧
      ∀ ct : ByteArray, ct.size = 1568 →
        kem.Decaps_internal
            (kem.KeyGen_internal (bytes (vecToByteArray d)) (bytes (vecToByteArray z))).2
            (bytes ct) =
          bytes (vecToByteArray (ops.decaps (ops.expand d z).2 (ctOfBytes ct)))

/-- **The tracking-key decoders agree**, on every input. -/
theorem decode_tracking_bytes (b : ByteArray) :
    ERC8441.decode_tracking (bytes b) = (decodeTrackingKey b).toOption.map fun tk =>
      (tk.viewingSk.val, bytes (vecToByteArray tk.d), bytes (vecToByteArray tk.z)) := by
  rw [ERC8441.decode_tracking, bytes_length, ← bytes_extract, ← bytes_extract, ← bytes_extract,
    u256be_bytes]
  by_cases hb : b.size = 96
  · by_cases hv : 0 < natOfBE (b.extract 0 32) ∧ natOfBE (b.extract 0 32) < Secp256k1.n
    · have ho : offsetOfBase (b.extract 0 32) = some ⟨natOfBE (b.extract 0 32), hv.2⟩ :=
        dite_eq_left hv
      rw [ite_eq_left ⟨hb, hv⟩, decodeTrackingKey, dite_eq_left hb]
      split
      · next h => rw [ho] at h; cases h
      · next v h =>
        rw [ho] at h
        cases h
        rfl
    · rw [ite_eq_right (fun h => hv h.2),
        decodeTrackingKey_eq_error_of_scalar hb (dite_eq_right hv)]
      rfl
  · rw [ite_eq_right (fun h => hb h.1), decodeTrackingKey_eq_error_of_size_ne hb]
    rfl

/-- A valid scalar has an affine public key, in both models. -/
theorem exists_pointOfScalar {t : Scalar} (ht : 0 < t.val) :
    ∃ P : Secp256k1Point, P ≠ .zero ∧ pointOfScalar t = some P ∧
      ERC8441.mul t.val ERC8441.G = some (affine P) := by
  obtain ⟨P, hP, hmul⟩ := exists_mulC_generator ht
  refine ⟨P, hP, ?_, ?_⟩
  · rw [pointOfScalar, hmul, compressBytesC_toXY]
    exact (decodePoint_eq_some_iff Secp256k1.p_prime).2 ⟨hP, rfl⟩
  · rw [← xyNat_generator, mul_xyNat (t.isLt.trans (by decide)), hmul, some_affine hP]

/-- An address has 20 bytes. -/
theorem ethAddressC_size (Q : Fp × Fp) : (ethAddressC (some Q)).size = 20 := by
  rw [← bytes_length, ← address_bytes Q.1 Q.2, ERC8441.address, ERC8441.slice_length]
  exact (bytes_length _).trans (keccak256_length _) |>.ge

/-! ## The payment secret -/

/-- The payment secret that the methods of this repository derive, or `none` for a malformed
`ephemeralPubKey`. -/
def methodSecret (ops : KemOps DK) (tk : TrackingKey) (m : Erc8441MetaAddress)
    (epkCt : ByteArray) : Option ByteArray :=
  if epkCt.size = 1601 then
    (decodePoint (epkCt.extract 0 33)).map fun E =>
      scanSecret ops.decaps (tk.viewingSk.val : ZMod Secp256k1.n) (ops.expand tk.d tk.z).2 m E
        (epkCt.extract 0 33) (epkCt.extract 33 1601)
  else none

/-- The package derives the same payment secret. -/
theorem method_secret_bytes (hkem : SameRecipientKem ops kem) {tk : TrackingKey}
    (hv : 0 < tk.viewingSk.val) {S V : Secp256k1Point} (hV : V ≠ .zero)
    (hmul : ERC8441.mul tk.viewingSk.val ERC8441.G = some (affine V)) (epkCt : ByteArray) :
    ERC8441.method_secret repoHashes kem tk.viewingSk.val (bytes (vecToByteArray tk.d))
        (bytes (vecToByteArray tk.z)) (bytes epkCt) =
      (methodSecret ops tk ⟨S, V, (ops.expand tk.d tk.z).1⟩ epkCt).map bytes := by
  rw [ERC8441.method_secret, methodSecret, bytes_length, ERC8441.ephemeralPubKeyLength_eq, hmul]
  by_cases hsz : epkCt.size = 1601
  swap
  · rw [ite_eq_right hsz, ite_eq_right hsz]
    rfl
  rw [ite_eq_left hsz, ite_eq_left hsz]
  dsimp only
  unfold ERC8441.payment_secret
  simp only [ERC8441.pointLength_eq, ERC8441.ephemeralPubKeyLength_eq]
  rw [← bytes_extract, ← bytes_extract, decompress_bytes]
  cases hd : decodePoint (epkCt.extract 0 33) with
  | none => rfl
  | some E =>
    have hE := (decodePoint_sound hd).1
    have hct : (epkCt.extract 33 1601).size = 1568 := by
      rw [ByteArray.size_extract, hsz]
      rfl
    have hval : ((tk.viewingSk.val : ZMod Secp256k1.n)).val = tk.viewingSk.val :=
      ZMod.val_cast_of_lt tk.viewingSk.isLt
    have hz : (tk.viewingSk.val : ZMod Secp256k1.n) ≠ 0 := fun h => by
      rw [h, ZMod.val_zero] at hval
      omega
    have hec := ecdh_x_bytes hz hE
    rw [Option.bind_some, ← some_affine hE, Option.map_some, Option.map_some, scanSecret]
    generalize xCoordBytesC (mulC (tk.viewingSk.val : ZMod Secp256k1.n).val (toXY E)) = ssEc
      at hec ⊢
    rw [hval] at hec
    dsimp only
    rw [hec]
    dsimp only
    rw [(hkem tk.d tk.z).1, (hkem tk.d tk.z).2 _ hct, compress_affine hV, hybrid_combine_bytes]

/-! ## `checkStealthAddress` -/

/-- The stealth address of a payment secret in this repository. -/
def stealthAddressOf (S : Secp256k1Point) (ss : ByteArray) : Option ByteArray :=
  (offsetScalar ss).bind fun t =>
    (addC (toXY S) (mulC t.val (toXY generator))).map fun Q => ethAddressC (some Q)

theorem stealth_address_eq_map {S : Secp256k1Point} (hS : S ≠ .zero) (ss : ByteArray) :
    ERC8441.stealth_address repoHashes (affine S) (bytes ss) =
      (stealthAddressOf S ss).map bytes := by
  rw [stealth_address_bytes hS, stealthAddressOf, Option.map_bind]
  refine congrArg (offsetScalar ss).bind (funext fun t => ?_)
  rw [Function.comp_apply, Option.map_map]
  rfl

theorem stealthAddressOf_size {S : Secp256k1Point} {ss a : ByteArray}
    (h : stealthAddressOf S ss = some a) : a.size = 20 := by
  obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨Q, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ethAddressC_size Q

/-- `checkStealthAddress`, once the caller's keys are decoded. -/
theorem check_of {a e v s : ByteArray} {tk : TrackingKey} {S V : Secp256k1Point}
    (ht : decodeTrackingKey v = .ok tk) (hs : decodePoint s = some S)
    (hV : pointOfScalar tk.viewingSk = some V) :
    (checkStealthAddress ops a e v s).toOption =
      some (match methodSecret ops tk ⟨S, V, (ops.expand tk.d tk.z).1⟩ e with
        | none => false
        | some ss => decide (stealthAddressOf S ss = some a)) := by
  have hm : metaOfKeys ops tk S = some ⟨S, V, (ops.expand tk.d tk.z).1⟩ := by
    rw [metaOfKeys, hV, Option.map_some]
  have hsize : ∀ ss, stealthAddressOf S ss = some a → a.size = 20 :=
    fun _ => stealthAddressOf_size
  unfold stealthAddressOf at hsize
  unfold checkStealthAddress methodSecret stealthAddressOf
  obtain ⟨g, hg⟩ : ∃ g : ByteArray → Option Scalar, offsetScalar = g := ⟨_, rfl⟩
  rw [hg] at hsize ⊢
  rw [ht]
  dsimp only
  rw [hs]
  dsimp only
  rw [hm]
  dsimp only
  by_cases he : e.size = 1601
  swap
  · rw [ite_eq_right (fun h => he h.1), ite_eq_right he]
    rfl
  rw [ite_eq_left he]
  cases decodePoint (e.extract 0 33) with
  | none => split <;> rfl
  | some E =>
    rw [Option.map_some]
    dsimp only
    generalize scanSecret ops.decaps _ _ _ _ _ _ = ss
    by_cases ha : a.size = 20
    swap
    · rw [ite_eq_right (fun h => ha h.2), decide_eq_false (fun h => ha (hsize ss h))]
      rfl
    rw [ite_eq_left ⟨he, ha⟩]
    cases g ss with
    | none => rfl
    | some t =>
      rw [Option.bind_some]
      dsimp only
      cases addC (toXY S) (mulC t.val (toXY generator)) with
      | none => rfl
      | some Q =>
        rw [Option.map_some]
        exact congrArg some (decide_eq_decide.2 (Option.some_inj).symm)

/-- **The two checks agree**, on every input: they fail for the same keys of the caller, and
otherwise give the same answer. -/
theorem checkStealthAddress_bytes (hkem : SameRecipientKem ops kem)
    (stealthAddress ephemeralPubKey viewingKey spendingPubKey : ByteArray) :
    ERC8441.checkStealthAddress repoHashes kem (bytes stealthAddress) (bytes ephemeralPubKey)
        (bytes viewingKey) (bytes spendingPubKey) =
      (checkStealthAddress ops stealthAddress ephemeralPubKey viewingKey
        spendingPubKey).toOption := by
  rw [ERC8441.checkStealthAddress, decode_tracking_bytes, decompress_bytes]
  cases ht : decodeTrackingKey viewingKey with
  | error e =>
    rw [checkStealthAddress, ht]
    rfl
  | ok tk =>
    cases hs : decodePoint spendingPubKey with
    | none =>
      rw [checkStealthAddress, ht]
      dsimp only
      rw [hs]
      rfl
    | some S =>
      have hv := (decodeTrackingKey_eq_ok ht).2
      have hS := (decodePoint_sound hs).1
      obtain ⟨V, hV, hpt, hmul⟩ := exists_pointOfScalar hv
      rw [check_of ht hs hpt, Option.bind_some, ← some_affine hS]
      dsimp only [Except.toOption, Option.map_some]
      rw [method_secret_bytes hkem hv (S := S) hV hmul]
      cases methodSecret ops tk ⟨S, V, (ops.expand tk.d tk.z).1⟩ ephemeralPubKey with
      | none => rfl
      | some ss =>
        rw [Option.map_some]
        dsimp only
        rw [stealth_address_eq_map hS]
        refine congrArg some (decide_eq_decide.2 ?_)
        rw [← Option.map_some, (Option.map_injective bytes_injective).eq_iff]

/-! ## `computeStealthKey` -/

/-- The last steps of `computeStealthKey`: the one-time key, if its address is the announced one. -/
def stealthKeyOf (s : Scalar) (a ss : ByteArray) : Option (ZMod Secp256k1.n) :=
  (offsetScalar ss).bind fun t =>
    (mulC ((s.val : ZMod Secp256k1.n) + (t.val : ZMod Secp256k1.n)).val (toXY generator)).bind
      fun Q => if ethAddressC (some Q) = a then
        some ((s.val : ZMod Secp256k1.n) + (t.val : ZMod Secp256k1.n)) else none

theorem stealthKeyOf_size {s : Scalar} {a ss : ByteArray} {sk : ZMod Secp256k1.n}
    (h : stealthKeyOf s a ss = some sk) : a.size = 20 := by
  obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨Q, -, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with ha
  rw [← ha]
  exact ethAddressC_size Q

/-- `computeStealthKey`, once the caller's keys are decoded. -/
theorem compute_of {a e v k : ByteArray} {tk : TrackingKey} {s : Scalar} {S V : Secp256k1Point}
    (ht : decodeTrackingKey v = .ok tk) (hs : decodeScalar k = some s)
    (hS : pointOfScalar s = some S) (hV : pointOfScalar tk.viewingSk = some V) :
    (computeStealthKey ops a e v k).toOption =
      (methodSecret ops tk ⟨S, V, (ops.expand tk.d tk.z).1⟩ e).bind (stealthKeyOf s a) := by
  have hm : metaOfKeys ops tk S = some ⟨S, V, (ops.expand tk.d tk.z).1⟩ := by
    rw [metaOfKeys, hV, Option.map_some]
  have hsize : ∀ ss sk, stealthKeyOf s a ss = some sk → a.size = 20 :=
    fun _ _ => stealthKeyOf_size
  unfold stealthKeyOf at hsize
  unfold computeStealthKey methodSecret stealthKeyOf
  obtain ⟨g, hg⟩ : ∃ g : ByteArray → Option Scalar, offsetScalar = g := ⟨_, rfl⟩
  rw [hg] at hsize ⊢
  rw [ht]
  dsimp only
  rw [hs]
  dsimp only
  rw [hS]
  dsimp only
  rw [hm]
  dsimp only
  by_cases he : e.size = 1601
  swap
  · rw [ite_eq_right (fun h => he h.1), ite_eq_right he]
    rfl
  rw [ite_eq_left he]
  cases decodePoint (e.extract 0 33) with
  | none => split <;> rfl
  | some E =>
    rw [Option.map_some, Option.bind_some]
    dsimp only
    generalize scanSecret ops.decaps _ _ _ _ _ _ = ss
    by_cases ha : a.size = 20
    swap
    · rw [ite_eq_right (fun h => ha h.2)]
      exact (Option.eq_none_iff_forall_ne_some.2 fun sk hk => ha (hsize ss sk hk)).symm
    rw [ite_eq_left ⟨he, ha⟩]
    cases g ss with
    | none => rfl
    | some t =>
      rw [Option.bind_some]
      dsimp only
      cases mulC ((s.val : ZMod Secp256k1.n) + (t.val : ZMod Secp256k1.n)).val
          (toXY generator) with
      | none => rfl
      | some Q =>
        rw [Option.bind_some]
        dsimp only
        split <;> rfl

/-- The package's one-time key is the sum modulo `n`. -/
theorem stealth_sk_eq (s t : Scalar) :
    ERC8441.stealth_sk s.val t.val =
      ((s.val : ZMod Secp256k1.n) + (t.val : ZMod Secp256k1.n)).val := by
  rw [ZMod.val_add, ZMod.val_cast_of_lt s.isLt, ZMod.val_cast_of_lt t.isLt]
  rfl

/-- The package's `computeStealthKey`, once the caller's keys are decoded. -/
theorem computeStealthKey_of {hs : ERC8441.Hashes} {a e v k d z : ERC8441.Bytes} {x : Nat}
    (ht : ERC8441.decode_tracking v = some (x, d, z))
    (hk : k.length = 32 ∧ ERC8441.scalar_valid (ERC8441.u256be k)) :
    ERC8441.computeStealthKey hs kem a e v k =
      (ERC8441.method_secret hs kem x d z e).bind fun ss => (ERC8441.H hs ss).bind fun h =>
        (ERC8441.mul (ERC8441.stealth_sk (ERC8441.u256be k) h) ERC8441.G).bind fun Q =>
          if ERC8441.address hs Q = a then
            some (ERC8441.be 32 (ERC8441.stealth_sk (ERC8441.u256be k) h)) else none := by
  rw [ERC8441.computeStealthKey, ht]
  dsimp only
  rw [ite_eq_left hk]
  cases ERC8441.method_secret hs kem x d z e with
  | none => rfl
  | some ss =>
    rw [Option.bind_some]
    dsimp only
    cases ERC8441.H hs ss with
    | none => rfl
    | some h =>
      rw [Option.bind_some]
      dsimp only
      cases ERC8441.mul (ERC8441.stealth_sk (ERC8441.u256be k) h) ERC8441.G <;> rfl

theorem computeStealthKey_eq_none {hs : ERC8441.Hashes} {a e v k : ERC8441.Bytes}
    (hk : ¬(k.length = 32 ∧ ERC8441.scalar_valid (ERC8441.u256be k))) :
    ERC8441.computeStealthKey hs kem a e v k = none := by
  rw [ERC8441.computeStealthKey]
  cases ERC8441.decode_tracking v with
  | none => rfl
  | some t => exact ite_eq_right hk

/-- **The two key derivations agree**, on every input: they fail on the same inputs, and otherwise
return the same key, which the package encodes in 32 bytes. -/
theorem computeStealthKey_bytes (hkem : SameRecipientKem ops kem)
    (stealthAddress ephemeralPubKey viewingKey spendingKey : ByteArray) :
    ERC8441.computeStealthKey repoHashes kem (bytes stealthAddress) (bytes ephemeralPubKey)
        (bytes viewingKey) (bytes spendingKey) =
      (computeStealthKey ops stealthAddress ephemeralPubKey viewingKey
        spendingKey).toOption.map fun sk => ERC8441.be 32 sk.val := by
  have hd := decode_tracking_bytes viewingKey
  cases ht : decodeTrackingKey viewingKey with
  | error e =>
    rw [ht] at hd
    rw [ERC8441.computeStealthKey, hd, computeStealthKey, ht]
    rfl
  | ok tk =>
    rw [ht] at hd
    cases hs : decodeScalar spendingKey with
    | none =>
      rw [computeStealthKey_eq_none (decodeScalar_eq_none hs),
        computeStealthKey_eq_error_spendingScalar ops ht hs]
      rfl
    | some s =>
      obtain ⟨hlen, hval, hpos⟩ := decodeScalar_eq_some hs
      have hv := (decodeTrackingKey_eq_ok ht).2
      obtain ⟨V, hV, hpt, hmul⟩ := exists_pointOfScalar hv
      obtain ⟨S, -, hS, -⟩ := exists_pointOfScalar hpos
      rw [compute_of ht hs hS hpt,
        computeStealthKey_of hd ⟨hlen, by rw [hval]; exact ⟨hpos, s.isLt⟩⟩, hval,
        method_secret_bytes hkem hv (S := S) hV hmul]
      cases methodSecret ops tk ⟨S, V, (ops.expand tk.d tk.z).1⟩ ephemeralPubKey with
      | none => rfl
      | some ss =>
        rw [Option.map_some, Option.bind_some, Option.bind_some, stealthKeyOf, H_bytes]
        cases offsetScalar ss with
        | none => rfl
        | some t =>
          rw [Option.map_some, Option.bind_some, Option.bind_some, stealth_sk_eq]
          generalize (s.val : ZMod Secp256k1.n) + (t.val : ZMod Secp256k1.n) = sk
          rw [← xyNat_generator, mul_xyNat ((ZMod.val_lt sk).trans (by decide))]
          cases mulC sk.val (toXY generator) with
          | none => rfl
          | some Q =>
            obtain ⟨x, y⟩ := Q
            rw [xyNat, Option.map_some, Option.bind_some, Option.bind_some, address_bytes]
            by_cases ha : ethAddressC (some (x, y)) = stealthAddress
            · rw [ite_eq_left (congrArg bytes ha), ite_eq_left ha]
              rfl
            · rw [ite_eq_right (fun h => ha (bytes_injective h)), ite_eq_right ha]
              rfl

/-! ## The hypothesis -/

/-- A list of bytes as a seed, with zeros after its end. -/
def seedOf (l : ERC8441.Bytes) : Seed32 := Vector.ofFn fun i => l.getD i.val 0

theorem seedOf_bytes (d : Seed32) : seedOf (bytes (vecToByteArray d)) = d := by
  apply Vector.ext
  intro i hi
  rw [seedOf, Vector.getElem_ofFn]
  change d.toArray.toList.getD i 0 = _
  rw [List.getD_eq_getElem _ _ (by rw [Array.length_toList, Vector.size_toArray]; exact hi),
    Array.getElem_toList, Vector.getElem_toArray]

/-- Every `KemOps` has a `kem` that satisfies the hypothesis of the two theorems. Its decapsulation
key is `d ‖ z`. -/
theorem sameRecipientKem_inhabited (ops : KemOps DK) :
    ∃ kem : ERC8441.Kem, SameRecipientKem ops kem := by
  refine ⟨⟨fun d z => (bytes (ekBytes (ops.expand (seedOf d) (seedOf z)).1), d ++ z),
    fun _ _ => ([], []), fun dk ct => bytes (vecToByteArray (ops.decaps
      (ops.expand (seedOf (dk.take 32)) (seedOf (dk.drop 32))).2 (ctOfBytes ⟨ct.toArray⟩)))⟩,
    fun d z => ⟨?_, fun ct _ => ?_⟩⟩
  · dsimp only
    rw [seedOf_bytes, seedOf_bytes]
  · have hd : (bytes (vecToByteArray d)).length = 32 :=
      (bytes_length _).trans (vecToByteArray_size d)
    dsimp only
    rw [List.take_left' hd, List.drop_left' hd, seedOf_bytes, seedOf_bytes, mk_bytes]

end PqStealth.Erc8441.ErcModel
