import PqStealth.Erc8441.Erc8441Methods

/-!
# C exports of the ERC-8441 schemeId-3 byte layer

The executable definitions of the schemeId-3 byte layer, exported through Lean's C backend for
`ffi/pqstealth_ffi.c`, which builds `libpqstealth_ffi.so`. The library is a test oracle: the Rust
bindings under `rust/` run a Rust implementation against these definitions on sampled inputs and
replay the pinned vectors. That is differential evidence, not a proof that the Rust code is
correct.

Every export takes `ByteArray` arguments (and `scanExport` one `UInt64` schemeId) and returns
one `ByteArray`: byte 0 is a status, the remaining bytes the payload. Status `statusOk` is
success, `statusArgument` means an argument lies outside the wrapped definition's argument type,
and every other status is the wrapped definition's own rejection.

## Main definitions

* `PqStealth.Ffi.generateStealthAddressExport`: `generateStealthAddress` with the encapsulation
  supplied by the caller
* `PqStealth.Ffi.checkStealthAddressExport`: `checkStealthAddress` with the expanded `ek` and the
  decapsulation supplied by the caller
* `PqStealth.Ffi.computeStealthKeyExport`: `computeStealthKey`, supplied as for
  `checkStealthAddressExport`
* `PqStealth.Ffi.scanExport`: `scanBytes` with the decapsulation supplied by the caller
* `PqStealth.Ffi.suppliedKemOps`: the `KemOps` that returns caller-supplied ML-KEM values

## Implementation notes

ML-KEM-1024 stays a parameter, as in the proofs: the caller passes `ek`, `ct` and `ss_pq`, and
`suppliedKemOps` returns them. No wrapper adds scheme logic; each converts its arguments to the
wrapped definition's types, calls it and serialises the result. Error enums map to statuses by an
explicit `match`, never by constructor index, so the numbers in `ffi/pqstealth_ffi.h` are fixed
here. An `@[export]` function owns its arguments, so no parameter is borrowed (`@&`).
-/

open MLKEM MLKEM.Concrete

namespace PqStealth.Ffi

open PqStealth.Erc8441

/-! ## Results -/

/-- The status of a successful call. -/
def statusOk : UInt8 := 0

/-- The status of an `Option`-valued definition that returned `none`. -/
def statusNone : UInt8 := 1

/-- The status of an argument outside the wrapped definition's argument type. -/
def statusArgument : UInt8 := 100

/-- A result without payload. -/
def fail (status : UInt8) : ByteArray := ByteArray.mk #[status]

/-- A successful result carrying `payload`. -/
def ok (payload : ByteArray) : ByteArray := ByteArray.mk #[statusOk] ++ payload

/-- `some b` is a success with payload `b`, `none` the status `statusNone`. -/
def ofOption : Option ByteArray → ByteArray
  | some b => ok b
  | none => fail statusNone

/-- A boolean as one byte, `1` for `true`. -/
def boolByte (b : Bool) : ByteArray := ByteArray.mk #[if b then 1 else 0]

/-- The status of a key-generation error, as numbered in `ffi/pqstealth_ffi.h`. -/
def keygenStatus : KeygenError → UInt8
  | .seedLength => 1
  | .equalComponent => 2
  | .spendingScalar => 3
  | .viewingScalar => 4

/-- The status of a method error, as numbered in `ffi/pqstealth_ffi.h`. -/
def methodStatus : MethodError → UInt8
  | .viewingKeySize => 1
  | .viewingScalar => 2
  | .spendingPubKey => 3
  | .spendingScalar => 4
  | .metaAddress => 5
  | .ekRejected => 6
  | .ephemeralScalar => 7
  | .offsetFailed => 8
  | .stealthPoint => 9
  | .ephemeralPubKey => 10
  | .addressMismatch => 11

/-- The payload byte of a scan outcome, as numbered in `ffi/pqstealth_ffi.h`. -/
def scanCode : ScanOutcome → UInt8
  | .notScheme3 => 0
  | .skipEntry => 1
  | .skipTag => 2
  | .skipOffset => 3
  | .skipAddress => 4
  | .matched => 5

/-! ## Caller-supplied ML-KEM -/

/-- The ML-KEM operations as constants the caller supplies: `expand` returns `ek`, `decaps`
returns `ss`, and `encaps` returns `(ct, ss)`. -/
def suppliedKemOps (ek : Ek1024) (ct : Ct1024) (ss : MLKEM.SharedSecret) : KemOps Unit where
  expand := fun _ _ => (ek, ())
  decaps := fun _ _ => ss
  encaps := fun _ => (ct, ss)

/-- A placeholder `ek` for `generateStealthAddress`, which never calls `expand`: it encapsulates
to the meta-address's own key. -/
def unusedEk : Ek1024 := ⟨ByteArray.empty, Vector.replicate 32 0⟩

/-- A placeholder ciphertext for `checkStealthAddress` and `computeStealthKey`, which never call
`encaps`. -/
def unusedCt : Ct1024 := ctOfBytes ByteArray.empty

/-! ## Primitives -/

/-- SHA-256 of `msg`. Payload: the 32-byte digest. -/
@[export pqstealth_lean_sha256]
def sha256Export (msg : ByteArray) : ByteArray :=
  ok (EthLib.Cryptography.Hash.sha256 msg)

/-- `decodePoint`, re-encoded. Payload: the 33-byte compressed point. -/
@[export pqstealth_lean_decode_point]
def decodePointExport (point : ByteArray) : ByteArray :=
  ofOption ((decodePoint point).map compressBytes)

/-- The public key of a 32-byte big-endian scalar, range-checked by `offsetOfBase`. Payload: the
33-byte compressed point. -/
@[export pqstealth_lean_public_key]
def publicKeyExport (scalar : ByteArray) : ByteArray :=
  if scalar.size = 32 then
    ofOption (((offsetOfBase scalar).bind pointOfScalar).map compressBytes)
  else fail statusArgument

/-- The Ethereum address of a compressed point. Payload: 20 bytes. -/
@[export pqstealth_lean_eth_address]
def ethAddressExport (point : ByteArray) : ByteArray :=
  ofOption ((decodePoint point).map ethAddress)

/-- `decodeMetaAddress`, re-encoded. Payload: the 1634-byte meta-address. -/
@[export pqstealth_lean_decode_meta_address]
def decodeMetaAddressExport (metaBytes : ByteArray) : ByteArray :=
  ofOption ((decodeMetaAddress metaBytes).map encodeMetaAddress)

/-- `ekCheck` of a 1568-byte encapsulation key. Payload: one byte, `1` for `true`. -/
@[export pqstealth_lean_ek_check]
def ekCheckExport (ek : ByteArray) : ByteArray :=
  match ekOfBytes? ek with
  | none => fail statusArgument
  | some e => ok (boolByte (ekCheck e))

/-- `seedSplit`. Payload: `spending_sk ‖ viewing_sk ‖ d ‖ z`, 32 bytes each, the scalars
big-endian. -/
@[export pqstealth_lean_seed_split]
def seedSplitExport (seed : ByteArray) : ByteArray :=
  match seedSplit seed with
  | .error e => fail (keygenStatus e)
  | .ok s =>
    ok (bytesBE s.spendingSk.val 32 ++ bytesBE s.viewingSk.val 32 ++ vecToByteArray s.d ++
      vecToByteArray s.z)

/-- `hybridCombine` under the ERC-8441 domain separator. Payload: the 32-byte `ss`. -/
@[export pqstealth_lean_hybrid_combine]
def hybridCombineExport (ssEc ssPq epk ct viewingPkEc ek : ByteArray) : ByteArray :=
  ok (hybridCombine erc8441Ds ssEc ssPq epk ct viewingPkEc ek)

/-- `viewTag`. Payload: one byte. -/
@[export pqstealth_lean_view_tag]
def viewTagExport (ss : ByteArray) : ByteArray :=
  ok (viewTag ss)

/-- `offsetScalar`. Payload: the 32-byte big-endian offset. -/
@[export pqstealth_lean_offset_scalar]
def offsetScalarExport (ss : ByteArray) : ByteArray :=
  ofOption ((offsetScalar ss).map fun t => bytesBE t.val 32)

/-! ## The three methods and the scanner -/

/-- `generateStealthAddress` with the encapsulation `(ct, ssPq)` supplied by the caller. An `esk`
not below `n` has no `Scalar` value, so it is `statusArgument`; an `esk` of zero is passed on.
Payload: `stealthAddress` (20) `‖ ephemeralPubKey` (1601) `‖ metadata` (1). -/
@[export pqstealth_lean_generate_stealth_address]
def generateStealthAddressExport (metaBytes esk ct ssPq : ByteArray) : ByteArray :=
  match toVec? 32 ssPq with
  | none => fail statusArgument
  | some ss =>
    if esk.size = 32 ∧ ct.size = 1568 then
      if h : natOfBE esk < Secp256k1.n then
        match generateStealthAddress (suppliedKemOps unusedEk (ctOfBytes ct) ss)
            ⟨natOfBE esk, h⟩ metaBytes with
        | .error e => fail (methodStatus e)
        | .ok w => ok (w.stealthAddress ++ w.ephemeralPubKey ++ w.metadata)
      else fail statusArgument
    else fail statusArgument

/-- `checkStealthAddress` with `ek` as the expansion of the tracking key's `(d, z)` and `ssPq` as
the decapsulation result, both supplied by the caller. Payload: one byte, `1` for `true`. -/
@[export pqstealth_lean_check_stealth_address]
def checkStealthAddressExport
    (stealthAddress ephemeralPubKey viewingKey spendingPubKey ek ssPq : ByteArray) : ByteArray :=
  match ekOfBytes? ek, toVec? 32 ssPq with
  | some e, some ss =>
    match checkStealthAddress (suppliedKemOps e unusedCt ss) stealthAddress ephemeralPubKey
        viewingKey spendingPubKey with
    | .error err => fail (methodStatus err)
    | .ok b => ok (boolByte b)
  | _, _ => fail statusArgument

/-- `computeStealthKey`, with `ek` and `ssPq` supplied as for `checkStealthAddressExport`.
Payload: the 32-byte big-endian one-time secret key. -/
@[export pqstealth_lean_compute_stealth_key]
def computeStealthKeyExport
    (stealthAddress ephemeralPubKey viewingKey spendingKey ek ssPq : ByteArray) : ByteArray :=
  match ekOfBytes? ek, toVec? 32 ssPq with
  | some e, some ss =>
    match computeStealthKey (suppliedKemOps e unusedCt ss) stealthAddress ephemeralPubKey
        viewingKey spendingKey with
    | .error err => fail (methodStatus err)
    | .ok sk => ok (bytesBE sk.val 32)
  | _, _ => fail statusArgument

/-- `scanBytes` for the recipient `metaBytes` with viewing secret `viewingSk` (32 bytes,
big-endian) and the decapsulation result `ssPq`. Both are the recipient's own keys and are checked
whatever the schemeId. A `metaBytes` that does not decode is `statusNone`. A `viewingSk` not below
`n` is `statusArgument`, since it encodes no element of `ZMod n`. A zero `viewingSk` is passed on,
as `scanBytes` does not reject it (see `scanSecret`). Payload: one byte, the `scanCode` of the
outcome. -/
@[export pqstealth_lean_scan]
def scanExport (viewingSk metaBytes : ByteArray) (schemeId : UInt64)
    (stealthAddress ephemeralPubKey metadata ssPq : ByteArray) : ByteArray :=
  match toVec? 32 ssPq with
  | none => fail statusArgument
  | some ss =>
    if viewingSk.size = 32 ∧ natOfBE viewingSk < Secp256k1.n then
      match decodeMetaAddress metaBytes with
      | none => fail statusNone
      | some m =>
        ok (ByteArray.mk #[scanCode (scanBytes (fun _ _ => ss)
          (natOfBE viewingSk : ZMod Secp256k1.n) () m schemeId.toNat stealthAddress
          ephemeralPubKey metadata)])
    else fail statusArgument

end PqStealth.Ffi
