import PqStealth.Erc8441.Scheme3Bytes
import VCVio.OracleComp.QueryTracking.RandomOracle.Encoded

/-!
# From the ERC-8441 bytes to the typed scheme-3 game

Bridges between the byte layer of `Scheme3Bytes` and the typed scheme-3 model at the ERC-8441
byte functions (`erc8441Hybrid1024`, `Scheme3Secp256k1Concrete`):

* **Scanner**: with ML-KEM decapsulation
  `MLKEM.decapsInternal`, the byte scanner run on the wire encoding of a typed announcement
  reports `matched` exactly when the typed scheme-3 scan finds the hybrid secret `k` and the
  announcement's view tag and address are those of `k`, and moreover the ERC's offset of `k` is
  valid and the stealth point is not the identity. The last two conditions are the ERC's skips
  that the model's total offset (`offsetTotal`) and total address (`ethAddress`) do not have.
  `scan_erc8441_eq` computes the typed scan.
* **Combiner**: the bytes `scanBytes` hashes are the
  `concreteCombine secp256k1Packers1024 erc8441Ds` preimage of the decoded values, and decoded
  keys and ciphertexts lie in the size-correct domains on which the packers are injective
  (`decodeMetaAddress_sound`, `decodeAnnouncement_sound`).
* **Passive game** (`unlinkAdvantage_onBytes_eq`): the unlinkability game in which keys are
  published as 1634-byte meta-addresses, the sender decodes the registered bytes, and the
  adversary sees bytes, has the typed advantage of the named adversary `byteAdvTyped badv`, so
  the ERC-8441 capstone bound applies to it at that adversary.

* **Combiner random oracle on bytes**: modelling
  SHA3-256 as one random oracle on the byte strings it hashes (`erc8441CombinerEncoding`, an
  instance of VCVio's `RandomOracleEncoding`), a computation whose typed combiner queries all have
  a size-correct key and ciphertext (`Erc8441CombinerQueryInDomain`) has the same output
  distribution as with the typed combiner oracle `KEM.combinerSpec`, in which a raw byte string
  that is a combiner preimage is answered from the typed oracle at the size-correct query it
  encodes. Raw byte queries are unrestricted: the computation may hash a combiner preimage
  itself. The clash term of VCVio's bound vanishes because the packers are injective on
  size-correct queries (`not_clash_erc8441CombinerEncoding`) and the typed world caches no other
  (`erc8441CombinerEncoding_typedCache_mem`).

What is not claimed: the concrete SHA3-256 is not shown to be a random oracle (the last bridge
is a statement inside the random oracle model), and the ML-KEM primitives stay the model's. The
combiner bridge does not cover a computation that makes a typed query with a key or ciphertext
of another size: the packers pad and truncate, so such a query shares its byte preimage with a
size-correct one, which is a clash.

## Main definitions

* `PqStealth.StealthScheme.onBytes`: a scheme on the typed meta-addresses and announcements, run
  on their bytes.
* `PqStealth.Erc8441.byteAdvTyped`: the named reduction: a byte-level unlinkability adversary as
  a typed one.
* `PqStealth.Erc8441.mlkem1024DecapsInternal`: ML-KEM-1024 `Decaps_internal` with the pinned
  primitives.
* `PqStealth.Erc8441.erc8441CombinerEncoding`: SHA3-256 on byte strings as one random oracle
  `ByteArray →ₒ SharedSecret`, encoding the typed combiner oracle.
* `PqStealth.Erc8441.Erc8441CombinerQueryInDomain`: the queries that are not a typed combiner
  query with a key or ciphertext of the wrong size.

## Main statements

* `PqStealth.Erc8441.scanSecret_eq_concreteCombine`: the scanner's `ss` is the typed combiner's
  output, on an affine `epk` and size-correct `ek` and `ct`.
* `PqStealth.Erc8441.decodeAnnouncement_sound`: decoded announcements carry an affine `epk` and
  a size-correct ciphertext, and re-encode to the wire bytes.
* `PqStealth.Erc8441.decodeMetaAddress_keygen_erc8441`: when the spending-key generator avoids
  the identity, honestly generated meta-addresses decode back from their bytes.
* `PqStealth.Erc8441.erc8441_combiner_bytesRO_evalDistEq_typedRO`: for in-domain typed combiner
  queries, the byte random oracle gives the typed world's output distribution.
* `PqStealth.Erc8441.scanFromSecret_eq_matched_iff`: `scanFromSecret` matches exactly when the
  tag, offset-validity, non-identity and address checks pass, on the group.
* `PqStealth.Erc8441.scanBytes_encodeAnnouncement_eq_matched_iff`: on `encodeAnnouncement ann`,
  `scanBytes` reports `matched` iff the typed scan matches and neither ERC skip applies.
* `PqStealth.Erc8441.erc8441_scheme3_mlkem1024_byteUnlinkAdvantage_le`: the byte-level
  unlinkability game has the capstone bound at `byteAdvTyped badv`, with the same residual terms.
* `PqStealth.Erc8441.toXY_zmod_smul`: `ZMod n` scalars act through their value.
-/

open OracleComp OracleSpec MLKEM MLKEM.Concrete

namespace PqStealth.Erc8441

/-- The ML-KEM-1024 decapsulation key. -/
abbrev Dk1024 : Type := DecapsulationKey mlkem1024 mlkem1024Encoding

/-- The tracking key of the ERC-8441 scheme: the viewing scalar and the ML-KEM key. -/
abbrev Erc8441TrackingKey : Type := Scheme3TrackingKey (ZMod Secp256k1.n) Dk1024

/-- ML-KEM-1024 `Decaps_internal` with the pinned primitives. -/
noncomputable abbrev mlkem1024DecapsInternal : Dk1024 → Ct1024 → MLKEM.SharedSecret :=
  MLKEM.decapsInternal concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives

/-! ## The typed scan, computed -/

section Typed

variable (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
  (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
  (encapsulationPublicOfSecret : Dk1024 → Ek1024)

/-- The hybrid secret the typed scheme-3 KEM decapsulates: `none` on the identity `epk`. -/
noncomputable def erc8441DecapsValue (tk : Erc8441TrackingKey)
    (c : Scheme3Ciphertext Secp256k1Point Ct1024) : Option MLKEM.SharedSecret :=
  letI := pointGroup hp
  letI := scalarModule hp hord
  if c.ephemeralPub = 0 then none
  else some (concreteCombine secp256k1Packers1024 erc8441Ds
    (viewingPublicOfSecret tk.viewingSecret) (encapsulationPublicOfSecret tk.decapsulationKey)
    c.ephemeralPub c.kemCiphertext (xCoordBytes (tk.viewingSecret • c.ephemeralPub))
    (mlkem1024DecapsInternal tk.decapsulationKey c.kemCiphertext))

theorem erc8441Hybrid1024_decaps (hn : Nat.Prime Secp256k1.n)
    (spendingPubGen : ProbComp Secp256k1Point) (tk : Erc8441TrackingKey)
    (c : Scheme3Ciphertext Secp256k1Point Ct1024) :
    (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
      encapsulationPublicOfSecret).decaps tk c =
      pure (erc8441DecapsValue hp hord viewingPublicOfSecret encapsulationPublicOfSecret tk c) := by
  let _ := pointGroup hp
  let _ := scalarModule hp hord
  by_cases h : c.ephemeralPub = 0
  · simp only [erc8441Hybrid1024, scheme3HybridKEM, KEM.parallel, secp256k1KEM,
      PqStealth.mlkem1024KEM, MLKEM.asKEMScheme, erc8441DecapsValue, h, ite_true, pure_bind]
  · simp only [erc8441Hybrid1024, scheme3HybridKEM, KEM.parallel, secp256k1KEM,
      PqStealth.mlkem1024KEM, MLKEM.asKEMScheme, erc8441DecapsValue, h, ite_false, pure_bind]

/-- **The typed scan.** The scheme-3 scan at the ERC-8441 byte functions is the pure test
"the decapsulated secret's view tag and address are the announced ones". -/
theorem scan_erc8441_eq (hn : Nat.Prime Secp256k1.n) (spendingPubGen : ProbComp Secp256k1Point)
    (tk : Erc8441TrackingKey) (metaAddr : Erc8441MetaAddress) (ann : Erc8441Announcement) :
    (StealthScheme.scheme3 (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret) erc8441ViewTag (erc8441StealthAddress hp hord)).scan
        (tk, metaAddr) ann =
      pure ((erc8441DecapsValue hp hord viewingPublicOfSecret encapsulationPublicOfSecret tk
        ann.1).elim false fun k =>
          decide (ann.2 = scheme3Aux erc8441ViewTag (erc8441StealthAddress hp hord) k metaAddr)) := by
  simp only [StealthScheme.scheme3, StealthScheme.ofKEMFull,
    erc8441Hybrid1024_decaps hp hord viewingPublicOfSecret encapsulationPublicOfSecret hn, pure_bind]

/-- The typed scan accepts exactly when the decapsulated secret's view tag and address are the
announced ones. -/
theorem true_mem_support_scan_erc8441_iff (hn : Nat.Prime Secp256k1.n)
    (spendingPubGen : ProbComp Secp256k1Point)
    (tk : Erc8441TrackingKey) (metaAddr : Erc8441MetaAddress) (ann : Erc8441Announcement) :
    true ∈ support ((StealthScheme.scheme3 (erc8441Hybrid1024 hp hord hn spendingPubGen
        viewingPublicOfSecret encapsulationPublicOfSecret) erc8441ViewTag
        (erc8441StealthAddress hp hord)).scan (tk, metaAddr) ann) ↔
      ∃ k, erc8441DecapsValue hp hord viewingPublicOfSecret encapsulationPublicOfSecret tk ann.1 =
        some k ∧ ann.2 = scheme3Aux erc8441ViewTag (erc8441StealthAddress hp hord) k metaAddr := by
  rw [scan_erc8441_eq hp hord viewingPublicOfSecret encapsulationPublicOfSecret hn, support_pure,
    Set.mem_singleton_iff]
  rcases erc8441DecapsValue hp hord viewingPublicOfSecret encapsulationPublicOfSecret tk ann.1
    with _ | k
  · simp only [Option.elim_none, Bool.true_eq_false, reduceCtorEq, false_and, exists_false]
  · simp only [Option.elim_some, Option.some.injEq, exists_eq_left']
    exact ⟨fun h => of_decide_eq_true h.symm, fun h => (decide_eq_true h).symm⟩

end Typed

/-! ## Coordinates and Mathlib's group law -/

/-- `ZMod n` scalars act through their value. -/
theorem toXY_zmod_smul (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
    (z : ZMod Secp256k1.n) (P : Secp256k1Point) :
    letI := pointGroup hp
    letI := scalarModule hp hord
    toXY (z • P) = mulC z.val (toXY P) := by
  let _ := pointGroup hp
  let _ := scalarModule hp hord
  have hz : z.val < 2 ^ 256 := lt_trans (ZMod.val_lt z) (by decide)
  rw [← toXY_nsmul hp z.val hz P, ← Nat.cast_smul_eq_nsmul (ZMod Secp256k1.n),
    ZMod.natCast_zmod_val]

/-- The stealth point on coordinates is Mathlib's `S + t • G`. -/
theorem addC_mulC_generator (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
    (S : Secp256k1Point) (t : Scalar) :
    letI := pointGroup hp
    letI := scalarModule hp hord
    addC (toXY S) (mulC t.val (toXY generator)) =
      toXY (S + (t.val : ZMod Secp256k1.n) • generator) := by
  let _ := pointGroup hp
  let _ := scalarModule hp hord
  have ht : t.val < 2 ^ 256 := lt_trans t.isLt (by decide)
  rw [toXY_add hp, Nat.cast_smul_eq_nsmul, toXY_nsmul hp t.val ht]

/-- **The stages after the secret, on the group.** `scanFromSecret` matches exactly when the view
tag is the derived one, the offset is valid, the stealth point `S + t • G` is not the identity,
and its address is the announced one. -/
theorem scanFromSecret_eq_matched_iff (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (metaAddr : Erc8441MetaAddress) (stealthAddress tag ss : ByteArray) :
    letI := pointGroup hp
    letI := scalarModule hp hord
    scanFromSecret metaAddr stealthAddress tag ss = .matched ↔
      viewTag ss = tag ∧ ∃ t, offsetScalar ss = some t ∧
        metaAddr.spendingPub + (t.val : ZMod Secp256k1.n) • generator ≠ 0 ∧
        ethAddress (metaAddr.spendingPub + (t.val : ZMod Secp256k1.n) • generator) = stealthAddress := by
  let _ := pointGroup hp
  let _ := scalarModule hp hord
  unfold scanFromSecret
  by_cases htag : viewTag ss = tag
  · rw [ite_eq_left htag]
    simp only [htag, true_and]
    cases ht : offsetScalar ss with
    | none =>
      refine ⟨nofun, ?_⟩
      rintro ⟨t, h, -⟩
      cases h
    | some t =>
      simp only [Option.some.injEq, exists_eq_left']
      rw [addC_mulC_generator hp hord]
      generalize metaAddr.spendingPub + (t.val : ZMod Secp256k1.n) • generator = Q
      cases Q with
      | zero =>
        simp only [toXY, reduceCtorEq, false_iff]
        exact fun h => h.1 rfl
      | some x y hxy =>
        simp only [toXY]
        rw [show ethAddressC (some (x, y)) = ethAddress (.some x y hxy) from rfl]
        by_cases ha : ethAddress (.some x y hxy) = stealthAddress
        · rw [ite_eq_left ha]
          exact ⟨fun _ => ⟨fun h0 => (by cases h0), ha⟩, fun _ => rfl⟩
        · rw [ite_eq_right ha]
          exact ⟨nofun, fun h => absurd h.2 ha⟩
  · rw [ite_eq_right htag]
    exact ⟨nofun, fun h => absurd h.1 htag⟩

/-! ## Bridge (b): the combiner preimage -/

/-- **Combiner bridge.** On an affine `epk` and size-correct `ek` and `ct`, the bytes the
scanner hashes are the `concreteCombine secp256k1Packers1024 erc8441Ds` preimage of the decoded
values: the scanner's `ss` is the typed combiner's output. -/
theorem scanSecret_eq_concreteCombine (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
    {DK : Type} (decapsPq : DK → Ct1024 → MLKEM.SharedSecret) (viewingSk : ZMod Secp256k1.n)
    (dk : DK) (metaAddr : Erc8441MetaAddress) (E : Secp256k1Point) (ct : Ct1024)
    (he : metaAddr.encapsulationKey ∈ mlkem1024WellFormedEk) (hc : ct ∈ mlkem1024WellFormedCt) :
    letI := pointGroup hp
    letI := scalarModule hp hord
    scanSecret decapsPq viewingSk dk metaAddr E (compressBytes E) (ctBytes ct) =
      vecToByteArray (concreteCombine secp256k1Packers1024 erc8441Ds metaAddr.viewingPub
        metaAddr.encapsulationKey E ct (xCoordBytes (viewingSk • E)) (decapsPq dk ct)) := by
  let _ := pointGroup hp
  let _ := scalarModule hp hord
  show hybridCombine erc8441Ds (xCoordBytesC (mulC viewingSk.val (toXY E)))
      (vecToByteArray (decapsPq dk (ctOfBytes (ctBytes ct)))) (compressBytes E) (ctBytes ct)
      (compressBytes metaAddr.viewingPub) (ekBytes metaAddr.encapsulationKey) =
    hybridCombine erc8441Ds (vecToByteArray (xCoordBytes (viewingSk • E)))
      (vecToByteArray (decapsPq dk ct)) (vecToByteArray (compressPoint E))
      (vecToByteArray (mlkem1024CtPacker ct)) (vecToByteArray (compressPoint metaAddr.viewingPub))
      (vecToByteArray (mlkem1024EkPacker metaAddr.encapsulationKey))
  rw [← toXY_zmod_smul hp hord, xCoordBytesC_toXY, ctOfBytes_ctBytes hc,
    vecToByteArray_mlkem1024CtPacker hc, vecToByteArray_mlkem1024EkPacker he]
  rfl

/-- Decoded announcements carry an affine `epk` and a size-correct ciphertext, and re-encode to
the wire bytes. -/
theorem decodeAnnouncement_sound {w : WireAnnouncement} {a : Erc8441Announcement}
    (h : decodeAnnouncement w = some a) :
    w.schemeId = 3 ∧ a.1.ephemeralPub ≠ .zero ∧ a.1.kemCiphertext ∈ mlkem1024WellFormedCt ∧
      encodeEphemeralPubKey a.1 = w.ephemeralPubKey ∧ a.2.1 = w.metadata.extract 0 1 ∧
      a.2.2 = w.stealthAddress := by
  unfold decodeAnnouncement at h
  split_ifs at h with hw
  rw [Option.map_eq_some_iff] at h
  obtain ⟨P, hP, rfl⟩ := h
  obtain ⟨hz, hb⟩ := decodePoint_sound hP
  have hsz : (w.ephemeralPubKey.extract 33 1601).size = 1568 := by
    rw [ByteArray.size_extract, hw.2.1]
    rfl
  refine ⟨hw.1, hz, ctOfBytes_mem hsz, ?_, rfl, rfl⟩
  show compressBytes P ++ ctBytes (ctOfBytes (w.ephemeralPubKey.extract 33 1601)) = _
  rw [hb, ctBytes_ctOfBytes hsz, extract_join (by decide) (by decide),
    extract_zero_of_size hw.2.1]

/-- **Decoded inputs lie in the packers' injectivity domain.** For a decoded meta-address and a
decoded announcement, the combiner preimage of `concreteCombine secp256k1Packers1024` determines
all six inputs (`combineInput_injective` with `secp256k1Packers1024_injOn`). -/
theorem decoded_combineInput_injective (hp : Nat.Prime Secp256k1.p)
    {b b' : ByteArray} {m m' : Erc8441MetaAddress} {w w' : WireAnnouncement}
    {a a' : Erc8441Announcement} (hm : decodeMetaAddress b = some m)
    (hm' : decodeMetaAddress b' = some m') (ha : decodeAnnouncement w = some a)
    (ha' : decodeAnnouncement w' = some a') (s s' : Vector UInt8 32) (q q' : MLKEM.SharedSecret)
    (h : combineInput secp256k1Packers1024 erc8441Ds m.viewingPub m.encapsulationKey
        a.1.ephemeralPub a.1.kemCiphertext s q =
      combineInput secp256k1Packers1024 erc8441Ds m'.viewingPub m'.encapsulationKey
        a'.1.ephemeralPub a'.1.kemCiphertext s' q') :
    m.viewingPub = m'.viewingPub ∧ m.encapsulationKey = m'.encapsulationKey ∧
      a.1.ephemeralPub = a'.1.ephemeralPub ∧ a.1.kemCiphertext = a'.1.kemCiphertext ∧ s = s' ∧
      q = q' :=
  combineInput_injective (secp256k1Packers1024_injOn hp) erc8441Ds
    (decodeMetaAddress_sound hm).2.2.1 (decodeMetaAddress_sound hm').2.2.1
    (decodeAnnouncement_sound ha).2.2.1 (decodeAnnouncement_sound ha').2.2.1 h

/-! ## Bridge (a): the byte scanner against the typed scan -/

/-- **Scanner bridge.** With ML-KEM `Decaps_internal`, the byte scanner on the wire encoding of a
typed announcement (view tag of at most one byte, size-correct ciphertext) to a recipient whose
registered `viewing_pk_ec` and `ek` are those of its tracking key, reports `matched` exactly when
the typed scheme-3 scan finds a hybrid secret `k` whose view tag and address are the announced
ones, the ERC's offset of `k` is valid, and the stealth point is not the identity.

The statement covers `encodeAnnouncement ann` only, not arbitrary wire bytes, and `hview` and
`hek` are hypotheses on the recipient: no theorem here shows that honest key generation of
`erc8441Hybrid1024` satisfies them, since the model's `viewingPublicOfSecret` and
`encapsulationPublicOfSecret` are parameters. -/
theorem scanBytes_encodeAnnouncement_eq_matched_iff (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret : Dk1024 → Ek1024) (tk : Erc8441TrackingKey)
    (metaAddr : Erc8441MetaAddress)
    (hview : viewingPublicOfSecret tk.viewingSecret = metaAddr.viewingPub)
    (hek : encapsulationPublicOfSecret tk.decapsulationKey = metaAddr.encapsulationKey)
    (he : metaAddr.encapsulationKey ∈ mlkem1024WellFormedEk) (ann : Erc8441Announcement)
    (hc : ann.1.kemCiphertext ∈ mlkem1024WellFormedCt) (htag : ann.2.1.size ≤ 1) :
    letI := pointGroup hp
    letI := scalarModule hp hord
    scanBytes mlkem1024DecapsInternal tk.viewingSecret tk.decapsulationKey metaAddr
        (encodeAnnouncement ann).schemeId (encodeAnnouncement ann).stealthAddress
        (encodeAnnouncement ann).ephemeralPubKey (encodeAnnouncement ann).metadata = .matched ↔
      ∃ k, erc8441DecapsValue hp hord viewingPublicOfSecret encapsulationPublicOfSecret tk ann.1 =
          some k ∧
        ann.2 = scheme3Aux erc8441ViewTag (erc8441StealthAddress hp hord) k metaAddr ∧
        offsetValid vecToByteArray k = true ∧
        metaAddr.spendingPub + offsetTotal vecToByteArray k • generator ≠ 0 := by
  let _ := pointGroup hp
  let _ := scalarModule hp hord
  obtain ⟨⟨E, ct⟩, tag, addr⟩ := ann
  obtain ⟨h1, h2⟩ := extract_ephemeralPubKey (c := ⟨E, ct⟩) hc
  simp only at hc htag h1 h2 ⊢
  -- The secret the scanner derives is the typed combiner output.
  have hsecret := scanSecret_eq_concreteCombine hp hord mlkem1024DecapsInternal tk.viewingSecret
    tk.decapsulationKey metaAddr E ct he hc
  rw [← hview, ← hek] at hsecret
  unfold scanBytes encodeAnnouncement
  rw [ite_eq_left rfl]
  dsimp only
  rw [h1, h2, encodeEphemeralPubKey_size hc]
  by_cases hentry : 1 ≤ tag.size ∧ addr.size = 20
  · rw [ite_eq_left ⟨rfl, hentry⟩]
    have htag1 : tag.extract 0 1 = tag := by
      rw [show (1 : Nat) = tag.size by omega, ByteArray.extract_zero_size]
    by_cases hE : E = 0
    · -- The identity `epk` is no point on the wire, and the typed KEM rejects it.
      have hdec : decodePoint (compressBytes E) = none := by
        cases hd : decodePoint (compressBytes E) with
        | none => rfl
        | some P =>
          obtain ⟨hP, hPE⟩ := decodePoint_sound hd
          exact absurd ((compressBytes_injective hp hPE).trans hE) hP
      rw [hdec]
      simp only [erc8441DecapsValue, hE, ite_true, reduceCtorEq, false_and, exists_false]
    · rw [(decodePoint_eq_some_iff hp).mpr ⟨hE, rfl⟩]
      simp only
      rw [htag1, hsecret, scanFromSecret_eq_matched_iff hp hord]
      simp only [erc8441DecapsValue, hE, ite_false, Option.some.injEq, exists_eq_left',
        scheme3Aux, erc8441ViewTag, erc8441StealthAddress, secp256k1StealthAddress,
        Prod.mk.injEq, offsetValid_iff]
      constructor
      · rintro ⟨hvt, t, ht, hne, haddr⟩
        rw [offsetTotal_of_offsetScalar_eq_some vecToByteArray ht]
        exact ⟨⟨hvt.symm, haddr.symm⟩, ⟨t, ht⟩, hne⟩
      · rintro ⟨⟨hvt, haddr⟩, ⟨t, ht⟩, hne⟩
        rw [offsetTotal_of_offsetScalar_eq_some vecToByteArray ht] at haddr hne
        exact ⟨hvt.symm, t, ht, hne, haddr.symm⟩
  · rw [ite_eq_right (fun h => hentry h.2)]
    refine ⟨nofun, ?_⟩
    rintro ⟨k, -, hk, -⟩
    simp only [scheme3Aux, erc8441ViewTag, erc8441StealthAddress, secp256k1StealthAddress,
      Prod.mk.injEq] at hk
    exact absurd ⟨le_of_eq (by rw [hk.1, viewTag_length]), by rw [hk.2, ethAddress_size]⟩ hentry

/-! ## Bridge (c): the passive game on bytes -/

/-- A scheme on the typed meta-addresses and announcements, run on their bytes: keys are
published as `encodeMetaAddress`, the sender decodes the registered bytes (and makes no
announcement, `none`, to bytes that do not decode), and announcements go on the wire as
`encodeAnnouncement`. Its `scan` is the typed model scan `S.scan` on the decoded announcement,
not the byte scanner `scanBytes` (bridge (a) relates the two); the sender applies
`decodeMetaAddress` only, without `ekCheck`. -/
def _root_.PqStealth.StealthScheme.onBytes {Priv : Type}
    (S : StealthScheme Erc8441MetaAddress Priv Erc8441Announcement) :
    StealthScheme ByteArray Priv (Option WireAnnouncement) where
  keygen := (fun ks => (encodeMetaAddress ks.1, ks.2)) <$> S.keygen
  announce b :=
    match decodeMetaAddress b with
    | some m => (fun a => some (encodeAnnouncement a)) <$> S.announce m
    | none => pure none
  scan sk w :=
    match w.bind decodeAnnouncement with
    | some a => S.scan sk a
    | none => pure false

/-- The named reduction: a byte-level unlinkability adversary as a typed one, which encodes what
it is shown. -/
def byteAdvTyped (badv : StealthScheme.UnlinkAdv ByteArray (Option WireAnnouncement)) :
    StealthScheme.UnlinkAdv Erc8441MetaAddress Erc8441Announcement :=
  fun m₀ m₁ a => badv (encodeMetaAddress m₀) (encodeMetaAddress m₁) (some (encodeAnnouncement a))

/-- **Passive game bridge.** If every honestly generated meta-address decodes back from its
bytes, the unlinkability game on bytes has the typed advantage of `byteAdvTyped badv`. -/
theorem unlinkAdvantage_onBytes_eq {Priv : Type}
    (S : StealthScheme Erc8441MetaAddress Priv Erc8441Announcement)
    (hdec : ∀ ks ∈ support S.keygen, decodeMetaAddress (encodeMetaAddress ks.1) = some ks.1)
    (badv : StealthScheme.UnlinkAdv ByteArray (Option WireAnnouncement)) :
    S.onBytes.unlinkAdvantage badv = S.unlinkAdvantage (byteAdvTyped badv) := by
  have hexp : S.onBytes.UnlinkExp badv = S.UnlinkExp (byteAdvTyped badv) := by
    simp only [StealthScheme.UnlinkExp, StealthScheme.unlinkSetup, StealthScheme.unlinkBranch,
      StealthScheme.onBytes, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    refine bind_congr_of_forall_mem_support _ fun ks₀ h₀ => ?_
    refine bind_congr_of_forall_mem_support _ fun ks₁ h₁ => ?_
    refine bind_congr_of_forall_mem_support _ fun b _ => ?_
    cases b
    · simp only [Bool.false_eq_true, ite_false, hdec ks₀ h₀, bind_assoc, Function.comp_apply,
        pure_bind, byteAdvTyped]
    · simp only [ite_true, hdec ks₁ h₁, bind_assoc, Function.comp_apply, pure_bind, byteAdvTyped]
  simp only [StealthScheme.unlinkAdvantage, hexp]

/-- Honest ERC-8441 key generation yields meta-addresses that decode back from their bytes,
when the spending-key generator avoids the identity. -/
theorem decodeMetaAddress_keygen_erc8441 (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)
    (spendingPubGen : ProbComp Secp256k1Point)
    (hspend : ∀ P ∈ support spendingPubGen, P ≠ .zero)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret : Dk1024 → Ek1024) (valid : MLKEM.SharedSecret → Bool)
    (fuel : Nat) :
    ∀ ks ∈ support (StealthScheme.scheme3
        ((erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
          encapsulationPublicOfSecret).withRetry valid fuel)
        erc8441ViewTag (erc8441StealthAddress hp hord)).keygen,
      decodeMetaAddress (encodeMetaAddress ks.1) = some ks.1 := by
  intro ks hks
  simp only [StealthScheme.scheme3, StealthScheme.ofKEMFull, KEM.withRetry, erc8441Hybrid1024,
    scheme3HybridKEM, KEM.parallel, PqStealth.mlkem1024KEM, MLKEM.asKEMScheme, MLKEM.keygen,
    support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hks
  obtain ⟨_, ⟨s, hs, _, ⟨k₁, hk₁, k₂, ⟨d, -, z, -, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hks
  exact decodeMetaAddress_encodeMetaAddress hp (hspend s hs)
    (secp256k1KEM_publicKey_ne_zero hp hord hn xCoordBytes (pk := k₁.1) (sk := k₁.2) hk₁)
    (keygenInternal_mlkem1024_mem d z)

/-- **The ERC-8441 capstone on bytes.** The unlinkability game in which the recipients publish
1634-byte meta-addresses, the sender decodes the registered bytes, and the adversary `badv` sees
only bytes, has the bound of `erc8441_scheme3_mlkem1024_unlinkAdvantage_le` at the named
adversary `byteAdvTyped badv`, with the same residual terms and hypotheses plus a spending-key
generator that avoids the identity. -/
theorem erc8441_scheme3_mlkem1024_byteUnlinkAdvantage_le
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)
    (spendingPubGen : ProbComp Secp256k1Point)
    (hspend : HonestSpendingKeys hp hord spendingPubGen)
    (hspend0 : ∀ P ∈ support spendingPubGen, P ≠ .zero)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret : Dk1024 → Ek1024)
    (badv : StealthScheme.UnlinkAdv ByteArray (Option WireAnnouncement))
    (epsilonPrim epsilonKeyIdeal : ℝ) (fuel : Nat) (pBad : ℝ) (hp0 : 0 ≤ pBad)
    (hPrim : ∀ b, primitiveIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
      (erc8441ReducedAdv hp hord hn spendingPubGen (byteAdvTyped badv)) b ≤ epsilonPrim)
    (hKeyIdeal : ∀ b, keyIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
      (erc8441ReducedAdv hp hord hn spendingPubGen (byteAdvTyped badv))
      PqStealth.mlkem1024CompressedUniformCiphertext b ≤ epsilonKeyIdeal)
    (hbad : ∀ q ∈ pkSupport (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret),
      rejectProb (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret) (offsetValid vecToByteArray) q ≤ ENNReal.ofReal pBad) :
    (StealthScheme.scheme3
      ((erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
        encapsulationPublicOfSecret).withRetry (offsetValid vecToByteArray) fuel)
      erc8441ViewTag (erc8441StealthAddress hp hord)).onBytes.unlinkAdvantage badv ≤
      sharedSecretHiding
        (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
          encapsulationPublicOfSecret)
        (scheme3Aux erc8441ViewTag (erc8441StealthAddress hp hord)) (byteAdvTyped badv) true
      + (blindingAdvantage
          (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
            encapsulationPublicOfSecret)
          (secp256k1BlindedAux hp hord ethAddress) erc8441ViewTag (offsetTotal vecToByteArray)
          (byteAdvTyped badv) true
        + blindingAdvantage
          (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
            encapsulationPublicOfSecret)
          (secp256k1BlindedAux hp hord ethAddress) erc8441ViewTag (offsetTotal vecToByteArray)
          (byteAdvTyped badv) false)
      + (KEM.mlkem1024SprBound (erc8441ReducedAdv hp hord hn spendingPubGen (byteAdvTyped badv)) true
          epsilonPrim epsilonKeyIdeal
        + KEM.mlkem1024SprBound (erc8441ReducedAdv hp hord hn spendingPubGen (byteAdvTyped badv))
          false epsilonPrim epsilonKeyIdeal)
      + sharedSecretHiding
        (erc8441Hybrid1024 hp hord hn spendingPubGen viewingPublicOfSecret
          encapsulationPublicOfSecret)
        (scheme3Aux erc8441ViewTag (erc8441StealthAddress hp hord)) (byteAdvTyped badv) false
      + 2 * pBad := by
  rw [unlinkAdvantage_onBytes_eq _ (decodeMetaAddress_keygen_erc8441 hp hord hn spendingPubGen
    hspend0 viewingPublicOfSecret encapsulationPublicOfSecret _ fuel)]
  exact erc8441_scheme3_mlkem1024_unlinkAdvantage_le hp hord hn spendingPubGen hspend
    viewingPublicOfSecret encapsulationPublicOfSecret (byteAdvTyped badv) epsilonPrim
    epsilonKeyIdeal fuel pBad hp0 hPrim hKeyIdeal hbad

/-- The honest spending-key generator avoids the identity. -/
theorem spendingPubOfScalar_ne_zero (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
    (hn : Nat.Prime Secp256k1.n) :
    ∀ P ∈ support (spendingPubOfScalar hp hord hn), P ≠ .zero := by
  let _ := pointGroup hp
  let _ := scalarModule hp hord
  intro P hP
  simp only [spendingPubOfScalar, support_map, Set.mem_image] at hP
  obtain ⟨s, hs, rfl⟩ := hP
  exact smul_generator_ne_zero hp hord hn (nonzeroScalar_ne_zero hn hs)

/-- **Given the SEC 2 facts, the hypotheses of `erc8441_scheme3_mlkem1024_byteUnlinkAdvantage_le`
are jointly satisfiable**, at the honest spending-key generator, for every byte adversary. As for
`erc8441_scheme3_mlkem1024_hypotheses_inhabited`, nothing here makes a residual small. -/
theorem erc8441_scheme3_mlkem1024_byte_hypotheses_inhabited
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret : Dk1024 → Ek1024)
    (badv : StealthScheme.UnlinkAdv ByteArray (Option WireAnnouncement)) :
    (∀ P ∈ support (spendingPubOfScalar hp hord hn), P ≠ .zero) ∧
    HonestSpendingKeys hp hord (spendingPubOfScalar hp hord hn) ∧
    ∃ epsilonPrim epsilonKeyIdeal pBad : ℝ, 0 ≤ pBad ∧
      (∀ b, primitiveIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
        (erc8441ReducedAdv hp hord hn (spendingPubOfScalar hp hord hn) (byteAdvTyped badv)) b ≤
          epsilonPrim) ∧
      (∀ b, keyIdealization concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives
        (erc8441ReducedAdv hp hord hn (spendingPubOfScalar hp hord hn) (byteAdvTyped badv))
        PqStealth.mlkem1024CompressedUniformCiphertext b ≤ epsilonKeyIdeal) ∧
      (∀ q ∈ pkSupport (erc8441Hybrid1024 hp hord hn (spendingPubOfScalar hp hord hn)
          viewingPublicOfSecret encapsulationPublicOfSecret),
        rejectProb (erc8441Hybrid1024 hp hord hn (spendingPubOfScalar hp hord hn)
          viewingPublicOfSecret encapsulationPublicOfSecret) (offsetValid vecToByteArray) q
          ≤ ENNReal.ofReal pBad) :=
  ⟨spendingPubOfScalar_ne_zero hp hord hn,
    erc8441_scheme3_mlkem1024_hypotheses_inhabited hp hord hn viewingPublicOfSecret
      encapsulationPublicOfSecret (byteAdvTyped badv)⟩

/-! ## Bridge (d): the combiner random oracle on bytes and on typed tuples -/

/-- The typed combiner query at the ERC-8441 types: `(viewing_pk_ec, ek, epk, ct, ss_ec, ss_pq)`. -/
abbrev Erc8441CombinerQuery : Type :=
  Secp256k1Point × Ek1024 × Secp256k1Point × Ct1024 × Vector UInt8 32 × MLKEM.SharedSecret

/-- The combiner's typed random oracle at the ERC-8441 types (`KEM.combinerSpec`). -/
abbrev erc8441CombinerSpec : OracleSpec Erc8441CombinerQuery :=
  KEM.combinerSpec Secp256k1Point Ek1024 Secp256k1Point Ct1024 (Vector UInt8 32)
    MLKEM.SharedSecret MLKEM.SharedSecret

/-- The byte string ERC-8441 hashes for a typed combiner query:
`ds ‖ ss_ec ‖ ss_pq ‖ epk ‖ ct ‖ viewing_pk_ec ‖ ek` with the ERC's packers. -/
def erc8441CombinerPreimage (t : Erc8441CombinerQuery) : ByteArray :=
  combineInput secp256k1Packers1024 erc8441Ds t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2

/-- The in-domain typed queries: size-correct key and ciphertext. -/
def erc8441CombinerDomain : Set Erc8441CombinerQuery :=
  {t | t.2.1 ∈ mlkem1024WellFormedEk ∧ t.2.2.2.1 ∈ mlkem1024WellFormedCt}

/-- A 1568-byte string reads as an encapsulation key `t̂ ‖ ρ`. -/
theorem exists_ekOfBytes?_eq_some {b : ByteArray} (hb : b.size = 1568) :
    ∃ e, ekOfBytes? b = some e := by
  have h32 : (b.extract 1536 1568).size = 32 := by
    rw [ByteArray.size_extract, hb]
    rfl
  refine ⟨⟨b.extract 0 1536, ⟨(b.extract 1536 1568).data, h32⟩⟩, ?_⟩
  unfold ekOfBytes? toVec?
  rw [ite_eq_left hb, dite_eq_left h32]
  rfl

/-- **Every combiner preimage is the preimage of an in-domain query.** The packers pad and
truncate to 1568 bytes, and every 1568-byte block splits as `t̂ ‖ ρ` (1536 + 32 bytes) and as
`u ‖ v` (1408 + 160 bytes), so a byte string hashed for some typed query is also the one hashed
for a size-correct query. -/
theorem exists_mem_erc8441CombinerDomain_preimage_eq (t : Erc8441CombinerQuery) :
    ∃ t' ∈ erc8441CombinerDomain, erc8441CombinerPreimage t' = erc8441CombinerPreimage t := by
  obtain ⟨v, e, p, c, s, q⟩ := t
  obtain ⟨e', he'⟩ := exists_ekOfBytes?_eq_some (vecToByteArray_size (mlkem1024EkPacker e))
  obtain ⟨hmem, hbytes⟩ := ekOfBytes?_sound he'
  have hsz := vecToByteArray_size (mlkem1024CtPacker c)
  have hc := ctOfBytes_mem hsz
  have h1 : vecToByteArray (mlkem1024EkPacker e') = vecToByteArray (mlkem1024EkPacker e) := by
    rw [vecToByteArray_mlkem1024EkPacker hmem, hbytes]
  have h2 : vecToByteArray (mlkem1024CtPacker (ctOfBytes (vecToByteArray (mlkem1024CtPacker c)))) =
      vecToByteArray (mlkem1024CtPacker c) := by
    rw [vecToByteArray_mlkem1024CtPacker hc, ctBytes_ctOfBytes hsz]
  refine ⟨(v, e', p, ctOfBytes (vecToByteArray (mlkem1024CtPacker c)), s, q), ⟨hmem, hc⟩, ?_⟩
  show erc8441Ds ++ vecToByteArray s ++ vecToByteArray q ++ vecToByteArray (compressPoint p) ++
      vecToByteArray (mlkem1024CtPacker (ctOfBytes (vecToByteArray (mlkem1024CtPacker c)))) ++
      vecToByteArray (compressPoint v) ++ vecToByteArray (mlkem1024EkPacker e') =
    erc8441Ds ++ vecToByteArray s ++ vecToByteArray q ++ vecToByteArray (compressPoint p) ++
      vecToByteArray (mlkem1024CtPacker c) ++ vecToByteArray (compressPoint v) ++
      vecToByteArray (mlkem1024EkPacker e)
  rw [h1, h2]

/-- On in-domain queries the byte preimage determines the typed query. -/
theorem erc8441CombinerPreimage_injOn (hp : Nat.Prime Secp256k1.p) :
    Set.InjOn erc8441CombinerPreimage erc8441CombinerDomain := by
  rintro ⟨v, e, p, c, s, q⟩ ⟨he, hc⟩ ⟨v', e', p', c', s', q'⟩ ⟨he', hc'⟩ h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    combineInput_injective (secp256k1Packers1024_injOn hp) erc8441Ds he he' hc hc' h
  rfl

open Classical in
/-- SHA3-256 on byte strings as one random oracle `ByteArray →ₒ SharedSecret`, encoding the
typed combiner oracle: a typed query is answered at its byte preimage, and a raw byte string
that is a combiner preimage is read as an in-domain typed query it is the preimage of. Every
preimage has one (`exists_mem_erc8441CombinerDomain_preimage_eq`), and under `Nat.Prime p`
exactly one (`erc8441CombinerPreimage_injOn`), so `route` is defined on every combiner preimage
and returns in-domain queries only (`erc8441CombinerEncoding_route_mem`). -/
noncomputable def erc8441CombinerEncoding :
    RandomOracleEncoding erc8441CombinerSpec ByteArray MLKEM.SharedSecret where
  encode := erc8441CombinerPreimage
  trunc _ w := w
  complete _ r _ := r
  route x :=
    if h : ∃ t ∈ erc8441CombinerDomain, erc8441CombinerPreimage t = x then
      some (Classical.choose h)
    else none
  encode_eq_of_route_eq_some {x t} h := by
    split_ifs at h with hx
    cases h
    exact (Classical.choose_spec hx).2
  isSome_route_encode t := by
    rw [dite_eq_left (exists_mem_erc8441CombinerDomain_preimage_eq t), Option.isSome_some]
  trunc_complete _ _ _ := rfl
  evalDist_bind_complete _ _ _ f :=
    evalDist_bind_congr_of_support _ _ _ fun r _ => OracleComp.evalDist_bind_const _ (f r r)

open Classical in
/-- A raw byte string is only ever read as an in-domain typed query. -/
theorem erc8441CombinerEncoding_route_mem {x : ByteArray} {t : Erc8441CombinerQuery}
    (h : erc8441CombinerEncoding.route x = some t) : t ∈ erc8441CombinerDomain := by
  change (if h : ∃ t ∈ erc8441CombinerDomain, erc8441CombinerPreimage t = x then
    some (Classical.choose h) else none) = some t at h
  split_ifs at h with hx
  cases h
  exact (Classical.choose_spec hx).1

/-- The preimage of an in-domain typed query is read back as that query. -/
theorem erc8441CombinerEncoding_route_preimage (hp : Nat.Prime Secp256k1.p)
    {t : Erc8441CombinerQuery} (ht : t ∈ erc8441CombinerDomain) :
    erc8441CombinerEncoding.route (erc8441CombinerPreimage t) = some t := by
  obtain ⟨t', ht'⟩ :=
    Option.isSome_iff_exists.mp (erc8441CombinerEncoding.isSome_route_encode t)
  exact ht'.trans (congrArg some (erc8441CombinerPreimage_injOn hp
    (erc8441CombinerEncoding_route_mem ht') ht
    (erc8441CombinerEncoding.encode_eq_of_route_eq_some ht')))

/-- **No clash among in-domain queries.** A typed cache whose queries all have size-correct keys
and ciphertexts has no two distinct queries with the same byte preimage. -/
theorem not_clash_erc8441CombinerEncoding (hp : Nat.Prime Secp256k1.p)
    {c : erc8441CombinerSpec.QueryCache}
    (hc : ∀ t, (c t).isSome → t ∈ erc8441CombinerDomain) :
    ¬ erc8441CombinerEncoding.Clash c := by
  rintro ⟨q, q', hne, hq, hq', heq⟩
  exact hne (erc8441CombinerPreimage_injOn hp (hc q hq) (hc q' hq') heq)

/-- The queries of the common interface `unifSpec + (erc8441CombinerSpec + (ByteArray →ₒ _))`
that are not a typed combiner query with a key or ciphertext of the wrong size: a query that is
the typed combiner query `t` has `t` in-domain. Uniform draws and raw byte strings are
unconstrained. -/
def Erc8441CombinerQueryInDomain (u : Nat ⊕ (Erc8441CombinerQuery ⊕ ByteArray)) : Prop :=
  ∀ t, u = .inr (.inl t) → t ∈ erc8441CombinerDomain

open Classical in
/-- **The typed world caches in-domain points only.** A computation whose typed queries are
in-domain ends, in the typed world, with every cached typed point in-domain: its own typed
queries by assumption, and the points its raw byte queries are read as because `route` returns
in-domain points only. -/
theorem erc8441CombinerEncoding_typedCache_mem {α : Type}
    {oa : OracleComp (unifSpec + (erc8441CombinerSpec + (ByteArray →ₒ MLKEM.SharedSecret))) α}
    (hdom : oa.AllQueriesSatisfy Erc8441CombinerQueryInDomain)
    {z : α × (erc8441CombinerSpec.QueryCache × (ByteArray →ₒ MLKEM.SharedSecret).QueryCache)}
    (hz : z ∈ support ((simulateQ erc8441CombinerEncoding.typedImpl oa).run (∅, ∅))) :
    ∀ t, (z.2.1 t).isSome → t ∈ erc8441CombinerDomain := by
  refine hdom.holds_of_mem_support_run_simulateQ
    (fun s : erc8441CombinerSpec.QueryCache × (ByteArray →ₒ MLKEM.SharedSecret).QueryCache =>
      ∀ t, (s.1 t).isSome → t ∈ erc8441CombinerDomain) ?_ ?_ hz
  · rintro (n | u) hu ⟨c, pv⟩ hs w hw
    · simp only [RandomOracleEncoding.typedImpl, QueryImpl.add_apply_inl,
        QueryImpl.liftTarget_apply_run, support_map] at hw
      obtain ⟨_, _, rfl⟩ := hw
      exact hs
    · intro t ht
      rw [(RandomOracleEncoding.mem_support_typedHashImpl_run (u := u) hw).1] at ht
      rcases u with t' | x
      · simp only [RandomOracleEncoding.mark, QueryCache.isSome_cacheQuery_apply_iff] at ht
        rcases ht with rfl | ht
        · exact hu _ rfl
        · exact hs t ht
      · cases hr : erc8441CombinerEncoding.route x with
        | none =>
          simp only [RandomOracleEncoding.mark, hr] at ht
          exact hs t ht
        | some q =>
          simp only [RandomOracleEncoding.mark, hr,
            QueryCache.isSome_cacheQuery_apply_iff] at ht
          rcases ht with rfl | ht
          · exact erc8441CombinerEncoding_route_mem hr
          · exact hs t ht
  · intro t ht
    simp only [QueryCache.empty_apply, Option.isSome_none, Bool.false_eq_true] at ht

open Classical in
/-- **Combiner random oracle on bytes, event bound.** A computation against the typed combiner
oracle and raw SHA3-256 inputs, run with SHA3-256 modelled as one random oracle on the byte
strings it hashes (the computation's typed queries translated to their preimages by
`encodeImpl`, raw byte queries passed through), satisfies an event at most as often as in the
typed world, where typed queries are answered by an independent typed random oracle and a raw
byte string that is a combiner preimage is answered from the typed oracle at the in-domain query
it encodes. The hypothesis constrains only the typed queries the computation issues: each has a
size-correct key and ciphertext. Its raw byte queries are arbitrary, combiner preimages
included. This is `RandomOracleEncoding.prEvent_simulateQ_romImpl_encodeImpl_run_le` with its
clash term removed by `erc8441CombinerEncoding_typedCache_mem` and
`not_clash_erc8441CombinerEncoding`. -/
theorem erc8441_combiner_bytesRO_le_typedRO (hp : Nat.Prime Secp256k1.p) {α : Type}
    (oa : OracleComp (unifSpec + (erc8441CombinerSpec + (ByteArray →ₒ MLKEM.SharedSecret))) α)
    (P : α → Prop) (hdom : oa.AllQueriesSatisfy Erc8441CombinerQueryInDomain) :
    Pr{let z ← (simulateQ (ByteArray →ₒ MLKEM.SharedSecret).romImpl
        (simulateQ erc8441CombinerEncoding.encodeImpl oa)).run ∅}[P z.1] ≤
      Pr{let z ← (simulateQ erc8441CombinerEncoding.typedImpl oa).run (∅, ∅)}[P z.1] := by
  refine (erc8441CombinerEncoding.prEvent_simulateQ_romImpl_encodeImpl_run_le oa P).trans ?_
  exact prEvent_mono_of_support _ _ _ fun z hz h =>
    h.resolve_right (not_clash_erc8441CombinerEncoding hp
      (erc8441CombinerEncoding_typedCache_mem hdom hz))

/-- Two probabilistic computations, one of which gives every event at most the probability the
other gives it, are equal in distribution: neither fails, so the complementary event gives the
reverse inequality. -/
theorem evalDistEq_of_forall_prEvent_le {β : Type} {mx my : ProbComp β}
    (h : ∀ P : β → Prop, Pr{let x ← mx}[P x] ≤ Pr{let x ← my}[P x]) : mx =ᵈ my := by
  intro P
  refine le_antisymm (h P) ?_
  have h' := h fun x => ¬ P x
  rw [OracleComp.prEvent_not_eq_one_sub, OracleComp.prEvent_not_eq_one_sub] at h'
  exact (ENNReal.sub_le_sub_iff_left (prEvent_le_one _) ENNReal.one_ne_top).mp h'

open Classical in
/-- **Combiner random oracle on bytes.** For a computation whose typed combiner queries are
in-domain, the output has the same distribution with SHA3-256 modelled as one random oracle on
bytes as in the typed world. Both runs are total, so the event bound
`erc8441_combiner_bytesRO_le_typedRO`, which holds for every event, is an equality. -/
theorem erc8441_combiner_bytesRO_evalDistEq_typedRO (hp : Nat.Prime Secp256k1.p) {α : Type}
    (oa : OracleComp (unifSpec + (erc8441CombinerSpec + (ByteArray →ₒ MLKEM.SharedSecret))) α)
    (hdom : oa.AllQueriesSatisfy Erc8441CombinerQueryInDomain) :
    (simulateQ (ByteArray →ₒ MLKEM.SharedSecret).romImpl
        (simulateQ erc8441CombinerEncoding.encodeImpl oa)).run' ∅ =ᵈ
      (simulateQ erc8441CombinerEncoding.typedImpl oa).run' (∅, ∅) := by
  refine evalDistEq_of_forall_prEvent_le fun P => ?_
  rw [StateT.run'_eq, StateT.run'_eq, prEvent_map, prEvent_map]
  exact erc8441_combiner_bytesRO_le_typedRO hp oa P hdom

/-- The probe of the combiner bridge: the typed query at `t`, then the raw SHA3-256 query at the
byte preimage of `t`, which is the case of a computation hashing a combiner preimage itself. -/
def erc8441CombinerProbe (t : Erc8441CombinerQuery) :
    OracleComp (unifSpec + (erc8441CombinerSpec + (ByteArray →ₒ MLKEM.SharedSecret)))
      (MLKEM.SharedSecret × MLKEM.SharedSecret) :=
  liftM ((unifSpec + (erc8441CombinerSpec + (ByteArray →ₒ MLKEM.SharedSecret))).query
    (.inr (.inl t))) >>= fun a =>
  liftM ((unifSpec + (erc8441CombinerSpec + (ByteArray →ₒ MLKEM.SharedSecret))).query
    (.inr (.inr (erc8441CombinerPreimage t)))) >>= fun b => pure (a, b)

/-- **The hypothesis of the combiner bridge is satisfiable** by a computation that makes a typed
in-domain query and a raw byte query at a combiner preimage: in-domain queries exist, and the
probe at each of them satisfies `Erc8441CombinerQueryInDomain`. -/
theorem erc8441_combiner_bytesRO_hypotheses_inhabited :
    (∃ t, t ∈ erc8441CombinerDomain) ∧
      ∀ t ∈ erc8441CombinerDomain,
        (erc8441CombinerProbe t).AllQueriesSatisfy Erc8441CombinerQueryInDomain := by
  refine ⟨?_, fun t ht => ?_⟩
  · obtain ⟨t, ht, -⟩ := exists_mem_erc8441CombinerDomain_preimage_eq
      (.zero, ⟨ByteArray.empty, Vector.replicate 32 0⟩, .zero, ctOfBytes ByteArray.empty,
        Vector.replicate 32 0, Vector.replicate 32 0)
    exact ⟨t, ht⟩
  · unfold erc8441CombinerProbe
    refine (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨?_, fun _ => ?_⟩
    · intro t' h
      cases h
      exact ht
    · refine (allQueriesSatisfy_query_bind_iff _ _ _).mpr
        ⟨?_, fun _ => allQueriesSatisfy_pure _ _⟩
      intro t' h
      cases h

end PqStealth.Erc8441
