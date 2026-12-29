import ERC8441.Concrete
import ERC8441.Proof.Theorems
import PqStealth.Erc8441.ErcModelCurve

/-!
# Sender and recipient agree in the ERC-8441 Lean package

The three `_sender` theorems of the Lean package in the assets of ERC-8441 assume facts about
secp256k1: the scanner's decoder accepts the announced `epk` (`hepk`), the two sides of the ECDH
agree (`hecdh`), and one-time secret keys belong to the stealth public keys (`hkey`). Here
`ErcModelCurve` discharges all three.

What remains is about ML-KEM-1024, for the one payment: the ciphertext has 1568 bytes (`hct`) and
decapsulation returns the encapsulated secret (`hdec`). ML-KEM has a decapsulation failure
probability, so `hdec` does not hold for every key and every `m`; this module gives no bound.
Nothing here is a security statement.

## Main statements

* `PqStealth.Erc8441.ErcModel.scan_sender`: the scanner finds the sender's announcement.
* `PqStealth.Erc8441.ErcModel.checkStealthAddress_sender`: `checkStealthAddress` answers `true`.
* `PqStealth.Erc8441.ErcModel.computeStealthKey_sender`: `computeStealthKey` returns a key.
* `PqStealth.Erc8441.ErcModel.payment_roundtrip`: the three together, from the recipient's seed.
* `PqStealth.Erc8441.ErcModel.payment_roundtrip_hypotheses_inhabited`: its hypotheses hold together
  for constant stand-ins of the hash functions and of ML-KEM-1024.
-/

namespace PqStealth.Erc8441.ErcModel

open ERC8441 (pointLength ctLength ekLength Bytes Hashes Kem Announcement ScannerKeys Keys slice
  u256be sender bind_scanner keygen scan compress decompress ecdh_x mul stealth_sk stealth_pk
  scalar_valid)
open EthLib.Cryptography.Secp256k1 (curve nsmul_order)

variable {hs : Hashes} {kem : Kem}

/-! ## The three facts about the curve -/

/-- `hepk`: the decoder accepts what a sender announces. -/
theorem decompress_epk {k : Nat} {E : Nat × Nat} (h : mul k ERC8441.G = some E) :
    decompress (compress E) = some E :=
  decompress_compress ((mul_G k).symm.trans h)

/-- `hecdh`: the ECDH is symmetric. -/
theorem ecdh_x_comm {a b : Nat} {A B : Nat × Nat} (hA : mul a ERC8441.G = some A)
    (hB : mul b ERC8441.G = some B) : ecdh_x a B = ecdh_x b A := by
  rw [ecdh_x, ecdh_x, ← hA, ← hB, mul_G, mul_G, mul_coords, mul_coords, smul_comm]

/-- `hkey`: the one-time secret key belongs to the stealth public key, for every offset. -/
theorem mul_stealth_sk {s : Nat} {S : Nat × Nat} (hS : mul s ERC8441.G = some S) (t : Nat) :
    mul (stealth_sk s t) ERC8441.G = stealth_pk S t := by
  have hn : ((s + t) % ERC8441.n) • g = (s + t) • g := by
    conv_rhs => rw [← Nat.mod_add_div (s + t) ERC8441.n]
    rw [add_nsmul, mul_nsmul, n_eq, nsmul_order, nsmul_zero, add_zero]
  rw [stealth_sk, stealth_pk, ← hS, mul_G, mul_G, mul_G, hn, add_nsmul, add_coords]

/-- The scanner's view of the sender's `epk`. -/
theorem epk_sender {«meta» esk m : Bytes} {a : Announcement}
    (hsend : sender hs kem «meta» esk m = some a) :
    ∃ E, mul (u256be esk) ERC8441.G = some E ∧
      decompress (slice a.ephemeralPubKey 0 pointLength) = some E := by
  obtain ⟨_, _, _, E, _, _, _, _, hE, _, _, hepkct, _⟩ := ERC8441.sender_eq_some hsend
  refine ⟨E, hE, ?_⟩
  rw [hepkct, ERC8441.slice_append_left _ _ (ERC8441.compress_length E).symm]
  exact decompress_epk hE

/-- The ECDH hypothesis of the ERC package, for a bound scanner. -/
theorem ecdh_sender {«meta» esk m tracking_key : Bytes} {a : Announcement} {k : ScannerKeys}
    (hsend : sender hs kem «meta» esk m = some a)
    (hbind : bind_scanner kem tracking_key «meta» = some k) :
    ∀ E V, decompress (slice a.ephemeralPubKey 0 pointLength) = some E →
      decompress k.viewing_pk_ec = some V → ecdh_x k.viewing_ec E = ecdh_x (u256be esk) V := by
  intro E V hE hV
  obtain ⟨E', hmul, hE'⟩ := epk_sender hsend
  obtain ⟨_, _, _, V', _, _, _, hV', hcV, _, _, hkv, _⟩ := ERC8441.bind_scanner_eq_some hbind
  rw [hkv, ← hcV, decompress_epk hV'] at hV
  cases hE'.symm.trans hE
  cases hV
  exact ecdh_x_comm hV' hmul

/-! ## Agreement -/

/-- **The scanner finds the sender's announcement**, given only that the hash functions return 32
bytes and that ML-KEM-1024 worked for this payment. -/
theorem scan_sender {«meta» esk m tracking_key : Bytes} {a : Announcement} {k : ScannerKeys}
    (hH : hs.WellFormed)
    (hsend : sender hs kem «meta» esk m = some a)
    (hbind : bind_scanner kem tracking_key «meta» = some k)
    (hct : (kem.Encaps_internal k.ek m).1.length = ctLength)
    (hdec : kem.Decaps_internal k.dk (kem.Encaps_internal k.ek m).1 =
      (kem.Encaps_internal k.ek m).2) :
    ∃ ss, scan hs kem k a = .found ss := by
  obtain ⟨E, _, hE⟩ := epk_sender hsend
  exact ERC8441.scan_sender hH hsend hbind hct hdec (Option.isSome_iff_exists.2 ⟨E, hE⟩)
    (ecdh_sender hsend hbind)

/-- **`checkStealthAddress` answers `true` on the sender's announcement.** -/
theorem checkStealthAddress_sender {«meta» esk m tracking_key : Bytes} {a : Announcement}
    {k : ScannerKeys}
    (hsend : sender hs kem «meta» esk m = some a)
    (hbind : bind_scanner kem tracking_key «meta» = some k)
    (hct : (kem.Encaps_internal k.ek m).1.length = ctLength)
    (hdec : kem.Decaps_internal k.dk (kem.Encaps_internal k.ek m).1 =
      (kem.Encaps_internal k.ek m).2) :
    ERC8441.checkStealthAddress hs kem a.stealthAddress a.ephemeralPubKey tracking_key
      (slice «meta» 0 pointLength) = some true := by
  obtain ⟨E, _, hE⟩ := epk_sender hsend
  exact ERC8441.checkStealthAddress_sender hsend hbind hct hdec
    (Option.isSome_iff_exists.2 ⟨E, hE⟩) (ecdh_sender hsend hbind)

/-- **`computeStealthKey` returns a key on the sender's announcement**, for the secret key of the
meta-address's `spending_pk` (`hS`). -/
theorem computeStealthKey_sender {«meta» esk m tracking_key spendingKey : Bytes}
    {a : Announcement} {k : ScannerKeys}
    (hsend : sender hs kem «meta» esk m = some a)
    (hbind : bind_scanner kem tracking_key «meta» = some k)
    (hct : (kem.Encaps_internal k.ek m).1.length = ctLength)
    (hdec : kem.Decaps_internal k.dk (kem.Encaps_internal k.ek m).1 =
      (kem.Encaps_internal k.ek m).2)
    (hsk : spendingKey.length = 32 ∧ scalar_valid (u256be spendingKey))
    (hS : mul (u256be spendingKey) ERC8441.G = some k.spending_pk) :
    ∃ key, ERC8441.computeStealthKey hs kem a.stealthAddress a.ephemeralPubKey tracking_key
      spendingKey = some key := by
  obtain ⟨E, _, hE⟩ := epk_sender hsend
  exact ERC8441.computeStealthKey_sender hsend hbind hct hdec
    (Option.isSome_iff_exists.2 ⟨E, hE⟩) (ecdh_sender hsend hbind) hsk (mul_stealth_sk hS)

/-! ## From the recipient's seed -/

/-- What key generation returns. -/
theorem keygen_eq_some {seed : Bytes} {keys : Keys} (h : keygen kem seed = some keys) :
    ∃ S V, mul (u256be (slice seed 0 32)) ERC8441.G = some S ∧
      mul (u256be (slice seed 32 64)) ERC8441.G = some V ∧
      keys.meta_address = compress S ++ compress V ++
        (kem.KeyGen_internal (slice seed 64 96) (slice seed 96 128)).1 := by
  unfold keygen at h
  dsimp only at h
  split at h
  · split at h
    · next S V hS hV =>
      cases h
      exact ⟨S, V, hS, hV, rfl⟩
    · cases h
  · cases h

/-- **Round trip.** A recipient generates keys from a seed, and a sender's attempt on the
meta-address succeeds. If the hash functions return 32 bytes and ML-KEM-1024 worked for this
payment, then the tracking key binds to the meta-address, the scanner finds the payment,
`checkStealthAddress` answers `true`, and `computeStealthKey` with the master key returns a key.
`ERC8441.hashes_wellFormed` proves `hH` for the hash functions of the ERC. -/
theorem payment_roundtrip {seed esk m : Bytes} {keys : Keys} {a : Announcement}
    (hH : hs.WellFormed)
    (hkeys : keygen kem seed = some keys)
    (hsend : sender hs kem keys.meta_address esk m = some a)
    (hct : (kem.Encaps_internal
      (kem.KeyGen_internal (slice seed 64 96) (slice seed 96 128)).1 m).1.length = ctLength)
    (hdec : kem.Decaps_internal (kem.KeyGen_internal (slice seed 64 96) (slice seed 96 128)).2
        (kem.Encaps_internal (kem.KeyGen_internal (slice seed 64 96) (slice seed 96 128)).1 m).1 =
      (kem.Encaps_internal (kem.KeyGen_internal (slice seed 64 96) (slice seed 96 128)).1 m).2) :
    ∃ k ss key, bind_scanner kem keys.tracking_key keys.meta_address = some k ∧
      scan hs kem k a = .found ss ∧
      ERC8441.checkStealthAddress hs kem a.stealthAddress a.ephemeralPubKey keys.tracking_key
        (slice keys.meta_address 0 pointLength) = some true ∧
      ERC8441.computeStealthKey hs kem a.stealthAddress a.ephemeralPubKey keys.tracking_key
        keys.master_key = some key := by
  obtain ⟨hlen, hmk, htk, hs₀, hv₀, -⟩ := ERC8441.keygen_sound hkeys
  obtain ⟨S, V, hS, hV, hmeta⟩ := keygen_eq_some hkeys
  obtain ⟨ma, _, _, _, _, hma, -⟩ := ERC8441.sender_eq_some hsend
  obtain ⟨hcat, h₁, h₂, h₃, -⟩ := (ERC8441.decode_meta_eq_some_iff _ _).1 hma
  rw [hmeta] at hcat
  obtain ⟨h12, hek⟩ := List.append_inj hcat (by
    rw [List.length_append, List.length_append, h₁, h₂, ERC8441.compress_length,
      ERC8441.compress_length])
  obtain ⟨hsp, hvp⟩ := List.append_inj h12 (by rw [h₁, ERC8441.compress_length])
  have hslice : ∀ i j, j ≤ 96 → slice (slice seed 32 128) i j = slice seed (32 + i) (32 + j) := by
    intro i j hj
    unfold ERC8441.slice
    rw [List.drop_take, List.drop_drop, List.take_take]
    congr 1
    omega
  have htr : ERC8441.decode_tracking keys.tracking_key =
      some (u256be (slice seed 32 64), slice seed 64 96, slice seed 96 128) := by
    unfold ERC8441.decode_tracking
    rw [htk, hslice 0 32 (by decide), hslice 32 64 (by decide), hslice 64 96 (by decide)]
    exact ite_eq_left ⟨ERC8441.slice_length (by omega), hv₀⟩
  have hbind : bind_scanner kem keys.tracking_key keys.meta_address =
      some ⟨u256be (slice seed 32 64), (kem.KeyGen_internal (slice seed 64 96)
        (slice seed 96 128)).2, S, ma.viewing_pk_ec, ma.ek⟩ := by
    simp only [bind_scanner, htr, hma, ← hsp, decompress_epk hS, hV]
    exact ite_eq_left ⟨hvp, hek⟩
  rw [hek] at hct hdec
  obtain ⟨ss, hscan⟩ := scan_sender hH hsend hbind hct hdec
  obtain ⟨key, hkey⟩ := computeStealthKey_sender (spendingKey := keys.master_key) hsend hbind
    hct hdec (by rw [hmk]; exact ⟨ERC8441.slice_length (by omega), hs₀⟩) (by rw [hmk]; exact hS)
  exact ⟨_, ss, key, hbind, hscan, checkStealthAddress_sender hsend hbind hct hdec, hkey⟩

/-- A stand-in for the hash functions: 32 bytes `0x01` on every input. -/
def constHashes : Hashes :=
  ⟨fun _ => List.replicate 32 1, fun _ => List.replicate 32 1, fun _ => List.replicate 32 1⟩

/-- A stand-in for ML-KEM-1024 with the right lengths and a constant secret. -/
def constKem : Kem :=
  ⟨fun _ _ => (List.replicate ekLength 0, []),
    fun _ _ => (List.replicate ctLength 0, List.replicate 32 0), fun _ _ => List.replicate 32 0⟩

/-- The hypotheses of `payment_roundtrip` hold together for some hash functions and some `kem`, so
the theorem is not vacuous. The witnesses are constant functions, not ML-KEM-1024. -/
theorem payment_roundtrip_hypotheses_inhabited :
    ∃ (hs : Hashes) (kem : Kem) (seed esk m : Bytes) (keys : Keys) (a : Announcement),
      hs.WellFormed ∧ keygen kem seed = some keys ∧
      sender hs kem keys.meta_address esk m = some a ∧
      (kem.Encaps_internal
        (kem.KeyGen_internal (slice seed 64 96) (slice seed 96 128)).1 m).1.length = ctLength ∧
      kem.Decaps_internal (kem.KeyGen_internal (slice seed 64 96) (slice seed 96 128)).2
          (kem.Encaps_internal (kem.KeyGen_internal (slice seed 64 96) (slice seed 96 128)).1 m).1 =
        (kem.Encaps_internal
          (kem.KeyGen_internal (slice seed 64 96) (slice seed 96 128)).1 m).2 := by
  obtain ⟨S, hS⟩ := exists_mul_G (k := 1) (by decide)
  obtain ⟨V, hV⟩ := exists_mul_G (k := 2) (by decide)
  obtain ⟨Q, hQ⟩ := exists_mul_G
    (k := stealth_sk 1 (u256be (List.replicate 32 1))) (by decide)
  have hseed : ERC8441.keygen constKem
      (ERC8441.be 32 1 ++ ERC8441.be 32 2 ++ List.replicate 64 0) = some
        ⟨compress S ++ compress V ++ List.replicate ekLength 0, ERC8441.be 32 1,
          ERC8441.be 32 2 ++ List.replicate 64 0⟩ := by
    have h₁ : u256be
        (slice (ERC8441.be 32 1 ++ ERC8441.be 32 2 ++ List.replicate 64 0) 0 32) = 1 := by decide
    have h₂ : u256be
        (slice (ERC8441.be 32 1 ++ ERC8441.be 32 2 ++ List.replicate 64 0) 32 64) = 2 := by decide
    simp only [keygen, h₁, h₂, hS, hV]
    exact ite_eq_left (by decide +kernel)
  have hma : ERC8441.decode_meta (compress S ++ compress V ++ List.replicate ekLength 0) =
      some ⟨compress S, compress V, List.replicate ekLength 0⟩ := by
    refine (ERC8441.decode_meta_eq_some_iff _ _).2 ⟨rfl, ERC8441.compress_length S,
      ERC8441.compress_length V, List.length_replicate, ?_, ?_⟩
    · exact Option.isSome_iff_exists.2 ⟨S, decompress_epk hS⟩
    · exact Option.isSome_iff_exists.2 ⟨V, decompress_epk hV⟩
  have hec : ecdh_x 1 V = some (ERC8441.be 32 V.1) := by
    rw [ecdh_x, ← hV, mul_G, mul_coords, one_nsmul, ← mul_G, hV]
    rfl
  have hu : u256be (ERC8441.be 32 1) = 1 := by decide
  have haddr : ∀ ss, ERC8441.stealth_address constHashes S ss =
      some (ERC8441.address constHashes Q) := by
    intro ss
    have hH : ERC8441.H constHashes ss = some (u256be (List.replicate 32 1)) :=
      (ERC8441.offset_eq_some_iff _ _).2 ⟨rfl, by decide⟩
    simp only [ERC8441.stealth_address, hH, ← mul_stealth_sk hS, hQ, Option.map_some]
  have hck : ERC8441.ek_check (List.replicate ekLength 0) = true := by decide +kernel
  have hsend : ∃ a, sender constHashes constKem
      (compress S ++ compress V ++ List.replicate ekLength 0) (ERC8441.be 32 1) [] = some a := by
    simp only [sender, hma, hck, hu, decompress_epk hS, decompress_epk hV, hS, hec, haddr,
      Option.map_some]
    exact ⟨_, ite_eq_left (by decide)⟩
  obtain ⟨a, ha⟩ := hsend
  exact ⟨constHashes, constKem, _, ERC8441.be 32 1, [], _, a,
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, hseed, ha, List.length_replicate, rfl⟩

end PqStealth.Erc8441.ErcModel
