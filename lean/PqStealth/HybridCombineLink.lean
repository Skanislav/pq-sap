import PqStealth.HybridCombineInj
import PqStealth.MLKEM
import PqStealth.Secp256k1KEM

/-!
# The byte-level combiner as an instance of the abstract `combine`

The hybrid theorems take `combine : ViewingPub → EncapsulationKey → EphemeralPub → Ciphertext →
EcdhSecret → MLKEM.SharedSecret → MLKEM.SharedSecret` as an abstract function, and model it as a random
oracle on its six inputs (`combinerSpec`). ERC-8441 instead hashes a byte string:
`hybridCombine ds ssEc ssPq epk ct viewingPkEc ek = SHA3-256 (ds ‖ …)`.

This module connects the two. `concreteCombine` is `hybridCombine` composed with fixed-width
packers, with the type of the abstract `combine`; `concreteCombine_eq` says it factors through the
byte preimage; and `combineInput_injective` says that preimage determines the six inputs when the
packers are injective on size-correct values (`CombinerPackers.InjOn`). Distinct tuples then have
distinct preimages, a prerequisite for routing an ideal byte oracle on well-formed tuples.

The hybrid theorem restated at the end does not use that fact: `hybrid768_anonAdvantage_le_anoCca`
holds for every `combine`, so `secp256k1_concrete_hybrid768_anonAdvantage_le_anoCca` is that
theorem specialised, not a bound that depends on the combiner.

Injectivity is required only on size-correct ML-KEM values; `combinerPackers768_injOn_witness`
shows the hypothesis is satisfiable there. Honest ML-KEM outputs have the required sizes.
The compressed-point encoding and the game-level transport between ideal byte and tuple oracles
are not proved here. No equality between SHA3-256 and a random oracle is asserted.
-/

open OracleComp MLKEM MLKEM.Concrete

namespace PqStealth.Erc8441

/-- A fixed-width byte vector as a `ByteArray`. -/
def vecToByteArray {n : Nat} (v : Vector UInt8 n) : ByteArray := ⟨v.toArray⟩

/-- The `ByteArray` of a width-`n` vector has `n` bytes. -/
theorem vecToByteArray_size {n : Nat} (v : Vector UInt8 n) : (vecToByteArray v).size = n := by
  exact v.size_toArray

/-- Distinct width-`n` vectors give distinct byte arrays. -/
theorem vecToByteArray_injective {n : Nat} : Function.Injective (vecToByteArray (n := n)) := by
  intro v w h
  have h1 : v.toArray = w.toArray := congrArg ByteArray.data h
  exact Vector.toArray_inj.mp h1

/-- Fixed-width combiner encodings. The default KEM widths describe the historical 768 profile;
the 1024 reference profile supplies 1568 for both widths. -/
structure CombinerPackers (ViewingPub EncKey EphemeralPub KemCt EcdhSecret : Type)
    (ekBytes : Nat := 1184) (ctBytes : Nat := 1088) where
  /-- The recipient's compressed viewing key. -/
  viewing : ViewingPub → Vector UInt8 33
  /-- The ML-KEM encapsulation key. -/
  encKey : EncKey → Vector UInt8 ekBytes
  /-- The ephemeral compressed public key. -/
  ephemeral : EphemeralPub → Vector UInt8 33
  /-- The ML-KEM ciphertext. -/
  kemCt : KemCt → Vector UInt8 ctBytes
  /-- The ECDH shared secret, the x-coordinate alone. -/
  ecdhSecret : EcdhSecret → Vector UInt8 32

/-- The packers are injective where the protocol needs them: everywhere for the point and ECDH
packers, on `wfE`/`wfC` for the ML-KEM key and ciphertext packers. -/
def CombinerPackers.InjOn {V E P C S : Type} {ekBytes ctBytes : Nat}
    (pk : CombinerPackers V E P C S ekBytes ctBytes)
    (wfE : Set E) (wfC : Set C) : Prop :=
  Function.Injective pk.viewing ∧ Set.InjOn pk.encKey wfE ∧
    Function.Injective pk.ephemeral ∧ Set.InjOn pk.kemCt wfC ∧ Function.Injective pk.ecdhSecret

variable {V E P C S : Type} {ekBytes ctBytes : Nat}

/-- The byte string `hybridCombine` hashes, for the six abstract inputs. -/
def combineInput (pk : CombinerPackers V E P C S ekBytes ctBytes) (ds : ByteArray)
    (v : V) (e : E) (p : P) (c : C) (s : S) (q : MLKEM.SharedSecret) : ByteArray :=
  ds ++ vecToByteArray (pk.ecdhSecret s) ++ vecToByteArray q ++ vecToByteArray (pk.ephemeral p) ++
    vecToByteArray (pk.kemCt c) ++ vecToByteArray (pk.viewing v) ++ vecToByteArray (pk.encKey e)

/-- A reference-profile combiner input with the 28-byte domain separator has 3294 bytes. -/
theorem combineInput_1024_size (pk : CombinerPackers V E P C S 1568 1568)
    (ds : ByteArray) (hds : ds.size = 28)
    (v : V) (e : E) (p : P) (c : C) (s : S) (q : MLKEM.SharedSecret) :
    (combineInput pk ds v e p c s q).size = 3294 := by
  simp only [combineInput, ByteArray.size_append, vecToByteArray_size, hds]

/-- The ERC-8441 combiner at the type of the abstract `combine`. -/
def concreteCombine (pk : CombinerPackers V E P C S ekBytes ctBytes) (ds : ByteArray)
    (v : V) (e : E) (p : P) (c : C) (s : S) (q : MLKEM.SharedSecret) : MLKEM.SharedSecret :=
  ⟨(hybridCombine ds (vecToByteArray (pk.ecdhSecret s)) (vecToByteArray q)
      (vecToByteArray (pk.ephemeral p)) (vecToByteArray (pk.kemCt c))
      (vecToByteArray (pk.viewing v)) (vecToByteArray (pk.encKey e))).data,
    by
      have h := hybridCombine_length ds (vecToByteArray (pk.ecdhSecret s)) (vecToByteArray q)
        (vecToByteArray (pk.ephemeral p)) (vecToByteArray (pk.kemCt c))
        (vecToByteArray (pk.viewing v)) (vecToByteArray (pk.encKey e))
      exact h⟩

/-- `concreteCombine` is SHA3-256 of the byte preimage `combineInput`. -/
theorem concreteCombine_eq (pk : CombinerPackers V E P C S ekBytes ctBytes) (ds : ByteArray)
    (v : V) (e : E) (p : P) (c : C) (s : S) (q : MLKEM.SharedSecret) :
    (concreteCombine pk ds v e p c s q).toArray =
      (PqStealth.Crypto.Keccak.sha3_256 (combineInput pk ds v e p c s q)).data := rfl

/-- The preimage determines the six inputs when the packers are injective on the given domains.
This is not itself a game-level oracle equivalence. -/
theorem combineInput_injective {pk : CombinerPackers V E P C S ekBytes ctBytes}
    {wfE : Set E} {wfC : Set C}
    (hpk : pk.InjOn wfE wfC)
    (ds : ByteArray) {v v' : V} {e e' : E} {p p' : P} {c c' : C} {s s' : S}
    {q q' : MLKEM.SharedSecret} (he : e ∈ wfE) (he' : e' ∈ wfE) (hc : c ∈ wfC) (hc' : c' ∈ wfC)
    (h : combineInput pk ds v e p c s q = combineInput pk ds v' e' p' c' s' q') :
    v = v' ∧ e = e' ∧ p = p' ∧ c = c' ∧ s = s' ∧ q = q' := by
  obtain ⟨hv, hEk, hp, hCt, hs⟩ := hpk
  have sz : ∀ {n : Nat} (x : Vector UInt8 n), (vecToByteArray x).size = n := vecToByteArray_size
  obtain ⟨-, hs₁, hq₁, hp₁, hc₁, hv₁, he₁⟩ :=
    hybridCombine_preimage_injective (by rfl) (by rw [sz, sz]) (by rw [sz, sz])
      (by rw [sz, sz]) (by rw [sz, sz]) (by rw [sz, sz]) h
  exact ⟨hv (vecToByteArray_injective hv₁), hEk he he' (vecToByteArray_injective he₁),
    hp (vecToByteArray_injective hp₁), hCt hc hc' (vecToByteArray_injective hc₁),
    hs (vecToByteArray_injective hs₁), vecToByteArray_injective hq₁⟩

/-- Equal pointwise packings of two byte arrays of fixed sizes force equal parts. -/
theorem appendPack_inj {m n : Nat} {x x' y y' : Array UInt8} (hx : x.size = m) (hx' : x'.size = m)
    (hy : y.size = n) (hy' : y'.size = n)
    (h : ∀ i : Nat, i < m + n → (x ++ y).getD i 0 = (x' ++ y').getD i 0) :
    x = x' ∧ y = y' := by
  have hsize : (x ++ y).size = m + n := by simp only [Array.size_append, hx, hy]
  have hsize' : (x' ++ y').size = m + n := by simp only [Array.size_append, hx', hy']
  have hxy : x ++ y = x' ++ y' := by
    apply Array.ext (hsize.trans hsize'.symm)
    intro i h1 h2
    have hget := h i (hsize ▸ h1)
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1,
      Array.getElem?_eq_getElem h2, Option.getD_some] at hget
    exact hget
  exact Array.append_inj hxy (hx.trans hx'.symm)

/-- Size-correct ML-KEM-768 encapsulation keys: the encoded `t̂` is 1152 B (the rest of the 1184 B
key is the seed `ρ`). -/
def mlkem768WellFormedEk :
    Set (MLKEM.EncapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding) :=
  {e | ByteArray.size e.tHatEncoded = 1152}

/-- Size-correct ML-KEM-768 ciphertexts: the `u` component is 960 B and the `v` component 128 B. -/
def mlkem768WellFormedCt :
    Set (MLKEM.Ciphertext MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding) :=
  {c | ByteArray.size c.uEncoded = 960 ∧ ByteArray.size c.vEncoded = 128}

/-- The ML-KEM-768 encapsulation key packed as `t̂ ‖ ρ`, 1184 B. -/
def mlkem768EkPacker
    (e : MLKEM.EncapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding) :
    Vector UInt8 1184 :=
  Vector.ofFn fun i => ((e.tHatEncoded : ByteArray).data ++ e.rho.toArray).getD i.val 0

/-- The ML-KEM-768 ciphertext packed as `u ‖ v`, 1088 B. -/
def mlkem768CtPacker
    (c : MLKEM.Ciphertext MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding) :
    Vector UInt8 1088 :=
  Vector.ofFn fun i => ((c.uEncoded : ByteArray).data ++ (c.vEncoded : ByteArray).data).getD i.val 0

/-- The concrete public-key encoder produces 1152 bytes. -/
theorem mlkem768_tHat_encoded_size (t : TqVec mlkem768.k) :
    (mlkem768Encoding.byteEncode12Vec t : ByteArray).size = 1152 := by
  exact concreteEncoding_byteEncode12Vec_size mlkem768 t

/-- The concrete ciphertext `u` encoder produces 960 bytes. -/
theorem mlkem768_u_encoded_size (u : RqVec mlkem768.k) :
    (mlkem768Encoding.byteEncodeDUVec u : ByteArray).size = 960 := by
  exact concreteEncoding_byteEncodeDUVec_size mlkem768 u

/-- The concrete ciphertext `v` encoder produces 128 bytes. -/
theorem mlkem768_v_encoded_size (v : Rq) :
    (mlkem768Encoding.byteEncodeDV v : ByteArray).size = 128 := by
  exact concreteEncoding_byteEncodeDV_size mlkem768 v

/-- Deterministic K-PKE key generation emits a size-correct public key. -/
theorem mlkem768_keygenFromSeed_wf (d : Seed32) :
    (KPKE.keygenFromSeed concreteNTTRingOps mlkem768Encoding mlkem768Primitives d).1 ∈
      mlkem768WellFormedEk := by
  exact mlkem768_tHat_encoded_size _

/-- Deterministic K-PKE encryption emits size-correct ciphertext components, even when its
input key has not passed the public key check. -/
theorem mlkem768_encrypt_wf (ek : EncapsulationKey mlkem768 mlkem768Encoding)
    (m : Message) (coins : Coins) :
    KPKE.encrypt concreteNTTRingOps mlkem768Encoding mlkem768Primitives ek m coins ∈
      mlkem768WellFormedCt := by
  exact ⟨mlkem768_u_encoded_size _, mlkem768_v_encoded_size _⟩

/-- Internal key generation emits a size-correct public key and stores the same key in the
decapsulation key. -/
theorem mlkem768_keygenInternal_wf (d z : Seed32) :
    let keys := keygenInternal concreteNTTRingOps mlkem768Encoding mlkem768Primitives d z
    keys.1 ∈ mlkem768WellFormedEk ∧ keys.2.ekPKE = keys.1 := by
  exact ⟨mlkem768_keygenFromSeed_wf d, rfl⟩

/-- Internal encapsulation emits a size-correct ciphertext, without asserting that its input
key is valid. -/
theorem mlkem768_encapsInternal_wf
    (ek : EncapsulationKey mlkem768 mlkem768Encoding) (m : Message) :
    (encapsInternal concreteNTTRingOps mlkem768Encoding mlkem768Primitives ek m).2 ∈
      mlkem768WellFormedCt := by
  exact mlkem768_encrypt_wf ek m _

/-- Every key pair in the KEM adapter's support has a size-correct public key, and the secret
key stores that public key. -/
theorem mlkem768KEM_keygen_support_wf
    (ek : EncapsulationKey mlkem768 mlkem768Encoding)
    (dk : DecapsulationKey mlkem768 mlkem768Encoding)
    (h : (ek, dk) ∈ support mlkem768KEM.keygen) :
    ek ∈ mlkem768WellFormedEk ∧ dk.ekPKE = ek := by
  simp only [mlkem768KEM, asKEMScheme, keygen, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at h
  obtain ⟨d, _, z, _, h⟩ := h
  have he := congrArg Prod.fst h
  have hd := congrArg Prod.snd h
  change ek = (keygenInternal concreteNTTRingOps mlkem768Encoding mlkem768Primitives d z).1 at he
  change dk = (keygenInternal concreteNTTRingOps mlkem768Encoding mlkem768Primitives d z).2 at hd
  rw [he, hd]
  exact mlkem768_keygenInternal_wf d z

/-- Every ciphertext in the KEM adapter's encapsulation support has the encoded component
sizes, including when encapsulation is called with an unchecked key. -/
theorem mlkem768KEM_encaps_support_wf
    (ek : EncapsulationKey mlkem768 mlkem768Encoding)
    (c : Ciphertext mlkem768 mlkem768Encoding) (k : SharedSecret)
    (h : (c, k) ∈ support (mlkem768KEM.encaps ek)) : c ∈ mlkem768WellFormedCt := by
  simp only [mlkem768KEM, asKEMScheme, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at h
  obtain ⟨m, _, h⟩ := h
  have hc : c = (encapsInternal concreteNTTRingOps mlkem768Encoding
      mlkem768Primitives ek m).2 := congrArg Prod.fst h
  rw [hc]
  exact mlkem768_encapsInternal_wf ek m

/-- A fixed-width packer that reads a correctly sized array preserves the whole array. -/
private theorem packArray_eq {n : Nat} (a : Array UInt8) (h : a.size = n) :
    (Vector.ofFn (fun i : Fin n => a.getD i.val 0)).toArray = a := by
  apply Array.ext (by simpa only [Vector.size_toArray] using h.symm)
  intro i hi hj
  simp only [Vector.getElem_toArray, Vector.getElem_ofFn, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem hj, Option.getD_some]

/-- On size-correct keys, the packer is exactly `t̂ ‖ ρ`, with no truncation or padding. -/
theorem mlkem768EkPacker_bytes
    (e : EncapsulationKey mlkem768 mlkem768Encoding) (he : e ∈ mlkem768WellFormedEk) :
    vecToByteArray (mlkem768EkPacker e) =
      ByteArray.append e.tHatEncoded (vecToByteArray e.rho) := by
  apply ByteArray.ext
  rw [show (ByteArray.append e.tHatEncoded (vecToByteArray e.rho)).data =
      (e.tHatEncoded : ByteArray).data ++ e.rho.toArray from
    @ByteArray.data_append e.tHatEncoded (vecToByteArray e.rho)]
  simp only [vecToByteArray, mlkem768EkPacker]
  apply packArray_eq
  simp only [Array.size_append, e.rho.size_toArray]
  change (e.tHatEncoded : ByteArray).data.size = 1152 at he
  omega

/-- On size-correct ciphertexts, the packer is exactly `u ‖ v`, with no truncation or padding. -/
theorem mlkem768CtPacker_bytes
    (c : Ciphertext mlkem768 mlkem768Encoding) (hc : c ∈ mlkem768WellFormedCt) :
    vecToByteArray (mlkem768CtPacker c) =
      ByteArray.append c.uEncoded c.vEncoded := by
  apply ByteArray.ext
  rw [show (ByteArray.append c.uEncoded c.vEncoded).data =
      (c.uEncoded : ByteArray).data ++ (c.vEncoded : ByteArray).data from
    @ByteArray.data_append c.uEncoded c.vEncoded]
  simp only [vecToByteArray, mlkem768CtPacker]
  apply packArray_eq
  change (c.uEncoded : ByteArray).data.size = 960 ∧
    (c.vEncoded : ByteArray).data.size = 128 at hc
  simp only [Array.size_append, hc.1, hc.2]

/-- A well-formed key's byte concatenation occupies 1184 bytes. -/
theorem mlkem768Ek_bytes_size
    (e : EncapsulationKey mlkem768 mlkem768Encoding) (he : e ∈ mlkem768WellFormedEk) :
    (ByteArray.append e.tHatEncoded (vecToByteArray e.rho)).size = 1184 := by
  rw [← mlkem768EkPacker_bytes e he, vecToByteArray_size]

/-- A well-formed ciphertext's byte concatenation occupies 1088 bytes. -/
theorem mlkem768Ct_bytes_size
    (c : Ciphertext mlkem768 mlkem768Encoding) (hc : c ∈ mlkem768WellFormedCt) :
    (ByteArray.append c.uEncoded c.vEncoded).size = 1088 := by
  rw [← mlkem768CtPacker_bytes c hc, vecToByteArray_size]

/-- The key packer is injective on size-correct encapsulation keys. -/
theorem mlkem768EkPacker_injOn : Set.InjOn mlkem768EkPacker mlkem768WellFormedEk := by
  rintro ⟨t, r⟩ he ⟨t', r'⟩ he' h
  have hsz : (t : ByteArray).data.size = 1152 := he
  have hsz' : (t' : ByteArray).data.size = 1152 := he'
  obtain ⟨ht, hr⟩ := appendPack_inj hsz hsz' r.size_toArray r'.size_toArray (fun i hi => by
    have hget := congrArg (fun v : Vector UInt8 1184 => v[i]'(by omega)) h
    simpa only [mlkem768EkPacker, Vector.getElem_ofFn] using hget)
  have ht' : t = t' := ByteArray.ext ht
  have hr' : r = r' := Vector.toArray_inj.mp hr
  subst ht' hr'
  rfl

/-- The ciphertext packer is injective on size-correct ciphertexts. -/
theorem mlkem768CtPacker_injOn : Set.InjOn mlkem768CtPacker mlkem768WellFormedCt := by
  rintro ⟨u, v⟩ hc ⟨u', v'⟩ hc' h
  have hc1 : ByteArray.size u = 960 ∧ ByteArray.size v = 128 := hc
  have hc1' : ByteArray.size u' = 960 ∧ ByteArray.size v' = 128 := hc'
  have hu : (u : ByteArray).data.size = 960 := hc1.1
  have hv : (v : ByteArray).data.size = 128 := hc1.2
  have hu' : (u' : ByteArray).data.size = 960 := hc1'.1
  have hv' : (v' : ByteArray).data.size = 128 := hc1'.2
  obtain ⟨hu_eq, hv_eq⟩ := appendPack_inj hu hu' hv hv' (fun i hi => by
    have hget := congrArg (fun w : Vector UInt8 1088 => w[i]'(by omega)) h
    simpa only [mlkem768CtPacker, Vector.getElem_ofFn] using hget)
  have hu_eq' : u = u' := ByteArray.ext hu_eq
  have hv_eq' : v = v' := ByteArray.ext hv_eq
  subst hu_eq' hv_eq'
  rfl

/-! ## ML-KEM-1024 reference profile -/

/-- Encapsulation keys whose encoded polynomial vector has the ML-KEM-1024 width. -/
def mlkem1024WellFormedEk :
    Set (EncapsulationKey mlkem1024 mlkem1024Encoding) :=
  {e | ByteArray.size e.tHatEncoded = 1536}

/-- Ciphertexts whose encoded components have the ML-KEM-1024 widths. -/
def mlkem1024WellFormedCt :
    Set (Ciphertext mlkem1024 mlkem1024Encoding) :=
  {c | ByteArray.size c.uEncoded = 1408 ∧ ByteArray.size c.vEncoded = 160}

/-- Pack the encoded public key as `t̂ ‖ ρ`. -/
def mlkem1024EkPacker (e : EncapsulationKey mlkem1024 mlkem1024Encoding) :
    Vector UInt8 1568 :=
  Vector.ofFn fun i => ((e.tHatEncoded : ByteArray).data ++ e.rho.toArray).getD i.val 0

/-- Pack the encoded ciphertext as `u ‖ v`. -/
def mlkem1024CtPacker (c : Ciphertext mlkem1024 mlkem1024Encoding) :
    Vector UInt8 1568 :=
  Vector.ofFn fun i => ((c.uEncoded : ByteArray).data ++ (c.vEncoded : ByteArray).data).getD i.val 0

/-- The ML-KEM-1024 public-key encoder produces 1536 bytes. -/
theorem mlkem1024_tHat_encoded_size (t : TqVec mlkem1024.k) :
    (mlkem1024Encoding.byteEncode12Vec t : ByteArray).size = 1536 := by
  exact concreteEncoding_byteEncode12Vec_size mlkem1024 t

/-- The ML-KEM-1024 ciphertext `u` encoder produces 1408 bytes. -/
theorem mlkem1024_u_encoded_size (u : RqVec mlkem1024.k) :
    (mlkem1024Encoding.byteEncodeDUVec u : ByteArray).size = 1408 := by
  exact concreteEncoding_byteEncodeDUVec_size mlkem1024 u

/-- The ML-KEM-1024 ciphertext `v` encoder produces 160 bytes. -/
theorem mlkem1024_v_encoded_size (v : Rq) :
    (mlkem1024Encoding.byteEncodeDV v : ByteArray).size = 160 := by
  exact concreteEncoding_byteEncodeDV_size mlkem1024 v

/-- Deterministic K-PKE key generation emits a size-correct public key. -/
theorem mlkem1024_keygenFromSeed_wf (d : Seed32) :
    (KPKE.keygenFromSeed concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives d).1 ∈
      mlkem1024WellFormedEk := by
  exact mlkem1024_tHat_encoded_size _

/-- K-PKE encryption emits size-correct ciphertext components for every input key. -/
theorem mlkem1024_encrypt_wf (ek : EncapsulationKey mlkem1024 mlkem1024Encoding)
    (m : Message) (coins : Coins) :
    KPKE.encrypt concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives ek m coins ∈
      mlkem1024WellFormedCt := by
  exact ⟨mlkem1024_u_encoded_size _, mlkem1024_v_encoded_size _⟩

/-- Internal key generation emits a size-correct key and stores it in the decapsulation key. -/
theorem mlkem1024_keygenInternal_wf (d z : Seed32) :
    let keys := keygenInternal concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives d z
    keys.1 ∈ mlkem1024WellFormedEk ∧ keys.2.ekPKE = keys.1 := by
  exact ⟨mlkem1024_keygenFromSeed_wf d, rfl⟩

/-- Internal encapsulation emits a size-correct ciphertext, even for an unchecked key. -/
theorem mlkem1024_encapsInternal_wf
    (ek : EncapsulationKey mlkem1024 mlkem1024Encoding) (m : Message) :
    (encapsInternal concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives ek m).2 ∈
      mlkem1024WellFormedCt := by
  exact mlkem1024_encrypt_wf ek m _

/-- Every generated key pair has a size-correct public key stored in its secret key. -/
theorem mlkem1024KEM_keygen_support_wf
    (ek : EncapsulationKey mlkem1024 mlkem1024Encoding)
    (dk : DecapsulationKey mlkem1024 mlkem1024Encoding)
    (h : (ek, dk) ∈ support mlkem1024KEM.keygen) :
    ek ∈ mlkem1024WellFormedEk ∧ dk.ekPKE = ek := by
  simp only [mlkem1024KEM, asKEMScheme, keygen, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at h
  obtain ⟨d, _, z, _, h⟩ := h
  have he := congrArg Prod.fst h
  have hd := congrArg Prod.snd h
  change ek = (keygenInternal concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives d z).1 at he
  change dk = (keygenInternal concreteNTTRingOps mlkem1024Encoding mlkem1024Primitives d z).2 at hd
  rw [he, hd]
  exact mlkem1024_keygenInternal_wf d z

/-- Every ciphertext in the encapsulation support has the expected component widths. -/
theorem mlkem1024KEM_encaps_support_wf
    (ek : EncapsulationKey mlkem1024 mlkem1024Encoding)
    (c : Ciphertext mlkem1024 mlkem1024Encoding) (k : SharedSecret)
    (h : (c, k) ∈ support (mlkem1024KEM.encaps ek)) : c ∈ mlkem1024WellFormedCt := by
  simp only [mlkem1024KEM, asKEMScheme, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at h
  obtain ⟨m, _, h⟩ := h
  have hc : c = (encapsInternal concreteNTTRingOps mlkem1024Encoding
      mlkem1024Primitives ek m).2 := congrArg Prod.fst h
  rw [hc]
  exact mlkem1024_encapsInternal_wf ek m

/-- On size-correct keys, packing is exactly `t̂ ‖ ρ`, without padding or truncation. -/
theorem mlkem1024EkPacker_bytes
    (e : EncapsulationKey mlkem1024 mlkem1024Encoding) (he : e ∈ mlkem1024WellFormedEk) :
    vecToByteArray (mlkem1024EkPacker e) =
      ByteArray.append e.tHatEncoded (vecToByteArray e.rho) := by
  apply ByteArray.ext
  rw [show (ByteArray.append e.tHatEncoded (vecToByteArray e.rho)).data =
      (e.tHatEncoded : ByteArray).data ++ e.rho.toArray from
    @ByteArray.data_append e.tHatEncoded (vecToByteArray e.rho)]
  simp only [vecToByteArray, mlkem1024EkPacker]
  apply packArray_eq
  simp only [Array.size_append, e.rho.size_toArray]
  change (e.tHatEncoded : ByteArray).data.size = 1536 at he
  omega

/-- On size-correct ciphertexts, packing is exactly `u ‖ v`. -/
theorem mlkem1024CtPacker_bytes
    (c : Ciphertext mlkem1024 mlkem1024Encoding) (hc : c ∈ mlkem1024WellFormedCt) :
    vecToByteArray (mlkem1024CtPacker c) = ByteArray.append c.uEncoded c.vEncoded := by
  apply ByteArray.ext
  rw [show (ByteArray.append c.uEncoded c.vEncoded).data =
      (c.uEncoded : ByteArray).data ++ (c.vEncoded : ByteArray).data from
    @ByteArray.data_append c.uEncoded c.vEncoded]
  simp only [vecToByteArray, mlkem1024CtPacker]
  apply packArray_eq
  change (c.uEncoded : ByteArray).data.size = 1408 ∧
    (c.vEncoded : ByteArray).data.size = 160 at hc
  simp only [Array.size_append, hc.1, hc.2]

/-- A size-correct public key occupies 1568 bytes when serialized. -/
theorem mlkem1024Ek_bytes_size
    (e : EncapsulationKey mlkem1024 mlkem1024Encoding) (he : e ∈ mlkem1024WellFormedEk) :
    (ByteArray.append e.tHatEncoded (vecToByteArray e.rho)).size = 1568 := by
  rw [← mlkem1024EkPacker_bytes e he, vecToByteArray_size]

/-- A size-correct ciphertext occupies 1568 bytes when serialized. -/
theorem mlkem1024Ct_bytes_size
    (c : Ciphertext mlkem1024 mlkem1024Encoding) (hc : c ∈ mlkem1024WellFormedCt) :
    (ByteArray.append c.uEncoded c.vEncoded).size = 1568 := by
  rw [← mlkem1024CtPacker_bytes c hc, vecToByteArray_size]

/-- The public-key packer is injective on size-correct keys. -/
theorem mlkem1024EkPacker_injOn : Set.InjOn mlkem1024EkPacker mlkem1024WellFormedEk := by
  rintro ⟨t, r⟩ he ⟨t', r'⟩ he' h
  have hsz : (t : ByteArray).data.size = 1536 := he
  have hsz' : (t' : ByteArray).data.size = 1536 := he'
  obtain ⟨ht, hr⟩ := appendPack_inj hsz hsz' r.size_toArray r'.size_toArray (fun i hi => by
    have hget := congrArg (fun v : Vector UInt8 1568 => v[i]'(by omega)) h
    simpa only [mlkem1024EkPacker, Vector.getElem_ofFn] using hget)
  have ht' : t = t' := ByteArray.ext ht
  have hr' : r = r' := Vector.toArray_inj.mp hr
  subst ht' hr'
  rfl

/-- The ciphertext packer is injective on size-correct ciphertexts. -/
theorem mlkem1024CtPacker_injOn : Set.InjOn mlkem1024CtPacker mlkem1024WellFormedCt := by
  rintro ⟨u, v⟩ hc ⟨u', v'⟩ hc' h
  have hc1 : ByteArray.size u = 1408 ∧ ByteArray.size v = 160 := hc
  have hc1' : ByteArray.size u' = 1408 ∧ ByteArray.size v' = 160 := hc'
  have hu : (u : ByteArray).data.size = 1408 := hc1.1
  have hv : (v : ByteArray).data.size = 160 := hc1.2
  have hu' : (u' : ByteArray).data.size = 1408 := hc1'.1
  have hv' : (v' : ByteArray).data.size = 160 := hc1'.2
  obtain ⟨hu_eq, hv_eq⟩ := appendPack_inj hu hu' hv hv' (fun i hi => by
    have hget := congrArg (fun w : Vector UInt8 1568 => w[i]'(by omega)) h
    simpa only [mlkem1024CtPacker, Vector.getElem_ofFn] using hget)
  have hu_eq' : u = u' := ByteArray.ext hu_eq
  have hv_eq' : v = v' := ByteArray.ext hv_eq
  subst hu_eq' hv_eq'
  rfl

/-- The 1024 packers satisfy the supported-domain injectivity hypothesis. -/
theorem combinerPackers1024_injOn_witness :
    (⟨id, mlkem1024EkPacker, id, mlkem1024CtPacker, id⟩ :
      CombinerPackers (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) (Vector UInt8 33)
        (Ciphertext mlkem1024 mlkem1024Encoding) (Vector UInt8 32) 1568 1568).InjOn
      mlkem1024WellFormedEk mlkem1024WellFormedCt :=
  ⟨Function.injective_id, mlkem1024EkPacker_injOn, Function.injective_id,
    mlkem1024CtPacker_injOn, Function.injective_id⟩

/-- Historical ML-KEM-768 packers are injective on size-correct values. -/
theorem combinerPackers768_injOn_witness :
    (⟨id, mlkem768EkPacker, id, mlkem768CtPacker, id⟩ : CombinerPackers (Vector UInt8 33)
      (MLKEM.EncapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding) (Vector UInt8 33)
      (MLKEM.Ciphertext MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding) (Vector UInt8 32)).InjOn
      mlkem768WellFormedEk mlkem768WellFormedCt :=
  ⟨Function.injective_id, mlkem768EkPacker_injOn, Function.injective_id,
    mlkem768CtPacker_injOn, Function.injective_id⟩

/-- The hybrid collapse theorem over secp256k1 with the ERC-8441 byte combiner as `combine`. The
packers' injectivity on size-correct values is a prerequisite for a separate tuple-oracle routing
argument (`CombinerPackers.InjOn`, `combineInput_injective`); the bound holds for any packers. -/
theorem secp256k1_concrete_hybrid768_anonAdvantage_le_anoCca {K : Type}
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)
    (f : Secp256k1Point → K)
    (pk : CombinerPackers Secp256k1Point
      (MLKEM.EncapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding) Secp256k1Point
      (MLKEM.Ciphertext MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding) K)
    (ds : ByteArray)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret :
      MLKEM.DecapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding →
        MLKEM.EncapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding)
    (adv : StealthScheme.UnlinkAdv
      (Secp256k1Point × MLKEM.EncapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding)
      (Secp256k1Point × MLKEM.Ciphertext MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding)) :
    hybrid768AnonAdvantage (secp256k1KEM hp hord hn f) viewingPublicOfSecret
      encapsulationPublicOfSecret (concreteCombine pk ds) adv ≤
      KEM.ANO_CCA_Advantage mlkem768KEM ProbCompRuntime.probComp
        ((KEM.unlinkToANO (KEM.redAdv₂ (secp256k1KEM hp hord hn f) adv)).toANO_CCA
          (K := MLKEM.SharedSecret)) :=
  secp256k1_hybrid768_anonAdvantage_le_anoCca hp hord hn f viewingPublicOfSecret
    encapsulationPublicOfSecret (concreteCombine pk ds) adv

end PqStealth.Erc8441
