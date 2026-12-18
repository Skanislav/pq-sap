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
packers are injective on size-correct values (`CombinerPackers.InjOn`). So distinct tuples have
distinct preimages, which is the fact the identification of a random oracle on bytes with one on the
six-tuple needs.

The hybrid theorem restated at the end does not use that fact: `hybrid768_anonAdvantage_le_anoCca`
holds for every `combine`, so `secp256k1_concrete_hybrid768_anonAdvantage_le_anoCca` is that
theorem specialised, not a bound that depends on the combiner.

Taken as given: SHA3-256 as a random oracle. Injectivity is required only on size-correct ML-KEM
values; `combinerPackers_injOn_witness` shows the hypothesis is satisfiable there. Not proved here:
that honest keys and ciphertexts are size-correct, the compressed-point encoding, and the game-level
step that replaces a random oracle on bytes by one on tuples.
-/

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

/-- The fixed-width encodings of the combiner's inputs, at the ERC-8441 widths: compressed points
33 B, the ML-KEM-768 key 1184 B and ciphertext 1088 B, the ECDH x-coordinate 32 B. -/
structure CombinerPackers (ViewingPub EncKey EphemeralPub KemCt EcdhSecret : Type) where
  /-- The recipient's compressed viewing key. -/
  viewing : ViewingPub → Vector UInt8 33
  /-- The ML-KEM-768 encapsulation key. -/
  encKey : EncKey → Vector UInt8 1184
  /-- The ephemeral compressed public key. -/
  ephemeral : EphemeralPub → Vector UInt8 33
  /-- The ML-KEM-768 ciphertext. -/
  kemCt : KemCt → Vector UInt8 1088
  /-- The ECDH shared secret, the x-coordinate alone. -/
  ecdhSecret : EcdhSecret → Vector UInt8 32

/-- The packers are injective where the protocol needs them: everywhere for the point and ECDH
packers, on `wfE`/`wfC` for the ML-KEM key and ciphertext packers. -/
def CombinerPackers.InjOn {V E P C S : Type} (pk : CombinerPackers V E P C S)
    (wfE : Set E) (wfC : Set C) : Prop :=
  Function.Injective pk.viewing ∧ Set.InjOn pk.encKey wfE ∧
    Function.Injective pk.ephemeral ∧ Set.InjOn pk.kemCt wfC ∧ Function.Injective pk.ecdhSecret

variable {V E P C S : Type}

/-- The byte string `hybridCombine` hashes, for the six abstract inputs. -/
def combineInput (pk : CombinerPackers V E P C S) (ds : ByteArray)
    (v : V) (e : E) (p : P) (c : C) (s : S) (q : MLKEM.SharedSecret) : ByteArray :=
  ds ++ vecToByteArray (pk.ecdhSecret s) ++ vecToByteArray q ++ vecToByteArray (pk.ephemeral p) ++
    vecToByteArray (pk.kemCt c) ++ vecToByteArray (pk.viewing v) ++ vecToByteArray (pk.encKey e)

/-- The ERC-8441 combiner at the type of the abstract `combine`. -/
def concreteCombine (pk : CombinerPackers V E P C S) (ds : ByteArray)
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
theorem concreteCombine_eq (pk : CombinerPackers V E P C S) (ds : ByteArray)
    (v : V) (e : E) (p : P) (c : C) (s : S) (q : MLKEM.SharedSecret) :
    (concreteCombine pk ds v e p c s q).toArray =
      (PqStealth.Crypto.Keccak.sha3_256 (combineInput pk ds v e p c s q)).data := rfl

/-- **The preimage determines the six inputs** when the packers are injective, so a random oracle
on the bytes is a random oracle on the tuple. -/
theorem combineInput_injective {pk : CombinerPackers V E P C S} {wfE : Set E} {wfC : Set C}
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

/-- The packers, as a `CombinerPackers` on the ERC-8441 widths, are injective on size-correct ML-KEM
values; the point and ECDH packers are the identity on their fixed-width types. -/
theorem combinerPackers_injOn_witness :
    (⟨id, mlkem768EkPacker, id, mlkem768CtPacker, id⟩ : CombinerPackers (Vector UInt8 33)
      (MLKEM.EncapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding) (Vector UInt8 33)
      (MLKEM.Ciphertext MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding) (Vector UInt8 32)).InjOn
      mlkem768WellFormedEk mlkem768WellFormedCt :=
  ⟨Function.injective_id, mlkem768EkPacker_injOn, Function.injective_id,
    mlkem768CtPacker_injOn, Function.injective_id⟩

/-- The hybrid collapse theorem over secp256k1 with the ERC-8441 byte combiner as `combine`. The
packers must be injective on size-correct values for the tuple-oracle reading of `combine` to be
faithful (`CombinerPackers.InjOn`, `combineInput_injective`); the bound itself holds for any packers. -/
theorem secp256k1_concrete_hybrid768_anonAdvantage_le_anoCca {K : Type}
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp) (f : Secp256k1Point → K)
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
    hybrid768AnonAdvantage (secp256k1KEM hp hord f) viewingPublicOfSecret
      encapsulationPublicOfSecret (concreteCombine pk ds) adv ≤
      KEM.ANO_CCA_Advantage mlkem768KEM ProbCompRuntime.probComp
        ((KEM.unlinkToANO (KEM.redAdv₂ (secp256k1KEM hp hord f) adv)).toANO_CCA
          (K := MLKEM.SharedSecret)) :=
  secp256k1_hybrid768_anonAdvantage_le_anoCca hp hord f viewingPublicOfSecret
    encapsulationPublicOfSecret (concreteCombine pk ds) adv

end PqStealth.Erc8441
