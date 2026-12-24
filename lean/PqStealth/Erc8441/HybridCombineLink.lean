import PqStealth.Erc8441.AddressBlinding
import PqStealth.Erc8441.HybridCombineInj
import PqStealth.Erc8441.Secp256k1KEM
import PqStealth.Hybrid.HybridKEM.Parallel
import PqStealth.Hybrid.HybridKEM.SumBound
import PqStealth.Hybrid.HybridMLKEM
import PqStealth.KEM.KEMAnonymity.Oracle
import PqStealth.KEM.KEMAnonymity.StealthScheme
import PqStealth.MLKEM.MLKEM
import PqStealth.MLKEM.SPRTwoHop.Assumptions
import PqStealth.MLKEM.SPRTwoHop.Decomposition
import PqStealth.Scheme.Scheme3

/-!
# The byte-level combiner as an instance of the abstract `combine`

The hybrid theorems take `combine : ViewingPub → EncapsulationKey → EphemeralPub → Ciphertext →
EcdhSecret → MLKEM.SharedSecret → MLKEM.SharedSecret` as an abstract function, and model it as a random
oracle on its six inputs (`combinerSpec`). ERC-8441 instead hashes a byte string:
`hybridCombine ds ssEc ssPq epk ct viewingPkEc ek = SHA3-256 (ds ‖ …)`.

This module connects the abstract and byte-level views. `concreteCombine` composes `hybridCombine`
with fixed-width packers, and `combineInput_injective` recovers the six inputs when the packers
are injective on their size-correct domains (`CombinerPackers.InjOn`). Active ML-KEM-1024 and
legacy ML-KEM-768 witnesses are provided; neither establishes injectivity on unrestricted oracle
queries.

The legacy 768 ANO-CCA specialization is independent of packer injectivity. The active 1024
results specialize scheme 3 to the secp256k1 KEM and byte combiner, then use the conditional 1024
hybrid bound; they do not require `InjOn`, and hold for every `combine`: the byte combiner is a
specialization, not a dependency. `secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le`
reduces only the ciphertext-anonymity term and leaves both shared-secret-hiding terms and
`auxKeyIndependence` unreduced. The conditional corollary
`secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding` replaces `auxKeyIndependence`
by two `blindingAdvantage` terms, so four summands stay unreduced: two `sharedSecretHiding` and
two `blindingAdvantage`. No term uses secp256k1 or ECDH hardness: the ECDH ciphertext `r·G` is
independent of the recipient, so ciphertext anonymity rests on ML-KEM alone. The `_inhabited`
theorems show each bound's hypotheses are jointly satisfiable at the `secp256k1KEM` instance,
given the SEC 2 facts. The ECDH shared-secret map, key reconstruction functions, SEC 2 facts,
fixed-width packers, view tag and blinding hash remain explicit inputs. No theorem proves a
byte-to-game equivalence.

The concrete SHA3-256 function is deterministic. Witnesses here use fixed-width byte vectors for
points and ECDH values; compressed-point packers are in `Scheme3Secp256k1Concrete`. Neither the
membership of all queries in the size-correct domain nor a byte-to-tuple game equivalence is proved.

## Main definitions

* `PqStealth.Erc8441.CombinerPackers.InjOn`: the packers are injective where the protocol needs
  them
* `PqStealth.Erc8441.vecToByteArray`: a fixed-width byte vector as a `ByteArray`
* `PqStealth.Erc8441.concreteCombine`: the ERC-8441 combiner at the type of the abstract `combine`
* `PqStealth.Erc8441.combineInput`: the byte string `hybridCombine` hashes, for the six abstract
  inputs
* `PqStealth.Erc8441.mlkem1024EkPacker`: pack an ML-KEM-1024 key as `t̂ ‖ ρ`
* `PqStealth.Erc8441.mlkem1024CtPacker`: pack an ML-KEM-1024 ciphertext as `u ‖ v`

## Main statements

* `PqStealth.Erc8441.encapsInternal_mlkem1024_mem`: honest 1024 internal encapsulation produces a
  size-correct combiner ciphertext
* `PqStealth.Erc8441.secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding`:
  conditional active 1024 scheme-3 bound for the ERC-8441 address shape, given honest spending keys
* `PqStealth.Erc8441.combinerPackers_injOn_witness`: legacy ML-KEM-768 packers on 768 widths are
  injective on their size-correct domain
* `PqStealth.Erc8441.combinerPackers1024_injOn_witness`: the active ML-KEM-1024 fixed-width packers
  are injective on size-correct keys and ciphertexts
* `PqStealth.Erc8441.keygenInternal_mlkem1024_mem`: honest 1024 internal key generation produces a
  size-correct combiner key
* `PqStealth.Erc8441.secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le`: conditional passive
  scheme-3 unlinkability for the active ML-KEM-1024 parallel hybrid
* `PqStealth.Erc8441.secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_inhabited`: the
  hypotheses of `secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le` are jointly satisfiable,
  given the SEC 2 facts
* `PqStealth.Erc8441.concreteCombine_eq`: `concreteCombine` is SHA3-256 of the byte preimage
  `combineInput`

## References

* [SEC2]: the secp256k1 parameters `p` and `n`; the SEC 2 facts are hypotheses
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

/-- The fixed-width encodings use 33-byte compressed points, caller-supplied ML-KEM key and
ciphertext widths, and a 32-byte ECDH x-coordinate. -/
structure CombinerPackers (ViewingPub EncKey EphemeralPub KemCt EcdhSecret : Type)
    (keyBytes ctBytes : Nat) where
  /-- The recipient's compressed viewing key. -/
  viewing : ViewingPub → Vector UInt8 33
  /-- The ML-KEM encapsulation key. -/
  encKey : EncKey → Vector UInt8 keyBytes
  /-- The ephemeral compressed public key. -/
  ephemeral : EphemeralPub → Vector UInt8 33
  /-- The ML-KEM ciphertext. -/
  kemCt : KemCt → Vector UInt8 ctBytes
  /-- The ECDH shared secret, the x-coordinate alone. -/
  ecdhSecret : EcdhSecret → Vector UInt8 32

/-- The packers are injective where the protocol needs them. -/
def CombinerPackers.InjOn {V E P C S : Type} {keyBytes ctBytes : Nat}
    (pk : CombinerPackers V E P C S keyBytes ctBytes)
    (wfE : Set E) (wfC : Set C) : Prop :=
  Function.Injective pk.viewing ∧ Set.InjOn pk.encKey wfE ∧
    Function.Injective pk.ephemeral ∧ Set.InjOn pk.kemCt wfC ∧ Function.Injective pk.ecdhSecret

variable {V E P C S : Type} {keyBytes ctBytes : Nat}

/-- The byte string `hybridCombine` hashes, for the six abstract inputs. -/
def combineInput (pk : CombinerPackers V E P C S keyBytes ctBytes) (ds : ByteArray)
    (v : V) (e : E) (p : P) (c : C) (s : S) (q : MLKEM.SharedSecret) : ByteArray :=
  ds ++ vecToByteArray (pk.ecdhSecret s) ++ vecToByteArray q ++ vecToByteArray (pk.ephemeral p) ++
    vecToByteArray (pk.kemCt c) ++ vecToByteArray (pk.viewing v) ++ vecToByteArray (pk.encKey e)

/-- The ERC-8441 combiner at the type of the abstract `combine`. -/
def concreteCombine (pk : CombinerPackers V E P C S keyBytes ctBytes) (ds : ByteArray)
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
theorem concreteCombine_eq (pk : CombinerPackers V E P C S keyBytes ctBytes) (ds : ByteArray)
    (v : V) (e : E) (p : P) (c : C) (s : S) (q : MLKEM.SharedSecret) :
    (concreteCombine pk ds v e p c s q).toArray =
      (PqStealth.Crypto.Keccak.sha3_256 (combineInput pk ds v e p c s q)).data := rfl

/-- The preimage determines the six inputs on the domain where the packers are injective. -/
theorem combineInput_injective {pk : CombinerPackers V E P C S keyBytes ctBytes}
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

/-- The legacy ML-KEM-768 packers on 768 widths remain injective on their size-correct domain. -/
theorem combinerPackers_injOn_witness :
    (⟨id, mlkem768EkPacker, id, mlkem768CtPacker, id⟩ : CombinerPackers (Vector UInt8 33)
      (MLKEM.EncapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding) (Vector UInt8 33)
      (MLKEM.Ciphertext MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding) (Vector UInt8 32)
      1184 1088).InjOn mlkem768WellFormedEk mlkem768WellFormedCt :=
  ⟨Function.injective_id, mlkem768EkPacker_injOn, Function.injective_id,
    mlkem768CtPacker_injOn, Function.injective_id⟩

/-- Size-correct ML-KEM-1024 encapsulation keys have 1536-byte `t̂`. -/
def mlkem1024WellFormedEk :
    Set (MLKEM.EncapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding) :=
  {e | e.tHatEncoded.size = 1536}

/-- Size-correct ML-KEM-1024 ciphertexts have `u` of 1408 bytes and `v` of 160. -/
def mlkem1024WellFormedCt :
    Set (MLKEM.Ciphertext MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding) :=
  {c | c.uEncoded.size = 1408 ∧ c.vEncoded.size = 160}
/-- Pack an ML-KEM-1024 key as `t̂ ‖ ρ`. -/
def mlkem1024EkPacker
    (e : MLKEM.EncapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding) :
    Vector UInt8 1568 :=
  Vector.ofFn fun i => ((e.tHatEncoded : ByteArray).data ++ e.rho.toArray).getD i.val 0

/-- Pack an ML-KEM-1024 ciphertext as `u ‖ v`. -/
def mlkem1024CtPacker
    (c : MLKEM.Ciphertext MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding) :
    Vector UInt8 1568 :=
  Vector.ofFn fun i => ((c.uEncoded : ByteArray).data ++ (c.vEncoded : ByteArray).data).getD i.val 0

/-- The ML-KEM-1024 key packer is injective on its size-correct domain. -/
theorem mlkem1024EkPacker_injOn : Set.InjOn mlkem1024EkPacker mlkem1024WellFormedEk := by
  rintro ⟨t, r⟩ he ⟨t', r'⟩ he' h
  obtain ⟨ht, hr⟩ := appendPack_inj he he' r.size_toArray r'.size_toArray (fun i hi => by
    have hget := congrArg (fun v : Vector UInt8 1568 => v[i]'(by omega)) h
    simpa only [mlkem1024EkPacker, Vector.getElem_ofFn] using hget)
  have ht' : t = t' := ByteArray.ext ht
  have hr' : r = r' := Vector.toArray_inj.mp hr
  subst ht' hr'
  rfl

/-- The ML-KEM-1024 ciphertext packer is injective on its size-correct domain. -/
theorem mlkem1024CtPacker_injOn : Set.InjOn mlkem1024CtPacker mlkem1024WellFormedCt := by
  rintro ⟨u, v⟩ hc ⟨u', v'⟩ hc' h
  obtain ⟨hu_eq, hv_eq⟩ := appendPack_inj hc.1 hc'.1 hc.2 hc'.2 (fun i hi => by
    have hget := congrArg (fun w : Vector UInt8 1568 => w[i]'(by omega)) h
    simpa only [mlkem1024CtPacker, Vector.getElem_ofFn] using hget)
  have hu_eq' : u = u' := ByteArray.ext hu_eq
  have hv_eq' : v = v' := ByteArray.ext hv_eq
  subst hu_eq' hv_eq'
  rfl

/-- The active ML-KEM-1024 fixed-width packers are injective on size-correct keys/ciphertexts. -/
theorem combinerPackers1024_injOn_witness :
    (⟨id, mlkem1024EkPacker, id, mlkem1024CtPacker, id⟩ : CombinerPackers
      (Vector UInt8 33)
      (MLKEM.EncapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
      (Vector UInt8 33)
      (MLKEM.Ciphertext MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
      (Vector UInt8 32) 1568 1568).InjOn mlkem1024WellFormedEk mlkem1024WellFormedCt :=
  ⟨Function.injective_id, mlkem1024EkPacker_injOn, Function.injective_id,
    mlkem1024CtPacker_injOn, Function.injective_id⟩


/-- Honest 1024 K-PKE key generation produces a size-correct combiner key. -/
theorem keygenFromSeed_mlkem1024_mem (d : MLKEM.Seed32) :
    (MLKEM.KPKE.keygenFromSeed MLKEM.Concrete.concreteNTTRingOps
      MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives d).1 ∈
      mlkem1024WellFormedEk := by
  change _ = 1536
  exact (PqStealth.size_keygenFromSeed_mlkem1024 d).1

/-- Honest 1024 K-PKE encryption produces a size-correct combiner ciphertext. -/
theorem encrypt_mlkem1024_mem (ek : MLKEM.EncapsulationKey MLKEM.mlkem1024
    MLKEM.Concrete.mlkem1024Encoding) (msg : MLKEM.Message) (coins : MLKEM.Coins) :
    MLKEM.KPKE.encrypt MLKEM.Concrete.concreteNTTRingOps MLKEM.Concrete.mlkem1024Encoding
      MLKEM.Concrete.mlkem1024Primitives ek msg coins ∈ mlkem1024WellFormedCt := by
  exact ⟨(PqStealth.size_encrypt_mlkem1024 ek msg coins).1,
    (PqStealth.size_encrypt_mlkem1024 ek msg coins).2.1⟩

/-- Honest 1024 internal key generation produces a size-correct combiner key. -/
theorem keygenInternal_mlkem1024_mem (d z : MLKEM.Seed32) :
    (MLKEM.keygenInternal MLKEM.Concrete.concreteNTTRingOps
      MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives d z).1 ∈
      mlkem1024WellFormedEk := by
  simpa only [MLKEM.keygenInternal] using keygenFromSeed_mlkem1024_mem d

/-- Honest 1024 internal encapsulation produces a size-correct combiner ciphertext. -/
theorem encapsInternal_mlkem1024_mem (ek : MLKEM.EncapsulationKey MLKEM.mlkem1024
    MLKEM.Concrete.mlkem1024Encoding) (m : MLKEM.Message) :
    (MLKEM.encapsInternal MLKEM.Concrete.concreteNTTRingOps
      MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives ek m).2 ∈
      mlkem1024WellFormedCt := by
  simpa only [MLKEM.encapsInternal] using
    encrypt_mlkem1024_mem ek m
      (MLKEM.Concrete.mlkem1024Primitives.gEncaps m
        (MLKEM.encapsulationKeyHash MLKEM.Concrete.mlkem1024Encoding
          MLKEM.Concrete.mlkem1024Primitives ek)).2

/-- The hybrid collapse theorem over secp256k1 with the ERC-8441 byte combiner as `combine`. The
packers must be injective on size-correct values for the tuple-oracle reading of `combine` to be
faithful (`CombinerPackers.InjOn`, `combineInput_injective`); the bound itself holds for any packers. -/
theorem secp256k1_concrete_hybrid768_anonAdvantage_le_anoCca {K : Type}
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
    (hn : Nat.Prime Secp256k1.n) (f : Secp256k1Point → K)
    (pk : CombinerPackers Secp256k1Point
      (MLKEM.EncapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding) Secp256k1Point
      (MLKEM.Ciphertext MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding) K 1184 1088)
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

/-- Conditional passive scheme-3 unlinkability for the active ML-KEM-1024
parallel hybrid. The two idealization hypotheses are attached to the
reduction adversary used by the hybrid anonymity theorem; no ANO-CCA or wire
equivalence claim is made. -/
theorem secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le
    {K SpendingPub ViewTag Address : Type}
    [DecidableEq ViewTag] [DecidableEq Address]
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
    (hn : Nat.Prime Secp256k1.n) (f : Secp256k1Point → K)
    (pk : CombinerPackers Secp256k1Point
      (MLKEM.EncapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
      Secp256k1Point (MLKEM.Ciphertext MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
      K 1568 1568)
    (ds : ByteArray)
    (spendingPubGen : ProbComp SpendingPub)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret :
      MLKEM.DecapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding →
        MLKEM.EncapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
    (viewTag : MLKEM.SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → MLKEM.SharedSecret → Address)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress SpendingPub Secp256k1Point
        (MLKEM.EncapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding))
      (Scheme3Announcement Secp256k1Point
        (MLKEM.Ciphertext MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
        ViewTag Address))
    (epsilonPrim epsilonKeyIdeal : ℝ)
    (hPrim : ∀ b, primitiveIdealization MLKEM.Concrete.concreteNTTRingOps
      MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives
      (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
        (scheme3AdvReduce spendingPubGen
          (adv.cipherOf (scheme3Aux viewTag stealthAddress)))) b ≤ epsilonPrim)
    (hKeyIdeal : ∀ b, keyIdealization MLKEM.Concrete.concreteNTTRingOps
      MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives
      (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
        (scheme3AdvReduce spendingPubGen
          (adv.cipherOf (scheme3Aux viewTag stealthAddress))))
      PqStealth.mlkem1024CompressedUniformCiphertext b ≤ epsilonKeyIdeal) :
    (StealthScheme.scheme3
      (scheme3HybridKEM spendingPubGen
        (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
          viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
      viewTag stealthAddress).unlinkAdvantage adv ≤
      sharedSecretHiding
        (scheme3HybridKEM spendingPubGen
          (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
            viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
        (scheme3Aux viewTag stealthAddress) adv true
      + auxKeyIndependence
        (scheme3HybridKEM spendingPubGen
          (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
            viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
        (scheme3Aux viewTag stealthAddress) adv
      + (KEM.mlkem1024SprBound
          (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
            (scheme3AdvReduce spendingPubGen
              (adv.cipherOf (scheme3Aux viewTag stealthAddress))))
          true epsilonPrim epsilonKeyIdeal
        + KEM.mlkem1024SprBound
          (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
            (scheme3AdvReduce spendingPubGen
              (adv.cipherOf (scheme3Aux viewTag stealthAddress))))
          false epsilonPrim epsilonKeyIdeal)
      + sharedSecretHiding
        (scheme3HybridKEM spendingPubGen
          (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
            viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
        (scheme3Aux viewTag stealthAddress) adv false := by
  let ecdhKem := secp256k1KEM hp hord hn f
  let hybrid := KEM.parallel ecdhKem PqStealth.mlkem1024KEM
    viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)
  let lifted := scheme3HybridKEM spendingPubGen hybrid
  let reduced := KEM.redAdv₂ ecdhKem
    (scheme3AdvReduce spendingPubGen (adv.cipherOf (scheme3Aux viewTag stealthAddress)))
  change (StealthScheme.scheme3 lifted viewTag stealthAddress).unlinkAdvantage adv ≤
    sharedSecretHiding lifted (scheme3Aux viewTag stealthAddress) adv true
      + auxKeyIndependence lifted (scheme3Aux viewTag stealthAddress) adv
      + (PqStealth.KEM.mlkem1024SprBound reduced true epsilonPrim epsilonKeyIdeal
        + PqStealth.KEM.mlkem1024SprBound reduced false epsilonPrim epsilonKeyIdeal)
      + sharedSecretHiding lifted (scheme3Aux viewTag stealthAddress) adv false
  refine scheme3_unlinkAdvantage_le_of_anonAdvantage_le lifted viewTag stealthAddress adv
    (PqStealth.KEM.mlkem1024SprBound reduced true epsilonPrim epsilonKeyIdeal
      + PqStealth.KEM.mlkem1024SprBound reduced false epsilonPrim epsilonKeyIdeal) ?_
  rw [scheme3HybridKEM_anonAdvantage_reduce]
  exact PqStealth.KEM.anonAdvantage_parallel_mlkem1024_le_mlwe ecdhKem
    viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)
    (secp256k1KEM_freeRider hp hord hn f)
    (scheme3AdvReduce spendingPubGen (adv.cipherOf (scheme3Aux viewTag stealthAddress)))
    epsilonPrim epsilonKeyIdeal hPrim hKeyIdeal

/-- The hypotheses of `secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le` are jointly
satisfiable at the `secp256k1KEM` instance with the honest generator `spendingPubOfScalar`, given
the SEC 2 facts `hp`, `hord`, `hn`: each idealization residual is bounded by its maximum over the
two branches. This does not say the residuals are small. -/
theorem secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_inhabited
    {K ViewTag Address : Type}
    [DecidableEq ViewTag] [DecidableEq Address]
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
    (hn : Nat.Prime Secp256k1.n) (f : Secp256k1Point → K)
    (pk : CombinerPackers Secp256k1Point
      (MLKEM.EncapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
      Secp256k1Point (MLKEM.Ciphertext MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
      K 1568 1568)
    (ds : ByteArray)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret :
      MLKEM.DecapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding →
        MLKEM.EncapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
    (viewTag : MLKEM.SharedSecret → ViewTag)
    (stealthAddress : Secp256k1Point → MLKEM.SharedSecret → Address)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress Secp256k1Point Secp256k1Point
        (MLKEM.EncapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding))
      (Scheme3Announcement Secp256k1Point
        (MLKEM.Ciphertext MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
        ViewTag Address)) :
    ∃ epsilonPrim epsilonKeyIdeal : ℝ,
      (∀ b, primitiveIdealization MLKEM.Concrete.concreteNTTRingOps
        MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives
        (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
          (scheme3AdvReduce (spendingPubOfScalar hp hord hn)
            (adv.cipherOf (scheme3Aux viewTag stealthAddress)))) b ≤ epsilonPrim) ∧
      (∀ b, keyIdealization MLKEM.Concrete.concreteNTTRingOps
        MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives
        (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
          (scheme3AdvReduce (spendingPubOfScalar hp hord hn)
            (adv.cipherOf (scheme3Aux viewTag stealthAddress))))
        PqStealth.mlkem1024CompressedUniformCiphertext b ≤ epsilonKeyIdeal) ∧
      (StealthScheme.scheme3
        (scheme3HybridKEM (spendingPubOfScalar hp hord hn)
          (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
            viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
        viewTag stealthAddress).unlinkAdvantage adv ≤
        sharedSecretHiding
          (scheme3HybridKEM (spendingPubOfScalar hp hord hn)
            (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
              viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
          (scheme3Aux viewTag stealthAddress) adv true
        + auxKeyIndependence
          (scheme3HybridKEM (spendingPubOfScalar hp hord hn)
            (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
              viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
          (scheme3Aux viewTag stealthAddress) adv
        + (KEM.mlkem1024SprBound
            (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
              (scheme3AdvReduce (spendingPubOfScalar hp hord hn)
                (adv.cipherOf (scheme3Aux viewTag stealthAddress))))
            true epsilonPrim epsilonKeyIdeal
          + KEM.mlkem1024SprBound
            (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
              (scheme3AdvReduce (spendingPubOfScalar hp hord hn)
                (adv.cipherOf (scheme3Aux viewTag stealthAddress))))
            false epsilonPrim epsilonKeyIdeal)
        + sharedSecretHiding
          (scheme3HybridKEM (spendingPubOfScalar hp hord hn)
            (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
              viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
          (scheme3Aux viewTag stealthAddress) adv false := by
  let reduced := KEM.redAdv₂ (secp256k1KEM hp hord hn f)
    (scheme3AdvReduce (spendingPubOfScalar hp hord hn)
      (adv.cipherOf (scheme3Aux viewTag stealthAddress)))
  have hPrim : ∀ b, primitiveIdealization MLKEM.Concrete.concreteNTTRingOps
      MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives reduced b ≤
      max (primitiveIdealization MLKEM.Concrete.concreteNTTRingOps
          MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives reduced false)
        (primitiveIdealization MLKEM.Concrete.concreteNTTRingOps
          MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives reduced true) := by
    intro b
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hKeyIdeal : ∀ b, keyIdealization MLKEM.Concrete.concreteNTTRingOps
      MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives reduced
      PqStealth.mlkem1024CompressedUniformCiphertext b ≤
      max (keyIdealization MLKEM.Concrete.concreteNTTRingOps
          MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives reduced
          PqStealth.mlkem1024CompressedUniformCiphertext false)
        (keyIdealization MLKEM.Concrete.concreteNTTRingOps
          MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives reduced
          PqStealth.mlkem1024CompressedUniformCiphertext true) := by
    intro b
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact ⟨_, _, hPrim, hKeyIdeal,
    secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le hp hord hn f pk ds
      (spendingPubOfScalar hp hord hn) viewingPublicOfSecret encapsulationPublicOfSecret viewTag
      stealthAddress adv _ _ hPrim hKeyIdeal⟩

/-- Conditional active 1024 scheme-3 bound with the secp256k1 address of the ERC-8441 shape
`addrOf (P + h(k) · G)` and honest spending keys. The `auxKeyIndependence` term is replaced by
the two adversary-dependent `blindingAdvantage` terms of `AddressBlinding`; given `hspend`, the
translation step needs no further assumption. Four summands stay unreduced: both
`sharedSecretHiding` terms and both `blindingAdvantage` terms. The ML-KEM idealization
hypotheses `hPrim` and `hKeyIdeal` also remain. No term depends on secp256k1 or ECDH hardness: the
ECDH ciphertext `r·G` is independent of the recipient, so ciphertext anonymity rests on ML-KEM
alone. `viewTag`, `h`, `addrOf`, `f`, `ds` and the packers `pk` are arbitrary parameters, not the
ERC's SHA-256 view-tag and offset derivations or keccak address. `h` is total here; `OffsetRetry`
adds the ERC's partial offset as a retrying announcement. No numeric bound on any residual term is
given. This is a conditional bound, not a closure of the unlinkability gap. -/
theorem secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding
    {K Address ViewTag : Type}
    [DecidableEq ViewTag] [DecidableEq Address]
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
    (hn : Nat.Prime Secp256k1.n) (f : Secp256k1Point → K)
    (pk : CombinerPackers Secp256k1Point
      (MLKEM.EncapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
      Secp256k1Point (MLKEM.Ciphertext MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
      K 1568 1568)
    (ds : ByteArray)
    (spendingPubGen : ProbComp Secp256k1Point)
    (hspend : HonestSpendingKeys hp hord spendingPubGen)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret :
      MLKEM.DecapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding →
        MLKEM.EncapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
    (viewTag : MLKEM.SharedSecret → ViewTag)
    (addrOf : Secp256k1Point → Address) (h : MLKEM.SharedSecret → ZMod Secp256k1.n)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress Secp256k1Point Secp256k1Point
        (MLKEM.EncapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding))
      (Scheme3Announcement Secp256k1Point
        (MLKEM.Ciphertext MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
        ViewTag Address))
    (epsilonPrim epsilonKeyIdeal : ℝ)
    (hPrim : ∀ b, primitiveIdealization MLKEM.Concrete.concreteNTTRingOps
      MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives
      (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
        (scheme3AdvReduce spendingPubGen
          (adv.cipherOf (scheme3Aux viewTag
            (secp256k1StealthAddress hp hord addrOf h))))) b ≤ epsilonPrim)
    (hKeyIdeal : ∀ b, keyIdealization MLKEM.Concrete.concreteNTTRingOps
      MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives
      (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
        (scheme3AdvReduce spendingPubGen
          (adv.cipherOf (scheme3Aux viewTag
            (secp256k1StealthAddress hp hord addrOf h)))))
      PqStealth.mlkem1024CompressedUniformCiphertext b ≤ epsilonKeyIdeal) :
    (StealthScheme.scheme3
      (scheme3HybridKEM spendingPubGen
        (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
          viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
      viewTag (secp256k1StealthAddress hp hord addrOf h)).unlinkAdvantage adv ≤
      sharedSecretHiding
        (scheme3HybridKEM spendingPubGen
          (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
            viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
        (scheme3Aux viewTag (secp256k1StealthAddress hp hord addrOf h)) adv true
      + (blindingAdvantage
          (scheme3HybridKEM spendingPubGen
            (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
              viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
          (secp256k1BlindedAux hp hord addrOf) viewTag h adv true
        + blindingAdvantage
          (scheme3HybridKEM spendingPubGen
            (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
              viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
          (secp256k1BlindedAux hp hord addrOf) viewTag h adv false)
      + (KEM.mlkem1024SprBound
          (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
            (scheme3AdvReduce spendingPubGen
              (adv.cipherOf (scheme3Aux viewTag
                (secp256k1StealthAddress hp hord addrOf h)))))
          true epsilonPrim epsilonKeyIdeal
        + KEM.mlkem1024SprBound
          (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
            (scheme3AdvReduce spendingPubGen
              (adv.cipherOf (scheme3Aux viewTag
                (secp256k1StealthAddress hp hord addrOf h)))))
          false epsilonPrim epsilonKeyIdeal)
      + sharedSecretHiding
        (scheme3HybridKEM spendingPubGen
          (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
            viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
        (scheme3Aux viewTag (secp256k1StealthAddress hp hord addrOf h)) adv false := by
  have hcap := secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le hp hord hn f pk ds
    spendingPubGen viewingPublicOfSecret encapsulationPublicOfSecret viewTag
    (secp256k1StealthAddress hp hord addrOf h) adv epsilonPrim epsilonKeyIdeal hPrim hKeyIdeal
  have haux := secp256k1_scheme3_auxKeyIndependence_le hp hord addrOf h viewTag spendingPubGen
    hspend (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
      viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)) adv
  linarith

/-- The hypotheses of `secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding` are
jointly satisfiable at the `secp256k1KEM` instance, given the SEC 2 facts `hp`, `hord`, `hn`: the
honest generator `spendingPubOfScalar` satisfies `hspend`, and each idealization residual is
bounded by its maximum over the two branches. This does not say the residuals are small. -/
theorem secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding_inhabited
    {K Address ViewTag : Type}
    [DecidableEq ViewTag] [DecidableEq Address]
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
    (hn : Nat.Prime Secp256k1.n) (f : Secp256k1Point → K)
    (pk : CombinerPackers Secp256k1Point
      (MLKEM.EncapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
      Secp256k1Point (MLKEM.Ciphertext MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
      K 1568 1568)
    (ds : ByteArray)
    (viewingPublicOfSecret : ZMod Secp256k1.n → Secp256k1Point)
    (encapsulationPublicOfSecret :
      MLKEM.DecapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding →
        MLKEM.EncapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
    (viewTag : MLKEM.SharedSecret → ViewTag)
    (addrOf : Secp256k1Point → Address) (h : MLKEM.SharedSecret → ZMod Secp256k1.n)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress Secp256k1Point Secp256k1Point
        (MLKEM.EncapsulationKey MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding))
      (Scheme3Announcement Secp256k1Point
        (MLKEM.Ciphertext MLKEM.mlkem1024 MLKEM.Concrete.mlkem1024Encoding)
        ViewTag Address)) :
    ∃ epsilonPrim epsilonKeyIdeal : ℝ,
      HonestSpendingKeys hp hord (spendingPubOfScalar hp hord hn) ∧
      (∀ b, primitiveIdealization MLKEM.Concrete.concreteNTTRingOps
        MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives
        (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
          (scheme3AdvReduce (spendingPubOfScalar hp hord hn)
            (adv.cipherOf (scheme3Aux viewTag
              (secp256k1StealthAddress hp hord addrOf h))))) b ≤ epsilonPrim) ∧
      (∀ b, keyIdealization MLKEM.Concrete.concreteNTTRingOps
        MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives
        (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
          (scheme3AdvReduce (spendingPubOfScalar hp hord hn)
            (adv.cipherOf (scheme3Aux viewTag
              (secp256k1StealthAddress hp hord addrOf h)))))
        PqStealth.mlkem1024CompressedUniformCiphertext b ≤ epsilonKeyIdeal) ∧
      (StealthScheme.scheme3
        (scheme3HybridKEM (spendingPubOfScalar hp hord hn)
          (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
            viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
        viewTag (secp256k1StealthAddress hp hord addrOf h)).unlinkAdvantage adv ≤
        sharedSecretHiding
          (scheme3HybridKEM (spendingPubOfScalar hp hord hn)
            (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
              viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
          (scheme3Aux viewTag (secp256k1StealthAddress hp hord addrOf h)) adv true
        + (blindingAdvantage
            (scheme3HybridKEM (spendingPubOfScalar hp hord hn)
              (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
                viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
            (secp256k1BlindedAux hp hord addrOf) viewTag h adv true
          + blindingAdvantage
            (scheme3HybridKEM (spendingPubOfScalar hp hord hn)
              (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
                viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
            (secp256k1BlindedAux hp hord addrOf) viewTag h adv false)
        + (KEM.mlkem1024SprBound
            (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
              (scheme3AdvReduce (spendingPubOfScalar hp hord hn)
                (adv.cipherOf (scheme3Aux viewTag
                  (secp256k1StealthAddress hp hord addrOf h)))))
            true epsilonPrim epsilonKeyIdeal
          + KEM.mlkem1024SprBound
            (KEM.redAdv₂ (secp256k1KEM hp hord hn f)
              (scheme3AdvReduce (spendingPubOfScalar hp hord hn)
                (adv.cipherOf (scheme3Aux viewTag
                  (secp256k1StealthAddress hp hord addrOf h)))))
            false epsilonPrim epsilonKeyIdeal)
        + sharedSecretHiding
          (scheme3HybridKEM (spendingPubOfScalar hp hord hn)
            (KEM.parallel (secp256k1KEM hp hord hn f) PqStealth.mlkem1024KEM
              viewingPublicOfSecret encapsulationPublicOfSecret (concreteCombine pk ds)))
          (scheme3Aux viewTag (secp256k1StealthAddress hp hord addrOf h)) adv false := by
  let reduced := KEM.redAdv₂ (secp256k1KEM hp hord hn f)
    (scheme3AdvReduce (spendingPubOfScalar hp hord hn)
      (adv.cipherOf (scheme3Aux viewTag (secp256k1StealthAddress hp hord addrOf h))))
  have hspend := honestSpendingKeys_spendingPubOfScalar hp hord hn
  have hPrim : ∀ b, primitiveIdealization MLKEM.Concrete.concreteNTTRingOps
      MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives reduced b ≤
      max (primitiveIdealization MLKEM.Concrete.concreteNTTRingOps
          MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives reduced false)
        (primitiveIdealization MLKEM.Concrete.concreteNTTRingOps
          MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives reduced true) := by
    intro b
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hKeyIdeal : ∀ b, keyIdealization MLKEM.Concrete.concreteNTTRingOps
      MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives reduced
      PqStealth.mlkem1024CompressedUniformCiphertext b ≤
      max (keyIdealization MLKEM.Concrete.concreteNTTRingOps
          MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives reduced
          PqStealth.mlkem1024CompressedUniformCiphertext false)
        (keyIdealization MLKEM.Concrete.concreteNTTRingOps
          MLKEM.Concrete.mlkem1024Encoding MLKEM.Concrete.mlkem1024Primitives reduced
          PqStealth.mlkem1024CompressedUniformCiphertext true) := by
    intro b
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact ⟨_, _, hspend, hPrim, hKeyIdeal,
    secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding hp hord hn f pk ds
      (spendingPubOfScalar hp hord hn) hspend viewingPublicOfSecret encapsulationPublicOfSecret
      viewTag addrOf h adv _ _ hPrim hKeyIdeal⟩


end PqStealth.Erc8441
