import PqStealth.KEMAnonymity
import PqStealth.Scheme3
import PqStealth.Secp256k1KEM

/-!
# Address blinding and `auxKeyIndependence`

`unlinkAdvantage_ofKEMFull_le` leaves one term, `auxKeyIndependence`, that depends on the
whole auxiliary data and not on the shared secret alone: the adversary sees an address built
from one recipient's key and must not tell which. For an address of the ERC-8441 shape
`addr((s + h(k)) · G)` this is a question about the blinding scalar `h(k)`. The model takes
`h` total. The ERC's offset is partial: `Erc8441.offsetScalar` fails when the hash is `0` or
`≥ n`, and reduction mod `n` is forbidden. That rejection step is not modelled here.

This module reduces that term, for any adversary, to one named hybrid step:

* the real blinding sample `(vt k, h k)` for a fresh shared secret `k`, against
* the ideal sample `(vt k, x)` with `x` uniform.

The reduction goes through the intermediate game in which the blinding scalar is uniform. There
the address is `P + x • G` for `P = s • G`, and translation by `s` is a bijection of the
scalars, so the game does not depend on which recipient's spending key is used. That step is
proved and adds no assumption beyond the SEC 2 hypotheses (`hp`, `hord`) that define the scalar
action on points. What remains is `blindingAdvantage`, the adversary-dependent advantage of the
reduction in telling `(vt k, h k)` from `(vt k, uniform)`. It is a computational term about the
hash and the view tag. It cannot be replaced by a statistical distance: with `h` deterministic
on `|K|` secrets and a space of about `|ViewTag| · n` points, the real sample's statistical
distance from the ideal one is near one, so a `2 · SD` bound would be vacuous. No numeric
bound on `blindingAdvantage` is given here.

The generic theorem takes the blinding-invariance hypothesis `hBlind` abstractly. The secp256k1
instance discharges it from the additive form of the address and the honest spending keys
`s • G`.
-/

open OracleComp OracleSpec MeasureTheory

namespace PqStealth

section Generic

variable {PK SK C K Aux V G : Type}

/-- Distributional equality transports through the left argument of `boolDistAdvantage`. -/
theorem boolDistAdvantage_congr_left {p q : ProbComp Bool} (h : p =ᵈ q) (r : ProbComp Bool) :
    p.boolDistAdvantage r = q.boolDistAdvantage r := by
  unfold PFunctor.FreeM.boolDistAdvantage
  rw [h.evalDist_eq]

/-- The public keys a KEM's key generation can output. -/
def pkSupport (kem : KEM PK SK C K) : Set PK :=
  {pk | ∃ sk, (pk, sk) ∈ support kem.keygen}

theorem mem_pkSupport_of_mem_anonSetup (kem : KEM PK SK C K) {a : PK × PK}
    (ha : a ∈ support kem.anonSetup) : a.1 ∈ pkSupport kem ∧ a.2 ∈ pkSupport kem := by
  simp only [KEM.anonSetup, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff] at ha
  obtain ⟨⟨pk0, sk0⟩, h0, ⟨pk1, sk1⟩, h1, rfl⟩ := ha
  exact ⟨⟨sk0, h0⟩, ⟨sk1, h1⟩⟩

variable [SampleableType K] [SampleableType G]

/-- The real blinding sample: the view tag and blinding scalar derived from a fresh shared
secret. -/
def blindSampleReal (vt : K → V) (h : K → G) : ProbComp (V × G) := do
  let k ← ($ᵗ K)
  pure (vt k, h k)

/-- The ideal blinding sample: the same view tag with a uniform blinding scalar. -/
def blindSampleIdeal (vt : K → V) : ProbComp (V × G) := do
  let k ← ($ᵗ K)
  let x ← ($ᵗ G)
  pure (vt k, x)

/-- The `auxKeyIndependence` games with the view tag and blinding scalar exposed as a sample.
The ciphertext is encapsulated to recipient 1; the auxiliary data is built from recipient `b`'s
public key and the sample. -/
def blindGame (kem : KEM PK SK C K) (Φ : PK → V → G → Aux)
    (adv : StealthScheme.UnlinkAdv PK (C × Aux)) (b : Bool)
    (sample : ProbComp (V × G)) : ProbComp Bool := do
  let a ← kem.anonSetup
  let (c, _) ← kem.encaps a.2
  let s ← sample
  adv a.1 a.2 (c, Φ (if b then a.2 else a.1) s.1 s.2)

/-- Distinguishing advantage between the real and the ideal blinding sample, in the game that
builds the auxiliary data from recipient `b`'s key. This is the advantage of the reduction
`blindGame … b`, which consumes the sample and runs `adv`; it depends on `adv`. -/
noncomputable def blindingAdvantage (kem : KEM PK SK C K) (Φ : PK → V → G → Aux)
    (vt : K → V) (h : K → G) (adv : StealthScheme.UnlinkAdv PK (C × Aux)) (b : Bool) : ℝ :=
  (blindGame kem Φ adv b (blindSampleReal vt h)).boolDistAdvantage
    (blindGame kem Φ adv b (blindSampleIdeal vt))

variable (kem : KEM PK SK C K) (Φ : PK → V → G → Aux) (vt : K → V) (h : K → G)
  (adv : StealthScheme.UnlinkAdv PK (C × Aux))

/-- With a uniform blinding scalar the game does not depend on which recipient's key builds the
auxiliary data, given that the blinding hides the key (`hBlind`). -/
theorem blindGame_ideal_evalDistEq
    (hBlind : ∀ pk0 ∈ pkSupport kem, ∀ pk1 ∈ pkSupport kem, ∀ v,
      (Φ pk0 v <$> ($ᵗ G : ProbComp G)) =ᵈ (Φ pk1 v <$> ($ᵗ G : ProbComp G))) :
    blindGame kem Φ adv true (blindSampleIdeal vt) =ᵈ
      blindGame kem Φ adv false (blindSampleIdeal vt) := by
  unfold blindGame
  refine EvalDistEq.bind_congr_of_support _ fun a ha => ?_
  obtain ⟨h1, h2⟩ := mem_pkSupport_of_mem_anonSetup kem ha
  refine EvalDistEq.bind_right _ fun ck => ?_
  obtain ⟨c, _⟩ := ck
  simp only [blindSampleIdeal, bind_assoc, pure_bind, ↓reduceIte, Bool.false_eq_true]
  refine EvalDistEq.bind_right _ fun k => ?_
  have e : ∀ pk, (($ᵗ G : ProbComp G) >>= fun x => adv a.1 a.2 (c, Φ pk (vt k) x)) =
      (Φ pk (vt k) <$> ($ᵗ G : ProbComp G)) >>= fun y => adv a.1 a.2 (c, y) := by
    intro pk
    simp only [bind_map_left]
  rw [e, e]
  exact (hBlind _ h2 _ h1 _).bind_left _

variable [DecidableEq Aux]

omit [SampleableType G] in
/-- `auxKeyIndependence` for an auxiliary-data generator that factors through the view tag and
the blinding scalar is the distinguishing advantage between two real blinding games. -/
theorem auxKeyIndependence_eq_blindGames :
    auxKeyIndependence kem (fun k pk => Φ pk (vt k) (h k)) adv =
      (blindGame kem Φ adv true (blindSampleReal vt h)).boolDistAdvantage
        (blindGame kem Φ adv false (blindSampleReal vt h)) := by
  unfold auxKeyIndependence
  rw [unlinkSetup_ofKEMFull]
  have hA : (kem.anonSetup >>= randAuxBranch kem (fun k pk => Φ pk (vt k) (h k)) adv true) =
      blindGame kem Φ adv true (blindSampleReal vt h) := by
    unfold blindGame
    congr 1
    funext a
    simp only [randAuxBranch, blindSampleReal, bind_assoc, pure_bind, ↓reduceIte]
  have hB : (kem.anonSetup >>= kem.anonBranch
      (adv.cipherOf fun k pk => Φ pk (vt k) (h k)) true) =
      blindGame kem Φ adv false (blindSampleReal vt h) := by
    unfold blindGame
    congr 1
    funext a
    simp only [KEM.anonBranch, StealthScheme.UnlinkAdv.cipherOf, blindSampleReal, bind_assoc,
      pure_bind, ↓reduceIte, Bool.false_eq_true]
  rw [hA, hB]

/-- **`auxKeyIndependence` reduced to the blinding hash.** If the blinding hides the key
(`hBlind`), the adversary-dependent term is at most the real-versus-ideal blinding advantages of
the two recipient games, whatever the adversary. -/
theorem auxKeyIndependence_le_blindingAdvantage
    (hBlind : ∀ pk0 ∈ pkSupport kem, ∀ pk1 ∈ pkSupport kem, ∀ v,
      (Φ pk0 v <$> ($ᵗ G : ProbComp G)) =ᵈ (Φ pk1 v <$> ($ᵗ G : ProbComp G))) :
    auxKeyIndependence kem (fun k pk => Φ pk (vt k) (h k)) adv ≤
      blindingAdvantage kem Φ vt h adv true + blindingAdvantage kem Φ vt h adv false := by
  rw [auxKeyIndependence_eq_blindGames]
  have hI := blindGame_ideal_evalDistEq kem Φ vt adv hBlind
  unfold blindingAdvantage
  calc (blindGame kem Φ adv true (blindSampleReal vt h)).boolDistAdvantage
        (blindGame kem Φ adv false (blindSampleReal vt h))
      ≤ (blindGame kem Φ adv true (blindSampleReal vt h)).boolDistAdvantage
          (blindGame kem Φ adv true (blindSampleIdeal vt)) +
        (blindGame kem Φ adv true (blindSampleIdeal vt)).boolDistAdvantage
          (blindGame kem Φ adv false (blindSampleReal vt h)) :=
        ProbComp.boolDistAdvantage_triangle _ _ _
    _ = (blindGame kem Φ adv true (blindSampleReal vt h)).boolDistAdvantage
          (blindGame kem Φ adv true (blindSampleIdeal vt)) +
        (blindGame kem Φ adv false (blindSampleIdeal vt)).boolDistAdvantage
          (blindGame kem Φ adv false (blindSampleReal vt h)) := by
        rw [boolDistAdvantage_congr_left hI]
    _ = _ := by
        rw [ProbComp.boolDistAdvantage_comm (blindGame kem Φ adv false (blindSampleIdeal vt))]

/-- Translating a uniform sample by a fixed group element leaves its image distribution
unchanged. -/
theorem map_add_uniform_evalDistEq {β : Type} [AddGroup G] (ψ : G → β) (s : G) :
    ((fun x => ψ (s + x)) <$> ($ᵗ G : ProbComp G)) =ᵈ (ψ <$> ($ᵗ G : ProbComp G)) := by
  have hb : Function.Bijective (fun x : G => s + x) := (Equiv.addLeft s).bijective
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective hb).map ψ
  simpa only [Functor.map_map, Function.comp_def] using h

end Generic

section Secp256k1

open PqStealth.Erc8441 MLKEM MLKEM.Concrete

/-- A stealth address of the ERC-8441 §2.4 shape: a map `addrOf` applied to the point
`P + h(k) · G`, where `P` is the recipient's spending public key and `h(k)` a total blinding
scalar derived from the shared secret. The ERC's partial offset (`Erc8441.offsetScalar`) is not
modelled. -/
noncomputable def secp256k1StealthAddress (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) {HybridSecret Address : Type}
    (addrOf : Secp256k1Point → Address) (h : HybridSecret → ZMod Secp256k1.n) :
    Secp256k1Point → HybridSecret → Address :=
  letI := pointGroup hp
  letI := scalarModule hp hord
  fun P k => addrOf (P + h k • generator)

/-- The auxiliary data as a function of the view tag and the blinding scalar. -/
noncomputable def secp256k1BlindedAux (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) {ViewingPub EncapsulationKey ViewTag Address : Type}
    (addrOf : Secp256k1Point → Address) :
    Scheme3MetaAddress Secp256k1Point ViewingPub EncapsulationKey → ViewTag →
      ZMod Secp256k1.n → ViewTag × Address :=
  letI := pointGroup hp
  letI := scalarModule hp hord
  fun pk v x => (v, addrOf (pk.spendingPub + x • generator))

/-- Honest spending keys: every public key the generator can output is `s • G` for a scalar. -/
def HonestSpendingKeys (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
    (spendingPubGen : ProbComp Secp256k1Point) : Prop :=
  letI := pointGroup hp
  letI := scalarModule hp hord
  ∀ P ∈ support spendingPubGen, ∃ s : ZMod Secp256k1.n, P = s • generator

/-- The honest generator: a nonzero scalar times `G`. It witnesses `HonestSpendingKeys`. -/
noncomputable def spendingPubOfScalar (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n) : ProbComp Secp256k1Point :=
  letI := pointGroup hp
  letI := scalarModule hp hord
  (fun s => s • generator) <$> nonzeroScalar hn

theorem honestSpendingKeys_spendingPubOfScalar (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n) :
    HonestSpendingKeys hp hord (spendingPubOfScalar hp hord hn) := by
  let _ := pointGroup hp
  let _ := scalarModule hp hord
  intro P hP
  simp only [spendingPubOfScalar, support_map, Set.mem_image] at hP
  obtain ⟨s, _, rfl⟩ := hP
  exact ⟨s, rfl⟩

/-- The scheme-3 auxiliary data for the secp256k1 address factors through the blinding scalar. -/
theorem scheme3Aux_secp256k1StealthAddress (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp) {ViewingPub EncapsulationKey HybridSecret ViewTag Address : Type}
    (addrOf : Secp256k1Point → Address) (h : HybridSecret → ZMod Secp256k1.n)
    (viewTag : HybridSecret → ViewTag) :
    scheme3Aux (ViewingPub := ViewingPub) (EncapsulationKey := EncapsulationKey) viewTag
        (secp256k1StealthAddress hp hord addrOf h) =
      fun k pk => secp256k1BlindedAux hp hord addrOf pk (viewTag k) (h k) := rfl

/-- The blinding hides the spending key: with honest spending keys, the address under a
uniform blinding scalar has the same distribution for every recipient. This is translation
invariance of the uniform scalar. It needs no assumption beyond the SEC 2 hypotheses `hp`
and `hord` that give the scalar action on points; `hn` is not used. -/
theorem secp256k1_blinding_hides_spendingKey (hp : Nat.Prime Secp256k1.p)
    (hord : PointOrderDividesN hp)
    {ViewingPub EncapsulationKey ViewTag Address : Type}
    (addrOf : Secp256k1Point → Address)
    {pk0 pk1 : Scheme3MetaAddress Secp256k1Point ViewingPub EncapsulationKey}
    (h0 : ∃ s : ZMod Secp256k1.n, letI := pointGroup hp; letI := scalarModule hp hord;
      pk0.spendingPub = s • generator)
    (h1 : ∃ s : ZMod Secp256k1.n, letI := pointGroup hp; letI := scalarModule hp hord;
      pk1.spendingPub = s • generator) (v : ViewTag) :
    (secp256k1BlindedAux hp hord addrOf pk0 v <$> ($ᵗ (ZMod Secp256k1.n) : ProbComp _)) =ᵈ
      (secp256k1BlindedAux hp hord addrOf pk1 v <$> ($ᵗ (ZMod Secp256k1.n) : ProbComp _)) := by
  let _ := pointGroup hp
  let _ := scalarModule hp hord
  have key : ∀ pk : Scheme3MetaAddress Secp256k1Point ViewingPub EncapsulationKey,
      (∃ s : ZMod Secp256k1.n, pk.spendingPub = s • generator) →
      (secp256k1BlindedAux hp hord addrOf pk v <$> ($ᵗ (ZMod Secp256k1.n) : ProbComp _)) =ᵈ
        ((fun x : ZMod Secp256k1.n => ((v, addrOf (x • generator)) : ViewTag × Address)) <$>
          ($ᵗ (ZMod Secp256k1.n) : ProbComp _)) := by
    rintro pk ⟨s, hs⟩
    have e : secp256k1BlindedAux hp hord addrOf pk v =
        fun x => (fun y : ZMod Secp256k1.n => ((v, addrOf (y • generator)) : ViewTag × Address))
          (s + x) := by
      funext x
      simp only [secp256k1BlindedAux, hs, add_smul]
    rw [e]
    exact map_add_uniform_evalDistEq
      (fun y : ZMod Secp256k1.n => ((v, addrOf (y • generator)) : ViewTag × Address)) s
  exact (key pk0 h0).trans (key pk1 h1).symm

/-- The spending key of every public key of the scheme-3 lift is a spending key of the
generator. -/
theorem spendingPub_mem_of_mem_pkSupport {ViewingPub EncapsulationKey ViewingSecret DecapsulationKey
      EphemeralPub KemCiphertext HybridSecret : Type}
    (spendingPubGen : ProbComp Secp256k1Point)
    (hybridKem : KEM (ViewingPub × EncapsulationKey) (ViewingSecret × DecapsulationKey)
      (EphemeralPub × KemCiphertext) HybridSecret)
    {pk : Scheme3MetaAddress Secp256k1Point ViewingPub EncapsulationKey}
    (hpk : pk ∈ pkSupport (scheme3HybridKEM spendingPubGen hybridKem)) :
    pk.spendingPub ∈ support spendingPubGen := by
  obtain ⟨sk, hsk⟩ := hpk
  simp only [scheme3HybridKEM, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff, Prod.mk.injEq] at hsk
  obtain ⟨s, hs, keys, _, rfl, _⟩ := hsk
  exact hs

/-- **`auxKeyIndependence` for a scheme-3 address of the ERC-8441 shape.** For honest spending keys and
the address `addrOf (P + h(k) · G)`, the adversary-dependent `auxKeyIndependence` term is at
most the sum, over the two recipient games, of the real-versus-ideal blinding advantages
`blindingAdvantage`. Each is the advantage of the named reduction `blindGame … b` in telling
the sample `(viewTag k, h k)` from `(viewTag k, uniform)`. The address term is gone:
translation invariance of the uniform scalar handles it exactly, given the SEC 2 hypotheses
`hp` and `hord` that define the scalar action. What stays is a computational
indistinguishability term about `h` and `viewTag`. It is not a statistical-distance term: the
real sample has at most `|K|` support points in a space about `|ViewTag| · n` large, so its
statistical distance from the ideal sample is near one. No numeric bound on the advantage is
given. -/
theorem secp256k1_scheme3_auxKeyIndependence_le
    {ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub KemCiphertext
      HybridSecret ViewTag Address : Type}
    [SampleableType HybridSecret]
    [DecidableEq ViewTag] [DecidableEq Address]
    (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp)
    (addrOf : Secp256k1Point → Address) (h : HybridSecret → ZMod Secp256k1.n)
    (viewTag : HybridSecret → ViewTag)
    (spendingPubGen : ProbComp Secp256k1Point)
    (hspend : HonestSpendingKeys hp hord spendingPubGen)
    (hybridKem : KEM (ViewingPub × EncapsulationKey) (ViewingSecret × DecapsulationKey)
      (EphemeralPub × KemCiphertext) HybridSecret)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress Secp256k1Point ViewingPub EncapsulationKey)
      (Scheme3Ciphertext EphemeralPub KemCiphertext × (ViewTag × Address))) :
    auxKeyIndependence (scheme3HybridKEM spendingPubGen hybridKem)
        (scheme3Aux viewTag (secp256k1StealthAddress hp hord addrOf h)) adv ≤
      blindingAdvantage (scheme3HybridKEM spendingPubGen hybridKem)
        (secp256k1BlindedAux hp hord addrOf) viewTag h adv true +
      blindingAdvantage (scheme3HybridKEM spendingPubGen hybridKem)
        (secp256k1BlindedAux hp hord addrOf) viewTag h adv false := by
  rw [scheme3Aux_secp256k1StealthAddress]
  refine auxKeyIndependence_le_blindingAdvantage _ _ viewTag h adv ?_
  intro pk0 hpk0 pk1 hpk1 v
  exact secp256k1_blinding_hides_spendingKey hp hord addrOf
    (hspend _ (spendingPub_mem_of_mem_pkSupport spendingPubGen hybridKem hpk0))
    (hspend _ (spendingPub_mem_of_mem_pkSupport spendingPubGen hybridKem hpk1)) v

end Secp256k1

end PqStealth
