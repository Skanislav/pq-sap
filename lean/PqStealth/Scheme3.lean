import PqStealth.HybridKEM
import PqStealth.HybridRO
import PqStealth.DeltaCompleteness

/-!
# ERC-8441 scheme 3 announcement model

This module gives the scheme-3 wire-level objects a typed Lean model and lifts
the parallel ECDH/ML-KEM construction from `HybridKEM`. The component KEMs,
their public-key reconstruction functions, and the specified domain-separated
combiner are parameters. It proves that component correctness transfers through
the hybrid KEM and into scanning, and that scheme 3 is an instance of the
existing full-announcement unlinkability theorem.

The byte encoding of `epk || ct` is intentionally outside this model. Its
fixed-width parsing and point/key validation are syntax obligations of the ERC;
here `Scheme3Ciphertext` is the corresponding typed value.
-/

open OracleComp OracleSpec ENNReal

namespace PqStealth

/-! ## Typed scheme-3 values -/

/-- ERC-8441's registered meta-address, before byte serialization:
`spending_pk || viewing_pk_ec || ek`. -/
structure Scheme3MetaAddress (SpendingPub ViewingPub EncapsulationKey : Type) where
  /-- The recipient's ordinary secp256k1 spending public key. -/
  spendingPub : SpendingPub
  /-- The recipient's secp256k1 ECDH viewing public key. -/
  viewingPub : ViewingPub
  /-- The recipient's checked ML-KEM encapsulation key. -/
  encapsulationKey : EncapsulationKey

/-- The scanner-delegable private state: the ECDH viewing secret and ML-KEM
tracking/decapsulation state. The master spending secret is deliberately absent. -/
structure Scheme3TrackingKey (ViewingSecret DecapsulationKey : Type) where
  /-- The private scalar corresponding to `Scheme3MetaAddress.viewingPub`. -/
  viewingSecret : ViewingSecret
  /-- The ML-KEM decapsulation/tracking key material. -/
  decapsulationKey : DecapsulationKey

/-- The typed counterpart of ERC-8441's `ephemeralPubKey = epk || ct` field. -/
structure Scheme3Ciphertext (EphemeralPub KemCiphertext : Type) where
  /-- The sender's fresh SEC1-encoded ephemeral public key. -/
  ephemeralPub : EphemeralPub
  /-- The ML-KEM ciphertext addressed to the recipient's encapsulation key. -/
  kemCiphertext : KemCiphertext

/-- A typed ERC-8441 announcement:
`(epk, ct, view_tag(ss), stealth_address(ss))`. -/
abbrev Scheme3Announcement (EphemeralPub KemCiphertext ViewTag Address : Type) :=
  Scheme3Ciphertext EphemeralPub KemCiphertext × (ViewTag × Address)

/-- The ERC-5564 `ephemeralPubKey` field before fixed-width concatenation. -/
def Scheme3Announcement.ephemeralPubKey {EphemeralPub KemCiphertext ViewTag Address : Type}
    (announcement : Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address) :
    Scheme3Ciphertext EphemeralPub KemCiphertext :=
  announcement.1

/-- The one-byte view tag field. Its byte width is a serialization invariant. -/
def Scheme3Announcement.viewTag {EphemeralPub KemCiphertext ViewTag Address : Type}
    (announcement : Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address) : ViewTag :=
  announcement.2.1

/-- The announced stealth address. -/
def Scheme3Announcement.stealthAddress {EphemeralPub KemCiphertext ViewTag Address : Type}
    (announcement : Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address) : Address :=
  announcement.2.2

/-! ## Construction from an abstract hybrid KEM -/

/-- Scheme 3's public auxiliary data. The hybrid KEM is responsible for deriving
`hybridSecret` from `ECDH(esk, viewing_pk_ec)`, ML-KEM encapsulation, the domain
separator, and all six bound inputs. The address derivation receives the
recipient's spending public key, as in ERC-8441 §2.4. -/
def scheme3Aux {SpendingPub ViewingPub EncapsulationKey HybridSecret ViewTag Address : Type}
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address) :
    HybridSecret → Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey → ViewTag × Address :=
  fun sharedSecret metaAddress =>
    (viewTag sharedSecret, stealthAddress metaAddress.spendingPub sharedSecret)

/-- Lift a hybrid KEM on `(viewing_pk_ec, ek)` into the registered scheme-3
meta-address by generating the independent spending public key. The spending
secret stays outside the scanning KEM, as it does in ERC-8441. -/
def scheme3HybridKEM
    {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub KemCiphertext
      HybridSecret : Type}
    (spendingPubGen : ProbComp SpendingPub)
    (hybridKem : KEM (ViewingPub × EncapsulationKey) (ViewingSecret × DecapsulationKey)
      (EphemeralPub × KemCiphertext) HybridSecret) :
    KEM
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3TrackingKey ViewingSecret DecapsulationKey)
      (Scheme3Ciphertext EphemeralPub KemCiphertext)
      HybridSecret where
  keygen := do
    let spendingPub ← spendingPubGen
    let keys ← hybridKem.keygen
    pure ({ spendingPub, viewingPub := keys.1.1, encapsulationKey := keys.1.2 },
      { viewingSecret := keys.2.1, decapsulationKey := keys.2.2 })
  encaps := fun metaAddress => do
    let ck ← hybridKem.encaps (metaAddress.viewingPub, metaAddress.encapsulationKey)
    pure ({ ephemeralPub := ck.1.1, kemCiphertext := ck.1.2 }, ck.2)
  decaps := fun trackingKey ciphertext =>
    hybridKem.decaps (trackingKey.viewingSecret, trackingKey.decapsulationKey)
      (ciphertext.ephemeralPub, ciphertext.kemCiphertext)

/-- Support-level correctness transfers from a hybrid KEM on the viewing and
ML-KEM components to its scheme-3 meta-address adapter. -/
theorem scheme3HybridKEM_correctOnSupport
    {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub KemCiphertext
      HybridSecret : Type}
    (spendingPubGen : ProbComp SpendingPub)
    (hybridKem : KEM (ViewingPub × EncapsulationKey) (ViewingSecret × DecapsulationKey)
      (EphemeralPub × KemCiphertext) HybridSecret)
    (hcorrect : hybridKem.CorrectOnSupport) :
    (scheme3HybridKEM spendingPubGen hybridKem).CorrectOnSupport := by
  intro metaAddress trackingKey hkey ciphertext sharedSecret hciphertext secretOpt hdecaps
  rw [scheme3HybridKEM, support_bind] at hkey
  simp only [Set.mem_iUnion] at hkey
  obtain ⟨spendingPub, hspendingPub, hkey⟩ := hkey
  rw [support_bind] at hkey
  simp only [Set.mem_iUnion] at hkey
  obtain ⟨keys, hkeys, hkey⟩ := hkey
  simp only [support_pure, Set.mem_singleton_iff] at hkey
  have hmeta : metaAddress =
      { spendingPub, viewingPub := keys.1.1, encapsulationKey := keys.1.2 } :=
    congrArg Prod.fst hkey
  have htracking : trackingKey =
      { viewingSecret := keys.2.1, decapsulationKey := keys.2.2 } :=
    congrArg Prod.snd hkey
  subst metaAddress
  subst trackingKey
  rw [scheme3HybridKEM, support_bind] at hciphertext
  simp only [Set.mem_iUnion] at hciphertext
  obtain ⟨ck, hck, hciphertext⟩ := hciphertext
  simp only [support_pure, Set.mem_singleton_iff] at hciphertext
  have hcipher : ciphertext =
      { ephemeralPub := ck.1.1, kemCiphertext := ck.1.2 } :=
    congrArg Prod.fst hciphertext
  have hsecret : sharedSecret = ck.2 := congrArg Prod.snd hciphertext
  subst ciphertext
  have hOpt : secretOpt = some ck.2 :=
    hcorrect keys.1 keys.2 hkeys ck.1 ck.2 hck secretOpt hdecaps
  simpa only [hsecret] using hOpt

/-- Perfect correctness transfers through `scheme3HybridKEM`. -/
theorem scheme3HybridKEM_perfectlyCorrect
    {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub KemCiphertext
      HybridSecret : Type}
    [DecidableEq HybridSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (hybridKem : KEM (ViewingPub × EncapsulationKey) (ViewingSecret × DecapsulationKey)
      (EphemeralPub × KemCiphertext) HybridSecret)
    (hcorrect : hybridKem.PerfectlyCorrect ProbCompRuntime.probComp) :
    (scheme3HybridKEM spendingPubGen hybridKem).PerfectlyCorrect ProbCompRuntime.probComp :=
  KEM.perfectlyCorrect_of_correctOnSupport _ <|
    scheme3HybridKEM_correctOnSupport spendingPubGen hybridKem
      (KEM.correctOnSupport_of_perfectlyCorrect hybridKem hcorrect)

/-- δ-correctness transfers through `scheme3HybridKEM`: the spending-key draw does not reach the
verdict, so the failure probability is the hybrid KEM's. -/
theorem scheme3HybridKEM_deltaCorrect
    {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub KemCiphertext
      HybridSecret : Type}
    [DecidableEq HybridSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (hybridKem : KEM (ViewingPub × EncapsulationKey) (ViewingSecret × DecapsulationKey)
      (EphemeralPub × KemCiphertext) HybridSecret)
    {δ : ℝ≥0∞} (hcorrect : hybridKem.DeltaCorrect δ) :
    (scheme3HybridKEM spendingPubGen hybridKem).DeltaCorrect δ := by
  have hCE : (scheme3HybridKEM spendingPubGen hybridKem).correctnessExperiment =
      (spendingPubGen >>= fun _ => hybridKem.correctnessExperiment) := by
    simp only [KEMScheme.correctnessExperiment, scheme3HybridKEM, bind_assoc, pure_bind]
  have hdead : Pr{let x ← (spendingPubGen >>= fun _ => hybridKem.correctnessExperiment)}[x = false]
      = Pr{let x ← hybridKem.correctnessExperiment}[x = false] := by
    rw [prEvent_eq_evalDist_singleton, prEvent_eq_evalDist_singleton,
      OracleComp.evalDist_bind_const]
  unfold KEM.DeltaCorrect at hcorrect ⊢
  rw [hCE, hdead]
  exact hcorrect

/-- The concrete scheme-3 hybrid KEM shape: an ECDH component supplies `epk`
and `ss_ec`; an ML-KEM component supplies `ct` and `ss_pq`; `combine` is the
draft's fixed domain-separated combiner over both public keys, both ciphertexts,
and both component secrets. -/
def scheme3HybridKEMOfComponents
    {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret : Type}
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewingPublicOfSecret : ViewingSecret → ViewingPub)
    (encapsulationPublicOfSecret : DecapsulationKey → EncapsulationKey)
    (combine : ViewingPub → EncapsulationKey → EphemeralPub → KemCiphertext →
      EcdhSecret → KemSecret → HybridSecret) :
    KEM
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3TrackingKey ViewingSecret DecapsulationKey)
      (Scheme3Ciphertext EphemeralPub KemCiphertext)
      HybridSecret :=
  scheme3HybridKEM spendingPubGen
    (KEM.parallel ecdhKem mlkem viewingPublicOfSecret encapsulationPublicOfSecret combine)

/-- Correctness of the ECDH and ML-KEM components propagates through the
bound-input combiner and into the scheme-3 scanner KEM. -/
theorem scheme3HybridKEMOfComponents_perfectlyCorrect
    {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret : Type}
    [DecidableEq EcdhSecret] [DecidableEq KemSecret] [DecidableEq HybridSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewingPublicOfSecret : ViewingSecret → ViewingPub)
    (encapsulationPublicOfSecret : DecapsulationKey → EncapsulationKey)
    (combine : ViewingPub → EncapsulationKey → EphemeralPub → KemCiphertext →
      EcdhSecret → KemSecret → HybridSecret)
    (hviewing : ecdhKem.PublicKeyBound viewingPublicOfSecret)
    (hencapsulation : mlkem.PublicKeyBound encapsulationPublicOfSecret)
    (hecdh : ecdhKem.PerfectlyCorrect ProbCompRuntime.probComp)
    (hmlkem : mlkem.PerfectlyCorrect ProbCompRuntime.probComp) :
    (scheme3HybridKEMOfComponents spendingPubGen ecdhKem mlkem viewingPublicOfSecret
      encapsulationPublicOfSecret combine).PerfectlyCorrect ProbCompRuntime.probComp :=
  scheme3HybridKEM_perfectlyCorrect spendingPubGen _ <|
    KEM.parallel_perfectlyCorrect ecdhKem mlkem viewingPublicOfSecret
      encapsulationPublicOfSecret combine hviewing hencapsulation hecdh hmlkem

/-- δ-correctness of the scheme-3 hybrid KEM built from its components, with the ECDH and
ML-KEM legs' failure rates added. -/
theorem scheme3HybridKEMOfComponents_deltaCorrect
    {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret : Type}
    [DecidableEq EcdhSecret] [DecidableEq KemSecret] [DecidableEq HybridSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewingPublicOfSecret : ViewingSecret → ViewingPub)
    (encapsulationPublicOfSecret : DecapsulationKey → EncapsulationKey)
    (combine : ViewingPub → EncapsulationKey → EphemeralPub → KemCiphertext →
      EcdhSecret → KemSecret → HybridSecret)
    (hviewing : ecdhKem.PublicKeyBound viewingPublicOfSecret)
    (hencapsulation : mlkem.PublicKeyBound encapsulationPublicOfSecret)
    {δ₁ δ₂ : ℝ≥0∞} (hecdh : ecdhKem.DeltaCorrect δ₁) (hmlkem : mlkem.DeltaCorrect δ₂) :
    (scheme3HybridKEMOfComponents spendingPubGen ecdhKem mlkem viewingPublicOfSecret
      encapsulationPublicOfSecret combine).DeltaCorrect (δ₁ + δ₂) :=
  scheme3HybridKEM_deltaCorrect spendingPubGen _ <|
    KEM.parallel_deltaCorrect ecdhKem mlkem viewingPublicOfSecret
      encapsulationPublicOfSecret combine hviewing hencapsulation hecdh hmlkem

/-- The scheme-3 hybrid KEM whose combiner is the random-oracle hybrid with its oracle
answered by the fixed function `h` (`KEM.parallelROWith`). It is the object the
random-oracle security statements are about; `scheme3HybridKEMROWith_eq` shows it is the
`KEM.parallel` hybrid with combiner `fun a b c d e f => h (a, b, c, d, e, f)`. -/
noncomputable def scheme3HybridKEMROWith
    {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret : Type}
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewingPublicOfSecret : ViewingSecret → ViewingPub)
    (encapsulationPublicOfSecret : DecapsulationKey → EncapsulationKey)
    (h : ViewingPub × EncapsulationKey × EphemeralPub × KemCiphertext × EcdhSecret × KemSecret →
      HybridSecret) :
    KEM
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3TrackingKey ViewingSecret DecapsulationKey)
      (Scheme3Ciphertext EphemeralPub KemCiphertext)
      HybridSecret :=
  scheme3HybridKEM spendingPubGen
    (KEM.parallelROWith ecdhKem mlkem viewingPublicOfSecret encapsulationPublicOfSecret h)

/-- Fixing the oracle turns the random-oracle scheme-3 hybrid into the pure one. -/
theorem scheme3HybridKEMROWith_eq
    {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret : Type}
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewingPublicOfSecret : ViewingSecret → ViewingPub)
    (encapsulationPublicOfSecret : DecapsulationKey → EncapsulationKey)
    (h : ViewingPub × EncapsulationKey × EphemeralPub × KemCiphertext × EcdhSecret × KemSecret →
      HybridSecret) :
    scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem viewingPublicOfSecret
        encapsulationPublicOfSecret h =
      scheme3HybridKEMOfComponents spendingPubGen ecdhKem mlkem viewingPublicOfSecret
        encapsulationPublicOfSecret fun a b c d e f => h (a, b, c, d, e, f) := by
  unfold scheme3HybridKEMROWith scheme3HybridKEMOfComponents
  rw [KEM.parallelROWith_eq_parallel]

/-- The random-oracle scheme-3 hybrid is perfectly correct under every fixed oracle. -/
theorem scheme3HybridKEMROWith_perfectlyCorrect
    {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub KemCiphertext
      EcdhSecret KemSecret HybridSecret : Type}
    [DecidableEq EcdhSecret] [DecidableEq KemSecret] [DecidableEq HybridSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (mlkem : KEM EncapsulationKey DecapsulationKey KemCiphertext KemSecret)
    (viewingPublicOfSecret : ViewingSecret → ViewingPub)
    (encapsulationPublicOfSecret : DecapsulationKey → EncapsulationKey)
    (h : ViewingPub × EncapsulationKey × EphemeralPub × KemCiphertext × EcdhSecret × KemSecret →
      HybridSecret)
    (hviewing : ecdhKem.PublicKeyBound viewingPublicOfSecret)
    (hencapsulation : mlkem.PublicKeyBound encapsulationPublicOfSecret)
    (hecdh : ecdhKem.PerfectlyCorrect ProbCompRuntime.probComp)
    (hmlkem : mlkem.PerfectlyCorrect ProbCompRuntime.probComp) :
    (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem viewingPublicOfSecret
      encapsulationPublicOfSecret h).PerfectlyCorrect ProbCompRuntime.probComp := by
  rw [scheme3HybridKEMROWith_eq]
  exact scheme3HybridKEMOfComponents_perfectlyCorrect spendingPubGen ecdhKem mlkem
    viewingPublicOfSecret encapsulationPublicOfSecret _ hviewing hencapsulation hecdh hmlkem

/-! ## Anonymity through the spending-key wrapper -/

/-- Lift a hybrid-KEM anonymity adversary to scheme-3 meta-addresses by
projecting out the viewing/encapsulation keys and the `(epk, ct)` pair; the
lifted adversary ignores both spending public keys. -/
def scheme3AdvLift {SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext : Type}
    (adv : StealthScheme.UnlinkAdv (ViewingPub × EncapsulationKey) (EphemeralPub × KemCiphertext)) :
    StealthScheme.UnlinkAdv (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3Ciphertext EphemeralPub KemCiphertext) :=
  fun m0 m1 c => adv (m0.viewingPub, m0.encapsulationKey) (m1.viewingPub, m1.encapsulationKey)
    (c.ephemeralPub, c.kemCiphertext)

/-- **The spending-key wrapper is anonymity-neutral for a lifted adversary.**
`scheme3HybridKEM`'s encapsulation ignores the spending public key, so for an
adversary that also ignores it, both `spendingPubGen` draws in the setup are
dead and the scheme-3 game has exactly the hybrid KEM's output measure. -/
theorem scheme3HybridKEM_anonAdvantage_lift
    {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub
      KemCiphertext HybridSecret : Type}
    (spendingPubGen : ProbComp SpendingPub)
    (hybridKem : KEM (ViewingPub × EncapsulationKey) (ViewingSecret × DecapsulationKey)
      (EphemeralPub × KemCiphertext) HybridSecret)
    (adv : StealthScheme.UnlinkAdv (ViewingPub × EncapsulationKey) (EphemeralPub × KemCiphertext)) :
    (scheme3HybridKEM spendingPubGen hybridKem).anonAdvantage (scheme3AdvLift adv)
      = hybridKem.anonAdvantage adv := by
  have hbranch : ∀ (b : Bool)
      (a : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey ×
        Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey),
      (scheme3HybridKEM spendingPubGen hybridKem).anonBranch (scheme3AdvLift adv) b a =
        hybridKem.anonBranch adv b ((a.1.viewingPub, a.1.encapsulationKey),
          (a.2.viewingPub, a.2.encapsulationKey)) := by
    intro b a
    cases b <;> simp only [KEM.anonBranch, scheme3HybridKEM, scheme3AdvLift, ite_true, ite_false, Bool.false_eq_true, bind_assoc, pure_bind]
  have h : 𝒟[(scheme3HybridKEM spendingPubGen hybridKem).AnonExp (scheme3AdvLift adv)] =
      𝒟[hybridKem.AnonExp adv] := by
    simp only [KEM.AnonExp, hbranch]
    simp only [KEM.anonSetup, scheme3HybridKEM, bind_assoc, pure_bind, Prod.mk.eta]
    rw [OracleComp.evalDist_bind_const]
    refine evalDist_bind_congr' hybridKem.keygen
      (f := fun x => spendingPubGen >>= fun _ => hybridKem.keygen >>= fun x₂ =>
        $ᵗ Bool >>= fun b => hybridKem.anonBranch adv b (x.1, x₂.1) >>= fun z => pure (b == z))
      (g := fun x => hybridKem.keygen >>= fun x₂ =>
        $ᵗ Bool >>= fun b => hybridKem.anonBranch adv b (x.1, x₂.1) >>= fun z => pure (b == z))
      fun x => OracleComp.evalDist_bind_const spendingPubGen _
  simp only [KEM.anonAdvantage, PFunctor.FreeM.boolBiasAdvantage, h]

/-- Reduce an arbitrary scheme-3 anonymity adversary to a hybrid-KEM one: the
reduction samples both spending public keys itself with `spendingPubGen` and
rebuilds the meta-addresses and the `(epk, ct)` ciphertext. -/
def scheme3AdvReduce {SpendingPub ViewingPub EncapsulationKey EphemeralPub KemCiphertext : Type}
    (spendingPubGen : ProbComp SpendingPub)
    (adv : StealthScheme.UnlinkAdv (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3Ciphertext EphemeralPub KemCiphertext)) :
    StealthScheme.UnlinkAdv (ViewingPub × EncapsulationKey) (EphemeralPub × KemCiphertext) :=
  fun k0 k1 c => do
    let s0 ← spendingPubGen
    let s1 ← spendingPubGen
    adv { spendingPub := s0, viewingPub := k0.1, encapsulationKey := k0.2 }
      { spendingPub := s1, viewingPub := k1.1, encapsulationKey := k1.2 }
      { ephemeralPub := c.1, kemCiphertext := c.2 }

/-- **The spending-key wrapper is anonymity-neutral for every adversary.**
Unlike `scheme3HybridKEM_anonAdvantage_lift`, the adversary may read both
spending public keys (as `StealthScheme.UnlinkAdv.cipherOf` does through
`scheme3Aux`). Since `spendingPubGen` is independent of the hybrid keys, the
hidden bit, and the challenge encapsulation, the spending-key draws commute to
the end of the game, where `scheme3AdvReduce` performs them; the advantages are
equal. This is what lets any bound on `hybridKem.anonAdvantage` that holds for
all adversaries fill the `hAnon` slot of
`scheme3_unlinkAdvantage_le_of_anonAdvantage_le`. -/
theorem scheme3HybridKEM_anonAdvantage_reduce
    {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub
      KemCiphertext HybridSecret : Type}
    (spendingPubGen : ProbComp SpendingPub)
    (hybridKem : KEM (ViewingPub × EncapsulationKey) (ViewingSecret × DecapsulationKey)
      (EphemeralPub × KemCiphertext) HybridSecret)
    (adv : StealthScheme.UnlinkAdv (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3Ciphertext EphemeralPub KemCiphertext)) :
    (scheme3HybridKEM spendingPubGen hybridKem).anonAdvantage adv
      = hybridKem.anonAdvantage (scheme3AdvReduce spendingPubGen adv) := by
  have hbranch : ∀ (b : Bool)
      (a : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey ×
        Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey),
      (scheme3HybridKEM spendingPubGen hybridKem).anonBranch adv b a =
        hybridKem.encaps (if b then (a.2.viewingPub, a.2.encapsulationKey)
          else (a.1.viewingPub, a.1.encapsulationKey)) >>= fun ck =>
        adv a.1 a.2 { ephemeralPub := ck.1.1, kemCiphertext := ck.1.2 } := by
    intro b a
    cases b <;> simp only [KEM.anonBranch, scheme3HybridKEM, ite_true, ite_false, Bool.false_eq_true, bind_assoc, pure_bind]
  -- The two spending-key draws commute past everything the hybrid game samples.
  have swap : ∀ F : SpendingPub → SpendingPub →
      (ViewingPub × EncapsulationKey) × (ViewingSecret × DecapsulationKey) →
      (ViewingPub × EncapsulationKey) × (ViewingSecret × DecapsulationKey) → Bool →
      (EphemeralPub × KemCiphertext) × HybridSecret → ProbComp Bool,
      𝒟[spendingPubGen >>= fun s0 => hybridKem.keygen >>= fun k0 =>
        spendingPubGen >>= fun s1 => hybridKem.keygen >>= fun k1 =>
        $ᵗ Bool >>= fun b => hybridKem.encaps (if b then k1.1 else k0.1) >>= fun ck =>
        F s0 s1 k0 k1 b ck] =
      𝒟[hybridKem.keygen >>= fun k0 => hybridKem.keygen >>= fun k1 =>
        $ᵗ Bool >>= fun b => hybridKem.encaps (if b then k1.1 else k0.1) >>= fun ck =>
        spendingPubGen >>= fun s0 => spendingPubGen >>= fun s1 =>
        F s0 s1 k0 k1 b ck] := by
    intro F
    calc _ = 𝒟[spendingPubGen >>= fun s0 => spendingPubGen >>= fun s1 =>
            hybridKem.keygen >>= fun k0 => hybridKem.keygen >>= fun k1 =>
            $ᵗ Bool >>= fun b => hybridKem.encaps (if b then k1.1 else k0.1) >>= fun ck =>
            F s0 s1 k0 k1 b ck] := by
          refine evalDist_bind_congr' spendingPubGen
            (f := fun s0 => hybridKem.keygen >>= fun k0 => spendingPubGen >>= fun s1 =>
              hybridKem.keygen >>= fun k1 => $ᵗ Bool >>= fun b =>
              hybridKem.encaps (if b then k1.1 else k0.1) >>= fun ck => F s0 s1 k0 k1 b ck)
            (g := fun s0 => spendingPubGen >>= fun s1 => hybridKem.keygen >>= fun k0 =>
              hybridKem.keygen >>= fun k1 => $ᵗ Bool >>= fun b =>
              hybridKem.encaps (if b then k1.1 else k0.1) >>= fun ck => F s0 s1 k0 k1 b ck)
            fun s0 => evalDist_bind_bind_swap _ _ _
      _ = 𝒟[(spendingPubGen >>= fun s0 => spendingPubGen >>= fun s1 => pure (s0, s1)) >>=
            fun s => (hybridKem.keygen >>= fun k0 => hybridKem.keygen >>= fun k1 =>
              $ᵗ Bool >>= fun b => hybridKem.encaps (if b then k1.1 else k0.1) >>= fun ck =>
              pure (k0, k1, b, ck)) >>= fun q =>
            F s.1 s.2 q.1 q.2.1 q.2.2.1 q.2.2.2] := by
          simp only [bind_assoc, pure_bind]
      _ = 𝒟[(hybridKem.keygen >>= fun k0 => hybridKem.keygen >>= fun k1 =>
              $ᵗ Bool >>= fun b => hybridKem.encaps (if b then k1.1 else k0.1) >>= fun ck =>
              pure (k0, k1, b, ck)) >>=
            fun q => (spendingPubGen >>= fun s0 => spendingPubGen >>= fun s1 =>
              pure (s0, s1)) >>= fun s =>
            F s.1 s.2 q.1 q.2.1 q.2.2.1 q.2.2.2] := evalDist_bind_bind_swap _ _ _
      _ = _ := by
          simp only [bind_assoc, pure_bind]
  have h : 𝒟[(scheme3HybridKEM spendingPubGen hybridKem).AnonExp adv] =
      𝒟[hybridKem.AnonExp (scheme3AdvReduce spendingPubGen adv)] := by
    simp only [KEM.AnonExp, hbranch]
    simp only [KEM.anonSetup, KEM.anonBranch, scheme3HybridKEM, scheme3AdvReduce,
      bind_assoc, pure_bind]
    exact swap fun s0 s1 k0 k1 b ck =>
      adv { spendingPub := s0, viewingPub := k0.1.1, encapsulationKey := k0.1.2 }
          { spendingPub := s1, viewingPub := k1.1.1, encapsulationKey := k1.1.2 }
          { ephemeralPub := ck.1.1, kemCiphertext := ck.1.2 } >>= fun z => pure (b == z)
  simp only [KEM.anonAdvantage, PFunctor.FreeM.boolBiasAdvantage, h]

/-- ERC-8441 scheme 3, parameterized by its hybrid ECDH/ML-KEM KEM. The KEM's
public key is the registered meta-address, its private key is the tracking key,
its ciphertext is the typed `(epk, ct)` pair, and its shared key is the output
of the draft's hybrid combiner. -/
def StealthScheme.scheme3
    {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub KemCiphertext
      HybridSecret ViewTag Address : Type}
    [DecidableEq ViewTag] [DecidableEq Address]
    (hybridKem : KEM
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3TrackingKey ViewingSecret DecapsulationKey)
      (Scheme3Ciphertext EphemeralPub KemCiphertext)
      HybridSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address) :
    StealthScheme
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3TrackingKey ViewingSecret DecapsulationKey ×
        Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address) :=
  StealthScheme.ofKEMFull hybridKem (scheme3Aux viewTag stealthAddress)

/-- Sender-side expansion of `StealthScheme.scheme3.announce`: the hybrid KEM
emits the typed `(epk, ct)` pair and combined secret, then the announcement
contains the view tag and address derived from that same secret. -/
theorem scheme3_announce
    {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub KemCiphertext
      HybridSecret ViewTag Address : Type}
    [DecidableEq ViewTag] [DecidableEq Address]
    (hybridKem : KEM
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3TrackingKey ViewingSecret DecapsulationKey)
      (Scheme3Ciphertext EphemeralPub KemCiphertext)
      HybridSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (metaAddress : Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey) :
    (StealthScheme.scheme3 hybridKem viewTag stealthAddress).announce metaAddress =
      (do
        let ck ← hybridKem.encaps metaAddress
        pure (ck.1, (viewTag ck.2, stealthAddress metaAddress.spendingPub ck.2))) := rfl

/-- Scheme-3 detection is `δ`-complete if the supplied hybrid KEM has decapsulation failure at
most `δ` (`KEM.DeltaCorrect`). This assumes the sender and scanner implement the same hybrid
combiner; it does not prove the combiner's security. -/
theorem scheme3_completeWithin
    {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub KemCiphertext
      HybridSecret ViewTag Address : Type}
    [DecidableEq HybridSecret] [DecidableEq ViewTag] [DecidableEq Address]
    (hybridKem : KEM
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3TrackingKey ViewingSecret DecapsulationKey)
      (Scheme3Ciphertext EphemeralPub KemCiphertext)
      HybridSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    {δ : ℝ≥0∞} (hkem : hybridKem.DeltaCorrect δ) :
    (StealthScheme.scheme3 hybridKem viewTag stealthAddress).CompleteWithin δ :=
  completeWithin_ofKEMFull hybridKem (scheme3Aux viewTag stealthAddress) hkem

/-- Scheme 3 inherits the full-announcement unlinkability decomposition. The
four terms make the dependency boundary explicit: two hybrid-secret hiding
terms, address/tag key-independence, and anonymity of the `(epk, ct)` hybrid
ciphertext. Bounds for the hybrid combiner and the component KEMs are separate
assumptions, not conclusions of this theorem. -/
theorem scheme3_unlinkAdvantage_le
    {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub KemCiphertext
      HybridSecret ViewTag Address : Type}
    [SampleableType HybridSecret] [DecidableEq ViewTag] [DecidableEq Address]
    (hybridKem : KEM
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3TrackingKey ViewingSecret DecapsulationKey)
      (Scheme3Ciphertext EphemeralPub KemCiphertext)
      HybridSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address)) :
    (StealthScheme.scheme3 hybridKem viewTag stealthAddress).unlinkAdvantage adv ≤
      sharedSecretHiding hybridKem (scheme3Aux viewTag stealthAddress) adv true
      + auxKeyIndependence hybridKem (scheme3Aux viewTag stealthAddress) adv
      + hybridKem.anonAdvantage (adv.cipherOf (scheme3Aux viewTag stealthAddress))
      + sharedSecretHiding hybridKem (scheme3Aux viewTag stealthAddress) adv false :=
  unlinkAdvantage_ofKEMFull_le hybridKem (scheme3Aux viewTag stealthAddress) adv

/-- **Scheme-3 unlinkability with the anonymity term discharged by a bound.**
Same four-term decomposition as `scheme3_unlinkAdvantage_le`, but the hybrid
anonymity term is replaced by `epsilonAnon` whenever the hybrid KEM's anonymity
is bounded. `hAnon` is the abstract slot a concrete bound would fill.

**Filling this slot.** For `hybridKem := scheme3HybridKEM spendingPubGen hk`,
`scheme3HybridKEM_anonAdvantage_reduce` rewrites the slot's quantity to
`hk.anonAdvantage (scheme3AdvReduce spendingPubGen _)`, so any bound on `hk`'s
anonymity that holds for all adversaries discharges `hAnon`. For
`hk := scheme3ParallelHybrid768 …` this is done:
`PqStealth.scheme3_unlinkAdvantage_le_of_hybrid768` (in `ANOAssumption`) fills
the slot with the ANO-CCA advantage of a named ML-KEM-768 adversary via
`hybrid768_anonAdvantage_le_anoCca`. That bound carries a `CiphertextFreeRider` premise
for the classical leg. This statement keeps the slot abstract so it stays
combiner-agnostic. -/
theorem scheme3_unlinkAdvantage_le_of_anonAdvantage_le
    {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub KemCiphertext
      HybridSecret ViewTag Address : Type}
    [SampleableType HybridSecret] [DecidableEq ViewTag] [DecidableEq Address]
    (hybridKem : KEM
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3TrackingKey ViewingSecret DecapsulationKey)
      (Scheme3Ciphertext EphemeralPub KemCiphertext)
      HybridSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address))
    (epsilonAnon : ℝ)
    (hAnon : hybridKem.anonAdvantage (adv.cipherOf (scheme3Aux viewTag stealthAddress))
      ≤ epsilonAnon) :
    (StealthScheme.scheme3 hybridKem viewTag stealthAddress).unlinkAdvantage adv ≤
      sharedSecretHiding hybridKem (scheme3Aux viewTag stealthAddress) adv true
      + auxKeyIndependence hybridKem (scheme3Aux viewTag stealthAddress) adv
      + epsilonAnon
      + sharedSecretHiding hybridKem (scheme3Aux viewTag stealthAddress) adv false := by
  calc (StealthScheme.scheme3 hybridKem viewTag stealthAddress).unlinkAdvantage adv
      ≤ sharedSecretHiding hybridKem (scheme3Aux viewTag stealthAddress) adv true
          + auxKeyIndependence hybridKem (scheme3Aux viewTag stealthAddress) adv
          + hybridKem.anonAdvantage (adv.cipherOf (scheme3Aux viewTag stealthAddress))
          + sharedSecretHiding hybridKem (scheme3Aux viewTag stealthAddress) adv false :=
        scheme3_unlinkAdvantage_le hybridKem viewTag stealthAddress adv
    _ ≤ sharedSecretHiding hybridKem (scheme3Aux viewTag stealthAddress) adv true
          + auxKeyIndependence hybridKem (scheme3Aux viewTag stealthAddress) adv
          + epsilonAnon
          + sharedSecretHiding hybridKem (scheme3Aux viewTag stealthAddress) adv false := by
        gcongr


/-- **Scheme-3 unlinkability with the anonymity term decomposed to the two
CCA-context SPR terms.** When the hybrid KEM's anonymity advantage is bounded
by per-branch ciphertext-pseudorandomness terms `sprTrue`/`sprFalse` — the
shape `KEM.ANO_CCA_Advantage_le_of_spr_full` and its concrete instantiation
`mlkem768_ANO_CCA_Advantage_le_sprTerms` provide against a key-independent
simulator — the four-term capstone holds with those terms in the anonymity
slot. This is the tier-1 fold-in: the deployed-adversary (decap-querying) SPR
terms, not the CPA `anonAdvantage`, are what the scheme-3 bound consumes. -/
theorem scheme3_unlinkAdvantage_le_of_sprTerms
    {SpendingPub ViewingPub EncapsulationKey ViewingSecret DecapsulationKey EphemeralPub KemCiphertext
      HybridSecret ViewTag Address : Type}
    [SampleableType HybridSecret] [DecidableEq ViewTag] [DecidableEq Address]
    (hybridKem : KEM
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3TrackingKey ViewingSecret DecapsulationKey)
      (Scheme3Ciphertext EphemeralPub KemCiphertext)
      HybridSecret)
    (viewTag : HybridSecret → ViewTag)
    (stealthAddress : SpendingPub → HybridSecret → Address)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress SpendingPub ViewingPub EncapsulationKey)
      (Scheme3Announcement EphemeralPub KemCiphertext ViewTag Address))
    {sprTrue sprFalse : ℝ}
    (hAnon : hybridKem.anonAdvantage (adv.cipherOf (scheme3Aux viewTag stealthAddress))
      ≤ sprTrue + sprFalse) :
    (StealthScheme.scheme3 hybridKem viewTag stealthAddress).unlinkAdvantage adv ≤
      sharedSecretHiding hybridKem (scheme3Aux viewTag stealthAddress) adv true
      + auxKeyIndependence hybridKem (scheme3Aux viewTag stealthAddress) adv
      + sprTrue
      + sharedSecretHiding hybridKem (scheme3Aux viewTag stealthAddress) adv false
      + sprFalse := by
  have h4 := scheme3_unlinkAdvantage_le hybridKem viewTag stealthAddress adv
  have h5 := scheme3_unlinkAdvantage_le_of_anonAdvantage_le hybridKem viewTag
    stealthAddress adv (sprTrue + sprFalse) hAnon
  linarith

end PqStealth
