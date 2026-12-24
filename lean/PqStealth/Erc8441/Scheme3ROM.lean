import PqStealth.Erc8441.Scheme3BytesGame
import PqStealth.Erc8441.OffsetDigest
import VCVio.OracleComp.QueryTracking.RandomOracle.HiddenSeed

/-!
# Scheme 3 in the random-oracle model

The standard-model capstone `erc8441_scheme3_mlkem1024_unlinkAdvantage_le` fixes every ERC-8441
byte function and leaves the hash-dependent residuals (`sharedSecretHiding`, `blindingAdvantage`,
`pBad`) unbounded: with a fixed hash and no oracle they are computational terms. This module
states the same scheme with every ERC hash replaced by a lazily sampled random oracle under
VCVio's `OracleSpec.romImpl`, so those residuals become statistical or reduce to ML-KEM.

One oracle interface `romHashSpec` carries the three ERC hashes:

* the combiner (SHA3-256 over `viewing_pk_ec ‖ ek ‖ epk ‖ ct ‖ ss_ec ‖ ss_pq` with the domain
  separator), typed on its six inputs as in `KEM.combinerSpec`;
* the view tag and the offset digest, two domain-separated SHA-256 calls on the shared secret,
  as one oracle with the product range `Fin 256 × Fin (2 ^ 256)`;
* the address map `keccak256` of the stealth point, as an oracle to 20 bytes.

The sender `romAnnounce` encapsulates on both legs, queries the combiner and the tag/offset
oracle, retries while the offset digest is `0` or `≥ n` (`offsetOfDigest`, the range check of
`Erc8441.offsetScalar`), at most `fuel + 1` attempts with the last attempt published at offset `0`
as in `OffsetRetry`, and queries the address oracle at the stealth point. The ERC scanner
`romScan` decapsulates both legs, queries the combiner with the recipient's own public keys,
compares the tag, skips an invalid offset, and compares the address.

The unlinkability game `romUnlinkExp` and the false-positive experiment `romFalsePositiveExp`
draw keys with the honest scheme-3 key generation of `erc8441Hybrid1024` and run the sender, the
adversary or the scanner against one fresh lazily sampled oracle (`(simulateQ romImpl _).run' ∅`).
The oracle model is the random-oracle heuristic for SHA3-256, SHA-256 and keccak256; no
concrete-to-ROM statement is made.

The second part collects generic facts about the lazy random oracle. `Scheme3ROMDetection` uses
the run lemmas (`romRun_liftM_bind`, `romRun_query_bind`, `romRun_query_bind_of_none`). The rest
carries the hops of the `romUnlinkExp` bound in `Scheme3ROMUnlink`: reprogramming one oracle
point (`prEvent_romRun_query_le` and its Boolean form `prEvent_romRun_query_fst_le`, from VCVio's
hidden-seed coupling `SecretEncoding.prEvent_realImpl_le_or`), a pathwise bound on the number of
cached points of a set (`encard_cached_le_of_isQueryBoundP`), and the resulting union bound for a
point drawn independently of the run (`prEvent_romRun_cached_le`).

## Main definitions

* `PqStealth.Erc8441.romScan`: the ROM scanner (ERC-8441 §2.7), which skips an invalid offset.
* `PqStealth.Erc8441.romHashSpec`: the three ERC-8441 hashes as random oracles: combiner, view
  tag with offset digest, address.
* `PqStealth.Erc8441.romAnnounce`: the ROM sender, with at most `fuel + 1` attempts; the last is
  published at offset `0`.
* `PqStealth.Erc8441.romUnlinkExp`: the ROM unlinkability game: two honest recipients, a hidden
  bit, one announcement, the adversary's guess.
* `PqStealth.Erc8441.romUnlinkAdvantage`: the ROM unlinkability advantage: the bias of
  `romUnlinkExp`.
* `PqStealth.Erc8441.offsetOfDigest`: the offset of a 256-bit digest, valid iff the digest is in
  `(0, n)`.
* `PqStealth.Erc8441.romFalsePositiveRate`: the ROM false-positive rate.
-/

open OracleComp OracleSpec MLKEM MLKEM.Concrete MeasureTheory
open scoped ENNReal

namespace PqStealth.Erc8441

/-! ## Types

The ML-KEM-1024 key and ciphertext types `Ek1024`, `Dk1024` and `Ct1024` are those of
`Scheme3Bytes` and `Scheme3BytesGame`. -/

/-- The scheme-3 meta-address at the ERC-8441 types. -/
abbrev RomMetaAddr : Type := Scheme3MetaAddress Secp256k1Point Secp256k1Point Ek1024

/-- The scheme-3 tracking key at the ERC-8441 types. -/
abbrev RomTrackingKey : Type := Scheme3TrackingKey (ZMod Secp256k1.n) Dk1024

/-- The typed `epk ‖ ct` field. -/
abbrev RomCiphertext : Type := Scheme3Ciphertext Secp256k1Point Ct1024

/-- An announcement: `(epk, ct)`, the one-byte view tag, and the 20-byte address. -/
abbrev RomAnnouncement : Type :=
  Scheme3Announcement Secp256k1Point Ct1024 (Fin 256) (Vector UInt8 20)

/-- The six combiner inputs: `viewing_pk_ec`, `ek`, `epk`, `ct`, `ss_ec`, `ss_pq`. -/
abbrev RomCombIn : Type :=
  Secp256k1Point × Ek1024 × Secp256k1Point × Ct1024 × Vector UInt8 32 × SharedSecret

/-- Decidable equality on ML-KEM-1024 encapsulation keys. -/
instance instDecidableEqEk1024 : DecidableEq Ek1024 := inferInstance

/-- Decidable equality on ML-KEM-1024 ciphertexts. -/
instance instDecidableEqCt1024 : DecidableEq Ct1024 := inferInstance

/-- Decidable equality on 32-byte shared secrets. -/
instance instDecidableEqSharedSecret : DecidableEq SharedSecret :=
  inferInstanceAs (DecidableEq (Vector UInt8 32))

/-- Decidable equality on secp256k1 points. -/
instance instDecidableEqSecp256k1Point : DecidableEq Secp256k1Point := inferInstance

/-- Decidable equality on combiner inputs. -/
instance instDecidableEqRomCombIn : DecidableEq RomCombIn :=
  @instDecidableEqProd _ _ instDecidableEqSecp256k1Point
    (@instDecidableEqProd _ _ instDecidableEqEk1024
      (@instDecidableEqProd _ _ instDecidableEqSecp256k1Point
        (@instDecidableEqProd _ _ instDecidableEqCt1024
          (@instDecidableEqProd _ _ (inferInstanceAs (DecidableEq (Vector UInt8 32)))
            instDecidableEqSharedSecret))))

/-- Decidable equality on the oracle index. -/
instance instDecidableEqRomIndex : DecidableEq ((RomCombIn ⊕ SharedSecret) ⊕ Secp256k1Point) :=
  @instDecidableEqSum _ _ (@instDecidableEqSum _ _ instDecidableEqRomCombIn
    instDecidableEqSharedSecret) instDecidableEqSecp256k1Point

/-- The three ERC-8441 hashes as random oracles: the combiner on its six typed inputs, the view
tag and offset digest of a shared secret, and the address of a point. -/
abbrev romHashSpec : OracleSpec ((RomCombIn ⊕ SharedSecret) ⊕ Secp256k1Point) :=
  KEM.combinerSpec Secp256k1Point Ek1024 Secp256k1Point Ct1024 (Vector UInt8 32) SharedSecret
      SharedSecret
    + (SharedSecret →ₒ (Fin 256 × Fin (2 ^ 256))) + (Secp256k1Point →ₒ Vector UInt8 20)

/-- Uniform sampling and the three hash oracles. -/
abbrev RomWorld := unifSpec + romHashSpec

/-- One combiner query. -/
def romCombQ (x : RomCombIn) : OracleComp RomWorld SharedSecret :=
  RomWorld.query (.inr (.inl (.inl x)))

/-- One view-tag/offset-digest query. -/
def romAuxQ (ss : SharedSecret) : OracleComp RomWorld (Fin 256 × Fin (2 ^ 256)) :=
  RomWorld.query (.inr (.inl (.inr ss)))

/-- One address query. -/
def romAddrQ (P : Secp256k1Point) : OracleComp RomWorld (Vector UInt8 20) :=
  RomWorld.query (.inr (.inr P))

/-! ## The offset of a digest -/

/-- The offset of a 256-bit digest: the ERC's range check (`Erc8441.offsetScalar`), valid iff the
digest is in `(0, n)`. -/
def offsetOfDigest (d : Fin (2 ^ 256)) : Option (ZMod Secp256k1.n) :=
  if 0 < d.val ∧ d.val < Secp256k1.n then some (d.val : ZMod Secp256k1.n) else none

/-- The offset of a digest made total by `0`, the value the fuel-truncated sender publishes when
every attempt fails. -/
def offsetOfDigestTotal (d : Fin (2 ^ 256)) : ZMod Secp256k1.n := (offsetOfDigest d).getD 0

theorem offsetOfDigest_eq_none_iff (d : Fin (2 ^ 256)) :
    offsetOfDigest d = none ↔ offsetBad d.val = true := by
  unfold offsetOfDigest offsetBad
  split_ifs with h
  · simp only [h, and_self, decide_true, Bool.not_true, Bool.false_eq_true]
  · simp only [h, decide_false, Bool.not_false]

/-- The offset is the digest itself whenever the digest is below `n`, except at `0`, where both
are `0`. -/
theorem offsetOfDigestTotal_of_lt (d : Fin (2 ^ 256)) (hd : d.val < Secp256k1.n) :
    offsetOfDigestTotal d = (d.val : ZMod Secp256k1.n) := by
  unfold offsetOfDigestTotal offsetOfDigest
  by_cases h0 : 0 < d.val
  · simp only [h0, hd, and_self, ↓reduceIte, Option.getD_some]
  · have h0' : d.val = 0 := by omega
    rw [h0']
    simp only [lt_self_iff_false, false_and, ↓reduceIte, Option.getD_none, Nat.cast_zero]

/-! ## Keys, sender and scanner -/

section Scheme

variable (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)

/-- The honest viewing public key of a scalar, `s • G`. -/
noncomputable def viewingPubOfScalar (s : ZMod Secp256k1.n) : Secp256k1Point :=
  letI := pointGroup hp
  letI := scalarModule hp hord
  s • generator

/-- The scheme-3 hybrid at the ERC byte functions with the honest public-key maps (`s • G` and
the `ek` stored in an ML-KEM decapsulation key). Its key generation is the ROM model's; its
encapsulation's ciphertext is the ROM sender's. -/
noncomputable abbrev romHybrid (spendingPubGen : ProbComp Secp256k1Point) :=
  erc8441Hybrid1024 hp hord hn spendingPubGen (viewingPubOfScalar hp hord)
    DecapsulationKey.ekPKE

/-- The stealth point `P + off • G`. -/
noncomputable def romStealthPoint (P : Secp256k1Point) (off : ZMod Secp256k1.n) :
    Secp256k1Point :=
  letI := pointGroup hp
  letI := scalarModule hp hord
  P + off • generator

/-- The combiner input of an encapsulation to `m`. -/
def romCombInOf (m : RomMetaAddr) (ck₁ : Secp256k1Point × Vector UInt8 32)
    (ck₂ : Ct1024 × SharedSecret) : RomCombIn :=
  (m.viewingPub, m.encapsulationKey, ck₁.1, ck₂.1, ck₁.2, ck₂.2)

/-- One sender attempt: encapsulate on both legs, query the combiner, then the tag/offset
oracle. -/
noncomputable def romAttempt (m : RomMetaAddr) :
    OracleComp RomWorld (RomCiphertext × (Fin 256 × Fin (2 ^ 256))) := do
  let ck₁ ← (liftM ((secp256k1KEM hp hord hn xCoordBytes).encaps m.viewingPub) :
    OracleComp RomWorld _)
  let ck₂ ← (liftM (PqStealth.mlkem1024KEM.encaps m.encapsulationKey) : OracleComp RomWorld _)
  let ss ← romCombQ (romCombInOf m ck₁ ck₂)
  let td ← romAuxQ ss
  pure ({ ephemeralPub := ck₁.1, kemCiphertext := ck₂.1 }, td)

/-- Publish an announcement at offset `off`: query the address oracle at the stealth point. -/
noncomputable def romFinish (m : RomMetaAddr) (c : RomCiphertext) (tag : Fin 256)
    (off : ZMod Secp256k1.n) : OracleComp RomWorld RomAnnouncement := do
  let addr ← romAddrQ (romStealthPoint hp hord m.spendingPub off)
  pure (c, (tag, addr))

/-- **The ROM sender.** At most `fuel + 1` attempts: an attempt with a valid offset digest is
published; while invalid, retry; the last attempt is published at offset `0`. -/
noncomputable def romAnnounce (fuel : Nat) (m : RomMetaAddr) :
    OracleComp RomWorld RomAnnouncement :=
  Nat.rec (motive := fun _ => OracleComp RomWorld RomAnnouncement)
    (romAttempt hp hord hn m >>= fun r =>
      romFinish hp hord m r.1 r.2.1 (offsetOfDigestTotal r.2.2))
    (fun _ rest => romAttempt hp hord hn m >>= fun r =>
      (offsetOfDigest r.2.2).elim rest (romFinish hp hord m r.1 r.2.1))
    fuel

/-- The one-attempt sender publishes at the total offset. -/
theorem romAnnounce_zero (m : RomMetaAddr) :
    romAnnounce hp hord hn 0 m = romAttempt hp hord hn m >>= fun r =>
      romFinish hp hord m r.1 r.2.1 (offsetOfDigestTotal r.2.2) := rfl

/-- The retrying sender publishes a valid first attempt and otherwise retries. -/
theorem romAnnounce_succ (n : Nat) (m : RomMetaAddr) :
    romAnnounce hp hord hn (n + 1) m = romAttempt hp hord hn m >>= fun r =>
      (offsetOfDigest r.2.2).elim (romAnnounce hp hord hn n m) (romFinish hp hord m r.1 r.2.1) :=
  rfl

/-- **The ROM scanner** (ERC-8441 §2.7): decapsulate both legs, query the combiner with the
recipient's own public keys, compare the view tag, skip an invalid offset, compare the address. -/
noncomputable def romScan (sk : RomTrackingKey) (m : RomMetaAddr) (ann : RomAnnouncement) :
    OracleComp RomWorld Bool := do
  let k₁? ← (liftM ((secp256k1KEM hp hord hn xCoordBytes).decaps sk.viewingSecret
    ann.1.ephemeralPub) : OracleComp RomWorld _)
  let k₂? ← (liftM (PqStealth.mlkem1024KEM.decaps sk.decapsulationKey ann.1.kemCiphertext) :
    OracleComp RomWorld _)
  match k₁?, k₂? with
  | some k₁, some k₂ => do
      let ss ← romCombQ (m.viewingPub, m.encapsulationKey, ann.1.ephemeralPub,
        ann.1.kemCiphertext, k₁, k₂)
      let td ← romAuxQ ss
      if td.1 = ann.2.1 then
        match offsetOfDigest td.2 with
        | some off => do
            let addr ← romAddrQ (romStealthPoint hp hord m.spendingPub off)
            pure (decide (addr = ann.2.2))
        | none => pure false
      else pure false
  | _, _ => pure false

/-! ## The games -/

/-- An unlinkability adversary in the random-oracle model: both meta-addresses and the challenge
announcement, with access to uniform sampling and the three hash oracles. -/
abbrev ROMUnlinkAdv : Type :=
  RomMetaAddr → RomMetaAddr → RomAnnouncement → OracleComp RomWorld Bool

variable (spendingPubGen : ProbComp Secp256k1Point)

/-- Two honest recipients' meta-addresses. -/
noncomputable abbrev romUnlinkSetup : ProbComp (RomMetaAddr × RomMetaAddr) :=
  (romHybrid hp hord hn spendingPubGen).anonSetup

/-- Branch `b` of the unlinkability game: announce to recipient `b` and run the adversary,
sender and adversary sharing one fresh random oracle. -/
noncomputable def romUnlinkBranch (fuel : Nat) (adv : ROMUnlinkAdv) (b : Bool)
    (a : RomMetaAddr × RomMetaAddr) : ProbComp Bool :=
  (simulateQ romHashSpec.romImpl
    (romAnnounce hp hord hn fuel (if b then a.2 else a.1) >>= adv a.1 a.2)).run' ∅

/-- **The ROM unlinkability game**: two honest recipients, a hidden bit, the announcement to
the selected recipient, and the adversary's guess. Key generation does not use the hashes; the
sender and the adversary share one fresh lazily sampled oracle. -/
noncomputable def romUnlinkExp (fuel : Nat) (adv : ROMUnlinkAdv) : ProbComp Bool := do
  let a ← romUnlinkSetup hp hord hn spendingPubGen
  let b ← ($ᵗ Bool)
  let z ← romUnlinkBranch hp hord hn fuel adv b a
  pure (b == z)

/-- The ROM unlinkability advantage: the bias of `romUnlinkExp`. -/
noncomputable def romUnlinkAdvantage (fuel : Nat) (adv : ROMUnlinkAdv) : ℝ :=
  (romUnlinkExp hp hord hn spendingPubGen fuel adv).boolBiasAdvantage

theorem romUnlinkAdvantage_eq_branchDistAdvantage (fuel : Nat) (adv : ROMUnlinkAdv) :
    romUnlinkAdvantage hp hord hn spendingPubGen fuel adv =
      (romUnlinkSetup hp hord hn spendingPubGen >>=
          romUnlinkBranch hp hord hn fuel adv true).boolDistAdvantage
        (romUnlinkSetup hp hord hn spendingPubGen >>=
          romUnlinkBranch hp hord hn fuel adv false) :=
  ProbComp.boolBiasAdvantage_bind_uniformBool_branch _ _

/-- **The ROM false-positive experiment**: two honest recipients, an announcement to recipient
`1`, scanned with recipient `0`'s tracking key and meta-address. -/
noncomputable def romFalsePositiveExp (fuel : Nat) : ProbComp Bool := do
  let r0 ← (romHybrid hp hord hn spendingPubGen).keygen
  let r1 ← (romHybrid hp hord hn spendingPubGen).keygen
  (simulateQ romHashSpec.romImpl
    (romAnnounce hp hord hn fuel r1.1 >>= romScan hp hord hn r0.2 r0.1)).run' ∅

/-- The ROM false-positive rate. -/
noncomputable def romFalsePositiveRate (fuel : Nat) : ℝ :=
  (Pr{let x ← romFalsePositiveExp hp hord hn spendingPubGen fuel}[x = true]).toReal

end Scheme

/-! ## Generic facts about the lazy random oracle -/

section Generic

variable {ι : Type} [DecidableEq ι] {pub : OracleSpec ι} [∀ t, SampleableType (pub.Range t)]

/-- A lifted probabilistic prefix is sampled and leaves the cache unchanged. -/
theorem romRun_liftM_bind {α β : Type} (oa : ProbComp α)
    (f : α → OracleComp (unifSpec + pub) β) (s : pub.QueryCache) :
    (simulateQ pub.romImpl (liftM oa >>= f)).run s =
      oa >>= fun x => (simulateQ pub.romImpl (f x)).run s := by
  rw [simulateQ_bind, StateT.run_bind, roSim.run_liftM, bind_map_left]

/-- A hash query is answered by the lazy random oracle. -/
theorem romRun_query_bind {α : Type} (t : ι) (f : pub.Range t → OracleComp (unifSpec + pub) α)
    (s : pub.QueryCache) :
    (simulateQ pub.romImpl (((unifSpec + pub).query (.inr t) : OracleComp (unifSpec + pub) _) >>= f)).run s =
      (pub.randomOracle t).run s >>= fun z => (simulateQ pub.romImpl (f z.1)).run z.2 := by
  rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
  rfl

/-- A hash query at an uncached point draws a fresh uniform answer and caches it. -/
theorem romRun_query_bind_of_none {α : Type} (t : ι)
    (f : pub.Range t → OracleComp (unifSpec + pub) α) {s : pub.QueryCache} (hs : s t = none) :
    (simulateQ pub.romImpl (((unifSpec + pub).query (.inr t) : OracleComp (unifSpec + pub) _) >>= f)).run s =
      ($ᵗ pub.Range t) >>= fun u => (simulateQ pub.romImpl (f u)).run (s.cacheQuery t u) := by
  rw [romRun_query_bind, randomOracle.run_eq]
  simp only [hs, bind_assoc, pure_bind]

/-- The ideal hidden-seed game on a program that makes no derivation query is the random-oracle
game on its public part, with the derivation table untouched. -/
theorem map_run_simulateQ_idealImpl_lift {X R : Type} [DecidableEq X] [SampleableType R]
    {α : Type} (oa : OracleComp (unifSpec + pub) α) (st : SecretEncoding.SplitCache pub X R) :
    Prod.map id Prod.fst <$>
        (simulateQ (SecretEncoding.idealImpl pub X R)
          (simulateQ (pub.withDerivationsLift X R) oa)).run st =
      (simulateQ pub.romImpl oa).run st.1 := by
  rw [← QueryImpl.simulateQ_compose]
  refine OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst ?_ oa st
  rintro (n | t) s
  · simp only [QueryImpl.apply_compose, OracleSpec.withDerivationsLift_apply, simulateQ_spec_query,
      SecretEncoding.idealImpl_apply, StateT.run_mk, Functor.map_map, roSim.run_apply_inl]
    rfl
  · simp only [QueryImpl.apply_compose, OracleSpec.withDerivationsLift_apply, simulateQ_spec_query,
      SecretEncoding.idealImpl_apply, StateT.run_mk, Functor.map_map, romImpl_apply_inr]
    exact (id_map _).trans rfl

/-- The secret encoding that places the single derivation at the fixed point `x`. -/
def pointEncoding (x : ι) : SecretEncoding pub Unit Unit (pub.Range x) where
  enc _ _ := x
  range_eq _ _ := rfl
  injective _ a b _ := Subsingleton.elim a b

omit [DecidableEq ι] [∀ t, SampleableType (pub.Range t)] in
@[simp] theorem pointEncoding_enc (x : ι) (s y : Unit) : (pointEncoding (pub := pub) x).enc s y = x :=
  rfl

/-- **Reprogramming one oracle point.** An event of a run that starts with a hash query at `x` is
at most the same event of the run that answers that first query with an independent uniform
value and leaves `x` unprogrammed, or the event that `x` is cached at the end of that run. -/
theorem prEvent_romRun_query_le {α : Type} (x : ι)
    (p : pub.Range x → OracleComp (unifSpec + pub) α) (P : α → Prop) :
    Pr{let z ← (simulateQ pub.romImpl (((unifSpec + pub).query (.inr x) : OracleComp (unifSpec + pub) _) >>= p)).run ∅}[P z.1] ≤
      Pr{let u ← $ᵗ pub.Range x; let z ← (simulateQ pub.romImpl (p u)).run ∅}[
        P z.1 ∨ (z.2 x).isSome] := by
  have hlift : ∀ {β : Type} (q : OracleComp (unifSpec + pub) β),
      simulateQ ((pointEncoding x).realImpl ())
        (simulateQ (pub.withDerivationsLift Unit (pub.Range x)) q) = simulateQ pub.romImpl q := by
    intro β q
    rw [SecretEncoding.realImpl, QueryImpl.simulateQ_compose,
      ← QueryImpl.simulateQ_compose ((pointEncoding x).deriveImpl ())
        (pub.withDerivationsLift Unit (pub.Range x)) q,
      SecretEncoding.deriveImpl_comp_withDerivationsLift, simulateQ_id']
  have hreal : (simulateQ ((pointEncoding x).realImpl ())
      (((pub.withDerivations Unit (pub.Range x)).query (.inr ()) :
        OracleComp (pub.withDerivations Unit (pub.Range x)) _) >>= fun u =>
        simulateQ (pub.withDerivationsLift Unit (pub.Range x)) (p u))).run ∅ =
      (simulateQ pub.romImpl (((unifSpec + pub).query (.inr x) : OracleComp (unifSpec + pub) _) >>= p)).run ∅ := by
    rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
      SecretEncoding.realImpl_run_derive, bind_map_left, romRun_query_bind]
    refine bind_congr fun z => ?_
    simp only [Prod.map_fst, Prod.map_snd, id_eq, hlift]
    rfl
  have hideal : (simulateQ (SecretEncoding.idealImpl pub Unit (pub.Range x))
      (((pub.withDerivations Unit (pub.Range x)).query (.inr ()) :
        OracleComp (pub.withDerivations Unit (pub.Range x)) _) >>= fun u =>
        simulateQ (pub.withDerivationsLift Unit (pub.Range x)) (p u))).run (∅, ∅) =
      ($ᵗ pub.Range x) >>= fun u =>
        (simulateQ (SecretEncoding.idealImpl pub Unit (pub.Range x))
          (simulateQ (pub.withDerivationsLift Unit (pub.Range x)) (p u))).run
          (∅, (∅ : (Unit →ₒ pub.Range x).QueryCache).cacheQuery () u) := by
    rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
      SecretEncoding.idealImpl_run_derive_none (QueryCache.empty_apply _), bind_map_left]
  have h := (pointEncoding x).prEvent_realImpl_le_or ()
    (((pub.withDerivations Unit (pub.Range x)).query (.inr ()) :
        OracleComp (pub.withDerivations Unit (pub.Range x)) _) >>= fun u =>
      simulateQ (pub.withDerivationsLift Unit (pub.Range x)) (p u)) (fun z => P z.1)
  rw [hreal, hideal] at h
  refine h.trans (le_of_eq ?_)
  rw [map_bind]
  congr 1
  refine bind_congr fun u => ?_
  have hproj := map_run_simulateQ_idealImpl_lift (X := Unit) (R := pub.Range x) (p u)
    (∅, (∅ : (Unit →ₒ pub.Range x).QueryCache).cacheQuery () u)
  rw [← hproj, Functor.map_map]
  congr 1
  funext z
  simp only [Prod.map_fst, Prod.map_snd, id_eq, pointEncoding_enc,
    exists_const]

/-- **Reprogramming one oracle point, Boolean form.** The output of a run that starts with a hash
query at `x` takes each value at most as often as in the run that answers that query with an
independent uniform value, plus the probability that `x` is cached at the end of that run. -/
theorem prEvent_romRun_query_fst_le (x : ι) (p : pub.Range x → OracleComp (unifSpec + pub) Bool)
    (v : Bool) :
    Pr{let z ← Prod.fst <$> (simulateQ pub.romImpl
        (((unifSpec + pub).query (.inr x) : OracleComp (unifSpec + pub) _) >>= p)).run ∅}[z = v] ≤
      Pr{let z ← (($ᵗ pub.Range x) >>= fun u =>
          Prod.fst <$> (simulateQ pub.romImpl (p u)).run ∅)}[z = v] +
      Pr{let z ← (($ᵗ pub.Range x) >>= fun u =>
          (fun w => (w.2 x).isSome) <$> (simulateQ pub.romImpl (p u)).run ∅)}[z = true] := by
  have h := prEvent_romRun_query_le x p (fun z => z = v)
  have h2 := prEvent_or_le (($ᵗ pub.Range x) >>= fun u => (simulateQ pub.romImpl (p u)).run ∅)
    (fun z => z.1 = v) (fun z => (z.2 x).isSome = true)
  simp only [prEvent_norm] at h h2 ⊢
  exact h.trans h2

/-- **Pathwise cache count.** A run of the lazy random oracle from the empty cache caches at most
as many points of `D` as it makes `q`-queries, when every query at a point of `D` is a
`q`-query. -/
theorem encard_cached_le_of_isQueryBoundP {α : Type} (D : Set ι)
    (q : (unifSpec + pub).Domain → Prop) [DecidablePred q] (hqD : ∀ t ∈ D, q (.inr t))
    {oa : OracleComp (unifSpec + pub) α} {n : Nat} (h : IsQueryBoundP oa q n)
    {z : α × pub.QueryCache} (hz : z ∈ support ((simulateQ pub.romImpl oa).run ∅)) :
    (D ∩ {t | (z.2 t).isSome}).encard ≤ n := by
  have hstep : ∀ (t : (unifSpec + pub).Domain) (s : pub.QueryCache),
      ∀ w ∈ support ((pub.romImpl t).run s),
        (D ∩ {t' | (w.2 t').isSome}).encard ≤ (D ∩ {t' | (s t').isSome}).encard +
          if q t then 1 else 0 := by
    rintro (k | t) s w hw
    · rw [roSim.run_apply_inl, support_map] at hw
      obtain ⟨u, _, rfl⟩ := hw
      exact le_self_add
    · rw [romImpl_apply_inr, randomOracle.run_eq] at hw
      rcases hst : s t with _ | v
      · simp only [hst, support_bind, support_pure, Set.mem_iUnion,
          Set.mem_singleton_iff] at hw
        obtain ⟨u, _, rfl⟩ := hw
        have hsub : D ∩ {t' | ((s.cacheQuery t u) t').isSome} ⊆
            (D ∩ {t' | (s t').isSome}) ∪ (D ∩ {t}) := by
          intro t' ⟨ht'D, ht'⟩
          by_cases htt : t' = t
          · subst htt
            exact Or.inr ⟨ht'D, Set.mem_singleton t'⟩
          · left
            rw [Set.mem_ofPred_eq, QueryCache.cacheQuery_of_ne _ _ htt] at ht'
            exact ⟨ht'D, ht'⟩
        have hlast : (D ∩ {t}).encard ≤ if q (.inr t) then 1 else 0 := by
          by_cases htD : t ∈ D
          · simp only [hqD t htD, ↓reduceIte]
            exact (Set.encard_le_encard Set.inter_subset_right).trans
              (Set.encard_singleton t).le
          · rw [Set.inter_singleton_eq_empty.mpr htD, Set.encard_empty]
            exact zero_le
        exact (Set.encard_le_encard hsub).trans
          ((Set.encard_union_le _ _).trans (add_le_add le_rfl hlast))
      · simp only [hst, support_pure, Set.mem_singleton_iff] at hw
        subst hw
        exact le_self_add
  have key := h.resource_le_add_of_mem_support_run_simulateQ
    (fun s : pub.QueryCache => (D ∩ {t | (s t).isSome}).encard) hstep hz
  simpa only [QueryCache.empty_apply, Option.isSome_none, Bool.false_eq_true,
    Set.ofPred_false, Set.inter_empty, Set.encard_empty, zero_add] using key

omit [DecidableEq ι] [∀ t, SampleableType (pub.Range t)] in
/-- A bound on the inner event for every possible outer draw bounds the two-draw event. -/
theorem prEvent_bind_map_le_of_support {α β : Type} (mx : ProbComp α) (my : α → ProbComp β)
    (p : α → β → Prop) {ε : ℝ≥0∞} (h : ∀ a ∈ support mx, Pr{let b ← my a}[p a b] ≤ ε) :
    Pr{let a ← mx; let b ← my a}[p a b] ≤ ε := by
  have key := prEvent_bind_le_of_forall_le_of_support mx (fun a => (fun b => p a b) <$> my a)
    (fun y => y) (ε := ε) fun a ha => by simpa only [id_map'] using h a ha
  simpa only [id_map'] using key

/-- **Union bound for an independently drawn point.** If a run makes at most `n` `q`-queries,
every query at a point of `D` is a `q`-query, and `f s` lies in `D` and hits each fixed point with
probability at most `ε` over `s ← ms`, then `f s` is cached at the end of the run with probability
at most `n * ε`. -/
theorem prEvent_romRun_cached_le {α S : Type} (D : Set ι)
    (q : (unifSpec + pub).Domain → Prop) [DecidablePred q] (hqD : ∀ t ∈ D, q (.inr t))
    (oa : OracleComp (unifSpec + pub) α) {n : Nat} (h : IsQueryBoundP oa q n)
    (ms : ProbComp S) (f : S → ι) (hfD : ∀ s, f s ∈ D) {ε : ℝ≥0∞}
    (hε : ∀ t, Pr{let s ← ms}[f s = t] ≤ ε) :
    Pr{let s ← ms; let z ← (simulateQ pub.romImpl oa).run ∅}[(z.2 (f s)).isSome] ≤ n * ε := by
  rw [prEvent_bind_map_swap]
  refine prEvent_bind_map_le_of_support _ _ _ fun z hz => ?_
  have hcount := encard_cached_le_of_isQueryBoundP D q hqD h hz
  calc Pr{let s ← ms}[(z.2 (f s)).isSome]
      ≤ Pr{let s ← ms}[∃ t ∈ D ∩ {t | (z.2 t).isSome}, f s = t] :=
        prEvent_mono_of_support _ _ _ fun s _ hs => ⟨f s, ⟨hfD s, hs⟩, rfl⟩
    _ ≤ ε * ((D ∩ {t | (z.2 t).isSome}).encard : ℝ≥0∞) :=
        prEvent_exists_mem_le_encard_mul ms _ (fun t s => f s = t) fun t _ => hε t
    _ ≤ ε * n := by
        gcongr
        exact_mod_cast hcount
    _ = n * ε := mul_comm _ _

omit [DecidableEq ι] [∀ t, SampleableType (pub.Range t)] in
/-- An injective image of a uniform sample hits a fixed point with probability at most one over
the size of the sample space. -/
theorem prEvent_uniform_injective_eq_le {S T : Type} [SampleableType S] [Fintype S]
    (g : S → T) (hg : Function.Injective g) (t : T) :
    Pr{let s ← $ᵗ S}[g s = t] ≤ (Fintype.card S : ℝ≥0∞)⁻¹ := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  have hc : (Finset.univ.filter fun s => g s = t).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb =>
      hg ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
  calc ((Finset.univ.filter fun s => g s = t).card : ℝ≥0∞) / (Fintype.card S : ℝ≥0∞)
      ≤ 1 / (Fintype.card S : ℝ≥0∞) := ENNReal.div_le_div_right (by exact_mod_cast hc) _
    _ = (Fintype.card S : ℝ≥0∞)⁻¹ := one_div _

end Generic

/-! ## Distinguishing advantage from two event bounds -/

/-- A Boolean distinguishing advantage is at most `ε` when each output of `p` is at most as
likely as under `q`, up to `ε`. -/
theorem boolDistAdvantage_le_of_prEvent_le (p q : ProbComp Bool) {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (htrue : Pr{let z ← p}[z = true] ≤ Pr{let z ← q}[z = true] + ε)
    (hfalse : Pr{let z ← p}[z = false] ≤ Pr{let z ← q}[z = false] + ε) :
    p.boolDistAdvantage q ≤ ε.toReal := by
  have hp := prEvent_not_eq_one_sub p (fun z => z = true)
  have hq := prEvent_not_eq_one_sub q (fun z => z = true)
  simp only [Bool.not_eq_true] at hp hq
  rw [hp, hq] at hfalse
  have hpt : Pr{let z ← p}[z = true] ≠ ⊤ := prEvent_ne_top _
  have hqt : Pr{let z ← q}[z = true] ≠ ⊤ := prEvent_ne_top _
  have hp1 : Pr{let z ← p}[z = true] ≤ 1 := prEvent_le_one _
  have hq1 : Pr{let z ← q}[z = true] ≤ 1 := prEvent_le_one _
  have hreal1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hqt, hε⟩) htrue
  have hreal2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.sub_ne_top ENNReal.one_ne_top,
    hε⟩) hfalse
  rw [ENNReal.toReal_add hqt hε] at hreal1
  rw [ENNReal.toReal_add (ENNReal.sub_ne_top ENNReal.one_ne_top) hε,
    ENNReal.toReal_sub_of_le hp1 ENNReal.one_ne_top,
    ENNReal.toReal_sub_of_le hq1 ENNReal.one_ne_top, ENNReal.toReal_one] at hreal2
  unfold PFunctor.FreeM.boolDistAdvantage
  rw [Measure.toReal_boolDist, ← prEvent_eq_evalDist_singleton p true,
    ← prEvent_eq_evalDist_singleton q true]
  rw [abs_sub_le_iff]
  constructor <;> linarith

end PqStealth.Erc8441
