import PqStealth.Erc8441.Scheme3ROM
import PqStealth.Hybrid.CCAHybridSim

/-!
# False positives and the identity point of scheme 3 in the random-oracle model

`erc8441_scheme3_rom_falsePositiveRate_le` bounds the false-positive rate of the ROM scanner
`romScan` on an announcement made for another honest recipient (`romFalsePositiveRate`, any
fuel) by

`keyCollisionProb (secp256k1KEM …) mlkem1024KEM + 2⁻²⁵⁶ + 2⁻⁸ · (2⁻²⁵⁶ + 2⁻¹⁶⁰)`.

No hash-quality assumption (SPR-CCA, SSMT-CCA) is used: the three hashes are the lazily sampled
oracle of `Scheme3ROM`.

The argument follows the scanner.

* **Sender's cache** (`SentInv`, `romAnnounce_run_support`). After the sender's run for
  recipient `1`, every cached combiner point carries recipient `1`'s viewing and encapsulation
  keys, at most one cached tag/offset point has a valid offset digest (a rejected attempt caches
  an invalid digest, and the sender stops at the first valid one), and at most one address point
  is cached.
* **Combiner.** Unless both of recipient `0`'s keys equal recipient `1`'s
  (`keyCollisionProb`, `prEvent_keygen_keys_eq_le`), the scanner's combiner input is uncached, so
  its shared secret is a fresh uniform value.
* **Tag/offset oracle.** A fresh shared secret is the one cached point with a valid digest with
  probability `2⁻²⁵⁶`. At a cached point with an invalid digest the scanner skips. At an
  uncached point the tag and the digest are fresh and independent: the tag matches with
  probability `2⁻⁸`.
* **Address.** Given a tag match, the scanner's stealth point is the sender's cached address
  point for at most one digest value (`prEvent_digest_stealthPoint_eq_le`, `2⁻²⁵⁶`: the offset
  is injective in a valid digest and `off ↦ P + off • G` is injective); otherwise the address is
  a fresh uniform 20-byte value and equals the announced one with probability `2⁻¹⁶⁰`.

The constant is independent of `fuel`: a shared secret that hits the tag/offset point of a
rejected attempt makes the scanner skip, so rejected attempts cost nothing.

`romStealthPoint_eq_zero_prob_le` is the identity-point statement: in one sender attempt, the
offset digest is valid and the stealth point is the identity with probability at most `2⁻²⁵⁶`.
`romStealthPoint_offsetTotal_eq_zero_prob_le` is the same bound for the published point of the
one-attempt sender when the spending public key is not the identity.

`hp`, `hord` and `hn` are the SEC 2 facts, kept as parameters as in `Scheme3ROM`.

## Main statements

* `PqStealth.Erc8441.erc8441_scheme3_rom_falsePositiveRate_le`: the ROM false-positive rate is
  at most `keyCollisionProb` plus `2⁻²⁵⁶ + 2⁻⁸ · (2⁻²⁵⁶ + 2⁻¹⁶⁰)`, at every fuel.
* `PqStealth.Erc8441.romStealthPoint_eq_zero_prob_le`: one sender attempt has a valid digest and
  the identity stealth point with probability at most `2⁻²⁵⁶`.
* `PqStealth.Erc8441.RomDetection.uniformSample_auxRange`: a fresh tag/offset answer is an
  independent uniform tag and a uniform 256-bit digest.
* `PqStealth.Erc8441.RomDetection.prEvent_tag_eq`: a uniform view tag equals a fixed one with
  probability `2⁻⁸`.
* `PqStealth.Erc8441.RomDetection.prEvent_romScan_le`: given the sender invariant and a key
  mismatch, the scanner accepts with probability at most `2⁻²⁵⁶ + 2⁻⁸ · (2⁻²⁵⁶ + 2⁻¹⁶⁰)`.

## References

* [SEC2]: the secp256k1 facts `hp`, `hord` and `hn`, taken as parameters.
-/

open OracleComp OracleSpec MLKEM MLKEM.Concrete MeasureTheory
open scoped ENNReal

namespace PqStealth.Erc8441

namespace RomDetection

/-! ## Generic probability and oracle steps -/

section Generic

/-- A bound on the event after every first draw bounds the event of the sequence. -/
theorem prEvent_bind_le_of_forall {α : Type} (mx : ProbComp α) (F : α → ProbComp Prop)
    {ε : ℝ≥0∞} (h : ∀ a, prEvent (F a) ≤ ε) : prEvent (mx >>= F) ≤ ε := by
  have key := prEvent_bind_le_of_forall_le mx F (fun y => y) (ε := ε) fun a => by
    simpa only [id_map'] using h a
  simpa only [id_map'] using key

/-- A pointwise comparison of the events after every first draw compares the sequences. -/
theorem prEvent_bind_mono_of_forall {α : Type} (mx : ProbComp α) (F G : α → ProbComp Prop)
    (h : ∀ a, prEvent (F a) ≤ prEvent (G a)) : prEvent (mx >>= F) ≤ prEvent (mx >>= G) := by
  have key := prEvent_bind_mono_of_forall_le mx F G (fun y => y) (fun y => y) fun a => by
    simpa only [id_map'] using h a
  simpa only [id_map'] using key

/-- An event after two draws is at most the probability that the draws are bad plus a bound on
the event after every good pair of draws. -/
theorem prEvent_bind_bind_le_prEvent_add {α β γ : Type} (mx : ProbComp α) (my : ProbComp β)
    (f : α → β → ProbComp γ) (p : α → β → Prop) (q : γ → Prop) {ε : ℝ≥0∞}
    (h : ∀ a b, ¬ p a b → Pr{let z ← f a b}[q z] ≤ ε) :
    Pr{let z ← mx >>= fun a => my >>= fun b => f a b}[q z] ≤
      Pr{let a ← mx; let b ← my}[p a b] + ε := by
  have key := prEvent_bind_le_prEvent_add (mx >>= fun a => my >>= fun b => pure (a, b))
    (fun ab => f ab.1 ab.2) (fun ab => p ab.1 ab.2) q (ε := ε) fun ab hab => h ab.1 ab.2 hab
  simpa only [prEvent_norm] using key

/-- A uniform draw satisfies an event that at most one value satisfies with probability at most
one over the size of the sample space. -/
theorem prEvent_uniform_subsingleton_le {S : Type} [SampleableType S] [Fintype S]
    (p : S → Prop) (hp : ∀ a b, p a → p b → a = b) :
    Pr{let s ← $ᵗ S}[p s] ≤ (Fintype.card S : ℝ≥0∞)⁻¹ := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  have hc : (Finset.univ.filter p).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb =>
      hp a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
  calc ((Finset.univ.filter p).card : ℝ≥0∞) / (Fintype.card S : ℝ≥0∞)
      ≤ 1 / (Fintype.card S : ℝ≥0∞) := ENNReal.div_le_div_right (by exact_mod_cast hc) _
    _ = (Fintype.card S : ℝ≥0∞)⁻¹ := one_div _

variable {ι : Type} [DecidableEq ι] {pub : OracleSpec ι} [∀ t, SampleableType (pub.Range t)]

/-- One lazy oracle answer: the cached value with the cache unchanged, or a value newly cached at
an uncached point. -/
theorem randomOracle_run_support {t : ι} {s : pub.QueryCache}
    {w : pub.Range t × pub.QueryCache} (hw : w ∈ support ((pub.randomOracle t).run s)) :
    (s t = some w.1 ∧ w.2 = s) ∨ (s t = none ∧ w.2 = s.cacheQuery t w.1) := by
  rw [randomOracle.run_eq] at hw
  rcases hst : s t with _ | v
  · simp only [hst, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hw
    obtain ⟨u, _, rfl⟩ := hw
    exact Or.inr ⟨rfl, rfl⟩
  · simp only [hst, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact Or.inl ⟨rfl, rfl⟩

end Generic

/-- A run that returns `false` never outputs `true`. -/
theorem prEvent_romRun_pure_false (s : romHashSpec.QueryCache) :
    Pr{let z ← (simulateQ romHashSpec.romImpl (pure false : OracleComp RomWorld Bool)).run s}[
      z.1 = true] = 0 := by
  rw [simulateQ_pure, StateT.run_pure, prEvent_pure]
  exact ite_eq_right Bool.false_ne_true

/-- A fresh tag/offset answer is an independent uniform tag and a uniform 256-bit digest. -/
theorem uniformSample_auxRange (ss : SharedSecret) :
    ($ᵗ romHashSpec.Range (.inl (.inr ss))) =
      (do let a ← $ᵗ Fin 256; let d ← $ᵗ Fin (2 ^ 256); pure (a, d)) :=
  SampleableType.uniformSample_prod_eq_bind _ _

/-! ## Sample-space sizes -/

/-- There are `2 ^ 256` shared secrets. -/
theorem card_sharedSecret : Fintype.card SharedSecret = 2 ^ 256 := by
  have h8 : Fintype.card UInt8 = 2 ^ 8 :=
    (Fintype.card_congr FinEnum.equiv).trans (Fintype.card_fin _)
  rw [show Fintype.card SharedSecret = Fintype.card (Vector UInt8 32) from rfl,
    Fintype.card_arrayVector, h8, ← pow_mul]

/-- There are `2 ^ 160` 20-byte addresses. -/
theorem card_address : Fintype.card (Vector UInt8 20) = 2 ^ 160 := by
  have h8 : Fintype.card UInt8 = 2 ^ 8 :=
    (Fintype.card_congr FinEnum.equiv).trans (Fintype.card_fin _)
  rw [Fintype.card_arrayVector, h8, ← pow_mul]

/-- A uniform shared secret equals a fixed one with probability `2⁻²⁵⁶`. -/
theorem prEvent_sharedSecret_eq (ss₀ : SharedSecret) :
    Pr{let ss ← $ᵗ SharedSecret}[ss = ss₀] = (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton, card_sharedSecret, Nat.cast_pow,
    Nat.cast_ofNat]

/-- A uniform 20-byte address equals a fixed one with probability `2⁻¹⁶⁰`. -/
theorem prEvent_address_eq (a₀ : Vector UInt8 20) :
    Pr{let a ← $ᵗ Vector UInt8 20}[a = a₀] = (2 ^ 160 : ℝ≥0∞)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton, card_address, Nat.cast_pow,
    Nat.cast_ofNat]

/-- A uniform view tag equals a fixed one with probability `2⁻⁸`. -/
theorem prEvent_tag_eq (t₀ : Fin 256) :
    Pr{let t ← $ᵗ Fin 256}[t = t₀] = (2 ^ 8 : ℝ≥0∞)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_fin]
  norm_num

/-! ## Offsets and stealth points -/

/-- A valid offset digest is below `n` and is its own offset. -/
theorem offsetOfDigest_eq_some {d : Fin (2 ^ 256)} {off : ZMod Secp256k1.n}
    (h : offsetOfDigest d = some off) :
    d.val < Secp256k1.n ∧ off = (d.val : ZMod Secp256k1.n) := by
  unfold offsetOfDigest at h
  split_ifs at h with hd
  exact ⟨hd.2, (Option.some.inj h).symm⟩

/-- The offset is injective on valid digests. -/
theorem offsetOfDigest_injective {a b : Fin (2 ^ 256)} {off : ZMod Secp256k1.n}
    (ha : offsetOfDigest a = some off) (hb : offsetOfDigest b = some off) : a = b := by
  obtain ⟨ha_lt, ha_eq⟩ := offsetOfDigest_eq_some ha
  obtain ⟨hb_lt, hb_eq⟩ := offsetOfDigest_eq_some hb
  have h := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (ha_eq.symm.trans hb_eq)
  rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at h
  exact Fin.ext h

section Curve

variable (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)

include hn in
/-- The stealth point is injective in the offset: the generator is not the identity and the
scalars form a field. -/
theorem romStealthPoint_injective (P : Secp256k1Point) :
    Function.Injective (romStealthPoint hp hord P) := by
  let _ := pointGroup hp
  let _ := scalarModule hp hord
  intro r s h
  have h' : r • generator = s • generator := add_left_cancel h
  by_contra hrs
  refine smul_generator_ne_zero hp hord hn (sub_ne_zero.mpr hrs) ?_
  rw [sub_smul]
  exact sub_eq_zero.mpr h'

include hn in
/-- **One digest value per stealth point.** A uniform 256-bit digest is valid and gives the
stealth point `Q` from `P` with probability at most `2⁻²⁵⁶`. -/
theorem prEvent_digest_stealthPoint_eq_le (P Q : Secp256k1Point) :
    Pr{let d ← $ᵗ Fin (2 ^ 256)}[
      ∃ off, offsetOfDigest d = some off ∧ romStealthPoint hp hord P off = Q] ≤
        (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  refine (prEvent_uniform_subsingleton_le _ ?_).trans_eq ?_
  · rintro a b ⟨oa, hoa, hPa⟩ ⟨ob, hob, hPb⟩
    have hoff : oa = ob := romStealthPoint_injective hp hord hn P (hPa.trans hPb.symm)
    subst hoff
    exact offsetOfDigest_injective hoa hob
  · rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

end Curve

/-! ## The sender's cache -/

/-- The cache before each sender attempt for `m`: cached combiner points carry `m`'s keys, every
cached offset digest is invalid, and no address is cached. -/
structure LoopInv (m : RomMetaAddr) (s : romHashSpec.QueryCache) : Prop where
  /-- Cached combiner points carry `m`'s viewing and encapsulation keys. -/
  comb : ∀ x : RomCombIn, (s (.inl (.inl x))).isSome →
    x.1 = m.viewingPub ∧ x.2.1 = m.encapsulationKey
  /-- Every cached offset digest is invalid. -/
  aux : ∀ (ss : SharedSecret) (td : Fin 256 × Fin (2 ^ 256)),
    s (.inl (.inr ss)) = some td → offsetOfDigest td.2 = none
  /-- No address is cached. -/
  addr : ∀ P : Secp256k1Point, s (.inr P) = none

/-- The cache after a sender attempt for `m` that returned the tag/digest pair `td`: as
`LoopInv`, except that one cached point may hold a valid digest, and then it holds `td`. -/
structure AttemptInv (m : RomMetaAddr) (td : Fin 256 × Fin (2 ^ 256))
    (s : romHashSpec.QueryCache) : Prop where
  /-- Cached combiner points carry `m`'s viewing and encapsulation keys. -/
  comb : ∀ x : RomCombIn, (s (.inl (.inl x))).isSome →
    x.1 = m.viewingPub ∧ x.2.1 = m.encapsulationKey
  /-- At most one cached offset digest is valid, and it is the attempt's. -/
  aux : ∃ ss₀ : SharedSecret, ∀ (ss : SharedSecret) (td' : Fin 256 × Fin (2 ^ 256)),
    s (.inl (.inr ss)) = some td' → offsetOfDigest td'.2 ≠ none → ss = ss₀ ∧ td' = td
  /-- No address is cached. -/
  addr : ∀ P : Secp256k1Point, s (.inr P) = none

/-- The cache after the sender's run for `m`: cached combiner points carry `m`'s keys, at most
one cached offset digest is valid, and at most one address is cached. -/
structure SentInv (m : RomMetaAddr) (s : romHashSpec.QueryCache) : Prop where
  /-- Cached combiner points carry `m`'s viewing and encapsulation keys. -/
  comb : ∀ x : RomCombIn, (s (.inl (.inl x))).isSome →
    x.1 = m.viewingPub ∧ x.2.1 = m.encapsulationKey
  /-- At most one cached offset digest is valid. -/
  aux : ∃ ss₀ : SharedSecret, ∀ (ss : SharedSecret) (td : Fin 256 × Fin (2 ^ 256)),
    s (.inl (.inr ss)) = some td → offsetOfDigest td.2 ≠ none → ss = ss₀
  /-- At most one address is cached. -/
  addr : ∃ P₀ : Secp256k1Point, ∀ P : Secp256k1Point, (s (.inr P)).isSome → P = P₀

/-- The empty cache satisfies the loop invariant. -/
theorem loopInv_empty (m : RomMetaAddr) : LoopInv m ∅ where
  comb x hx := by
    rw [QueryCache.empty_apply] at hx
    exact absurd hx Bool.false_ne_true
  aux ss td h := by
    rw [QueryCache.empty_apply] at h
    exact absurd h (Option.some_ne_none td).symm
  addr _ := QueryCache.empty_apply _

/-- Caching a combiner point that carries `m`'s keys keeps the loop invariant. -/
theorem LoopInv.cacheComb {m : RomMetaAddr} {s : romHashSpec.QueryCache} (hs : LoopInv m s)
    (x : RomCombIn) (hx : x.1 = m.viewingPub ∧ x.2.1 = m.encapsulationKey) (u : SharedSecret) :
    LoopInv m (s.cacheQuery (.inl (.inl x)) u) where
  comb x' hx' := by
    by_cases hxx : x' = x
    · rw [hxx]
      exact hx
    · rw [QueryCache.cacheQuery_of_ne _ _ fun h => hxx (Sum.inl.inj (Sum.inl.inj h))] at hx'
      exact hs.comb x' hx'
  aux ss td h := by
    rw [QueryCache.cacheQuery_of_ne _ _ (Sum.inl_injective.ne Sum.inr_ne_inl)] at h
    exact hs.aux ss td h
  addr P := by
    rw [QueryCache.cacheQuery_of_ne _ _ Sum.inr_ne_inl]
    exact hs.addr P

/-- After a rejected attempt the loop invariant holds again. -/
theorem AttemptInv.loopInv {m : RomMetaAddr} {td : Fin 256 × Fin (2 ^ 256)}
    {s : romHashSpec.QueryCache} (hs : AttemptInv m td s) (htd : offsetOfDigest td.2 = none) :
    LoopInv m s where
  comb := hs.comb
  aux ss td' h := by
    obtain ⟨ss₀, h₀⟩ := hs.aux
    by_contra hv
    exact hv ((h₀ ss td' h hv).2 ▸ htd)
  addr := hs.addr

section Sender

variable (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)

/-- One sender attempt from a cache with the loop invariant ends in a cache with the attempt
invariant. -/
theorem romAttempt_run_support {m : RomMetaAddr} {s : romHashSpec.QueryCache}
    (hs : LoopInv m s) {z : (RomCiphertext × (Fin 256 × Fin (2 ^ 256))) × romHashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ romHashSpec.romImpl (romAttempt hp hord hn m)).run s)) :
    AttemptInv m z.1.2 z.2 := by
  unfold romAttempt at hz
  rw [romRun_liftM_bind] at hz
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
  obtain ⟨ck₁, -, hz⟩ := hz
  rw [romRun_liftM_bind] at hz
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
  obtain ⟨ck₂, -, hz⟩ := hz
  unfold romCombQ at hz
  rw [romRun_query_bind] at hz
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
  obtain ⟨w₁, hw₁, hz⟩ := hz
  unfold romAuxQ at hz
  rw [romRun_query_bind] at hz
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
  obtain ⟨w₂, hw₂, hz⟩ := hz
  rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  have h₁ : LoopInv m w₁.2 := by
    rcases randomOracle_run_support hw₁ with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h]
      exact hs
    · rw [h]
      exact hs.cacheComb _ ⟨rfl, rfl⟩ _
  rcases randomOracle_run_support hw₂ with ⟨-, h⟩ | ⟨-, h⟩
  · exact
      { comb := fun x hx => h₁.comb x (by rwa [h] at hx)
        aux := ⟨w₁.1, fun ss td' hst hv => by
          rw [h] at hst
          exact absurd (h₁.aux ss td' hst) hv⟩
        addr := fun P => by
          rw [h]
          exact h₁.addr P }
  · exact
      { comb := fun x hx => h₁.comb x (by
          rwa [h, QueryCache.cacheQuery_of_ne _ _ (Sum.inl_injective.ne Sum.inl_ne_inr)] at hx)
        aux := ⟨w₁.1, fun ss td' hst hv => by
          rw [h] at hst
          by_cases hss : ss = w₁.1
          · subst hss
            rw [QueryCache.cacheQuery_self] at hst
            exact ⟨rfl, (Option.some.inj hst).symm⟩
          · rw [QueryCache.cacheQuery_of_ne _ _
              fun e => hss (Sum.inr.inj (Sum.inl.inj e))] at hst
            exact absurd (h₁.aux ss td' hst) hv⟩
        addr := fun P => by
          rw [h, QueryCache.cacheQuery_of_ne _ _ Sum.inr_ne_inl]
          exact h₁.addr P }

/-- Publishing after an attempt ends in a cache with the sender invariant. -/
theorem romFinish_run_support {m : RomMetaAddr} {td : Fin 256 × Fin (2 ^ 256)}
    {s : romHashSpec.QueryCache} (hs : AttemptInv m td s) (c : RomCiphertext) (tag : Fin 256)
    (off : ZMod Secp256k1.n) {z : RomAnnouncement × romHashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ romHashSpec.romImpl (romFinish hp hord m c tag off)).run s)) :
    SentInv m z.2 := by
  unfold romFinish romAddrQ at hz
  rw [romRun_query_bind] at hz
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
  obtain ⟨w, hw, hz⟩ := hz
  rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  obtain ⟨ss₀, h₀⟩ := hs.aux
  rcases randomOracle_run_support hw with ⟨-, h⟩ | ⟨-, h⟩
  · exact
      { comb := fun x hx => hs.comb x (by rwa [h] at hx)
        aux := ⟨ss₀, fun ss td' hst hv => by
          rw [h] at hst
          exact (h₀ ss td' hst hv).1⟩
        addr := ⟨romStealthPoint hp hord m.spendingPub off, fun P hP => by
          rw [h, hs.addr P] at hP
          exact absurd hP Bool.false_ne_true⟩ }
  · exact
      { comb := fun x hx => hs.comb x (by
          rwa [h, QueryCache.cacheQuery_of_ne _ _ Sum.inl_ne_inr] at hx)
        aux := ⟨ss₀, fun ss td' hst hv => by
          rw [h, QueryCache.cacheQuery_of_ne _ _ Sum.inl_ne_inr] at hst
          exact (h₀ ss td' hst hv).1⟩
        addr := ⟨romStealthPoint hp hord m.spendingPub off, fun P hP => by
          by_contra hne
          rw [h, QueryCache.cacheQuery_of_ne _ _ fun e => hne (Sum.inr.inj e), hs.addr P] at hP
          exact absurd hP Bool.false_ne_true⟩ }

/-- **The sender's cache.** Every run of the sender for `m`, at every fuel, from a cache with the
loop invariant ends in a cache with the sender invariant. -/
theorem romAnnounce_run_support (fuel : Nat) {m : RomMetaAddr} {s : romHashSpec.QueryCache}
    (hs : LoopInv m s) {z : RomAnnouncement × romHashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ romHashSpec.romImpl (romAnnounce hp hord hn fuel m)).run s)) :
    SentInv m z.2 := by
  induction fuel generalizing s with
  | zero =>
      rw [romAnnounce_zero, simulateQ_bind, StateT.run_bind] at hz
      simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
      obtain ⟨r, hr, hz⟩ := hz
      exact romFinish_run_support hp hord (romAttempt_run_support hp hord hn hs hr) _ _ _ hz
  | succ n ih =>
      rw [romAnnounce_succ, simulateQ_bind, StateT.run_bind] at hz
      simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
      obtain ⟨r, hr, hz⟩ := hz
      have hatt := romAttempt_run_support hp hord hn hs hr
      rcases hoff : offsetOfDigest r.1.2.2 with _ | off
      · rw [hoff] at hz
        exact ih (hatt.loopInv hoff) hz
      · rw [hoff] at hz
        exact romFinish_run_support hp hord hatt _ _ _ hz

end Sender

/-! ## The scanner on the sender's cache -/

section Scanner

variable (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)

include hn in
/-- **The scanner after the sender.** From a cache with the sender invariant for `m₁`, the
scanner of a recipient `m₀` whose viewing and encapsulation keys are not both `m₁`'s accepts with
probability at most `2⁻²⁵⁶ + 2⁻⁸ · (2⁻²⁵⁶ + 2⁻¹⁶⁰)`. -/
theorem prEvent_romScan_le {m₀ m₁ : RomMetaAddr} {s : romHashSpec.QueryCache}
    (hs : SentInv m₁ s)
    (hne : ¬ (m₀.viewingPub = m₁.viewingPub ∧ m₀.encapsulationKey = m₁.encapsulationKey))
    (sk : RomTrackingKey) (ann : RomAnnouncement) :
    Pr{let z ← (simulateQ romHashSpec.romImpl (romScan hp hord hn sk m₀ ann)).run s}[
      z.1 = true] ≤
      (2 ^ 256 : ℝ≥0∞)⁻¹ + (2 ^ 8 : ℝ≥0∞)⁻¹ * ((2 ^ 256 : ℝ≥0∞)⁻¹ + (2 ^ 160 : ℝ≥0∞)⁻¹) := by
  obtain ⟨ss₀, hss₀⟩ := hs.aux
  obtain ⟨P₀, hP₀⟩ := hs.addr
  unfold romScan
  rw [romRun_liftM_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ fun k₁? => ?_
  rw [romRun_liftM_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ fun k₂? => ?_
  rcases k₁? with _ | k₁ <;> rcases k₂? with _ | k₂
  · exact (prEvent_romRun_pure_false s).trans_le zero_le
  · exact (prEvent_romRun_pure_false s).trans_le zero_le
  · exact (prEvent_romRun_pure_false s).trans_le zero_le
  dsimp only
  have hx : s (.inl (.inl (m₀.viewingPub, m₀.encapsulationKey, ann.1.ephemeralPub,
      ann.1.kemCiphertext, k₁, k₂))) = none :=
    Option.not_isSome_iff_eq_none.mp fun h => hne (hs.comb _ h)
  unfold romCombQ
  rw [romRun_query_bind_of_none _ _ hx]
  refine (prEvent_bind_le_prEvent_add _ _ (fun ss => ss = ss₀) _ fun ss hss => ?_).trans
    (add_le_add (prEvent_sharedSecret_eq ss₀).le le_rfl)
  unfold romAuxQ
  rw [romRun_query_bind, randomOracle.run_eq,
    QueryCache.cacheQuery_of_ne _ _ (Sum.inl_injective.ne Sum.inr_ne_inl)]
  rcases hst : s (.inl (.inr ss)) with _ | td
  · -- the tag/offset point is uncached: fresh independent tag and digest
    simp only [bind_assoc, pure_bind]
    rw [uniformSample_auxRange]
    simp only [bind_assoc, pure_bind]
    refine (prEvent_bind_le_prEvent_mul_of_forall_le _ _ (fun a => a = ann.2.1) _
      (fun a ha => ?_) (fun a ha => ?_)).trans (mul_le_mul' (prEvent_tag_eq ann.2.1).le le_rfl)
    · -- tag match: the address must agree
      refine (prEvent_bind_le_prEvent_add _ _ (fun d => ∃ off, offsetOfDigest d = some off ∧
          romStealthPoint hp hord m₀.spendingPub off = P₀) _ fun d hd => ?_).trans
        (add_le_add (prEvent_digest_stealthPoint_eq_le hp hord hn _ _) le_rfl)
      rw [ite_eq_left ha]
      rcases hoff : offsetOfDigest d with _ | off
      · exact (prEvent_romRun_pure_false _).trans_le zero_le
      · dsimp only
        have hQ : romStealthPoint hp hord m₀.spendingPub off ≠ P₀ := fun h => hd ⟨off, hoff, h⟩
        unfold romAddrQ
        rw [romRun_query_bind_of_none _ _ (by
          rw [QueryCache.cacheQuery_of_ne _ _ Sum.inr_ne_inl,
            QueryCache.cacheQuery_of_ne _ _ Sum.inr_ne_inl]
          exact Option.not_isSome_iff_eq_none.mp fun h => hQ (hP₀ _ h))]
        simp only [simulateQ_pure, StateT.run_pure, prEvent_norm, decide_eq_true_eq]
        exact (prEvent_address_eq ann.2.2).le
    · -- tag mismatch: skip
      refine le_antisymm (prEvent_bind_le_of_forall_le _ _ _ fun d => ?_) zero_le
      rw [ite_eq_right ha]
      exact (prEvent_romRun_pure_false _).le
  · -- the tag/offset point is cached with an invalid digest: skip
    have hnone : offsetOfDigest td.2 = none := by
      by_contra hv
      exact hss (hss₀ ss td hst hv)
    simp only [pure_bind]
    refine le_trans (le_of_eq ?_) zero_le
    by_cases htag : td.1 = ann.2.1
    · rw [ite_eq_left htag, hnone]
      exact prEvent_romRun_pure_false _
    · rw [ite_eq_right htag]
      exact prEvent_romRun_pure_false _

end Scanner

/-! ## Key collisions of two recipients -/

section Keys

variable (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)
  (spendingPubGen : ProbComp Secp256k1Point)

/-- Two honest recipients agree on both the viewing and the encapsulation key with probability at
most the key-collision probability of the two legs. -/
theorem prEvent_keygen_keys_eq_le :
    Pr{let r0 ← (romHybrid hp hord hn spendingPubGen).keygen
       let r1 ← (romHybrid hp hord hn spendingPubGen).keygen}[
      r0.1.viewingPub = r1.1.viewingPub ∧ r0.1.encapsulationKey = r1.1.encapsulationKey] ≤
      KEM.keyCollisionProb (secp256k1KEM hp hord hn xCoordBytes) PqStealth.mlkem1024KEM := by
  unfold KEM.keyCollisionProb
  simp only [scheme3HybridKEM, KEM.parallel_keygen_eq, prEvent_norm]
  refine prEvent_bind_le_of_forall _ _ fun sp0 => ?_
  refine prEvent_bind_mono_of_forall _ _ _ fun a0 => ?_
  refine prEvent_bind_mono_of_forall _ _ _ fun b0 => ?_
  exact prEvent_bind_le_of_forall _ _ fun sp1 => le_rfl

end Keys

end RomDetection

open RomDetection

variable (hp : Nat.Prime Secp256k1.p) (hord : PointOrderDividesN hp) (hn : Nat.Prime Secp256k1.n)
  (spendingPubGen : ProbComp Secp256k1Point)

/-! ## False positives -/

/-- The false-positive experiment accepts with probability at most the key-collision probability
of the two legs plus `2⁻²⁵⁶ + 2⁻⁸ · (2⁻²⁵⁶ + 2⁻¹⁶⁰)`. -/
theorem prEvent_romFalsePositiveExp_le (fuel : Nat) :
    Pr{let x ← romFalsePositiveExp hp hord hn spendingPubGen fuel}[x = true] ≤
      KEM.keyCollisionProb (secp256k1KEM hp hord hn xCoordBytes) PqStealth.mlkem1024KEM +
        ((2 ^ 256 : ℝ≥0∞)⁻¹ +
          (2 ^ 8 : ℝ≥0∞)⁻¹ * ((2 ^ 256 : ℝ≥0∞)⁻¹ + (2 ^ 160 : ℝ≥0∞)⁻¹)) := by
  unfold romFalsePositiveExp
  refine (prEvent_bind_bind_le_prEvent_add _ _ _
    (fun r0 r1 => r0.1.viewingPub = r1.1.viewingPub ∧
      r0.1.encapsulationKey = r1.1.encapsulationKey) _ fun r0 r1 hne => ?_).trans
    (add_le_add (prEvent_keygen_keys_eq_le hp hord hn spendingPubGen) le_rfl)
  rw [StateT.run'_eq, prEvent_map, simulateQ_bind, StateT.run_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz => ?_
  exact prEvent_romScan_le hp hord hn
    (romAnnounce_run_support hp hord hn fuel (loopInv_empty r1.1) hz) hne r0.2 z.1

/-- **ROM false-positive rate of scheme 3.** An announcement made for one honest recipient is
accepted by the ERC scanner of an independently generated second recipient with probability at
most the key-collision probability of the two legs plus
`2⁻²⁵⁶ + 2⁻⁸ · (2⁻²⁵⁶ + 2⁻¹⁶⁰)`, at every fuel.

Unless both of the scanner's public keys equal the addressee's, its combiner input is uncached
and its shared secret is fresh. That secret is the sender's published tag/offset point with
probability `2⁻²⁵⁶`; at the point of a rejected attempt the scanner skips; at an uncached point
the tag matches with probability `2⁻⁸`, and then the address agrees only if the scanner's
stealth point is the sender's (`2⁻²⁵⁶`, one digest value) or a fresh 20-byte address equals the
announced one (`2⁻¹⁶⁰`). -/
theorem erc8441_scheme3_rom_falsePositiveRate_le (fuel : Nat) :
    romFalsePositiveRate hp hord hn spendingPubGen fuel ≤
      (KEM.keyCollisionProb (secp256k1KEM hp hord hn xCoordBytes)
        PqStealth.mlkem1024KEM).toReal +
        (1 / 2 ^ 256 + 1 / 2 ^ 8 * (1 / 2 ^ 256 + 1 / 2 ^ 160)) := by
  have hc : ((2 ^ 256 : ℝ≥0∞)⁻¹ +
      (2 ^ 8 : ℝ≥0∞)⁻¹ * ((2 ^ 256 : ℝ≥0∞)⁻¹ + (2 ^ 160 : ℝ≥0∞)⁻¹)) =
      ENNReal.ofReal (1 / 2 ^ 256 + 1 / 2 ^ 8 * (1 / 2 ^ 256 + 1 / 2 ^ 160)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [one_div, ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < 2 ^ 256),
      ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < 2 ^ 8),
      ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < 2 ^ 160),
      ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have h := prEvent_romFalsePositiveExp_le hp hord hn spendingPubGen fuel
  rw [hc] at h
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨prEvent_ne_top _, ENNReal.ofReal_ne_top⟩) h
  rwa [ENNReal.toReal_add (prEvent_ne_top _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at hreal

/-! ## The identity point -/

include hn in
/-- **The stealth point of one attempt is rarely the identity.** In one attempt of the sender
from a fresh oracle, the offset digest is valid and the stealth point of the spending public key
is the identity with probability at most `2⁻²⁵⁶`: the digest is a fresh uniform 256-bit value and
at most one value gives the identity. -/
theorem romStealthPoint_eq_zero_prob_le (m : RomMetaAddr) :
    Pr{let r ← (simulateQ romHashSpec.romImpl (romAttempt hp hord hn m)).run' ∅}[
      ∃ off, offsetOfDigest r.2.2 = some off ∧
        romStealthPoint hp hord m.spendingPub off = 0] ≤ 1 / 2 ^ 256 := by
  rw [StateT.run'_eq, prEvent_map, one_div]
  unfold romAttempt
  rw [romRun_liftM_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ fun ck₁ => ?_
  rw [romRun_liftM_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ fun ck₂ => ?_
  unfold romCombQ romAuxQ
  rw [romRun_query_bind_of_none _ _ (QueryCache.empty_apply _)]
  refine prEvent_bind_le_of_forall_le _ _ _ fun ss => ?_
  rw [romRun_query_bind_of_none _ _ (by
    rw [QueryCache.cacheQuery_of_ne _ _ (Sum.inl_injective.ne Sum.inr_ne_inl),
      QueryCache.empty_apply])]
  rw [uniformSample_auxRange]
  simp only [simulateQ_pure, StateT.run_pure, prEvent_norm]
  refine prEvent_bind_le_of_forall _ _ fun tag => ?_
  exact prEvent_digest_stealthPoint_eq_le hp hord hn m.spendingPub 0

include hn in
/-- **The published point of the one-attempt sender is rarely the identity.** When the spending
public key is not the identity, the stealth point at the total offset (offset `0` on an invalid
digest) is the identity with probability at most `2⁻²⁵⁶`. -/
theorem romStealthPoint_offsetTotal_eq_zero_prob_le (m : RomMetaAddr)
    (hm : m.spendingPub ≠ 0) :
    Pr{let r ← (simulateQ romHashSpec.romImpl (romAttempt hp hord hn m)).run' ∅}[
      romStealthPoint hp hord m.spendingPub (offsetOfDigestTotal r.2.2) = 0] ≤ 1 / 2 ^ 256 := by
  refine (prEvent_mono _ _ _ fun r hr => ?_).trans
    (romStealthPoint_eq_zero_prob_le hp hord hn m)
  unfold offsetOfDigestTotal at hr
  rcases hoff : offsetOfDigest r.2.2 with _ | off
  · exfalso
    rw [hoff, Option.getD_none] at hr
    let _ := pointGroup hp
    let _ := scalarModule hp hord
    refine hm ?_
    have h0 : m.spendingPub + (0 : ZMod Secp256k1.n) • generator = 0 := hr
    rwa [zero_smul, add_zero] at h0
  · rw [hoff, Option.getD_some] at hr
    exact ⟨off, rfl, hr⟩

end PqStealth.Erc8441
