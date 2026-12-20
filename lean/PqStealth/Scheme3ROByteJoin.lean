import PqStealth.Scheme3ROSecurityJoin
import PqStealth.ByteTupleROGame

/-!
# Restricted mixed-oracle transport and passive announcement game

The transport covers mixed computations whose combiner queries inhabit the restricted domain,
with a single shared cache. The byte announcement experiment agrees with the existing passive
experiment for an adversary embedded from that domain, including the direct-query hit flag.
Off-image byte queries are not represented, and no deterministic SHA3-to-random-oracle
equivalence is claimed.
-/

open OracleComp OracleSpec MLKEM MLKEM.Concrete
open PqStealth.Erc8441

namespace PqStealth.Scheme3ROByteJoin768

/-- The restricted combiner domain uses encoded point and x-coordinate bytes, and size-correct
ML-KEM components. -/
abbrev Domain := ByteTupleROGame.WellFormedInput (Vector UInt8 33)
  (EncapsulationKey mlkem768 mlkem768Encoding) (Vector UInt8 33)
  (Ciphertext mlkem768 mlkem768Encoding) (Vector UInt8 32)
  mlkem768WellFormedEk mlkem768WellFormedCt

/-- Erase the two size proofs to recover the tuple accepted by the original game. -/
def forgetInput (d : Domain) :
    Vector UInt8 33 × EncapsulationKey mlkem768 mlkem768Encoding × Vector UInt8 33 ×
      Ciphertext mlkem768 mlkem768Encoding × Vector UInt8 32 × SharedSecret :=
  (d.1, d.2.1.val, d.2.2.1, d.2.2.2.1.val, d.2.2.2.2.1, d.2.2.2.2.2)

/-- Forgetting well-formedness proofs does not identify distinct restricted tuples. -/
theorem forgetInput_injective : Function.Injective forgetInput := by
  intro x y h
  rcases x with ⟨v, e, p, c, s, q⟩
  rcases y with ⟨v', e', p', c', s', q'⟩
  simp only [forgetInput, Prod.mk.injEq] at h
  obtain ⟨rfl, he, rfl, hc, rfl, rfl⟩ := h
  have he' : e = e' := Subtype.ext he
  have hc' : c = c' := Subtype.ext hc
  subst e'
  subst c'
  rfl

/-- The original tuple game's challenge-hit test agrees with the restricted-domain test. -/
theorem forgetInput_hit_eq (d challenge : Domain) :
    (forgetInput d = forgetInput challenge) ↔ d = challenge := by
  constructor
  · intro h
    exact forgetInput_injective h
  · intro h
    exact congrArg forgetInput h

/-- The unrestricted tuple type of the original Scheme 3 oracle. -/
abbrev FullDomain :=
  Vector UInt8 33 × EncapsulationKey mlkem768 mlkem768Encoding × Vector UInt8 33 ×
    Ciphertext mlkem768 mlkem768Encoding × Vector UInt8 32 × SharedSecret

/-- Forward uniform queries and erase well-formedness proofs on public combiner queries. -/
def forgetLens :
    PFunctor.Lens (unifSpec + (Domain →ₒ SharedSecret)).toPFunctor
      (unifSpec + (FullDomain →ₒ SharedSecret)).toPFunctor where
  toFunA := Sum.map id forgetInput
  toFunB := fun t => match t with
    | .inl _ => id
    | .inr _ => id

/-- Embed a restricted-query computation into the original oracle interface. Every public
combiner query it issues is in the image of `forgetInput`, by construction. -/
def embedSupported {X : Type}
    (body : OracleComp (unifSpec + (Domain →ₒ SharedSecret)) X) :
    OracleComp (unifSpec + (FullDomain →ₒ SharedSecret)) X :=
  body.mapLens forgetLens

/-- Embed a post-announcement adversary whose public queries all use the restricted domain. -/
def embedSupportedAdversary {SpendingPub ViewTag Address : Type}
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem768 mlkem768Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    Scheme3ROSecurity.Adversary SpendingPub (Vector UInt8 33)
      (EncapsulationKey mlkem768 mlkem768Encoding) (Vector UInt8 33)
      (Ciphertext mlkem768 mlkem768Encoding) (Vector UInt8 32) SharedSecret
      SharedSecret ViewTag Address :=
  fun m₀ m₁ ann => embedSupported (adv m₀ m₁ ann)

/-- Restrict an original tuple-oracle cache to the well-formed query domain. -/
def restrictFullCache (cache : (FullDomain →ₒ SharedSecret).QueryCache) :
    (Domain →ₒ SharedSecret).QueryCache :=
  OracleSpec.QueryCache.ofFn fun d => cache (forgetInput d)

/-- Forgetting subtype proofs preserves one lazy-oracle answer and the restricted cache. -/
theorem forget_query_coupling [DecidableEq Domain] [DecidableEq FullDomain] (d : Domain)
    (cache : (FullDomain →ₒ SharedSecret).QueryCache) :
    Prod.map id restrictFullCache <$>
      ((FullDomain →ₒ SharedSecret).randomOracle (forgetInput d)).run cache =
    ((Domain →ₒ SharedSecret).randomOracle d).run (restrictFullCache cache) := by
  have update (k : SharedSecret) :
      restrictFullCache (cache.cacheQuery (forgetInput d) k) =
        (restrictFullCache cache).cacheQuery d k := by
    apply OracleSpec.QueryCache.ext
    intro d'
    by_cases h : d' = d
    · subst d'
      simp only [restrictFullCache, OracleSpec.QueryCache.ofFn_apply,
        OracleSpec.QueryCache.cacheQuery_self]
    · have he : forgetInput d' ≠ forgetInput d := fun eq => h (forgetInput_injective eq)
      simp only [restrictFullCache, OracleSpec.QueryCache.ofFn_apply,
        OracleSpec.QueryCache.cacheQuery_of_ne _ _ he,
        OracleSpec.QueryCache.cacheQuery_of_ne _ _ h]
  rw [randomOracle.run_eq, randomOracle.run_eq]
  cases h : cache (forgetInput d) with
  | some k =>
      simp only [restrictFullCache, OracleSpec.QueryCache.ofFn_apply, h, map_pure,
        Prod.map_apply, id_eq]
  | none =>
      simp only [restrictFullCache, OracleSpec.QueryCache.ofFn_apply, h, map_bind,
        map_pure, Prod.map_apply, id_eq]
      exact bind_congr fun k => congrArg (pure ∘ Prod.mk k) (update k)

/-- A supported query also preserves the challenge-hit flag when the full cache is restricted.
The explicit equality instances are the ones used by the two lazy-oracle handlers. -/
theorem forget_query_coupling_hit [DecidableEq Domain] [DecidableEq FullDomain]
    (d challenge : Domain) (cache : (FullDomain →ₒ SharedSecret).QueryCache) (hit : Bool) :
    (fun z : SharedSecret × (FullDomain →ₒ SharedSecret).QueryCache =>
      (z.1, (restrictFullCache z.2, hit || decide (forgetInput d = forgetInput challenge)))) <$>
      ((FullDomain →ₒ SharedSecret).randomOracle (forgetInput d)).run cache =
    (fun z : SharedSecret × (Domain →ₒ SharedSecret).QueryCache =>
      (z.1, (z.2, hit || decide (d = challenge)))) <$>
      ((Domain →ₒ SharedSecret).randomOracle d).run (restrictFullCache cache) := by
  have h := congrArg
    (fun p : ProbComp (SharedSecret × (Domain →ₒ SharedSecret).QueryCache) =>
      (fun z => (z.1, (z.2, hit || decide (d = challenge)))) <$> p)
    (forget_query_coupling d cache)
  simpa only [Functor.map_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
    forgetInput_hit_eq] using h

/-- Build decidable equality on a six-tuple from its component instances. -/
def tupleDecidableEq {V E P C S Q : Type}
    [DecidableEq V] [DecidableEq E] [DecidableEq P] [DecidableEq C]
    [DecidableEq S] [DecidableEq Q] : DecidableEq (V × E × P × C × S × Q) :=
  inferInstance

/-- A direct-oracle step may use any decidable equality on the full tuple domain. -/
theorem directOracle_run_with_instance
    {V E P C S Q K : Type}
    [DecidableEq V] [DecidableEq E] [DecidableEq P] [DecidableEq C]
    [DecidableEq S] [DecidableEq Q] [SampleableType K]
    (fullEq : DecidableEq (V × E × P × C × S × Q))
    (challenge d : V × E × P × C × S × Q)
    (cache : (KEM.combinerSpec V E P C S Q K).QueryCache) (hit : Bool) :
    (Scheme3ROSecurity.directOracle (HybridSecret := K) challenge d).run (cache, hit) =
      (letI : DecidableEq (V × E × P × C × S × Q) := fullEq
       do
         let (answer, nextCache) ←
           ((KEM.combinerSpec V E P C S Q K).randomOracle d).run cache
         pure (answer, (nextCache, hit || decide (d = challenge)))) := by
  have heq : fullEq = (tupleDecidableEq : DecidableEq (V × E × P × C × S × Q)) :=
    Subsingleton.elim _ _
  rw [heq]
  rfl

/-- A supported direct query preserves its answer, restricted cache, and hit flag. -/
theorem directOracle_supported_query
    [DecidableEq Domain] [fullEq : DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem768 mlkem768Encoding)]
    [DecidableEq (Ciphertext mlkem768 mlkem768Encoding)]
    (d challenge : Domain) (cache : (FullDomain →ₒ SharedSecret).QueryCache) (hit : Bool) :
    (fun z : SharedSecret × ((FullDomain →ₒ SharedSecret).QueryCache × Bool) =>
      (z.1, (restrictFullCache z.2.1, z.2.2))) <$>
      (Scheme3ROSecurity.directOracle (HybridSecret := SharedSecret)
        (forgetInput challenge) (forgetInput d)).run (cache, hit) =
    (fun z : SharedSecret × (Domain →ₒ SharedSecret).QueryCache =>
      (z.1, (z.2, hit || decide (d = challenge)))) <$>
      ((Domain →ₒ SharedSecret).randomOracle d).run (restrictFullCache cache) := by
  calc
    _ = (fun z : SharedSecret × (FullDomain →ₒ SharedSecret).QueryCache =>
        (z.1, (restrictFullCache z.2,
          hit || decide (forgetInput d = forgetInput challenge)))) <$>
        ((FullDomain →ₒ SharedSecret).randomOracle (forgetInput d)).run cache := by
      rw [directOracle_run_with_instance fullEq]
      simp only [bind_pure_comp, Functor.map_map]
    _ = _ := forget_query_coupling_hit d challenge cache hit

/-- The original tuple oracle and the restricted tuple oracle agree jointly on outputs and
restricted caches for any supported-query mixed program. -/
theorem embedSupported_run {X : Type} [DecidableEq Domain] [DecidableEq FullDomain]
    (body : OracleComp (unifSpec + (Domain →ₒ SharedSecret)) X)
    (cache : (FullDomain →ₒ SharedSecret).QueryCache) :
    Prod.map id restrictFullCache <$>
      (simulateQ (FullDomain →ₒ SharedSecret).romImpl (embedSupported body)).run cache =
    (simulateQ (Domain →ₒ SharedSecret).romImpl body).run (restrictFullCache cache) := by
  rw [embedSupported, OracleComp.simulateQ_mapLens]
  refine OracleComp.map_run_simulateQ_eq_of_query_map_eq
    _ _ restrictFullCache ?_ body cache
  intro t s
  cases t with
  | inl n =>
      simp only [QueryImpl.comapLens_apply, forgetLens, Sum.map_inl, id_eq, id_map]
      rw [roSim.run_apply_inl, roSim.run_apply_inl, Functor.map_map]
      rfl
  | inr d =>
      simpa only [QueryImpl.comapLens_apply, forgetLens, Sum.map_inr, id_map,
        OracleSpec.romImpl_apply_inr] using forget_query_coupling d s

/-- Forgetting the final cache gives the same supported-program output computation. -/
theorem embedSupported_run' {X : Type} [DecidableEq Domain] [DecidableEq FullDomain]
    (body : OracleComp (unifSpec + (Domain →ₒ SharedSecret)) X)
    (cache : (FullDomain →ₒ SharedSecret).QueryCache) :
    (simulateQ (FullDomain →ₒ SharedSecret).romImpl (embedSupported body)).run' cache =
      (simulateQ (Domain →ₒ SharedSecret).romImpl body).run' (restrictFullCache cache) := by
  have h := congrArg
    (fun p : ProbComp (X × (Domain →ₒ SharedSecret).QueryCache) => Prod.fst <$> p)
    (embedSupported_run body cache)
  have hf : (fun a : X × (FullDomain →ₒ SharedSecret).QueryCache =>
      (Prod.map id restrictFullCache a).1) = Prod.fst := by
    funext a
    cases a
    rfl
  rw [Functor.map_map, hf] at h
  exact h

/-- The byte packers for the restricted ERC-8441 tuple domain. -/
def packers : CombinerPackers (Vector UInt8 33)
    (EncapsulationKey mlkem768 mlkem768Encoding) (Vector UInt8 33)
    (Ciphertext mlkem768 mlkem768Encoding) (Vector UInt8 32) :=
  ⟨id, mlkem768EkPacker, id, mlkem768CtPacker, id⟩

/-- A whole mixed computation has the same result and restricted final cache when routed
through the byte oracle. Every direct query must already inhabit `Domain`; arbitrary byte
queries and unrestricted tuples are not covered. -/
theorem mixed_run_restricted {K X : Type} [SampleableType K] [DecidableEq Domain]
    (body : OracleComp (unifSpec + (Domain →ₒ K)) X)
    (cache : (ByteArray →ₒ K).QueryCache) :
    Prod.map id (ByteTupleROGame.restrictCache
      (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator))) <$>
        (simulateQ (ByteArray →ₒ K).romImpl
          (ByteTupleROGame.routeMixed
            (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator)) body)).run cache =
      (simulateQ (Domain →ₒ K).romImpl body).run
        (ByteTupleROGame.restrictCache
          (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator)) cache) :=
  ByteTupleROGame.mixed_run _
    (ByteTupleROGame.encodeCombiner_injective packers combinerPackers768_injOn_witness _) body cache

/-- A supported-query program has the same output and restricted final cache in the byte
oracle and the original tuple oracle whenever their initial restricted caches agree. -/
theorem supported_byte_full_run {X : Type} [DecidableEq Domain] [DecidableEq FullDomain]
    (body : OracleComp (unifSpec + (Domain →ₒ SharedSecret)) X)
    (byteCache : (ByteArray →ₒ SharedSecret).QueryCache)
    (fullCache : (FullDomain →ₒ SharedSecret).QueryCache)
    (hcache : ByteTupleROGame.restrictCache
      (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator)) byteCache =
        restrictFullCache fullCache) :
    Prod.map id (ByteTupleROGame.restrictCache
      (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator))) <$>
        (simulateQ (ByteArray →ₒ SharedSecret).romImpl
          (ByteTupleROGame.routeMixed
            (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator)) body)).run
              byteCache =
    Prod.map id restrictFullCache <$>
      (simulateQ (FullDomain →ₒ SharedSecret).romImpl (embedSupported body)).run fullCache := by
  rw [mixed_run_restricted, embedSupported_run, hcache]

/-- Starting from empty caches, byte routing and the original tuple oracle have equal output
laws for an adversary embedded from the exact supported-query domain. -/
theorem supported_byte_full_evalDist {X : Type} [DecidableEq Domain] [DecidableEq FullDomain]
    [MeasurableSpace X] (body : OracleComp (unifSpec + (Domain →ₒ SharedSecret)) X) :
    𝒟[(simulateQ (ByteArray →ₒ SharedSecret).romImpl
      (ByteTupleROGame.routeMixed
        (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator)) body)).run' ∅] =
    𝒟[(simulateQ (FullDomain →ₒ SharedSecret).romImpl (embedSupported body)).run' ∅] := by
  have he : ByteTupleROGame.restrictCache
      (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator))
      (∅ : (ByteArray →ₒ SharedSecret).QueryCache) =
      restrictFullCache (∅ : (FullDomain →ₒ SharedSecret).QueryCache) := by
    apply OracleSpec.QueryCache.ext
    intro d
    rfl
  have h := supported_byte_full_run body ∅ ∅ he
  have hh := congrArg
    (fun p : ProbComp (X × (Domain →ₒ SharedSecret).QueryCache) => Prod.fst <$> p) h
  have hb : (fun a : X × (ByteArray →ₒ SharedSecret).QueryCache =>
      (Prod.map id (ByteTupleROGame.restrictCache
        (ByteTupleROGame.encodeCombiner (wfE := mlkem768WellFormedEk)
          (wfC := mlkem768WellFormedCt) packers (asciiBytes domainSeparator))) a).1) =
      Prod.fst := by
    funext a
    cases a
    rfl
  have hf : (fun a : X × (FullDomain →ₒ SharedSecret).QueryCache =>
      (Prod.map id restrictFullCache a).1) = Prod.fst := by
    funext a
    cases a
    rfl
  rw [Functor.map_map, Functor.map_map, hb, hf] at hh
  exact congrArg (fun p : ProbComp X => 𝒟[p]) hh

/-- The output distribution agrees from empty caches for a complete restricted mixed body,
including arbitrarily adaptive public combiner queries represented in `Domain`. -/
theorem mixed_evalDist_restricted {K X : Type} [SampleableType K] [DecidableEq Domain]
    [MeasurableSpace X] (body : OracleComp (unifSpec + (Domain →ₒ K)) X) :
    𝒟[(simulateQ (ByteArray →ₒ K).romImpl
      (ByteTupleROGame.routeMixed
        (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator)) body)).run' ∅] =
    𝒟[(simulateQ (Domain →ₒ K).romImpl body).run' ∅] :=
  ByteTupleROGame.mixed_evalDist _
    (ByteTupleROGame.encodeCombiner_injective packers combinerPackers768_injOn_witness _) body

/-- Forward restricted public combiner queries, recording whether any equals the challenge.
Uniform sampling is forwarded unchanged. -/
noncomputable def trackedRestrictedImpl [DecidableEq Domain] (challenge : Domain) :
    QueryImpl (unifSpec + (Domain →ₒ SharedSecret))
      (StateT Bool (OracleComp (unifSpec + (Domain →ₒ SharedSecret)))) :=
  (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + (Domain →ₒ SharedSecret)))).liftTarget
    (StateT Bool (OracleComp (unifSpec + (Domain →ₒ SharedSecret)))) +
  (⟨fun d => StateT.mk fun hit => do
    let answer ← (unifSpec + (Domain →ₒ SharedSecret)).query (Sum.inr d)
    pure (answer, hit || decide (d = challenge))⟩ :
    QueryImpl (Domain →ₒ SharedSecret)
      (StateT Bool (OracleComp (unifSpec + (Domain →ₒ SharedSecret)))))

/-- The restricted lazy cache and the adversarial challenge-hit flag. -/
abbrev RestrictedTrackingState := (Domain →ₒ SharedSecret).QueryCache × Bool

/-- The full lazy cache and the adversarial challenge-hit flag. -/
abbrev FullTrackingState := (FullDomain →ₒ SharedSecret).QueryCache × Bool

/-- Forward sampling and answer supported public queries with a tracked lazy oracle. -/
noncomputable def restrictedTrackingImpl [DecidableEq Domain] (challenge : Domain) :
    QueryImpl (unifSpec + (Domain →ₒ SharedSecret))
      (StateT RestrictedTrackingState ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT RestrictedTrackingState ProbComp) +
    (⟨fun d => StateT.mk fun s =>
      (fun z => (z.1, (z.2, s.2 || decide (d = challenge)))) <$>
        ((Domain →ₒ SharedSecret).randomOracle d).run s.1⟩ :
      QueryImpl (Domain →ₒ SharedSecret) (StateT RestrictedTrackingState ProbComp))

/-- The nested tracked handler with the hit flag and lazy cache flattened together. -/
noncomputable def nestedTrackingImpl [DecidableEq Domain] (challenge : Domain) :
    QueryImpl (unifSpec + (Domain →ₒ SharedSecret))
      (StateT (Bool × (Domain →ₒ SharedSecret).QueryCache) ProbComp) :=
  ((Domain →ₒ SharedSecret).romImpl.mapStateTBase (trackedRestrictedImpl challenge)).flattenStateT

/-- Running the existing hit tracker under the lazy oracle agrees with the combined tracked
handler, including the final cache and flag. -/
theorem restrictedTracking_run_eq_nested [DecidableEq Domain] {X : Type}
    (challenge : Domain) (body : OracleComp (unifSpec + (Domain →ₒ SharedSecret)) X)
    (cache : (Domain →ₒ SharedSecret).QueryCache) (hit : Bool) :
    (simulateQ (Domain →ₒ SharedSecret).romImpl
      ((simulateQ (trackedRestrictedImpl challenge) body).run hit)).run cache =
    (fun z : X × RestrictedTrackingState => ((z.1, z.2.2), z.2.1)) <$>
      (simulateQ (restrictedTrackingImpl challenge) body).run (cache, hit) := by
  let swap : Bool × (Domain →ₒ SharedSecret).QueryCache → RestrictedTrackingState :=
    fun s => (s.2, s.1)
  have hp :
      Prod.map id swap <$>
        (simulateQ (nestedTrackingImpl challenge) body).run (hit, cache) =
      (simulateQ (restrictedTrackingImpl challenge) body).run (cache, hit) := by
    refine OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ swap ?_ body (hit, cache)
    intro t s
    rcases s with ⟨hit, cache⟩
    cases t with
    | inl n =>
        simp only [nestedTrackingImpl, QueryImpl.flattenStateT_mapStateTBase_apply_run,
          trackedRestrictedImpl, restrictedTrackingImpl, QueryImpl.add_apply_inl,
          QueryImpl.liftTarget_apply_run, QueryImpl.ofLift_apply, simulateQ_map,
          QueryImpl.simulateQ_add_liftM_query_left, StateT.run_map, Functor.map_map, swap,
          unifFwdImpl, Prod.map_apply, id_eq]
    | inr d =>
        rw [show (nestedTrackingImpl challenge (Sum.inr d)).run (hit, cache) =
          (fun y : (SharedSecret × Bool) × (Domain →ₒ SharedSecret).QueryCache =>
            (y.1.1, (y.1.2, y.2))) <$>
              (simulateQ (Domain →ₒ SharedSecret).romImpl
                ((trackedRestrictedImpl challenge (Sum.inr d)).run hit)).run cache by
          exact QueryImpl.flattenStateT_mapStateTBase_apply_run _ _ _ _ _]
        simp only [trackedRestrictedImpl, restrictedTrackingImpl, QueryImpl.add_apply_inr,
          StateT.run, StateT.mk, bind_pure_comp, simulateQ_map, simulateQ_spec_query,
          Functor.map_map, Prod.map_apply, id_eq, swap]
        change (fun a : (SharedSecret × Bool) × (Domain →ₒ SharedSecret).QueryCache =>
          (a.1.1, a.2, a.1.2)) <$>
          (((fun a : SharedSecret => (a, hit || decide (d = challenge))) <$>
            ((Domain →ₒ SharedSecret).randomOracle d)).run cache) = _
        rw [StateT.run_map, Functor.map_map]
        rfl
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT]
  have h := congrArg
    (fun p : ProbComp (X × RestrictedTrackingState) =>
      (fun z => ((z.1, z.2.2), z.2.1)) <$> p) hp
  simpa only [Functor.map_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, swap,
    nestedTrackingImpl] using h

/-- The shared lazy oracle used by the original post-announcement adversary runner. -/
noncomputable def fullTrackingImpl
    [DecidableEq (EncapsulationKey mlkem768 mlkem768Encoding)]
    [DecidableEq (Ciphertext mlkem768 mlkem768Encoding)] (challenge : Domain) :
    QueryImpl (unifSpec + (FullDomain →ₒ SharedSecret))
      (StateT FullTrackingState ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT FullTrackingState ProbComp) +
    Scheme3ROSecurity.directOracle (HybridSecret := SharedSecret) (forgetInput challenge)

/-- An adaptive supported-query run preserves its answer, restricted final cache, and hit flag. -/
theorem supported_tracking_run [DecidableEq Domain] [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem768 mlkem768Encoding)]
    [DecidableEq (Ciphertext mlkem768 mlkem768Encoding)]
    {X : Type} (challenge : Domain)
    (body : OracleComp (unifSpec + (Domain →ₒ SharedSecret)) X)
    (cache : (FullDomain →ₒ SharedSecret).QueryCache) (hit : Bool) :
    Prod.map id (fun s : FullTrackingState => (restrictFullCache s.1, s.2)) <$>
      (simulateQ (fullTrackingImpl challenge) (embedSupported body)).run (cache, hit) =
    (simulateQ (restrictedTrackingImpl challenge) body).run (restrictFullCache cache, hit) := by
  rw [embedSupported, OracleComp.simulateQ_mapLens]
  refine OracleComp.map_run_simulateQ_eq_of_query_map_eq
    _ _ (fun s : FullTrackingState => (restrictFullCache s.1, s.2)) ?_ body (cache, hit)
  intro t s
  rcases s with ⟨cache, hit⟩
  cases t with
  | inl n =>
      simp only [QueryImpl.comapLens_apply, forgetLens, Sum.map_inl, id_eq, id_map,
        fullTrackingImpl, restrictedTrackingImpl, QueryImpl.add_apply_inl]
      exact QueryImpl.run_liftTarget_map_eq (QueryImpl.ofLift unifSpec ProbComp)
        (fun s : FullTrackingState => (restrictFullCache s.1, s.2)) n (cache, hit)
  | inr d =>
      have hp : (Prod.map id (fun s : FullTrackingState => (restrictFullCache s.1, s.2)) :
          SharedSecret × FullTrackingState → SharedSecret × RestrictedTrackingState) =
          fun z => (z.1, (restrictFullCache z.2.1, z.2.2)) := by
        funext z
        rcases z with ⟨a, c, b⟩
        rfl
      simpa only [QueryImpl.comapLens_apply, forgetLens, Sum.map_inr, id_map,
        fullTrackingImpl, restrictedTrackingImpl, QueryImpl.add_apply_inr, QueryImpl.mk_apply,
        StateT.run, StateT.mk, hp] using directOracle_supported_query d challenge cache hit

/-- Projecting the adversary's guess to the recipient-bit verdict preserves the tracked cache
and hit flag as well. -/
theorem supported_tracking_run_verdict [DecidableEq Domain] [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem768 mlkem768Encoding)]
    [DecidableEq (Ciphertext mlkem768 mlkem768Encoding)]
    (challenge : Domain) (b : Bool)
    (body : OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool)
    (cache : (FullDomain →ₒ SharedSecret).QueryCache) (hit : Bool) :
    (fun z : Bool × FullTrackingState =>
      (b == z.1, (restrictFullCache z.2.1, z.2.2))) <$>
      (simulateQ (fullTrackingImpl challenge) (embedSupported body)).run (cache, hit) =
    (fun z : Bool × RestrictedTrackingState => (b == z.1, z.2)) <$>
      (simulateQ (restrictedTrackingImpl challenge) body).run (restrictFullCache cache, hit) := by
  have h := congrArg
    (fun p : ProbComp (Bool × RestrictedTrackingState) =>
      (fun z => (b == z.1, z.2)) <$> p)
    (supported_tracking_run challenge body cache hit)
  simpa only [Functor.map_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq] using h

/-- The original post-announcement runner agrees with the restricted tracked-RO run for an
adversary embedded from `Domain`, including its final cache and challenge-hit flag. -/
theorem runAdversary_embedSupported
    {SpendingPub ViewTag Address : Type}
    [DecidableEq Domain] [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem768 mlkem768Encoding)]
    [DecidableEq (Ciphertext mlkem768 mlkem768Encoding)]
    (challenge : Domain)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem768 mlkem768Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool)
    (m₀ m₁ : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
      (EncapsulationKey mlkem768 mlkem768Encoding))
    (ann : Scheme3Announcement (Vector UInt8 33)
      (Ciphertext mlkem768 mlkem768Encoding) ViewTag Address)
    (cache : (FullDomain →ₒ SharedSecret).QueryCache) (hit : Bool) :
    Prod.map id (fun s : FullTrackingState => (restrictFullCache s.1, s.2)) <$>
      Scheme3ROSecurity.runAdversary (forgetInput challenge) (embedSupportedAdversary adv)
        m₀ m₁ ann (cache, hit) =
    (simulateQ (restrictedTrackingImpl challenge) (adv m₀ m₁ ann)).run
      (restrictFullCache cache, hit) :=
  supported_tracking_run challenge (adv m₀ m₁ ann) cache hit

/-- One honest challenge query followed by a possibly adaptive restricted adversary. The
adversary receives the challenge secret through its continuation, and the result includes its
verdict and whether it queried the challenge. Both phases use the same outer oracle. -/
noncomputable def restrictedChallengeBody [DecidableEq Domain] (challenge : Domain) (b : Bool)
    (adversary : SharedSecret → OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    OracleComp (unifSpec + (Domain →ₒ SharedSecret)) (Bool × Bool) := do
  let secret ← (unifSpec + (Domain →ₒ SharedSecret)).query (Sum.inr challenge)
  let (guess, hit) ← (simulateQ (trackedRestrictedImpl challenge) (adversary secret)).run false
  pure (b == guess, hit)

/-- The honest restricted query seeds the same lazy cache later used by the tracked adversary. -/
theorem restrictedChallengeBody_run [DecidableEq Domain] (challenge : Domain) (b : Bool)
    (adversary : SharedSecret → OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool)
    (cache : (Domain →ₒ SharedSecret).QueryCache) :
    (simulateQ (Domain →ₒ SharedSecret).romImpl
      (restrictedChallengeBody challenge b adversary)).run cache =
    (do
      let (secret, cache) ← ((Domain →ₒ SharedSecret).randomOracle challenge).run cache
      let (guess, state) ← (simulateQ (restrictedTrackingImpl challenge)
        (adversary secret)).run (cache, false)
      pure ((b == guess, state.2), state.1)) := by
  simp only [restrictedChallengeBody, simulateQ_bind, simulateQ_pure, simulateQ_spec_query,
    OracleSpec.romImpl_apply_inr, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind,
    restrictedTracking_run_eq_nested, map_eq_bind_pure_comp, Function.comp_apply]
  apply bind_congr
  intro p
  cases p
  apply bind_congr
  intro z
  cases z
  rfl

/-- The tracked supported challenge run agrees with a full-domain challenge and the embedded
adaptive adversary, from any full-domain initial cache. -/
theorem restrictedChallengeBody_run_full [DecidableEq Domain] [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem768 mlkem768Encoding)]
    [DecidableEq (Ciphertext mlkem768 mlkem768Encoding)]
    (challenge : Domain) (b : Bool)
    (adversary : SharedSecret → OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool)
    (cache : (FullDomain →ₒ SharedSecret).QueryCache) :
    (simulateQ (Domain →ₒ SharedSecret).romImpl
      (restrictedChallengeBody challenge b adversary)).run' (restrictFullCache cache) =
    (do
      let (secret, nextCache) ←
        ((FullDomain →ₒ SharedSecret).randomOracle (forgetInput challenge)).run cache
      let (guess, state) ← (simulateQ (fullTrackingImpl challenge)
        (embedSupported (adversary secret))).run (nextCache, false)
      pure (b == guess, state.2)) := by
  rw [StateT.run'_eq, restrictedChallengeBody_run, ← forget_query_coupling challenge cache]
  simp only [map_bind, map_pure, bind_map_left]
  apply bind_congr
  intro p
  rcases p with ⟨secret, nextCache⟩
  have h := supported_tracking_run_verdict challenge b (adversary secret) nextCache false
  have hh := congrArg (fun q : ProbComp (Bool × RestrictedTrackingState) =>
    (fun z => (z.1, z.2.2)) <$> q) h
  simp only [Functor.map_map] at hh
  simpa only [map_eq_bind_pure_comp, Function.comp_def, Prod.map_apply, id_eq] using hh.symm

/-- The single challenge and all adaptive public queries route through one byte-oracle cache,
with the same verdict-and-hit distribution as the restricted tuple-oracle computation. -/
theorem restrictedChallengeBody_evalDist [DecidableEq Domain] (challenge : Domain) (b : Bool)
    (adversary : SharedSecret → OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    𝒟[(simulateQ (ByteArray →ₒ SharedSecret).romImpl
      (ByteTupleROGame.routeMixed
        (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator))
        (restrictedChallengeBody challenge b adversary))).run' ∅] =
    𝒟[(simulateQ (Domain →ₒ SharedSecret).romImpl
      (restrictedChallengeBody challenge b adversary)).run' ∅] :=
  mixed_evalDist_restricted (restrictedChallengeBody challenge b adversary)

/-- The tracked honest-challenge and adaptive supported-query body has the same verdict and
hit law when its queries are interpreted by the byte oracle or by the original tuple oracle. -/
theorem supported_challenge_byte_full_evalDist
    [DecidableEq Domain] [DecidableEq FullDomain] (challenge : Domain) (b : Bool)
    (adversary : SharedSecret → OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    𝒟[(simulateQ (ByteArray →ₒ SharedSecret).romImpl
      (ByteTupleROGame.routeMixed
        (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator))
        (restrictedChallengeBody challenge b adversary))).run' ∅] =
    𝒟[(simulateQ (FullDomain →ₒ SharedSecret).romImpl
      (embedSupported (restrictedChallengeBody challenge b adversary))).run' ∅] :=
  supported_byte_full_evalDist (restrictedChallengeBody challenge b adversary)

/-- A single encoded challenge query to an empty byte-oracle cache supplies a fresh uniform
secret to any continuation that does not make further oracle queries. This is the local
challenge step, not an identification of the complete passive experiment. -/
theorem byte_challenge_fresh {K X : Type} [SampleableType K]
    (challenge : Domain) (continuation : K → ProbComp X) :
    (do
      let (secret, _) ← ((ByteArray →ₒ K).randomOracle
        (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator) challenge)).run ∅
      continuation secret) =
    (($ᵗ K : ProbComp K) >>= continuation) := by
  simp only [randomOracle.run_eq, KEM.empty_cache_apply, bind_assoc, pure_bind]

/-- For an embedded adversary, an encoded byte-oracle challenge followed by the existing
adversary runner has the same computation as a fresh secret followed by the original adversary.
The supplied tuple state is unchanged; relating it to the byte cache is a separate obligation. -/
theorem byte_challenge_run_embed
    {SpendingPub ViewTag Address : Type}
    (challenge : Domain)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding))
      (Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem768 mlkem768Encoding)
        ViewTag Address))
    (m₀ m₁ : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
      (EncapsulationKey mlkem768 mlkem768Encoding))
    (ann : SharedSecret → Scheme3Announcement (Vector UInt8 33)
      (Ciphertext mlkem768 mlkem768Encoding) ViewTag Address)
    (initial : SharedSecret → Scheme3ROSecurity.State
      (ViewingPub := Vector UInt8 33)
      (EncapsulationKey := EncapsulationKey mlkem768 mlkem768Encoding)
      (EphemeralPub := Vector UInt8 33)
      (KemCiphertext := Ciphertext mlkem768 mlkem768Encoding)
      (EcdhSecret := Vector UInt8 32) (KemSecret := SharedSecret)
      (HybridSecret := SharedSecret)) :
    (do
      let (secret, _) ← ((ByteArray →ₒ SharedSecret).randomOracle
        (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator) challenge)).run ∅
      Scheme3ROSecurity.runAdversary
        (challenge.1, challenge.2.1.val, challenge.2.2.1, challenge.2.2.2.1.val,
          challenge.2.2.2.2.1, challenge.2.2.2.2.2)
        (Scheme3ROSecurity.embed adv) m₀ m₁ (ann secret) (initial secret)) =
    (($ᵗ SharedSecret : ProbComp SharedSecret) >>= fun secret =>
      (fun z => (z, initial secret)) <$> adv m₀ m₁ (ann secret)) := by
  calc
    _ = (($ᵗ SharedSecret : ProbComp SharedSecret) >>= fun secret =>
        Scheme3ROSecurity.runAdversary
          (challenge.1, challenge.2.1.val, challenge.2.2.1, challenge.2.2.2.1.val,
            challenge.2.2.2.2.1, challenge.2.2.2.2.2)
          (Scheme3ROSecurity.embed adv) m₀ m₁ (ann secret) (initial secret)) :=
      byte_challenge_fresh challenge _
    _ = _ := by
      apply bind_congr
      intro secret
      exact Scheme3ROSecurity.runAdversary_embed _ adv m₀ m₁ (ann secret) (initial secret)

/-- For the conservative no-query embedding, a fresh byte-oracle answer can be used as
the constant combiner in the actual fixed-function announcement experiment. Its verdict law
is that of the shared-oracle real experiment. The byte query input is an arbitrary restricted
tuple, not the honest challenge tuple; equivalence relies on the absence of public queries. -/
theorem byte_sampled_constant_announcement_evalDist
    {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq ViewTag] [DecidableEq Address]
    (challenge : Domain)
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewingPublicOfSecret : ViewingSecret → Vector UInt8 33)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem768 mlkem768Encoding → EncapsulationKey mlkem768 mlkem768Encoding)
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding))
      (Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem768 mlkem768Encoding)
        ViewTag Address)) :
    𝒟[(do
      let (secret, _) ← ((ByteArray →ₒ SharedSecret).randomOracle
        (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator) challenge)).run ∅
      (StealthScheme.scheme3
        (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem768KEM viewingPublicOfSecret
          encapsulationPublicOfSecret (fun _ => secret)) viewTag stealthAddress).UnlinkExp adv)] =
    𝒟[Prod.fst <$> Scheme3ROSecurity.experiment spendingPubGen ecdhKem mlkem768KEM
      viewTag stealthAddress (Scheme3ROSecurity.embed adv) true] := by
  rw [byte_challenge_fresh challenge (fun secret =>
    (StealthScheme.scheme3
      (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem768KEM viewingPublicOfSecret
        encapsulationPublicOfSecret (fun _ => secret)) viewTag stealthAddress).UnlinkExp adv)]
  exact Scheme3ROSecurityJoin.announcement_sampled_constant_eq_lazy spendingPubGen ecdhKem
    mlkem768KEM viewingPublicOfSecret encapsulationPublicOfSecret viewTag stealthAddress adv

/-- The conservative no-query byte experiment also agrees with the verdict projected from the
actual oracle-aware announcement experiment. This theorem does not cover public RO queries. -/
theorem byte_sampled_constant_oracle_announcement_evalDist
    {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq ViewTag] [DecidableEq Address]
    (challenge : Domain)
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewingPublicOfSecret : ViewingSecret → Vector UInt8 33)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem768 mlkem768Encoding → EncapsulationKey mlkem768 mlkem768Encoding)
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding))
      (Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem768 mlkem768Encoding)
        ViewTag Address)) :
    𝒟[(do
      let (secret, _) ← ((ByteArray →ₒ SharedSecret).randomOracle
        (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator) challenge)).run ∅
      (StealthScheme.scheme3
        (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem768KEM viewingPublicOfSecret
          encapsulationPublicOfSecret (fun _ => secret)) viewTag stealthAddress).UnlinkExp adv)] =
    𝒟[(fun result => (result.map Prod.fst).getD false) <$>
      Scheme3ROSecurityJoin.oracleAnnouncementExperiment spendingPubGen ecdhKem mlkem768KEM
        viewingPublicOfSecret encapsulationPublicOfSecret viewTag stealthAddress
        (Scheme3ROSecurity.embed adv)] := by
  rw [Scheme3ROSecurityJoin.oracleAnnouncementExperiment_eq_real]
  simpa only [Functor.map_map, Function.comp_def, Option.map_some, Option.getD_some] using
    byte_sampled_constant_announcement_evalDist challenge spendingPubGen ecdhKem
      viewingPublicOfSecret encapsulationPublicOfSecret viewTag stealthAddress adv

/-- On well-formed ML-KEM components the routed input has the exact ERC-8441 field order,
without truncating or padding either component. -/
theorem encode_combiner_bytes
    (v : Vector UInt8 33)
    (e : EncapsulationKey mlkem768 mlkem768Encoding)
    (p : Vector UInt8 33)
    (c : Ciphertext mlkem768 mlkem768Encoding)
    (s : Vector UInt8 32) (q : SharedSecret)
    (he : e ∈ mlkem768WellFormedEk) (hc : c ∈ mlkem768WellFormedCt) :
    ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator)
        (v, ⟨e, he⟩, p, ⟨c, hc⟩, s, q) =
      asciiBytes domainSeparator ++ vecToByteArray s ++ vecToByteArray q ++
        vecToByteArray p ++ ByteArray.append c.uEncoded c.vEncoded ++
        vecToByteArray v ++ ByteArray.append e.tHatEncoded (vecToByteArray e.rho) := by
  change asciiBytes domainSeparator ++ vecToByteArray s ++ vecToByteArray q ++
      vecToByteArray p ++ vecToByteArray (mlkem768CtPacker c) ++ vecToByteArray v ++
      vecToByteArray (mlkem768EkPacker e) = _
  rw [mlkem768CtPacker_bytes c hc, mlkem768EkPacker_bytes e he]

/-- Both recipient keys in the actual setup are size-correct on its support. This gives
honest challenge-key support, but imposes no restriction on adversarial oracle queries. -/
theorem recipientSetup_mlkem_well_formed
    {SpendingPub ViewingPub ViewingSecret EphemeralPub EcdhSecret : Type}
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (m₀ m₁ : Scheme3MetaAddress SpendingPub ViewingPub
      (EncapsulationKey mlkem768 mlkem768Encoding))
    (h : (m₀, m₁) ∈ support
      (Scheme3ROSecurity.recipientSetup spendingPubGen ecdhKem mlkem768KEM)) :
    m₀.encapsulationKey ∈ mlkem768WellFormedEk ∧
      m₁.encapsulationKey ∈ mlkem768WellFormedEk := by
  simp only [Scheme3ROSecurity.recipientSetup, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff, exists_prop] at h
  obtain ⟨sp₀, _, e₀, _, p₀, hp₀, sp₁, _, e₁, _, p₁, hp₁, h⟩ := h
  have h₀ := congrArg (fun p => p.1.encapsulationKey) h
  have h₁ := congrArg (fun p => p.2.encapsulationKey) h
  rw [h₀, h₁]
  exact ⟨(mlkem768KEM_keygen_support_wf p₀.1 p₀.2 hp₀).1,
    (mlkem768KEM_keygen_support_wf p₁.1 p₁.2 hp₁).1⟩

/-- An honest challenge generated after recipient setup belongs to the exact restricted domain.
The actual component secret and the fixed-width viewing and ephemeral values are preserved. -/
theorem honest_challenge_in_domain
    {SpendingPub ViewingSecret : Type}
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (m₀ m₁ : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
      (EncapsulationKey mlkem768 mlkem768Encoding))
    (b : Bool) (ephemeral : Vector UInt8 33) (ecSecret : Vector UInt8 32)
    (ct : Ciphertext mlkem768 mlkem768Encoding) (pqSecret : SharedSecret)
    (hsetup : (m₀, m₁) ∈ support
      (Scheme3ROSecurity.recipientSetup spendingPubGen ecdhKem mlkem768KEM))
    (hct : (ct, pqSecret) ∈ support
      (mlkem768KEM.encaps (if b then m₁.encapsulationKey else m₀.encapsulationKey))) :
    ∃ d : Domain, forgetInput d =
      ((if b then m₁.viewingPub else m₀.viewingPub),
        (if b then m₁.encapsulationKey else m₀.encapsulationKey),
        ephemeral, ct, ecSecret, pqSecret) := by
  have hs := recipientSetup_mlkem_well_formed spendingPubGen ecdhKem m₀ m₁ hsetup
  have he : (if b then m₁.encapsulationKey else m₀.encapsulationKey) ∈ mlkem768WellFormedEk := by
    cases b
    · simpa only [Bool.false_eq_true, ↓reduceIte] using hs.1
    · simpa only [↓reduceIte] using hs.2
  have hc := mlkem768KEM_encaps_support_wf
    (if b then m₁.encapsulationKey else m₀.encapsulationKey) ct pqSecret hct
  exact ⟨((if b then m₁.viewingPub else m₀.viewingPub), ⟨_, he⟩,
    ephemeral, ⟨ct, hc⟩, ecSecret, pqSecret), rfl⟩

/-- The actual setup, recipient bit, and both component encapsulations before the combiner. -/
abbrev HonestPrefix (SpendingPub : Type) :=
  Scheme3MetaAddress SpendingPub (Vector UInt8 33)
      (EncapsulationKey mlkem768 mlkem768Encoding) ×
    Scheme3MetaAddress SpendingPub (Vector UInt8 33)
      (EncapsulationKey mlkem768 mlkem768Encoding) ×
    Bool × (Vector UInt8 33 × Vector UInt8 32) ×
      (Ciphertext mlkem768 mlkem768Encoding × SharedSecret)

/-- Sample the honest pre-combiner prefix in the same order as the passive experiment. -/
noncomputable def honestPrefix {SpendingPub ViewingSecret : Type}
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32)) :
    ProbComp (HonestPrefix SpendingPub) := do
  let (m₀, m₁) ← Scheme3ROSecurity.recipientSetup spendingPubGen ecdhKem mlkem768KEM
  let b ← ($ᵗ Bool : ProbComp Bool)
  let m := if b then m₁ else m₀
  let ec ← ecdhKem.encaps m.viewingPub
  let pq ← mlkem768KEM.encaps m.encapsulationKey
  pure (m₀, m₁, b, ec, pq)

/-- The combiner tuple selected by an honest pre-combiner prefix. -/
def honestPrefixInput {SpendingPub : Type} (p : HonestPrefix SpendingPub) : FullDomain :=
  ((if p.2.2.1 then p.2.1 else p.1).viewingPub,
    (if p.2.2.1 then p.2.1 else p.1).encapsulationKey,
    p.2.2.2.1.1, p.2.2.2.2.1, p.2.2.2.1.2, p.2.2.2.2.2)

/-- Every supported honest prefix supplies a query in the restricted combiner domain. -/
theorem honestPrefix_input_in_domain {SpendingPub ViewingSecret : Type}
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (p : HonestPrefix SpendingPub) (hp : p ∈ support (honestPrefix spendingPubGen ecdhKem)) :
    ∃ d : Domain, forgetInput d = honestPrefixInput p := by
  unfold honestPrefix at hp
  obtain ⟨ms, hsetup, hp⟩ := mem_support_bind_peel _ _ hp
  rcases ms with ⟨m₀, m₁⟩
  obtain ⟨b, _, hp⟩ := mem_support_bind_peel _ _ hp
  obtain ⟨ec, _, hp⟩ := mem_support_bind_peel _ _ hp
  obtain ⟨pq, hpq, hp⟩ := mem_support_bind_peel _ _ hp
  have heq := eq_of_mem_support_pure _ hp
  rw [heq]
  cases b
  · exact honest_challenge_in_domain spendingPubGen ecdhKem m₀ m₁ false
      ec.1 ec.2 pq.1 pq.2 hsetup hpq
  · exact honest_challenge_in_domain spendingPubGen ecdhKem m₀ m₁ true
      ec.1 ec.2 pq.1 pq.2 hsetup hpq

/-- The full tracking handler is the handler used by the original adversary runner. -/
theorem fullTrackingImpl_run_eq_adversary
    {SpendingPub ViewTag Address : Type}
    [DecidableEq (EncapsulationKey mlkem768 mlkem768Encoding)]
    [DecidableEq (Ciphertext mlkem768 mlkem768Encoding)]
    (challenge : Domain)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem768 mlkem768Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool)
    (m₀ m₁ : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
      (EncapsulationKey mlkem768 mlkem768Encoding))
    (ann : Scheme3Announcement (Vector UInt8 33)
      (Ciphertext mlkem768 mlkem768Encoding) ViewTag Address)
    (cache : (FullDomain →ₒ SharedSecret).QueryCache) (hit : Bool) :
    (simulateQ (fullTrackingImpl challenge) (embedSupported (adv m₀ m₁ ann))).run
        (cache, hit) =
      Scheme3ROSecurity.runAdversary (forgetInput challenge) (embedSupportedAdversary adv)
        m₀ m₁ ann (cache, hit) := rfl

/-- The tracked honest challenge and adversary for one sampled prefix and supported input. -/
noncomputable def prefixAnnouncementBody {SpendingPub ViewTag Address : Type}
    [DecidableEq Domain] (p : HonestPrefix SpendingPub) (challenge : Domain)
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem768 mlkem768Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    OracleComp (unifSpec + (Domain →ₒ SharedSecret)) (Bool × Bool) :=
  let m₀ := p.1
  let m₁ := p.2.1
  let b := p.2.2.1
  let ec := p.2.2.2.1
  let pq := p.2.2.2.2
  let m := if b then m₁ else m₀
  restrictedChallengeBody challenge b fun secret =>
    adv m₀ m₁ (⟨ec.1, pq.1⟩, (viewTag secret, stealthAddress m.spendingPub secret))

/-- For a fixed supported honest input, the embedded tracked body is the original adversary
runner seeded by the same challenge query. -/
theorem prefixAnnouncementBody_run_full {SpendingPub ViewTag Address : Type}
    [DecidableEq Domain] [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem768 mlkem768Encoding)]
    [DecidableEq (Ciphertext mlkem768 mlkem768Encoding)]
    (p : HonestPrefix SpendingPub) (challenge : Domain)
    (hchallenge : forgetInput challenge = honestPrefixInput p)
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem768 mlkem768Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    (simulateQ (FullDomain →ₒ SharedSecret).romImpl
      (embedSupported (prefixAnnouncementBody p challenge viewTag stealthAddress adv))).run' ∅ =
    (do
      let (secret, cache) ←
        ((FullDomain →ₒ SharedSecret).randomOracle (honestPrefixInput p)).run ∅
      let m := if p.2.2.1 then p.2.1 else p.1
      let ann : Scheme3Announcement (Vector UInt8 33)
          (Ciphertext mlkem768 mlkem768Encoding) ViewTag Address :=
        (⟨p.2.2.2.1.1, p.2.2.2.2.1⟩,
          (viewTag secret, stealthAddress m.spendingPub secret))
      let (guess, state) ← Scheme3ROSecurity.runAdversary (honestPrefixInput p)
        (embedSupportedAdversary adv) p.1 p.2.1 ann (cache, false)
      pure (p.2.2.1 == guess, state.2)) := by
  rw [embedSupported_run']
  change (simulateQ (Domain →ₒ SharedSecret).romImpl
    (restrictedChallengeBody challenge p.2.2.1 _)).run'
      (restrictFullCache (∅ : (FullDomain →ₒ SharedSecret).QueryCache)) = _
  rw [restrictedChallengeBody_run_full]
  simp only [fullTrackingImpl_run_eq_adversary, hchallenge]
  rw [hchallenge]

/-- The supported-query byte-oracle announcement experiment. The `none` branch handles
off-support prefixes without assigning them a false well-formedness proof. The honest
challenge and every adversarial query share one lazy byte-oracle cache. -/
noncomputable def byteAnnouncementExperiment {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq Domain]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem768 mlkem768Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    ProbComp (Option (Bool × Bool)) := by
  classical
  exact do
    let p ← honestPrefix spendingPubGen ecdhKem
    if h : ∃ d : Domain, forgetInput d = honestPrefixInput p then
      let challenge := Classical.choose h
      let body := prefixAnnouncementBody p challenge viewTag stealthAddress adv
      let result ← (simulateQ (ByteArray →ₒ SharedSecret).romImpl
        (ByteTupleROGame.routeMixed
          (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator)) body)).run' ∅
      pure (some result)
    else
      pure none

/-- The same supported prefix and tracked body interpreted through the original tuple oracle. -/
noncomputable def fullTupleAnnouncementExperiment
    {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq Domain] [DecidableEq FullDomain]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem768 mlkem768Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    ProbComp (Option (Bool × Bool)) := by
  classical
  exact do
    let p ← honestPrefix spendingPubGen ecdhKem
    if h : ∃ d : Domain, forgetInput d = honestPrefixInput p then
      let body := prefixAnnouncementBody p (Classical.choose h) viewTag stealthAddress adv
      let result ← (simulateQ (FullDomain →ₒ SharedSecret).romImpl
        (embedSupported body)).run' ∅
      pure (some result)
    else
      pure none

/-- The original shared-oracle continuation after an honest sampled prefix. -/
noncomputable def realPrefixContinuation {SpendingPub ViewTag Address : Type}
    [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem768 mlkem768Encoding)]
    [DecidableEq (Ciphertext mlkem768 mlkem768Encoding)]
    (p : HonestPrefix SpendingPub)
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem768 mlkem768Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) : ProbComp (Bool × Bool) := do
  let (secret, cache) ←
    ((FullDomain →ₒ SharedSecret).randomOracle (honestPrefixInput p)).run ∅
  let m := if p.2.2.1 then p.2.1 else p.1
  let ann : Scheme3Announcement (Vector UInt8 33)
      (Ciphertext mlkem768 mlkem768Encoding) ViewTag Address :=
    (⟨p.2.2.2.1.1, p.2.2.2.2.1⟩,
      (viewTag secret, stealthAddress m.spendingPub secret))
  let (guess, state) ← Scheme3ROSecurity.runAdversary (honestPrefixInput p)
    (embedSupportedAdversary adv) p.1 p.2.1 ann (cache, false)
  pure (p.2.2.1 == guess, state.2)

/-- On honest-prefix support the tuple-side experiment is the original shared-oracle
continuation, with the missing-input branch unreachable. -/
theorem fullTupleAnnouncement_eq_prefixReal
    {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq Domain] [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem768 mlkem768Encoding)]
    [DecidableEq (Ciphertext mlkem768 mlkem768Encoding)]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem768 mlkem768Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    fullTupleAnnouncementExperiment spendingPubGen ecdhKem viewTag stealthAddress adv =
      (do
        let p ← honestPrefix spendingPubGen ecdhKem
        let result ← realPrefixContinuation p viewTag stealthAddress adv
        pure (some result)) := by
  classical
  unfold fullTupleAnnouncementExperiment
  refine bind_congr_of_forall_mem_support _ ?_
  intro p hp
  have h := honestPrefix_input_in_domain spendingPubGen ecdhKem p hp
  simp only [dite_eq_left h]
  rw [prefixAnnouncementBody_run_full p (Classical.choose h) (Classical.choose_spec h)]
  rfl

/-- Sampling the honest prefix and running its shared-oracle continuation is the original
real experiment, with the same component-generated equality on full tuple inputs. -/
theorem realPrefix_eq_experiment
    {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq Domain] [fullEq : DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem768 mlkem768Encoding)]
    [DecidableEq (Ciphertext mlkem768 mlkem768Encoding)]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem768 mlkem768Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    (do
      let p ← honestPrefix spendingPubGen ecdhKem
      realPrefixContinuation p viewTag stealthAddress adv) =
    Scheme3ROSecurity.experiment spendingPubGen ecdhKem mlkem768KEM viewTag stealthAddress
      (embedSupportedAdversary adv) true := by
  let canonical : DecidableEq FullDomain := tupleDecidableEq
    (V := Vector UInt8 33) (E := EncapsulationKey mlkem768 mlkem768Encoding)
    (P := Vector UInt8 33) (C := Ciphertext mlkem768 mlkem768Encoding)
    (S := Vector UInt8 32) (Q := SharedSecret)
  have heq : fullEq = canonical := Subsingleton.elim _ _
  rw [heq]
  simp only [honestPrefix, Scheme3ROSecurity.recipientSetup, realPrefixContinuation,
    Scheme3ROSecurity.experiment, honestPrefixInput, bind_assoc, pure_bind, ↓reduceIte]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
  rfl

/-- The tuple-side announcement experiment is exactly the original real experiment with its
successful result wrapped in `some`. -/
theorem fullTupleAnnouncement_eq_real
    {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq Domain] [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem768 mlkem768Encoding)]
    [DecidableEq (Ciphertext mlkem768 mlkem768Encoding)]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem768 mlkem768Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    fullTupleAnnouncementExperiment spendingPubGen ecdhKem viewTag stealthAddress adv =
      some <$> Scheme3ROSecurity.experiment spendingPubGen ecdhKem mlkem768KEM
        viewTag stealthAddress (embedSupportedAdversary adv) true := by
  rw [fullTupleAnnouncement_eq_prefixReal,
    ← realPrefix_eq_experiment spendingPubGen ecdhKem viewTag stealthAddress adv]
  simp only [map_eq_bind_pure_comp, bind_assoc]
  apply bind_congr
  intro p
  apply bind_congr
  intro result
  rfl

/-- Adding the successful-announcement constructor preserves supported byte transport. -/
theorem supported_byte_full_some_evalDist [DecidableEq Domain] [DecidableEq FullDomain]
    (body : OracleComp (unifSpec + (Domain →ₒ SharedSecret)) (Bool × Bool)) :
    𝒟[some <$> (simulateQ (ByteArray →ₒ SharedSecret).romImpl
      (ByteTupleROGame.routeMixed
        (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator)) body)).run' ∅] =
    𝒟[some <$> (simulateQ (FullDomain →ₒ SharedSecret).romImpl
      (embedSupported body)).run' ∅] :=
  (EvalDistEq.map_congr some
    (EvalDistEq.of_evalDist_eq (supported_byte_full_evalDist body))).evalDist_eq

/-- Routing the complete supported-prefix experiment through bytes preserves its output law
relative to the full tuple oracle. Neither side represents off-image adversarial queries. -/
theorem byteAnnouncement_eq_fullTuple
    {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq Domain] [DecidableEq FullDomain]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem768 mlkem768Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    𝒟[byteAnnouncementExperiment spendingPubGen ecdhKem viewTag stealthAddress adv] =
      𝒟[fullTupleAnnouncementExperiment spendingPubGen ecdhKem viewTag stealthAddress adv] := by
  classical
  unfold byteAnnouncementExperiment fullTupleAnnouncementExperiment
  refine evalDist_bind_congr' _ fun p => ?_
  split
  · simpa only [bind_pure_comp] using supported_byte_full_some_evalDist
      (prefixAnnouncementBody p (Classical.choose ‹_›) viewTag stealthAddress adv)
  · rfl

/-- The supported mixed-byte announcement experiment has the original real experiment's
verdict-and-hit law. Its adversary can issue exactly the queries represented in `Domain`. -/
theorem byteAnnouncement_eq_real
    {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq Domain] [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem768 mlkem768Encoding)]
    [DecidableEq (Ciphertext mlkem768 mlkem768Encoding)]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem768 mlkem768Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    𝒟[byteAnnouncementExperiment spendingPubGen ecdhKem viewTag stealthAddress adv] =
      𝒟[some <$> Scheme3ROSecurity.experiment spendingPubGen ecdhKem mlkem768KEM
        viewTag stealthAddress (embedSupportedAdversary adv) true] := by
  rw [byteAnnouncement_eq_fullTuple, fullTupleAnnouncement_eq_real]

/-- The supported mixed-byte announcement experiment has the output law of the actual
oracle-aware announcement experiment with the embedded supported-query adversary. This is
ideal-oracle transport, not an equality between deterministic SHA3 and a random oracle. -/
theorem byteAnnouncement_eq_oracleAnnouncement
    {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq Domain] [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem768 mlkem768Encoding)]
    [DecidableEq (Ciphertext mlkem768 mlkem768Encoding)]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewingPublicOfSecret : ViewingSecret → Vector UInt8 33)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem768 mlkem768Encoding → EncapsulationKey mlkem768 mlkem768Encoding)
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem768 mlkem768Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem768 mlkem768Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    𝒟[byteAnnouncementExperiment spendingPubGen ecdhKem viewTag stealthAddress adv] =
      𝒟[Scheme3ROSecurityJoin.oracleAnnouncementExperiment spendingPubGen ecdhKem mlkem768KEM
        viewingPublicOfSecret encapsulationPublicOfSecret viewTag stealthAddress
        (embedSupportedAdversary adv)] := by
  rw [Scheme3ROSecurityJoin.oracleAnnouncementExperiment_eq_real]
  exact byteAnnouncement_eq_real spendingPubGen ecdhKem viewTag stealthAddress adv

/-- Honest ML-KEM key generation and encapsulation supply size-correct components. This does
not constrain direct adversarial queries. -/
theorem honest_mlkem_components_well_formed
    (ek : EncapsulationKey mlkem768 mlkem768Encoding)
    (dk : DecapsulationKey mlkem768 mlkem768Encoding)
    (ct : Ciphertext mlkem768 mlkem768Encoding) (secret : SharedSecret)
    (hkey : (ek, dk) ∈ support mlkem768KEM.keygen)
    (hct : (ct, secret) ∈ support (mlkem768KEM.encaps ek)) :
    ek ∈ mlkem768WellFormedEk ∧ ct ∈ mlkem768WellFormedCt :=
  ⟨(mlkem768KEM_keygen_support_wf ek dk hkey).1,
    mlkem768KEM_encaps_support_wf ek ct secret hct⟩

/-- For an embedded adversary that cannot query the combiner, the ML-KEM instance of the
existing passive experiment has identical real and ideal computations. This is not a result for
adversaries with public random-oracle access. -/
theorem mlkem_embed_real_eq_ideal
    {SpendingPub ViewingPub ViewingSecret EphemeralPub EcdhSecret ViewTag Address : Type}
    [DecidableEq ViewingPub] [DecidableEq EphemeralPub] [DecidableEq EcdhSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress SpendingPub ViewingPub
        (EncapsulationKey mlkem768 mlkem768Encoding))
      (Scheme3Announcement EphemeralPub (Ciphertext mlkem768 mlkem768Encoding)
        ViewTag Address)) :
    Scheme3ROSecurity.experiment spendingPubGen ecdhKem mlkem768KEM viewTag stealthAddress
        (Scheme3ROSecurity.embed adv) true =
      Scheme3ROSecurity.experiment spendingPubGen ecdhKem mlkem768KEM viewTag stealthAddress
        (Scheme3ROSecurity.embed adv) false :=
  Scheme3ROSecurity.experiment_embed_real_eq_ideal spendingPubGen ecdhKem mlkem768KEM
    viewTag stealthAddress adv

end PqStealth.Scheme3ROByteJoin768

namespace PqStealth.Scheme3ROByteJoin

/-- The restricted combiner domain uses encoded point and x-coordinate bytes, and size-correct
ML-KEM components. -/
abbrev Domain := ByteTupleROGame.WellFormedInput (Vector UInt8 33)
  (EncapsulationKey mlkem1024 mlkem1024Encoding) (Vector UInt8 33)
  (Ciphertext mlkem1024 mlkem1024Encoding) (Vector UInt8 32)
  mlkem1024WellFormedEk mlkem1024WellFormedCt

/-- Erase the two size proofs to recover the tuple accepted by the original game. -/
def forgetInput (d : Domain) :
    Vector UInt8 33 × EncapsulationKey mlkem1024 mlkem1024Encoding × Vector UInt8 33 ×
      Ciphertext mlkem1024 mlkem1024Encoding × Vector UInt8 32 × SharedSecret :=
  (d.1, d.2.1.val, d.2.2.1, d.2.2.2.1.val, d.2.2.2.2.1, d.2.2.2.2.2)

/-- Forgetting well-formedness proofs does not identify distinct restricted tuples. -/
theorem forgetInput_injective : Function.Injective forgetInput := by
  intro x y h
  rcases x with ⟨v, e, p, c, s, q⟩
  rcases y with ⟨v', e', p', c', s', q'⟩
  simp only [forgetInput, Prod.mk.injEq] at h
  obtain ⟨rfl, he, rfl, hc, rfl, rfl⟩ := h
  have he' : e = e' := Subtype.ext he
  have hc' : c = c' := Subtype.ext hc
  subst e'
  subst c'
  rfl

/-- The original tuple game's challenge-hit test agrees with the restricted-domain test. -/
theorem forgetInput_hit_eq (d challenge : Domain) :
    (forgetInput d = forgetInput challenge) ↔ d = challenge := by
  constructor
  · intro h
    exact forgetInput_injective h
  · intro h
    exact congrArg forgetInput h

/-- The unrestricted tuple type of the original Scheme 3 oracle. -/
abbrev FullDomain :=
  Vector UInt8 33 × EncapsulationKey mlkem1024 mlkem1024Encoding × Vector UInt8 33 ×
    Ciphertext mlkem1024 mlkem1024Encoding × Vector UInt8 32 × SharedSecret

/-- Forward uniform queries and erase well-formedness proofs on public combiner queries. -/
def forgetLens :
    PFunctor.Lens (unifSpec + (Domain →ₒ SharedSecret)).toPFunctor
      (unifSpec + (FullDomain →ₒ SharedSecret)).toPFunctor where
  toFunA := Sum.map id forgetInput
  toFunB := fun t => match t with
    | .inl _ => id
    | .inr _ => id

/-- Embed a restricted-query computation into the original oracle interface. Every public
combiner query it issues is in the image of `forgetInput`, by construction. -/
def embedSupported {X : Type}
    (body : OracleComp (unifSpec + (Domain →ₒ SharedSecret)) X) :
    OracleComp (unifSpec + (FullDomain →ₒ SharedSecret)) X :=
  body.mapLens forgetLens

/-- Embed a post-announcement adversary whose public queries all use the restricted domain. -/
def embedSupportedAdversary {SpendingPub ViewTag Address : Type}
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    Scheme3ROSecurity.Adversary SpendingPub (Vector UInt8 33)
      (EncapsulationKey mlkem1024 mlkem1024Encoding) (Vector UInt8 33)
      (Ciphertext mlkem1024 mlkem1024Encoding) (Vector UInt8 32) SharedSecret
      SharedSecret ViewTag Address :=
  fun m₀ m₁ ann => embedSupported (adv m₀ m₁ ann)

/-- Restrict an original tuple-oracle cache to the well-formed query domain. -/
def restrictFullCache (cache : (FullDomain →ₒ SharedSecret).QueryCache) :
    (Domain →ₒ SharedSecret).QueryCache :=
  OracleSpec.QueryCache.ofFn fun d => cache (forgetInput d)

/-- Forgetting subtype proofs preserves one lazy-oracle answer and the restricted cache. -/
theorem forget_query_coupling [DecidableEq Domain] [DecidableEq FullDomain] (d : Domain)
    (cache : (FullDomain →ₒ SharedSecret).QueryCache) :
    Prod.map id restrictFullCache <$>
      ((FullDomain →ₒ SharedSecret).randomOracle (forgetInput d)).run cache =
    ((Domain →ₒ SharedSecret).randomOracle d).run (restrictFullCache cache) := by
  have update (k : SharedSecret) :
      restrictFullCache (cache.cacheQuery (forgetInput d) k) =
        (restrictFullCache cache).cacheQuery d k := by
    apply OracleSpec.QueryCache.ext
    intro d'
    by_cases h : d' = d
    · subst d'
      simp only [restrictFullCache, OracleSpec.QueryCache.ofFn_apply,
        OracleSpec.QueryCache.cacheQuery_self]
    · have he : forgetInput d' ≠ forgetInput d := fun eq => h (forgetInput_injective eq)
      simp only [restrictFullCache, OracleSpec.QueryCache.ofFn_apply,
        OracleSpec.QueryCache.cacheQuery_of_ne _ _ he,
        OracleSpec.QueryCache.cacheQuery_of_ne _ _ h]
  rw [randomOracle.run_eq, randomOracle.run_eq]
  cases h : cache (forgetInput d) with
  | some k =>
      simp only [restrictFullCache, OracleSpec.QueryCache.ofFn_apply, h, map_pure,
        Prod.map_apply, id_eq]
  | none =>
      simp only [restrictFullCache, OracleSpec.QueryCache.ofFn_apply, h, map_bind,
        map_pure, Prod.map_apply, id_eq]
      exact bind_congr fun k => congrArg (pure ∘ Prod.mk k) (update k)

/-- A supported query also preserves the challenge-hit flag when the full cache is restricted.
The explicit equality instances are the ones used by the two lazy-oracle handlers. -/
theorem forget_query_coupling_hit [DecidableEq Domain] [DecidableEq FullDomain]
    (d challenge : Domain) (cache : (FullDomain →ₒ SharedSecret).QueryCache) (hit : Bool) :
    (fun z : SharedSecret × (FullDomain →ₒ SharedSecret).QueryCache =>
      (z.1, (restrictFullCache z.2, hit || decide (forgetInput d = forgetInput challenge)))) <$>
      ((FullDomain →ₒ SharedSecret).randomOracle (forgetInput d)).run cache =
    (fun z : SharedSecret × (Domain →ₒ SharedSecret).QueryCache =>
      (z.1, (z.2, hit || decide (d = challenge)))) <$>
      ((Domain →ₒ SharedSecret).randomOracle d).run (restrictFullCache cache) := by
  have h := congrArg
    (fun p : ProbComp (SharedSecret × (Domain →ₒ SharedSecret).QueryCache) =>
      (fun z => (z.1, (z.2, hit || decide (d = challenge)))) <$> p)
    (forget_query_coupling d cache)
  simpa only [Functor.map_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
    forgetInput_hit_eq] using h

/-- Build decidable equality on a six-tuple from its component instances. -/
def tupleDecidableEq {V E P C S Q : Type}
    [DecidableEq V] [DecidableEq E] [DecidableEq P] [DecidableEq C]
    [DecidableEq S] [DecidableEq Q] : DecidableEq (V × E × P × C × S × Q) :=
  inferInstance

/-- A direct-oracle step may use any decidable equality on the full tuple domain. -/
theorem directOracle_run_with_instance
    {V E P C S Q K : Type}
    [DecidableEq V] [DecidableEq E] [DecidableEq P] [DecidableEq C]
    [DecidableEq S] [DecidableEq Q] [SampleableType K]
    (fullEq : DecidableEq (V × E × P × C × S × Q))
    (challenge d : V × E × P × C × S × Q)
    (cache : (KEM.combinerSpec V E P C S Q K).QueryCache) (hit : Bool) :
    (Scheme3ROSecurity.directOracle (HybridSecret := K) challenge d).run (cache, hit) =
      (letI : DecidableEq (V × E × P × C × S × Q) := fullEq
       do
         let (answer, nextCache) ←
           ((KEM.combinerSpec V E P C S Q K).randomOracle d).run cache
         pure (answer, (nextCache, hit || decide (d = challenge)))) := by
  have heq : fullEq = (tupleDecidableEq : DecidableEq (V × E × P × C × S × Q)) :=
    Subsingleton.elim _ _
  rw [heq]
  rfl

/-- A supported direct query preserves its answer, restricted cache, and hit flag. -/
theorem directOracle_supported_query
    [DecidableEq Domain] [fullEq : DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem1024 mlkem1024Encoding)]
    [DecidableEq (Ciphertext mlkem1024 mlkem1024Encoding)]
    (d challenge : Domain) (cache : (FullDomain →ₒ SharedSecret).QueryCache) (hit : Bool) :
    (fun z : SharedSecret × ((FullDomain →ₒ SharedSecret).QueryCache × Bool) =>
      (z.1, (restrictFullCache z.2.1, z.2.2))) <$>
      (Scheme3ROSecurity.directOracle (HybridSecret := SharedSecret)
        (forgetInput challenge) (forgetInput d)).run (cache, hit) =
    (fun z : SharedSecret × (Domain →ₒ SharedSecret).QueryCache =>
      (z.1, (z.2, hit || decide (d = challenge)))) <$>
      ((Domain →ₒ SharedSecret).randomOracle d).run (restrictFullCache cache) := by
  calc
    _ = (fun z : SharedSecret × (FullDomain →ₒ SharedSecret).QueryCache =>
        (z.1, (restrictFullCache z.2,
          hit || decide (forgetInput d = forgetInput challenge)))) <$>
        ((FullDomain →ₒ SharedSecret).randomOracle (forgetInput d)).run cache := by
      rw [directOracle_run_with_instance fullEq]
      simp only [bind_pure_comp, Functor.map_map]
    _ = _ := forget_query_coupling_hit d challenge cache hit

/-- The original tuple oracle and the restricted tuple oracle agree jointly on outputs and
restricted caches for any supported-query mixed program. -/
theorem embedSupported_run {X : Type} [DecidableEq Domain] [DecidableEq FullDomain]
    (body : OracleComp (unifSpec + (Domain →ₒ SharedSecret)) X)
    (cache : (FullDomain →ₒ SharedSecret).QueryCache) :
    Prod.map id restrictFullCache <$>
      (simulateQ (FullDomain →ₒ SharedSecret).romImpl (embedSupported body)).run cache =
    (simulateQ (Domain →ₒ SharedSecret).romImpl body).run (restrictFullCache cache) := by
  rw [embedSupported, OracleComp.simulateQ_mapLens]
  refine OracleComp.map_run_simulateQ_eq_of_query_map_eq
    _ _ restrictFullCache ?_ body cache
  intro t s
  cases t with
  | inl n =>
      simp only [QueryImpl.comapLens_apply, forgetLens, Sum.map_inl, id_eq, id_map]
      rw [roSim.run_apply_inl, roSim.run_apply_inl, Functor.map_map]
      rfl
  | inr d =>
      simpa only [QueryImpl.comapLens_apply, forgetLens, Sum.map_inr, id_map,
        OracleSpec.romImpl_apply_inr] using forget_query_coupling d s

/-- Forgetting the final cache gives the same supported-program output computation. -/
theorem embedSupported_run' {X : Type} [DecidableEq Domain] [DecidableEq FullDomain]
    (body : OracleComp (unifSpec + (Domain →ₒ SharedSecret)) X)
    (cache : (FullDomain →ₒ SharedSecret).QueryCache) :
    (simulateQ (FullDomain →ₒ SharedSecret).romImpl (embedSupported body)).run' cache =
      (simulateQ (Domain →ₒ SharedSecret).romImpl body).run' (restrictFullCache cache) := by
  have h := congrArg
    (fun p : ProbComp (X × (Domain →ₒ SharedSecret).QueryCache) => Prod.fst <$> p)
    (embedSupported_run body cache)
  have hf : (fun a : X × (FullDomain →ₒ SharedSecret).QueryCache =>
      (Prod.map id restrictFullCache a).1) = Prod.fst := by
    funext a
    cases a
    rfl
  rw [Functor.map_map, hf] at h
  exact h

/-- The byte packers for the restricted ERC-8441 tuple domain. -/
def packers : CombinerPackers (Vector UInt8 33)
    (EncapsulationKey mlkem1024 mlkem1024Encoding) (Vector UInt8 33)
    (Ciphertext mlkem1024 mlkem1024Encoding) (Vector UInt8 32) 1568 1568 :=
  ⟨id, mlkem1024EkPacker, id, mlkem1024CtPacker, id⟩

/-- A whole mixed computation has the same result and restricted final cache when routed
through the byte oracle. Every direct query must already inhabit `Domain`; arbitrary byte
queries and unrestricted tuples are not covered. -/
theorem mixed_run_restricted {K X : Type} [SampleableType K] [DecidableEq Domain]
    (body : OracleComp (unifSpec + (Domain →ₒ K)) X)
    (cache : (ByteArray →ₒ K).QueryCache) :
    Prod.map id (ByteTupleROGame.restrictCache
      (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator))) <$>
        (simulateQ (ByteArray →ₒ K).romImpl
          (ByteTupleROGame.routeMixed
            (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator)) body)).run cache =
      (simulateQ (Domain →ₒ K).romImpl body).run
        (ByteTupleROGame.restrictCache
          (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator)) cache) :=
  ByteTupleROGame.mixed_run _
    (ByteTupleROGame.encodeCombiner_injective packers combinerPackers1024_injOn_witness _) body cache

/-- A supported-query program has the same output and restricted final cache in the byte
oracle and the original tuple oracle whenever their initial restricted caches agree. -/
theorem supported_byte_full_run {X : Type} [DecidableEq Domain] [DecidableEq FullDomain]
    (body : OracleComp (unifSpec + (Domain →ₒ SharedSecret)) X)
    (byteCache : (ByteArray →ₒ SharedSecret).QueryCache)
    (fullCache : (FullDomain →ₒ SharedSecret).QueryCache)
    (hcache : ByteTupleROGame.restrictCache
      (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator)) byteCache =
        restrictFullCache fullCache) :
    Prod.map id (ByteTupleROGame.restrictCache
      (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator))) <$>
        (simulateQ (ByteArray →ₒ SharedSecret).romImpl
          (ByteTupleROGame.routeMixed
            (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator)) body)).run
              byteCache =
    Prod.map id restrictFullCache <$>
      (simulateQ (FullDomain →ₒ SharedSecret).romImpl (embedSupported body)).run fullCache := by
  rw [mixed_run_restricted, embedSupported_run, hcache]

/-- Starting from empty caches, byte routing and the original tuple oracle have equal output
laws for an adversary embedded from the exact supported-query domain. -/
theorem supported_byte_full_evalDist {X : Type} [DecidableEq Domain] [DecidableEq FullDomain]
    [MeasurableSpace X] (body : OracleComp (unifSpec + (Domain →ₒ SharedSecret)) X) :
    𝒟[(simulateQ (ByteArray →ₒ SharedSecret).romImpl
      (ByteTupleROGame.routeMixed
        (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator)) body)).run' ∅] =
    𝒟[(simulateQ (FullDomain →ₒ SharedSecret).romImpl (embedSupported body)).run' ∅] := by
  have he : ByteTupleROGame.restrictCache
      (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator))
      (∅ : (ByteArray →ₒ SharedSecret).QueryCache) =
      restrictFullCache (∅ : (FullDomain →ₒ SharedSecret).QueryCache) := by
    apply OracleSpec.QueryCache.ext
    intro d
    rfl
  have h := supported_byte_full_run body ∅ ∅ he
  have hh := congrArg
    (fun p : ProbComp (X × (Domain →ₒ SharedSecret).QueryCache) => Prod.fst <$> p) h
  have hb : (fun a : X × (ByteArray →ₒ SharedSecret).QueryCache =>
      (Prod.map id (ByteTupleROGame.restrictCache
        (ByteTupleROGame.encodeCombiner (wfE := mlkem1024WellFormedEk)
          (wfC := mlkem1024WellFormedCt) packers (asciiBytes domainSeparator))) a).1) =
      Prod.fst := by
    funext a
    cases a
    rfl
  have hf : (fun a : X × (FullDomain →ₒ SharedSecret).QueryCache =>
      (Prod.map id restrictFullCache a).1) = Prod.fst := by
    funext a
    cases a
    rfl
  rw [Functor.map_map, Functor.map_map, hb, hf] at hh
  exact congrArg (fun p : ProbComp X => 𝒟[p]) hh

/-- The output distribution agrees from empty caches for a complete restricted mixed body,
including arbitrarily adaptive public combiner queries represented in `Domain`. -/
theorem mixed_evalDist_restricted {K X : Type} [SampleableType K] [DecidableEq Domain]
    [MeasurableSpace X] (body : OracleComp (unifSpec + (Domain →ₒ K)) X) :
    𝒟[(simulateQ (ByteArray →ₒ K).romImpl
      (ByteTupleROGame.routeMixed
        (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator)) body)).run' ∅] =
    𝒟[(simulateQ (Domain →ₒ K).romImpl body).run' ∅] :=
  ByteTupleROGame.mixed_evalDist _
    (ByteTupleROGame.encodeCombiner_injective packers combinerPackers1024_injOn_witness _) body

/-- Forward restricted public combiner queries, recording whether any equals the challenge.
Uniform sampling is forwarded unchanged. -/
noncomputable def trackedRestrictedImpl [DecidableEq Domain] (challenge : Domain) :
    QueryImpl (unifSpec + (Domain →ₒ SharedSecret))
      (StateT Bool (OracleComp (unifSpec + (Domain →ₒ SharedSecret)))) :=
  (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + (Domain →ₒ SharedSecret)))).liftTarget
    (StateT Bool (OracleComp (unifSpec + (Domain →ₒ SharedSecret)))) +
  (⟨fun d => StateT.mk fun hit => do
    let answer ← (unifSpec + (Domain →ₒ SharedSecret)).query (Sum.inr d)
    pure (answer, hit || decide (d = challenge))⟩ :
    QueryImpl (Domain →ₒ SharedSecret)
      (StateT Bool (OracleComp (unifSpec + (Domain →ₒ SharedSecret)))))

/-- The restricted lazy cache and the adversarial challenge-hit flag. -/
abbrev RestrictedTrackingState := (Domain →ₒ SharedSecret).QueryCache × Bool

/-- The full lazy cache and the adversarial challenge-hit flag. -/
abbrev FullTrackingState := (FullDomain →ₒ SharedSecret).QueryCache × Bool

/-- Forward sampling and answer supported public queries with a tracked lazy oracle. -/
noncomputable def restrictedTrackingImpl [DecidableEq Domain] (challenge : Domain) :
    QueryImpl (unifSpec + (Domain →ₒ SharedSecret))
      (StateT RestrictedTrackingState ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT RestrictedTrackingState ProbComp) +
    (⟨fun d => StateT.mk fun s =>
      (fun z => (z.1, (z.2, s.2 || decide (d = challenge)))) <$>
        ((Domain →ₒ SharedSecret).randomOracle d).run s.1⟩ :
      QueryImpl (Domain →ₒ SharedSecret) (StateT RestrictedTrackingState ProbComp))

/-- The nested tracked handler with the hit flag and lazy cache flattened together. -/
noncomputable def nestedTrackingImpl [DecidableEq Domain] (challenge : Domain) :
    QueryImpl (unifSpec + (Domain →ₒ SharedSecret))
      (StateT (Bool × (Domain →ₒ SharedSecret).QueryCache) ProbComp) :=
  ((Domain →ₒ SharedSecret).romImpl.mapStateTBase (trackedRestrictedImpl challenge)).flattenStateT

/-- Running the existing hit tracker under the lazy oracle agrees with the combined tracked
handler, including the final cache and flag. -/
theorem restrictedTracking_run_eq_nested [DecidableEq Domain] {X : Type}
    (challenge : Domain) (body : OracleComp (unifSpec + (Domain →ₒ SharedSecret)) X)
    (cache : (Domain →ₒ SharedSecret).QueryCache) (hit : Bool) :
    (simulateQ (Domain →ₒ SharedSecret).romImpl
      ((simulateQ (trackedRestrictedImpl challenge) body).run hit)).run cache =
    (fun z : X × RestrictedTrackingState => ((z.1, z.2.2), z.2.1)) <$>
      (simulateQ (restrictedTrackingImpl challenge) body).run (cache, hit) := by
  let swap : Bool × (Domain →ₒ SharedSecret).QueryCache → RestrictedTrackingState :=
    fun s => (s.2, s.1)
  have hp :
      Prod.map id swap <$>
        (simulateQ (nestedTrackingImpl challenge) body).run (hit, cache) =
      (simulateQ (restrictedTrackingImpl challenge) body).run (cache, hit) := by
    refine OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ swap ?_ body (hit, cache)
    intro t s
    rcases s with ⟨hit, cache⟩
    cases t with
    | inl n =>
        simp only [nestedTrackingImpl, QueryImpl.flattenStateT_mapStateTBase_apply_run,
          trackedRestrictedImpl, restrictedTrackingImpl, QueryImpl.add_apply_inl,
          QueryImpl.liftTarget_apply_run, QueryImpl.ofLift_apply, simulateQ_map,
          QueryImpl.simulateQ_add_liftM_query_left, StateT.run_map, Functor.map_map, swap,
          unifFwdImpl, Prod.map_apply, id_eq]
    | inr d =>
        rw [show (nestedTrackingImpl challenge (Sum.inr d)).run (hit, cache) =
          (fun y : (SharedSecret × Bool) × (Domain →ₒ SharedSecret).QueryCache =>
            (y.1.1, (y.1.2, y.2))) <$>
              (simulateQ (Domain →ₒ SharedSecret).romImpl
                ((trackedRestrictedImpl challenge (Sum.inr d)).run hit)).run cache by
          exact QueryImpl.flattenStateT_mapStateTBase_apply_run _ _ _ _ _]
        simp only [trackedRestrictedImpl, restrictedTrackingImpl, QueryImpl.add_apply_inr,
          StateT.run, StateT.mk, bind_pure_comp, simulateQ_map, simulateQ_spec_query,
          Functor.map_map, Prod.map_apply, id_eq, swap]
        change (fun a : (SharedSecret × Bool) × (Domain →ₒ SharedSecret).QueryCache =>
          (a.1.1, a.2, a.1.2)) <$>
          (((fun a : SharedSecret => (a, hit || decide (d = challenge))) <$>
            ((Domain →ₒ SharedSecret).randomOracle d)).run cache) = _
        rw [StateT.run_map, Functor.map_map]
        rfl
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT]
  have h := congrArg
    (fun p : ProbComp (X × RestrictedTrackingState) =>
      (fun z => ((z.1, z.2.2), z.2.1)) <$> p) hp
  simpa only [Functor.map_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, swap,
    nestedTrackingImpl] using h

/-- The shared lazy oracle used by the original post-announcement adversary runner. -/
noncomputable def fullTrackingImpl
    [DecidableEq (EncapsulationKey mlkem1024 mlkem1024Encoding)]
    [DecidableEq (Ciphertext mlkem1024 mlkem1024Encoding)] (challenge : Domain) :
    QueryImpl (unifSpec + (FullDomain →ₒ SharedSecret))
      (StateT FullTrackingState ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT FullTrackingState ProbComp) +
    Scheme3ROSecurity.directOracle (HybridSecret := SharedSecret) (forgetInput challenge)

/-- An adaptive supported-query run preserves its answer, restricted final cache, and hit flag. -/
theorem supported_tracking_run [DecidableEq Domain] [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem1024 mlkem1024Encoding)]
    [DecidableEq (Ciphertext mlkem1024 mlkem1024Encoding)]
    {X : Type} (challenge : Domain)
    (body : OracleComp (unifSpec + (Domain →ₒ SharedSecret)) X)
    (cache : (FullDomain →ₒ SharedSecret).QueryCache) (hit : Bool) :
    Prod.map id (fun s : FullTrackingState => (restrictFullCache s.1, s.2)) <$>
      (simulateQ (fullTrackingImpl challenge) (embedSupported body)).run (cache, hit) =
    (simulateQ (restrictedTrackingImpl challenge) body).run (restrictFullCache cache, hit) := by
  rw [embedSupported, OracleComp.simulateQ_mapLens]
  refine OracleComp.map_run_simulateQ_eq_of_query_map_eq
    _ _ (fun s : FullTrackingState => (restrictFullCache s.1, s.2)) ?_ body (cache, hit)
  intro t s
  rcases s with ⟨cache, hit⟩
  cases t with
  | inl n =>
      simp only [QueryImpl.comapLens_apply, forgetLens, Sum.map_inl, id_eq, id_map,
        fullTrackingImpl, restrictedTrackingImpl, QueryImpl.add_apply_inl]
      exact QueryImpl.run_liftTarget_map_eq (QueryImpl.ofLift unifSpec ProbComp)
        (fun s : FullTrackingState => (restrictFullCache s.1, s.2)) n (cache, hit)
  | inr d =>
      have hp : (Prod.map id (fun s : FullTrackingState => (restrictFullCache s.1, s.2)) :
          SharedSecret × FullTrackingState → SharedSecret × RestrictedTrackingState) =
          fun z => (z.1, (restrictFullCache z.2.1, z.2.2)) := by
        funext z
        rcases z with ⟨a, c, b⟩
        rfl
      simpa only [QueryImpl.comapLens_apply, forgetLens, Sum.map_inr, id_map,
        fullTrackingImpl, restrictedTrackingImpl, QueryImpl.add_apply_inr, QueryImpl.mk_apply,
        StateT.run, StateT.mk, hp] using directOracle_supported_query d challenge cache hit

/-- Projecting the adversary's guess to the recipient-bit verdict preserves the tracked cache
and hit flag as well. -/
theorem supported_tracking_run_verdict [DecidableEq Domain] [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem1024 mlkem1024Encoding)]
    [DecidableEq (Ciphertext mlkem1024 mlkem1024Encoding)]
    (challenge : Domain) (b : Bool)
    (body : OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool)
    (cache : (FullDomain →ₒ SharedSecret).QueryCache) (hit : Bool) :
    (fun z : Bool × FullTrackingState =>
      (b == z.1, (restrictFullCache z.2.1, z.2.2))) <$>
      (simulateQ (fullTrackingImpl challenge) (embedSupported body)).run (cache, hit) =
    (fun z : Bool × RestrictedTrackingState => (b == z.1, z.2)) <$>
      (simulateQ (restrictedTrackingImpl challenge) body).run (restrictFullCache cache, hit) := by
  have h := congrArg
    (fun p : ProbComp (Bool × RestrictedTrackingState) =>
      (fun z => (b == z.1, z.2)) <$> p)
    (supported_tracking_run challenge body cache hit)
  simpa only [Functor.map_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq] using h

/-- The original post-announcement runner agrees with the restricted tracked-RO run for an
adversary embedded from `Domain`, including its final cache and challenge-hit flag. -/
theorem runAdversary_embedSupported
    {SpendingPub ViewTag Address : Type}
    [DecidableEq Domain] [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem1024 mlkem1024Encoding)]
    [DecidableEq (Ciphertext mlkem1024 mlkem1024Encoding)]
    (challenge : Domain)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool)
    (m₀ m₁ : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
      (EncapsulationKey mlkem1024 mlkem1024Encoding))
    (ann : Scheme3Announcement (Vector UInt8 33)
      (Ciphertext mlkem1024 mlkem1024Encoding) ViewTag Address)
    (cache : (FullDomain →ₒ SharedSecret).QueryCache) (hit : Bool) :
    Prod.map id (fun s : FullTrackingState => (restrictFullCache s.1, s.2)) <$>
      Scheme3ROSecurity.runAdversary (forgetInput challenge) (embedSupportedAdversary adv)
        m₀ m₁ ann (cache, hit) =
    (simulateQ (restrictedTrackingImpl challenge) (adv m₀ m₁ ann)).run
      (restrictFullCache cache, hit) :=
  supported_tracking_run challenge (adv m₀ m₁ ann) cache hit

/-- One honest challenge query followed by a possibly adaptive restricted adversary. The
adversary receives the challenge secret through its continuation, and the result includes its
verdict and whether it queried the challenge. Both phases use the same outer oracle. -/
noncomputable def restrictedChallengeBody [DecidableEq Domain] (challenge : Domain) (b : Bool)
    (adversary : SharedSecret → OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    OracleComp (unifSpec + (Domain →ₒ SharedSecret)) (Bool × Bool) := do
  let secret ← (unifSpec + (Domain →ₒ SharedSecret)).query (Sum.inr challenge)
  let (guess, hit) ← (simulateQ (trackedRestrictedImpl challenge) (adversary secret)).run false
  pure (b == guess, hit)

/-- The honest restricted query seeds the same lazy cache later used by the tracked adversary. -/
theorem restrictedChallengeBody_run [DecidableEq Domain] (challenge : Domain) (b : Bool)
    (adversary : SharedSecret → OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool)
    (cache : (Domain →ₒ SharedSecret).QueryCache) :
    (simulateQ (Domain →ₒ SharedSecret).romImpl
      (restrictedChallengeBody challenge b adversary)).run cache =
    (do
      let (secret, cache) ← ((Domain →ₒ SharedSecret).randomOracle challenge).run cache
      let (guess, state) ← (simulateQ (restrictedTrackingImpl challenge)
        (adversary secret)).run (cache, false)
      pure ((b == guess, state.2), state.1)) := by
  simp only [restrictedChallengeBody, simulateQ_bind, simulateQ_pure, simulateQ_spec_query,
    OracleSpec.romImpl_apply_inr, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind,
    restrictedTracking_run_eq_nested, map_eq_bind_pure_comp, Function.comp_apply]
  apply bind_congr
  intro p
  cases p
  apply bind_congr
  intro z
  cases z
  rfl

/-- The tracked supported challenge run agrees with a full-domain challenge and the embedded
adaptive adversary, from any full-domain initial cache. -/
theorem restrictedChallengeBody_run_full [DecidableEq Domain] [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem1024 mlkem1024Encoding)]
    [DecidableEq (Ciphertext mlkem1024 mlkem1024Encoding)]
    (challenge : Domain) (b : Bool)
    (adversary : SharedSecret → OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool)
    (cache : (FullDomain →ₒ SharedSecret).QueryCache) :
    (simulateQ (Domain →ₒ SharedSecret).romImpl
      (restrictedChallengeBody challenge b adversary)).run' (restrictFullCache cache) =
    (do
      let (secret, nextCache) ←
        ((FullDomain →ₒ SharedSecret).randomOracle (forgetInput challenge)).run cache
      let (guess, state) ← (simulateQ (fullTrackingImpl challenge)
        (embedSupported (adversary secret))).run (nextCache, false)
      pure (b == guess, state.2)) := by
  rw [StateT.run'_eq, restrictedChallengeBody_run, ← forget_query_coupling challenge cache]
  simp only [map_bind, map_pure, bind_map_left]
  apply bind_congr
  intro p
  rcases p with ⟨secret, nextCache⟩
  have h := supported_tracking_run_verdict challenge b (adversary secret) nextCache false
  have hh := congrArg (fun q : ProbComp (Bool × RestrictedTrackingState) =>
    (fun z => (z.1, z.2.2)) <$> q) h
  simp only [Functor.map_map] at hh
  simpa only [map_eq_bind_pure_comp, Function.comp_def, Prod.map_apply, id_eq] using hh.symm

/-- The single challenge and all adaptive public queries route through one byte-oracle cache,
with the same verdict-and-hit distribution as the restricted tuple-oracle computation. -/
theorem restrictedChallengeBody_evalDist [DecidableEq Domain] (challenge : Domain) (b : Bool)
    (adversary : SharedSecret → OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    𝒟[(simulateQ (ByteArray →ₒ SharedSecret).romImpl
      (ByteTupleROGame.routeMixed
        (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator))
        (restrictedChallengeBody challenge b adversary))).run' ∅] =
    𝒟[(simulateQ (Domain →ₒ SharedSecret).romImpl
      (restrictedChallengeBody challenge b adversary)).run' ∅] :=
  mixed_evalDist_restricted (restrictedChallengeBody challenge b adversary)

/-- The tracked honest-challenge and adaptive supported-query body has the same verdict and
hit law when its queries are interpreted by the byte oracle or by the original tuple oracle. -/
theorem supported_challenge_byte_full_evalDist
    [DecidableEq Domain] [DecidableEq FullDomain] (challenge : Domain) (b : Bool)
    (adversary : SharedSecret → OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    𝒟[(simulateQ (ByteArray →ₒ SharedSecret).romImpl
      (ByteTupleROGame.routeMixed
        (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator))
        (restrictedChallengeBody challenge b adversary))).run' ∅] =
    𝒟[(simulateQ (FullDomain →ₒ SharedSecret).romImpl
      (embedSupported (restrictedChallengeBody challenge b adversary))).run' ∅] :=
  supported_byte_full_evalDist (restrictedChallengeBody challenge b adversary)

/-- A single encoded challenge query to an empty byte-oracle cache supplies a fresh uniform
secret to any continuation that does not make further oracle queries. This is the local
challenge step, not an identification of the complete passive experiment. -/
theorem byte_challenge_fresh {K X : Type} [SampleableType K]
    (challenge : Domain) (continuation : K → ProbComp X) :
    (do
      let (secret, _) ← ((ByteArray →ₒ K).randomOracle
        (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator) challenge)).run ∅
      continuation secret) =
    (($ᵗ K : ProbComp K) >>= continuation) := by
  simp only [randomOracle.run_eq, KEM.empty_cache_apply, bind_assoc, pure_bind]

/-- For an embedded adversary, an encoded byte-oracle challenge followed by the existing
adversary runner has the same computation as a fresh secret followed by the original adversary.
The supplied tuple state is unchanged; relating it to the byte cache is a separate obligation. -/
theorem byte_challenge_run_embed
    {SpendingPub ViewTag Address : Type}
    (challenge : Domain)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding))
      (Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address))
    (m₀ m₁ : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
      (EncapsulationKey mlkem1024 mlkem1024Encoding))
    (ann : SharedSecret → Scheme3Announcement (Vector UInt8 33)
      (Ciphertext mlkem1024 mlkem1024Encoding) ViewTag Address)
    (initial : SharedSecret → Scheme3ROSecurity.State
      (ViewingPub := Vector UInt8 33)
      (EncapsulationKey := EncapsulationKey mlkem1024 mlkem1024Encoding)
      (EphemeralPub := Vector UInt8 33)
      (KemCiphertext := Ciphertext mlkem1024 mlkem1024Encoding)
      (EcdhSecret := Vector UInt8 32) (KemSecret := SharedSecret)
      (HybridSecret := SharedSecret)) :
    (do
      let (secret, _) ← ((ByteArray →ₒ SharedSecret).randomOracle
        (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator) challenge)).run ∅
      Scheme3ROSecurity.runAdversary
        (challenge.1, challenge.2.1.val, challenge.2.2.1, challenge.2.2.2.1.val,
          challenge.2.2.2.2.1, challenge.2.2.2.2.2)
        (Scheme3ROSecurity.embed adv) m₀ m₁ (ann secret) (initial secret)) =
    (($ᵗ SharedSecret : ProbComp SharedSecret) >>= fun secret =>
      (fun z => (z, initial secret)) <$> adv m₀ m₁ (ann secret)) := by
  calc
    _ = (($ᵗ SharedSecret : ProbComp SharedSecret) >>= fun secret =>
        Scheme3ROSecurity.runAdversary
          (challenge.1, challenge.2.1.val, challenge.2.2.1, challenge.2.2.2.1.val,
            challenge.2.2.2.2.1, challenge.2.2.2.2.2)
          (Scheme3ROSecurity.embed adv) m₀ m₁ (ann secret) (initial secret)) :=
      byte_challenge_fresh challenge _
    _ = _ := by
      apply bind_congr
      intro secret
      exact Scheme3ROSecurity.runAdversary_embed _ adv m₀ m₁ (ann secret) (initial secret)

/-- For the conservative no-query embedding, a fresh byte-oracle answer can be used as
the constant combiner in the actual fixed-function announcement experiment. Its verdict law
is that of the shared-oracle real experiment. The byte query input is an arbitrary restricted
tuple, not the honest challenge tuple; equivalence relies on the absence of public queries. -/
theorem byte_sampled_constant_announcement_evalDist
    {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq ViewTag] [DecidableEq Address]
    (challenge : Domain)
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewingPublicOfSecret : ViewingSecret → Vector UInt8 33)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem1024 mlkem1024Encoding → EncapsulationKey mlkem1024 mlkem1024Encoding)
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding))
      (Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address)) :
    𝒟[(do
      let (secret, _) ← ((ByteArray →ₒ SharedSecret).randomOracle
        (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator) challenge)).run ∅
      (StealthScheme.scheme3
        (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem1024KEM viewingPublicOfSecret
          encapsulationPublicOfSecret (fun _ => secret)) viewTag stealthAddress).UnlinkExp adv)] =
    𝒟[Prod.fst <$> Scheme3ROSecurity.experiment spendingPubGen ecdhKem mlkem1024KEM
      viewTag stealthAddress (Scheme3ROSecurity.embed adv) true] := by
  rw [byte_challenge_fresh challenge (fun secret =>
    (StealthScheme.scheme3
      (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem1024KEM viewingPublicOfSecret
        encapsulationPublicOfSecret (fun _ => secret)) viewTag stealthAddress).UnlinkExp adv)]
  exact Scheme3ROSecurityJoin.announcement_sampled_constant_eq_lazy spendingPubGen ecdhKem
    mlkem1024KEM viewingPublicOfSecret encapsulationPublicOfSecret viewTag stealthAddress adv

/-- The conservative no-query byte experiment also agrees with the verdict projected from the
actual oracle-aware announcement experiment. This theorem does not cover public RO queries. -/
theorem byte_sampled_constant_oracle_announcement_evalDist
    {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq ViewTag] [DecidableEq Address]
    (challenge : Domain)
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewingPublicOfSecret : ViewingSecret → Vector UInt8 33)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem1024 mlkem1024Encoding → EncapsulationKey mlkem1024 mlkem1024Encoding)
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding))
      (Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address)) :
    𝒟[(do
      let (secret, _) ← ((ByteArray →ₒ SharedSecret).randomOracle
        (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator) challenge)).run ∅
      (StealthScheme.scheme3
        (scheme3HybridKEMROWith spendingPubGen ecdhKem mlkem1024KEM viewingPublicOfSecret
          encapsulationPublicOfSecret (fun _ => secret)) viewTag stealthAddress).UnlinkExp adv)] =
    𝒟[(fun result => (result.map Prod.fst).getD false) <$>
      Scheme3ROSecurityJoin.oracleAnnouncementExperiment spendingPubGen ecdhKem mlkem1024KEM
        viewingPublicOfSecret encapsulationPublicOfSecret viewTag stealthAddress
        (Scheme3ROSecurity.embed adv)] := by
  rw [Scheme3ROSecurityJoin.oracleAnnouncementExperiment_eq_real]
  simpa only [Functor.map_map, Function.comp_def, Option.map_some, Option.getD_some] using
    byte_sampled_constant_announcement_evalDist challenge spendingPubGen ecdhKem
      viewingPublicOfSecret encapsulationPublicOfSecret viewTag stealthAddress adv

/-- On well-formed ML-KEM components the routed input has the exact ERC-8441 field order,
without truncating or padding either component. -/
theorem encode_combiner_bytes
    (v : Vector UInt8 33)
    (e : EncapsulationKey mlkem1024 mlkem1024Encoding)
    (p : Vector UInt8 33)
    (c : Ciphertext mlkem1024 mlkem1024Encoding)
    (s : Vector UInt8 32) (q : SharedSecret)
    (he : e ∈ mlkem1024WellFormedEk) (hc : c ∈ mlkem1024WellFormedCt) :
    ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator)
        (v, ⟨e, he⟩, p, ⟨c, hc⟩, s, q) =
      asciiBytes domainSeparator ++ vecToByteArray s ++ vecToByteArray q ++
        vecToByteArray p ++ ByteArray.append c.uEncoded c.vEncoded ++
        vecToByteArray v ++ ByteArray.append e.tHatEncoded (vecToByteArray e.rho) := by
  change asciiBytes domainSeparator ++ vecToByteArray s ++ vecToByteArray q ++
      vecToByteArray p ++ vecToByteArray (mlkem1024CtPacker c) ++ vecToByteArray v ++
      vecToByteArray (mlkem1024EkPacker e) = _
  rw [mlkem1024CtPacker_bytes c hc, mlkem1024EkPacker_bytes e he]

/-- Both recipient keys in the actual setup are size-correct on its support. This gives
honest challenge-key support, but imposes no restriction on adversarial oracle queries. -/
theorem recipientSetup_mlkem_well_formed
    {SpendingPub ViewingPub ViewingSecret EphemeralPub EcdhSecret : Type}
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (m₀ m₁ : Scheme3MetaAddress SpendingPub ViewingPub
      (EncapsulationKey mlkem1024 mlkem1024Encoding))
    (h : (m₀, m₁) ∈ support
      (Scheme3ROSecurity.recipientSetup spendingPubGen ecdhKem mlkem1024KEM)) :
    m₀.encapsulationKey ∈ mlkem1024WellFormedEk ∧
      m₁.encapsulationKey ∈ mlkem1024WellFormedEk := by
  simp only [Scheme3ROSecurity.recipientSetup, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff, exists_prop] at h
  obtain ⟨sp₀, _, e₀, _, p₀, hp₀, sp₁, _, e₁, _, p₁, hp₁, h⟩ := h
  have h₀ := congrArg (fun p => p.1.encapsulationKey) h
  have h₁ := congrArg (fun p => p.2.encapsulationKey) h
  rw [h₀, h₁]
  exact ⟨(mlkem1024KEM_keygen_support_wf p₀.1 p₀.2 hp₀).1,
    (mlkem1024KEM_keygen_support_wf p₁.1 p₁.2 hp₁).1⟩

/-- An honest challenge generated after recipient setup belongs to the exact restricted domain.
The actual component secret and the fixed-width viewing and ephemeral values are preserved. -/
theorem honest_challenge_in_domain
    {SpendingPub ViewingSecret : Type}
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (m₀ m₁ : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
      (EncapsulationKey mlkem1024 mlkem1024Encoding))
    (b : Bool) (ephemeral : Vector UInt8 33) (ecSecret : Vector UInt8 32)
    (ct : Ciphertext mlkem1024 mlkem1024Encoding) (pqSecret : SharedSecret)
    (hsetup : (m₀, m₁) ∈ support
      (Scheme3ROSecurity.recipientSetup spendingPubGen ecdhKem mlkem1024KEM))
    (hct : (ct, pqSecret) ∈ support
      (mlkem1024KEM.encaps (if b then m₁.encapsulationKey else m₀.encapsulationKey))) :
    ∃ d : Domain, forgetInput d =
      ((if b then m₁.viewingPub else m₀.viewingPub),
        (if b then m₁.encapsulationKey else m₀.encapsulationKey),
        ephemeral, ct, ecSecret, pqSecret) := by
  have hs := recipientSetup_mlkem_well_formed spendingPubGen ecdhKem m₀ m₁ hsetup
  have he : (if b then m₁.encapsulationKey else m₀.encapsulationKey) ∈ mlkem1024WellFormedEk := by
    cases b
    · simpa only [Bool.false_eq_true, ↓reduceIte] using hs.1
    · simpa only [↓reduceIte] using hs.2
  have hc := mlkem1024KEM_encaps_support_wf
    (if b then m₁.encapsulationKey else m₀.encapsulationKey) ct pqSecret hct
  exact ⟨((if b then m₁.viewingPub else m₀.viewingPub), ⟨_, he⟩,
    ephemeral, ⟨ct, hc⟩, ecSecret, pqSecret), rfl⟩

/-- The actual setup, recipient bit, and both component encapsulations before the combiner. -/
abbrev HonestPrefix (SpendingPub : Type) :=
  Scheme3MetaAddress SpendingPub (Vector UInt8 33)
      (EncapsulationKey mlkem1024 mlkem1024Encoding) ×
    Scheme3MetaAddress SpendingPub (Vector UInt8 33)
      (EncapsulationKey mlkem1024 mlkem1024Encoding) ×
    Bool × (Vector UInt8 33 × Vector UInt8 32) ×
      (Ciphertext mlkem1024 mlkem1024Encoding × SharedSecret)

/-- Sample the honest pre-combiner prefix in the same order as the passive experiment. -/
noncomputable def honestPrefix {SpendingPub ViewingSecret : Type}
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32)) :
    ProbComp (HonestPrefix SpendingPub) := do
  let (m₀, m₁) ← Scheme3ROSecurity.recipientSetup spendingPubGen ecdhKem mlkem1024KEM
  let b ← ($ᵗ Bool : ProbComp Bool)
  let m := if b then m₁ else m₀
  let ec ← ecdhKem.encaps m.viewingPub
  let pq ← mlkem1024KEM.encaps m.encapsulationKey
  pure (m₀, m₁, b, ec, pq)

/-- The combiner tuple selected by an honest pre-combiner prefix. -/
def honestPrefixInput {SpendingPub : Type} (p : HonestPrefix SpendingPub) : FullDomain :=
  ((if p.2.2.1 then p.2.1 else p.1).viewingPub,
    (if p.2.2.1 then p.2.1 else p.1).encapsulationKey,
    p.2.2.2.1.1, p.2.2.2.2.1, p.2.2.2.1.2, p.2.2.2.2.2)

/-- Every supported honest prefix supplies a query in the restricted combiner domain. -/
theorem honestPrefix_input_in_domain {SpendingPub ViewingSecret : Type}
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (p : HonestPrefix SpendingPub) (hp : p ∈ support (honestPrefix spendingPubGen ecdhKem)) :
    ∃ d : Domain, forgetInput d = honestPrefixInput p := by
  unfold honestPrefix at hp
  obtain ⟨ms, hsetup, hp⟩ := mem_support_bind_peel _ _ hp
  rcases ms with ⟨m₀, m₁⟩
  obtain ⟨b, _, hp⟩ := mem_support_bind_peel _ _ hp
  obtain ⟨ec, _, hp⟩ := mem_support_bind_peel _ _ hp
  obtain ⟨pq, hpq, hp⟩ := mem_support_bind_peel _ _ hp
  have heq := eq_of_mem_support_pure _ hp
  rw [heq]
  cases b
  · exact honest_challenge_in_domain spendingPubGen ecdhKem m₀ m₁ false
      ec.1 ec.2 pq.1 pq.2 hsetup hpq
  · exact honest_challenge_in_domain spendingPubGen ecdhKem m₀ m₁ true
      ec.1 ec.2 pq.1 pq.2 hsetup hpq

/-- The full tracking handler is the handler used by the original adversary runner. -/
theorem fullTrackingImpl_run_eq_adversary
    {SpendingPub ViewTag Address : Type}
    [DecidableEq (EncapsulationKey mlkem1024 mlkem1024Encoding)]
    [DecidableEq (Ciphertext mlkem1024 mlkem1024Encoding)]
    (challenge : Domain)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool)
    (m₀ m₁ : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
      (EncapsulationKey mlkem1024 mlkem1024Encoding))
    (ann : Scheme3Announcement (Vector UInt8 33)
      (Ciphertext mlkem1024 mlkem1024Encoding) ViewTag Address)
    (cache : (FullDomain →ₒ SharedSecret).QueryCache) (hit : Bool) :
    (simulateQ (fullTrackingImpl challenge) (embedSupported (adv m₀ m₁ ann))).run
        (cache, hit) =
      Scheme3ROSecurity.runAdversary (forgetInput challenge) (embedSupportedAdversary adv)
        m₀ m₁ ann (cache, hit) := rfl

/-- The tracked honest challenge and adversary for one sampled prefix and supported input. -/
noncomputable def prefixAnnouncementBody {SpendingPub ViewTag Address : Type}
    [DecidableEq Domain] (p : HonestPrefix SpendingPub) (challenge : Domain)
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    OracleComp (unifSpec + (Domain →ₒ SharedSecret)) (Bool × Bool) :=
  let m₀ := p.1
  let m₁ := p.2.1
  let b := p.2.2.1
  let ec := p.2.2.2.1
  let pq := p.2.2.2.2
  let m := if b then m₁ else m₀
  restrictedChallengeBody challenge b fun secret =>
    adv m₀ m₁ (⟨ec.1, pq.1⟩, (viewTag secret, stealthAddress m.spendingPub secret))

/-- For a fixed supported honest input, the embedded tracked body is the original adversary
runner seeded by the same challenge query. -/
theorem prefixAnnouncementBody_run_full {SpendingPub ViewTag Address : Type}
    [DecidableEq Domain] [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem1024 mlkem1024Encoding)]
    [DecidableEq (Ciphertext mlkem1024 mlkem1024Encoding)]
    (p : HonestPrefix SpendingPub) (challenge : Domain)
    (hchallenge : forgetInput challenge = honestPrefixInput p)
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    (simulateQ (FullDomain →ₒ SharedSecret).romImpl
      (embedSupported (prefixAnnouncementBody p challenge viewTag stealthAddress adv))).run' ∅ =
    (do
      let (secret, cache) ←
        ((FullDomain →ₒ SharedSecret).randomOracle (honestPrefixInput p)).run ∅
      let m := if p.2.2.1 then p.2.1 else p.1
      let ann : Scheme3Announcement (Vector UInt8 33)
          (Ciphertext mlkem1024 mlkem1024Encoding) ViewTag Address :=
        (⟨p.2.2.2.1.1, p.2.2.2.2.1⟩,
          (viewTag secret, stealthAddress m.spendingPub secret))
      let (guess, state) ← Scheme3ROSecurity.runAdversary (honestPrefixInput p)
        (embedSupportedAdversary adv) p.1 p.2.1 ann (cache, false)
      pure (p.2.2.1 == guess, state.2)) := by
  rw [embedSupported_run']
  change (simulateQ (Domain →ₒ SharedSecret).romImpl
    (restrictedChallengeBody challenge p.2.2.1 _)).run'
      (restrictFullCache (∅ : (FullDomain →ₒ SharedSecret).QueryCache)) = _
  rw [restrictedChallengeBody_run_full]
  simp only [fullTrackingImpl_run_eq_adversary, hchallenge]
  rw [hchallenge]

/-- The supported-query byte-oracle announcement experiment. The `none` branch handles
off-support prefixes without assigning them a false well-formedness proof. The honest
challenge and every adversarial query share one lazy byte-oracle cache. -/
noncomputable def byteAnnouncementExperiment {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq Domain]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    ProbComp (Option (Bool × Bool)) := by
  classical
  exact do
    let p ← honestPrefix spendingPubGen ecdhKem
    if h : ∃ d : Domain, forgetInput d = honestPrefixInput p then
      let challenge := Classical.choose h
      let body := prefixAnnouncementBody p challenge viewTag stealthAddress adv
      let result ← (simulateQ (ByteArray →ₒ SharedSecret).romImpl
        (ByteTupleROGame.routeMixed
          (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator)) body)).run' ∅
      pure (some result)
    else
      pure none

/-- The same supported prefix and tracked body interpreted through the original tuple oracle. -/
noncomputable def fullTupleAnnouncementExperiment
    {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq Domain] [DecidableEq FullDomain]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    ProbComp (Option (Bool × Bool)) := by
  classical
  exact do
    let p ← honestPrefix spendingPubGen ecdhKem
    if h : ∃ d : Domain, forgetInput d = honestPrefixInput p then
      let body := prefixAnnouncementBody p (Classical.choose h) viewTag stealthAddress adv
      let result ← (simulateQ (FullDomain →ₒ SharedSecret).romImpl
        (embedSupported body)).run' ∅
      pure (some result)
    else
      pure none

/-- The original shared-oracle continuation after an honest sampled prefix. -/
noncomputable def realPrefixContinuation {SpendingPub ViewTag Address : Type}
    [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem1024 mlkem1024Encoding)]
    [DecidableEq (Ciphertext mlkem1024 mlkem1024Encoding)]
    (p : HonestPrefix SpendingPub)
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) : ProbComp (Bool × Bool) := do
  let (secret, cache) ←
    ((FullDomain →ₒ SharedSecret).randomOracle (honestPrefixInput p)).run ∅
  let m := if p.2.2.1 then p.2.1 else p.1
  let ann : Scheme3Announcement (Vector UInt8 33)
      (Ciphertext mlkem1024 mlkem1024Encoding) ViewTag Address :=
    (⟨p.2.2.2.1.1, p.2.2.2.2.1⟩,
      (viewTag secret, stealthAddress m.spendingPub secret))
  let (guess, state) ← Scheme3ROSecurity.runAdversary (honestPrefixInput p)
    (embedSupportedAdversary adv) p.1 p.2.1 ann (cache, false)
  pure (p.2.2.1 == guess, state.2)

/-- On honest-prefix support the tuple-side experiment is the original shared-oracle
continuation, with the missing-input branch unreachable. -/
theorem fullTupleAnnouncement_eq_prefixReal
    {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq Domain] [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem1024 mlkem1024Encoding)]
    [DecidableEq (Ciphertext mlkem1024 mlkem1024Encoding)]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    fullTupleAnnouncementExperiment spendingPubGen ecdhKem viewTag stealthAddress adv =
      (do
        let p ← honestPrefix spendingPubGen ecdhKem
        let result ← realPrefixContinuation p viewTag stealthAddress adv
        pure (some result)) := by
  classical
  unfold fullTupleAnnouncementExperiment
  refine bind_congr_of_forall_mem_support _ ?_
  intro p hp
  have h := honestPrefix_input_in_domain spendingPubGen ecdhKem p hp
  simp only [dite_eq_left h]
  rw [prefixAnnouncementBody_run_full p (Classical.choose h) (Classical.choose_spec h)]
  rfl

/-- Sampling the honest prefix and running its shared-oracle continuation is the original
real experiment, with the same component-generated equality on full tuple inputs. -/
theorem realPrefix_eq_experiment
    {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq Domain] [fullEq : DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem1024 mlkem1024Encoding)]
    [DecidableEq (Ciphertext mlkem1024 mlkem1024Encoding)]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    (do
      let p ← honestPrefix spendingPubGen ecdhKem
      realPrefixContinuation p viewTag stealthAddress adv) =
    Scheme3ROSecurity.experiment spendingPubGen ecdhKem mlkem1024KEM viewTag stealthAddress
      (embedSupportedAdversary adv) true := by
  let canonical : DecidableEq FullDomain := tupleDecidableEq
    (V := Vector UInt8 33) (E := EncapsulationKey mlkem1024 mlkem1024Encoding)
    (P := Vector UInt8 33) (C := Ciphertext mlkem1024 mlkem1024Encoding)
    (S := Vector UInt8 32) (Q := SharedSecret)
  have heq : fullEq = canonical := Subsingleton.elim _ _
  rw [heq]
  simp only [honestPrefix, Scheme3ROSecurity.recipientSetup, realPrefixContinuation,
    Scheme3ROSecurity.experiment, honestPrefixInput, bind_assoc, pure_bind, ↓reduceIte]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
  rfl

/-- The tuple-side announcement experiment is exactly the original real experiment with its
successful result wrapped in `some`. -/
theorem fullTupleAnnouncement_eq_real
    {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq Domain] [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem1024 mlkem1024Encoding)]
    [DecidableEq (Ciphertext mlkem1024 mlkem1024Encoding)]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    fullTupleAnnouncementExperiment spendingPubGen ecdhKem viewTag stealthAddress adv =
      some <$> Scheme3ROSecurity.experiment spendingPubGen ecdhKem mlkem1024KEM
        viewTag stealthAddress (embedSupportedAdversary adv) true := by
  rw [fullTupleAnnouncement_eq_prefixReal,
    ← realPrefix_eq_experiment spendingPubGen ecdhKem viewTag stealthAddress adv]
  simp only [map_eq_bind_pure_comp, bind_assoc]
  apply bind_congr
  intro p
  apply bind_congr
  intro result
  rfl

/-- Adding the successful-announcement constructor preserves supported byte transport. -/
theorem supported_byte_full_some_evalDist [DecidableEq Domain] [DecidableEq FullDomain]
    (body : OracleComp (unifSpec + (Domain →ₒ SharedSecret)) (Bool × Bool)) :
    𝒟[some <$> (simulateQ (ByteArray →ₒ SharedSecret).romImpl
      (ByteTupleROGame.routeMixed
        (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator)) body)).run' ∅] =
    𝒟[some <$> (simulateQ (FullDomain →ₒ SharedSecret).romImpl
      (embedSupported body)).run' ∅] :=
  (EvalDistEq.map_congr some
    (EvalDistEq.of_evalDist_eq (supported_byte_full_evalDist body))).evalDist_eq

/-- Routing the complete supported-prefix experiment through bytes preserves its output law
relative to the full tuple oracle. Neither side represents off-image adversarial queries. -/
theorem byteAnnouncement_eq_fullTuple
    {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq Domain] [DecidableEq FullDomain]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    𝒟[byteAnnouncementExperiment spendingPubGen ecdhKem viewTag stealthAddress adv] =
      𝒟[fullTupleAnnouncementExperiment spendingPubGen ecdhKem viewTag stealthAddress adv] := by
  classical
  unfold byteAnnouncementExperiment fullTupleAnnouncementExperiment
  refine evalDist_bind_congr' _ fun p => ?_
  split
  · simpa only [bind_pure_comp] using supported_byte_full_some_evalDist
      (prefixAnnouncementBody p (Classical.choose ‹_›) viewTag stealthAddress adv)
  · rfl

/-- The supported mixed-byte announcement experiment has the original real experiment's
verdict-and-hit law. Its adversary can issue exactly the queries represented in `Domain`. -/
theorem byteAnnouncement_eq_real
    {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq Domain] [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem1024 mlkem1024Encoding)]
    [DecidableEq (Ciphertext mlkem1024 mlkem1024Encoding)]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    𝒟[byteAnnouncementExperiment spendingPubGen ecdhKem viewTag stealthAddress adv] =
      𝒟[some <$> Scheme3ROSecurity.experiment spendingPubGen ecdhKem mlkem1024KEM
        viewTag stealthAddress (embedSupportedAdversary adv) true] := by
  rw [byteAnnouncement_eq_fullTuple, fullTupleAnnouncement_eq_real]

/-- The supported mixed-byte announcement experiment has the output law of the actual
oracle-aware announcement experiment with the embedded supported-query adversary. This is
ideal-oracle transport, not an equality between deterministic SHA3 and a random oracle. -/
theorem byteAnnouncement_eq_oracleAnnouncement
    {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq Domain] [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem1024 mlkem1024Encoding)]
    [DecidableEq (Ciphertext mlkem1024 mlkem1024Encoding)]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewingPublicOfSecret : ViewingSecret → Vector UInt8 33)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem1024 mlkem1024Encoding → EncapsulationKey mlkem1024 mlkem1024Encoding)
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    𝒟[byteAnnouncementExperiment spendingPubGen ecdhKem viewTag stealthAddress adv] =
      𝒟[Scheme3ROSecurityJoin.oracleAnnouncementExperiment spendingPubGen ecdhKem mlkem1024KEM
        viewingPublicOfSecret encapsulationPublicOfSecret viewTag stealthAddress
        (embedSupportedAdversary adv)] := by
  rw [Scheme3ROSecurityJoin.oracleAnnouncementExperiment_eq_real]
  exact byteAnnouncement_eq_real spendingPubGen ecdhKem viewTag stealthAddress adv

/-- Honest ML-KEM key generation and encapsulation supply size-correct components. This does
not constrain direct adversarial queries. -/
theorem honest_mlkem_components_well_formed
    (ek : EncapsulationKey mlkem1024 mlkem1024Encoding)
    (dk : DecapsulationKey mlkem1024 mlkem1024Encoding)
    (ct : Ciphertext mlkem1024 mlkem1024Encoding) (secret : SharedSecret)
    (hkey : (ek, dk) ∈ support mlkem1024KEM.keygen)
    (hct : (ct, secret) ∈ support (mlkem1024KEM.encaps ek)) :
    ek ∈ mlkem1024WellFormedEk ∧ ct ∈ mlkem1024WellFormedCt :=
  ⟨(mlkem1024KEM_keygen_support_wf ek dk hkey).1,
    mlkem1024KEM_encaps_support_wf ek ct secret hct⟩

/-- For an embedded adversary that cannot query the combiner, the ML-KEM instance of the
existing passive experiment has identical real and ideal computations. This is not a result for
adversaries with public random-oracle access. -/
theorem mlkem_embed_real_eq_ideal
    {SpendingPub ViewingPub ViewingSecret EphemeralPub EcdhSecret ViewTag Address : Type}
    [DecidableEq ViewingPub] [DecidableEq EphemeralPub] [DecidableEq EcdhSecret]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret)
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : StealthScheme.UnlinkAdv
      (Scheme3MetaAddress SpendingPub ViewingPub
        (EncapsulationKey mlkem1024 mlkem1024Encoding))
      (Scheme3Announcement EphemeralPub (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address)) :
    Scheme3ROSecurity.experiment spendingPubGen ecdhKem mlkem1024KEM viewTag stealthAddress
        (Scheme3ROSecurity.embed adv) true =
      Scheme3ROSecurity.experiment spendingPubGen ecdhKem mlkem1024KEM viewTag stealthAddress
        (Scheme3ROSecurity.embed adv) false :=
  Scheme3ROSecurity.experiment_embed_real_eq_ideal spendingPubGen ecdhKem mlkem1024KEM
    viewTag stealthAddress adv

/-- The supported-byte real/ideal hop for the ML-KEM-1024 reference profile. The two
component hit bounds remain explicit; this does not assert deterministic SHA3 is a random oracle
or cover queries outside the supported domain. -/
theorem byteAnnouncement_real_ideal_le_1024
    {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq Domain] [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem1024 mlkem1024Encoding)]
    [DecidableEq (Ciphertext mlkem1024 mlkem1024Encoding)]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewingPublicOfSecret : ViewingSecret → Vector UInt8 33)
    (encapsulationPublicOfSecret :
      DecapsulationKey mlkem1024 mlkem1024Encoding → EncapsulationKey mlkem1024 mlkem1024Encoding)
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool)
    (q : Nat) (hq : Scheme3ROSecurity.MakesAtMostQueries (embedSupportedAdversary adv) q) :
    measureETVDist
      (byteAnnouncementExperiment spendingPubGen ecdhKem viewTag stealthAddress adv)
      (some <$> Scheme3ROSecurity.experiment spendingPubGen ecdhKem mlkem1024KEM
        viewTag stealthAddress (embedSupportedAdversary adv) false) ≤
    min
      ((Scheme3ROSecurity.ecdhHitBound spendingPubGen ecdhKem mlkem1024KEM
          viewTag stealthAddress (embedSupportedAdversary adv) q false +
        Scheme3ROSecurity.ecdhHitBound spendingPubGen ecdhKem mlkem1024KEM
          viewTag stealthAddress (embedSupportedAdversary adv) q true) / 2)
      ((Scheme3ROSecurity.mlkemHitBound spendingPubGen ecdhKem mlkem1024KEM
          viewTag stealthAddress (embedSupportedAdversary adv) q false +
        Scheme3ROSecurity.mlkemHitBound spendingPubGen ecdhKem mlkem1024KEM
          viewTag stealthAddress (embedSupportedAdversary adv) q true) / 2) := by
  unfold measureETVDist
  rw [byteAnnouncement_eq_oracleAnnouncement spendingPubGen ecdhKem viewingPublicOfSecret
    encapsulationPublicOfSecret viewTag stealthAddress adv]
  exact Scheme3ROSecurityJoin.oracleAnnouncementExperiment_real_ideal_le spendingPubGen ecdhKem
    mlkem1024KEM viewingPublicOfSecret encapsulationPublicOfSecret viewTag stealthAddress
    (embedSupportedAdversary adv) q hq

/-- The challenge is queried once. An absent continuation aborts without invoking the
adversary; otherwise its verdict and direct-query hit flag are retained. -/
noncomputable def guardedChallengeBody [DecidableEq Domain] (challenge : Domain) (b : Bool)
    (adversary : SharedSecret → Option (OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool)) :
    OracleComp (unifSpec + (Domain →ₒ SharedSecret)) (Option (Bool × Bool)) := do
  let secret ← (unifSpec + (Domain →ₒ SharedSecret)).query (Sum.inr challenge)
  match adversary secret with
  | none => pure none
  | some body =>
    let (guess, hit) ← (simulateQ (trackedRestrictedImpl challenge) body).run false
    pure (some (b == guess, hit))

/-- The guarded continuation shares the honest query's cache and does not run on failure. -/
theorem guardedChallengeBody_run [DecidableEq Domain] (challenge : Domain) (b : Bool)
    (adversary : SharedSecret → Option (OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool))
    (cache : (Domain →ₒ SharedSecret).QueryCache) :
    (simulateQ (Domain →ₒ SharedSecret).romImpl
      (guardedChallengeBody challenge b adversary)).run cache =
    (do
      let (secret, cache) ← ((Domain →ₒ SharedSecret).randomOracle challenge).run cache
      match adversary secret with
      | none => pure (none, cache)
      | some body =>
        let (guess, state) ← (simulateQ (restrictedTrackingImpl challenge) body).run (cache, false)
        pure (some (b == guess, state.2), state.1)) := by
  simp only [guardedChallengeBody, simulateQ_bind, simulateQ_spec_query,
    OracleSpec.romImpl_apply_inr, StateT.run_bind]
  apply bind_congr
  intro p
  rcases p with ⟨secret, cache⟩
  cases h : adversary secret with
  | none => simp only [simulateQ_pure, StateT.run_pure]
  | some body =>
    simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      restrictedTracking_run_eq_nested, map_eq_bind_pure_comp, Function.comp_apply,
      bind_assoc, pure_bind]

/-- The guarded supported run agrees with the full-domain tracked run. -/
theorem guardedChallengeBody_run_full [DecidableEq Domain] [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem1024 mlkem1024Encoding)]
    [DecidableEq (Ciphertext mlkem1024 mlkem1024Encoding)]
    (challenge : Domain) (b : Bool)
    (adversary : SharedSecret → Option (OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool))
    (cache : (FullDomain →ₒ SharedSecret).QueryCache) :
    (simulateQ (Domain →ₒ SharedSecret).romImpl
      (guardedChallengeBody challenge b adversary)).run' (restrictFullCache cache) =
    (do
      let (secret, nextCache) ←
        ((FullDomain →ₒ SharedSecret).randomOracle (forgetInput challenge)).run cache
      match adversary secret with
      | none => pure none
      | some body =>
        let (guess, state) ← (simulateQ (fullTrackingImpl challenge)
          (embedSupported body)).run (nextCache, false)
        pure (some (b == guess, state.2))) := by
  rw [StateT.run'_eq, guardedChallengeBody_run, ← forget_query_coupling challenge cache]
  simp only [map_bind, bind_map_left]
  apply bind_congr
  intro p
  rcases p with ⟨secret, nextCache⟩
  simp only [Prod.map_apply, id_eq]
  cases adversary secret with
  | none => simp only [map_pure]
  | some body =>
    have ht := supported_tracking_run_verdict challenge b body nextCache false
    have hh := congrArg (fun q : ProbComp (Bool × RestrictedTrackingState) =>
      (fun z => some (z.1, z.2.2)) <$> q) ht
    simp only [Functor.map_map] at hh
    simpa only [map_eq_bind_pure_comp, Function.comp_def, Prod.map_apply, id_eq,
      bind_assoc, pure_bind] using hh.symm

/-- A guarded announcement body on one supported honest prefix. -/
noncomputable def guardedPrefixBody {SpendingPub ViewTag Address : Type}
    [DecidableEq Domain] (p : HonestPrefix SpendingPub) (challenge : Domain)
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Option Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    OracleComp (unifSpec + (Domain →ₒ SharedSecret)) (Option (Bool × Bool)) :=
  guardedChallengeBody challenge p.2.2.1 fun secret =>
    (stealthAddress (if p.2.2.1 then p.2.1.spendingPub else p.1.spendingPub) secret).map
      fun address => adv p.1 p.2.1
        (⟨p.2.2.2.1.1, p.2.2.2.2.1⟩, (viewTag secret, address))

/-- The guarded supported-byte game uses a single byte-oracle cache. An invalid
address aborts before the adversary runs; off-support prefixes also abort. -/
noncomputable def guardedByteAnnouncementExperiment
    {SpendingPub ViewingSecret ViewTag Address : Type} [DecidableEq Domain]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Option Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    ProbComp (Option (Bool × Bool)) := by
  classical
  exact do
    let p ← honestPrefix spendingPubGen ecdhKem
    if h : ∃ d : Domain, forgetInput d = honestPrefixInput p then
      (simulateQ (ByteArray →ₒ SharedSecret).romImpl
        (ByteTupleROGame.routeMixed
          (ByteTupleROGame.encodeCombiner packers (asciiBytes domainSeparator))
          (guardedPrefixBody p (Classical.choose h) viewTag stealthAddress adv))).run' ∅
    else pure none

set_option maxHeartbeats 1000000 in
/-- The guarded byte game has the original guarded real game's distribution. This
transport covers supported queries only, not concrete secp point/x-only/retry behavior. -/
theorem guardedByteAnnouncement_eq_real
    {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq Domain] [fullEq : DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem1024 mlkem1024Encoding)]
    [DecidableEq (Ciphertext mlkem1024 mlkem1024Encoding)]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Option Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool) :
    𝒟[guardedByteAnnouncementExperiment spendingPubGen ecdhKem viewTag stealthAddress adv] =
    𝒟[Scheme3ROSecurity.guardedExperiment spendingPubGen ecdhKem mlkem1024KEM
      viewTag stealthAddress (embedSupportedAdversary adv) true] := by
  classical
  have heq : fullEq = (tupleDecidableEq : DecidableEq FullDomain) := Subsingleton.elim _ _
  have hp : 𝒟[guardedByteAnnouncementExperiment spendingPubGen ecdhKem viewTag
      stealthAddress adv] = 𝒟[(do
      let p ← honestPrefix spendingPubGen ecdhKem
      let (secret, cache) ←
        ((FullDomain →ₒ SharedSecret).randomOracle (honestPrefixInput p)).run ∅
      let m := if p.2.2.1 then p.2.1 else p.1
      match stealthAddress m.spendingPub secret with
      | none => pure none
      | some address =>
        let ann : Scheme3Announcement (Vector UInt8 33)
            (Ciphertext mlkem1024 mlkem1024Encoding) ViewTag Address :=
          (⟨p.2.2.2.1.1, p.2.2.2.2.1⟩, (viewTag secret, address))
        let (guess, state) ← Scheme3ROSecurity.runAdversary (honestPrefixInput p)
          (embedSupportedAdversary adv) p.1 p.2.1 ann (cache, false)
        pure (some (p.2.2.1 == guess, state.2)))] := by
    unfold guardedByteAnnouncementExperiment
    refine evalDist_bind_congr_of_support _ _ _ fun p hp => ?_
    have h := honestPrefix_input_in_domain spendingPubGen ecdhKem p hp
    simp only [dite_eq_left h]
    rw [supported_byte_full_evalDist, embedSupported_run']
    rw [guardedPrefixBody, guardedChallengeBody_run_full]
    rw [Classical.choose_spec h]
    apply congrArg (fun c : ProbComp (Option (Bool × Bool)) => 𝒟[c])
    apply bind_congr
    intro x
    rcases x with ⟨secret, cache⟩
    have hm : (if p.2.2.1 then p.2.1 else p.1).spendingPub =
        (if p.2.2.1 then p.2.1.spendingPub else p.1.spendingPub) := by
      cases p.2.2.1 <;> rfl
    rw [hm]
    cases hs : stealthAddress (if p.2.2.1 then p.2.1.spendingPub else p.1.spendingPub)
        secret with
    | none => simp only [hs, Option.map_none]
    | some address =>
      simp only [hs, Option.map_some, fullTrackingImpl_run_eq_adversary,
        Classical.choose_spec h]
  rw [hp]
  apply congrArg (fun c : ProbComp (Option (Bool × Bool)) => 𝒟[c])
  rw [heq]
  simp only [honestPrefix, Scheme3ROSecurity.recipientSetup,
    Scheme3ROSecurity.guardedExperiment, honestPrefixInput, bind_assoc, pure_bind, ↓reduceIte]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
  rfl

/-- Guarded supported-byte real/ideal hop. The minimum retains the two averaged
component hit bounds for the zero-query guard adapter. No concrete secp transport,
retry semantics, or deterministic SHA3-to-random-oracle equivalence is asserted. -/
theorem guardedByteAnnouncement_real_ideal_le_1024
    {SpendingPub ViewingSecret ViewTag Address : Type}
    [DecidableEq Domain] [DecidableEq FullDomain]
    [DecidableEq (EncapsulationKey mlkem1024 mlkem1024Encoding)]
    [DecidableEq (Ciphertext mlkem1024 mlkem1024Encoding)]
    (spendingPubGen : ProbComp SpendingPub)
    (ecdhKem : KEM (Vector UInt8 33) ViewingSecret (Vector UInt8 33) (Vector UInt8 32))
    (viewTag : SharedSecret → ViewTag)
    (stealthAddress : SpendingPub → SharedSecret → Option Address)
    (adv : Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3MetaAddress SpendingPub (Vector UInt8 33)
        (EncapsulationKey mlkem1024 mlkem1024Encoding) →
      Scheme3Announcement (Vector UInt8 33) (Ciphertext mlkem1024 mlkem1024Encoding)
        ViewTag Address →
      OracleComp (unifSpec + (Domain →ₒ SharedSecret)) Bool)
    (q : Nat) (hq : Scheme3ROSecurity.MakesAtMostQueries (embedSupportedAdversary adv) q) :
    measureETVDist
      (guardedByteAnnouncementExperiment spendingPubGen ecdhKem viewTag stealthAddress adv)
      (Scheme3ROSecurity.guardedExperiment spendingPubGen ecdhKem mlkem1024KEM
        viewTag stealthAddress (embedSupportedAdversary adv) false) ≤
    min
      ((Scheme3ROSecurity.ecdhHitBound spendingPubGen ecdhKem mlkem1024KEM viewTag stealthAddress
          (Scheme3ROSecurity.guardAdversary (embedSupportedAdversary adv)) q false +
        Scheme3ROSecurity.ecdhHitBound spendingPubGen ecdhKem mlkem1024KEM viewTag stealthAddress
          (Scheme3ROSecurity.guardAdversary (embedSupportedAdversary adv)) q true) / 2)
      ((Scheme3ROSecurity.mlkemHitBound spendingPubGen ecdhKem mlkem1024KEM viewTag stealthAddress
          (Scheme3ROSecurity.guardAdversary (embedSupportedAdversary adv)) q false +
        Scheme3ROSecurity.mlkemHitBound spendingPubGen ecdhKem mlkem1024KEM viewTag stealthAddress
          (Scheme3ROSecurity.guardAdversary (embedSupportedAdversary adv)) q true) / 2) := by
  unfold measureETVDist
  rw [guardedByteAnnouncement_eq_real spendingPubGen ecdhKem viewTag stealthAddress adv]
  exact Scheme3ROSecurity.guardedExperiment_real_ideal_le_min spendingPubGen ecdhKem
    mlkem1024KEM viewTag stealthAddress (embedSupportedAdversary adv) q hq

end PqStealth.Scheme3ROByteJoin
