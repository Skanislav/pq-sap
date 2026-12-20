import PqStealth.HybridCombineLink
import VCVio.OracleComp.QueryTracking.RandomOracle.RoutingLens
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

open OracleComp OracleSpec

namespace PqStealth
namespace ByteTupleROGame

open PqStealth.Erc8441

variable {D K X : Type} [DecidableEq D] [DecidableEq ByteArray] [SampleableType K]

/-- The restriction of a byte-input oracle cache to encoded tuple inputs. -/
def restrictCache (encode : D → ByteArray) (cache : (ByteArray →ₒ K).QueryCache) :
    (D →ₒ K).QueryCache := OracleSpec.QueryCache.ofFn fun d => cache (encode d)

/-- At each adaptive query, injective routing preserves both the answer and the restricted cache. -/
theorem query_coupling (encode : D → ByteArray) (hinj : Function.Injective encode)
    (d : D) (cache : (ByteArray →ₒ K).QueryCache) :
    Prod.map id (restrictCache encode) <$>
      ((ByteArray →ₒ K).randomOracle (encode d)).run cache =
        ((D →ₒ K).randomOracle d).run (restrictCache encode cache) := by
  have update (k : K) :
      restrictCache encode (cache.cacheQuery (encode d) k) =
        (restrictCache encode cache).cacheQuery d k := by
    apply OracleSpec.QueryCache.ext
    intro d'
    by_cases h : d' = d
    · subst d'
      simp only [restrictCache, OracleSpec.QueryCache.ofFn_apply,
        OracleSpec.QueryCache.cacheQuery_self]
    · have he : encode d' ≠ encode d := fun eq => h (hinj eq)
      simp only [restrictCache, OracleSpec.QueryCache.ofFn_apply,
        OracleSpec.QueryCache.cacheQuery_of_ne _ _ he,
        OracleSpec.QueryCache.cacheQuery_of_ne _ _ h]
  rw [randomOracle.run_eq, randomOracle.run_eq]
  cases h : cache (encode d) with
  | some k =>
      simp only [restrictCache, OracleSpec.QueryCache.ofFn_apply, h, map_pure,
        Prod.map_apply, id_eq]
  | none =>
      simp only [restrictCache, OracleSpec.QueryCache.ofFn_apply, h, map_bind,
        map_pure, Prod.map_apply, id_eq]
      exact bind_congr fun k => congrArg (pure ∘ Prod.mk k) (update k)

/-- Every adaptive tuple-oracle program has the same joint answer/restricted-cache law after
routing its queries into an injectively encoded byte-input lazy random oracle. -/
theorem adaptive_coupling (encode : D → ByteArray) (hinj : Function.Injective encode)
    (program : OracleComp (D →ₒ K) X) (cache : (ByteArray →ₒ K).QueryCache) :
    Prod.map id (restrictCache encode) <$>
      (simulateQ (ByteArray →ₒ K).randomOracle
        (OracleComp.RandomOracleRouting.route encode program)).run cache =
      (simulateQ (D →ₒ K).randomOracle program).run (restrictCache encode cache) := by
  rw [OracleComp.RandomOracleRouting.route, OracleComp.simulateQ_mapLens]
  refine OracleComp.map_run_simulateQ_eq_of_query_map_eq
    _ _ (restrictCache encode) ?_ program cache
  intro d s
  simpa only [QueryImpl.comapLens_apply, OracleComp.RandomOracleRouting.lens,
    id_map] using query_coupling encode hinj d s

/-- Starting with empty caches, adaptive encoded and tuple lazy oracles have equal output laws. -/
theorem adaptive_evalDist [MeasurableSpace X]
    (encode : D → ByteArray) (hinj : Function.Injective encode)
    (program : OracleComp (D →ₒ K) X) :
    𝒟[(simulateQ (ByteArray →ₒ K).randomOracle
      (OracleComp.RandomOracleRouting.route encode program)).run' ∅] =
    𝒟[(simulateQ (D →ₒ K).randomOracle program).run' ∅] := by
  have h := adaptive_coupling encode hinj program (∅ : (ByteArray →ₒ K).QueryCache)
  have he : restrictCache encode (∅ : (ByteArray →ₒ K).QueryCache) = ∅ := by
    apply OracleSpec.QueryCache.ext
    intro d
    rfl
  rw [he] at h
  have hh := congrArg (fun p : ProbComp (X × (D →ₒ K).QueryCache) => Prod.fst <$> p) h
  have hf : (fun a : X × (ByteArray →ₒ K).QueryCache =>
      (Prod.map id (restrictCache encode) a).1) = Prod.fst := by
    funext a
    cases a
    rfl
  rw [Functor.map_map, hf] at hh
  exact congrArg (fun p : ProbComp X => 𝒟[p]) hh

/-- Route hash inputs through `encode` while leaving uniform queries and all answers unchanged. -/
def mixedLens (encode : D → ByteArray) :
    PFunctor.Lens (unifSpec + (D →ₒ K)).toPFunctor
      (unifSpec + (ByteArray →ₒ K)).toPFunctor where
  toFunA := Sum.map id encode
  toFunB := fun t => match t with
    | .inl _ => id
    | .inr _ => id

/-- Route an entire mixed sampling/hash computation without resetting its oracle cache. -/
def routeMixed (encode : D → ByteArray)
    (body : OracleComp (unifSpec + (D →ₒ K)) X) :
    OracleComp (unifSpec + (ByteArray →ₒ K)) X :=
  body.mapLens (mixedLens encode)

/-- The joint result and restricted cache agree for an entire mixed computation.
Only encoded hash queries are exposed: off-image byte queries are not represented. -/
theorem mixed_run (encode : D → ByteArray) (hinj : Function.Injective encode)
    (body : OracleComp (unifSpec + (D →ₒ K)) X)
    (cache : (ByteArray →ₒ K).QueryCache) :
    Prod.map id (restrictCache encode) <$>
      (simulateQ (ByteArray →ₒ K).romImpl (routeMixed encode body)).run cache =
    (simulateQ (D →ₒ K).romImpl body).run (restrictCache encode cache) := by
  rw [routeMixed, OracleComp.simulateQ_mapLens]
  refine OracleComp.map_run_simulateQ_eq_of_query_map_eq
    _ _ (restrictCache encode) ?_ body cache
  intro t s
  cases t with
  | inl n =>
      simp only [QueryImpl.comapLens_apply, mixedLens, Sum.map_inl, id_eq, id_map]
      rw [roSim.run_apply_inl, roSim.run_apply_inl, Functor.map_map]
      rfl
  | inr d =>
      simpa only [QueryImpl.comapLens_apply, mixedLens, Sum.map_inr, id_map,
        OracleSpec.romImpl_apply_inr] using query_coupling encode hinj d s

/-- Empty caches give the same output law for a whole mixed computation. -/
theorem mixed_evalDist [MeasurableSpace X] (encode : D → ByteArray)
    (hinj : Function.Injective encode) (body : OracleComp (unifSpec + (D →ₒ K)) X) :
    𝒟[(simulateQ (ByteArray →ₒ K).romImpl (routeMixed encode body)).run' ∅] =
    𝒟[(simulateQ (D →ₒ K).romImpl body).run' ∅] := by
  have h := mixed_run encode hinj body (∅ : (ByteArray →ₒ K).QueryCache)
  have he : restrictCache encode (∅ : (ByteArray →ₒ K).QueryCache) = ∅ := by
    apply OracleSpec.QueryCache.ext
    intro d
    rfl
  rw [he] at h
  have hh := congrArg (fun p : ProbComp (X × (D →ₒ K).QueryCache) => Prod.fst <$> p) h
  have hf : (fun a : X × (ByteArray →ₒ K).QueryCache =>
      (Prod.map id (restrictCache encode) a).1) = Prod.fst := by
    funext a
    cases a
    rfl
  rw [Functor.map_map, hf] at hh
  exact congrArg (fun p : ProbComp X => 𝒟[p]) hh

omit [DecidableEq D] [DecidableEq ByteArray] [SampleableType K] in
/-- Fixed-function representation is separate from ideal random-oracle transport. No
injectivity is needed, and this does not assert that a fixed function is a random oracle. -/
theorem mixed_fixed (encode : D → ByteArray) (H : ByteArray → K)
    (body : OracleComp (unifSpec + (D →ₒ K)) X) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn H)) (routeMixed encode body) =
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (H ∘ encode))) body := by
  rw [routeMixed, OracleComp.simulateQ_mapLens]
  congr 1
  apply QueryImpl.ext
  intro t
  cases t with
  | inl n =>
      simp only [QueryImpl.comapLens_apply, mixedLens, Sum.map_inl, id_eq, id_map]
      rfl
  | inr d =>
      simp only [QueryImpl.comapLens_apply, mixedLens, Sum.map_inr, id_map]
      rfl

/-- An adaptive three-query client: the middle query depends on the first answer, and the final
query repeats the first input, exercising consistency of both lazy caches. -/
def repeatedClient : OracleComp (Bool →ₒ Bool) (Bool × Bool × Bool) := do
  let first ← (query (spec := Bool →ₒ Bool) true : OracleComp (Bool →ₒ Bool) Bool)
  let middle ← (query (spec := Bool →ₒ Bool) first : OracleComp (Bool →ₒ Bool) Bool)
  let repeated ← (query (spec := Bool →ₒ Bool) true : OracleComp (Bool →ₒ Bool) Bool)
  return (first, middle, repeated)

/-- Injectively encoded repeated queries have exactly the adaptive tuple-oracle output law. -/
theorem repeatedClient_evalDist (encode : Bool → ByteArray)
    (hinj : Function.Injective encode) :
    𝒟[(simulateQ (ByteArray →ₒ Bool).randomOracle
      (OracleComp.RandomOracleRouting.route encode repeatedClient)).run' ∅] =
    𝒟[(simulateQ (Bool →ₒ Bool).randomOracle repeatedClient).run' ∅] :=
  adaptive_evalDist encode hinj repeatedClient

/-- Well-formed six-tuples restrict only the ML-KEM key and ciphertext components. -/
abbrev WellFormedInput (V E P C S : Type) (wfE : Set E) (wfC : Set C) :=
  V × { e : E // e ∈ wfE } × P × { c : C // c ∈ wfC } × S × MLKEM.SharedSecret

/-- Pack the well-formed tuple into the byte preimage used by the combiner. -/
def encodeCombiner {V E P C S : Type} {ekBytes ctBytes : Nat} {wfE : Set E} {wfC : Set C}
    (pk : CombinerPackers V E P C S ekBytes ctBytes) (ds : ByteArray)
    (x : WellFormedInput V E P C S wfE wfC) : ByteArray :=
  combineInput pk ds x.1 x.2.1.val x.2.2.1 x.2.2.2.1.val x.2.2.2.2.1 x.2.2.2.2.2

omit [DecidableEq ByteArray] in
/-- The protocol preimage is injective on the size-correct ML-KEM input subset. -/
theorem encodeCombiner_injective {V E P C S : Type} {ekBytes ctBytes : Nat}
    {wfE : Set E} {wfC : Set C}
    (pk : CombinerPackers V E P C S ekBytes ctBytes) (hpk : pk.InjOn wfE wfC)
    (ds : ByteArray) :
    Function.Injective (encodeCombiner (wfE := wfE) (wfC := wfC) pk ds) := by
  intro x y h
  rcases x with ⟨v, e, p, c, s, q⟩
  rcases y with ⟨v', e', p', c', s', q'⟩
  obtain ⟨hv, he, hp, hc, hs, hq⟩ :=
    combineInput_injective hpk ds e.property e'.property c.property c'.property h
  have he' : e = e' := Subtype.ext he
  have hc' : c = c' := Subtype.ext hc
  simpa only [Prod.mk.injEq, he', hc', and_self, true_and, and_true] using
    (show v = v' ∧ e = e' ∧ p = p' ∧ c = c' ∧ s = s' ∧ q = q' from
      ⟨hv, he', hp, hc', hs, hq⟩)

/-- The full adaptive game law for well-formed combiner inputs, with no global assumption on
the (infinite) ciphertext representation and no claim about deterministic SHA3 output. -/
theorem combiner_adaptive_evalDist {V E P C S K X : Type} {ekBytes ctBytes : Nat}
    {wfE : Set E} {wfC : Set C}
    [DecidableEq (WellFormedInput V E P C S wfE wfC)]
    [SampleableType K] [MeasurableSpace X]
    (pk : CombinerPackers V E P C S ekBytes ctBytes) (hpk : pk.InjOn wfE wfC)
    (ds : ByteArray) (program : OracleComp (WellFormedInput V E P C S wfE wfC →ₒ K) X) :
    𝒟[(simulateQ (ByteArray →ₒ K).randomOracle
      (OracleComp.RandomOracleRouting.route (encodeCombiner pk ds) program)).run' ∅] =
    𝒟[(simulateQ (WellFormedInput V E P C S wfE wfC →ₒ K).randomOracle
      program).run' ∅] :=
  adaptive_evalDist (encodeCombiner pk ds) (encodeCombiner_injective pk hpk ds) program

/-- At the ERC-8441 widths, the byte-oracle and tuple-oracle adaptive games agree on
size-correct ML-KEM-768 keys and ciphertexts with the protocol domain separator. -/
theorem mlkem768_adaptive_evalDist {K X : Type}
    [SampleableType K] [MeasurableSpace X]
    [DecidableEq (WellFormedInput (Vector UInt8 33)
      (MLKEM.EncapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding)
      (Vector UInt8 33)
      (MLKEM.Ciphertext MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding)
      (Vector UInt8 32) mlkem768WellFormedEk mlkem768WellFormedCt)]
    (program : OracleComp
      (WellFormedInput (Vector UInt8 33)
        (MLKEM.EncapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding)
        (Vector UInt8 33)
        (MLKEM.Ciphertext MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding)
        (Vector UInt8 32) mlkem768WellFormedEk mlkem768WellFormedCt →ₒ K) X) :
    𝒟[(simulateQ (ByteArray →ₒ K).randomOracle
      (OracleComp.RandomOracleRouting.route
        (encodeCombiner
          (⟨id, mlkem768EkPacker, id, mlkem768CtPacker, id⟩ :
            CombinerPackers (Vector UInt8 33)
              (MLKEM.EncapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding)
              (Vector UInt8 33)
              (MLKEM.Ciphertext MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding)
              (Vector UInt8 32))
          (asciiBytes domainSeparator)) program)).run' ∅] =
    𝒟[(simulateQ
      (WellFormedInput (Vector UInt8 33)
        (MLKEM.EncapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding)
        (Vector UInt8 33)
        (MLKEM.Ciphertext MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding)
        (Vector UInt8 32) mlkem768WellFormedEk mlkem768WellFormedCt →ₒ K).randomOracle
      program).run' ∅] :=
  combiner_adaptive_evalDist
    (⟨id, mlkem768EkPacker, id, mlkem768CtPacker, id⟩ :
      CombinerPackers (Vector UInt8 33)
        (MLKEM.EncapsulationKey MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding)
        (Vector UInt8 33)
        (MLKEM.Ciphertext MLKEM.mlkem768 MLKEM.Concrete.mlkem768Encoding)
        (Vector UInt8 32))
    combinerPackers768_injOn_witness (asciiBytes domainSeparator) program

end ByteTupleROGame
end PqStealth
