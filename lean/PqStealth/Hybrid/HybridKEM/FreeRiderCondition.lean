import PqStealth.KEM.KEMAnonymity.Basic

/-!
# The classical free-rider condition

`CiphertextFreeRider` (Bao–Pan Lemma 4), with an inhabitant (`dhShapeKEM`) and a negative control (`pkEmbeddingKEM`) showing the predicate is neither vacuous nor trivial.

## Main definitions

* `PqStealth.CiphertextFreeRider`: the leg's ciphertext marginal does not depend on the
  recipient's public key

## References

* [BP26]: the free-rider property of the classical leg (Lemma 4)
-/

open OracleComp OracleSpec

namespace PqStealth

/-! ## The classical free-rider condition (Bao–Pan Lemma 4)

A parallel hybrid's ciphertext (ANO-CPA) anonymity is an AND of its legs, but a
leg whose ciphertext does not depend on the recipient contributes *exactly zero*
to the sum bound: it reveals which key it is for only through the other leg.
`CiphertextFreeRider` is that recipient-independence condition on the
ciphertext marginal. It is a predicate over an arbitrary KEM — the ML-KEM
instantiations that consume it live elsewhere; the definition and its
non-vacuity controls belong here, with the `parallel` machinery they
constrain. -/

/-- **The free-rider property of the classical leg (Bao–Pan Lemma 4), as a
named hypothesis.** The leg's *ciphertext* marginal must not depend on the
recipient's public key; the shared secret may (and must) depend on it.

Two formulation traps this avoids:

* Comparing the whole `(C, K)` pair would be **far too strong**: for an ECDH
  leg, `encaps (gˣ)` emits `(gʳ, gˣʳ)`, which lies on the line `{(h, hˣ)}` — a
  different key gives a different line, so joint equality fails for every real
  DH leg. Worse, a correct KEM (*some* decapsulation returns the encapsulated
  key) with key-independent pairs would let any honestly generated secret key
  open every ciphertext.
* Requiring `[MeasurableSpace EphemeralPub]` as a *parameter* makes the
  predicate hold for every KEM: under the bottom σ-algebra all probability measures
  coincide, so a caller could discharge it for free.

So the instance is quantified **inside** (`∀ [MeasurableSpace _]`), which is
also the shape `OracleComp.evalDist_bind_congr_left_of_forall` consumes, so the
hypothesis is directly usable under a bind. -/
def CiphertextFreeRider
    {ViewingPub ViewingSecret EphemeralPub EcdhSecret : Type}
    (ecdhKem : KEM ViewingPub ViewingSecret EphemeralPub EcdhSecret) : Prop :=
  ∀ [MeasurableSpace EphemeralPub] (pk pk' : ViewingPub),
    𝒟[Prod.fst <$> ecdhKem.encaps pk] = 𝒟[Prod.fst <$> ecdhKem.encaps pk']

/-! ## `CiphertextFreeRider` is a real constraint: a witness and a negative
control

The hypothesis is easy to mis-state — the first attempt at it compared the whole
`(C, K)` pair, which no usable KEM satisfies, and the second made the measurable
structure a parameter, which made it vacuously true. Both would have been caught
by asking whether the predicate is *inhabited* and whether it *fails* where it
should. These two declarations are that check, kept in-tree so the next
formulation change trips over them.

-/

/-- A Diffie–Hellman-shaped KEM with a genuine key type: `encaps pk = (r, dh r pk)`.
The published ciphertext is the ephemeral public key `r`, drawn with no reference
to `pk`; the shared secret is an arbitrary `dh r pk`, so it is free to depend on
the recipient in any way. That asymmetry is the whole point — and it is what an
earlier version of this file got wrong, by giving `dh` a singleton key type, which
made the "the secret does depend on `pk`" claim inexpressible. -/
def dhShapeKEM (G PK : Type) [Inhabited PK] (draw : ProbComp G) (dh : G → PK → G) :
    KEM PK PK G G where
  keygen := pure (default, default)
  encaps := fun pk => do let r ← draw; pure (r, dh r pk)
  decaps := fun _ _ => pure none

/-- **The free-rider property is inhabited.** For a `dhShapeKEM`, the ciphertext
marginal is `draw` regardless of the recipient, while the shared secret may be
any function of both — the predicate constrains only the ciphertext. -/
theorem dhShapeKEM_freeRider (G PK : Type) [Inhabited PK] (draw : ProbComp G)
    (dh : G → PK → G) : CiphertextFreeRider (dhShapeKEM G PK draw dh) := by
  intro _ pk pk'
  simp only [dhShapeKEM, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
    pure_bind]

/-- A KEM that embeds the recipient in its ciphertext: `encaps pk = ((r, pk), r)`.
Its ciphertext marginal plainly does depend on `pk`. -/
def pkEmbeddingKEM (draw : ProbComp Bool) : KEM Bool Bool (Bool × Bool) Bool where
  keygen := pure (true, true)
  encaps := fun pk => do let r ← draw; pure ((r, pk), r)
  decaps := fun _ _ => pure none

/-- **Negative control.** A recipient-embedding KEM is *not* a free rider — the
reason the hypothesis is load-bearing rather than decorative. This is also the
counterexample that shows why the earlier "any `ecdhKem` will do" phrasing was
false. -/
theorem pkEmbeddingKEM_not_freeRider :
    ¬ CiphertextFreeRider (pkEmbeddingKEM (pure true)) := by
  intro h
  have hh := h true false
  simp only [pkEmbeddingKEM, map_eq_bind_pure_comp, Function.comp_def,
    pure_bind, evalDist_pure] at hh
  have := congrArg (fun μ : MeasureTheory.Measure (Bool × Bool) => μ {((true, true))}) hh
  simp only [MeasurableSet.singleton, MeasureTheory.Measure.dirac_apply', Set.mem_singleton_iff,
    Set.indicator_of_mem, Pi.one_apply, Prod.mk.injEq, Bool.false_eq_true, and_false, not_false_eq_true,
    Set.indicator_of_notMem, one_ne_zero] at this


end PqStealth
