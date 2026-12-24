import PqStealth.Hybrid.HybridKEM.FreeRiderCondition
import PqStealth.Hybrid.HybridKEM.Parallel

/-!
# Textbook (EC)DH as a KEM

`ecdhKEM F G K g f` is Diffie–Hellman as a `KEM`: a scalar `sk : F` with public key `sk • g`, an
encapsulation that samples an ephemeral scalar `r` and returns the ciphertext `r • g` with shared
secret `f (r • pk)`, and a decapsulation that returns `some (f (sk • c))`. `f` is the coordinate map
(ERC-8441's ECDH leg uses the x-coordinate alone). `F` acts on the group `G` as a module, so the
construction is generic in the curve: instantiating `G` at secp256k1 needs the curve group, which
this development does not build.

Unlike `dhShapeKEM`, whose `decaps` is `pure none`, this leg has a real decapsulation, so it is a
meaningful inhabitant of the hybrid theorems' leg-1 hypotheses (`CiphertextFreeRider`, deterministic
decapsulation, public-key consistency). Nothing in the development instantiates it yet. It accepts
every group element as a ciphertext, the identity included, with no point validation, which a real
secp256k1 decapsulation rejects. The statements of this module make no security claim.

## Main statements

* `PqStealth.KEM.ecdhKEM_deterministic`: decapsulation is a function of `(sk, c)`
* `PqStealth.KEM.ecdhKEM_pkConsistent`: the public key a secret reconstructs (`sk • g`) is the one
  `keygen` produced it with
* `PqStealth.KEM.ecdhKEM_freeRider`: the ciphertext marginal `r • g` does not depend on the
  recipient key
* `PqStealth.KEM.ecdhKEM_correctOnSupport`: honest decapsulation recovers the encapsulated secret
-/

open OracleComp OracleSpec

namespace PqStealth

namespace KEM

/-- Textbook (EC)DH as a KEM: `sk` a scalar, `pk = sk • g`, ciphertext `r • g`, shared secret
`f (r • pk)`. -/
noncomputable def ecdhKEM (F G K : Type) [CommRing F] [AddCommGroup G] [Module F G]
    [SampleableType F] (g : G) (f : G → K) : KEM G F G K where
  keygen := do let sk ← ($ᵗ F : ProbComp F); pure (sk • g, sk)
  encaps := fun pk => do let r ← ($ᵗ F : ProbComp F); pure (r • g, f (r • pk))
  decaps := fun sk c => pure (some (f (sk • c)))

section ecdh

variable {F G K : Type} [CommRing F] [AddCommGroup G] [Module F G] (g : G) (f : G → K)

/-- Decapsulation is a function of `(sk, c)`. -/
theorem ecdhKEM_deterministic [SampleableType F] :
    ∃ d : F → G → Option K, ∀ sk c, (ecdhKEM F G K g f).decaps sk c = pure (d sk c) :=
  ⟨fun sk c => some (f (sk • c)), fun _ _ => rfl⟩

/-- The public key a secret reconstructs (`sk • g`) is the one `keygen` produced it with. -/
theorem ecdhKEM_pkConsistent [SampleableType F] :
    ∀ pk sk, (pk, sk) ∈ support (ecdhKEM F G K g f).keygen → sk • g = pk := by
  intro pk sk h
  simp only [ecdhKEM, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    Prod.mk.injEq] at h
  obtain ⟨r, _, h1, h2⟩ := h
  rw [h1, h2]

/-- The ciphertext marginal `r • g` does not depend on the recipient key. -/
theorem ecdhKEM_freeRider [SampleableType F] : CiphertextFreeRider (ecdhKEM F G K g f) := by
  intro _ pk pk'
  simp only [ecdhKEM, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

/-- Honest decapsulation recovers the encapsulated secret: `sk • (r • g) = r • (sk • g)`. -/
theorem ecdhKEM_correctOnSupport [SampleableType F] :
    (ecdhKEM F G K g f).CorrectOnSupport := by
  intro pk sk hks c k hck kOpt hkOpt
  have hpk : sk • g = pk := ecdhKEM_pkConsistent g f pk sk hks
  simp only [ecdhKEM, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    Prod.mk.injEq] at hck hkOpt
  obtain ⟨r, _, hc, hk⟩ := hck
  subst hc hk hpk
  rw [hkOpt, smul_comm]

end ecdh

end KEM

end PqStealth
