# The FO anonymity lift — `ANO-CCA` for adversaries that query decapsulation

Scope: historical design analysis of the ML-KEM recipient-anonymity chain and CCA-context SPR terms. The active profile is Scheme 3 / ML-KEM-1024 reference profile (PR #25), distinct from the published ERC draft's ML-KEM-768. No theorem is claimed here that is not in `lean/PqStealth/`; this note is not an active source map.

## Where the chain bottoms out

- `ANO_CCA_Advantage_le_of_spr` (`KEMAnonymity.lean`) bounds the ANO-CCA advantage of a CPA adversary lifted into the CCA game (`adv.toANO_CCA`, which never queries decapsulation) by the two per-branch SPR terms.
- `ANO_CCA_Advantage_le_of_spr_full` (`KEMAnonymity.lean`) extends the bound to a decapsulation-querying adversary.
- `mlkem768_ANO_CCA_Advantage_le_sprTerms` (`SPRTwoHop.lean`) instantiates the bound at ML-KEM-768. Its CPA-context terms are bounded by seeded MLWE, up to named idealization terms.
- The separate CCA status note records historical work and is not an active source dependency or a result for the 1024 reference profile.
- Open: the classical-ROM CCA-context SPR residuals for ML-KEM-768; no such historical result is reused as evidence for ML-KEM-1024.

## What the literature proves about the lift

- Grubbs–Maram–Paterson ([GMP21a] Theorem 5, as cited by Xagawa, whose Theorem 2.4 restates it) states its hypotheses: wANON-CPA of the base PKE, OW-CPA, δ-correctness, SCFR-CPA of `T[PKE, G]`, and `K = H(μ, c)`.
- Maram–Xagawa (PKC'23, ePrint 2022/1696, §1): "it was shown in [28,46] that the FO transforms also elevate a weakly anonymous (i.e., ANO-CPA secure) base PKE scheme to a strongly anonymous (i.e., ANO-CCA secure) KEM in the QROM", where [28] is Grubbs–Maram–Paterson and [46] is Xagawa.
- Neither paper contains a counterexample to a naive lift. Earlier revisions of this note and of `AnonymityFromSPR.lean` cited a "Maram–Xagawa counterexample" in error; that claim is withdrawn.
- For FIPS 203's `K = H(μ)` shape the route is Xagawa's Theorem 4.1, then Theorem 2.5. Theorem 4.1's QROM bound is `ds-ind + Disj + 4δ + 4(q_Hprf+q_Dec)·2^{-l/2} + 16(q_G+q_Dec+2)²δ + 16(q_G+q_H+2)²δ`.

## What closing the residual takes here

- Target: a classical-ROM Theorem 4.1 at the `foKEMScheme` shape (`LatticeCrypto/MLKEM/Security.lean:60`).
- Inputs:
  - ds-ind: the CPA chain `sprAdv_le_three_mlwe_compressed`, up to `primitiveIdealization`/`keyIdealization`.
  - `Disj`: not formalized. The derandomized range has at most 2²⁵⁶ ciphertexts.
  - δ: PKE δ-correctness of K-PKE in the HHK17 sense (Xagawa Def. 2.2, worst case over messages). VCVio's `AsymmEncAlg.ExplicitCoins.deltaCorrect` (`FujisakiOkamoto/Defs.lean:98`) is the closest notion; it bounds the failure for each message, averaged over keys, and may be weaker than the E[max] form the proof uses. `KEM.DeltaCorrect` (Def. 2.8) is the KEM-level notion used for completeness, not this input. FIPS 203 Table 1 gives `2⁻¹⁶⁴·⁸` as a hypothesis.
- Hash modelling: `mlkem768KEM` uses concrete `mlkem768Primitives`, while `foKEMScheme` uses random oracles and omits `H(ek)`. That gap is `primitiveIdealization`.
- VCVio machinery at pin `de1c84d6`:
  - `VCVio/OracleComp/QueryTracking/RandomOracle/ProbeEps.lean`
  - `VCVio/OracleComp/QueryTracking/ProgrammingOracle.lean`
  - `VCVio/ProgramLogic/Relational/ProgrammingOracle.lean`
  - `VCVio/StateSeparating/IdenticalUntilBad.lean`

## QROM

The chain is classical ROM (`simulateQ`, level-0 oracle specs). A quantum adversary querying `G`/`H`/`J` in superposition needs the QROM variant, which VCVio does not provide. Flagged, not claimed.
