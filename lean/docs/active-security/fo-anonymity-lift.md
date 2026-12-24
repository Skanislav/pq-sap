# The FO anonymity lift — `ANO-CCA` for adversaries that query decapsulation

Scope: the open arrow in the ML-KEM recipient-anonymity chain: bounding the CCA-context SPR terms. Design record; no theorem is claimed here that is not in `lean/PqStealth/`.

## Where the chain bottoms out

- `ANO_CCA_Advantage_le_of_spr` (`KEM/KEMAnonymity/`) bounds the ANO-CCA advantage of a CPA adversary lifted into the CCA game (`adv.toANO_CCA`, which never queries decapsulation) by the two per-branch SPR terms.
- `ANO_CCA_Advantage_le_of_spr_full` (`KEM/KEMAnonymity/`) extends the bound to a decapsulation-querying adversary.
- `mlkem768_ANO_CCA_Advantage_le_sprTerms` (`MLKEM/SPRTwoHop/`) instantiates the bound at ML-KEM-768. Its CPA-context terms are bounded by seeded MLWE, up to named idealization terms.
- `KEM.ANO_SPR_Term_eq_SPR_CCA_Advantage` and `mlkem768_ANO_CCA_Advantage_le_SPR_CCA` (`SPRCCA`) restate those terms as SPR-CCA advantages of named reductions.
- Open: bounding `KEM.SPR_CCA_Advantage mlkem768KEM ProbCompRuntime.probComp mlkem768CompressedUniformCiphertext B` for the reductions `B` that `SPRCCA` names.

## What the literature proves about the lift

- Grubbs–Maram–Paterson ([GMP21a] Theorem 5, as cited by Xagawa, whose Theorem 2.4 restates it) states its hypotheses: wANON-CPA of the base PKE, OW-CPA, δ-correctness, SCFR-CPA of `T[PKE, G]`, and `K = H(μ, c)`.
- Maram–Xagawa (PKC'23, ePrint 2022/1696, §1): "it was shown in [28,46] that the FO transforms also elevate a weakly anonymous (i.e., ANO-CPA secure) base PKE scheme to a strongly anonymous (i.e., ANO-CCA secure) KEM in the QROM", where [28] is Grubbs–Maram–Paterson and [46] is Xagawa.
- Neither paper contains a counterexample to a naive lift. Earlier revisions of this note and of `KEM/AnonymityFromSPR.lean` cited a "Maram–Xagawa counterexample" in error; that claim is withdrawn.
- For FIPS 203's `K = H(μ)` shape the route is Xagawa's Theorem 4.1, then Theorem 2.5. Theorem 4.1's QROM bound is `ds-ind + Disj + 4δ + 4(q_Hprf+q_Dec)·2^{-l/2} + 16(q_G+q_Dec+2)²δ + 16(q_G+q_H+2)²δ`.

## What closing the residual takes here

- Target: a classical-ROM Theorem 4.1 at the `foKEMScheme` shape (`LatticeCrypto/MLKEM/Security.lean:60`).
- Inputs:
  - ds-ind: the CPA chain `sprAdv_le_three_mlwe_compressed`, up to `primitiveIdealization`/`keyIdealization`.
  - `Disj`: not formalized. The derandomized range has at most 2²⁵⁶ ciphertexts.
  - δ: PKE δ-correctness of K-PKE in the HHK17 sense (Xagawa Def. 2.2, worst case over messages). VCVio's `AsymmEncAlg.ExplicitCoins.deltaCorrect` (`FujisakiOkamoto/Defs.lean:98`) is the closest notion; it bounds the failure for each message, averaged over keys, and may be weaker than the E[max] form the proof uses. `KEM.DeltaCorrect` (Def. 2.8) is the KEM-level notion used for completeness, not this input. FIPS 203 Table 1 gives `2⁻¹⁶⁴·⁸` for legacy ML-KEM-768 and `2⁻¹⁷⁴·⁸` for ML-KEM-1024; either value enters as a hypothesis.
- Hash modelling: `primitiveIdealization` compares passive ciphertext branches. The correspondence
  between concrete ML-KEM and the FO random-oracle experiment with live decapsulation queries is a
  separate unproved obligation.
- VCVio machinery (see `lake-manifest.json` for the pinned revision):
  - `VCVio/OracleComp/QueryTracking/RandomOracle/ProbeEps.lean`
  - `VCVio/OracleComp/QueryTracking/ProgrammingOracle.lean`
  - `VCVio/ProgramLogic/Relational/ProgrammingOracle.lean`
  - `VCVio/StateSeparating/IdenticalUntilBad.lean`

## QROM

The chain is classical ROM (`simulateQ`, level-0 oracle specs). A quantum adversary querying `G`/`H`/`J` in superposition needs the QROM variant, which VCVio does not provide. Flagged, not claimed.
