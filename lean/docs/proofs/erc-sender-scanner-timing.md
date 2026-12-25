# ERC-8441 sender, scanner, attempt count and scanner timing

Status: proved, conditional on the rejection bound `pBad` (a hypothesis, as in `OffsetRetry`) and,
for timing, on a stated cost model. Modules: `PqStealth/Erc8441/OffsetSampler.lean`,
`PqStealth/Erc8441/ScannerErc.lean`, `PqStealth/Erc8441/ScannerTiming.lean`.

`OffsetRetry` left three gaps between the model and ERC-8441 §2.4/§2.5: the model sender is a
fuel-truncated retry that publishes its last attempt even when the offset is invalid, while the
ERC redraws until the offset is valid; the model scanner accepts that fallback announcement, while
an ERC scanner skips any announcement whose offset derivation fails; and the number of attempts
and the scanner's running time were outside every game. This note covers what closes each gap
and what does not.

## The ERC sender: a rejection sampler

The ERC sender's output law is one encapsulation conditioned on a valid shared secret:

```
ercEncapsMeasure kem valid pk = 𝒟[kem.encaps pk][| {ck | valid ck.2}]
```

(`ercEncapsMeasure` (`Erc8441/OffsetSampler.lean:141`), Mathlib's `ProbabilityTheory.cond`, every
measurable space `⊤`). "Redraw until valid" is an unbounded loop, so it is not a `ProbComp`; the
law is stated as a measure and the games that use it are measures too.

- It puts no mass on invalid secrets (`ercEncapsMeasure_invalid` (`Erc8441/OffsetSampler.lean:147`)) and is
  a probability measure when `rejectProb < 1` (`isProbabilityMeasure_ercEncapsMeasure`
  (`Erc8441/OffsetSampler.lean:157`)). At `rejectProb = 1` it is the zero measure: the sampler never stops.
- It is within `rejectProb` of one plain encapsulation on every set
  (`abs_ercEncapsMeasure_sub_le` (`Erc8441/OffsetSampler.lean:189`)). The proof is the two inequalities
  `lintegral_cond_le_setLIntegral_add` (`Erc8441/OffsetSampler.lean:62`) and
  `lintegral_le_lintegral_cond_add` (`Erc8441/OffsetSampler.lean:79`) for `[0, 1]`-valued integrands.
- The fuel-truncated sender converges to it geometrically: on every set the retry with `fuel + 1`
  attempts is within `rejectProb ^ (fuel + 1)` (`abs_retryEncaps_sub_ercEncapsMeasure_le`
  (`Erc8441/OffsetSampler.lean:257`)), so it converges as the fuel grows when `rejectProb < 1`
  (`retry_tendsto_erc` (`Erc8441/OffsetSampler.lean:287`)). The proof: one retry step satisfies
  `R(n+1) = Pr[valid ∧ S] + q·R(n)` (`evalDist_retryEncaps_succ_apply`
  (`Erc8441/OffsetSampler.lean:200`)), the sampler is the fixed point `erc(S) = Pr[valid ∧ S] + q·erc(S)`
  (`ercEncapsMeasure_toReal_eq` (`Erc8441/OffsetSampler.lean:226`)), so the error contracts by `q` per
  attempt from an initial error at most `q`.

### Unlinkability with the sampler

`ercUnlinkBranch` (`Erc8441/OffsetSampler.lean:308`) is one branch of the unlinkability game with the
sampler as sender, `ercUnlinkAdvantage` (`Erc8441/OffsetSampler.lean:342`) the distance between the two
branches' probabilities of `true`. Then

```
ercUnlinkAdvantage kem auxGen valid adv ≤ (ofKEMFull kem auxGen).unlinkAdvantage adv + 2 · pBad
```

(`ercUnlinkAdvantage_le` (`Erc8441/OffsetSampler.lean:418`)), with `hbad : ∀ pk ∈ pkSupport kem,
rejectProb kem valid pk ≤ pBad`, the hypothesis of `unlinkAdvantage_withRetry_le`. Each branch moves
by at most `pBad` (`abs_ercUnlinkBranch_sub_le` (`Erc8441/OffsetSampler.lean:359`)): the adversary's
acceptance probability is a `[0, 1]`-valued function of the announcement, and the sampler moves
its integral by at most `rejectProb` of the recipient's key. Each branch is a probability measure
when `pBad < 1` (`isProbabilityMeasure_ercUnlinkBranch` (`Erc8441/OffsetSampler.lean:318`)).

The left side is at most `1`, so the bound is trivial for every `pBad ≥ 1/2`. The only value at
which `hbad` is proved is `pBad = 1` (`rejectBound_one` (`Erc8441/OffsetRetry.lean:121`)), where the
sampler may be the zero measure.

At the ERC-8441 scheme-3 types, `erc8441_scheme3_mlkem1024_ercSampler_unlinkAdvantage_le`
(`Erc8441/OffsetSampler.lean:597`) bounds the sampler's advantage by the residuals of
`erc8441_scheme3_mlkem1024_unlinkAdvantage_le` (`Erc8441/Scheme3Secp256k1Concrete.lean:127`) with the same
`+ 2 · pBad`, and without the fuel. Its hypothesis bundle is that theorem's, inhabited by
`erc8441_scheme3_mlkem1024_hypotheses_inhabited` (`Erc8441/Scheme3Secp256k1Concrete.lean:182`), again at
`pBad = 1`.

## The attempt count

`retryEncapsCount` (`Erc8441/OffsetSampler.lean:450`) is the fuel-truncated retry that also returns the
number of attempts; forgetting the count gives `retryEncaps` (`fst_map_retryEncapsCount`
(`Erc8441/OffsetSampler.lean:459`)). `StealthScheme.ofKEMFullRetryCount` (`Erc8441/OffsetSampler.lean:498`)
publishes the count with the announcement. With probability at least `1 - rejectProb` the first
attempt is valid and the count is `1` (`measureETVDist_retryEncapsCount_le`
(`Erc8441/OffsetSampler.lean:474`)), so

```
(ofKEMFullRetryCount kem auxGen valid fuel).unlinkAdvantage adv
    ≤ (ofKEMFull kem auxGen).unlinkAdvantage adv.withCountOne + 2 · pBad
```

(`unlinkAdvantage_withRetryCount_le` (`Erc8441/OffsetSampler.lean:536`)), for every fuel, where
`UnlinkAdv.withCountOne` (`Erc8441/OffsetSampler.lean:508`) is the named plain-scheme adversary that
supplies the count `1`. The count is modelled for the fuel-truncated sender only: the sampler
`ercEncapsMeasure` is a law on announcements and carries no attempt count, so no statement is
made about the count of the unbounded redraw. The count is a coarse proxy for the sender's
running time; the sender's timing within one attempt is not modelled.

## The ERC scanner

`StealthScheme.ofKEMFullValid kem auxGen valid` (`Erc8441/ScannerErc.lean:84`) is the KEM-built scheme
whose scan accepts iff decapsulation succeeds, the secret is `valid`, and the auxiliary data
matches (`ercVerdict` (`Erc8441/ScannerErc.lean:66`)); `StealthScheme.scheme3Erc` (`Erc8441/ScannerErc.lean:310`)
is its scheme-3 instance, still generic in the KEM, `valid`, the view tag and the address. Key
generation and announcing are the model's.

`erc8441Scheme3Erc` (`Erc8441/ScannerErc.lean:408`) is the instance at the ERC-8441 byte functions: the
hybrid `erc8441Hybrid1024` with the fuel sender, `erc8441ViewTag`, `erc8441StealthAddress` and
`valid := offsetValid vecToByteArray`, that is the scheme of
`erc8441_scheme3_mlkem1024_unlinkAdvantage_le` with the ERC scan. Its corollaries:
`falsePositiveRate_erc8441Scheme3Erc_le` (`Erc8441/ScannerErc.lean:424`) (at most the model scanner's on
the same scheme), `falsePositiveRate_erc8441Scheme3Erc_le_plain` (`Erc8441/ScannerErc.lean:436`) (at most
the model scanner's with one plain encapsulation, plus `pBad`),
`unlinkAdvantage_erc8441Scheme3Erc_eq` (`Erc8441/ScannerErc.lean:454`) (the capstone's left side),
`erc8441Scheme3Erc_completeWithin` (`Erc8441/ScannerErc.lean:466`) (`δ + pBad`),
`erc8441Scheme3Erc_ercCorrectMeasure_false_le` (`Erc8441/ScannerErc.lean:479`) (the same with the
sampler), and `scan_erc8441Scheme3Erc_eq_stage` (`Erc8441/ScannerTiming.lean:634`) (the verdict is "the
stage is `matched`").

The generic statements:

- Acceptance implies model acceptance on every decapsulation result (`ercVerdict_imp`
  (`Erc8441/ScannerErc.lean:72`)), so on every announcement the ERC scanner accepts with probability at
  most the model's (`scan_ofKEMFullValid_le` (`Erc8441/ScannerErc.lean:94`), `scan_scheme3Erc_le`
  (`Erc8441/ScannerErc.lean:334`)).
- Its false-positive rate is at most the model's (`falsePositiveRate_ofKEMFullValid_le`
  (`Erc8441/ScannerErc.lean:104`), `falsePositiveRate_scheme3Erc_le` (`Erc8441/ScannerErc.lean:344`)), so the
  named bound of `scheme3_falsePositiveRate_le` carries over
  (`falsePositiveRate_scheme3Erc_le_named` (`Erc8441/ScannerErc.lean:351`)). The sender in every
  false-positive statement is the encapsulation of the `hybridKem` passed in: one plain
  encapsulation, or the fuel sender when that KEM is `KEM.withRetry`. There is no false-positive
  statement for the sampler measure `ercEncapsMeasure`.
- Unlinkability never scans, so it is the model's, by `rfl` (`unlinkAdvantage_scheme3Erc_eq`
  (`Erc8441/ScannerErc.lean:364`)).
- **Completeness with the fuel sender**: a `δ`-correct KEM and `hbad` give
  `CompleteWithin (δ + pBad)` (`completeWithin_ofKEMFullValid_withRetry` (`Erc8441/ScannerErc.lean:200`),
  `scheme3Erc_completeWithin_withRetry` (`Erc8441/ScannerErc.lean:372`)). The fallback announcement that
  the model scanner accepted is now a miss; it lies in the first-attempt-invalid event, charged
  to `pBad`. The proof couples the retry with one plain encapsulation whose invalid branch is
  scored as a hit (`measureETVDist_retryEncaps_bind_le_of_agree` (`Erc8441/ScannerErc.lean:136`)); on the
  valid branch a miss implies a decapsulation failure, which `δ` bounds.
- **Completeness with the sampler**: `ercCorrectMeasure` (`Erc8441/ScannerErc.lean:250`) is the
  recipient's verdict on an announcement drawn from the sampler, and its miss probability is at
  most `δ + pBad` (`ercCorrectMeasure_false_le` (`Erc8441/ScannerErc.lean:260`),
  `scheme3Erc_ercCorrectMeasure_false_le` (`Erc8441/ScannerErc.lean:381`)). It is stated on a measure
  because `CompleteWithin` takes a `ProbComp`. Informal argument, with no declaration behind it:
  the bound is not improved to `δ` because `δ` bounds decapsulation failures on average over all
  secrets, and conditioning on a valid secret can concentrate them; the `pBad` term pays for
  that.
- The two hypotheses of the completeness statements, `kem.DeltaCorrect δ` and `hbad`, hold
  jointly at `δ = pBad = 1` (`deltaCorrect_rejectBound_inhabited` (`Erc8441/ScannerErc.lean:191`)), where
  the conclusion is trivial. No smaller value of either is proved here.

## Scanner timing as a stage oracle

**Modelling assumption.** Every primitive (ECDH, ML-KEM decapsulation, the hashes, scalar
multiplication) runs in time independent of its data. The observable cost of one scan is then a
function of the stage at which it stops: `scanCost cost` (`Erc8441/ScannerTiming.lean:143`) is
`cost <$> scheme3ScanStageComp …`. Timing variation inside a primitive is outside the model.

`ScanStage` (`Erc8441/ScannerTiming.lean:89`) has five values, `decapsReject`, `tagMismatch`,
`offsetInvalid`, `addressMismatch`, `matched`, in the order of the ERC-8441 scan procedure (§2.5;
§2.7 is the table of errors and skips). `scheme3ScanStage` (`Erc8441/ScannerTiming.lean:115`) and
`stageOfDecaps` (`Erc8441/ScannerTiming.lean:104`) compute the stage from the decapsulation result and
public data (the announcement and the recipient's meta-address), and the ERC scanner's verdict is
"the stage is `matched`" (`scan_scheme3Erc_eq_stage` (`Erc8441/ScannerTiming.lean:184`)).

### The stage game

`ANO_STAGE_Game` (`Erc8441/ScannerTiming.lean:269`) is the match-oracle game of `KEM/MatchOracle.lean` with a
stage oracle in place of the match oracle. The stage function is a parameter `stageFn` of the
game. A query `(β, c, aux)` is answered with the stage `stageFn pk_β aux` assigns to the
decapsulation of `c` under `sk_β` (`stoOfDecaps_real` (`Erc8441/ScannerTiming.lean:371`)). At
`stageFn := scheme3ScanStage viewTag stealthAddress valid` that answer is `scheme3ScanStageComp`
of the queried recipient's tracking key and meta-address on `(c, aux)`, that is the stage of
recipient β's scan (`stoOfDecaps_scheme3ScanStage` (`Erc8441/ScannerTiming.lean:575`)).

The game is the ANO-CCA game of the named embedded adversary `ANO_STAGE_Adversary.toANO_CCA`
(`Erc8441/ScannerTiming.lean:301`), which makes one decapsulation query per stage query and computes the
stage from the public key it kept:

```
ANO_STAGE_Advantage kem stageFn runtime adv = ANO_CCA_Advantage kem runtime (adv.toANO_CCA stageFn)
```

(`ANO_STAGE_Advantage_eq_ANO_CCA` (`Erc8441/ScannerTiming.lean:359`)). So every ANO-CCA bound for a KEM
bounds what the stage oracle of that KEM reveals. For the random-oracle hybrid of secp256k1 and
ML-KEM-1024 the bound is `mlkem1024_hybrid_ANO_STAGE_Advantage_le`
(`Erc8441/CCAHybridMLKEM1024.lean:306`), for every `stageFn`, with the ML-KEM-1024 terms of the hybrid
ANO-CCA statement left open.

### From stages to timing

`ANO_COST_Game` (`Erc8441/ScannerTiming.lean:447`) is the stage game with a cost oracle: each query is
answered `cost` of the stage (`costOfStage` (`Erc8441/ScannerTiming.lean:424`)), which at scheme 3 is
`scanCost cost` of the queried recipient's scan (`costOfStage_scheme3ScanStage`
(`Erc8441/ScannerTiming.lean:611`)). It is the stage game of the named adversary
`ANO_COST_Adversary.toANO_STAGE` (`Erc8441/ScannerTiming.lean:479`), which applies `cost` to each stage
answer:

```
ANO_COST_Advantage kem stageFn cost runtime adv
    = ANO_STAGE_Advantage kem stageFn runtime (adv.toANO_STAGE cost)
    = ANO_CCA_Advantage kem runtime ((adv.toANO_STAGE cost).toANO_CCA stageFn)
```

(`ANO_COST_Advantage_eq_ANO_STAGE` (`Erc8441/ScannerTiming.lean:531`), `ANO_COST_Advantage_eq_ANO_CCA`
(`Erc8441/ScannerTiming.lean:543`)), for every `cost : ScanStage → ℕ`. Under the modelling assumption,
an ANO-CCA bound therefore bounds what the timing of the scans the oracle answers reveals. The
step from running time to `cost ∘ stage` is the assumption itself and is not proved.

### What the game leaves out

**Every stage observation on the challenge ciphertext.** After the challenge, a query whose
ciphertext equals the challenge ciphertext is answered `decapsReject`, under either key and for
every `aux` (`stoOfDecaps_masked` (`Erc8441/ScannerTiming.lean:384`),
`stoOfDecaps_scheme3ScanStage_masked` (`Erc8441/ScannerTiming.lean:590`)). The mask removes more than
the recipient's own scan of the challenge announcement. It also removes every scan of a later
announcement that reuses the challenge's `ephemeralPubKey` bytes with a different view tag or
address. Announcing is permissionless, so anyone who saw the challenge can publish such an
announcement and watch how the scanners treat it. The bound covers a deployment only if its
scanner skips a repeated `ephemeralPubKey` at entry, or runs in constant time through the
address stage. For any other scanner those scans are outside the bound.

**The challenge is the ciphertext only.** The adversary's post-challenge input is
`postChallenge : State → C → …`. It receives the challenge ciphertext and not the view tag and
stealth address of the challenge announcement, which an onchain observer sees. `ANO_PCA_Game`
has the same shape ([match-oracle-threat-model.md](../active-security/match-oracle-threat-model.md)).
No statement is made for a stage-oracle observer who also holds the challenge tag and address.

### The inherent leak

Some masking is essential, not a proof artefact. The recipient's own scan of the challenge
announcement reaches `matched`, while every other key's scan of it stops at an earlier stage.
The timing of that one scan therefore identifies the recipient, and no anonymity notion bounds
it, just as ANO-CCA excludes decapsulating the challenge. A deployment that exposes the timing
of the recipient's own scan of a payment to it (for example a wallet that reacts visibly to its
own payments) leaks the recipient through that channel. The model says nothing about it.

## What remains open

- `pBad` is a hypothesis everywhere above; no small value is proved without a model of SHA-256
  (`Erc8441/OffsetRetry.lean`'s note applies unchanged). Every witness takes `pBad = 1`, and the
  unlinkability bounds are trivial for `pBad ≥ 1/2`.
- The cost model assumes data-independent primitives; primitive-level timing is not modelled.
- Stage and timing observations on the challenge ciphertext are outside the bound, including
  scans of a later announcement that reuses the challenge's `ephemeralPubKey`. The bound applies
  to a scanner that skips a repeated `ephemeralPubKey` at entry or runs in constant time through
  the address stage; neither property is modelled or proved for any implementation.
- No stage-oracle statement for an observer who also sees the challenge tag and address.
- The scheme-3 stage function is tied to the scanner for a KEM whose public key is the
  meta-address (`stoOfDecaps_scheme3ScanStage`). The proved hybrid bound
  `mlkem1024_hybrid_ANO_STAGE_Advantage_le` is for the random-oracle hybrid, whose public key is
  the pair of leg keys without the spending key, and holds for every `stageFn` on that key. No
  declaration instantiates it at the ERC address check.
- The identity stealth point: the reference scanner skips an announcement with
  `P + H(ss)·G = 0`. That test reads the spending key, so `valid : K → Bool` cannot express it,
  and neither the sender nor the scanner models it.
- The attempt count is modelled for the fuel-truncated sender only.
- No false-positive statement for the sampler measure.
- The sampler is formalised as a measure in the standard model; its law in a random-oracle model
  is not.
