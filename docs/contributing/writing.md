# Writing guide

This guide gives advice for documentation, Lean comments and docstrings, commit messages, pull request and issue text, and review comments. Accuracy comes first and clarity second. Leave clear, correct text alone even when the checker flags it. The requirements stay in [`CONTRIBUTING.md`](../../CONTRIBUTING.md).

The guide adapts VCVio's [`docs/agents/writing.md`](https://github.com/Verified-zkEVM/VCVio/blob/859810250d5d4654b00b0542c3056f253ad7adc2/docs/agents/writing.md) and [`docs/agents/write-technical-prose.md`](https://github.com/Verified-zkEVM/VCVio/blob/859810250d5d4654b00b0542c3056f253ad7adc2/docs/agents/write-technical-prose.md) at `85981025`. The rule IDs match VCVio's, so checker output maps onto them.

## Scope

The guide covers every sentence that a contributor writes. It excludes formulas, identifiers, Lean code, commands, quotations from ERC-8441, FIPS or SEC documents, generated output, license text and `lean/docs/spec/erc-8441.md`.

## Reference text and records

Reference text describes the tree as it is, in the present tense. It holds no history, plans, upstream pull request status or lists of callers. A record is dated or status-stamped, and it may hold history.

| Kind | Files |
| --- | --- |
| Reference text | `README.md`, `AGENTS.md`, `CONTRIBUTING.md`, `REFERENCES.md`, `lean/README.md`, `lean/docs/README.md`, `docs/README.md`, `lean/docs/proofs/`, `lean/docs/composable-scheme-models.md`, `lean/docs/active-security/cca-hybrid-statement.md`, `lean/docs/handoff/review-handoff.md` except its "Reviewed PRs" section, `lean/docs/maintenance/tooling.md`, `lean/docs/maintenance/spec-page.md`, `docs/contributing/`, `python/erc8441_ref/README.md`, `.github/`, and every Lean comment and docstring |
| Records | `lean/docs/active-security/` other than `cca-hybrid-statement.md`, `lean/docs/maintenance/vcvio-pin.md`, `lean/docs/maintenance/vcvio-upstream.md`, `lean/docs/maintenance/migration-notes-*.md`, `docs/design/`, `docs/research/` |

A code change updates the reference text in the same commit. A record is corrected only for errors. `lean/scripts/check-writing.toml` mirrors this table.

## Rules

### Words

- **W1.** Use common words. The [vocabulary](vocabulary.md) lists the words to avoid.
- **W2.** Use each term as the vocabulary defines it.
- **W3.** Use one term for one concept throughout a file.
- **W5.** Define a long term before you use its abbreviation.
- **W6.** Prefer a direct verb to a phrasal verb.
- **W7.** Write "for example", "that is" or the full list instead of the Latin abbreviations. Rule W7 covers "e.g.", "i.e.", "etc.", "cf.", "resp." and "viz.".
- **W8.** Use one spelling convention per file.

### Verbs

- **V1.** Use the simple tenses. Keep "may" for permission.
- **V2.** Use the active voice and name the actor: the adversary, the reduction, the scanner, the sender, the oracle or the Lean kernel.
- **V4.** Prefer a verb to a noun phrase built on it.

### Sentences

- **S1.** The checker reports a sentence over 30 words, or over 20 words in a procedure. Split it only when every condition survives the split.
- **S2.** Give each sentence one topic and each step one instruction.
- **S3.** State a condition before the instruction that depends on it.
- **S4.** Write steps as imperatives. MUST, SHOULD and MAY keep their ERC meaning.
- **S5.** Write the full form of a contraction.
- **S7.** Give "this" and "it" a clear antecedent.

### Paragraphs and lists

- **P1.** Give each paragraph one topic.
- **P2.** Write at most six sentences in a paragraph.
- **L1–L4.** Use a list for steps and cases. Introduce it with a colon, keep its items in parallel form, and number it only when the order matters.

### Punctuation

- **U1.** Prefer a sentence boundary to a semicolon in prose. This rule is advice.
- **U2.** Avoid a dash between clauses. This rule is advice.
- **U4.** Use parentheses for references and identifiers.
- **U5.** Use emphasis for a term or a requirement only.

### Claims

- **C1.** State only what Lean, a run or a cited source establishes. Name the checks that you did not run.
- **C2.** Keep the strength of a claim: its hypotheses, quantifiers and bounds, and the words "conditional", "not closed", "legacy" and "in the random-oracle model".
- **C3.** Write reference text in the present tense.
- **C4.** Leave session notes, plan step numbers and dead decision-log codes such as `D-032` out of the repository. Fixture IDs, ERC section numbers and declaration names are findable, so they are fine.
- **C5.** State a fact instead of a quality word.
- **C6.** Give a reason instead of "trivially".
- **C7.** Do not repeat a statement. A summary table together with its detailed entry is not repetition.
- **C8.** Cite a paper or a standard by its `REFERENCES.md` key, and cite ERC-8441 by section of `c5fab622`.
- **C9.** A security claim states the notion, the model, the hypotheses, the query budgets, the bound and the named reductions. It also says which terms have a proved value and which stay open, and for an inhabitance witness, the values it takes and whether the bound is trivial at them.
- **C10.** Proof-boundary words carry their vocabulary meanings. Call nothing conditional, replayed or typed "secure", "closed" or "wire-conformant".
- **C11.** SchemeId 3 is ML-KEM-1024, and ML-KEM-768 results are "legacy ML-KEM-768". No text implies length-based dispatch or a fallback to ML-KEM-768.
- **C12.** A replay row names the vector that it checks and says whether the kernel checks it or `native_decide` does.

## Workflow

1. Read the Lean statement, its hypotheses and its evidence before you write a claim.
2. Lead with the result, the action or the problem.
3. Change a passage only for a real problem of clarity or accuracy, and keep its claims, hypotheses, uncertainty and requirement strength.
4. Compare the old and the new passage side by side, and recheck the links.
5. Run the checker as advice. In a pull request description, separate the changes, the checks that you ran and the remaining gaps.

## The checker

Run these commands from the repository root:

```sh
python3 lean/scripts/check_writing.py --base origin/main
python3 lean/scripts/check_writing.py FILE...
python3 lean/scripts/check_writing.py --stdin description < pr.md
```

The checker needs Python 3.11 or later and the PolyFun checkout `lean/.lake/packages/PolyFun`. Running `lake build` or `lake env true` in `lean/` fetches it. Alternatively, set `POLYFUN_DIR` to a PolyFun checkout at the pinned revision, such as the one in the `pqsync` staged tree.

The exit status is 0 when the checker ran and 2 on a usage, Git, pin or settings error. Each output line has the form `path:line: [RULE] message 'excerpt'`. The `--base` mode sees an untracked file only after `git add -N`.

## Examples

| Before | After | Reason |
| --- | --- | --- |
| "so the SEC 2 facts are no longer premises" | "so the SEC 2 facts are not premises" | C3 |
| "`[12..32]`, i.e. the last 20 bytes" | "`[12..32]`: the last 20 bytes" | W7 |
| "open every ciphertext, which is trivially insecure" | "open every ciphertext" | C6: the sentence already gives the reason |
| "held back from upstream until `Verified-zkEVM/VCVio#848` lands" | "VCVio's `KEMScheme.ANO_*` games are key-revealing; `UpstreamANO` relates them to these ciphertext-only games" | C3, C4 |
| "gives injectivity only on size-correct domains" | Keep it | C2: "only" is the scope |
| "The bounds are conditional theorems" | Keep it | C2, C9 |
