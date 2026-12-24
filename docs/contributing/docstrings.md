# Lean docstring guide

This guide describes what the module and declaration docstrings in `lean/PqStealth` contain and how to keep them true. It adapts PolyFun's `docs/development/docstrings.md` and VCVio's [`docs/agents/docstrings.md`](https://github.com/Verified-zkEVM/VCVio/blob/859810250d5d4654b00b0542c3056f253ad7adc2/docs/agents/docstrings.md) at `85981025`. The [writing guide](writing.md) applies to every docstring, and the [vocabulary](vocabulary.md) defines the project terms.

## File prologue

A Lean file starts in this order:

1. A preserved third-party header. Only the three files `Crypto/KAT.lean`, `Crypto/Keccak.lean` and `Crypto/Sha256.lean` have one.
2. One blank line.
3. The imports.
4. One blank line.
5. The module docstring, then `open` and `namespace` lines.

Do not add a header to a file. PqStealth is a package without the module system (`allowNonModules = true`), so a file has no `module` line, no `public section` and no `@[expose]`.

## Module docstrings

A module docstring has these parts, each only when it has content:

- `# Title`, a noun phrase.
- The opening: what the file defines or proves, its model and its status words, before how it does so.
- `## Main definitions` and `## Main statements`. Each is a list with one bullet per declaration, in the form `` * `Full.Namespaced.name`: a few words ``. A list has at most eight bullets. Choose the declarations that the READMEs, the proof notes and the spec map cite most. A declaration in these lists is not listed again in the opening.
- `## Implementation notes`: the design choices, such as why a hypothesis is a parameter, why a proof uses `native_decide` and why a declaration sets `maxHeartbeats`.
- `## References`: one bullet per source, in the form `` * [KEY]: what the file uses ``, with keys from [`REFERENCES.md`](../../REFERENCES.md). Cite ERC-8441 sections inline and do not list `[ERC8441]`.

Use these heading names and no others for these roles. Sections inside a file use `/-! ## Title -/`, never an ASCII banner.

## Kinds of file

| Kind | Example | Docstring layout |
| --- | --- | --- |
| API file | `Erc8441/OffsetDigest.lean` | The full layout |
| Support file | `Foundations/Reorder.lean` | Title, opening, and `## Main statements` when one result stands out |
| Evidence file: replay rows and known-answer tests | `Erc8441/Secp256k1CodecVectors.lean` | Title and an opening that names the fixture rows, the proof method and what the file does not check. No Main lists |
| Audit file | `Axioms.lean` | Title, opening, and one section comment per guarded group |
| Root import file | `PqStealth.lean` | A scope paragraph after the imports |

## Declaration docstrings

Every public `def`, `structure` and `class` has a docstring, and `linter.missingDocs` enforces it. So does every theorem that a Main list, a README or `Axioms.lean` names.

- A definition says what it computes.
- A game says what it samples, what the adversary receives and outputs, when it wins, and the advantage as the code computes it. The advantage `boolBias` is `|Pr[true] − Pr[false]|`, which is twice the textbook guessing advantage.
- A bound says what it counts: `qC` combiner queries, `qA` view-tag and offset queries, or the fuel retries.
- A theorem states its meaning with its hypotheses, its model and its open terms.
- A `_sec2` corollary names the facts that it discharges, and an `_inhabited` theorem names its bundle, the values it takes and whether the bound is trivial at them.
- A legacy declaration starts with "Legacy ML-KEM-768".
- A replay row names the fixture row and the value.
- A bold lead label belongs only on a headline result.

## Keep docstrings true

1. Change the text together with the code in the same commit, and search the comments for the old names.
2. Name only declarations that exist, and write full names in Main lists.
3. Write only what the code shows.
4. Describe the tree as it is: no history, plans, upstream pull request status or lists of callers. The word "legacy" is a defined scope term.
5. Define each project term through the vocabulary, or replace it.

## Examples

| Before | After | Reason |
| --- | --- | --- |
| "**Sorry-free.** Each … guessing game -- i.e. it is a KEM IND-CPA advantage." | "Each shared-secret-hiding term equals the bias of its real-or-random guessing game, so it is a KEM IND-CPA advantage." | `SharedSecretHiding`: a status label and a Latin abbreviation give way to the statement |
| "These are the local stand-ins for upstream `Verified-zkEVM/VCVio#848`; if that lands, this section is what gets upstreamed and replaced." | "VCVio's `KEMScheme.ANO_CPA_Game` and `ANO_CCA_Game` give the adversary the encapsulated key after the challenge; these games are ciphertext-only, and `UpstreamANO` relates the two." | `KEMAnonymity/Basic`: a plan becomes a fact about the tree |
| "They were `native_decide`, … they are now kernel `decide`, hence the empty lists." | "They are kernel `decide` proofs, hence the empty lists; a `native_decide` proof would add a per-theorem `_native.native_decide.ax` axiom." | `Axioms.lean`: history becomes the present rule |
