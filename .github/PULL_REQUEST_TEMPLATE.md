## Summary

<!-- The problem, the change and its purpose. For a stacked PR, name its base branch. -->

## Claims

<!-- For each new or changed headline declaration: its full name, the notion, the model, the
hypotheses, the budgets, the bound, the named reductions, the inhabitance witness with its values
(and whether the bound is trivial at them) and the `Axioms.lean` guard. Say which terms of the
bound have a proved value. Compare it with its source (ERC clause or paper theorem). Write "None"
when the change states no claim. -->

## Verification

<!-- The commands you ran, their results and the commit they cover, for example `lake build`
(or `pqbuild`), `python3 scripts/check_citations.py`, `python3 scripts/build_spec_page.py`,
`python3 lean/scripts/check_fixture_sync.py`, `python run_vectors.py`. -->

## Checklist

- [ ] No `sorry` and no warning under `lean/PqStealth/`. `Axioms.lean` expected lists change only
      for a dependency change explained above.
- [ ] Renamed, moved or removed declarations are updated in `Axioms.lean`, doc citations,
      `lean/docs/spec/map/`, both READMEs and module docstring Main lists.
- [ ] Docstrings and reference docs describe the tree as it is (`docs/contributing/writing.md`).
- [ ] The title, this description and the README state the same claims as the Lean statements.
      Conditional results are called conditional.
- [ ] No plans, handoff notes, session logs or `.tmp/` files are committed.
