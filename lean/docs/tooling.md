# Lean tooling and maintainer workflow

This material supports the proof library. It is not part of the key-exchange
wire specification and does not add ERC conformance requirements. For the
review path, use [ERC evidence](../../docs/ERC_EVIDENCE.md).

| Material | Purpose |
| --- | --- |
| [Lean overview](../README.md) | Current module classification and build checks |
| [VCVio pin](vcvio-pin.md) | Dependency upgrade procedure and historical validation records |
| [Upstream notes](vcvio-upstream.md) | Framework gaps and proposed contributions |
| [Study notes](lean-study-notes.md) | Lean/VCVio techniques and learning material |
| [Engineering lessons](etheorem-lessons.md) | Comparisons with other formalization projects |
| [Improvement log](improvements.md) | Historical proof/tooling backlog; not the current ERC critical path |
| `scripts/gen_browser.py` | Generates module pages and the theorem index from source |
| `scripts/check_citations.py` | Resolves supported source-range citations |
| `scripts/check_sizes.py` | Checks selected byte sizes; currently excludes commitment-vector replay |

The generated browser is a source reference across **all** tracks, including
spending. Listing a declaration there does not mean it is needed for the ERC
or that it establishes an end-to-end security claim. Edit source docstrings or
essays and regenerate; do not edit `lean/docs-proofs/` directly.

Full build and axiom-audit policy remains unchanged. An ERC-only Lean target
would require a later source-level dependency split; the present documentation
classification must not be used to bypass the existing checks.

## Editor integration (Lean LSP)

Lean is not in OMP's built-in language-server set, so it needs an explicit entry.
Working configuration (`.omp/lsp.json`, gitignored — local tooling, not repo
content):

```json
{
  "servers": {
    "lean4": {
      "command": "lake",
      "args": ["-d", "lean", "serve"],
      "fileTypes": [".lean"],
      "rootMarkers": [".git"],
      "warmupTimeoutMs": 300000
    }
  },
  "idleTimeoutMs": 1800000
}
```

Two details are load-bearing and were each worth a round of debugging:

- **`-d lean`** sets the Lake package directory explicitly. Without it the
  server roots at the cwd, finds no lakefile there, and elaborates nothing —
  the symptom is a server that starts and reports `ready` but answers every
  query with nothing.
- **`rootMarkers: [".git"]`** must gate on something present in the *cwd*.
  Markers are checked one level deep and do not walk parents; `["lean"]` matches
  the directory name and roots the server one level too high.

### What works, and what does not

| Action | Status |
| --- | --- |
| `symbols`, `hover`, `definition`, `references` | work |
| `diagnostics` | **does not surface Lean errors** |

`diagnostics` returns `OK` even for a file that `lake build` rejects. Lean only
re-elaborates on client-visible document changes, and out-of-band filesystem
edits do not reach it as `didChange`. Treat editor diagnostics as unavailable
here: **`lake build` remains the correctness gate**, as it must anyway, since
`Axioms.lean`'s `#guard_msgs` audit only runs as part of the build.

`hover` is the useful one for proof work: it returns a declaration's full
signature and docstring in seconds, which is far cheaper than discovering a
wrongly-shaped `evalDist_bind_congr'` continuation through a build round-trip.
