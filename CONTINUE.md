# Continue this work on another machine

Copy the prompt below into a new Codex chat after cloning this repository.

## Prompt

Continue the AC ZOO formalization work in `frederico-cancado/AC-zoo-results`, branch `lean/archive-formalizations`. The full objective is to locate and inventory all AC ZOO archives, formalize in Lean every result actually proved in them, follow the current Google DeepMind Formal Papers workflow for arXiv:2407.14091, contribute appropriate verified work, and preserve attribution and copyright while publishing.

Start by reading `CONTINUE.md`, `lean/COVERAGE.md`, `lean/README.md`, `PUBLISHING_AND_RIGHTS.md`, and the repository's root `README.md` and `LICENSE`. Inspect the current branch, commit, and working tree before editing. Continue from the repository state; do not assume the previous chat's unfinished builds succeeded.

The newest work adds five fixed-field modules under `lean/linear-algebra/`: canonical dependence tie-breaking, ordinal label bounds, transfinite proposal recursion, Hartogs-indexed proposals, and product-space binary-character proposals. The product-space file typechecked with `lake env lean FixedFieldProductProposals.lean`; it has now been added to the package build targets. Verify it with `lake build FixedFieldProductProposals`, then run the full `lake build` in `lean/linear-algebra`.

The ZF partition-model package now includes the internal free-group universal property and free-group existence results. Its `lake build Audit` was interrupted before the current audit returned a result. Read `lean/partition-model/README.md` for the exact setup; it pins Lean 4.34.1, Mathlib, and OpenAI Math source commit `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. Finish the audit using those pins and report its actual result. The dependency rebuild can take a long time.

The earlier Formal Papers check found the arXiv:2407.14091 package already present upstream, with the paper modules built and declaration axioms audited. Re-fetch the current `CONTRIBUTING.md` and confirm the upstream package before proposing any change; do not create a duplicate paper contribution. Keep the AC ZOO archive's independent verified work on this repository's review branch.

Continue the coverage audit across all source archives and manuscripts. The current coverage file explicitly lists remaining work; do not treat the formalized subset as complete. Make each claim match a named Lean theorem and its build evidence, preserve third-party notices, and push verified checkpoints to `lean/archive-formalizations`.

## Current checkpoint details

- Repository: `https://github.com/frederico-cancado/AC-zoo-results`
- Working branch: `lean/archive-formalizations`
- The prior published checkpoint before this handoff was `d48d77b` (`Formalize internal reduced-word groups and projected dependence`). This handoff is committed with the checkpoint that follows it; use `git log -1 --oneline` for the exact current commit.
- Important existing work is already in earlier commits on this branch; this file summarizes continuation state and is not a transcript of the chat.
- The repository's current root license is CC BY 4.0. Read `PUBLISHING_AND_RIGHTS.md` before changing licenses or upstreaming code.

## Build commands

From `lean/linear-algebra`, run `lake build`. From `lean/partition-model`, run `lake build Audit`. Follow each package README for dependency setup. The partition-model audit had not completed at the time of this checkpoint.
