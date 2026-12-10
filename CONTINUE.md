# Continue the AC ZOO formalization

Work in [AC-zoo-results](https://github.com/frederico-cancado/AC-zoo-results) on `lean/archive-formalizations`. Use `git log -1 --oneline` to identify the current checkpoint. Read the [coverage register](lean/COVERAGE.md), the [Lean build guide](lean/README.md), the package READMEs, and the [publishing and rights notes](PUBLISHING_AND_RIGHTS.md) before editing.

The objective is to locate and inventory the AC ZOO archives, formalize their proved results in Lean, and publish verified checkpoints on this branch. Use the published source versions and historical status records to distinguish completed arguments, conditional results, and open questions. Cite each checked result by its Lean declaration and preserve the root CC BY 4.0 license, the OpenAI construction attribution, and third-party rights notices.

## Verified builds

- In `lean/linear-algebra`, `lake build FixedFieldProductProposals` and the full `lake build` both passed at `5eed360`. The later full build through `FixedFieldEnumeration` also passed under Lean 4.36.0.
- In `lean/partition-model`, the interrupted handoff `lake build Audit` completed at `5eed360`. The audit through the first-order free-group derivation completed with 9,073 jobs using Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, and OpenAI Math `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. The audit through Hartogs, Lindenbaum, and the pure-set implication to AC completed with 9,081 jobs on the same pins. The least-generator-cardinal audit completed with 9,082 jobs. Follow that package's README to reproduce it.
- The three Lean files extracted directly from the October evidence ZIP also typechecked on the partition-model pins. The smaller research, root-matching, and Nielsen–Schreier packages built on Lean 4.36.0. The research package’s audit through finite coset compactness completed with 34 jobs.

## Remaining work

The coverage register lists unresolved formalization work across the October report, the algebraic-closure article and supplement, and the December preprints. The typed fixed-field proof now reaches enumeration of powersets of well-orders. The partition package now constructs pointed codes and derives the closed pure-set implication from well-orderable ordinal powersets to AC. The fixed-field algebra and enumeration still need internal proofs to establish that antecedent from the basis hypothesis. The partition package proves the free universal property in arbitrary models and derives the closed free-group existence sentence from first-order ZF. The Nielsen–Schreier kernel-basis and choice-extraction arguments still need internal proofs. The algebraic-closure supplement’s point separation, scalar extension, and linear compactness equivalences are checked in typed Mathlib. The research package checks the typed implication from graph torsor compactness for subgroups of finite powers to finite-power coset compactness.

The 10 December 2026 duplicate check found arXiv:2407.14091 already in Formal Papers. Read its current [contribution guide](https://github.com/google-deepmind/formal-papers/blob/main/CONTRIBUTING.md) and verify the [existing package](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2407.14091) before proposing changes.
