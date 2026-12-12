# Bases over one fixed field and the axiom of choice

> This package targets the 7 December 2026 version of the work recorded in [`formalization.yaml`](formalization.yaml). The author may have revised or updated the work since then. The standalone Formal Papers package is **not yet complete**.

## Source & Attribution

- **Author:** Frederico Cançado.
- **Source:** [*Bases over one fixed field and the axiom of choice*](https://github.com/frederico-cancado/AC-zoo-results/blob/74eb32d5a90f63ab8896a0d6ad2cd91f6c50abaa/articles/2026-12-07-fixed-field-bases/fixed-field-bases.md), research preprint, 7 December 2026.
- **Source license:** [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The source records that its proof was developed with AI assistance and awaits independent mathematical review.
- **Formalization provenance:** The existing external development uses OpenAI's *The Partition Principle does not imply Choice* first-order logic and set-theory formalization, [pinned at `adc7f124`](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/SetTheory/PartitionConsistency), under its original Apache-2.0 terms. The AC ZOO extension was developed with Codex assistance. This package must retain all applicable copyright, attribution, license, and modification notices when those dependencies are integrated.

## Main Results

| Source result | Current evidence | Standalone package |
| :--- | :--- | :--- |
| Fixed-field basis hypothesis implies Choice | The external [first-order ZF derivation](https://github.com/frederico-cancado/AC-zoo-results/blob/876aef6f3906e23958a1be80bdbda3ccd0a4f7bc/lean/partition-model/InternalFixedFieldChoiceComplete.lean) is checked in the AC ZOO development. | Its 486-module dependency chain compiled under Lean 4.36 in an isolated compatibility test; the namespaced standalone port and package verification remain incomplete. |
| Choice implies the fixed-field basis hypothesis | Not yet established as a named first-order theorem in the external package. | Not yet formalized. |

## Typed intermediate results

The checked typed declarations are in `Papers.cancado_fixed_field_bases.ACZoo.FixedFieldLinear`. `exists_allocated_product_blocks` and `finsupp_extends_of_binary_embedding` cover the supplied product-basis allocation and splitting inputs; `exists_section_of_subset_embedding` constructs the corresponding section; and `exists_powerset_enumeration_of_bases` obtains the enumeration under its displayed ambient hypotheses. These are intermediate Mathlib results using Lean’s classical metatheory, not first-order ZF derivations.

## Formalization Notes

The external derivation uses first-order model semantics and completeness over a formal ZF theory; it is not a direct Lean theorem about Mathlib vector spaces in the ambient classical metatheory. Its guarded axiom report is documented in the [statement audit](https://github.com/frederico-cancado/AC-zoo-results/blob/lean/archive-formalizations/lean/FIXED_FIELD_AUDIT.md). The correspondence between the set-language encoding and the manuscript's ordinary mathematical statement, the converse, and a nontrivial witness still need review.

This archive checkpoint contains 20 typed intermediate modules for the prospective Formal Papers submission. The Lean 4.36 package build, static style and source checks, documentation linter, module-system check, and axiom audit passed for this typed portion; these declarations use Lean’s classical metatheory and do not state the first-order ZF theorem. `Main.lean` does not prove the main result, and the first-order port and its verification gates are pending. In a separate compatibility test all 486 transitive local modules for the external first-order derivation compiled under Lean 4.36, with two explicit-set adaptations to upstream `WellFounded.min_mem` calls. An axiom check of the two main forward declarations reported only `propext`, `Classical.choice`, and `Quot.sound`. The namespace-conformant first-order port, package checks, and submission remain incomplete. The original guarded checks are retained in the experimental copy; package source must use Formal Papers’ separate axiom audit because its source policy forbids interactive `#print` commands.

This is an archive staging checkpoint; it is not an upstream submission. Restore the cached dependencies with `lake exe cache get` before running the package build and audits.
