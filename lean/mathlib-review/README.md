# Two lemmas for mathlib review

These are small consequences of arguments in Frederico Cançado’s two preprints. They can be checked independently of the AC ZOO formalization. The code was developed with Codex assistance and uses mathlib’s classical foundations. Neither module states the main equivalence in first-order ZF.

## Build

Install [Git](https://git-scm.com/downloads) and [Elan](https://lean-lang.org/install/). In this directory run the following commands.

```sh
lake exe cache get Mathlib.Data.List.Rotate Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.LinearAlgebra.Dimension.StrongRankCondition
lake build Audit
lake env lean Inspect.lean
```

This package pins Lean 4.37.0 and [mathlib at cbec901](https://github.com/leanprover-community/mathlib4/tree/cbec901b2bf1156bb0dda5565e84fc4c71c18fb7). The audit checks examples and the axiom dependencies of all five declarations. The inspection command displays their statements and dependencies.

## What to review

* [RotateSum.lean](RotateSum.lean) treats the integer weights in [the Nielsen–Schreier preprint, page 2](https://github.com/frederico-cancado/AC-zoo-results/blob/5de22fd6e142abc5d30b7397398cb6e9c7599b78/articles/2026-12-01-nielsen-schreier/Nielsen-Schreier-and-Choice-preprint.pdf). A rotation by `n` fixing a list forces its length to divide `n` times the absolute value of the sum. The proof compares the first moments of the two concatenations. Coprimality gives injectivity on the cut positions, even with repeated entries. Sum one is the special case needed for the manuscript.
* [BasisSupport.lean](BasisSupport.lean) treats the support bound in [the fixed-field preprint, §3](https://github.com/frederico-cancado/AC-zoo-results/blob/74eb32d5a90f63ab8896a0d6ad2cd91f6c50abaa/articles/2026-12-07-fixed-field-bases/fixed-field-bases.md). An independent family supported on a common finite set of basis coordinates has cardinality at most the size of that set. Restricting to the indices with one exact support gives the fiber bound. The argument works over semirings satisfying the strong rank condition.

In this package, all five declarations report `propext`, `Classical.choice` and `Quot.sound`. The separate signed-word development uses only Lean core. Its main typed theorem has a different axiom report and explicit logical hypotheses.

## Before an upstream contribution

These are review candidates. The proof files use existing mathlib types. Check the most suitable file, names, generality and any overlap with the current library before proposing a change. The local `Audit.lean` and `Inspect.lean` are verification tools for this package.

The [mathlib contribution policy](https://mathlib.org/contribute/index.html#use-of-ai) requires human understanding and human-written communication. The contributor should explain the specific AI assistance and apply the required `LLM-generated` label for substantial generated code. Review [the workflow](https://mathlib.org/contribute/how-to-contribute.html) and confirm the right to contribute the relevant material under mathlib’s Apache-2.0 terms. The [AC ZOO license](https://github.com/frederico-cancado/AC-zoo-results/blob/lean/archive-formalizations/LICENSE) and [rights notes](https://github.com/frederico-cancado/AC-zoo-results/blob/lean/archive-formalizations/PUBLISHING_AND_RIGHTS.md) are unchanged. No upstream submission is implied.
