# AC zoo Lean transcription

This local draft starts with two steps that can be checked independently of their surrounding constructions. Both use Lean 4.36.0.

| Source | Checked step | Next step |
| --- | --- | --- |
| [Nielsen–Schreier preprint, p. 2](https://github.com/frederico-cancado/AC-zoo-results/blob/5de22fd6e142abc5d30b7397398cb6e9c7599b78/articles/2026-12-01-nielsen-schreier/Nielsen-Schreier-and-Choice-preprint.pdf) | [Distinct rotations of a weight-one word](nielsen-schreier/WeightedRotations.lean). Two different cuts of a finite integer word with sum one give different rotations. | Formalize cyclically reduced conjugacy, select the unique rotation by its weight tuple, and recover the section of the original surjection. |
| [Algebraic closures, §4](https://github.com/frederico-cancado/AC-zoo-results/blob/0d56c311f6885c604b1e9357de0648da77491696/articles/2026-10-14-algebraic-closures/algebraic_closures.tex) | [Unique root matching](root-matching/RootMatching.lean). A root-preserving bijection and exhaustive, injective labels specify a unique source label for each distinguished target root. | Formalize the rational function fields, the symmetric coefficients, and the attachment of the polynomial and root predicates to the supplied closures. |

With Lean 4.36.0 on your path, run these commands from the repository root.

```sh
lean -DwarningAsError=true lean/nielsen-schreier/WeightedRotations.lean
(cd lean/root-matching && lake build)
```

The rotation proof uses `propext` and `Quot.sound`. The root-matching relation and the selector with an explicit decoder use no axioms. The separate [classical packaging module](root-matching/ClassicalPackaging.lean) uses `Classical.choice` to turn propositional witnesses into a Lean function.

The complete implications over ZF and the model constructions remain to be formalized. For an over-ZF result, work with a derivation from ZF or with arbitrary models satisfying ZF, with choice confined to the stated internal hypotheses. Mathlib's concrete [`ZFSet` universe](https://leanprover-community.github.io/mathlib4_docs/Mathlib/SetTheory/ZFC/Basic.html) already satisfies choice. An audit of Lean axioms for an auxiliary lemma is a separate check from an interpretation into ZF.
