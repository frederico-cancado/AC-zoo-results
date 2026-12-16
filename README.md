# Three equivalences with the axiom of choice over ZF

Frederico Cançado · AC ZOO

Let NS be the assertion that every subgroup of a free group is free. Let
NSₙ be the same assertion restricted to normal subgroups. For a fixed
commutative field F with 0 ≠ 1, let B(F) mean that every vector space over F
has a Hamel basis. The following statements are proved in the first-order
language of set theory.

| Result | Independent statement | Proof in Lean |
| --- | --- | --- |
| ZF ⊢ NS ↔ AC | [Nielsen–Schreier](NS/Challenge.lean) | [`derives_nielsenSchreierIffAC`](ACZoo/Part26.lean#L1161) |
| ZF ⊢ NSₙ ↔ AC | [Normal subgroups](NS/Challenge.lean) | [`derives_normalNielsenSchreierIffAC`](ACZoo/Part26.lean#L1166) |
| ZF ⊢ ∀ F (Field(F) → (B(F) ↔ AC)) | [Fixed-field bases](Basis/Challenge.lean) | [`derives_fixedFieldBasisIffAC`](ACZoo/Part23.lean#L2294) |

The quantifier on F is outside the equivalence. For example, the assertion
that every vector space over the two-element field has a basis already
implies choice. No ordering of F is given.

## What Lean checks

The formulas quantify over the sets of a model, including its groups, maps,
fields, vector spaces and bases. The proofs first establish the equivalences
in every model of ZF. Completeness then gives the existence of finite
natural-deduction proofs. The parameter `n` in `∃ n, Derives (ZF.at n) …`
counts variables in the proof context. Each conclusion is a closed sentence.
The code does not print a derivation tree.

Choice is absent from the object theory ZF. In the surrounding Lean
metatheory these results use `propext`, `Classical.choice` and `Quot.sound`.
The definitions of the calculus, Separation and Replacement are included
in each independent statement so that a reader can inspect the premises.

### Nielsen–Schreier

With choice, take a connected transversal of the cosets. The proof uses a
wreath product to extend assignments on the Schreier generators and proves
uniqueness by generation. Conversely, it suffices to assume freeness for
normal subgroups. An eight-element group detects which inputs affect an
evaluation. Finite dependence gives finite sets meeting the fibers of a
surjection. A reduction in pure ZF yields choice.

The [1 December preprint](https://github.com/frederico-cancado/AC-zoo-results/blob/5de22fd6e142abc5d30b7397398cb6e9c7599b78/articles/2026-12-01-nielsen-schreier/Nielsen-Schreier-and-Choice-preprint.pdf)
uses cyclic weights in the reverse direction. The statements selected here
are both equivalences on page 1. The separate splitting assertion on page 3
is outside this comparison.

### Bases over one fixed field

The reverse implication uses a basis for the kernel of a fiber-sum map.
It gives sections of surjections for which the domain embeds in the power
set of an ordinal. These sections suffice for choice in ZF. In the other
direction, well-order the vectors and construct a basis by transfinite
recursion. The [7 December preprint](https://github.com/frederico-cancado/AC-zoo-results/tree/74eb32d5a90f63ab8896a0d6ad2cd91f6c50abaa/articles/2026-12-07-fixed-field-bases)
and the Lean development give different constructions in parts of the proof.

## Reproduce the checks

Install [Lean with elan](https://lean-lang.org/install/). From a checkout
of this branch, run the following commands in the directory containing
`lean-toolchain`. Lake selects Lean 4.36.0. The manifest fixes Mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
lake exe cache get
lake build NS.Solution Basis.Solution
lake env lean Audit.lean
```

The audit checks all three original derivations and their three Palomar
counterparts against the axiom list above. To compare the declarations with the two
independent statements, use Linux with working bubblewrap and user namespaces.

```sh
lake comparator --config NS/comparator.json
lake comparator --config Basis/comparator.json
```

Each Challenge file contains the definitions and an intentional `sorry`
in place of each proof. The [NS Solution](NS/Solution.lean)
and [basis Solution](Basis/Solution.lean) import only the proof modules.
Each proves that the displayed ZF axioms and both schemes give the same
theory as the archived development. Lean verifies that the corresponding
sentences are definitionally equal by reflexivity. This lets the two
standalone statements use their own namespaces while retaining the original
theorems and their proofs.
Comparator checks that the selected types agree, that the proofs check,
and that their dependencies use only the permitted axioms. The statement
files must be checked separately from the Solutions, since the names agree.

## Sources and attribution

The [proof index](INDEX.md) maps the Lean modules to the pinned
[AC ZOO development](https://github.com/frederico-cancado/AC-zoo-results/tree/04d3af99628826b4511d8ea2eafb77d6b1573db2/lean/partition-model).
The port groups related files into sections, introduces Lean module headers,
exposes definitions needed in public statements, and omits unrelated
developments and intermediate diagnostic commands. It preserves the names of
the three conclusions. The two [NS](NS/formalization.yaml) and
[basis](Basis/formalization.yaml) records document the sources, related work,
differences from the manuscripts and use of AI. Neither record claims
priority or independent mathematical review.

Original AC ZOO material by Frederico Cançado is distributed under
[CC BY 4.0](LICENSE) to the extent the author holds the relevant rights.
OpenAI's [partition-principle formalization](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/SetTheory/PartitionConsistency)
supplies the logic, ZF axioms, completeness argument and related definitions
excerpted and adapted in [Foundations](ACZoo/Foundations.lean) and the two
Challenge files. These contributions retain their [Apache 2.0 terms](third_party/openai/LICENSE).
Mathlib is an external [Apache 2.0 dependency](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/LICENSE).
