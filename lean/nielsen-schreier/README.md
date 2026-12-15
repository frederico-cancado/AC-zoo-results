# Nielsen–Schreier and choice in Lean

This package checks the typed argument in Frederico Cançado’s [1 December 2026 preprint](https://github.com/frederico-cancado/AC-zoo-results/blob/5de22fd6e142abc5d30b7397398cb6e9c7599b78/articles/2026-12-01-nielsen-schreier/Nielsen-Schreier-and-Choice-preprint.pdf). The source and formalization were developed with Codex assistance. The [archive license](https://github.com/frederico-cancado/AC-zoo-results/blob/lean/archive-formalizations/LICENSE) and [rights notes](https://github.com/frederico-cancado/AC-zoo-results/blob/lean/archive-formalizations/PUBLISHING_AND_RIGHTS.md) apply.

## Compile and inspect

Install [Elan](https://lean-lang.org/install/). Open a terminal in this directory and run the following commands. The toolchain file selects Lean 4.36.0. This package uses Lean’s core library.

```sh
lake build
lake env lean Inspect.lean
```

The first command checks the proofs, including guarded axiom reports. The second prints the definitions, theorem types and axiom dependencies. Open [NielsenSchreierChoice.lean](NielsenSchreierChoice.lean) to read the main argument.

## Checked result

In each universe, `ACZoo.NielsenSchreier.nielsenSchreier_iff_choice` proves both equivalences under propositional excluded middle and `UniqueChoice`. The latter packages a total relation **already proved single-valued** as a Lean function. Ordinary `FunctionChoice` selects from arbitrary total relations.

* `graphChoice_of_normal` starts with normal-subgroup freeness and decisions for propositions. For a total relation, project its graph onto its index type. The projection is onto. One basis of the associated normal kernel gives a unique member of every fiber by [marker decoding and minimum weight rotation](LocalSurjection.lean). This gives a single-valued total subrelation without extracting a function.
* `subgroupFreeness_of_choice` assumes only `FunctionChoice`. A two-point argument gives decisions for propositions. [The well-ordering proof](ChoiceWellOrder.lean) orders the signed alphabet. Least coset spellings and [Schreier rewriting](SchreierRewriting.lean) then give inverse group maps.
* The three named results have guarded dependencies `propext` and `Quot.sound`. The earlier local function-valued theorem `kernel_free_iff_section` uses `Classical.choice`. The global proof uses its graph-level ingredient `exists_unique_selectedMember` directly.

The reverse direction uses the free target from page 3 of the preprint. Each free group is the signed-word quotient. A free basis gives an isomorphism with such a group. The proof works with Lean types and relations in a common universe. The [separate first-order ZF proof](../partition-model/NIELSEN_SCHREIER.md) establishes both global equivalences in arbitrary models, including those with nonstandard finite lengths. It uses an eight-element group and finite determination to prove the reversal.

Matthew A. Niemiro’s [Theorem 4.1](https://arxiv.org/html/2612.02977v1#S4) gives another proof of the reversal by a cohomological argument. Both arguments use a kernel and a marker. This package uses the preprint’s cyclic weight comparison.
