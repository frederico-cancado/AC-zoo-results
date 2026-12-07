# Private root-matching Lean starter

This checks the final root-matching argument in §4 of
[Algebraic closures: existence without uniqueness](../../articles/2026-10-14-algebraic-closures/algebraic_closures.tex),
proof of `thm:acfin`, final paragraph. It is a partial formalization for local
research. It does **not** establish `ZF ⊢ (E ∧ U) → AC_fin`, the symmetric-model
construction, or the article as a whole.

The source checked here is at repository commit
`5de22fd6e142abc5d30b7397398cb6e9c7599b78`; the TeX file has SHA-256
`349859512d71d03f58ed78393dc73c60512918dd79eec35b001fa26de705e120`.
The proof paragraph is line 164 in that source version.

## Checked statement

The central theorem `ACZoo.RootMatching.functional_relation` proves the following
conditional proposition:

```text
for every i, there exists exactly one a : A i such that
    h (x i a) = y i.
```

`UniqueWitness P` spells out unique existence as
`∃ a, P a ∧ ∀ b, P b → b = a`; this keeps the starter dependent on Lean's `Init`
only, without mathlib. `RootSystem` supplies all the mathematical premises:

| Lean field | Required input | Source interpretation |
| --- | --- | --- |
| `map`, `mapInjective`, `mapSurjective` | A bijection `C → D` | The supplied base-field isomorphism `h` |
| `label`, `labelsInjective` | Distinct source labels `A i → C` | The independent variables `x_(i,a)` |
| `distinguished`, `distinguishedIsRoot` | One specified target root at each index | `y_(i,1)` |
| `sourceRoot`, `targetRoot` | Explicit root predicates | Roots of the same base polynomial `P_i` |
| `rootsReflected` | A target root of `h c` makes `c` a source root | Root preservation by the inverse base-field isomorphism |
| `rootsExhausted` | Every source root has a source label | The displayed factorization gives all roots |

The proof uses surjectivity to obtain a preimage of `y i`, reflects its root
property, and uses exhaustive labels to obtain `a`. Injectivity of the map and
labels establishes uniqueness. It does not use finiteness or nonemptiness as
additional premises: those facts belong to the earlier unformalized algebraic
construction and are unnecessary once the stated root data are supplied.

`matching_selectors_agree` proves pointwise agreement of any two supplied
functions satisfying the matching equations.

## Constructive and classical parts

[RootMatching.lean](RootMatching.lean) contains the main functional relation and
pointwise uniqueness proof. Its `RootDecoders` interface also provides a
constructive selector **when actual inverse and root-decoder procedures are
supplied as Type-level data**. These stronger inputs are explicit; the file does
not derive such procedures by extracting the earlier Prop-valued existentials.

[ClassicalPackaging.lean](ClassicalPackaging.lean) is optional. It explicitly uses
`Classical.choose` to package the unique existential matches as a Lean dependent
function and proves that this function satisfies the equations. This is useful
as a typed interface, but is **not** a formalization of the paper's appeal to ZF
Replacement and does not justify its choice-free foundations.

[Audit.lean](Audit.lean) uses guarded `#print axioms` checks:

| Declarations | Exact axiom report |
| --- | --- |
| `unique_matching_label`, `functional_relation`, `matching_selectors_agree` | No axioms |
| `decodedMatch`, `selectorOfDecoders`, `selectorOfDecoders_matches` | No axioms |
| Classical `selector`, `selector_matches`, `selector_is_forced` | `Classical.choice` only |

There are no admitted proofs, custom axiom declarations, or native-evaluation
proof shortcuts. The premises in `RootSystem` remain premises, not verified
facts about the article's fields. The guarded audit fails if the listed axiom
dependencies change. Lean documents this audit procedure in its
[proof-validation reference](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

## Foundational boundary and next steps

These are statements in Lean's dependent type theory. An axiom-free proof of the
conditional matching proposition is not itself a formal derivation over ZF.
The main file avoids ambient classical choice, while the optional packaging
records it openly.

A full choice-sensitive formalization must use arbitrary models of ZF with
internal sets and functions, or construct a syntactic ZF derivation. Treating
mathlib's `ZFSet` as a choiceless ambient universe would not suffice:
[`Mathlib.SetTheory.ZFC.Basic`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/SetTheory/ZFC/Basic.html#ZFSet.choice)
models ZFC and proves `ZFSet.choice` from Lean's choice axiom.

The following connections are still missing:

1. The rational function fields and algebraic independence of their elementary
   symmetric expressions, with specified common-base embeddings.
2. Algebraicity, the two uses of `E` to obtain supplied closures, and the use of
   `U` to obtain a base-field isomorphism.
3. The finite polynomial factorizations, distinct labels, exhaustive root lists,
   distinguished labelled target roots, and reflection of the root predicates.
4. A translation of the constructive functional relation into an internal ZF
   definable relation, followed by the source proof's Replacement argument.

No choiceless universe or family without a selector is constructed here.

## Run

Pinned toolchain: **Lean 4.36.0**
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). There are no external Lake packages
and no mathlib download. The [official release](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
contains the binaries used for the local check.

With Lean 4.36.0 on `PATH`, run from this folder:

```sh
lake build
lake env lean Audit.lean
```

For the isolated toolchain used during this session:

```sh
export PATH=/tmp/ac-zoo-lean-oh8wd6sp/lean-4.36.0-linux/bin:$PATH
lake build
lake env lean Audit.lean
```

The temporary binary path is machine-local and may be removed later; the
`lean-toolchain` file preserves the required version. Lake writes generated
files under ignored `.lake/`. The recorded build and direct audit output are in
[CHECKED.log](CHECKED.log).
