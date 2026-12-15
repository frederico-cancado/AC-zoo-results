# Linear algebra and algebraic closures

This package uses Mathlib with Lean 4.36.0. It checks parts of the fixed-field bases preprint and the algebraic-closures supplement using actual linear maps, quotient spaces, bases, and intermediate fields.

Run from this directory with Elan installed.

```sh
lake exe cache get Mathlib.Algebra.DirectSum.Module Mathlib.Data.Finset.Max Mathlib.Data.Finset.Sort \
  Mathlib.Data.List.Shortlex Mathlib.Order.PiLex Mathlib.SetTheory.Cardinal.Arithmetic \
  Mathlib.LinearAlgebra.Basis.Basic Mathlib.LinearAlgebra.Dimension.StrongRankCondition \
  Mathlib.LinearAlgebra.Finsupp.LinearCombination Mathlib.LinearAlgebra.Isomorphisms \
  Mathlib.LinearAlgebra.Finsupp.Supported \
  Mathlib.LinearAlgebra.LinearIndependent.Lemmas Mathlib.LinearAlgebra.Quotient.Basic \
  Mathlib.Order.Prod.Lex.Basic Mathlib.Order.Sum.Order \
  Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis Mathlib.Combinatorics.Matroid.Circuit \
  Mathlib.Combinatorics.Hall.Finite Mathlib.Order.Filter.Ultrafilter.Basic \
  Mathlib.FieldTheory.IsAlgClosed.Basic \
  Mathlib.FieldTheory.SplittingField.IsSplittingField
lake build
```

The [fixed-field extension proof](FixedFieldExtensions.lean) extends one scalar map on a direct sum and uses it for every coordinate. The [block-splitting proof](FixedFieldBlockSplitting.lean) takes the disjoint finite sets of basis elements as input. The [section proof](FixedFieldKernelSupports.lean) uses an extension into the kernel to construct a uniquely specified element in every fiber.

The [canonical row proof](FixedFieldCanonicalRows.lean) proves that pivot coordinates determine a vector, each pivot has a unique normalized row, and the rows span the finite-coordinate subspace. These results take excluded middle explicitly and have no `Classical.choice` dependency. The Mathlib coordinate transport recovers the span of the original exact-support class. The [canonical basis proof](FixedFieldCanonicalBasis.lean) uses the disjoint classes of original indices to prove that the tagged replacement rows form a basis of the original submodule. The coordinate transport and basis assembly use Mathlib's ambient `Classical.choice`.

The [support and pivot code](FixedFieldSupportPivotCode.lean) gives distinct subset codes to the actual tagged basis indices. It takes an embedding of the coordinate labels into subsets of a linearly ordered type and ordered enumerations of the finite supports. If the supplied coordinate order is well-founded, the code columns are well-ordered. A further supplied embedding of those columns gives subset codes in the chosen ordinal coordinate type. The row-recovery proof uses Mathlib's ambient `Classical.choice` through its field-coordinate representation.

The [joint-character proof](FixedFieldJointCharacters.lean) shows that the simultaneous eigencharacters of the operators compressed to a finite set of coordinates number at most as many as those coordinates. It constructs the canonical union of source components of a nonzero joint eigenvector's support and verifies eligibility at every vertex in that block using finite words of operator labels. The guarded checks report Mathlib's ambient `Classical.choice` dependency.

[FixedFieldProjectionLabels.lean](FixedFieldProjectionLabels.lean) assigns each projected vector its finite set of intersected past blocks. It bounds each fiber by its coordinate dimension, constructs an embedding using the label and the rank in its fiber, and derives projected dependence from a supplied nonembedding hypothesis. [FixedFieldMinimalDependence.lean](FixedFieldMinimalDependence.lean) finds a least-cardinality finite dependent subfamily and proves that its relation has full support and a unique normalization at each selected index. It lifts the relation to a nonzero joint eigenvector and gives a canonical eligible block outside the used coordinates.

[FixedFieldCanonicalDependence.lean](FixedFieldCanonicalDependence.lean) breaks ties by the lexicographic order of increasing index lists and normalizes at the first index. [FixedFieldOrdinalLabels.lean](FixedFieldOrdinalLabels.lean) proves the cardinality of the finite labels and natural ranks and calculates the Hartogs bound. [FixedFieldLongProposals.lean](FixedFieldLongProposals.lean) implements the transfinite recursion. [FixedFieldHartogsProposals.lean](FixedFieldHartogsProposals.lean) discharges the nonembedding assumption at each stage and proves the existence of the disjoint list of eligible blocks from a supplied independent joint eigenfamily. The guarded checks report the ambient classical dependencies.

[FixedFieldProductProposals.lean](FixedFieldProductProposals.lean) constructs the product-space unit vectors and diagonal bit operators for a supplied family of binary characters. Given a basis of that product space, it transports the vectors and operators to finite-support coordinates and applies the Hartogs proposal theorem. Its hypotheses supply the binary characters and a product-space basis.

[FixedFieldAllocation.lean](FixedFieldAllocation.lean) constructs the priority order using shortlex on finite sets of operator words and binary lexicographic ranks within finite stages. `exists_allocated_product_blocks` supplies the resulting priority and proposal data to the allocation theorem. `finsupp_extends_of_binary_embedding` combines those blocks with the direct-summand argument.

[FixedFieldSections.lean](FixedFieldSections.lean) proves `exists_section_of_subset_embedding` by composing the canonical replacement-basis code, linear extension into the kernel, and least-support selection. The extension and section theorems work with a well-ordered code-column type in the same universe. Their guarded axiom checks record ambient `Classical.choice`.

[FixedFieldEnumeration.lean](FixedFieldEnumeration.lean) codes the initial segment, earlier values, and fresh value of each proper partial enumeration. `exists_powerset_enumeration_of_bases` obtains a section of the map forgetting the fresh value and uses the abstract Hartogs recursion to enumerate the powerset. The guarded axiom check records ambient `Classical.choice`.

The [closure assembly proof](CoherentClosureIsomorphism.lean) constructs directed finite splitting-field stages from lists of polynomials, verifies that local isomorphisms restrict surjectively, and glues compatible local isomorphism graphs. [The torsor construction](ClosureFromTorsors.lean) applies graph-valued torsor compactness to these stages and yields a global isomorphism graph for supplied algebraic closures in the same carrier universe. These Mathlib formulations use the ambient classical metatheory. Guarded axiom checks identify the dependencies. The internal ZF statements still require interpreting the structures and hypotheses inside the set-theoretic model.

[LinearEquationCompactness.lean](LinearEquationCompactness.lean) checks the algebraic-closure supplement’s equivalences between scalar extension, separation of a nonzero vector, and compactness of linear equations over a field in the same universe. One direction factors through the span of coefficient vectors. The converse solves each finite subsystem on a single finitely generated subspace and applies compactness to the additivity, scalar, and prescribed-value equations. These are typed Mathlib results with ambient classical axioms.

[AlgebraicLeastSupport.lean](AlgebraicLeastSupport.lean) proves the least finite algebraic-support lemma from the transcendence-bases working note, its invariance under nonzero base-field scaling, the finite Hall inequalities for these supports, and a conditional equipotence result under the explicitly stated finite-Hall-choice principle. [FiniteHallUltrafilter.lean](FiniteHallUltrafilter.lean) derives that principle from an explicit ultrafilter-extension hypothesis and applies it to algebraic families. [PowersetPrimeIdeal.lean](PowersetPrimeIdeal.lean) checks powerset prime-ideal extension iff ultrafilter extension and applies it to the algebraic argument. It also specializes an explicitly stated general Boolean-prime-ideal extension assumption to the relevant powerset algebras. A universe-scoped Boolean-prime-ideal assumption yields equipotence of two supplied transcendence bases. The internal ZF/ZFA interpretation remains unformalized. This is a typed Mathlib proof with classical metatheoretic axioms; it does not establish the note’s ZF or ZFA choice equivalence.
