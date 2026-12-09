# Linear algebra and algebraic closures

This package uses Mathlib with Lean 4.36.0. It checks parts of the fixed-field bases preprint and the algebraic-closures supplement using actual linear maps, quotient spaces, bases, and intermediate fields.

Run from this directory with Elan installed.

```sh
lake exe cache get Mathlib.Algebra.DirectSum.Module Mathlib.Data.Finset.Max Mathlib.Data.Finset.Sort \
  Mathlib.LinearAlgebra.Basis.Basic Mathlib.LinearAlgebra.Dimension.StrongRankCondition \
  Mathlib.LinearAlgebra.Finsupp.LinearCombination Mathlib.LinearAlgebra.Finsupp.Supported \
  Mathlib.LinearAlgebra.LinearIndependent.Lemmas Mathlib.LinearAlgebra.Quotient.Basic \
  Mathlib.Order.Prod.Lex.Basic Mathlib.Order.Sum.Order \
  Mathlib.FieldTheory.IsAlgClosed.Basic \
  Mathlib.FieldTheory.SplittingField.IsSplittingField
lake build
```

The [fixed-field extension proof](FixedFieldExtensions.lean) extends one scalar map on a direct sum and uses it for every coordinate. The [block-splitting proof](FixedFieldBlockSplitting.lean) takes the disjoint finite sets of basis elements as input. The [section proof](FixedFieldKernelSupports.lean) uses an extension into the kernel to construct a uniquely specified element in every fiber.

The [canonical row proof](FixedFieldCanonicalRows.lean) proves that pivot coordinates determine a vector, each pivot has a unique normalized row, and the rows span the finite-coordinate subspace. These results take excluded middle explicitly and have no `Classical.choice` dependency. The Mathlib coordinate transport recovers the span of the original exact-support class. The [canonical basis proof](FixedFieldCanonicalBasis.lean) uses the disjoint classes of original indices to prove that the tagged replacement rows form a basis of the original submodule. The coordinate transport and basis assembly use Mathlib's ambient `Classical.choice`.

The [support and pivot code](FixedFieldSupportPivotCode.lean) gives distinct subset codes to the actual tagged basis indices. It takes an embedding of the coordinate labels into subsets of a linearly ordered type and ordered enumerations of the finite supports. If the supplied coordinate order is well-founded, the code columns are well-ordered. A further supplied embedding of those columns gives subset codes in the chosen ordinal coordinate type. The row-recovery proof uses Mathlib's ambient `Classical.choice` through its field-coordinate representation.

The [joint-character proof](FixedFieldJointCharacters.lean) shows that the simultaneous eigencharacters of the operators compressed to a finite set of coordinates number at most as many as those coordinates. It constructs the canonical union of source components of a nonzero joint eigenvector's support and verifies eligibility at every vertex in that block using finite words of operator labels. The guarded checks report Mathlib's ambient `Classical.choice` dependency.

The [closure assembly proof](CoherentClosureIsomorphism.lean) constructs directed finite splitting-field stages from lists of polynomials, verifies that local isomorphisms restrict surjectively, and glues compatible local isomorphism graphs. [The torsor construction](ClosureFromTorsors.lean) applies graph-valued torsor compactness to these stages and yields a global isomorphism graph for supplied algebraic closures in the same carrier universe. These Mathlib formulations use the ambient classical metatheory. Guarded axiom checks identify the dependencies. The internal ZF statements still require interpreting the structures and hypotheses inside the set-theoretic model.
