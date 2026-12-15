import InternalFixedFieldBasisEquivalence

/-!
# Consequences of the fixed-field basis equivalence

These statements retain the internal field, vector-space and basis encodings.
In particular, a witness to failure of Choice produces an internal vector-space
presentation for which the encoded basis predicate has no witness.
-/

namespace OAI.PartitionConsistency.InternalFixedFieldConsequences

open Formula SetLanguage InternalFields InternalFixedFieldBasis InternalLinearBasis
open InternalFunctionVectorSpace InternalAntichains InternalFixedFieldBasisEquivalence

variable {M : Type*} (E : M → M → Prop)

/-- A single internal field whose spaces all have bases implies internal Choice. -/
theorem AC_of_some_field_with_bases (model : Models E ZF)
    (witness : ∃ scalars square add mul zero one,
      FieldTable E scalars square add mul zero one ∧
        BasesForField E scalars square add mul zero one) : Realize E Fin.elim0 AC := by
  obtain ⟨scalars, square, add, mul, zero, one, field, bases⟩ := witness
  exact (realize_fixedFieldBasisIffAC E).mp
    (realize_fixedFieldBasisIffAC_of_ZF E model) scalars square add mul zero one field |>.mp bases

/-- If internal Choice fails, every internal field has an internally presented
vector space and compatible finite-combination setup with no encoded basis. -/
theorem exists_space_without_basis_of_not_AC (model : Models E ZF)
    (notChoice : ¬ Realize E Fin.elim0 AC)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one) :
    ∃ vectors square add zero product action alphabet foldProduct foldOp w,
      Realize E ![w] (omega 0) ∧
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero
        product action ∧
      CombinationSetup E scalars vectors add action alphabet foldProduct foldOp ∧
      ∀ basis, ¬ BasisSpec E w scalars vectors basis scalarZero zero alphabet foldOp := by
  classical
  have notBases : ¬ BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one := by
    intro bases
    exact notChoice (AC_of_some_field_with_bases E model
      ⟨scalars, scalarSquare, scalarAdd, scalarMul, scalarZero, one, field, bases⟩)
  unfold BasesForField at notBases
  push Not at notBases
  exact notBases

end OAI.PartitionConsistency.InternalFixedFieldConsequences
