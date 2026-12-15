import InternalIndependentSubsets

/-! Independence from capturing each internally finite support in one stage. -/

namespace OAI.PartitionConsistency.InternalIndependentFiniteCapture

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalLinearBasis InternalIndependentSubsets

variable {M : Type*} (E : M → M → Prop)

/-- If every internally finite list of distinct elements of a family is
contained in an independent family, then the family is independent.
The finite list and the capturing family are sets of the model. -/
theorem independent_of_finite_capture
    {w scalars vectors family scalarZero vectorZero alphabet eval : M}
    (familySub : ∀ x, E x family → E x vectors)
    (capture : ∀ length tags, E length w →
      Realize E ![tags, length, family] (injection 0 1 2) →
      ∃ stage, Independent E w scalars vectors stage scalarZero vectorZero alphabet eval ∧
        ∀ i x, E i length → EdgeSpec E tags i x → E x stage) :
    Independent E w scalars vectors family scalarZero vectorZero alphabet eval := by
  refine ⟨familySub, ?_⟩
  intro code coefficients combination fold i c edge
  obtain ⟨length, tags, word, lengthIn, coeffMap, tagInj, wordMap, codeSpec, terms⟩ := combination
  obtain ⟨stage, independent, contained⟩ := capture length tags lengthIn tagInj
  have oldInj := (realize_injection E ![tags, length, family] 0 1 2).mp tagInj
  have oldMap := (realize_mapsTo E ![tags, length, family] 0 1 2).mp oldInj.1
  have newMap : Realize E ![tags, length, stage] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![tags, length, stage] 0 1 2).mpr ⟨oldMap.1, contained⟩
  have newInj : Realize E ![tags, length, stage] (injection 0 1 2) :=
    (realize_injection E ![tags, length, stage] 0 1 2).mpr ⟨newMap, oldInj.2⟩
  have stageCombination : Combination E w scalars stage alphabet code coefficients :=
    ⟨length, tags, word, lengthIn, coeffMap, newInj, wordMap, codeSpec, terms⟩
  exact independent.2 code coefficients stageCombination fold i c edge

/-- A spanning family satisfying the finite-capture criterion is a basis in
the internal finite-combination encoding. -/
theorem basis_of_spanning_and_finite_capture
    {w scalars vectors family scalarZero vectorZero alphabet eval : M}
    (familySub : ∀ x, E x family → E x vectors)
    (spans : ∀ x, E x vectors → ∃ code coefficients,
      Combination E w scalars family alphabet code coefficients ∧
        InternalWordFold.WordFold E w alphabet eval vectors vectorZero code x)
    (capture : ∀ length tags, E length w →
      Realize E ![tags, length, family] (injection 0 1 2) →
      ∃ stage, Independent E w scalars vectors stage scalarZero vectorZero alphabet eval ∧
        ∀ i x, E i length → EdgeSpec E tags i x → E x stage) :
    BasisSpec E w scalars vectors family scalarZero vectorZero alphabet eval := by
  have independent := independent_of_finite_capture E familySub capture
  exact ⟨independent.1, spans, independent.2⟩

end OAI.PartitionConsistency.InternalIndependentFiniteCapture
