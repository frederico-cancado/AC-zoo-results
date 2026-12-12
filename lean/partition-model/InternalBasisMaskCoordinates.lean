import InternalBasisCoordinateMask

/-! Coordinate behavior of the transported basis mask. -/

namespace OAI.PartitionConsistency.InternalBasisMaskCoordinates

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalBasisCoordinateMask

variable {M : Type*} (E : M → M → Prop)

/-- The coefficient graph after a transported mask is the pointwise mask
of the original coefficient graph. -/
theorem basisMask_coordinates {w scalars scalarZero vectors zero basis alphabet eval finiteSpace coefficientMap mask projection selected
    vector result original masked : M}
    (coeffOn : Realize E ![coefficientMap, vectors] (functionOn 0 1))
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (maskEdges : ∀ f g, EdgeSpec E mask f g ↔ E f finiteSpace ∧
      Realize E ![g, basis] (functionOn 0 1) ∧
      ∀ b a, EdgeSpec E g b a ↔ E b basis ∧
        ((E b selected ∧ EdgeSpec E f b a) ∨ (¬ E b selected ∧ a = scalarZero)))
    (projectionEdges : ∀ v r, EdgeSpec E projection v r ↔ E v vectors ∧
      ∃ f g, EdgeSpec E coefficientMap v f ∧ EdgeSpec E mask f g ∧ EdgeSpec E coefficientMap r g)
    (projectionEdge : EdgeSpec E projection vector result)
    (originalEdge : EdgeSpec E coefficientMap vector original)
    (maskedEdge : EdgeSpec E coefficientMap result masked) :
    ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
      ((E b selected ∧ EdgeSpec E original b a) ∨ (¬ E b selected ∧ a = scalarZero)) := by
  obtain ⟨vectorIn, f, g, ef, maskEdge, eg⟩ := (projectionEdges vector result).mp projectionEdge
  obtain ⟨_, _, vectorUnique⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffOn).2 vector vectorIn
  have fEq := (vectorUnique f ef).trans (vectorUnique original originalEdge).symm
  subst f
  have resultIn := ((coeffSpec result masked).mp maskedEdge).1
  obtain ⟨_, _, resultUnique⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffOn).2 result resultIn
  have gEq := (resultUnique g eg).trans (resultUnique masked maskedEdge).symm
  subst g
  exact ((maskEdges original masked).mp maskEdge).2.2

/-- Construct a basis mask with its coordinate law stated directly. -/
theorem exists_basisMaskWithCoordinates (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval selected : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval) :
    ∃ finiteSpace coefficientMap projection,
      (∀ graph, E graph finiteSpace ↔ Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support) ∧
      Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
      Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
      ∀ vector result original masked, EdgeSpec E projection vector result →
        EdgeSpec E coefficientMap vector original → EdgeSpec E coefficientMap result masked →
        ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
          ((E b selected ∧ EdgeSpec E original b a) ∨ (¬ E b selected ∧ a = scalarZero)) := by
  obtain ⟨finiteSpace, coefficientMap, mask, projection, finiteSpec, inj, _, coeffSpec, _, maskEdges, projectionMap, projectionEdges⟩ :=
    exists_basisCoordinateMask E model omegaSpec field space setup basisSpec (selected := selected)
  have coeffOn := ((realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp
    ((realize_injection E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp inj).1).1
  exact ⟨finiteSpace, coefficientMap, projection, finiteSpec, inj, coeffSpec, projectionMap,
    fun vector result original masked pe oe me => basisMask_coordinates E coeffOn coeffSpec maskEdges projectionEdges pe oe me⟩

#print axioms basisMask_coordinates
#print axioms exists_basisMaskWithCoordinates

end OAI.PartitionConsistency.InternalBasisMaskCoordinates
