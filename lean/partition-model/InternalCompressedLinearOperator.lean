import InternalBasisLinearProjection
import InternalLinearMapComposition

/-! Composition of an internal operator with a basis-coordinate projection. -/

namespace OAI.PartitionConsistency.InternalCompressedLinearOperator

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalProjectionLinearity InternalBasisLinearProjection InternalLinearMapComposition

variable {M : Type*} (E : M → M → Prop)

/-- An internal linear operator followed by the projection onto a selected
basis subset is an internal linear operator, with the exact projection and
composition laws. -/
theorem exists_compressedLinearOperator (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval selected operator : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (operatorLinear : LinearMapSpec E scalars vectors add action operator) :
    ∃ finiteSpace coefficientMap projection compressed,
      (∀ graph, E graph finiteSpace ↔ Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support) ∧
      Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
      LinearMapSpec E scalars vectors add action projection ∧
      (∀ vector result original masked, EdgeSpec E projection vector result →
        EdgeSpec E coefficientMap vector original → EdgeSpec E coefficientMap result masked →
        ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
          ((E b selected ∧ EdgeSpec E original b a) ∨ (¬ E b selected ∧ a = scalarZero))) ∧
      (∀ vector first second, E vector vectors → EdgeSpec E projection vector first →
        EdgeSpec E projection first second → second = first) ∧
      LinearMapSpec E scalars vectors add action compressed ∧
      ∀ x y, EdgeSpec E compressed x y ↔ E x vectors ∧ ∃ middle,
        EdgeSpec E operator x middle ∧ EdgeSpec E projection middle y := by
  obtain ⟨finiteSpace, coefficientMap, projection, finiteSpec, inj, coeffSpec, linear, coords, idem⟩ :=
    exists_basisLinearProjection E model omegaSpec field space setup basisSpec (selected := selected)
  obtain ⟨compressed, compLinear, edges⟩ := exists_composedLinearMap E model space operatorLinear linear
  exact ⟨finiteSpace, coefficientMap, projection, compressed, finiteSpec, inj, coeffSpec, linear,
    coords, idem, compLinear, edges⟩

#print axioms exists_compressedLinearOperator

end OAI.PartitionConsistency.InternalCompressedLinearOperator
