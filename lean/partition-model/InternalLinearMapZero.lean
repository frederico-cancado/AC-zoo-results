import InternalBasisNonzero
import InternalProjectionLinearity

/-! An internal linear map preserves the vector zero. -/

namespace OAI.PartitionConsistency.InternalLinearMapZero

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFields InternalBasisNonzero InternalProjectionLinearity

variable {M : Type*} (E : M → M → Prop)

/-- Every internal linear endomorphism maps the zero vector to itself. -/
theorem linearMap_zero (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action operator : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (linear : LinearMapSpec E scalars vectors add action operator) : EdgeSpec E operator zero zero := by
  have zeroIn := space.additiveGroup.1
  have info := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  obtain ⟨image, imageEdge, _⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp info.1).2 zero zeroIn
  have imageIn := info.2 zero image zeroIn imageEdge
  have actionValue (v : M) (hv : E v vectors) : ∃ result, E result vectors ∧ StepValue E action scalarZero v result := by
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model scalarZero v
    have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
      ⟨scalarZero, v, field.scalarLaws.addGroup.1, hv, ordered⟩
    have actionInfo := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
    obtain ⟨result, edge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionInfo.1).2 pair pairIn
    exact ⟨result, actionInfo.2 pair result pairIn edge, pair, ordered, edge⟩
  obtain ⟨a, _, first⟩ := actionValue zero zeroIn
  obtain ⟨b, _, second⟩ := actionValue image imageIn
  have ea := zeroScalar_action E model field space zeroIn first
  have eb := zeroScalar_action E model field space imageIn second
  subst a
  subst b
  have same := linear.2.2 scalarZero zero zero image image zero field.scalarLaws.addGroup.1 zeroIn first imageEdge imageEdge second
  exact same ▸ imageEdge

#print axioms linearMap_zero

end OAI.PartitionConsistency.InternalLinearMapZero
