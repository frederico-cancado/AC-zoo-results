import InternalBasisNonzero

/-! Cancellation of nonzero scalars in an internal vector space. -/

namespace OAI.PartitionConsistency.InternalScalarVectorCancellation

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFields InternalBasisNonzero

variable {M : Type*} (E : M → M → Prop)

private theorem action_value (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action scalar vector : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (hs : E scalar scalars) (hv : E vector vectors) :
    ∃ result, E result vectors ∧ StepValue E action scalar vector result := by
  obtain ⟨pair, ordered⟩ := orderedPair_exists E model scalar vector
  have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
    ⟨scalar, vector, hs, hv, ordered⟩
  have info := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  obtain ⟨result, edge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp info.1).2 pair pairIn
  exact ⟨result, info.2 pair result pairIn edge, pair, ordered, edge⟩

/-- Every scalar sends the vector zero to zero. -/
theorem scalar_action_zero (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action scalar result : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (scalarIn : E scalar scalars) (step : StepValue E action scalar zero result) : result = zero := by
  obtain ⟨v, _, zeroStep⟩ := action_value E model space field.scalarLaws.addGroup.1 space.additiveGroup.1
  have eq := zeroScalar_action E model field space space.additiveGroup.1 zeroStep
  subst v
  exact space.actionAssoc scalar scalarZero scalarZero zero zero result zero scalarIn
    field.scalarLaws.addGroup.1 field.scalarLaws.addGroup.1 space.additiveGroup.1
    (field.scalarLaws.zeroAbsorbs scalar scalarIn) zeroStep step zeroStep

/-- Multiplication by a nonzero scalar is injective at zero. -/
theorem nonzero_scalar_action_eq_zero (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action scalar vector : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (scalarIn : E scalar scalars) (scalarNe : scalar ≠ scalarZero) (vectorIn : E vector vectors)
    (step : StepValue E action scalar vector zero) : vector = zero := by
  obtain ⟨inverse, inverseIn, inverseRight⟩ := field.inverse scalar scalarIn scalarNe
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  obtain ⟨productValue, ⟨_, inverseLeft⟩, _⟩ :=
    existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap inverseIn scalarIn
  have same := field.mulComm scalar inverse one productValue scalarIn inverseIn inverseRight inverseLeft
  subst productValue
  obtain ⟨atZero, _, inverseZero⟩ := action_value E model space inverseIn space.additiveGroup.1
  have zeroEq := scalar_action_zero E model field space inverseIn inverseZero
  subst atZero
  obtain ⟨unitValue, _, unitStep⟩ := action_value E model space field.scalarLaws.oneIn vectorIn
  have unitEq := space.actionUnit vector unitValue vectorIn unitStep
  have assoc := space.actionAssoc inverse scalar one vector zero zero unitValue inverseIn scalarIn
    field.scalarLaws.oneIn vectorIn inverseLeft step inverseZero unitStep
  exact unitEq.symm.trans assoc.symm

#print axioms scalar_action_zero
#print axioms nonzero_scalar_action_eq_zero

end OAI.PartitionConsistency.InternalScalarVectorCancellation
