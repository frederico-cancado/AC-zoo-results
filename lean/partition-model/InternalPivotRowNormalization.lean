import InternalCanonicalPivotCoordinates
import InternalScalarActionLaws

/-! Normalize a pivot witness without choosing from a family of subspaces. -/

namespace OAI.PartitionConsistency.InternalPivotRowNormalization

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalFields
open InternalScalarActionLaws InternalPointwiseLaws InternalSubspaceCosets InternalCanonicalPivotCoordinates

variable {M : Type*} (E : M → M → Prop)

/-- Every pivot coordinate has a subspace witness normalized to one there,
still vanishing at every earlier coordinate. Entries at later pivots are
not yet eliminated. -/
theorem pivot_has_normalized_leadingWitness (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      subspace relation pivot : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (isPivot : PivotCoordinate E subspace domain zero relation pivot) :
    ∃ row, E row subspace ∧ EdgeSpec E row pivot one ∧
      ∀ earlier, E earlier domain → EdgeSpec E relation earlier pivot → EdgeSpec E row earlier zero := by
  obtain ⟨pivotIn, vector, value, vectorSub, vectorValue, valueNe, earlierZero⟩ := isPivot
  have vectorIn := sub.subset vector vectorSub
  have vm := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp (actionSpec.1 vector vectorIn)
  have valueIn := vm.2 pivot value pivotIn vectorValue
  obtain ⟨inverse, inverseIn, valueInverse⟩ := field.inverse value valueIn valueNe
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  obtain ⟨reverse, ⟨_, inverseValue⟩, _⟩ :=
    existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap inverseIn valueIn
  have equal := field.mulComm value inverse one reverse valueIn inverseIn valueInverse inverseValue
  have inverseOne : StepValue E mul inverse value one := equal.symm ▸ inverseValue
  obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model inverse vector
  have pairIn := ((realize_cartesian E ![actionProduct, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
    ⟨inverse, vector, inverseIn, vectorIn, pairSpec⟩
  have actionOn := ((realize_mapsTo E ![action, actionProduct, vectors] 0 1 2).mp space.actionMap).1
  obtain ⟨row, rowEdge, _⟩ := ((realize_functionOn E ![action, actionProduct] 0 1).mp actionOn).2 pair pairIn
  have scale : StepValue E action inverse vector row := ⟨pair, pairSpec, rowEdge⟩
  have rowSub := sub.scaleClosed inverse vector row inverseIn vectorSub scale
  have values := ((actionSpec.2 inverse vector row inverseIn vectorIn).mp scale).2
  refine ⟨row, rowSub, (values pivot one).mpr ⟨pivotIn, value, vectorValue, inverseOne⟩, ?_⟩
  intro earlier earlierIn before
  exact (values earlier zero).mpr ⟨earlierIn, zero, earlierZero earlier earlierIn before,
    field.scalarLaws.zeroAbsorbs inverse inverseIn⟩

/-- A normalized pivot row can clear that coordinate in any subspace vector.
All coordinates at which the pivot row is zero retain their values. -/
theorem eliminate_normalizedPivot (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      subspace pivot vector row : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (pivotIn : E pivot domain) (vectorSub : E vector subspace) (rowSub : E row subspace)
    (rowOne : EdgeSpec E row pivot one) :
    ∃ result, E result subspace ∧ EdgeSpec E result pivot zero ∧
      ∀ coordinate value, E coordinate domain → EdgeSpec E row coordinate zero →
        EdgeSpec E vector coordinate value → EdgeSpec E result coordinate value := by
  have vectorIn := sub.subset vector vectorSub
  have rowIn := sub.subset row rowSub
  have vectorMap := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp (actionSpec.1 vector vectorIn)
  obtain ⟨value, vectorValue, _⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp vectorMap.1).2 pivot pivotIn
  have valueIn := vectorMap.2 pivot value pivotIn vectorValue
  obtain ⟨negative, negativeIn, sumZero, _⟩ := field.scalarLaws.addGroup.2.2.2.2.2 value valueIn
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  obtain ⟨reverse, ⟨_, negOne⟩, _⟩ :=
    existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap negativeIn field.scalarLaws.oneIn
  have eq := field.mulComm one negative negative reverse field.scalarLaws.oneIn negativeIn
    (field.scalarLaws.mulUnit negative negativeIn) negOne
  have negTimesOne : StepValue E mul negative one negative := eq.symm ▸ negOne
  obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model negative row
  have pairIn := ((realize_cartesian E ![actionProduct, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
    ⟨negative, row, negativeIn, rowIn, pairSpec⟩
  have actionInfo := (realize_mapsTo E ![action, actionProduct, vectors] 0 1 2).mp space.actionMap
  obtain ⟨term, termEdge, _⟩ := ((realize_functionOn E ![action, actionProduct] 0 1).mp actionInfo.1).2 pair pairIn
  have termIn := actionInfo.2 pair term pairIn termEdge
  have scale : StepValue E action negative row term := ⟨pair, pairSpec, termEdge⟩
  have termSub := sub.scaleClosed negative row term negativeIn rowSub scale
  have termValues := ((actionSpec.2 negative row term negativeIn rowIn).mp scale).2
  have termPivot : EdgeSpec E term pivot negative :=
    (termValues pivot negative).mpr ⟨pivotIn, one, rowOne, negTimesOne⟩
  have vectorCart : Realize E ![vectorSquare, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![vectorSquare, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![vectorSquare, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨result, ⟨_, sum⟩, _⟩ :=
    existsUnique_stepValue E model vectorCart space.additiveGroup.2.2.1 vectorIn termIn
  have resultSub := sub.addClosed vector term result vectorSub termSub sum
  have resultValues := ((pointwise.2 vector term result vectorIn termIn).mp sum).2
  refine ⟨result, resultSub, (resultValues pivot zero).mpr ⟨pivotIn, value, negative, vectorValue, termPivot, sumZero⟩, ?_⟩
  intro coordinate a coordinateIn rowZero vectorA
  have termZero : EdgeSpec E term coordinate zero :=
    (termValues coordinate zero).mpr ⟨coordinateIn, zero, rowZero, field.scalarLaws.zeroAbsorbs negative negativeIn⟩
  have aIn := vectorMap.2 coordinate a coordinateIn vectorA
  exact (resultValues coordinate a).mpr ⟨coordinateIn, a, zero, vectorA, termZero,
    (field.scalarLaws.addGroup.2.2.2.2.1 a aIn).2⟩

#print axioms pivot_has_normalized_leadingWitness
#print axioms eliminate_normalizedPivot

end OAI.PartitionConsistency.InternalPivotRowNormalization
