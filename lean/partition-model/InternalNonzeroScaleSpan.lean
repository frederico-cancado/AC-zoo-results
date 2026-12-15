import InternalLinearSpan
import InternalVectorBridge
import InternalBasisNonzero

/-! A nonzero scalar cannot move a vector into a span from outside it. -/

namespace OAI.PartitionConsistency.InternalNonzeroScaleSpan

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalWordFold InternalFields InternalFunctionVectorSpace InternalLinearBasis InternalLinearSpan
open InternalAntichains InternalZeroWordFold
open InternalVectorBridge
open InternalBasisNonzero

variable {M : Type*} (E : M → M → Prop)

set_option maxHeartbeats 800000 in
/-- If a nonzero multiple of a vector is in an internal span, the original
vector is in that span. The proof uses only the displayed internal field
and vector-space tables. -/
theorem spanned_of_nonzero_multiple (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval scalar pivot scaled : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (scalarIn : E scalar scalars) (scalarNonzero : scalar ≠ scalarZero)
    (pivotIn : E pivot vectors) (scale : StepValue E action scalar pivot scaled)
    (scaledSpan : Spanned E w scalars vectors generating zero alphabet eval scaled) :
    Spanned E w scalars vectors generating zero alphabet eval pivot := by
  obtain ⟨inverse, inverseIn, inverseRight⟩ := field.inverse scalar scalarIn scalarNonzero
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  obtain ⟨reverseProduct, ⟨reverseIn, reverseStep⟩, _⟩ :=
    existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap inverseIn scalarIn
  have reverseOne : reverseProduct = one :=
    field.mulComm inverse scalar reverseProduct one inverseIn scalarIn reverseStep inverseRight
  subst reverseProduct
  have scaledIn : E scaled vectors := by
    obtain ⟨_, _, _, fold⟩ := scaledSpan
    exact wordFold_result_mem E fold
  obtain ⟨back, ⟨_, backStep⟩, _⟩ :=
    existsUnique_action E model space ⟨inverse, inverseIn⟩ ⟨scaled, scaledIn⟩
  obtain ⟨unitValue, ⟨_, unitStep⟩, _⟩ :=
    existsUnique_action E model space ⟨one, field.scalarLaws.oneIn⟩ ⟨pivot, pivotIn⟩
  have backEqUnit := space.actionAssoc inverse scalar one pivot scaled back unitValue inverseIn scalarIn
    field.scalarLaws.oneIn pivotIn reverseStep scale backStep unitStep
  have backEqPivot : back = pivot := backEqUnit.trans (space.actionUnit pivot unitValue pivotIn unitStep)
  have spanBack := spanned_scale E model omegaSpec field space setup generatingSub inverseIn scaledSpan backStep
  exact backEqPivot ▸ spanBack

/-- If the pivot lies outside the span, any scalar multiple of it lying in
the span has zero scalar and zero vector value. -/
theorem multiple_in_span_of_outside (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval scalar pivot scaled : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (scalarIn : E scalar scalars) (pivotIn : E pivot vectors)
    (outside : ¬ Spanned E w scalars vectors generating zero alphabet eval pivot)
    (scale : StepValue E action scalar pivot scaled)
    (scaledSpan : Spanned E w scalars vectors generating zero alphabet eval scaled) :
    scalar = scalarZero ∧ scaled = zero := by
  classical
  have scalarZeroEq : scalar = scalarZero := by
    by_contra nonzero
    exact outside (spanned_of_nonzero_multiple E model omegaSpec field space setup generatingSub
      scalarIn nonzero pivotIn scale scaledSpan)
  exact ⟨scalarZeroEq, zeroScalar_action E model field space pivotIn (scalarZeroEq ▸ scale)⟩

end OAI.PartitionConsistency.InternalNonzeroScaleSpan
