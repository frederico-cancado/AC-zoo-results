import InternalBasisMaskAdditivity
import InternalBasisMaskScaling
import InternalBasisMaskIdempotent
import InternalProjectionLinearity

/-! Linear projections determined by subsets of an internal basis. -/

namespace OAI.PartitionConsistency.InternalBasisLinearProjection

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalProjectionLinearity InternalBasisMaskCoordinates InternalBasisMaskIdempotent
open InternalBasisMaskAdditivity InternalBasisMaskScaling

variable {M : Type*} (E : M → M → Prop)

/-- Any internal subset of an internal basis determines an idempotent linear
projection with the expected coordinate action. -/
theorem exists_basisLinearProjection (model : Models E ZF)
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
      LinearMapSpec E scalars vectors add action projection ∧
      (∀ vector result original masked, EdgeSpec E projection vector result →
        EdgeSpec E coefficientMap vector original → EdgeSpec E coefficientMap result masked →
        ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
          ((E b selected ∧ EdgeSpec E original b a) ∨ (¬ E b selected ∧ a = scalarZero))) ∧
      ∀ vector first second, E vector vectors → EdgeSpec E projection vector first →
        EdgeSpec E projection first second → second = first := by
  obtain ⟨finiteSpace, coefficientMap, projection, finiteSpec, inj, coeffSpec, projectionMap, coordinateLaw⟩ :=
    exists_basisMaskWithCoordinates E model omegaSpec field space setup basisSpec (selected := selected)
  have coeffMap := ((realize_injection E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp inj).1
  have linear : LinearMapSpec E scalars vectors add action projection := by
    refine ⟨projectionMap, ?_, ?_⟩
    · intro x y z px py pz sum hx hy vectorSum ex ey ez projectedSum
      exact basisMask_preserves_add E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
        projectionMap coordinateLaw hx hy vectorSum ex ey ez projectedSum
    · intro scalar x z px pz scaled hs hx scale ex ez projectedScale
      exact basisMask_preserves_scalar E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
        projectionMap coordinateLaw hs hx scale ex ez projectedScale
  refine ⟨finiteSpace, coefficientMap, projection, finiteSpec, inj, coeffSpec, linear, coordinateLaw, ?_⟩
  intro vector first second hv firstEdge secondEdge
  exact basisMask_idempotent E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
    projectionMap coordinateLaw hv firstEdge secondEdge

#print axioms exists_basisLinearProjection

end OAI.PartitionConsistency.InternalBasisLinearProjection
