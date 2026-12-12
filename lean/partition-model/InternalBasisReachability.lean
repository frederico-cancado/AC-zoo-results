import InternalBasisTransitionFamily
import InternalPointReachabilitySystem

/-! Finite-word reachability in a basis under a family of operators. -/

namespace OAI.PartitionConsistency.InternalBasisReachability

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalBasisTransitionFamily InternalPointReachabilitySystem

variable {M : Type*} (E : M → M → Prop)

/-- An internal basis and an internal family of self-maps determine finite
basis transitions and the complete point-based finite-word reachability system. -/
theorem exists_basisReachability (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (operatorMap : ∀ i op, EdgeSpec E family i op → Realize E ![op, vectors, vectors] (mapsTo 0 1 2)) :
    ∃ coefficientMap supports pairSpace transitions,
      Realize E ![coefficientMap, vectors] (functionOn 0 1) ∧
      Realize E ![supports, vectors] (functionOn 0 1) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
      (∀ vector support, EdgeSpec E supports vector support ↔ E vector vectors ∧ ∃ graph,
        EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph support) ∧
      Realize E ![pairSpace, indices, basis] (cartesian 0 1 2) ∧
      Realize E ![transitions, pairSpace] (functionOn 0 1) ∧
      (∀ pair support, EdgeSpec E transitions pair support ↔ E pair pairSpace ∧ ∃ i b op vector,
        OrderedPairSpec E pair i b ∧ EdgeSpec E family i op ∧ EdgeSpec E op b vector ∧ EdgeSpec E supports vector support) ∧
      (∀ pair support, EdgeSpec E transitions pair support →
        Realize E ![support] finiteFormula ∧ ∀ c, E c support → E c basis) ∧
      Nonempty (PointReachabilitySystem E w indices basis transitions) := by
  obtain ⟨coefficientMap, supports, pairSpace, transitions, coeffOn, supportOn, coeffEdges, supportEdges,
    cart, transitionOn, transitionEdges, transitionFinite⟩ :=
      exists_basisTransitions E model omegaSpec field space setup basisSpec familyOn operatorMap
  have reach := exists_pointReachabilitySystem E model omegaSpec cart transitionOn transitionFinite
  exact ⟨coefficientMap, supports, pairSpace, transitions, coeffOn, supportOn, coeffEdges, supportEdges,
    cart, transitionOn, transitionEdges, transitionFinite, reach⟩

#print axioms exists_basisReachability

end OAI.PartitionConsistency.InternalBasisReachability
