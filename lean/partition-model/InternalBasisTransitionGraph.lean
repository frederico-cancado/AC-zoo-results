import InternalBasisSupportMap
import InternalPowerSets

/-! Finite basis-coordinate transitions induced by an internal operator. -/

namespace OAI.PartitionConsistency.InternalBasisTransitionGraph

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalSetOperations InternalPowerSets InternalBasisSupportMap

variable {M : Type*} (E : M → M → Prop)

/-- A map on a vector set induces an internal function taking a basis element
to the finite basis support of its image. -/
theorem exists_basisTransitionGraph (model : Models E ZF)
    {vectors basis scalarZero coefficientMap supports operator : M}
    (basisSub : ∀ b, E b basis → E b vectors)
    (operatorMap : Realize E ![operator, vectors, vectors] (mapsTo 0 1 2))
    (supportOn : Realize E ![supports, vectors] (functionOn 0 1))
    (supportEdges : ∀ vector support, EdgeSpec E supports vector support ↔ E vector vectors ∧ ∃ graph,
      EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph support)
    (supportFinite : ∀ vector support, EdgeSpec E supports vector support → Realize E ![support] finiteFormula) :
    ∃ transitions, Realize E ![transitions, basis] (functionOn 0 1) ∧
      (∀ b support, EdgeSpec E transitions b support ↔ E b basis ∧ ∃ vector,
        EdgeSpec E operator b vector ∧ EdgeSpec E supports vector support) ∧
      ∀ b support, EdgeSpec E transitions b support →
        Realize E ![support] finiteFormula ∧ ∀ c, E c support → E c basis := by
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model basis
  have supportMap : Realize E ![supports, vectors, power] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![supports, vectors, power] 0 1 2).mpr ⟨supportOn, ?_⟩
    intro vector support hv edge
    obtain ⟨_, graph, _, spec⟩ := (supportEdges vector support).mp edge
    exact (powerSpec support).mpr (fun b hb => ((spec b).mp hb).1)
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp operatorMap
  obtain ⟨restricted, restrictedOn, restriction⟩ := exists_graphRestriction E model opInfo.1 basisSub
  have restrictedMap : Realize E ![restricted, basis, vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![restricted, basis, vectors] 0 1 2).mpr
      ⟨restrictedOn, fun b vector hb edge => opInfo.2 b vector (basisSub b hb) ((restriction b vector).mp edge).2⟩
  obtain ⟨transitions, transitionMap, transitionEdges⟩ := exists_composition E model restrictedMap supportMap
  have edges (b support : M) : EdgeSpec E transitions b support ↔ E b basis ∧ ∃ vector,
      EdgeSpec E operator b vector ∧ EdgeSpec E supports vector support := by
    rw [transitionEdges b support]
    constructor
    · rintro ⟨hb, vector, edge, he⟩
      exact ⟨hb, vector, ((restriction b vector).mp edge).2, he⟩
    · rintro ⟨hb, vector, edge, he⟩
      exact ⟨hb, vector, (restriction b vector).mpr ⟨hb, edge⟩, he⟩
  refine ⟨transitions, ((realize_mapsTo E ![transitions, basis, power] 0 1 2).mp transitionMap).1, edges, ?_⟩
  intro b support edge
  obtain ⟨_, vector, _, supportEdge⟩ := (edges b support).mp edge
  obtain ⟨_, graph, _, spec⟩ := (supportEdges vector support).mp supportEdge
  exact ⟨supportFinite vector support supportEdge, fun c hc => ((spec c).mp hc).1⟩

#print axioms exists_basisTransitionGraph

end OAI.PartitionConsistency.InternalBasisTransitionGraph
