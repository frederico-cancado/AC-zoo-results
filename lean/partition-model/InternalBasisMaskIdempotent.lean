import InternalBasisMaskCoordinates
import InternalCoefficientGraphInjective

/-! The transported basis-coordinate mask is idempotent. -/

namespace OAI.PartitionConsistency.InternalBasisMaskIdempotent

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalPointwiseOperations InternalCoefficientGraphInjective InternalBasisMaskCoordinates

variable {M : Type*} (E : M → M → Prop)

/-- Applying the same basis mask twice gives the same vector. -/
theorem basisMask_idempotent (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval selected finiteSpace coefficientMap projection vector first second : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ graph, E graph finiteSpace ↔ Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (projectionMap : Realize E ![projection, vectors, vectors] (mapsTo 0 1 2))
    (coordinateLaw : ∀ vector result original masked, EdgeSpec E projection vector result →
      EdgeSpec E coefficientMap vector original → EdgeSpec E coefficientMap result masked →
      ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
        ((E b selected ∧ EdgeSpec E original b a) ∨ (¬ E b selected ∧ a = scalarZero)))
    (vectorIn : E vector vectors) (firstEdge : EdgeSpec E projection vector first)
    (secondEdge : EdgeSpec E projection first second) : second = first := by
  classical
  have projectionInfo := (realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mp projectionMap
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have firstIn := projectionInfo.2 vector first vectorIn firstEdge
  have secondIn := projectionInfo.2 first second firstIn secondEdge
  obtain ⟨original, originalEdge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2 vector vectorIn
  obtain ⟨firstGraph, firstGraphEdge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2 first firstIn
  obtain ⟨secondGraph, secondGraphEdge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2 second secondIn
  have firstGraphIn := coeffInfo.2 first firstGraph firstIn firstGraphEdge
  have secondGraphIn := coeffInfo.2 second secondGraph secondIn secondGraphEdge
  have firstOn := ((realize_mapsTo E ![firstGraph, basis, scalars] 0 1 2).mp ((finiteSpec firstGraph).mp firstGraphIn).1).1
  have secondOn := ((realize_mapsTo E ![secondGraph, basis, scalars] 0 1 2).mp ((finiteSpec secondGraph).mp secondGraphIn).1).1
  have firstLaw := coordinateLaw vector first original firstGraph firstEdge originalEdge firstGraphEdge
  have secondLaw := coordinateLaw first second firstGraph secondGraph secondEdge firstGraphEdge secondGraphEdge
  have sameGraph : secondGraph = firstGraph := graph_eq_of_edges E model secondOn firstOn (by
    intro b a
    by_cases selectedB : E b selected
    · constructor
      · intro edge
        obtain ⟨_, h | ⟨notSelected, _⟩⟩ := (secondLaw b a).mp edge
        · exact h.2
        · exact (notSelected selectedB).elim
      · intro edge
        have bIn := edge_mem_domain E firstOn edge
        exact (secondLaw b a).mpr ⟨bIn, .inl ⟨selectedB, edge⟩⟩
    · have firstMeaning : EdgeSpec E firstGraph b a ↔ E b basis ∧ a = scalarZero := by
        rw [firstLaw b a]
        constructor
        · rintro ⟨hb, ⟨sel, _⟩ | ⟨_, eq⟩⟩
          · exact (selectedB sel).elim
          · exact ⟨hb, eq⟩
        · rintro ⟨hb, eq⟩
          exact ⟨hb, .inr ⟨selectedB, eq⟩⟩
      have secondMeaning : EdgeSpec E secondGraph b a ↔ E b basis ∧ a = scalarZero := by
        rw [secondLaw b a]
        constructor
        · rintro ⟨hb, ⟨sel, _⟩ | ⟨_, eq⟩⟩
          · exact (selectedB sel).elim
          · exact ⟨hb, eq⟩
        · rintro ⟨hb, eq⟩
          exact ⟨hb, .inr ⟨selectedB, eq⟩⟩
      exact secondMeaning.trans firstMeaning.symm)
  have firstSpec := ((coeffSpec first firstGraph).mp firstGraphEdge).2
  have secondSpec := ((coeffSpec second secondGraph).mp secondGraphEdge).2
  exact vectorCoefficientGraph_same_implies_equal E model omegaSpec field space setup basisSpec.1
    (sameGraph ▸ secondSpec) firstSpec

#print axioms basisMask_idempotent

end OAI.PartitionConsistency.InternalBasisMaskIdempotent
