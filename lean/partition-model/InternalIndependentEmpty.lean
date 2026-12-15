import InternalIndependentSubsets
import InternalWordInduction

/-! The empty set is an internally independent family. -/

namespace OAI.PartitionConsistency.InternalIndependentEmpty

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalLinearBasis InternalIndependentSubsets
open InternalWordInduction InternalAntichains

variable {M : Type*} (E : M → M → Prop)

/-- Any internally empty set is independent. This uses the actual internal
finite-combination encoding, including in externally ill-founded models. -/
theorem empty_independent {w scalars vectors empty scalarZero vectorZero alphabet eval : M}
    (isEmpty : ∀ x, ¬ E x empty) :
    Independent E w scalars vectors empty scalarZero vectorZero alphabet eval := by
  refine ⟨fun x hx => (isEmpty x hx).elim, ?_⟩
  intro code coefficients combination _ i c edge
  obtain ⟨length, tags, word, _, coeffMap, tagInj, _, _, _⟩ := combination
  have coeffOn := ((realize_mapsTo E ![coefficients, length, scalars] 0 1 2).mp coeffMap).1
  have iIn := edge_mem_domain E coeffOn edge
  have tagMap := (realize_mapsTo E ![tags, length, empty] 0 1 2).mp
    ((realize_injection E ![tags, length, empty] 0 1 2).mp tagInj).1
  obtain ⟨vector, vectorEdge, _⟩ := ((realize_functionOn E ![tags, length] 0 1).mp tagMap.1).2 i iIn
  exact (isEmpty vector (tagMap.2 i vector iIn vectorEdge)).elim

/-- Every model of ZF contains an empty independent family for the displayed
linear-combination parameters. -/
theorem exists_empty_independent (model : Models E ZF)
    (w scalars vectors scalarZero vectorZero alphabet eval : M) :
    ∃ empty, (∀ x, ¬ E x empty) ∧
      Independent E w scalars vectors empty scalarZero vectorZero alphabet eval := by
  obtain ⟨empty, spec⟩ := model emptySet IsZFAxiom.emptySet
  have isEmpty := (realize_empty E _ 0).mp spec
  exact ⟨empty, isEmpty, empty_independent E isEmpty⟩

end OAI.PartitionConsistency.InternalIndependentEmpty
