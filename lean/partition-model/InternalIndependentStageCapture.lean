import InternalIndependentFiniteCapture
import InternalIndependentEmpty
import InternalFiniteLinearOrder

/-! Finite capture for a monotone internally indexed family. -/

namespace OAI.PartitionConsistency.InternalIndependentStageCapture

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalLinearBasis InternalIndependentSubsets InternalIndependentEmpty
open InternalIndependentFiniteCapture InternalFiniteRanges InternalFiniteLinearOrder
open InternalAntichains

variable {M : Type*} (E : M → M → Prop)

/-- A monotone collection of independent stages is independent when an
internal owner graph assigns each family member to one of its stages. The
linear order is oriented so that its least element among a finite set of
indices represents a stage containing all the other stages. -/
theorem independent_of_owned_monotone_stages (model : Models E ZF)
    {w scalars vectors family scalarZero vectorZero alphabet eval indices relation stages owners : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (familySub : ∀ x, E x family → E x vectors)
    (order : LinearOn E relation indices)
    (stageGraph : Realize E ![stages, indices] (functionOn 0 1))
    (ownerMap : Realize E ![owners, family, indices] (mapsTo 0 1 2))
    (stageIndependent : ∀ index stage, E index indices → EdgeSpec E stages index stage →
      Independent E w scalars vectors stage scalarZero vectorZero alphabet eval)
    (ownerContains : ∀ x index stage, E x family → EdgeSpec E owners x index →
      EdgeSpec E stages index stage → E x stage)
    (monotone : ∀ first second firstStage secondStage,
      E first indices → E second indices → EdgeSpec E relation first second →
      EdgeSpec E stages first firstStage → EdgeSpec E stages second secondStage →
      ∀ x, E x secondStage → E x firstStage) :
    Independent E w scalars vectors family scalarZero vectorZero alphabet eval := by
  apply independent_of_finite_capture E familySub
  intro length tags lengthIn tagInj
  classical
  by_cases inhabited : ∃ i, E i length
  · have tagMap := ((realize_injection E ![tags, length, family] 0 1 2).mp tagInj).1
    obtain ⟨locations, locationMap, locationEdges⟩ := exists_composition E model tagMap ownerMap
    obtain ⟨first, firstRange, minimum⟩ := finite_range_has_least E model omegaSpec lengthIn order locationMap inhabited
    obtain ⟨i, hi, edgeFirst⟩ := firstRange
    have locationInfo := (realize_mapsTo E ![locations, length, indices] 0 1 2).mp locationMap
    have firstIn : E first indices := locationInfo.2 i first hi edgeFirst
    have stageValues := ((realize_functionOn E ![stages, indices] 0 1).mp stageGraph).2
    obtain ⟨firstStage, firstEdge, _⟩ := stageValues first firstIn
    refine ⟨firstStage, stageIndependent first firstStage firstIn firstEdge, ?_⟩
    intro j x hj tagEdge
    have tagsInfo := (realize_mapsTo E ![tags, length, family] 0 1 2).mp tagMap
    have xIn : E x family := tagsInfo.2 j x hj tagEdge
    have ownersInfo := (realize_mapsTo E ![owners, family, indices] 0 1 2).mp ownerMap
    obtain ⟨index, ownerEdge, _⟩ := ((realize_functionOn E ![owners, family] 0 1).mp ownersInfo.1).2 x xIn
    have indexIn := ownersInfo.2 x index xIn ownerEdge
    have locEdge := (locationEdges j index).mpr ⟨hj, x, tagEdge, ownerEdge⟩
    obtain ⟨stage, stageEdge, _⟩ := stageValues index indexIn
    have xStage := ownerContains x index stage xIn ownerEdge stageEdge
    rcases minimum index ⟨j, hj, locEdge⟩ with same | before
    · subst index
      obtain ⟨_, _, unique⟩ := stageValues first firstIn
      have equal := (unique stage stageEdge).trans (unique firstStage firstEdge).symm
      exact equal ▸ xStage
    · exact monotone first index firstStage stage firstIn indexIn before firstEdge stageEdge x xStage
  · obtain ⟨empty, _, independent⟩ := exists_empty_independent E model w scalars vectors scalarZero vectorZero alphabet eval
    exact ⟨empty, independent, fun i _ hi _ => (inhabited ⟨i, hi⟩).elim⟩

end OAI.PartitionConsistency.InternalIndependentStageCapture
