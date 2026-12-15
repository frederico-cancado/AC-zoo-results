import InternalFreeRankOne
import InternalFreeBlockKernels

/-! A marker coordinate homomorphism on an internally free group. -/

namespace OAI.PartitionConsistency.InternalFreeMarkerWeight

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalGroupTable InternalEvaluationHomomorphism InternalFreeUniversalProperty InternalBlockIndicators

variable {M : Type*} (E : M → M → Prop)

/-- An internal free group admits a homomorphism taking a designated marker
to the chosen target value and every other generator to the target identity. -/
theorem exists_markerWeightHom (model : Models E ZF)
    {generators source sourceOp sourceOne genMap marker target targetSquare targetOp targetOne weight : M}
    (markerIn : E marker generators)
    (genInj : Realize E ![genMap, generators, source] (injection 0 1 2))
    (universal : ∀ target' targetSquare' targetOp' targetOne' assignment,
      Realize E ![target', targetSquare', targetOp', targetOne'] (groupTable 0 1 2 3) →
      Realize E ![assignment, generators, target'] (mapsTo 0 1 2) →
      ∃! hom, GroupHomomorphism E source target' sourceOp targetOp' sourceOne targetOne' hom ∧
        ExtendsGeneratorMap E genMap assignment hom)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne) (weightIn : E weight target) :
    ∃ markerWord hom,
      EdgeSpec E genMap marker markerWord ∧
      GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom ∧
      EdgeSpec E hom markerWord weight ∧
      ∀ g word, E g generators → g ≠ marker → EdgeSpec E genMap g word → EdgeSpec E hom word targetOne := by
  obtain ⟨singleton, pair⟩ := unorderedPair_exists E model marker marker
  have single (x : M) : E x singleton ↔ x = marker := by simpa using pair x
  obtain ⟨assignment, assignmentMaps, indicator⟩ := exists_indicator E model targetGroup.1 weightIn
    (domain := generators) (selected := singleton)
  have targetFormula := (realize_groupTable E ![target, targetSquare, targetOp, targetOne] 0 1 2 3).mpr targetGroup
  obtain ⟨hom, ⟨homSpec, extension⟩, _⟩ := universal target targetSquare targetOp targetOne assignment
    targetFormula assignmentMaps
  have genMaps := ((realize_injection E ![genMap, generators, source] 0 1 2).mp genInj).1
  have genOn := ((realize_mapsTo E ![genMap, generators, source] 0 1 2).mp genMaps).1
  obtain ⟨markerWord, markerEdge, _⟩ := ((realize_functionOn E ![genMap, generators] 0 1).mp genOn).2
    marker markerIn
  have markerAssignment := (indicator.2 marker weight).mpr ⟨markerIn, .inl ⟨(single marker).mpr rfl, rfl⟩⟩
  refine ⟨markerWord, hom, markerEdge, homSpec, extension marker markerWord weight markerEdge markerAssignment, ?_⟩
  intro g word hg different genEdge
  have noMarker : ¬ E g singleton := fun h => different ((single g).mp h)
  have assigned := (indicator.2 g targetOne).mpr ⟨hg, .inr ⟨noMarker, rfl⟩⟩
  exact extension g word targetOne genEdge assigned

end OAI.PartitionConsistency.InternalFreeMarkerWeight
