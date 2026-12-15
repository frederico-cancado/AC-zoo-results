import InternalPointwiseWordMapRange

/-! The internal family of pointwise weight tuples of all word rotations. -/
namespace OAI.PartitionConsistency.InternalRotationWeightTuples

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordReduction InternalWordConcatenationRange
  InternalWordRotations InternalPointwiseWordMap InternalPointwiseWordMapRange

variable {M : Type*} (E : M → M → Prop)

/-- Replacement constructs a family of tuples obtained by mapping the
letters of every rotation. Every tuple has the same set of occurring values
as the source tuple. The letter map is supplied. -/
theorem exists_rotationWeightTuples (model : Models E ZF)
    {w alphabet target values words targetWords zero source : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (targetWordsSpec : Realize E ![targetWords, w, target] (wordCodesSet 0 1 2))
    (valuesMap : Realize E ![values, alphabet, target] (mapsTo 0 1 2))
    (empty : EmptyWord E w alphabet zero) (sourceIn : E source words) :
    ∃ rotations map tuples sourceTuple,
      (∀ code, E code rotations ↔ E code words ∧ WordRotation E w alphabet words source code) ∧
      Realize E ![map, words, targetWords] (mapsTo 0 1 2) ∧
      (∀ code tuple, EdgeSpec E map code tuple ↔ E code words ∧ PointwiseWordMap E w alphabet target values code tuple) ∧
      (∀ tuple, E tuple tuples ↔ ∃ code, E code rotations ∧ EdgeSpec E map code tuple) ∧
      EdgeSpec E map source sourceTuple ∧ E sourceTuple tuples ∧
      ∀ tuple, E tuple tuples → ∀ value, WordOccurs E tuple value ↔ WordOccurs E sourceTuple value := by
  obtain ⟨rotations, sourceRot, rotationsSpec⟩ := exists_rotationSet E model omegaSpec wordsSpec empty sourceIn
  obtain ⟨map, mapSpec, mapEdges⟩ := exists_pointwiseWordMapGraph E model valuesMap wordsSpec targetWordsSpec
  have mapInfo := (realize_mapsTo E ![map, words, targetWords] 0 1 2).mp mapSpec
  obtain ⟨tuples, tupleSpec⟩ := exists_image E model mapInfo.1 (fun code codeIn => ((rotationsSpec code).mp codeIn).1)
  obtain ⟨sourceTuple, sourceEdge, _⟩ := ((realize_functionOn E ![map, words] 0 1).mp mapInfo.1).2 source sourceIn
  have sourceTupleIn := (tupleSpec sourceTuple).mpr ⟨source, sourceRot, sourceEdge⟩
  refine ⟨rotations, map, tuples, sourceTuple, rotationsSpec, mapSpec, mapEdges, tupleSpec, sourceEdge, sourceTupleIn, ?_⟩
  intro tuple tupleIn value
  obtain ⟨code, codeIn, codeEdge⟩ := (tupleSpec tuple).mp tupleIn
  exact mappedRotation_preserves_occurs E model omegaSpec ((rotationsSpec code).mp codeIn).2
    ((mapEdges source sourceTuple).mp sourceEdge).2 ((mapEdges code tuple).mp codeEdge).2 value

end OAI.PartitionConsistency.InternalRotationWeightTuples
