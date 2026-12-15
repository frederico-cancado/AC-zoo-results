import InternalRotationWeightTuples
import InternalInjectiveWeightSelection

/-! Conditional least-weight selection among actual internal rotations. -/
namespace OAI.PartitionConsistency.InternalRotationWeightSelection

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalFiniteSets InternalFiniteLinearOrder InternalWordCodes InternalWordOperations InternalWordReduction
  InternalWordConcatenationRange InternalWordRotations InternalPointwiseWordMap InternalRotationWeightTuples
  InternalWordLexSuccessor InternalInjectiveWeightSelection

variable {M : Type*} (E : M → M → Prop)

/-- If rotations have equal length and their mapped weight tuples uniquely
identify them, the least weight tuple selects a unique rotation. Both facts
are explicit hypotheses; they are not established by this theorem. -/
theorem unique_rotation_of_injectiveWeights (model : Models E ZF)
    {w alphabet target order values words targetWords zero source len sourceGraph : M}
    (omegaSpec : Realize E ![w] (omega 0)) (lenIn : E len w)
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (targetWordsSpec : Realize E ![targetWords, w, target] (wordCodesSet 0 1 2))
    (valuesMap : Realize E ![values, alphabet, target] (mapsTo 0 1 2))
    (empty : EmptyWord E w alphabet zero) (linear : LinearOn E order target)
    (sourceMap : Realize E ![sourceGraph, len, alphabet] (mapsTo 0 1 2))
    (sourcePair : OrderedPairSpec E source len sourceGraph)
    (sameLength : ∀ code, E code words → WordRotation E w alphabet words source code →
      ∃ graph, OrderedPairSpec E code len graph ∧ Realize E ![graph, len, alphabet] (mapsTo 0 1 2))
    (weightInjective : ∀ left right tuple, E left words → E right words →
      WordRotation E w alphabet words source left → WordRotation E w alphabet words source right →
      PointwiseWordMap E w alphabet target values left tuple → PointwiseWordMap E w alphabet target values right tuple →
      left = right) :
    ∃ rotations map tuples sourceTuple restricted : M,
      (∀ code, E code rotations ↔ E code words ∧ WordRotation E w alphabet words source code) ∧
      (∀ tuple, E tuple tuples ↔ ∃ code, E code rotations ∧ EdgeSpec E map code tuple) ∧
      (∀ code tuple, EdgeSpec E restricted code tuple ↔ E code rotations ∧ EdgeSpec E map code tuple) ∧
      E sourceTuple tuples ∧
      ∃! selected, E selected rotations ∧ ∃ tuple, EdgeSpec E restricted selected tuple ∧ E tuple tuples ∧
        ∀ other, E other tuples → other = tuple ∨ WordLex E order tuple other := by
  have sourceCode : Realize E ![w, alphabet, source] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, source] 0 1 2).mpr ⟨len, lenIn, sourceGraph, sourceMap, sourcePair⟩
  have sourceIn := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec source).mpr sourceCode
  obtain ⟨rotations, map, tuples, sourceTuple, rotationsSpec, mapSpec, mapEdges, tuplesSpec,
    sourceEdge, sourceTupleIn, rangeSpec⟩ :=
    exists_rotationWeightTuples E model omegaSpec wordsSpec targetWordsSpec valuesMap empty sourceIn
  have mapInfo := (realize_mapsTo E ![map, words, targetWords] 0 1 2).mp mapSpec
  have rotationsSub (code : M) (codeIn : E code rotations) : E code words := ((rotationsSpec code).mp codeIn).1
  obtain ⟨restricted, restrictedOn, restrictedEdges⟩ := exists_graphRestriction E model mapInfo.1 rotationsSub
  have restrictedMap : Realize E ![restricted, rotations, tuples] (mapsTo 0 1 2) := by
    apply (realize_mapsTo E ![restricted, rotations, tuples] 0 1 2).mpr
    refine ⟨restrictedOn, ?_⟩
    intro code tuple codeIn edge
    exact (tuplesSpec tuple).mpr ⟨code, codeIn, ((restrictedEdges code tuple).mp edge).2⟩
  have restrictedInj : Realize E ![restricted, rotations, tuples] (injection 0 1 2) := by
    apply (realize_injection E ![restricted, rotations, tuples] 0 1 2).mpr
    refine ⟨restrictedMap, ?_⟩
    intro left right tuple leftIn rightIn leftEdge rightEdge
    have leftData := (rotationsSpec left).mp leftIn
    have rightData := (rotationsSpec right).mp rightIn
    exact weightInjective left right tuple leftData.1 rightData.1 leftData.2 rightData.2
      ((mapEdges left tuple).mp ((restrictedEdges left tuple).mp leftEdge).2).2
      ((mapEdges right tuple).mp ((restrictedEdges right tuple).mp rightEdge).2).2
  have restrictedSurj : Realize E ![restricted, rotations, tuples] (surjection 0 1 2) := by
    apply (realize_surjection E ![restricted, rotations, tuples] 0 1 2).mpr
    refine ⟨restrictedMap, ?_⟩
    intro tuple tupleIn
    obtain ⟨code, codeIn, edge⟩ := (tuplesSpec tuple).mp tupleIn
    exact ⟨code, codeIn, (restrictedEdges code tuple).mpr ⟨codeIn, edge⟩⟩
  have tupleWords (tuple : M) (tupleIn : E tuple tuples) : E tuple targetWords := by
    obtain ⟨code, codeIn, edge⟩ := (tuplesSpec tuple).mp tupleIn
    exact mapInfo.2 code tuple (rotationsSub code codeIn) edge
  have targetCodes := (realize_wordCodesSet E ![targetWords, w, target] 0 1 2).mp targetWordsSpec
  have referenceCode := (targetCodes sourceTuple).mp (tupleWords sourceTuple sourceTupleIn)
  have tupleConditions (tuple : M) (tupleIn : E tuple tuples) : ∃ graph,
      OrderedPairSpec E tuple len graph ∧ Realize E ![graph, len, target] (mapsTo 0 1 2) ∧
      ∀ i value, E i len → EdgeSpec E graph i value →
        ∃ refLen refGraph j, OrderedPairSpec E sourceTuple refLen refGraph ∧ E j refLen ∧ EdgeSpec E refGraph j value := by
    obtain ⟨code, codeIn, edge⟩ := (tuplesSpec tuple).mp tupleIn
    have codeData := (rotationsSpec code).mp codeIn
    obtain ⟨codeGraph, codePair, _⟩ := sameLength code codeData.1 codeData.2
    obtain ⟨n, sourceWord, tupleWord, _, mappedPair, tuplePair, _, tupleMap, _⟩ := ((mapEdges code tuple).mp edge).2
    have sameLen := (orderedPair_injective E mappedPair codePair).1
    subst n
    refine ⟨tupleWord, tuplePair, tupleMap, ?_⟩
    intro i value iIn valueEdge
    have occurs : WordOccurs E tuple value := ⟨len, tupleWord, i, tuplePair, iIn, valueEdge⟩
    exact (rangeSpec tuple tupleIn value).mp occurs
  obtain ⟨selected, selectedSpec, unique⟩ := injectiveWeights_have_unique_lexSelected E model
    omegaSpec lenIn linear referenceCode tupleConditions ⟨sourceTuple, sourceTupleIn⟩ restrictedInj restrictedSurj
  exact ⟨rotations, map, tuples, sourceTuple, restricted, rotationsSpec, tuplesSpec, restrictedEdges, sourceTupleIn,
    selected, selectedSpec, unique⟩

end OAI.PartitionConsistency.InternalRotationWeightSelection
