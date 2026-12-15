import InternalFiniteWordRangeLexMinimum

/-! An injective weight-tuple map turns its least tuple into a unique candidate. -/
namespace OAI.PartitionConsistency.InternalInjectiveWeightSelection

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalFiniteSets InternalFiniteRanges InternalFiniteLinearOrder InternalWordCodes
  InternalWordLexSuccessor InternalFiniteWordRangeLexMinimum

variable {M : Type*} (E : M → M → Prop)

/-- If candidate objects have distinct weight tuples, and those tuples form a
nonempty equal-length family using letters from one finite reference word,
the object with least tuple is uniquely determined. The injectivity and tuple
construction are hypotheses. -/
theorem injectiveWeights_have_unique_lexSelected (model : Models E ZF)
    {w carrier order len tuples reference candidates weights : M}
    (omegaSpec : Realize E ![w] (omega 0)) (lenIn : E len w)
    (linear : LinearOn E order carrier)
    (referenceCode : Realize E ![w, carrier, reference] (wordCode 0 1 2))
    (tupleSpec : ∀ code, E code tuples → ∃ graph, OrderedPairSpec E code len graph ∧
      Realize E ![graph, len, carrier] (mapsTo 0 1 2) ∧
      ∀ i x, E i len → EdgeSpec E graph i x →
        ∃ refLen refGraph j, OrderedPairSpec E reference refLen refGraph ∧ E j refLen ∧ EdgeSpec E refGraph j x)
    (tuplesInhabited : ∃ code, E code tuples)
    (injective : Realize E ![weights, candidates, tuples] (injection 0 1 2))
    (surjective : Realize E ![weights, candidates, tuples] (surjection 0 1 2)) :
    ∃! chosen, E chosen candidates ∧ ∃ tuple, EdgeSpec E weights chosen tuple ∧ E tuple tuples ∧
      ∀ other, E other tuples → other = tuple ∨ WordLex E order tuple other := by
  obtain ⟨least, leastSpec, uniqueLeast⟩ :=
    fixedWords_have_lexLeast_of_commonFiniteRange E model omegaSpec lenIn linear referenceCode tupleSpec tuplesInhabited
  have onto := (realize_surjection E ![weights, candidates, tuples] 0 1 2).mp surjective
  have inj := (realize_injection E ![weights, candidates, tuples] 0 1 2).mp injective
  obtain ⟨chosen, chosenIn, chosenEdge⟩ := onto.2 least leastSpec.1
  refine ⟨chosen, ⟨chosenIn, least, chosenEdge, leastSpec⟩, ?_⟩
  intro other otherSpec
  obtain ⟨otherIn, otherTuple, otherEdge, otherLeast⟩ := otherSpec
  have sameTuple := uniqueLeast otherTuple otherLeast
  subst otherTuple
  exact inj.2 other chosen least otherIn chosenIn otherEdge chosenEdge

end OAI.PartitionConsistency.InternalInjectiveWeightSelection
