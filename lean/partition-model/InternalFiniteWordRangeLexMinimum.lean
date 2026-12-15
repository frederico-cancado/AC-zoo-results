import InternalFiniteAlphabetLexMinimum

/-! Lexicographic selection when all candidate letters occur in one finite word. -/
namespace OAI.PartitionConsistency.InternalFiniteWordRangeLexMinimum

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalFiniteSets InternalFiniteRanges InternalFiniteLinearOrder InternalWordCodes
  InternalWordLexSuccessor InternalFiniteAlphabetLexMinimum

variable {M : Type*} (E : M → M → Prop)

/-- A nonempty internal family of equal-length words has a unique lexicographic
minimum if all its letters occur in one supplied internal finite reference word.
This does not require a well-order of the ambient alphabet. -/
theorem fixedWords_have_lexLeast_of_commonFiniteRange (model : Models E ZF)
    {w carrier order len family reference : M}
    (omegaSpec : Realize E ![w] (omega 0)) (lenIn : E len w)
    (linear : LinearOn E order carrier)
    (referenceCode : Realize E ![w, carrier, reference] (wordCode 0 1 2))
    (familySpec : ∀ code, E code family → ∃ graph, OrderedPairSpec E code len graph ∧
      Realize E ![graph, len, carrier] (mapsTo 0 1 2) ∧
      ∀ i x, E i len → EdgeSpec E graph i x →
        ∃ refLen refGraph j, OrderedPairSpec E reference refLen refGraph ∧ E j refLen ∧ EdgeSpec E refGraph j x)
    (inhabited : ∃ code, E code family) :
    ∃! best, E best family ∧ ∀ other, E other family → other = best ∨ WordLex E order best other := by
  obtain ⟨refLen, refLenIn, refGraph, refMaps, refPair⟩ :=
    (realize_wordCode E ![w, carrier, reference] 0 1 2).mp referenceCode
  have refInfo := (realize_mapsTo E ![refGraph, refLen, carrier] 0 1 2).mp refMaps
  obtain ⟨alphabet, alphabetSpec⟩ := exists_image E model refInfo.1 (fun _ h => h)
  have alphabetFinite := finite_subrange E model omegaSpec refLenIn refInfo.1 (fun x hx => (alphabetSpec x).mp hx)
  have alphabetSub (x : M) (hx : E x alphabet) : E x carrier := by
    obtain ⟨i, iIn, edge⟩ := (alphabetSpec x).mp hx
    exact refInfo.2 i x iIn edge
  apply finiteAlphabet_fixedWords_have_unique_lexLeast E model omegaSpec lenIn linear alphabetFinite alphabetSub ?_ inhabited
  intro code codeIn
  obtain ⟨graph, pair, maps, range⟩ := familySpec code codeIn
  have mapInfo := (realize_mapsTo E ![graph, len, carrier] 0 1 2).mp maps
  refine ⟨graph, pair, (realize_mapsTo E ![graph, len, alphabet] 0 1 2).mpr ⟨mapInfo.1, ?_⟩⟩
  intro i x iIn edge
  obtain ⟨otherLen, otherGraph, j, otherPair, jIn, refEdge⟩ := range i x iIn edge
  obtain ⟨sameLen, sameGraph⟩ := orderedPair_injective E otherPair refPair
  subst otherLen
  subst otherGraph
  exact (alphabetSpec x).mpr ⟨j, jIn, refEdge⟩

end OAI.PartitionConsistency.InternalFiniteWordRangeLexMinimum
