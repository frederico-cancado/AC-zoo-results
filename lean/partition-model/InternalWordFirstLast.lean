import InternalWordGenerators
import InternalOmegaInduction

/-! First and last letters of internal finite word codes. -/

namespace OAI.PartitionConsistency.InternalWordFirstLast

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordInduction InternalWordReduction InternalWordGenerators
  InternalOmegaInduction

variable {M : Type*} (E : M → M → Prop)

/-- A letter is first when it occurs at the internally empty ordinal. -/
def firstLetter (zeroIndex code letter : M) : Prop :=
  ∃ length graph, OrderedPairSpec E code length graph ∧ E zeroIndex length ∧ EdgeSpec E graph zeroIndex letter

def firstLetterFormula : Formula 3 :=
  .ex (.ex ((orderedPair 1 3 4).conj ((Formula.mem 0 3).conj (edge 4 0 2))))

theorem realize_firstLetterFormula (zeroIndex code letter : M) :
    Realize E (Fin.snoc (Fin.snoc ![zeroIndex] code) letter) firstLetterFormula ↔
      firstLetter E zeroIndex code letter := by
  simp [firstLetterFormula, firstLetter, Realize, realize_orderedPair, realize_edge]

/-- An existing first letter survives an append. -/
theorem firstLetter_append_preserves {zeroIndex before letter after first : M}
    (append : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (firstBefore : firstLetter E zeroIndex before first) : firstLetter E zeroIndex after first := by
  obtain ⟨length, graph, pair, zeroIn, firstEdge⟩ := firstBefore
  obtain ⟨length', graph', next, nextGraph, pair', successor, nextPair, _, edges⟩ :=
    (realize_wordAppend E ![before, letter, after] 0 1 2).mp append
  obtain ⟨sameLength, sameGraph⟩ := orderedPair_injective E pair' pair
  subst length'
  subst graph'
  exact ⟨next, nextGraph, nextPair, (successor zeroIndex).mpr (.inl zeroIn),
    (edges zeroIndex first).mpr (.inl ⟨zeroIn, firstEdge⟩)⟩

/-- The first letter of a singleton made by appending to an empty word. -/
theorem firstLetter_append_empty (model : Models E ZF) {w alphabet before zeroIndex letter after : M}
    (emptyIndex : EmptySpec E zeroIndex) (emptyWord : EmptyWord E w alphabet before)
    (append : Realize E ![before, letter, after] (wordAppend 0 1 2)) : firstLetter E zeroIndex after letter := by
  obtain ⟨length, _, _, lengthEmpty, pair, _⟩ := emptyWord
  obtain ⟨length', _, next, nextGraph, pair', successor, nextPair, _, edges⟩ :=
    (realize_wordAppend E ![before, letter, after] 0 1 2).mp append
  have sameLength := (orderedPair_injective E pair' pair).1
  subst length'
  have sameZero : length = zeroIndex := model_extensionality E model
    (fun x => ⟨fun h => (lengthEmpty x h).elim, fun h => (emptyIndex x h).elim⟩)
  subst length
  exact ⟨next, nextGraph, nextPair, (successor zeroIndex).mpr (.inr rfl),
    (edges zeroIndex letter).mpr (.inr ⟨rfl, rfl⟩)⟩

/-- An internal finite word is empty or is obtained by appending a last letter. -/
theorem word_empty_or_lastAppend (model : Models E ZF) {w alphabet words code : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2)) (codeIn : E code words) :
    EmptyWord E w alphabet code ∨ ∃ before letter, E before words ∧ E letter alphabet ∧
      Realize E ![before, letter, code] (wordAppend 0 1 2) := by
  obtain ⟨length, lengthIn, graph, maps, pair⟩ := (realize_wordCode E ![w, alphabet, code] 0 1 2).mp
    (((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec code).mp codeIn)
  rcases omega_zero_or_successor E model omegaSpec lengthIn with lengthEmpty | ⟨prior, priorIn, successor⟩
  · exact .inl ⟨length, graph, lengthIn, lengthEmpty, pair, maps⟩
  · obtain ⟨before, beforeGraph, letter, beforePair, beforeMap, letterIn, append⟩ :=
      decompose_successor_word E model successor pair maps
    have beforeCode := (realize_wordCode E ![w, alphabet, before] 0 1 2).mpr
      ⟨prior, priorIn, beforeGraph, beforeMap, beforePair⟩
    exact .inr ⟨before, letter, ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec before).mpr beforeCode,
      letterIn, append⟩

end OAI.PartitionConsistency.InternalWordFirstLast
