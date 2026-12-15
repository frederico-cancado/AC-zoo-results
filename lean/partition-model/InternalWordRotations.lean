import InternalWordConcatenationRange
import InternalWordMonoid

/-! Internal cyclic word rotations as exchange of two concatenated factors. -/
namespace OAI.PartitionConsistency.InternalWordRotations

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordReduction
  InternalWordConcatenation InternalWordMonoid InternalWordConcatenationRange

variable {M : Type*} (E : M → M → Prop)

/-- A rotation exchanges two internal word factors. -/
def WordRotation (w alphabet words source result : M) : Prop :=
  ∃ left right, E left words ∧ E right words ∧
    WordConcatenation E w alphabet words left right source ∧
    WordConcatenation E w alphabet words right left result

def wordRotation : Formula 5 :=
  .ex (.ex ((Formula.mem 5 2).conj ((Formula.mem 6 2).conj
    ((wordConcatenation 0 1 2 5 6 3).conj (wordConcatenation 0 1 2 6 5 4)))))

theorem realize_wordRotation (w alphabet words source result : M) :
    Realize E (Fin.snoc ![w, alphabet, words, source] result) wordRotation ↔
      WordRotation E w alphabet words source result := by
  simp [wordRotation, WordRotation, Realize, realize_wordConcatenation]

/-- The rotation relation preserves exactly the letters occurring in a word. -/
theorem rotation_preserves_occurs (model : Models E ZF)
    {w alphabet words source result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (rotation : WordRotation E w alphabet words source result) (letter : M) :
    WordOccurs E result letter ↔ WordOccurs E source letter := by
  obtain ⟨left, right, _, _, sourceConcat, resultConcat⟩ := rotation
  rw [wordConcatenation_occurs E model omegaSpec resultConcat,
    wordConcatenation_occurs E model omegaSpec sourceConcat]
  exact or_comm

/-- The source word is one of its own rotations, using the empty factor. -/
theorem wordRotation_self (model : Models E ZF)
    {w alphabet words zero source : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (empty : EmptyWord E w alphabet zero) (sourceIn : E source words) :
    WordRotation E w alphabet words source source := by
  have zeroIn := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec zero).mpr
    (emptyWord_is_wordCode E empty)
  exact ⟨zero, source, zeroIn, sourceIn,
    wordConcatenation_empty_left E model omegaSpec wordsSpec empty sourceIn,
    wordConcatenation_empty_right E model omegaSpec wordsSpec sourceIn empty⟩

/-- Separation forms the entire internal set of rotations of a word. -/
theorem exists_rotationSet (model : Models E ZF)
    {w alphabet words zero source : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (empty : EmptyWord E w alphabet zero) (sourceIn : E source words) :
    ∃ rotations, E source rotations ∧ ∀ result, E result rotations ↔
      E result words ∧ WordRotation E w alphabet words source result := by
  obtain ⟨rotations, spec⟩ := (realize_separation E wordRotation).mp
    (model _ (IsZFAxiom.separation wordRotation)) ![w, alphabet, words, source] words
  have meaning (result : M) : E result rotations ↔ E result words ∧
      WordRotation E w alphabet words source result :=
    (spec result).trans (and_congr_right fun _ => realize_wordRotation E w alphabet words source result)
  exact ⟨rotations, (meaning source).mpr ⟨sourceIn, wordRotation_self E model omegaSpec wordsSpec empty sourceIn⟩, meaning⟩

end OAI.PartitionConsistency.InternalWordRotations
