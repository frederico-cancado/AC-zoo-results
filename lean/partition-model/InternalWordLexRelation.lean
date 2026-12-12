import InternalWordLexSuccessor
import InternalSetOperations

/-! An internal graph for first-difference comparison of word codes. -/

namespace OAI.PartitionConsistency.InternalWordLexRelation

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordLexSuccessor

variable {M : Type*} (E : M → M → Prop)

private def wordLexMember : Formula 2 :=
  .ex (.ex ((orderedPair 1 2 3).conj (wordLex 0 2 3)))

private theorem realize_wordLexMember (letterOrder pair : M) :
    Realize E (Fin.snoc ![letterOrder] pair) wordLexMember ↔
      ∃ left right, OrderedPairSpec E pair left right ∧ WordLex E letterOrder left right := by
  simp [wordLexMember, Realize, realize_orderedPair, realize_wordLex]

/-- Form one comparison graph for all word codes, independently of length. -/
theorem exists_wordLexRelation (model : Models E ZF) (letterOrder words : M) :
    ∃ rel, ∀ left right, E left words → E right words →
      (EdgeSpec E rel left right ↔ WordLex E letterOrder left right) := by
  obtain ⟨square, squareSpec⟩ := exists_cartesian E model words words
  obtain ⟨rel, spec⟩ := (realize_separation E wordLexMember).mp
    (model _ (IsZFAxiom.separation wordLexMember)) ![letterOrder] square
  have member (p : M) : E p rel ↔ E p square ∧
      ∃ left right, OrderedPairSpec E p left right ∧ WordLex E letterOrder left right :=
    (spec p).trans (and_congr_right fun _ => realize_wordLexMember E letterOrder p)
  refine ⟨rel, ?_⟩
  intro left right leftIn rightIn
  constructor
  · rintro ⟨p, hp, pair⟩
    obtain ⟨_, u, v, otherPair, compare⟩ := (member p).mp hp
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E otherPair pair
    exact compare
  · intro compare
    obtain ⟨p, pair⟩ := orderedPair_exists E model left right
    exact ⟨p, (member p).mpr ⟨((realize_cartesian E ![square, words, words] 0 1 2).mp squareSpec p).mpr
      ⟨left, right, leftIn, rightIn, pair⟩, left, right, pair, compare⟩, pair⟩

#print axioms exists_wordLexRelation

end OAI.PartitionConsistency.InternalWordLexRelation
