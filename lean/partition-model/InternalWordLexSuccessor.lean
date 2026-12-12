import InternalFixedWordsWellorderable
import InternalWordOperations
import InternalOrdinalOrder

/-! The first-difference comparison under finite word append. -/

namespace OAI.PartitionConsistency.InternalWordLexSuccessor

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalWordOperations InternalWordInduction InternalOrdinalOrder

variable {M : Type*} (E : M → M → Prop)

def GraphLex (rel len f g : M) : Prop :=
  ∃ i x y, E i len ∧ EdgeSpec E f i x ∧ EdgeSpec E g i y ∧ EdgeSpec E rel x y ∧
    ∀ j, E j i → ∀ a b, EdgeSpec E f j a → EdgeSpec E g j b → a = b

def graphLex {n : ℕ} (rel len f g : Fin n) : Formula n :=
  let earlier : Formula 7 := .all ((Formula.mem 7 4).imp (.all (.all ((edge 2 7 8).imp
    ((edge 3 7 9).imp (Formula.equal 8 9))))))
  let body : Formula 7 := (Formula.mem 4 1).conj ((edge 2 4 5).conj
    ((edge 3 4 6).conj ((edge 0 5 6).conj earlier)))
  rename ![rel, len, f, g] (.ex (.ex (.ex body)) : Formula 4)

theorem realize_graphLex {n : ℕ} (env : Fin n → M) (rel len f g : Fin n) :
    Realize E env (graphLex rel len f g) ↔ GraphLex E (env rel) (env len) (env f) (env g) := by
  simp [graphLex, GraphLex, Realize, realize_edge, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

/-- Lexicographic comparison after append is comparison of the prefixes, or
comparison of the last letters when the prefixes coincide. -/
theorem graphLex_append (model : Models E ZF)
    {rel len next f g firstLetter secondLetter outF outG : M}
    (ordinal : Realize E ![len] (ordinal 0)) (successor : SuccessorSpec E next len)
    (fOn : Realize E ![f, len] (functionOn 0 1)) (gOn : Realize E ![g, len] (functionOn 0 1))
    (fEdges : ∀ i x, EdgeSpec E outF i x ↔ (E i len ∧ EdgeSpec E f i x) ∨ (i = len ∧ x = firstLetter))
    (gEdges : ∀ i x, EdgeSpec E outG i x ↔ (E i len ∧ EdgeSpec E g i x) ∨ (i = len ∧ x = secondLetter)) :
    GraphLex E rel next outF outG ↔ GraphLex E rel len f g ∨ (f = g ∧ EdgeSpec E rel firstLetter secondLetter) := by
  have neqLen (i : M) (hi : E i len) : i ≠ len := fun equal => mem_irrefl E model len (equal ▸ hi)
  have fOld (i x : M) (hi : E i len) : EdgeSpec E outF i x ↔ EdgeSpec E f i x := by
    rw [fEdges i x]
    simp [hi, neqLen i hi]
  have gOld (i x : M) (hi : E i len) : EdgeSpec E outG i x ↔ EdgeSpec E g i x := by
    rw [gEdges i x]
    simp [hi, neqLen i hi]
  have fLast (x : M) : EdgeSpec E outF len x ↔ x = firstLetter := by
    rw [fEdges len x]
    simp [mem_irrefl E model len]
  have gLast (x : M) : EdgeSpec E outG len x ↔ x = secondLetter := by
    rw [gEdges len x]
    simp [mem_irrefl E model len]
  constructor
  · rintro ⟨i, x, y, hi, fx, gy, less, earlier⟩
    rcases (successor i).mp hi with old | last
    · refine .inl ⟨i, x, y, old, (fOld i x old).mp fx, (gOld i y old).mp gy, less, ?_⟩
      intro j hj a b fa gb
      have jOld := ordinal_transitive E ordinal old hj
      exact earlier j hj a b ((fOld j a jOld).mpr fa) ((gOld j b jOld).mpr gb)
    · subst i
      have sameGraph : f = g := functionGraph_ext E model fOn gOn (by
        intro j a
        constructor
        · intro fa
          have hj := edge_mem_domain E fOn fa
          obtain ⟨b, gb, _⟩ := ((realize_functionOn E ![g, len] 0 1).mp gOn).2 j hj
          have eq := earlier j hj a b ((fOld j a hj).mpr fa) ((gOld j b hj).mpr gb)
          exact eq.symm ▸ gb
        · intro gb
          have hj := edge_mem_domain E gOn gb
          obtain ⟨a', fa, _⟩ := ((realize_functionOn E ![f, len] 0 1).mp fOn).2 j hj
          have eq := earlier j hj a' a ((fOld j a' hj).mpr fa) ((gOld j a hj).mpr gb)
          exact eq ▸ fa)
      have xEq := (fLast x).mp fx
      have yEq := (gLast y).mp gy
      exact .inr ⟨sameGraph, xEq ▸ yEq ▸ less⟩
  · intro h
    rcases h with ⟨i, x, y, hi, fx, gy, less, earlier⟩ | ⟨sameGraph, less⟩
    · refine ⟨i, x, y, (successor i).mpr (.inl hi), (fOld i x hi).mpr fx,
        (gOld i y hi).mpr gy, less, ?_⟩
      intro j hj a b fa gb
      have jOld := ordinal_transitive E ordinal hi hj
      exact earlier j hj a b ((fOld j a jOld).mp fa) ((gOld j b jOld).mp gb)
    · refine ⟨len, firstLetter, secondLetter, (successor len).mpr (.inr rfl),
        (fLast firstLetter).mpr rfl, (gLast secondLetter).mpr rfl, less, ?_⟩
      intro j hj a b fa gb
      have fa' := (fOld j a hj).mp fa
      have gb' := (gOld j b hj).mp gb
      have gAsF : EdgeSpec E f j b := sameGraph.symm ▸ gb'
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![f, len] 0 1).mp fOn).2 j hj
      exact (unique a fa').trans (unique b gAsF).symm

/-- First-difference comparison on two word codes of the same length. -/
def WordLex (rel left right : M) : Prop :=
  ∃ len f g, OrderedPairSpec E left len f ∧ OrderedPairSpec E right len g ∧ GraphLex E rel len f g

def wordLex {n : ℕ} (rel left right : Fin n) : Formula n :=
  rename ![rel, left, right] (.ex (.ex (.ex ((orderedPair 1 3 4).conj
    ((orderedPair 2 3 5).conj (graphLex 0 3 4 5))))) : Formula 3)

theorem realize_wordLex {n : ℕ} (env : Fin n → M) (rel left right : Fin n) :
    Realize E env (wordLex rel left right) ↔ WordLex E (env rel) (env left) (env right) := by
  simp [wordLex, WordLex, Realize, realize_orderedPair, realize_graphLex, Function.comp_def,
    Fin.snoc, Fin.castLT, Fin.castPred]

/-- Appending letters transforms the first-difference comparison into the
lexicographic product of the preceding word order and the letter order. -/
theorem wordLex_append (model : Models E ZF)
    {rel alphabet len next first second firstLetter secondLetter outFirst outSecond f g : M}
    (ordinal : Realize E ![len] (ordinal 0)) (successor : SuccessorSpec E next len)
    (firstPair : OrderedPairSpec E first len f) (secondPair : OrderedPairSpec E second len g)
    (firstMap : Realize E ![f, len, alphabet] (mapsTo 0 1 2))
    (secondMap : Realize E ![g, len, alphabet] (mapsTo 0 1 2))
    (firstAppend : Realize E ![first, firstLetter, outFirst] (wordAppend 0 1 2))
    (secondAppend : Realize E ![second, secondLetter, outSecond] (wordAppend 0 1 2)) :
    WordLex E rel outFirst outSecond ↔ WordLex E rel first second ∨
      (first = second ∧ EdgeSpec E rel firstLetter secondLetter) := by
  obtain ⟨n, oldF, k, outF, pairF, succF, outPairF, outOnF, edgesF⟩ :=
    (realize_wordAppend E ![first, firstLetter, outFirst] 0 1 2).mp firstAppend
  obtain ⟨m, oldG, l, outG, pairG, succG, outPairG, outOnG, edgesG⟩ :=
    (realize_wordAppend E ![second, secondLetter, outSecond] 0 1 2).mp secondAppend
  obtain ⟨sameN, sameF⟩ := orderedPair_injective E pairF firstPair
  obtain ⟨sameM, sameG⟩ := orderedPair_injective E pairG secondPair
  subst n
  subst oldF
  subst m
  subst oldG
  have sameK := successor_unique E model succF successor
  have sameL := successor_unique E model succG successor
  subst k
  subst l
  have prefixComparison : WordLex E rel first second ↔ GraphLex E rel len f g := by
    constructor
    · rintro ⟨i, u, v, pairU, pairV, compare⟩
      obtain ⟨sameI, sameU⟩ := orderedPair_injective E pairU firstPair
      subst i
      subst u
      have sameV := (orderedPair_injective E pairV secondPair).2
      subst v
      exact compare
    · intro compare
      exact ⟨len, f, g, firstPair, secondPair, compare⟩
  have outputComparison : WordLex E rel outFirst outSecond ↔ GraphLex E rel next outF outG := by
    constructor
    · rintro ⟨i, u, v, pairU, pairV, compare⟩
      obtain ⟨sameI, sameU⟩ := orderedPair_injective E pairU outPairF
      subst i
      subst u
      have sameV := (orderedPair_injective E pairV outPairG).2
      subst v
      exact compare
    · intro compare
      exact ⟨next, outF, outG, outPairF, outPairG, compare⟩
  have prefixesEqual : f = g ↔ first = second := by
    constructor
    · intro same
      subst g
      exact orderedPair_unique E model firstPair secondPair
    · intro same
      subst second
      exact (orderedPair_injective E firstPair secondPair).2
  rw [outputComparison, prefixComparison]
  rw [graphLex_append E model ordinal successor
    ((realize_mapsTo E ![f, len, alphabet] 0 1 2).mp firstMap).1
    ((realize_mapsTo E ![g, len, alphabet] 0 1 2).mp secondMap).1 edgesF edgesG]
  exact or_congr Iff.rfl (and_congr prefixesEqual Iff.rfl)

#print axioms realize_wordLex
#print axioms wordLex_append
#print axioms realize_graphLex
#print axioms graphLex_append

end OAI.PartitionConsistency.InternalWordLexSuccessor
