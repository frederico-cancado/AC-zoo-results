import InternalFiniteLinearSortedSupports
import InternalFixedWordsLexOrder

/-! Least finite-length weight tuples over a finite part of a linear order. -/
namespace OAI.PartitionConsistency.InternalFiniteAlphabetLexMinimum

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalFiniteSets InternalFiniteRanges InternalFiniteLinearOrder InternalFiniteLinearSortedSupports
  InternalWordCodes InternalWordOperations InternalWordLexSuccessor InternalFixedWordsLexOrder
  InternalWellOrderCodes

variable {M : Type*} (E : M → M → Prop)

/-- For a finite subset of a linearly ordered carrier, every nonempty
internal family of equal-length words over that subset has a unique
lexicographically least member. The surrounding carrier need not be
well-ordered. -/
theorem finiteAlphabet_fixedWords_have_unique_lexLeast (model : Models E ZF)
    {w carrier order alphabet len family : M}
    (omegaSpec : Realize E ![w] (omega 0)) (lenIn : E len w)
    (linear : LinearOn E order carrier) (finite : Realize E ![alphabet] finiteFormula)
    (alphabetSub : ∀ a, E a alphabet → E a carrier)
    (familySpec : ∀ code, E code family → ∃ graph, OrderedPairSpec E code len graph ∧
      Realize E ![graph, len, alphabet] (mapsTo 0 1 2))
    (inhabited : ∃ code, E code family) :
    ∃! best, E best family ∧ ∀ other, E other family → other = best ∨ WordLex E order best other := by
  have alphabetWO := finite_linear_restriction_wellOrder E model linear finite alphabetSub
  obtain ⟨words, wordsMeaning⟩ := exists_wordCodes E model w alphabet
  have wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2) :=
    (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mpr wordsMeaning
  obtain ⟨lex, lexSpec, slices⟩ := exists_uniformFixedWordsLexOrder E model omegaSpec alphabetWO wordsSpec
  obtain ⟨slice, sliceSpec, sliceOrder⟩ := slices len lenIn
  have familySub (code : M) (codeIn : E code family) : E code slice :=
    (sliceSpec code).mpr (familySpec code codeIn)
  have wordIn (code : M) (codeIn : E code family) : E code words := by
    obtain ⟨graph, pair, maps⟩ := familySpec code codeIn
    exact wordsMeaning code |>.mpr ((realize_wordCode E ![w, alphabet, code] 0 1 2).mpr
      ⟨len, lenIn, graph, maps, pair⟩)
  obtain ⟨best, bestIn, minimal⟩ := sliceOrder.minimum family familySub inhabited
  have bestLeast : E best family ∧ ∀ other, E other family → other = best ∨ WordLex E order best other := by
    refine ⟨bestIn, ?_⟩
    intro other otherIn
    rcases sliceOrder.total other best (familySub other otherIn) (familySub best bestIn) with eq | before | after
    · exact .inl eq
    · exact (minimal other otherIn before).elim
    · exact .inr ((lexSpec best other (wordIn best bestIn) (wordIn other otherIn)).mp after)
  refine ⟨best, bestLeast, ?_⟩
  intro other otherLeast
  rcases otherLeast.2 best bestIn with eq | before
  · exact eq.symm
  · have lexEdge := (lexSpec other best (wordIn other otherLeast.1) (wordIn best bestIn)).mpr before
    exact (minimal other otherLeast.1 lexEdge).elim

end OAI.PartitionConsistency.InternalFiniteAlphabetLexMinimum
