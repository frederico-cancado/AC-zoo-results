import InternalWordInduction
import InternalWordOperations
import InternalWordCodes

/-! Slices of finite words by their internally finite lengths. -/

namespace OAI.PartitionConsistency.InternalFixedLengthWords

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalWordCodes InternalWordOperations InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

def wordHasLength {n : ℕ} (code len : Fin n) : Formula n :=
  rename ![code, len] (.ex (orderedPair 0 1 2) : Formula 2)

theorem realize_wordHasLength {n : ℕ} (env : Fin n → M) (code len : Fin n) :
    Realize E env (wordHasLength code len) ↔ ∃ graph, OrderedPairSpec E (env code) (env len) graph := by
  simp [wordHasLength, Realize, realize_orderedPair, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

/-- Separation forms the set of words of a given length. -/
theorem exists_fixedLengthWords (model : Models E ZF) {w alphabet words len : M}
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (lenIn : E len w) :
    ∃ slice, ∀ code, E code slice ↔ ∃ graph,
      OrderedPairSpec E code len graph ∧ Realize E ![graph, len, alphabet] (mapsTo 0 1 2) := by
  obtain ⟨slice, spec⟩ := (realize_separation E (wordHasLength 1 0)).mp
    (model _ (IsZFAxiom.separation (wordHasLength 1 0))) ![len] words
  have wordMeaning := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  refine ⟨slice, fun code => ?_⟩
  have member : E code slice ↔ E code words ∧ ∃ graph, OrderedPairSpec E code len graph :=
    (spec code).trans (and_congr_right fun _ => realize_wordHasLength E (Fin.snoc ![len] code) 1 0)
  rw [member]
  constructor
  · rintro ⟨inWords, graph, pair⟩
    obtain ⟨n, _, other, maps, pair'⟩ := (realize_wordCode E ![w, alphabet, code] 0 1 2).mp ((wordMeaning code).mp inWords)
    obtain ⟨sameLen, sameGraph⟩ := orderedPair_injective E pair' pair
    subst n
    subst other
    exact ⟨graph, pair, maps⟩
  · rintro ⟨graph, pair, maps⟩
    exact ⟨(wordMeaning code).mpr ((realize_wordCode E ![w, alphabet, code] 0 1 2).mpr
      ⟨len, lenIn, graph, maps, pair⟩), graph, pair⟩

/-- Appending to words of the same length is injective in both the pre
and final letter. -/
theorem wordAppend_injective_at_length (model : Models E ZF)
    {alphabet len first second letter otherLetter output graphFirst graphSecond : M}
    (firstPair : OrderedPairSpec E first len graphFirst)
    (secondPair : OrderedPairSpec E second len graphSecond)
    (firstMap : Realize E ![graphFirst, len, alphabet] (mapsTo 0 1 2))
    (secondMap : Realize E ![graphSecond, len, alphabet] (mapsTo 0 1 2))
    (firstAppend : Realize E ![first, letter, output] (wordAppend 0 1 2))
    (secondAppend : Realize E ![second, otherLetter, output] (wordAppend 0 1 2)) :
    first = second ∧ letter = otherLetter := by
  obtain ⟨n, f, next, outGraph, oldPair, nextSpec, outPair, outOn, edges⟩ :=
    (realize_wordAppend E ![first, letter, output] 0 1 2).mp firstAppend
  obtain ⟨m, g, next', outGraph', oldPair', nextSpec', outPair', outOn', edges'⟩ :=
    (realize_wordAppend E ![second, otherLetter, output] 0 1 2).mp secondAppend
  obtain ⟨eqN, eqF⟩ := orderedPair_injective E oldPair firstPair
  obtain ⟨eqM, eqG⟩ := orderedPair_injective E oldPair' secondPair
  subst n
  subst f
  subst m
  subst g
  have eqNext := successor_unique E model nextSpec' nextSpec
  subst next'
  have eqOut := (orderedPair_injective E outPair' outPair).2
  subst outGraph'
  have oldEdges (i x : M) (hi : E i len) : EdgeSpec E graphFirst i x ↔ EdgeSpec E graphSecond i x := by
    have neq : i ≠ len := fun same => mem_irrefl E model len (same ▸ hi)
    have comp := (edges i x).symm.trans (edges' i x)
    simpa [hi, neq] using comp
  have firstOn := ((realize_mapsTo E ![graphFirst, len, alphabet] 0 1 2).mp firstMap).1
  have secondOn := ((realize_mapsTo E ![graphSecond, len, alphabet] 0 1 2).mp secondMap).1
  have sameGraph : graphFirst = graphSecond := functionGraph_ext E model firstOn secondOn (by
    intro i x
    by_cases hi : E i len
    · exact oldEdges i x hi
    · constructor <;> intro edge
      · exact (hi (edge_mem_domain E firstOn edge)).elim
      · exact (hi (edge_mem_domain E secondOn edge)).elim)
  have letterEdge : EdgeSpec E outGraph len letter := (edges len letter).mpr (.inr ⟨rfl, rfl⟩)
  have letterEq : letter = otherLetter := by
    rcases (edges' len letter).mp letterEdge with ⟨bad, _⟩ | ⟨_, same⟩
    · exact (mem_irrefl E model len bad).elim
    · exact same
  exact ⟨orderedPair_unique E model (sameGraph ▸ firstPair) secondPair, letterEq⟩

private def appendPairValue : Formula 2 :=
  .ex (.ex ((orderedPair 0 2 3).conj (wordAppend 2 3 1)))

private theorem realize_appendPairValue (pair output : M) :
    Realize E (Fin.snoc (Fin.snoc Fin.elim0 pair) output) appendPairValue ↔
      ∃ pre letter, OrderedPairSpec E pair pre letter ∧ Realize E ![pre, letter, output] (wordAppend 0 1 2) := by
  simp [appendPairValue, Realize, realize_orderedPair, realize_wordAppend, Fin.snoc, Fin.castLT, Fin.castPred]

/-- Appending a final letter is a bijection from a fixed-length word slice
times the alphabet to the successor-length word slice. -/
theorem exists_appendSliceBijection (model : Models E ZF)
    {w alphabet len next oldSlice nextSlice product : M}
    (omegaSpec : Realize E ![w] (omega 0)) (lenIn : E len w)
    (successor : SuccessorSpec E next len)
    (oldSpec : ∀ code, E code oldSlice ↔ ∃ graph,
      OrderedPairSpec E code len graph ∧ Realize E ![graph, len, alphabet] (mapsTo 0 1 2))
    (nextSpec : ∀ code, E code nextSlice ↔ ∃ graph,
      OrderedPairSpec E code next graph ∧ Realize E ![graph, next, alphabet] (mapsTo 0 1 2))
    (productSpec : Realize E ![product, oldSlice, alphabet] (cartesian 0 1 2)) :
    ∃ appendGraph, Realize E ![appendGraph, product, nextSlice] (injection 0 1 2) ∧
      Realize E ![appendGraph, product, nextSlice] (surjection 0 1 2) ∧
      ∀ pair output, EdgeSpec E appendGraph pair output ↔ E pair product ∧ ∃ pre letter,
        OrderedPairSpec E pair pre letter ∧ Realize E ![pre, letter, output] (wordAppend 0 1 2) := by
  have cart := (realize_cartesian E ![product, oldSlice, alphabet] 0 1 2).mp productSpec
  have preWord (pre : M) (h : E pre oldSlice) : Realize E ![w, alphabet, pre] (wordCode 0 1 2) := by
    obtain ⟨graph, pair, maps⟩ := (oldSpec pre).mp h
    exact (realize_wordCode E ![w, alphabet, pre] 0 1 2).mpr ⟨len, lenIn, graph, maps, pair⟩
  have total (pair : M) (pairIn : E pair product) : ∃! output,
      Realize E (Fin.snoc (Fin.snoc Fin.elim0 pair) output) appendPairValue := by
    obtain ⟨pre, letter, preIn, letterIn, pairSpec⟩ := (cart pair).mp pairIn
    obtain ⟨output, appended, unique⟩ := existsUnique_wordAppend E model omegaSpec (preWord pre preIn) letterIn
    refine ⟨output, (realize_appendPairValue E pair output).mpr ⟨pre, letter, pairSpec, appended⟩, ?_⟩
    intro other h
    obtain ⟨pre', letter', pairSpec', appended'⟩ := (realize_appendPairValue E pair other).mp h
    obtain ⟨samePrefix, sameLetter⟩ := orderedPair_injective E pairSpec' pairSpec
    subst pre'
    subst letter'
    exact unique other appended'
  obtain ⟨appendGraph, on, raw⟩ := exists_functionGraph E model appendPairValue Fin.elim0 product total
  have edges (pair output : M) : EdgeSpec E appendGraph pair output ↔ E pair product ∧ ∃ pre letter,
      OrderedPairSpec E pair pre letter ∧ Realize E ![pre, letter, output] (wordAppend 0 1 2) :=
    (realize_edge E ![appendGraph, pair, output] 0 1 2).symm.trans
      ((raw pair output).trans (and_congr_right fun _ => realize_appendPairValue E pair output))
  have maps : Realize E ![appendGraph, product, nextSlice] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![appendGraph, product, nextSlice] 0 1 2).mpr ⟨on, ?_⟩
    intro pair output pairIn edge
    obtain ⟨_, pre, letter, pairSpec, appended⟩ := (edges pair output).mp edge
    obtain ⟨pre', letter', preIn, letterIn, pairSpec'⟩ := (cart pair).mp pairIn
    obtain ⟨samePrefix, sameLetter⟩ := orderedPair_injective E pairSpec' pairSpec
    subst pre'
    subst letter'
    obtain ⟨n, f, k, g, out, oldPair, hn, oldMap, nextK, hk, outPair, outMap, _, edgeSpec⟩ :=
      append_wordCode E model omegaSpec (preWord pre preIn) letterIn
    obtain ⟨_, _, unique⟩ := existsUnique_wordAppend E model omegaSpec (preWord pre preIn) letterIn
    have outAppend : Realize E ![pre, letter, out] (wordAppend 0 1 2) :=
      (realize_wordAppend E ![pre, letter, out] 0 1 2).mpr
        ⟨n, f, k, g, oldPair, nextK, outPair,
          ((realize_mapsTo E ![g, k, alphabet] 0 1 2).mp outMap).1, edgeSpec⟩
    have sameOut := (unique output appended).trans (unique out outAppend).symm
    subst output
    obtain ⟨preGraph, prePair, _⟩ := (oldSpec pre).mp preIn
    obtain ⟨sameN, _⟩ := orderedPair_injective E oldPair prePair
    subst n
    have sameK := successor_unique E model nextK successor
    subst k
    exact (nextSpec out).mpr ⟨g, outPair, outMap⟩
  have injective : Realize E ![appendGraph, product, nextSlice] (injection 0 1 2) := by
    apply (realize_injection E ![appendGraph, product, nextSlice] 0 1 2).mpr
    refine ⟨maps, ?_⟩
    intro pair other output pairIn otherIn edge otherEdge
    obtain ⟨_, pre, letter, pairSpec, appended⟩ := (edges pair output).mp edge
    obtain ⟨_, pre', letter', pairSpec', appended'⟩ := (edges other output).mp otherEdge
    obtain ⟨u, v, hu, hv, pairShape⟩ := (cart pair).mp pairIn
    obtain ⟨eqU, eqV⟩ := orderedPair_injective E pairShape pairSpec
    subst u
    subst v
    obtain ⟨u', v', hu', hv', otherShape⟩ := (cart other).mp otherIn
    obtain ⟨eqU', eqV'⟩ := orderedPair_injective E otherShape pairSpec'
    subst u'
    subst v'
    obtain ⟨graph, graphPair, graphMap⟩ := (oldSpec pre).mp hu
    obtain ⟨graph', graphPair', graphMap'⟩ := (oldSpec pre').mp hu'
    obtain ⟨samePrefix, sameLetter⟩ := wordAppend_injective_at_length E model
      graphPair graphPair' graphMap graphMap' appended appended'
    subst pre'
    subst letter'
    exact orderedPair_unique E model pairSpec pairSpec'
  have surjective : Realize E ![appendGraph, product, nextSlice] (surjection 0 1 2) := by
    apply (realize_surjection E ![appendGraph, product, nextSlice] 0 1 2).mpr
    refine ⟨maps, ?_⟩
    intro output outputIn
    obtain ⟨graph, graphPair, graphMap⟩ := (nextSpec output).mp outputIn
    obtain ⟨pre, preGraph, letter, prePair, preMap, letterIn, appended⟩ :=
      decompose_successor_word E model successor graphPair graphMap
    have preIn := (oldSpec pre).mpr ⟨preGraph, prePair, preMap⟩
    obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model pre letter
    have pairIn := (cart pair).mpr ⟨pre, letter, preIn, letterIn, pairSpec⟩
    exact ⟨pair, pairIn, (edges pair output).mpr ⟨pairIn, pre, letter, pairSpec, appended⟩⟩
  exact ⟨appendGraph, injective, surjective, edges⟩

#print axioms exists_appendSliceBijection
#print axioms exists_fixedLengthWords
#print axioms wordAppend_injective_at_length

end OAI.PartitionConsistency.InternalFixedLengthWords
