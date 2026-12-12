import InternalFixedWordsLexOrder
import InternalWellOrderedStageFibers
import InternalWellOrderFromEmbedding

/-! Finite words over a well-orderable alphabet are well-orderable in ZF. -/

namespace OAI.PartitionConsistency.InternalFiniteWordsWellorderable

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalFixedLengthWords InternalFixedWordsLexOrder InternalWellOrderCodes
open InternalWellOrderedStageFibers InternalWellOrderFromEmbedding InternalEmbeddingOrdinals InternalOmegaBounds

set_option maxHeartbeats 150000

variable {M : Type*} (E : M → M → Prop)

/-- There is a single internal function assigning each finite word its length. -/
theorem exists_wordLengthGraph (model : Models E ZF)
    {w alphabet words : M} (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2)) :
    ∃ lengths, Realize E ![lengths, words, w] (mapsTo 0 1 2) ∧
      ∀ code len, EdgeSpec E lengths code len ↔ E code words ∧ ∃ graph, OrderedPairSpec E code len graph := by
  have meaning := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have lenMeaning (code len : M) :
      Realize E (Fin.snoc (Fin.snoc Fin.elim0 code) len) (wordHasLength 0 1) ↔
        ∃ graph, OrderedPairSpec E code len graph := by
    have env : Fin.snoc (Fin.snoc Fin.elim0 code) len = ![code, len] := by
      funext i; fin_cases i <;> rfl
    rw [env]
    exact realize_wordHasLength E ![code, len] 0 1
  have total (code : M) (codeIn : E code words) : ∃! len,
      Realize E (Fin.snoc (Fin.snoc Fin.elim0 code) len) (wordHasLength 0 1) := by
    obtain ⟨len, lenIn, graph, maps, pair⟩ := (realize_wordCode E ![w, alphabet, code] 0 1 2).mp ((meaning code).mp codeIn)
    refine ⟨len, (lenMeaning code len).mpr ⟨graph, pair⟩, ?_⟩
    intro other h
    obtain ⟨otherGraph, otherPair⟩ := (lenMeaning code other).mp h
    exact (orderedPair_injective E otherPair pair).1
  obtain ⟨lengths, on, raw⟩ := exists_functionGraph E model (wordHasLength 0 1) Fin.elim0 words total
  have edges (code len : M) : EdgeSpec E lengths code len ↔ E code words ∧ ∃ graph, OrderedPairSpec E code len graph :=
    (realize_edge E ![lengths, code, len] 0 1 2).symm.trans
      ((raw code len).trans (and_congr_right fun _ => lenMeaning code len))
  have maps : Realize E ![lengths, words, w] (mapsTo 0 1 2) := by
    apply (realize_mapsTo E ![lengths, words, w] 0 1 2).mpr
    refine ⟨on, ?_⟩
    intro code len codeIn edge
    obtain ⟨_, graph, pair⟩ := (edges code len).mp edge
    obtain ⟨n, nIn, other, maps, otherPair⟩ := (realize_wordCode E ![w, alphabet, code] 0 1 2).mp ((meaning code).mp codeIn)
    have same := (orderedPair_injective E otherPair pair).1
    exact same ▸ nIn
  exact ⟨lengths, maps, edges⟩

/-- In every model of ZF, the set of finite words over a well-orderable
alphabet is well-orderable. The construction is uniform in the model's omega. -/
theorem finiteWords_wellorderable (model : Models E ZF)
    {w alphabet words : M} (omegaSpec : Realize E ![w] (omega 0))
    (alphabetWO : Realize E ![alphabet] (wellorderable 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2)) :
    Realize E ![words] (wellorderable 0) := by
  obtain ⟨letterOrder, letterWO⟩ := exists_wellOrder_of_wellorderable E model alphabetWO
  obtain ⟨lex, lexEdges, sliceOrders⟩ := exists_uniformFixedWordsLexOrder E model omegaSpec letterWO wordsSpec
  obtain ⟨lengths, maps, lengthEdges⟩ := exists_wordLengthGraph E model wordsSpec
  have wordMeaning := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have fibers (len : M) (lenIn : E len w) : ∃ slice,
      (∀ code, E code slice ↔ E code words ∧ EdgeSpec E lengths code len) ∧ WellOrderCode E slice lex := by
    obtain ⟨slice, sliceSpec, sliceOrder⟩ := sliceOrders len lenIn
    refine ⟨slice, ?_, sliceOrder⟩
    intro code
    constructor
    · intro inSlice
      obtain ⟨graph, pair, graphMap⟩ := (sliceSpec code).mp inSlice
      have inWords := (wordMeaning code).mpr ((realize_wordCode E ![w, alphabet, code] 0 1 2).mpr
        ⟨len, lenIn, graph, graphMap, pair⟩)
      exact ⟨inWords, (lengthEdges code len).mpr ⟨inWords, graph, pair⟩⟩
    · rintro ⟨inWords, lengthEdge⟩
      obtain ⟨_, graph, pair⟩ := (lengthEdges code len).mp lengthEdge
      obtain ⟨n, nIn, other, otherMap, otherPair⟩ :=
        (realize_wordCode E ![w, alphabet, code] 0 1 2).mp ((wordMeaning code).mp inWords)
      obtain ⟨sameN, sameGraph⟩ := orderedPair_injective E otherPair pair
      subst n
      subst other
      exact (sliceSpec code).mpr ⟨graph, pair, otherMap⟩
  obtain ⟨order, orderSpec, _⟩ := exists_wellOrder_of_wellOrderedStageFibers E model
    (omega_is_ordinal E model omegaSpec) maps fibers
  obtain ⟨ordinal, embedding, presentation⟩ := exists_ordinalPresentation E model orderSpec
  exact (realize_wellorderable E ![words] 0).mpr ⟨ordinal, presentation.ordinal, embedding, presentation.injection⟩

#print axioms exists_wordLengthGraph
#print axioms finiteWords_wellorderable

end OAI.PartitionConsistency.InternalFiniteWordsWellorderable
