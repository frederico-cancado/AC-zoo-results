import InternalFirstBlockGenerator

/-! Conditional choice from internally supplied decodable signed-word codes. -/

namespace OAI.PartitionConsistency.InternalDecodeChoiceFromCodes

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalOrdinalBounds InternalOmegaBounds InternalFirstBlockGenerator InternalFullChoiceGraphs

variable {M : Type*} (E : M → M → Prop)

private def codeWord : Formula 3 :=
  .ex (.ex ((edge 0 1 3).conj (orderedPair 3 4 2)))

private theorem realize_codeWord (codes block word : M) :
    Realize E (Fin.snoc (Fin.snoc ![codes] block) word) codeWord ↔
      ∃ code length, EdgeSpec E codes block code ∧ OrderedPairSpec E code length word := by
  simp [codeWord, Realize, realize_edge, realize_orderedPair]

private def codeLength : Formula 3 :=
  .ex (.ex ((edge 0 1 3).conj (orderedPair 3 2 4)))

private theorem realize_codeLength (codes block length : M) :
    Realize E (Fin.snoc (Fin.snoc ![codes] block) length) codeLength ↔
      ∃ code word, EdgeSpec E codes block code ∧ OrderedPairSpec E code length word := by
  simp [codeLength, Realize, realize_edge, realize_orderedPair]

/-- If one internal code per block is supplied and its first-marker prefix
contains a block letter, ZF constructs a choice function on the blocks. The
assumption supplies the code graph and the prefix property. -/
theorem exists_choiceGraph_of_decodableCodes (model : Models E ZF)
    {w alphabet blocks codes marker : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (codesOn : Realize E ![codes, blocks] (functionOn 0 1))
    (codeSpec : ∀ block code, E block blocks → EdgeSpec E codes block code →
      Realize E ![w, alphabet, code] (wordCode 0 1 2))
    (prefixHit : ∀ block code length word, E block blocks → EdgeSpec E codes block code →
      OrderedPairSpec E code length word → ∃ markerIndex,
        Realize E (Fin.snoc (Fin.snoc ![word, length] marker) markerIndex) firstLetterPosition ∧
        ∃ i, E i markerIndex ∧ ∃ generator letter sign,
          EdgeSpec E word i letter ∧ OrderedPairSpec E letter sign generator ∧ E generator block) :
    ∃ choice, Realize E ![choice, blocks] (choiceOn 0 1) := by
  have codesTotal := ((realize_functionOn E ![codes, blocks] 0 1).mp codesOn).2
  have wordTotal (block : M) (blockIn : E block blocks) : ∃! word,
      Realize E (Fin.snoc (Fin.snoc ![codes] block) word) codeWord := by
    obtain ⟨code, codeEdge, codeUnique⟩ := codesTotal block blockIn
    obtain ⟨length, _, word, _, pair⟩ := (realize_wordCode E ![w, alphabet, code] 0 1 2).mp
      (codeSpec block code blockIn codeEdge)
    refine ⟨word, (realize_codeWord E codes block word).mpr ⟨code, length, codeEdge, pair⟩, ?_⟩
    intro other otherSpec
    obtain ⟨otherCode, otherLength, otherEdge, otherPair⟩ := (realize_codeWord E codes block other).mp otherSpec
    have same := (codeUnique otherCode otherEdge).trans (codeUnique code codeEdge).symm
    subst otherCode
    exact (orderedPair_injective E otherPair pair).2
  have lengthTotal (block : M) (blockIn : E block blocks) : ∃! length,
      Realize E (Fin.snoc (Fin.snoc ![codes] block) length) codeLength := by
    obtain ⟨code, codeEdge, codeUnique⟩ := codesTotal block blockIn
    obtain ⟨length, _, word, _, pair⟩ := (realize_wordCode E ![w, alphabet, code] 0 1 2).mp
      (codeSpec block code blockIn codeEdge)
    refine ⟨length, (realize_codeLength E codes block length).mpr ⟨code, word, codeEdge, pair⟩, ?_⟩
    intro other otherSpec
    obtain ⟨otherCode, otherWord, otherEdge, otherPair⟩ := (realize_codeLength E codes block other).mp otherSpec
    have same := (codeUnique otherCode otherEdge).trans (codeUnique code codeEdge).symm
    subst otherCode
    exact (orderedPair_injective E otherPair pair).1
  obtain ⟨words, wordsOn, wordEdges⟩ := exists_functionGraph E model codeWord ![codes] blocks wordTotal
  obtain ⟨lengths, lengthsOn, lengthEdges⟩ := exists_functionGraph E model codeLength ![codes] blocks lengthTotal
  have wordsSpec (block word : M) : EdgeSpec E words block word ↔ E block blocks ∧
      ∃ code length, EdgeSpec E codes block code ∧ OrderedPairSpec E code length word :=
    (realize_edge E ![words, block, word] 0 1 2).symm.trans
      ((wordEdges block word).trans (and_congr_right fun _ => realize_codeWord E codes block word))
  have lengthsSpec (block length : M) : EdgeSpec E lengths block length ↔ E block blocks ∧
      ∃ code word, EdgeSpec E codes block code ∧ OrderedPairSpec E code length word :=
    (realize_edge E ![lengths, block, length] 0 1 2).symm.trans
      ((lengthEdges block length).trans (and_congr_right fun _ => realize_codeLength E codes block length))
  obtain ⟨choice, choiceSpec, _⟩ := exists_choiceGraph_of_decodableWords E model wordsOn lengthsOn (by
    intro block word length blockIn wordEdge lengthEdge
    obtain ⟨_, code, originalLength, codeEdge, wordPair⟩ := (wordsSpec block word).mp wordEdge
    obtain ⟨_, otherCode, otherWord, otherEdge, lengthPair⟩ := (lengthsSpec block length).mp lengthEdge
    obtain ⟨_, _, unique⟩ := codesTotal block blockIn
    have sameCode := (unique otherCode otherEdge).trans (unique code codeEdge).symm
    subst otherCode
    obtain ⟨sameLength, _⟩ := orderedPair_injective E lengthPair wordPair
    subst originalLength
    obtain ⟨actualLength, actualIn, actualWord, actualMap, actualPair⟩ :=
      (realize_wordCode E ![w, alphabet, code] 0 1 2).mp (codeSpec block code blockIn codeEdge)
    obtain ⟨sameLength, sameWord⟩ := orderedPair_injective E actualPair wordPair
    subst actualLength
    subst actualWord
    exact ⟨((realize_mapsTo E ![word, length, alphabet] 0 1 2).mp actualMap).1,
      ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) actualIn,
      prefixHit block code length word blockIn codeEdge wordPair⟩)
  exact ⟨choice, choiceSpec⟩

end OAI.PartitionConsistency.InternalDecodeChoiceFromCodes
