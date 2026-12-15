import InternalFirstBlockGenerator

/-! Conditional choice from words with supplied middle-marker positions. -/

namespace OAI.PartitionConsistency.InternalCenteredMarkerChoice

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalOrdinalOrder InternalOrdinalBounds InternalFirstBlockGenerator InternalFullChoiceGraphs

variable {M : Type*} (E : M → M → Prop)

private def centeredDecoder : Formula 6 :=
  .ex (.ex (.ex ((edge 0 4 6).conj ((edge 1 4 7).conj ((edge 2 4 8).conj
    ((Formula.mem 8 7).conj ((edge 6 8 3).conj (rename ![6, 4, 8, 5] firstBlockGenerator))))))))

private theorem realize_centeredDecoder (words lengths centers marker block generator : M) :
    Realize E (Fin.snoc (Fin.snoc ![words, lengths, centers, marker] block) generator) centeredDecoder ↔
      ∃ word length center, EdgeSpec E words block word ∧ EdgeSpec E lengths block length ∧
        EdgeSpec E centers block center ∧ E center length ∧ EdgeSpec E word center marker ∧
        Realize E (Fin.snoc (Fin.snoc ![word, block] center) generator) firstBlockGenerator := by
  simp [centeredDecoder, Realize, realize_rename, realize_edge, firstBlockGenerator, blockGeneratorAt,
    realize_orderedPair, Fin.snoc, Fin.castLT, Fin.castPred]

/-- Internal words, lengths and marker-center positions yield an internal
choice graph if every indicated prefix contains a generator of its block.
The theorem assumes those data and the prefix property; it does not prove a
conjugate normal form or identify the supplied centers as word midpoints. -/
theorem exists_choiceGraph_of_centeredWords (model : Models E ZF)
    {blocks words lengths centers marker : M}
    (wordsOn : Realize E ![words, blocks] (functionOn 0 1))
    (lengthsOn : Realize E ![lengths, blocks] (functionOn 0 1))
    (centersOn : Realize E ![centers, blocks] (functionOn 0 1))
    (decodable : ∀ block word length center, E block blocks → EdgeSpec E words block word →
      EdgeSpec E lengths block length → EdgeSpec E centers block center →
      Realize E ![word, length] (functionOn 0 1) ∧ Realize E ![length] (ordinal 0) ∧
      E center length ∧ EdgeSpec E word center marker ∧
      ∃ i, E i center ∧ ∃ generator letter sign,
        EdgeSpec E word i letter ∧ OrderedPairSpec E letter sign generator ∧ E generator block) :
    ∃ choice, Realize E ![choice, blocks] (choiceOn 0 1) ∧
      ∀ block generator, EdgeSpec E choice block generator ↔ E block blocks ∧
        Realize E (Fin.snoc (Fin.snoc ![words, lengths, centers, marker] block) generator) centeredDecoder := by
  have wordTotal := ((realize_functionOn E ![words, blocks] 0 1).mp wordsOn).2
  have lengthTotal := ((realize_functionOn E ![lengths, blocks] 0 1).mp lengthsOn).2
  have centerTotal := ((realize_functionOn E ![centers, blocks] 0 1).mp centersOn).2
  have total (block : M) (blockIn : E block blocks) : ∃! generator,
      Realize E (Fin.snoc (Fin.snoc ![words, lengths, centers, marker] block) generator) centeredDecoder := by
    obtain ⟨word, wordEdge, wordUnique⟩ := wordTotal block blockIn
    obtain ⟨length, lengthEdge, lengthUnique⟩ := lengthTotal block blockIn
    obtain ⟨center, centerEdge, centerUnique⟩ := centerTotal block blockIn
    obtain ⟨wordOn, lengthOrd, centerIn, markerEdge, hit⟩ :=
      decodable block word length center blockIn wordEdge lengthEdge centerEdge
    have centerOrd := ordinal_of_mem E model lengthOrd centerIn
    have centerSub (i : M) (hi : E i center) : E i length := ordinal_transitive E lengthOrd centerIn hi
    obtain ⟨generator, generatorSpec, unique⟩ :=
      existsUnique_firstBlockGenerator E model wordOn centerOrd centerSub hit
    refine ⟨generator, (realize_centeredDecoder E words lengths centers marker block generator).mpr
      ⟨word, length, center, wordEdge, lengthEdge, centerEdge, centerIn, markerEdge, generatorSpec⟩, ?_⟩
    intro other otherSpec
    obtain ⟨otherWord, otherLength, otherCenter, otherWordEdge, otherLengthEdge, otherCenterEdge, _, _, otherGenerator⟩ :=
      (realize_centeredDecoder E words lengths centers marker block other).mp otherSpec
    have sameWord := (wordUnique otherWord otherWordEdge).trans (wordUnique word wordEdge).symm
    have sameLength := (lengthUnique otherLength otherLengthEdge).trans (lengthUnique length lengthEdge).symm
    have sameCenter := (centerUnique otherCenter otherCenterEdge).trans (centerUnique center centerEdge).symm
    subst otherWord
    subst otherLength
    subst otherCenter
    exact unique other otherGenerator
  obtain ⟨choice, choiceGraphOn, edges⟩ :=
    exists_functionGraph E model centeredDecoder ![words, lengths, centers, marker] blocks total
  have spec (block generator : M) : EdgeSpec E choice block generator ↔ E block blocks ∧
      Realize E (Fin.snoc (Fin.snoc ![words, lengths, centers, marker] block) generator) centeredDecoder :=
    (realize_edge E ![choice, block, generator] 0 1 2).symm.trans (edges block generator)
  have choiceSpec : Realize E ![choice, blocks] (choiceOn 0 1) := by
    apply (realize_choiceOn_model E ![choice, blocks] 0 1).mpr
    refine ⟨choiceGraphOn, ?_⟩
    intro block blockIn
    obtain ⟨generator, edge, _⟩ := ((realize_functionOn E ![choice, blocks] 0 1).mp choiceGraphOn).2 block blockIn
    obtain ⟨word, _, center, _, _, _, _, _, first⟩ :=
      (realize_centeredDecoder E words lengths centers marker block generator).mp ((spec block generator).mp edge).2
    obtain ⟨_, _, ⟨_, _, _, _, inBlock⟩, _⟩ := (realize_firstBlockGenerator E word block center generator).mp first
    exact ⟨generator, edge, inBlock⟩
  exact ⟨choice, choiceSpec, spec⟩

end OAI.PartitionConsistency.InternalCenteredMarkerChoice
