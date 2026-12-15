import InternalSignedWordSupport
import InternalOrdinalOrder
import InternalOmegaBounds
import InternalFullChoiceGraphs

/-! Definable first block generator in an internal finite word prefix. -/

namespace OAI.PartitionConsistency.InternalFirstBlockGenerator

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalSignedWordSupport InternalOrdinalOrder InternalOrdinalBounds InternalOmegaBounds InternalFullChoiceGraphs

variable {M : Type*} (E : M → M → Prop)

/-- The generator underlying the signed letter at a position belongs to a block. -/
def blockGeneratorAt : Formula 4 :=
  .ex (.ex ((edge 0 2 4).conj ((orderedPair 4 5 3).conj (Formula.mem 3 1))))

theorem realize_blockGeneratorAt (word block index generator : M) :
    Realize E (Fin.snoc (Fin.snoc ![word, block] index) generator) blockGeneratorAt ↔
      ∃ letter sign, EdgeSpec E word index letter ∧ OrderedPairSpec E letter sign generator ∧ E generator block := by
  simp [blockGeneratorAt, Realize, realize_edge, realize_orderedPair]

private def blockPosition : Formula 4 :=
  (Formula.mem 3 2).conj (.ex (rename ![0, 1, 3, 4] blockGeneratorAt))

private theorem realize_blockPosition (word block bound index : M) :
    Realize E (Fin.snoc ![word, block, bound] index) blockPosition ↔
      E index bound ∧ ∃ generator, ∃ letter sign,
        EdgeSpec E word index letter ∧ OrderedPairSpec E letter sign generator ∧ E generator block := by
  simp [blockPosition, Realize, realize_rename, blockGeneratorAt,
    realize_edge, realize_orderedPair, Fin.snoc, Fin.castLT, Fin.castPred]

/-- The first generator from a block before a prescribed internal ordinal. -/
def firstBlockGenerator : Formula 4 :=
  .ex ((Formula.mem 4 2).conj ((rename ![0, 1, 4, 3] blockGeneratorAt).conj
    (.all ((Formula.mem 5 4).imp ((.ex (rename ![0, 1, 5, 6] blockGeneratorAt) : Formula 6).neg)))))

theorem realize_firstBlockGenerator (word block bound generator : M) :
    Realize E (Fin.snoc (Fin.snoc ![word, block] bound) generator) firstBlockGenerator ↔
      ∃ index, E index bound ∧
        (∃ letter sign, EdgeSpec E word index letter ∧ OrderedPairSpec E letter sign generator ∧ E generator block) ∧
        ∀ earlier, E earlier index → ¬ ∃ candidate letter sign,
          EdgeSpec E word earlier letter ∧ OrderedPairSpec E letter sign candidate ∧ E candidate block := by
  simp [firstBlockGenerator, blockGeneratorAt, Realize, realize_rename, realize_edge, realize_orderedPair,
    Fin.snoc, Fin.castLT, Fin.castPred]

/-- Whenever a prefix contains a block generator, its first one is uniquely
specified by a first-order formula. This uses the model's ordinal order and
does not choose from the block. -/
theorem existsUnique_firstBlockGenerator (model : Models E ZF)
    {length word bound block : M}
    (wordOn : Realize E ![word, length] (functionOn 0 1))
    (boundOrd : Realize E ![bound] (ordinal 0))
    (prefixSub : ∀ i, E i bound → E i length)
    (hit : ∃ index, E index bound ∧ ∃ generator letter sign,
      EdgeSpec E word index letter ∧ OrderedPairSpec E letter sign generator ∧ E generator block) :
    ∃! generator, Realize E (Fin.snoc (Fin.snoc ![word, block] bound) generator) firstBlockGenerator := by
  obtain ⟨i, hi, gen, letter, sign, edge, pair, genBlock⟩ := hit
  have iOrd := ordinal_of_mem E model boundOrd hi
  have witness : ∃ a, Realize E ![a] (ordinal 0) ∧
      Realize E (Fin.snoc ![word, block, bound] a) blockPosition :=
    ⟨i, iOrd, (realize_blockPosition E word block bound i).mpr ⟨hi, gen, letter, sign, edge, pair, genBlock⟩⟩
  obtain ⟨least, ⟨leastOrd, leastProp, minimal⟩, _⟩ :=
    existsUnique_leastOrdinal E model blockPosition ![word, block, bound] witness
  obtain ⟨leastIn, selected, selectedLetter, selectedSign, selectedEdge, selectedPair, selectedBlock⟩ :=
    (realize_blockPosition E word block bound least).mp leastProp
  have noneBefore (j : M) (hj : E j least) : ¬ ∃ candidate letter sign,
      EdgeSpec E word j letter ∧ OrderedPairSpec E letter sign candidate ∧ E candidate block := by
    rintro ⟨candidate, letter, sign, edge, pair, blockIn⟩
    have jBound := ordinal_transitive E boundOrd leastIn hj
    have jOrd := ordinal_of_mem E model boundOrd jBound
    exact minimal j jOrd ((realize_blockPosition E word block bound j).mpr
      ⟨jBound, candidate, letter, sign, edge, pair, blockIn⟩) hj
  refine ⟨selected, (realize_firstBlockGenerator E word block bound selected).mpr
    ⟨least, leastIn, ⟨selectedLetter, selectedSign, selectedEdge, selectedPair, selectedBlock⟩, noneBefore⟩, ?_⟩
  intro other otherSpec
  obtain ⟨j, jBound, ⟨otherLetter, otherSign, otherEdge, otherPair, otherBlock⟩, noEarlier⟩ :=
    (realize_firstBlockGenerator E word block bound other).mp otherSpec
  have jOrd := ordinal_of_mem E model boundOrd jBound
  have jProp := (realize_blockPosition E word block bound j).mpr
    ⟨jBound, other, otherLetter, otherSign, otherEdge, otherPair, otherBlock⟩
  have sameIndex : j = least := by
    rcases ordinal_trichotomy E model jOrd leastOrd with eq | earlier | later
    · exact eq
    · exact (minimal j jOrd jProp earlier).elim
    · exact (noEarlier least later ⟨selected, selectedLetter, selectedSign, selectedEdge, selectedPair, selectedBlock⟩).elim
  subst j
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![word, length] 0 1).mp wordOn).2 least (prefixSub least leastIn)
  have sameLetter := (unique otherLetter otherEdge).trans (unique selectedLetter selectedEdge).symm
  subst otherLetter
  exact (orderedPair_injective E otherPair selectedPair).2

/-- A position is the first occurrence of a fixed letter in a bounded word. -/
def firstLetterPosition : Formula 4 :=
  (Formula.mem 3 1).conj ((edge 0 3 2).conj
    (.all ((Formula.mem 4 3).imp ((edge 0 4 2).neg))))

theorem realize_firstLetterPosition (word bound letter index : M) :
    Realize E (Fin.snoc (Fin.snoc ![word, bound] letter) index) firstLetterPosition ↔
      E index bound ∧ EdgeSpec E word index letter ∧
        ∀ earlier, E earlier index → ¬ EdgeSpec E word earlier letter := by
  simp [firstLetterPosition, Realize, realize_edge, Fin.snoc, Fin.castLT, Fin.castPred]

private def letterPosition : Formula 4 := (Formula.mem 3 1).conj (edge 0 3 2)

private theorem realize_letterPosition (word bound letter index : M) :
    Realize E (Fin.snoc ![word, bound, letter] index) letterPosition ↔
      E index bound ∧ EdgeSpec E word index letter := by
  simp [letterPosition, Realize, realize_edge]

/-- A letter occurring in an ordinal-indexed word has a unique first position. -/
theorem existsUnique_firstLetterPosition (model : Models E ZF)
    {word bound letter : M} (boundOrd : Realize E ![bound] (ordinal 0))
    (hit : ∃ i, E i bound ∧ EdgeSpec E word i letter) :
    ∃! i, Realize E (Fin.snoc (Fin.snoc ![word, bound] letter) i) firstLetterPosition := by
  obtain ⟨i, hi, edge⟩ := hit
  have witness : ∃ a, Realize E ![a] (ordinal 0) ∧
      Realize E (Fin.snoc ![word, bound, letter] a) letterPosition :=
    ⟨i, ordinal_of_mem E model boundOrd hi, (realize_letterPosition E word bound letter i).mpr ⟨hi, edge⟩⟩
  obtain ⟨least, ⟨leastOrd, leastProp, minimal⟩, _⟩ :=
    existsUnique_leastOrdinal E model letterPosition ![word, bound, letter] witness
  obtain ⟨leastIn, leastEdge⟩ := (realize_letterPosition E word bound letter least).mp leastProp
  have noneBefore (j : M) (hj : E j least) : ¬ EdgeSpec E word j letter := by
    intro jEdge
    have jBound := ordinal_transitive E boundOrd leastIn hj
    exact minimal j (ordinal_of_mem E model boundOrd jBound)
      ((realize_letterPosition E word bound letter j).mpr ⟨jBound, jEdge⟩) hj
  refine ⟨least, (realize_firstLetterPosition E word bound letter least).mpr ⟨leastIn, leastEdge, noneBefore⟩, ?_⟩
  intro other spec
  obtain ⟨otherIn, otherEdge, otherMinimal⟩ := (realize_firstLetterPosition E word bound letter other).mp spec
  have otherOrd := ordinal_of_mem E model boundOrd otherIn
  rcases ordinal_trichotomy E model otherOrd leastOrd with same | earlier | later
  · exact same
  · exact (minimal other otherOrd ((realize_letterPosition E word bound letter other).mpr ⟨otherIn, otherEdge⟩) earlier).elim
  · exact (otherMinimal least later leastEdge).elim

/-- Decode the first block generator strictly before the first marker letter.
This is a conditional special case: a symmetric marker-conjugate prefix can
contain earlier marker letters, so its midpoint need not be the first marker. -/
def firstBlockBeforeMarker : Formula 5 :=
  .ex ((rename ![0, 1, 2, 5] firstLetterPosition).conj (rename ![0, 3, 5, 4] firstBlockGenerator))

theorem realize_firstBlockBeforeMarker (word length marker block generator : M) :
    Realize E (Fin.snoc (Fin.snoc ![word, length, marker] block) generator) firstBlockBeforeMarker ↔
      ∃ markerIndex, Realize E (Fin.snoc (Fin.snoc ![word, length] marker) markerIndex) firstLetterPosition ∧
        Realize E (Fin.snoc (Fin.snoc ![word, block] markerIndex) generator) firstBlockGenerator := by
  simp [firstBlockBeforeMarker, Realize, realize_rename, firstLetterPosition, firstBlockGenerator,
    blockGeneratorAt, realize_edge, realize_orderedPair, Fin.snoc, Fin.castLT, Fin.castPred]

/-- A word with a block generator before its first marker has a uniquely
specified decoded block member. -/
theorem existsUnique_firstBlockBeforeMarker (model : Models E ZF)
    {word length marker block : M}
    (wordOn : Realize E ![word, length] (functionOn 0 1))
    (lengthOrd : Realize E ![length] (ordinal 0))
    (hit : ∃ markerIndex,
      Realize E (Fin.snoc (Fin.snoc ![word, length] marker) markerIndex) firstLetterPosition ∧
      ∃ i, E i markerIndex ∧ ∃ generator letter sign,
        EdgeSpec E word i letter ∧ OrderedPairSpec E letter sign generator ∧ E generator block) :
    ∃! generator, Realize E (Fin.snoc (Fin.snoc ![word, length, marker] block) generator) firstBlockBeforeMarker := by
  obtain ⟨markerIndex, markerFirst, blockHit⟩ := hit
  have markerIn := ((realize_firstLetterPosition E word length marker markerIndex).mp markerFirst).1
  have markerOrd := ordinal_of_mem E model lengthOrd markerIn
  have sub (i : M) (hi : E i markerIndex) : E i length := ordinal_transitive E lengthOrd markerIn hi
  obtain ⟨generator, generatorSpec, unique⟩ := existsUnique_firstBlockGenerator E model wordOn markerOrd sub blockHit
  refine ⟨generator, (realize_firstBlockBeforeMarker E word length marker block generator).mpr
    ⟨markerIndex, markerFirst, generatorSpec⟩, ?_⟩
  intro other otherSpec
  obtain ⟨otherIndex, otherFirst, otherGenerator⟩ :=
    (realize_firstBlockBeforeMarker E word length marker block other).mp otherSpec
  obtain ⟨_, _, uniqueMarker⟩ := existsUnique_firstLetterPosition E model lengthOrd
    ⟨markerIndex, markerIn, ((realize_firstLetterPosition E word length marker markerIndex).mp markerFirst).2.1⟩
  have sameIndex := (uniqueMarker otherIndex otherFirst).trans (uniqueMarker markerIndex markerFirst).symm
  subst otherIndex
  exact unique other otherGenerator

private def selectedWordDecoder : Formula 5 :=
  .ex (.ex ((edge 0 3 5).conj ((edge 1 3 6).conj (rename ![5, 6, 2, 3, 4] firstBlockBeforeMarker))))

private theorem realize_selectedWordDecoder (words lengths marker block generator : M) :
    Realize E (Fin.snoc (Fin.snoc ![words, lengths, marker] block) generator) selectedWordDecoder ↔
      ∃ word length, EdgeSpec E words block word ∧ EdgeSpec E lengths block length ∧
        Realize E (Fin.snoc (Fin.snoc ![word, length, marker] block) generator) firstBlockBeforeMarker := by
  simp [selectedWordDecoder, Realize, realize_rename, realize_edge, firstBlockBeforeMarker, firstLetterPosition,
    firstBlockGenerator, blockGeneratorAt, realize_orderedPair, Fin.snoc, Fin.castLT, Fin.castPred]

/-- A supplied internal word and length for each block yield an internal
choice function when each word has a block letter before its first marker.
No simultaneous selection of the words is performed by this theorem. -/
theorem exists_choiceGraph_of_decodableWords (model : Models E ZF)
    {blocks words lengths marker : M}
    (wordsOn : Realize E ![words, blocks] (functionOn 0 1))
    (lengthsOn : Realize E ![lengths, blocks] (functionOn 0 1))
    (decodable : ∀ block word length, E block blocks → EdgeSpec E words block word →
      EdgeSpec E lengths block length → Realize E ![word, length] (functionOn 0 1) ∧
      Realize E ![length] (ordinal 0) ∧ ∃ markerIndex,
        Realize E (Fin.snoc (Fin.snoc ![word, length] marker) markerIndex) firstLetterPosition ∧
        ∃ i, E i markerIndex ∧ ∃ generator letter sign,
          EdgeSpec E word i letter ∧ OrderedPairSpec E letter sign generator ∧ E generator block) :
    ∃ choice, Realize E ![choice, blocks] (choiceOn 0 1) ∧
      ∀ block generator, EdgeSpec E choice block generator ↔ E block blocks ∧
        Realize E (Fin.snoc (Fin.snoc ![words, lengths, marker] block) generator) selectedWordDecoder := by
  have wordTotal := ((realize_functionOn E ![words, blocks] 0 1).mp wordsOn).2
  have lengthTotal := ((realize_functionOn E ![lengths, blocks] 0 1).mp lengthsOn).2
  have total (block : M) (blockIn : E block blocks) : ∃! generator,
      Realize E (Fin.snoc (Fin.snoc ![words, lengths, marker] block) generator) selectedWordDecoder := by
    obtain ⟨word, wordEdge, wordUnique⟩ := wordTotal block blockIn
    obtain ⟨length, lengthEdge, lengthUnique⟩ := lengthTotal block blockIn
    obtain ⟨wordOn, lengthOrd, hit⟩ := decodable block word length blockIn wordEdge lengthEdge
    obtain ⟨generator, generatorSpec, unique⟩ := existsUnique_firstBlockBeforeMarker E model wordOn lengthOrd hit
    refine ⟨generator, (realize_selectedWordDecoder E words lengths marker block generator).mpr
      ⟨word, length, wordEdge, lengthEdge, generatorSpec⟩, ?_⟩
    intro other otherSpec
    obtain ⟨otherWord, otherLength, otherWordEdge, otherLengthEdge, otherGenerator⟩ :=
      (realize_selectedWordDecoder E words lengths marker block other).mp otherSpec
    have sameWord := (wordUnique otherWord otherWordEdge).trans (wordUnique word wordEdge).symm
    have sameLength := (lengthUnique otherLength otherLengthEdge).trans (lengthUnique length lengthEdge).symm
    subst otherWord
    subst otherLength
    exact unique other otherGenerator
  obtain ⟨choice, choiceGraphOn, edges⟩ :=
    exists_functionGraph E model selectedWordDecoder ![words, lengths, marker] blocks total
  have spec (block generator : M) : EdgeSpec E choice block generator ↔ E block blocks ∧
      Realize E (Fin.snoc (Fin.snoc ![words, lengths, marker] block) generator) selectedWordDecoder :=
    (realize_edge E ![choice, block, generator] 0 1 2).symm.trans (edges block generator)
  have choiceSpec : Realize E ![choice, blocks] (choiceOn 0 1) := by
    apply (realize_choiceOn_model E ![choice, blocks] 0 1).mpr
    refine ⟨choiceGraphOn, ?_⟩
    intro block blockIn
    obtain ⟨generator, edge, _⟩ := ((realize_functionOn E ![choice, blocks] 0 1).mp choiceGraphOn).2 block blockIn
    obtain ⟨word, length, _, _, decode⟩ :=
      (realize_selectedWordDecoder E words lengths marker block generator).mp ((spec block generator).mp edge).2
    obtain ⟨markerIndex, _, first⟩ := (realize_firstBlockBeforeMarker E word length marker block generator).mp decode
    obtain ⟨_, _, ⟨_, _, _, _, inBlock⟩, _⟩ := (realize_firstBlockGenerator E word block markerIndex generator).mp first
    exact ⟨generator, edge, inBlock⟩
  exact ⟨choice, choiceSpec, spec⟩

end OAI.PartitionConsistency.InternalFirstBlockGenerator
