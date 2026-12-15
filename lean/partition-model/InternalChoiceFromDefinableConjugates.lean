import InternalChoiceFromSelectedConjugates

/-! Replacement turns a uniquely definable conjugate selection into a choice graph. -/
namespace OAI.PartitionConsistency.InternalChoiceFromDefinableConjugates
open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordReduction
  InternalWordConcatenation InternalReducedWords InternalReducedProduct InternalGroupTable InternalSignedWordReduction
  InternalBlockIndicators InternalEvaluationHomomorphism InternalFreeUniversalProperty InternalWordGenerators
  InternalGroupConjugation InternalMarkerOnlyWords InternalStrippedMarkerAppend InternalBlockHomWordWitness
  InternalInverseWords InternalCanonicalMarkerCenter InternalMarkerBlockCenter InternalChoiceFromBlockLetters
  InternalChoiceFromSelectedConjugates InternalFullChoiceGraphs
variable {M : Type*} (E : M → M → Prop)

/-- Any first-order, uniquely defined selection of the required marker
conjugates yields a choice graph. The theorem assumes the selection rule and
its unique existence; it does not construct the manuscript's weight rule. -/
theorem choice_of_definableConjugates {n : ℕ} (model : Models E ZF)
    {generators pos neg signs alphabet inverse w words reduced sourceOp zero genMap
      carrier square op unit weight blocks
      sourceSquare positiveMarker negativeMarker markerWord zeroIndex inverseProduct inverseOp inverseWords : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (signDistinct : pos ≠ neg) (signSpec : PairSpec E signs pos neg)
    (alphabetCart : Realize E ![alphabet, signs, generators] (cartesian 0 1 2))
    (inverseMap : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (inverseSpec : ∀ p q, EdgeSpec E inverse p q ↔ E p alphabet ∧ Opposite E pos neg p q)
    (symmetric : ∀ a b, EdgeSpec E inverse a b → EdgeSpec E inverse b a)
    (sourceZero : EmptyWord E w alphabet zero)
    (emptyIndex : EmptySpec E zeroIndex)
    (inverseGraph : InvertingGraph E w alphabet words inverse zero inverseProduct inverseOp)
    (inverseWordsMap : Realize E ![inverseWords, words, words] (mapsTo 0 1 2))
    (inverseEdges : ∀ c r, EdgeSpec E inverseWords c r ↔ E c words ∧ E r words ∧
      WordFold E w alphabet inverseOp words zero c r)
    (reducedMembers : ∀ x, E x reduced ↔ WordReduced E w alphabet inverse x)
    (sourceProduct : ∀ a b c, StepValue E sourceOp a b c → ReducedProduct E w alphabet words inverse a b c)
    (genSpec : ∀ x y, EdgeSpec E genMap x y ↔ E x generators ∧
      Realize E ![pos, zero, x, y] (generatorWord 0 1 2 3))
    (universal : ∀ target targetSquare targetOp targetOne assignment,
      Realize E ![target, targetSquare, targetOp, targetOne] (groupTable 0 1 2 3) →
      Realize E ![assignment, generators, target] (mapsTo 0 1 2) →
      ∃! hom, GroupHomomorphism E reduced target sourceOp targetOp zero targetOne hom ∧
        ExtendsGeneratorMap E genMap assignment hom)
    (sourceGroup : GroupTable E reduced sourceSquare sourceOp zero)
    (group : GroupTable E carrier square op unit) (weightIn : E weight carrier)
    (selection : Formula (n + 2)) (params : Fin n → M)
    (selectionUnique : ∀ block, E block blocks → ∃! q,
      Realize E (Fin.snoc (Fin.snoc params block) q) selection)
    (selectedReduced : ∀ block q, E block blocks →
      Realize E (Fin.snoc (Fin.snoc params block) q) selection → E q reduced)
    (markerIn : E markerWord reduced) (positiveIn : E positiveMarker alphabet) (negativeIn : E negativeMarker alphabet)
    (opposite : EdgeSpec E inverse positiveMarker negativeMarker)
    (positiveAppend : Realize E ![zero, positiveMarker, markerWord] (wordAppend 0 1 2))
    (witness : ∀ block q, E block blocks →
      Realize E (Fin.snoc (Fin.snoc params block) q) selection →
      ∃ code assignment supplied result, E code reduced ∧
        IndicatorSpec E generators unit weight block assignment ∧
        GroupHomomorphism E reduced carrier sourceOp op zero unit supplied ∧
        ExtendsGeneratorMap E genMap assignment supplied ∧ EdgeSpec E supplied code result ∧ result ≠ unit ∧
        EdgeSpec E supplied markerWord unit ∧ Conjugates E reduced sourceOp zero markerWord code q) :
    ∃ choice, Realize E ![choice, blocks] (choiceOn 0 1) := by
  obtain ⟨codes, codesOn, codesEdges⟩ := exists_functionGraph E model selection params blocks selectionUnique
  have selected (block q : M) (codeEdge : EdgeSpec E codes block q) :
      Realize E (Fin.snoc (Fin.snoc params block) q) selection := by
    have edge' : Realize E ![codes, block, q] (edge 0 1 2) := (realize_edge E ![codes, block, q] 0 1 2).mpr codeEdge
    exact ((codesEdges block q).mp edge').2
  apply choice_of_selectedConjugateCodes E model omegaSpec wordsSpec signDistinct signSpec alphabetCart
    inverseMap inverseSpec symmetric sourceZero emptyIndex inverseGraph inverseWordsMap inverseEdges reducedMembers
    sourceProduct genSpec universal sourceGroup group weightIn codesOn
    (fun block q blockIn codeEdge => selectedReduced block q blockIn (selected block q codeEdge))
    markerIn positiveIn negativeIn opposite positiveAppend
  intro block q blockIn codeEdge
  exact witness block q blockIn (selected block q codeEdge)

end OAI.PartitionConsistency.InternalChoiceFromDefinableConjugates
