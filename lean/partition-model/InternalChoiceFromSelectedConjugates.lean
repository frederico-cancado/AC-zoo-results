import InternalMarkerBlockCenter
import InternalChoiceFromBlockLetters

/-! A selected family of marker conjugates with nontrivial block witnesses yields choice. -/
namespace OAI.PartitionConsistency.InternalChoiceFromSelectedConjugates
open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordReduction
  InternalWordConcatenation InternalReducedWords InternalReducedProduct InternalGroupTable InternalSignedWordReduction
  InternalBlockIndicators InternalEvaluationHomomorphism InternalFreeUniversalProperty InternalWordGenerators
  InternalGroupConjugation InternalMarkerOnlyWords InternalStrippedMarkerAppend InternalBlockHomWordWitness
  InternalInverseWords InternalCanonicalMarkerCenter InternalMarkerBlockCenter InternalChoiceFromBlockLetters
  InternalFullChoiceGraphs
variable {M : Type*} (E : M → M → Prop)

/-- If an internal code family selects one suitable conjugate for every block,
then these codes define a choice graph. Existence of the code family is an
explicit hypothesis. -/
theorem choice_of_selectedConjugateCodes (model : Models E ZF)
    {generators pos neg signs alphabet inverse w words reduced sourceOp zero genMap
      carrier square op unit weight blocks codes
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
    (codesOn : Realize E ![codes, blocks] (functionOn 0 1))
    (codesReduced : ∀ block q, E block blocks → EdgeSpec E codes block q → E q reduced)
    (markerIn : E markerWord reduced) (positiveIn : E positiveMarker alphabet) (negativeIn : E negativeMarker alphabet)
    (opposite : EdgeSpec E inverse positiveMarker negativeMarker)
    (positiveAppend : Realize E ![zero, positiveMarker, markerWord] (wordAppend 0 1 2))
    (witness : ∀ block q, E block blocks → EdgeSpec E codes block q →
      ∃ code assignment supplied result, E code reduced ∧
        IndicatorSpec E generators unit weight block assignment ∧
        GroupHomomorphism E reduced carrier sourceOp op zero unit supplied ∧
        ExtendsGeneratorMap E genMap assignment supplied ∧ EdgeSpec E supplied code result ∧ result ≠ unit ∧
        EdgeSpec E supplied markerWord unit ∧ Conjugates E reduced sourceOp zero markerWord code q) :
    ∃ choice, Realize E ![choice, blocks] (choiceOn 0 1) := by
  have codeSpec (block q : M) (blockIn : E block blocks) (edge : EdgeSpec E codes block q) :
      Realize E ![w, alphabet, q] (wordCode 0 1 2) :=
    wordReduced_code E ((reducedMembers q).mp (codesReduced block q blockIn edge))
  apply exists_choiceGraph_of_somePrefixHit E model omegaSpec codesOn codeSpec
  intro block q blockIn codeEdge
  obtain ⟨code, assignment, supplied, result, codeIn, indicator, suppliedHom, suppliedExtension,
    suppliedValue, nonidentity, markerIdentity, conjugate⟩ := witness block q blockIn codeEdge
  obtain ⟨center, length, graph, i, letter, sign, generator, candidate, pair, centerIn, markerEdge,
    iIn, letterEdge, letterPair, generatorIn⟩ :=
    blockValue_conjugate_has_center_and_prefixHit E model omegaSpec wordsSpec signDistinct signSpec alphabetCart
      inverseMap inverseSpec symmetric sourceZero emptyIndex inverseGraph inverseWordsMap inverseEdges reducedMembers
      sourceProduct genSpec universal sourceGroup group weightIn codeIn indicator suppliedHom suppliedExtension
      suppliedValue nonidentity markerIn positiveIn negativeIn opposite positiveAppend markerIdentity
      (codesReduced block q blockIn codeEdge) conjugate
  exact ⟨center, length, graph, i, generator, letter, sign, pair, centerIn, iIn, letterEdge, letterPair, generatorIn⟩

end OAI.PartitionConsistency.InternalChoiceFromSelectedConjugates
