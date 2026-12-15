import InternalStrippedBlockWitness
import InternalStrippedMarkerCenter

/-! A marker conjugate with a nonidentity block coordinate has a center with a block letter before it. -/
namespace OAI.PartitionConsistency.InternalMarkerBlockCenter
open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordReduction
  InternalWordConcatenation InternalReducedWords InternalReducedProduct InternalGroupTable InternalSignedWordReduction
  InternalBlockIndicators InternalEvaluationHomomorphism InternalFreeUniversalProperty InternalWordGenerators
  InternalGroupConjugation InternalMarkerOnlyWords InternalStrippedMarkerAppend InternalBlockHomWordWitness
  InternalInverseWords InternalCanonicalMarkerCenter InternalStrippedBlockWitness InternalStrippedMarkerCenter
variable {M : Type*} (E : M → M → Prop)

/-- Given a conjugator with a nonidentity block value, the same conjugate has
an explicit symmetric center with a letter from that block before it. -/
theorem blockValue_conjugate_has_center_and_prefixHit (model : Models E ZF)
    {generators pos neg signs alphabet inverse w words reduced sourceOp zero genMap
      carrier square op unit weight code block assignment supplied result
      sourceSquare positiveMarker negativeMarker markerWord zeroIndex inverseProduct inverseOp inverseWords q : M}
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
    (group : GroupTable E carrier square op unit) (weightIn : E weight carrier) (codeIn : E code reduced)
    (indicator : IndicatorSpec E generators unit weight block assignment)
    (suppliedHom : GroupHomomorphism E reduced carrier sourceOp op zero unit supplied)
    (suppliedExtension : ExtendsGeneratorMap E genMap assignment supplied)
    (suppliedValue : EdgeSpec E supplied code result) (nonidentity : result ≠ unit)
    (markerIn : E markerWord reduced) (positiveIn : E positiveMarker alphabet) (negativeIn : E negativeMarker alphabet)
    (opposite : EdgeSpec E inverse positiveMarker negativeMarker)
    (positiveAppend : Realize E ![zero, positiveMarker, markerWord] (wordAppend 0 1 2))
    (markerIdentity : EdgeSpec E supplied markerWord unit)
    (qIn : E q reduced) (conjugate : Conjugates E reduced sourceOp zero markerWord code q) :
    ∃ center length graph i letter sign generator,
      Realize E (Fin.snoc ![w, alphabet, words, inverseWords, zero, positiveMarker, q] center) markerCenterCandidate ∧
      OrderedPairSpec E q length graph ∧ E center length ∧ EdgeSpec E graph center positiveMarker ∧
      E i center ∧ EdgeSpec E graph i letter ∧ OrderedPairSpec E letter sign generator ∧ E generator block := by
  obtain ⟨initial, suffix, middle, prefixLength, prefixGraph, i, letter, sign, generator,
    initialIn, suffixIn, middleIn, suffixOnly, concat, middleAppend, middleReduced, lastShape,
    initialPair, iIn, letterEdge, letterPair, generatorIn, conjugateEq, initialValue⟩ :=
    nonidentity_blockValue_has_strippedWitness E model omegaSpec wordsSpec signDistinct signSpec alphabetCart
      inverseMap inverseSpec symmetric sourceZero reducedMembers sourceProduct genSpec universal sourceGroup group
      weightIn codeIn indicator suppliedHom suppliedExtension suppliedValue nonidentity markerIn positiveIn negativeIn
      opposite positiveAppend markerIdentity
  have middleReducedIn := (reducedMembers middle).mpr middleReduced
  have initialConjugate := (conjugateEq q qIn).mp conjugate
  obtain ⟨candidate, length, graph, qPair, centerIn, markerEdge, preserved⟩ :=
    strippedConjugate_center_is_prefixLength E model omegaSpec wordsSpec inverseMap symmetric sourceZero emptyIndex
      inverseGraph inverseWordsMap inverseEdges reducedMembers sourceGroup sourceProduct initialIn markerIn
      middleReducedIn positiveIn opposite positiveAppend middleAppend lastShape initialPair initialConjugate
  exact ⟨prefixLength, length, graph, i, letter, sign, generator, candidate, qPair, centerIn, markerEdge,
    iIn, preserved i letter iIn letterEdge, letterPair, generatorIn⟩

end OAI.PartitionConsistency.InternalMarkerBlockCenter
