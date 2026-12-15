import InternalBlockHomWordWitness
import InternalMarkerCenterPosition

/-! Nonidentity block coordinates give a block letter in a symmetric prefix. -/

namespace OAI.PartitionConsistency.InternalMarkerPrefixBlockWitness

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordReduction InternalWordMonoid InternalWordFold
  InternalReducedWords InternalReducedProduct InternalGroupTable InternalSignedWordReduction
  InternalBlockIndicators InternalEvaluationHomomorphism InternalFreeUniversalProperty InternalWordGenerators
  InternalWordConcatenation InternalBlockHomWordWitness InternalMarkerCenterPosition

variable {M : Type*} (E : M → M → Prop)

/-- If a supplied symmetric split has a reduced left part with nonidentity
block value, the full word contains a block letter before the marker center. -/
theorem nonidentity_symmetricPrefix_has_blockGenerator (model : Models E ZF)
    {generators pos neg signs alphabet inverse w words reduced sourceOp zero genMap
      carrier square op unit weight code block assignment supplied result
      inverseWords marker fullCode center leftGraph reversed singleton middle : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (signDistinct : pos ≠ neg) (signSpec : PairSpec E signs pos neg)
    (alphabetCart : Realize E ![alphabet, signs, generators] (cartesian 0 1 2))
    (inverseMap : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (inverseSpec : ∀ p q, EdgeSpec E inverse p q ↔ E p alphabet ∧ Opposite E pos neg p q)
    (symmetric : ∀ a b, EdgeSpec E inverse a b → EdgeSpec E inverse b a)
    (sourceZero : EmptyWord E w alphabet zero)
    (reducedMembers : ∀ x, E x reduced ↔ WordReduced E w alphabet inverse x)
    (sourceProduct : ∀ a b c, StepValue E sourceOp a b c → ReducedProduct E w alphabet words inverse a b c)
    (genSpec : ∀ x y, EdgeSpec E genMap x y ↔ E x generators ∧
      Realize E ![pos, zero, x, y] (generatorWord 0 1 2 3))
    (universal : ∀ target targetSquare targetOp targetOne assignment,
      Realize E ![target, targetSquare, targetOp, targetOne] (groupTable 0 1 2 3) →
      Realize E ![assignment, generators, target] (mapsTo 0 1 2) →
      ∃! hom, GroupHomomorphism E reduced target sourceOp targetOp zero targetOne hom ∧
        ExtendsGeneratorMap E genMap assignment hom)
    (group : GroupTable E carrier square op unit) (weightIn : E weight carrier) (codeIn : E code reduced)
    (indicator : IndicatorSpec E generators unit weight block assignment)
    (suppliedHom : GroupHomomorphism E reduced carrier sourceOp op zero unit supplied)
    (suppliedExtension : ExtendsGeneratorMap E genMap assignment supplied)
    (suppliedValue : EdgeSpec E supplied code result) (nonidentity : result ≠ unit)
    (inverseWordsMap : Realize E ![inverseWords, words, words] (mapsTo 0 1 2))
    (leftPair : OrderedPairSpec E code center leftGraph)
    (inverseEdge : EdgeSpec E inverseWords code reversed)
    (appendSingleton : Realize E ![zero, marker, singleton] (wordAppend 0 1 2))
    (concatFirst : WordConcatenation E w alphabet words code singleton middle)
    (concatLast : WordConcatenation E w alphabet words middle reversed fullCode) :
    ∃ length graph, OrderedPairSpec E fullCode length graph ∧ E center length ∧ EdgeSpec E graph center marker ∧
      ∃ i, E i center ∧ ∃ generator letter sign,
        EdgeSpec E graph i letter ∧ OrderedPairSpec E letter sign generator ∧ E generator block := by
  obtain ⟨leftLength, word, i, letter, sign, generator, _, wordPair, iIn, wordEdge, letterPair, generatorIn⟩ :=
    nonidentity_blockHom_contains_blockGenerator E model omegaSpec wordsSpec signDistinct signSpec alphabetCart
      inverseMap inverseSpec symmetric sourceZero reducedMembers sourceProduct genSpec universal group weightIn codeIn
      indicator suppliedHom suppliedExtension suppliedValue nonidentity
  obtain ⟨sameLength, sameGraph⟩ := orderedPair_injective E wordPair leftPair
  subst leftLength
  subst word
  obtain ⟨length, graph, fullPair, centerIn, markerEdge, preserves⟩ :=
    givenMarkerSplit_locates_marker E model omegaSpec wordsSpec inverseWordsMap sourceZero leftPair inverseEdge
      appendSingleton concatFirst concatLast
  exact ⟨length, graph, fullPair, centerIn, markerEdge, i, iIn, generator, letter, sign,
    preserves i letter iIn wordEdge, letterPair, generatorIn⟩

end OAI.PartitionConsistency.InternalMarkerPrefixBlockWitness
