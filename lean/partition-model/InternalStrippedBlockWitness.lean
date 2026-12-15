import InternalStrippedMarkerAppend
import InternalBlockHomWordWitness

/-! Block witnesses survive stripping the terminal marker suffix. -/

namespace OAI.PartitionConsistency.InternalStrippedBlockWitness

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordReduction InternalWordMonoid InternalWordFold
  InternalWordConcatenation InternalReducedWords InternalReducedProduct InternalGroupTable InternalSignedWordReduction
  InternalBlockIndicators InternalEvaluationHomomorphism InternalFreeUniversalProperty InternalWordGenerators
  InternalGroupConjugation InternalMarkerOnlyWords InternalStrippedMarkerAppend InternalBlockHomWordWitness

variable {M : Type*} (E : M → M → Prop)

/-- A nonidentity block value yields a stripped conjugator that still has a
block letter and whose positive-marker append is reduced. -/
theorem nonidentity_blockValue_has_strippedWitness (model : Models E ZF)
    {generators pos neg signs alphabet inverse w words reduced sourceOp zero genMap
      carrier square op unit weight code block assignment supplied result
      sourceSquare positiveMarker negativeMarker markerWord : M}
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
    (sourceGroup : GroupTable E reduced sourceSquare sourceOp zero)
    (group : GroupTable E carrier square op unit) (weightIn : E weight carrier) (codeIn : E code reduced)
    (indicator : IndicatorSpec E generators unit weight block assignment)
    (suppliedHom : GroupHomomorphism E reduced carrier sourceOp op zero unit supplied)
    (suppliedExtension : ExtendsGeneratorMap E genMap assignment supplied)
    (suppliedValue : EdgeSpec E supplied code result) (nonidentity : result ≠ unit)
    (markerIn : E markerWord reduced) (positiveIn : E positiveMarker alphabet) (negativeIn : E negativeMarker alphabet)
    (opposite : EdgeSpec E inverse positiveMarker negativeMarker)
    (positiveAppend : Realize E ![zero, positiveMarker, markerWord] (wordAppend 0 1 2))
    (markerIdentity : EdgeSpec E supplied markerWord unit) :
    ∃ initial suffix middle length word i letter sign generator,
      E initial reduced ∧ E suffix words ∧ E middle words ∧
      Realize E (Fin.snoc ![positiveMarker, negativeMarker] suffix) markerOnly ∧
      WordConcatenation E w alphabet words initial suffix code ∧
      Realize E ![initial, positiveMarker, middle] (wordAppend 0 1 2) ∧ WordReduced E w alphabet inverse middle ∧
      (EmptyWord E w alphabet initial ∨ ∃ before last,
        E before words ∧ E last alphabet ∧ Realize E ![before, last, initial] (wordAppend 0 1 2) ∧
          last ≠ positiveMarker ∧ last ≠ negativeMarker) ∧
      OrderedPairSpec E initial length word ∧ E i length ∧ EdgeSpec E word i letter ∧
      OrderedPairSpec E letter sign generator ∧ E generator block ∧
      (∀ q, E q reduced → (Conjugates E reduced sourceOp zero markerWord code q ↔
        Conjugates E reduced sourceOp zero markerWord initial q)) ∧
      EdgeSpec E supplied initial result := by
  obtain ⟨initial, suffix, middle, initialIn, suffixIn, middleIn, suffixOnly, concat, middleAppend,
    middleReduced, lastShape, conjugateEq, valueEq⟩ :=
    exists_strippedPrefix_with_reducedMarkerAppend E model omegaSpec wordsSpec inverseMap symmetric sourceZero
      reducedMembers sourceGroup sourceProduct group suppliedHom markerIn positiveIn negativeIn opposite
      positiveAppend markerIdentity codeIn
  have initialValue := (valueEq result).mp suppliedValue
  obtain ⟨length, word, i, letter, sign, generator, _, pair, iIn, wordEdge, letterPair, blockIn⟩ :=
    nonidentity_blockHom_contains_blockGenerator E model omegaSpec wordsSpec signDistinct signSpec alphabetCart
      inverseMap inverseSpec symmetric sourceZero reducedMembers sourceProduct genSpec universal group weightIn initialIn
      indicator suppliedHom suppliedExtension initialValue nonidentity
  exact ⟨initial, suffix, middle, length, word, i, letter, sign, generator, initialIn, suffixIn, middleIn,
    suffixOnly, concat, middleAppend, middleReduced, lastShape, pair, iIn, wordEdge, letterPair, blockIn, conjugateEq, initialValue⟩

end OAI.PartitionConsistency.InternalStrippedBlockWitness
