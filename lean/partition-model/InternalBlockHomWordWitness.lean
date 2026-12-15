import InternalBlockHomSupport
import InternalBlockWordWitness

/-! A nontrivial block homomorphism detects a block letter in a reduced word. -/

namespace OAI.PartitionConsistency.InternalBlockHomWordWitness

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordReduction InternalWordMonoid InternalWordFold InternalReducedWords InternalReducedProduct
  InternalGroupTable InternalSignedWordReduction InternalSignedLetterValues InternalBlockIndicators
  InternalEvaluationHomomorphism InternalEvaluationFaithful InternalFreeUniversalProperty
  InternalWordGenerators InternalBlockWordWitness

variable {M : Type*} (E : M → M → Prop)

/-- For the free reduced-word group, a nonidentity block coordinate forces a
letter from that block in the reduced spelling. -/
theorem nonidentity_blockHom_contains_blockGenerator (model : Models E ZF)
    {generators pos neg signs alphabet inverse w words reduced sourceOp zero genMap
      carrier square op unit weight code block assignment supplied result : M}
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
    (suppliedValue : EdgeSpec E supplied code result) (nonidentity : result ≠ unit) :
    ∃ length word i letter sign generator, E length w ∧ OrderedPairSpec E code length word ∧
      E i length ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter sign generator ∧ E generator block := by
  have wordSpec : Realize E ![w, alphabet, code] (wordCode 0 1 2) :=
    wordReduced_code E ((reducedMembers code).mp codeIn)
  have assigned : Realize E ![assignment, generators, carrier] (mapsTo 0 1 2) := by
    apply (realize_mapsTo E ![assignment, generators, carrier] 0 1 2).mpr
    refine ⟨indicator.1, ?_⟩
    intro x y _ edge
    rcases ((indicator.2 x y).mp edge).2 with ⟨_, eq⟩ | ⟨_, eq⟩
    · exact eq.symm ▸ weightIn
    · exact eq.symm ▸ group.1
  obtain ⟨values, valuesMap, positive, opposite⟩ := exists_signedLetterValues E model
    signDistinct signSpec alphabetCart inverseSpec group assigned
  obtain ⟨hom, product, action, homRaw, single, cart, actionMap, actionSpec, evaluation⟩ :=
    exists_evaluationHomomorphism_with_folds E model omegaSpec wordsSpec inverseMap symmetric sourceZero
      reducedMembers sourceProduct group valuesMap opposite
  have homSpec := (realize_groupHomomorphism E ![reduced, carrier, sourceOp, op, zero, unit, hom]
    0 1 2 3 4 5 6).mp homRaw
  have extension : ExtendsGeneratorMap E genMap assignment hom := by
    intro a x y genEdge valueEdge
    obtain ⟨aIn, raw⟩ := (genSpec a x).mp genEdge
    obtain ⟨letter, letterPair, appended⟩ := (realize_generatorWord E ![pos, zero, a, x] 0 1 2 3).mp raw
    have letterValue := positive a letter y letterPair valueEdge
    have xIn : E x reduced := by
      obtain ⟨_, _, _, _, pair⟩ := (realize_wordAppend E ![zero, letter, x] 0 1 2).mp appended
      have letterIn := (alphabetCart |> (realize_cartesian E ![alphabet, signs, generators] 0 1 2).mp) letter
      have letterMem := letterIn.mpr ⟨pos, a, (signSpec pos).mpr (.inl rfl), aIn, letterPair⟩
      exact (reducedMembers x).mpr
        (InternalWordGenerators.singletonWord_reduced E model omegaSpec wordsSpec sourceZero letterMem appended)
    exact single letter x y xIn appended letterValue
  have targetFormula := (realize_groupTable E ![carrier, square, op, unit] 0 1 2 3).mpr group
  obtain ⟨chosen, _, unique⟩ := universal carrier square op unit assignment targetFormula assigned
  have same : supplied = hom := (unique supplied ⟨suppliedHom, suppliedExtension⟩).trans
    (unique hom ⟨homSpec, extension⟩).symm
  exact nonidentity_evaluation_contains_blockGenerator E model omegaSpec signSpec alphabetCart inverseSpec
    group wordSpec indicator valuesMap positive opposite actionSpec evaluation (same ▸ suppliedValue) nonidentity

end OAI.PartitionConsistency.InternalBlockHomWordWitness
