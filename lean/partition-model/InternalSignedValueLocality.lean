import InternalEvaluationLocality
import InternalFiniteTouchedBlocks
import InternalSignedLetterValues

/-! Generator support controls internal signed-word evaluation. -/

namespace OAI.PartitionConsistency.InternalSignedValueLocality

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordFold InternalGroupTable InternalSignedWordReduction
  InternalSignedLetterValues InternalSignedWordSupport InternalFiniteTouchedBlocks InternalEvaluationLocality

variable {M : Type*} (E : M → M → Prop)

/-- If a generator is assigned the identity, both signed letters for that
generator are assigned the identity. -/
theorem signedLetter_identity (model : Models E ZF)
    {pos neg signs generators alphabet inverse assigned values carrier square op unit : M}
    (signSpec : PairSpec E signs pos neg)
    (alphabetCart : Realize E ![alphabet, signs, generators] (cartesian 0 1 2))
    (inverseSpec : ∀ p q, EdgeSpec E inverse p q ↔ E p alphabet ∧ Opposite E pos neg p q)
    (group : GroupTable E carrier square op unit)
    (valuesMap : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (positive : ∀ a p y, OrderedPairSpec E p pos a → EdgeSpec E assigned a y → EdgeSpec E values p y)
    (opposite : ∀ p q x y, EdgeSpec E inverse p q → EdgeSpec E values p x →
      EdgeSpec E values q y → StepValue E op x y unit)
    {letter sign generator : M} (letterIn : E letter alphabet)
    (letterPair : OrderedPairSpec E letter sign generator) (assignedUnit : EdgeSpec E assigned generator unit) :
    EdgeSpec E values letter unit := by
  have alphabetInfo := (realize_cartesian E ![alphabet, signs, generators] 0 1 2).mp alphabetCart
  obtain ⟨sign', gen', signIn, genIn, pair'⟩ := (alphabetInfo letter).mp letterIn
  obtain ⟨sameSign, sameGen⟩ := orderedPair_injective E pair' letterPair
  have signMember : E sign signs := sameSign ▸ signIn
  have genMember : E generator generators := sameGen ▸ genIn
  rcases (signSpec sign).mp signMember with posEq | negEq
  · exact positive generator letter unit (posEq ▸ letterPair) assignedUnit
  · have negPair : OrderedPairSpec E letter neg generator := negEq ▸ letterPair
    obtain ⟨posLetter, posPair⟩ := orderedPair_exists E model pos generator
    have posIn := (alphabetInfo posLetter).mpr ⟨pos, generator, (signSpec pos).mpr (.inl rfl), genMember, posPair⟩
    have posValue := positive generator posLetter unit posPair assignedUnit
    have inverseEdge := (inverseSpec posLetter letter).mpr ⟨posIn, generator, .inl ⟨posPair, negPair⟩⟩
    have info := (realize_mapsTo E ![values, alphabet, carrier] 0 1 2).mp valuesMap
    obtain ⟨v, valueEdge, _⟩ := ((realize_functionOn E ![values, alphabet] 0 1).mp info.1).2 letter letterIn
    have vIn := info.2 letter v letterIn valueEdge
    have product := opposite posLetter letter unit v inverseEdge posValue valueEdge
    have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
      (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
        ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart group.2.2.1 group.1 vIn
    have eq : unit = v := (unique unit ⟨group.1, product⟩).trans
      (unique v ⟨vIn, (group.2.2.2.2.1 v vIn).1⟩).symm
    exact eq.symm ▸ valueEdge

/-- An evaluated signed word has identity value whenever every generator in
its internal finite support is assigned the identity. -/
theorem evaluation_identity_outside_generatorSupport (model : Models E ZF)
    {w pos neg signs generators alphabet inverse assigned values carrier square op unit action graph reduced
      code length word support result : M}
    (omegaSpec : Realize E ![w] (omega 0)) (signSpec : PairSpec E signs pos neg)
    (alphabetCart : Realize E ![alphabet, signs, generators] (cartesian 0 1 2))
    (inverseSpec : ∀ p q, EdgeSpec E inverse p q ↔ E p alphabet ∧ Opposite E pos neg p q)
    (group : GroupTable E carrier square op unit)
    (valuesMap : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (positive : ∀ a p y, OrderedPairSpec E p pos a → EdgeSpec E assigned a y → EdgeSpec E values p y)
    (opposite : ∀ p q x y, EdgeSpec E inverse p q → EdgeSpec E values p x →
      EdgeSpec E values q y → StepValue E op x y unit)
    (actionSpec : ∀ state letter out, StepValue E action state letter out ↔
      E state carrier ∧ E letter alphabet ∧ ∃ v, EdgeSpec E values letter v ∧ StepValue E op state v out)
    (evaluation : ∀ x y, EdgeSpec E graph x y ↔ E x reduced ∧ WordFold E w alphabet action carrier unit x y)
    (pair : OrderedPairSpec E code length word)
    (wordMap : Realize E ![word, length, alphabet] (mapsTo 0 1 2))
    (supportSpec : ∀ generator, E generator support ↔ E generator generators ∧
      ∃ i letter sign, E i length ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter sign generator)
    (identityOnSupport : ∀ g, E g support → EdgeSpec E assigned g unit)
    (eval : EdgeSpec E graph code result) : result = unit := by
  apply evaluation_identity_of_identityLetters E model omegaSpec group valuesMap actionSpec evaluation pair eval
  intro i letter hi letterEdge
  have wordInfo := (realize_mapsTo E ![word, length, alphabet] 0 1 2).mp wordMap
  have letterIn := wordInfo.2 i letter hi letterEdge
  obtain ⟨sign, generator, _, generatorIn, letterPair⟩ :=
    ((realize_cartesian E ![alphabet, signs, generators] 0 1 2).mp alphabetCart letter).mp letterIn
  have inSupport := (supportSpec generator).mpr ⟨generatorIn, i, letter, sign, hi, letterEdge, letterPair⟩
  exact signedLetter_identity E model signSpec alphabetCart inverseSpec group valuesMap positive opposite
    letterIn letterPair (identityOnSupport generator inSupport)

end OAI.PartitionConsistency.InternalSignedValueLocality
