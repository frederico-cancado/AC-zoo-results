import InternalSignedValueLocality
import InternalBlockIndicators

/-! A nonidentity block value witnesses a generator in the signed word. -/

namespace OAI.PartitionConsistency.InternalBlockWordWitness

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordFold InternalGroupTable InternalSignedWordReduction
  InternalSignedLetterValues InternalSignedWordSupport InternalSignedValueLocality InternalBlockIndicators

variable {M : Type*} (E : M → M → Prop)

/-- If a block-indicator evaluation of a signed word is nonidentity, some
letter of that word carries a generator belonging to the block. -/
theorem nonidentity_evaluation_contains_blockGenerator (model : Models E ZF)
    {w pos neg signs generators alphabet inverse assigned values carrier square op unit weight action graph reduced
      code block result : M}
    (omegaSpec : Realize E ![w] (omega 0)) (signSpec : PairSpec E signs pos neg)
    (alphabetCart : Realize E ![alphabet, signs, generators] (cartesian 0 1 2))
    (inverseSpec : ∀ p q, EdgeSpec E inverse p q ↔ E p alphabet ∧ Opposite E pos neg p q)
    (group : GroupTable E carrier square op unit)
    (wordSpec : Realize E ![w, alphabet, code] (wordCode 0 1 2))
    (indicator : IndicatorSpec E generators unit weight block assigned)
    (valuesMap : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (positive : ∀ a p y, OrderedPairSpec E p pos a → EdgeSpec E assigned a y → EdgeSpec E values p y)
    (opposite : ∀ p q x y, EdgeSpec E inverse p q → EdgeSpec E values p x →
      EdgeSpec E values q y → StepValue E op x y unit)
    (actionSpec : ∀ state letter out, StepValue E action state letter out ↔
      E state carrier ∧ E letter alphabet ∧ ∃ v, EdgeSpec E values letter v ∧ StepValue E op state v out)
    (evaluation : ∀ x y, EdgeSpec E graph x y ↔ E x reduced ∧ WordFold E w alphabet action carrier unit x y)
    (eval : EdgeSpec E graph code result) (nonidentity : result ≠ unit) :
    ∃ length word i letter sign generator, E length w ∧ OrderedPairSpec E code length word ∧
      E i length ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter sign generator ∧ E generator block := by
  classical
  obtain ⟨length, word, support, lengthIn, pair, wordMap, _, supportSpec⟩ :=
    exists_signedWordGeneratorSupport E model omegaSpec alphabetCart wordSpec
  have meets : ∃ generator, E generator support ∧ E generator block := by
    by_contra noHit
    have identityOnSupport (g : M) (gIn : E g support) : EdgeSpec E assigned g unit := by
      have genIn := ((supportSpec g).mp gIn).1
      have outside : ¬ E g block := fun h => noHit ⟨g, gIn, h⟩
      exact (indicator.2 g unit).mpr ⟨genIn, .inr ⟨outside, rfl⟩⟩
    exact nonidentity (evaluation_identity_outside_generatorSupport E model omegaSpec signSpec alphabetCart
      inverseSpec group valuesMap positive opposite actionSpec evaluation pair wordMap supportSpec identityOnSupport eval)
  obtain ⟨generator, genSupport, genBlock⟩ := meets
  obtain ⟨_, i, letter, sign, hi, letterEdge, letterPair⟩ := (supportSpec generator).mp genSupport
  exact ⟨length, word, i, letter, sign, generator, lengthIn, pair, hi, letterEdge, letterPair, genBlock⟩

end OAI.PartitionConsistency.InternalBlockWordWitness
