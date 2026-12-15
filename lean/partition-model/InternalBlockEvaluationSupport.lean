import InternalSignedValueLocality
import InternalBlockIndicators

/-!
# Finite block support of internal word evaluations

For pairwise disjoint blocks, all block-indicator word evaluations vanish
outside an internal finite set. Evaluation graphs remain subject to their
explicit signed-letter and fold specifications.
-/

namespace OAI.PartitionConsistency.InternalBlockEvaluationSupport

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordFold InternalGroupTable InternalSignedWordReduction InternalBlockIndicators
  InternalFiniteTouchedBlocks InternalSignedValueLocality

variable {M : Type*} (E : M → M → Prop)

/-- A signed word has an internal finite set of touched blocks, and every
compatible block-indicator evaluation outside that set has identity value. -/
theorem signedWord_has_finiteBlockEvaluationSupport (model : Models E ZF)
    {w pos neg signs generators alphabet inverse code blocks carrier square op unit weight reduced : M}
    (omegaSpec : Realize E ![w] (omega 0)) (signSpec : PairSpec E signs pos neg)
    (alphabetCart : Realize E ![alphabet, signs, generators] (cartesian 0 1 2))
    (inverseSpec : ∀ p q, EdgeSpec E inverse p q ↔ E p alphabet ∧ Opposite E pos neg p q)
    (wordSpec : Realize E ![w, alphabet, code] (wordCode 0 1 2))
    (disjoint : ∀ a b x, E a blocks → E b blocks → E x a → E x b → a = b)
    (group : GroupTable E carrier square op unit) :
    ∃ touched, Realize E ![touched] finiteFormula ∧
      ∀ block, E block blocks → ¬ E block touched →
      ∀ assigned values action graph result,
        IndicatorSpec E generators unit weight block assigned →
        Realize E ![values, alphabet, carrier] (mapsTo 0 1 2) →
        (∀ a p y, OrderedPairSpec E p pos a → EdgeSpec E assigned a y → EdgeSpec E values p y) →
        (∀ p q x y, EdgeSpec E inverse p q → EdgeSpec E values p x →
          EdgeSpec E values q y → StepValue E op x y unit) →
        (∀ state letter out, StepValue E action state letter out ↔
          E state carrier ∧ E letter alphabet ∧ ∃ v, EdgeSpec E values letter v ∧ StepValue E op state v out) →
        (∀ x y, EdgeSpec E graph x y ↔ E x reduced ∧ WordFold E w alphabet action carrier unit x y) →
        EdgeSpec E graph code result → result = unit := by
  obtain ⟨length, word, support, touched, _, pair, wordMap, _, touchedFinite, supportSpec, touchedSpec⟩ :=
    signedWord_touches_finitelyManyBlocks E model omegaSpec alphabetCart wordSpec disjoint
  refine ⟨touched, touchedFinite, ?_⟩
  intro block blockIn notTouched assigned values action graph result indicator valuesMap positive opposite
    actionSpec evaluation eval
  have identityOnSupport (g : M) (gIn : E g support) : EdgeSpec E assigned g unit := by
    have genIn := ((supportSpec g).mp gIn).1
    have notInBlock : ¬ E g block := fun h => notTouched ((touchedSpec block).mpr ⟨blockIn, g, gIn, h⟩)
    exact (indicator.2 g unit).mpr ⟨genIn, .inr ⟨notInBlock, rfl⟩⟩
  exact evaluation_identity_outside_generatorSupport E model omegaSpec signSpec alphabetCart inverseSpec
    group valuesMap positive opposite actionSpec evaluation pair wordMap supportSpec identityOnSupport eval

end OAI.PartitionConsistency.InternalBlockEvaluationSupport
