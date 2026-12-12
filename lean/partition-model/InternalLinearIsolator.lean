import InternalSingleTaggedFold
import InternalLinearMapLetters
import InternalScalarVectorCancellation
import InternalAlignedCombinationAddition
import InternalIndependentSubsets

/-! Isolating one coefficient of an internal finite linear relation. -/

namespace OAI.PartitionConsistency.InternalLinearIsolator

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalFunctionVectorSpace InternalFields InternalLinearBasis InternalProjectionLinearity
open InternalLinearMapZero InternalLinearMapLetters InternalScalarVectorCancellation InternalSingleTaggedFold
open InternalAlignedCombinationAddition InternalCombinationReordering InternalIndependentSubsets

variable {M : Type*} (E : M → M → Prop)

/-- A linear map that fixes one nonzero term and kills all other terms in a
finite linear relation forces that term's coefficient to vanish. -/
theorem isolator_forces_coefficient_zero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval operator n tags word code coefficients target targetIndex targetCoefficient : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (coeffMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2))
    (tagsInj : Realize E ![tags, n, generating] (injection 0 1 2))
    (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E code n word)
    (terms : ∀ i, E i n → ∃ scalar vector letter, EdgeSpec E coefficients i scalar ∧
      EdgeSpec E tags i vector ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter scalar vector)
    (zeroFold : WordFold E w alphabet eval vectors zero code zero)
    (targetIn : E target vectors) (targetNe : target ≠ zero)
    (fixed : EdgeSpec E operator target target)
    (kills : ∀ i vector, E i n → EdgeSpec E tags i vector → vector ≠ target → EdgeSpec E operator vector zero)
    (targetIndexIn : E targetIndex n) (targetTag : EdgeSpec E tags targetIndex target)
    (targetCoeff : EdgeSpec E coefficients targetIndex targetCoefficient) : targetCoefficient = scalarZero := by
  classical
  have coeffInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have tagsInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
    ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  obtain ⟨mapped, mappedCode, mappedMap, mappedPair, aligned, mappedFold⟩ :=
    exists_mappedCombinationFold E model omegaSpec hn field space setup linear wordMap pair zeroFold
      (linearMap_zero E model field space linear)
  obtain ⟨letterMap, letterMapSpec, letterSpec⟩ :=
    exists_scaledLetterMap E model setup.1 space.productCart space.actionMap
  obtain ⟨scaled, scaledCode, scaledMap, scaledPair, scaledEdges, scaledFold⟩ :=
    exists_scaledWordFold E model omegaSpec hn space.additiveGroup space.actionMap setup letterMapSpec letterSpec
      mappedMap mappedPair mappedFold
  have mappedInfo := (realize_mapsTo E ![mapped, n, alphabet] 0 1 2).mp mappedMap
  have scaledInfo := (realize_mapsTo E ![scaled, n, vectors] 0 1 2).mp scaledMap
  have term (i scalar vector value : M) (hi : E i n) (ec : EdgeSpec E coefficients i scalar)
      (ev : EdgeSpec E tags i vector) (es : EdgeSpec E scaled i value) :
      ∃ image, EdgeSpec E operator vector image ∧ StepValue E action scalar image value := by
    obtain ⟨scalar', vector', letter, ec', ev', el, letterPair⟩ := terms i hi
    obtain ⟨_, _, cu⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp coeffInfo.1).2 i hi
    obtain ⟨_, _, vu⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagsInfo.1).2 i hi
    have sameScalar := (cu scalar' ec').trans (cu scalar ec).symm
    have sameVector := (vu vector' ev').trans (vu vector ev).symm
    subst scalar'
    subst vector'
    obtain ⟨_, mappedLetter, mappedEdge, scaledLetterEdge⟩ := (scaledEdges i value).mp es
    obtain ⟨scalar', vector', image, inputPair, outputPair, opEdge⟩ := aligned i letter mappedLetter hi el mappedEdge
    obtain ⟨ea, ev⟩ := orderedPair_injective E inputPair letterPair
    subst scalar'
    subst vector'
    obtain ⟨_, s, u, pair', scale⟩ := (letterSpec mappedLetter value).mp scaledLetterEdge
    obtain ⟨es, eu⟩ := orderedPair_injective E pair' outputPair
    subst s
    subst u
    exact ⟨image, opEdge, scale⟩
  obtain ⟨targetValue, targetValueEdge, _⟩ :=
    ((realize_functionOn E ![scaled, n] 0 1).mp scaledInfo.1).2 targetIndex targetIndexIn
  obtain ⟨targetImage, targetImageEdge, targetScale⟩ :=
    term targetIndex targetCoefficient target targetValue targetIndexIn targetCoeff targetTag targetValueEdge
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  obtain ⟨_, _, opUnique⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 target targetIn
  have sameImage := (opUnique targetImage targetImageEdge).trans (opUnique target fixed).symm
  subst targetImage
  have otherZero (i vector value : M) (hi : E i n) (tag : EdgeSpec E tags i vector)
      (edge : EdgeSpec E scaled i value) (different : vector ≠ target) : value = zero := by
    obtain ⟨scalar, scalarEdge, _⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp coeffInfo.1).2 i hi
    obtain ⟨image, imageEdge, scale⟩ := term i scalar vector value hi scalarEdge tag edge
    have opZero := kills i vector hi tag different
    have vectorIn := edge_mem_domain E opInfo.1 imageEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 vector vectorIn
    have same := (unique image imageEdge).trans (unique zero opZero).symm
    subst image
    exact scalar_action_zero E model field space (coeffInfo.2 i scalar hi scalarEdge) scale
  have zeroEq := single_tagged_wordFold E model omegaSpec hn space.additiveGroup tagsInj scaledMap scaledPair
    scaledFold targetIndexIn targetTag targetValueEdge otherZero
  subst targetValue
  by_contra nonzero
  exact targetNe (nonzero_scalar_action_eq_zero E model field space
    (coeffInfo.2 targetIndex targetCoefficient targetIndexIn targetCoeff) nonzero targetIn targetScale)

/-- A family is independent when every member of every internally finite
injective list can be isolated by a linear endomorphism. -/
theorem independent_of_finite_isolators (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (sub : ∀ v, E v generating → E v vectors)
    (nonzero : ∀ v, E v generating → v ≠ zero)
    (isolators : ∀ n tags targetIndex target, E n w →
      Realize E ![tags, n, generating] (injection 0 1 2) → E targetIndex n → EdgeSpec E tags targetIndex target →
      ∃ operator, LinearMapSpec E scalars vectors add action operator ∧ EdgeSpec E operator target target ∧
        ∀ i vector, E i n → EdgeSpec E tags i vector → vector ≠ target → EdgeSpec E operator vector zero) :
    Independent E w scalars vectors generating scalarZero zero alphabet eval := by
  refine ⟨sub, ?_⟩
  intro code coefficients combination zeroFold i c coefficientEdge
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩ := combination
  have coeffInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have iIn := edge_mem_domain E coeffInfo.1 coefficientEdge
  have tagsInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
    ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  obtain ⟨target, tagEdge, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagsInfo.1).2 i iIn
  have targetGenerating := tagsInfo.2 i target iIn tagEdge
  obtain ⟨operator, linear, fixed, kills⟩ := isolators n tags i target hn tagsInj iIn tagEdge
  exact isolator_forces_coefficient_zero E model omegaSpec hn field space setup linear coeffMap tagsInj wordMap
    pair terms zeroFold (sub target targetGenerating) (nonzero target targetGenerating) fixed kills iIn tagEdge coefficientEdge

#print axioms isolator_forces_coefficient_zero
#print axioms independent_of_finite_isolators

end OAI.PartitionConsistency.InternalLinearIsolator
