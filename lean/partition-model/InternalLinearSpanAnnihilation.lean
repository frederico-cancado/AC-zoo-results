import InternalLinearMapLetters
import InternalMappedGroupFold
import InternalScalarVectorCancellation
import InternalLinearSpan

/-! Linear maps that kill generators kill their internal finite span. -/

namespace OAI.PartitionConsistency.InternalLinearSpanAnnihilation

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalLinearBasis InternalProjectionLinearity
open InternalFields InternalLinearMapLetters InternalMappedGroupFold InternalScalarVectorCancellation InternalLinearSpan

variable {M : Type*} (E : M → M → Prop)

/-- If a linear endomorphism sends every generator to zero, it sends every
vector in their internal finite span to zero. -/
theorem linearMap_kills_span (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval operator vector image : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (kills : ∀ b, E b generating → EdgeSpec E operator b zero)
    (spanned : Spanned E w scalars vectors generating zero alphabet eval vector)
    (imageEdge : EdgeSpec E operator vector image) : image = zero := by
  obtain ⟨code, coefficients, combination, fold⟩ := spanned
  obtain ⟨n, tags, word, hn, coefficientMap, tagsInj, wordMap, pair, terms⟩ := combination
  obtain ⟨mapped, mappedCode, mappedMap, mappedPair, aligned, mappedFold⟩ :=
    exists_mappedCombinationFold E model omegaSpec hn field space setup linear wordMap pair fold imageEdge
  have productEq : alphabet = product := model_extensionality E model fun p =>
    ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp setup.1 p).trans
      (((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart p).symm)
  subst product
  have actionStep (state letter result : M) : StepValue E eval state letter result ↔
      E state vectors ∧ E letter alphabet ∧ ∃ value, EdgeSpec E action letter value ∧ StepValue E add state value result := by
    rw [setup.2.2.2 state letter result]
    constructor
    · rintro ⟨hs, hl, scalar, v, scaled, letterPair, ⟨p, pPair, pEdge⟩, sum⟩
      have same := orderedPair_unique E model pPair letterPair
      exact ⟨hs, hl, scaled, same ▸ pEdge, sum⟩
    · rintro ⟨hs, hl, scaled, actionEdge, sum⟩
      obtain ⟨scalar, v, scalarIn, vIn, letterPair⟩ :=
        ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp setup.1 letter).mp hl
      exact ⟨hs, hl, scalar, v, scaled, letterPair, ⟨letter, letterPair, actionEdge⟩, sum⟩
  have valuesMap : Realize E ![action, alphabet, vectors] (mapsTo 0 1 2) := space.actionMap
  apply mappedFold_all_zero E model omegaSpec hn space.additiveGroup valuesMap actionStep mappedMap mappedPair
  · intro i letter value mappedEdge actionEdge
    have iIn := edge_mem_domain E ((realize_mapsTo E ![mapped, n, alphabet] 0 1 2).mp mappedMap).1 mappedEdge
    obtain ⟨oldLetter, oldEdge, _⟩ := ((realize_functionOn E ![word, n] 0 1).mp
      ((realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap).1).2 i iIn
    obtain ⟨scalar, b, mappedVector, oldPair, newPair, bImage⟩ := aligned i oldLetter letter iIn oldEdge mappedEdge
    obtain ⟨scalar', b', term, coeffEdge, tagEdge, termEdge, termPair⟩ := terms i iIn
    obtain ⟨_, _, oldUnique⟩ := ((realize_functionOn E ![word, n] 0 1).mp
      ((realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap).1).2 i iIn
    have sameLetter := (oldUnique term termEdge).trans (oldUnique oldLetter oldEdge).symm
    subst term
    obtain ⟨sameScalar, sameB⟩ := orderedPair_injective E termPair oldPair
    subst scalar'
    subst b'
    have tagMap := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
      ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
    have bIn := tagMap.2 i b iIn tagEdge
    have opOn := ((realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1).1
    have bVector := edge_mem_domain E opOn bImage
    obtain ⟨_, _, opUnique⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp opOn).2 b bVector
    have sameZero := (opUnique mappedVector bImage).trans (opUnique zero (kills b bIn)).symm
    have letterZero : OrderedPairSpec E letter scalar zero := sameZero ▸ newPair
    have letterIn := ((realize_mapsTo E ![mapped, n, alphabet] 0 1 2).mp mappedMap).2 i letter iIn mappedEdge
    obtain ⟨s, v, sIn, vIn, canonical⟩ := ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp setup.1 letter).mp letterIn
    obtain ⟨sameS, sameV⟩ := orderedPair_injective E canonical letterZero
    subst s
    subst v
    exact scalar_action_zero E model field space sIn ⟨letter, letterZero, actionEdge⟩
  · exact mappedFold

/-- A linear map has equal values on a vector and its projection when their
difference is spanned by generators killed by the map. -/
theorem linearMap_agrees_on_spanned_difference (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval operator original projected remainder originalImage projectedImage : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (kills : ∀ b, E b generating → EdgeSpec E operator b zero)
    (projectedIn : E projected vectors) (remainderIn : E remainder vectors)
    (sum : StepValue E add projected remainder original)
    (remainderSpan : Spanned E w scalars vectors generating zero alphabet eval remainder)
    (originalEdge : EdgeSpec E operator original originalImage)
    (projectedEdge : EdgeSpec E operator projected projectedImage) : originalImage = projectedImage := by
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  obtain ⟨remainderImage, remainderEdge, _⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2
    remainder remainderIn
  have zeroImage := linearMap_kills_span E model omegaSpec field space setup linear kills remainderSpan remainderEdge
  subst remainderImage
  have projectedImageIn := opInfo.2 projected projectedImage projectedIn projectedEdge
  have sumImage := (space.additiveGroup.2.2.2.2.1 projectedImage projectedImageIn).2
  exact linear.2.1 projected remainder original projectedImage zero originalImage projectedImage
    projectedIn remainderIn sum projectedEdge remainderEdge originalEdge sumImage

#print axioms linearMap_agrees_on_spanned_difference
#print axioms linearMap_kills_span

end OAI.PartitionConsistency.InternalLinearSpanAnnihilation
