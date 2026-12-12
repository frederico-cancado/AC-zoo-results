import InternalLinearMapLetters
import InternalIndependentPivotDisjoint
import InternalCoordinateTags
import InternalPivotEliminationInjective

/-! Linear maps injective on an independent span preserve independence. -/

namespace OAI.PartitionConsistency.InternalInjectiveLinearImage

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordInduction InternalWordFold InternalZeroWordFold InternalFunctionVectorSpace
open InternalLinearBasis InternalIndependentSubsets InternalLinearSpan InternalGeneratorCombination
open InternalProjectionLinearity InternalLinearMapZero InternalLinearMapFold InternalIndexedCombination
open InternalBasisCoordinateScaling InternalCoordinateTags InternalPivotEliminationInjective

variable {M : Type*} (E : M → M → Prop)

/-- The image of an independent family under a linear endomorphism that
is injective on its span is independent. -/
theorem independent_image_of_injective_on_span (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval operator : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (injectiveOnSpan : ∀ x y image, Spanned E w scalars vectors generating zero alphabet eval x →
      Spanned E w scalars vectors generating zero alphabet eval y → EdgeSpec E operator x image →
      EdgeSpec E operator y image → x = y) :
    ∃ image, (∀ v, E v image ↔ ∃ x, E x generating ∧ EdgeSpec E operator x v) ∧
      Independent E w scalars vectors image scalarZero zero alphabet eval := by
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  have generatorSpan (v : M) (hv : E v generating) : Spanned E w scalars vectors generating zero alphabet eval v := by
    obtain ⟨_, ⟨code, graph, fold⟩, _, _, _⟩ :=
      generator_has_oneHotCoefficients E model omegaSpec field space setup independent.1 hv
    obtain ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, _⟩ := graph
    exact ⟨code, coefficients, ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩, fold⟩
  obtain ⟨restricted, restrictedOn, restrictedEdges⟩ :=
    exists_graphRestriction E model opInfo.1 independent.1
  have restrictedMap : Realize E ![restricted, generating, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![restricted, generating, vectors] 0 1 2).mpr ⟨restrictedOn, ?_⟩
    intro x y hx edge
    exact opInfo.2 x y (independent.1 x hx) ((restrictedEdges x y).mp edge).2
  have restrictedInj : Realize E ![restricted, generating, vectors] (injection 0 1 2) := by
    refine (realize_injection E ![restricted, generating, vectors] 0 1 2).mpr ⟨restrictedMap, ?_⟩
    intro x y image hx hy ex ey
    exact injectiveOnSpan x y image (generatorSpan x hx) (generatorSpan y hy)
      ((restrictedEdges x image).mp ex).2 ((restrictedEdges y image).mp ey).2
  obtain ⟨image, inverse, imageRaw, inverseInj, inverseEdges⟩ := exists_injectionImageInverse E model restrictedInj
  have imageSpec (v : M) : E v image ↔ ∃ x, E x generating ∧ EdgeSpec E operator x v := by
    constructor
    · intro hv
      obtain ⟨x, hx, edge⟩ := (imageRaw v).mp hv
      exact ⟨x, hx, ((restrictedEdges x v).mp edge).2⟩
    · rintro ⟨x, hx, edge⟩
      exact (imageRaw v).mpr ⟨x, hx, (restrictedEdges x v).mpr ⟨hx, edge⟩⟩
  have imageSub (v : M) (hv : E v image) : E v vectors := by
    obtain ⟨x, hx, edge⟩ := (imageSpec v).mp hv
    exact opInfo.2 x v (independent.1 x hx) edge
  have invInfo := (realize_injection E ![inverse, image, generating] 0 1 2).mp inverseInj
  have invMap := (realize_mapsTo E ![inverse, image, generating] 0 1 2).mp invInfo.1
  refine ⟨image, imageSpec, imageSub, ?_⟩
  intro code coefficients combination zeroFold targetIndex targetCoefficient coefficientEdge
  obtain ⟨n, imageTags, word, hn, coeffMap, imageTagsInj, wordMap, pair, _, wordEdges⟩ :=
    combination_wordEdges E model combination
  have imageTagInfo := (realize_injection E ![imageTags, n, image] 0 1 2).mp imageTagsInj
  obtain ⟨originalTags, originalMap, originalEdges⟩ := exists_composition E model imageTagInfo.1 invInfo.1
  have originalInj : Realize E ![originalTags, n, generating] (injection 0 1 2) := by
    refine (realize_injection E ![originalTags, n, generating] 0 1 2).mpr ⟨originalMap, ?_⟩
    intro i j v hi hj ei ej
    obtain ⟨_, ui, imageI, invI⟩ := (originalEdges i v).mp ei
    obtain ⟨_, uj, imageJ, invJ⟩ := (originalEdges j v).mp ej
    have uiIn := ((realize_mapsTo E ![imageTags, n, image] 0 1 2).mp imageTagInfo.1).2 i ui hi imageI
    have ujIn := ((realize_mapsTo E ![imageTags, n, image] 0 1 2).mp imageTagInfo.1).2 j uj hj imageJ
    have same := invInfo.2 ui uj v uiIn ujIn invI invJ
    subst uj
    exact imageTagInfo.2 i j ui hi hj imageI imageJ
  obtain ⟨originalCode, originalWord, originalCombination, originalPair, originalWordMap, originalWordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 independent.1 originalInj coeffMap
  have codeSpec := (realize_wordCode E ![w, alphabet, originalCode] 0 1 2).mpr
    ⟨n, hn, originalWord, originalWordMap, originalPair⟩
  obtain ⟨value, ⟨_, valueFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 codeSpec
  have originalFold := (realize_wordFold E ![w, alphabet, eval, vectors, zero, originalCode, value] 0 1 2 3 4 5 6).mp valueFold
  have coeffInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have imageTagsInfo := (realize_mapsTo E ![imageTags, n, image] 0 1 2).mp imageTagInfo.1
  have aligned (i a b : M) (hi : E i n) (ea : EdgeSpec E originalWord i a) (eb : EdgeSpec E word i b) :
      ∃ scalar v u, OrderedPairSpec E a scalar v ∧ OrderedPairSpec E b scalar u ∧ EdgeSpec E operator v u := by
    obtain ⟨_, scalar, v, sc, vt, ap⟩ := (originalWordEdges i a).mp ea
    obtain ⟨_, scalar', u, sc', ut, bp⟩ := (wordEdges i b).mp eb
    obtain ⟨_, _, coeffUnique⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp coeffInfo.1).2 i hi
    have sameScalar := (coeffUnique scalar' sc').trans (coeffUnique scalar sc).symm
    subst scalar'
    obtain ⟨_, u', ut', inv⟩ := (originalEdges i v).mp vt
    obtain ⟨_, _, tagUnique⟩ := ((realize_functionOn E ![imageTags, n] 0 1).mp imageTagsInfo.1).2 i hi
    have sameImage := (tagUnique u' ut').trans (tagUnique u ut).symm
    subst u'
    obtain ⟨_, _, restrictedEdge⟩ := (inverseEdges u v).mp inv
    exact ⟨scalar, v, u, ap, bp, ((restrictedEdges v u).mp restrictedEdge).2⟩
  have imageZero := linearMap_preserves_alignedFold E model omegaSpec field space setup linear originalPair pair originalFold zeroFold aligned
  have valueSpan : Spanned E w scalars vectors generating zero alphabet eval value :=
    ⟨originalCode, coefficients, originalCombination, originalFold⟩
  have zeroSpan := spanned_zero E model (generating := generating) omegaSpec setup space.additiveGroup.1
  have sameZero := injectiveOnSpan value zero zero valueSpan zeroSpan imageZero (linearMap_zero E model field space linear)
  have originalZero : WordFold E w alphabet eval vectors zero originalCode zero := sameZero ▸ originalFold
  exact independent.2 originalCode coefficients originalCombination originalZero targetIndex targetCoefficient coefficientEdge

/-- Removing a pivot from an independent family and applying a linear map
whose kernel is contained in its line leaves an independent image. -/
theorem independent_image_after_pivotElimination (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval other pivot elimination : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (otherSub : ∀ v, E v other → E v generating)
    (pivotIn : E pivot generating) (pivotOutside : ¬ E pivot other)
    (linear : LinearMapSpec E scalars vectors add action elimination)
    (kernelLine : ∀ x, E x vectors → EdgeSpec E elimination x zero → ∃ coefficient, E coefficient scalars ∧
      StepValue E action coefficient pivot x) :
    ∃ image, (∀ v, E v image ↔ ∃ x, E x other ∧ EdgeSpec E elimination x v) ∧
      Independent E w scalars vectors image scalarZero zero alphabet eval := by
  apply independent_image_of_injective_on_span E model omegaSpec field space setup (independent_subset E independent otherSub) linear
  intro x y result xSpan ySpan xEdge yEdge
  exact pivotKernel_injective_on_otherSpan E model omegaSpec field space setup independent otherSub pivotIn pivotOutside
    linear kernelLine xSpan ySpan xEdge yEdge

#print axioms independent_image_of_injective_on_span
#print axioms independent_image_after_pivotElimination

end OAI.PartitionConsistency.InternalInjectiveLinearImage
