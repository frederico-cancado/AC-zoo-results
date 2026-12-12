import InternalMinimalDependentDeletion
import InternalLinearKernelDependence
import InternalLinearMapLetters
import InternalBasisNonzero
import InternalIndependentSpanCoordinates
import InternalBasisSpanSupport
import InternalIndependentCoefficientLaws
import InternalScalarVectorCancellation
import InternalFiniteRankFormula

/-! Independent images force a trivial kernel on the generators' span. -/

namespace OAI.PartitionConsistency.InternalIndependentImageKernel

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalLinearBasis InternalFunctionVectorSpace InternalLinearSpan
open InternalIndependentSubsets InternalProjectionLinearity InternalLinearMapLetters InternalBasisNonzero
open InternalOrdinalRecursion InternalCoordinateTags InternalBasisCoordinates InternalIndependentSpanCoordinates InternalBasisSpanSupport InternalFunctionSpaces
open InternalIndependentCoefficientLaws InternalScalarVectorCancellation InternalZeroWordFold InternalLinearMapZero
open InternalBasisCoordinateUniqueness InternalCombinationCodeUnique InternalSubspaceCosets InternalLinearKernelDependence InternalLeastDependentSubset InternalFiniteRankFormula

variable {M : Type*} (E : M → M → Prop)

/-- If a linear map is injective on a generating set and its image is
independent, the map has no nonzero kernel vector in the generators' span. -/
theorem kernel_zero_of_independent_image (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval operator restricted image vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (restrictedInj : Realize E ![restricted, generating, image] (injection 0 1 2))
    (restrictedSpec : ∀ v u, EdgeSpec E restricted v u ↔ E v generating ∧ EdgeSpec E operator v u)
    (imageIndependent : Independent E w scalars vectors image scalarZero zero alphabet eval)
    (span : Spanned E w scalars vectors generating zero alphabet eval vector)
    (kernel : EdgeSpec E operator vector zero) : vector = zero := by
  have spanCopy := span
  obtain ⟨code, coefficients, combination, fold⟩ := spanCopy
  have combinationCopy := combination
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩ := combinationCopy
  have tagsInfo := (realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj
  have restrictionInfo := (realize_injection E ![restricted, generating, image] 0 1 2).mp restrictedInj
  obtain ⟨mappedTags, mappedTagsMap, mappedTagsSpec⟩ := exists_composition E model tagsInfo.1 restrictionInfo.1
  have mappedTagsInj : Realize E ![mappedTags, n, image] (injection 0 1 2) := by
    refine (realize_injection E ![mappedTags, n, image] 0 1 2).mpr ⟨mappedTagsMap, ?_⟩
    intro i j u hi hj ei ej
    obtain ⟨_, vi, tagI, viEdge⟩ := (mappedTagsSpec i u).mp ei
    obtain ⟨_, vj, tagJ, vjEdge⟩ := (mappedTagsSpec j u).mp ej
    have tagsMap := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp tagsInfo.1
    have viIn := tagsMap.2 i vi hi tagI
    have vjIn := tagsMap.2 j vj hj tagJ
    have same := restrictionInfo.2 vi vj u viIn vjIn viEdge vjEdge
    subst vj
    exact tagsInfo.2 i j vi hi hj tagI tagJ
  obtain ⟨mappedWord, mappedCode, mappedWordMap, mappedPair, aligned, mappedFold⟩ :=
    exists_mappedCombinationFold E model omegaSpec hn field space setup linear wordMap pair fold kernel
  have mappedTerms (i : M) (hi : E i n) : ∃ scalar u letter, EdgeSpec E coefficients i scalar ∧
      EdgeSpec E mappedTags i u ∧ EdgeSpec E mappedWord i letter ∧ OrderedPairSpec E letter scalar u := by
    obtain ⟨scalar, v, oldLetter, coeffEdge, tagEdge, oldEdge, oldPair⟩ := terms i hi
    obtain ⟨letter, letterEdge, _⟩ := ((realize_functionOn E ![mappedWord, n] 0 1).mp
      ((realize_mapsTo E ![mappedWord, n, alphabet] 0 1 2).mp mappedWordMap).1).2 i hi
    obtain ⟨scalar', v', u, oldPair', newPair, opEdge⟩ := aligned i oldLetter letter hi oldEdge letterEdge
    obtain ⟨sameScalar, sameVector⟩ := orderedPair_injective E oldPair' oldPair
    subst scalar'
    subst v'
    have vIn := ((realize_mapsTo E ![tags, n, generating] 0 1 2).mp tagsInfo.1).2 i v hi tagEdge
    have restrictedEdge := (restrictedSpec v u).mpr ⟨vIn, opEdge⟩
    exact ⟨scalar, u, letter, coeffEdge, (mappedTagsSpec i u).mpr ⟨hi, v, tagEdge, restrictedEdge⟩,
      letterEdge, newPair⟩
  have imageCombination : Combination E w scalars image alphabet mappedCode coefficients :=
    ⟨n, mappedTags, mappedWord, hn, coeffMap, mappedTagsInj, mappedWordMap, mappedPair, mappedTerms⟩
  apply combination_allZero_value E model omegaSpec field space setup combination fold
  intro i a edge
  exact imageIndependent.2 mappedCode coefficients imageCombination mappedFold i a edge

/-- Transport the independent projected family on an index subset back to
the corresponding original generators, retaining the actual operator graph. -/
theorem exists_restrictedGeneratorProjection (model : Models E ZF)
    {theta reduced vectors original operator projected restricted image : M}
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (reducedSub : ∀ i, E i reduced → E i theta)
    (projectedSpec : ∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
      EdgeSpec E original i u ∧ EdgeSpec E operator u v)
    (history : History E projected reduced restricted)
    (restrictedInj : Realize E ![restricted, reduced, image] (injection 0 1 2)) :
    ∃ generating map,
      (∀ v, E v generating ↔ ∃ i, E i reduced ∧ EdgeSpec E original i v) ∧
      Realize E ![map, generating, image] (injection 0 1 2) ∧
      ∀ v u, EdgeSpec E map v u ↔ E v generating ∧ EdgeSpec E operator v u := by
  have originalInfo := (realize_injection E ![original, theta, vectors] 0 1 2).mp originalInj
  have originalMap := (realize_mapsTo E ![original, theta, vectors] 0 1 2).mp originalInfo.1
  obtain ⟨originalRestricted, originalOn, originalSpec⟩ := exists_graphRestriction E model originalMap.1 reducedSub
  have originalRestrictedMap : Realize E ![originalRestricted, reduced, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![originalRestricted, reduced, vectors] 0 1 2).mpr ⟨originalOn, ?_⟩
    intro i v hi edge
    exact originalMap.2 i v (reducedSub i hi) ((originalSpec i v).mp edge).2
  have originalRestrictedInj : Realize E ![originalRestricted, reduced, vectors] (injection 0 1 2) := by
    refine (realize_injection E ![originalRestricted, reduced, vectors] 0 1 2).mpr ⟨originalRestrictedMap, ?_⟩
    intro i j v hi hj iv jv
    exact originalInfo.2 i j v (reducedSub i hi) (reducedSub j hj) ((originalSpec i v).mp iv).2 ((originalSpec j v).mp jv).2
  obtain ⟨generating, inverse, generatingRaw, inverseInj, inverseSpec⟩ :=
    exists_injectionImageInverse E model originalRestrictedInj
  have generatingSpec (v : M) : E v generating ↔ ∃ i, E i reduced ∧ EdgeSpec E original i v := by
    rw [generatingRaw v]
    constructor
    · rintro ⟨i, hi, edge⟩
      exact ⟨i, hi, ((originalSpec i v).mp edge).2⟩
    · rintro ⟨i, hi, edge⟩
      exact ⟨i, hi, (originalSpec i v).mpr ⟨hi, edge⟩⟩
  have inverseMap := ((realize_injection E ![inverse, generating, reduced] 0 1 2).mp inverseInj).1
  have restrictedMap := ((realize_injection E ![restricted, reduced, image] 0 1 2).mp restrictedInj).1
  obtain ⟨map, mapMap, mapEdges⟩ := exists_composition E model inverseMap restrictedMap
  have mapInj' : Realize E ![map, generating, image] (injection 0 1 2) := by
    refine (realize_injection E ![map, generating, image] 0 1 2).mpr ⟨mapMap, ?_⟩
    intro v z u hv hz vu zu
    obtain ⟨_, i, vi, iu⟩ := (mapEdges v u).mp vu
    obtain ⟨_, j, zj, ju⟩ := (mapEdges z u).mp zu
    have inverseInfo := (realize_injection E ![inverse, generating, reduced] 0 1 2).mp inverseInj
    have restrictedInfo := (realize_injection E ![restricted, reduced, image] 0 1 2).mp restrictedInj
    have inverseMapInfo := (realize_mapsTo E ![inverse, generating, reduced] 0 1 2).mp inverseInfo.1
    have iIn := inverseMapInfo.2 v i hv vi
    have jIn := inverseMapInfo.2 z j hz zj
    have same := restrictedInfo.2 i j u iIn jIn iu ju
    subst j
    exact inverseInfo.2 v z i hv hz vi zj
  refine ⟨generating, map, generatingSpec, mapInj', ?_⟩
  intro v u
  rw [mapEdges]
  constructor
  · rintro ⟨vIn, i, vi, iu⟩
    obtain ⟨_, iIn, restrictedOriginal⟩ := (inverseSpec v i).mp vi
    have originalEdge := ((originalSpec i v).mp restrictedOriginal).2
    have projectedEdge := ((history.2 i u).mp iu).2
    obtain ⟨_, other, io, otherOp⟩ := (projectedSpec i u).mp projectedEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![original, theta] 0 1).mp originalMap.1).2 i (reducedSub i iIn)
    have same := (unique other io).trans (unique v originalEdge).symm
    exact ⟨vIn, same ▸ otherOp⟩
  · rintro ⟨vIn, opEdge⟩
    obtain ⟨i, iIn, originalEdge⟩ := (generatingSpec v).mp vIn
    have inverseEdge := (inverseSpec v i).mpr ⟨vIn, iIn, (originalSpec i v).mpr ⟨iIn, originalEdge⟩⟩
    have projectedEdge := (projectedSpec i u).mpr ⟨reducedSub i iIn, v, originalEdge, opEdge⟩
    exact ⟨vIn, i, inverseEdge, (history.2 i u).mpr ⟨iIn, projectedEdge⟩⟩

/-- In a nonzero kernel vector on a minimally dependent indexed family,
the coefficient at the deleted pivot generator is nonzero. -/
theorem kernel_pivotCoefficient_ne_zero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      theta chosen point reduced original operator projected restricted image generating
      alphabet evalProduct eval vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (chosenSub : ∀ i, E i chosen → E i theta) (pointIn : E point chosen)
    (reducedSpec : ∀ i, E i reduced ↔ E i chosen ∧ i ≠ point)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (generatingSpec : ∀ v, E v generating ↔ ∃ i, E i chosen ∧ EdgeSpec E original i v)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (projectedSpec : ∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
      EdgeSpec E original i u ∧ EdgeSpec E operator u v)
    (history : History E projected reduced restricted)
    (restrictedInj : Realize E ![restricted, reduced, image] (injection 0 1 2))
    (imageIndependent : Independent E w scalars vectors image scalarZero zero alphabet eval)
    (span : Spanned E w scalars vectors generating zero alphabet eval vector)
    (nonzero : vector ≠ zero) (kernel : EdgeSpec E operator vector zero) :
    ∃ pivot graph coefficient, EdgeSpec E original point pivot ∧
      VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph ∧
      EdgeSpec E graph pivot coefficient ∧ E coefficient scalars ∧ coefficient ≠ scalarZero := by
  classical
  have originalInfo := (realize_injection E ![original, theta, vectors] 0 1 2).mp originalInj
  have originalMap := (realize_mapsTo E ![original, theta, vectors] 0 1 2).mp originalInfo.1
  obtain ⟨pivot, pivotEdge, pivotUnique⟩ := ((realize_functionOn E ![original, theta] 0 1).mp originalMap.1).2
    point (chosenSub point pointIn)
  have pivotIn : E pivot generating := (generatingSpec pivot).mpr ⟨point, pointIn, pivotEdge⟩
  obtain ⟨graph, ⟨graphSpec, graphMap, support, supportFinite, supportSpec⟩, _⟩ :=
    existsUnique_spanCoefficientGraph E model omegaSpec field space setup independent span
  have graphInfo := (realize_mapsTo E ![graph, generating, scalars] 0 1 2).mp graphMap
  obtain ⟨coefficient, coeffEdge, _⟩ := ((realize_functionOn E ![graph, generating] 0 1).mp graphInfo.1).2 pivot pivotIn
  have coefficientIn := graphInfo.2 pivot coefficient pivotIn coeffEdge
  have reducedSub (i : M) (hi : E i reduced) : E i theta := chosenSub i ((reducedSpec i).mp hi).1
  obtain ⟨other, restrictedOperator, otherSpec, opInj, opSpec⟩ :=
    exists_restrictedGeneratorProjection E model originalInj reducedSub projectedSpec history restrictedInj
  have pivotNonzero : coefficient ≠ scalarZero := by
    intro coefficientZero
    have supportSub (b : M) (hb : E b support) : E b other := by
      obtain ⟨bIn, a, bEdge, aNonzero⟩ := (supportSpec b).mp hb
      obtain ⟨i, iChosen, originalEdge⟩ := (generatingSpec b).mp bIn
      by_cases iPoint : i = point
      · subst i
        have same := (pivotUnique b originalEdge).trans (pivotUnique pivot pivotEdge).symm
        subst b
        obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![graph, generating] 0 1).mp graphInfo.1).2 pivot pivotIn
        have aEq := (unique a bEdge).trans (unique coefficient coeffEdge).symm
        exact (aNonzero (aEq.trans coefficientZero)).elim
      · exact (otherSpec b).mpr ⟨i, (reducedSpec i).mpr ⟨iChosen, iPoint⟩, originalEdge⟩
    have otherSpan := basisSupported_spanned E model omegaSpec field space setup independent.1 graphSpec graphMap
      supportFinite supportSpec supportSub
    exact nonzero (kernel_zero_of_independent_image E model omegaSpec field space setup linear opInj opSpec
      imageIndependent otherSpan kernel)
  exact ⟨pivot, graph, coefficient, pivotEdge, graphSpec, coeffEdge, coefficientIn, pivotNonzero⟩

/-- Every coefficient graph of a nonzero kernel vector has nonzero value
at the chosen pivot. -/
theorem kernel_pivotCoefficient_ne_zero_of_graph (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      theta chosen point reduced original operator projected restricted image generating
      alphabet evalProduct eval vector pivot graph coefficient : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (chosenSub : ∀ i, E i chosen → E i theta) (pointIn : E point chosen)
    (reducedSpec : ∀ i, E i reduced ↔ E i chosen ∧ i ≠ point)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (generatingSpec : ∀ v, E v generating ↔ ∃ i, E i chosen ∧ EdgeSpec E original i v)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (projectedSpec : ∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
      EdgeSpec E original i u ∧ EdgeSpec E operator u v)
    (history : History E projected reduced restricted)
    (restrictedInj : Realize E ![restricted, reduced, image] (injection 0 1 2))
    (imageIndependent : Independent E w scalars vectors image scalarZero zero alphabet eval)
    (span : Spanned E w scalars vectors generating zero alphabet eval vector)
    (nonzero : vector ≠ zero) (kernel : EdgeSpec E operator vector zero)
    (pivotEdge : EdgeSpec E original point pivot)
    (graphSpec : VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph)
    (coefficientEdge : EdgeSpec E graph pivot coefficient) : coefficient ≠ scalarZero := by
  obtain ⟨otherPivot, otherGraph, otherCoeff, otherPivotEdge, otherSpec, otherEdge, _, nonzeroCoeff⟩ :=
    kernel_pivotCoefficient_ne_zero E model omegaSpec field space setup chosenSub pointIn reducedSpec originalInj
      generatingSpec independent linear projectedSpec history restrictedInj imageIndependent span nonzero kernel
  have originalOn := ((realize_mapsTo E ![original, theta, vectors] 0 1 2).mp
    ((realize_injection E ![original, theta, vectors] 0 1 2).mp originalInj).1).1
  obtain ⟨_, _, pivotUnique⟩ := ((realize_functionOn E ![original, theta] 0 1).mp originalOn).2 point (chosenSub point pointIn)
  have samePivot := (pivotUnique otherPivot otherPivotEdge).trans (pivotUnique pivot pivotEdge).symm
  subst otherPivot
  obtain ⟨code, graphComb, graphFold⟩ := graphSpec
  obtain ⟨otherCode, otherComb, otherFold⟩ := otherSpec
  have sameGraph := basisCombinationGraph_unique_of_independent E model omegaSpec field space setup independent.1 independent.2
    otherComb graphComb otherFold graphFold
  subst otherGraph
  obtain ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩ := graphComb
  have graphOn := assignment.1
  have pivotIn := (generatingSpec pivot).mpr ⟨point, pointIn, pivotEdge⟩
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![graph, generating] 0 1).mp graphOn).2 pivot pivotIn
  have sameCoefficient := (unique otherCoeff otherEdge).trans (unique coefficient coefficientEdge).symm
  exact sameCoefficient ▸ nonzeroCoeff

#print axioms kernel_pivotCoefficient_ne_zero_of_graph

/-- A nonzero kernel vector with a nonzero coordinate can be scaled so that
that coordinate is one, while remaining nonzero and in the kernel. -/
theorem normalize_kernel_at_coordinate (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval operator vector pivot graph coefficient : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (span : Spanned E w scalars vectors generating zero alphabet eval vector)
    (vectorNonzero : vector ≠ zero) (kernel : EdgeSpec E operator vector zero)
    (pivotIn : E pivot generating)
    (graphSpec : VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph)
    (coefficientEdge : EdgeSpec E graph pivot coefficient)
    (coefficientIn : E coefficient scalars) (coefficientNonzero : coefficient ≠ scalarZero) :
    ∃ normalized normalizedGraph,
      Spanned E w scalars vectors generating zero alphabet eval normalized ∧ normalized ≠ zero ∧
      EdgeSpec E operator normalized zero ∧
      VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval normalized normalizedGraph ∧
      EdgeSpec E normalizedGraph pivot one := by
  have spanCopy := span
  obtain ⟨_, _, _, fold⟩ := spanCopy
  have vectorIn := wordFold_result_mem E fold
  obtain ⟨inverse, inverseIn, inverseStep⟩ := field.inverse coefficient coefficientIn coefficientNonzero
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have inverseNonzero : inverse ≠ scalarZero := by
    intro equal
    subst inverse
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap coefficientIn field.scalarLaws.addGroup.1
    have oneEqZero := (unique one ⟨field.scalarLaws.oneIn, inverseStep⟩).trans
      (unique scalarZero ⟨field.scalarLaws.addGroup.1, field.scalarLaws.zeroAbsorbs coefficient coefficientIn⟩).symm
    exact field.distinct oneEqZero.symm
  have actionValue (a x : M) (aIn : E a scalars) (xIn : E x vectors) :
      ∃ y, E y vectors ∧ StepValue E action a x y := by
    obtain ⟨p, pair⟩ := orderedPair_exists E model a x
    have pIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart p).mpr ⟨a, x, aIn, xIn, pair⟩
    have info := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
    obtain ⟨y, edge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp info.1).2 p pIn
    exact ⟨y, info.2 p y pIn edge, p, pair, edge⟩
  obtain ⟨normalized, normalizedIn, scale⟩ := actionValue inverse vector inverseIn vectorIn
  have normalizedSpan := spanned_scale E model omegaSpec field space setup independent.1 inverseIn span scale
  have normalizedNonzero : normalized ≠ zero := by
    intro equal
    subst normalized
    exact vectorNonzero (nonzero_scalar_action_eq_zero E model field space inverseIn inverseNonzero vectorIn scale)
  obtain ⟨zeroValue, _, zeroScale⟩ := actionValue inverse zero inverseIn space.additiveGroup.1
  have zeroEq := scalar_action_zero E model field space inverseIn zeroScale
  subst zeroValue
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  obtain ⟨normalizedImage, normalizedEdge, _⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2
    normalized normalizedIn
  have imageEq := linear.2.2 inverse vector normalized zero normalizedImage zero inverseIn vectorIn scale kernel normalizedEdge zeroScale
  subst normalizedImage
  obtain ⟨normalizedGraph, ⟨normalizedSpec, normalizedMap, _⟩, _⟩ :=
    existsUnique_spanCoefficientGraph E model omegaSpec field space setup independent normalizedSpan
  have normInfo := (realize_mapsTo E ![normalizedGraph, generating, scalars] 0 1 2).mp normalizedMap
  obtain ⟨result, resultEdge, _⟩ := ((realize_functionOn E ![normalizedGraph, generating] 0 1).mp normInfo.1).2 pivot pivotIn
  have scaledCoeff := independentCoefficientGraph_scale E model omegaSpec field space setup independent.1 independent.2
    inverseIn pivotIn graphSpec normalizedSpec scale coefficientEdge resultEdge
  have oneEq := field.mulComm coefficient inverse one result coefficientIn inverseIn inverseStep scaledCoeff
  subst result
  exact ⟨normalized, normalizedGraph, normalizedSpan, normalizedNonzero, normalizedEdge, normalizedSpec, resultEdge⟩

theorem normalized_kernel_unique (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      theta chosen point reduced original operator projected restricted image generating
      alphabet evalProduct eval x y pivot graphX graphY : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (chosenSub : ∀ i, E i chosen → E i theta) (pointIn : E point chosen)
    (reducedSpec : ∀ i, E i reduced ↔ E i chosen ∧ i ≠ point)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (generatingSpec : ∀ v, E v generating ↔ ∃ i, E i chosen ∧ EdgeSpec E original i v)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (projectedSpec : ∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
      EdgeSpec E original i u ∧ EdgeSpec E operator u v)
    (history : History E projected reduced restricted)
    (restrictedInj : Realize E ![restricted, reduced, image] (injection 0 1 2))
    (imageIndependent : Independent E w scalars vectors image scalarZero zero alphabet eval)
    (xSpan : Spanned E w scalars vectors generating zero alphabet eval x)
    (ySpan : Spanned E w scalars vectors generating zero alphabet eval y)
    (xKernel : EdgeSpec E operator x zero) (yKernel : EdgeSpec E operator y zero)
    (pivotEdge : EdgeSpec E original point pivot)
    (xGraph : VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval x graphX)
    (yGraph : VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval y graphY)
    (xOne : EdgeSpec E graphX pivot one) (yOne : EdgeSpec E graphY pivot one) : x = y := by
  classical
  obtain ⟨spanSet, subspace, spanSpec⟩ := exists_linearSpanSubspace E model omegaSpec field space setup independent.1
  have xSpanCopy := xSpan
  have ySpanCopy := ySpan
  obtain ⟨_, _, _, xFold⟩ := xSpanCopy
  obtain ⟨_, _, _, yFold⟩ := ySpanCopy
  have xIn := wordFold_result_mem E xFold
  have yIn := wordFold_result_mem E yFold
  have xSub := (spanSpec x).mpr ⟨xIn, xSpan⟩
  have ySub := (spanSpec y).mpr ⟨yIn, ySpan⟩
  obtain ⟨negative, negativeSub, yNegative, negativeY⟩ := subspace.inverseClosed y ySub
  have negativeIn := subspace.subset negative negativeSub
  have vectorCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨difference, ⟨differenceIn, differenceStep⟩, _⟩ :=
    existsUnique_stepValue E model vectorCart space.additiveGroup.2.2.1 xIn negativeIn
  have differenceSub := subspace.addClosed x negative difference xSub negativeSub differenceStep
  have differenceSpan := ((spanSpec difference).mp differenceSub).2
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  obtain ⟨negativeImage, negativeEdge, _⟩ :=
    ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 negative negativeIn
  have negativeImageIn := opInfo.2 negative negativeImage negativeIn negativeEdge
  have zeroEdge := linearMap_zero E model field space linear
  have negativeImageEq := linear.2.1 y negative zero zero negativeImage zero negativeImage yIn negativeIn yNegative
    yKernel negativeEdge zeroEdge (space.additiveGroup.2.2.2.2.1 negativeImage negativeImageIn).1
  subst negativeImage
  obtain ⟨differenceImage, differenceEdge, _⟩ :=
    ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 difference differenceIn
  have differenceImageEq := linear.2.1 x negative difference zero zero differenceImage zero xIn negativeIn
    differenceStep xKernel negativeEdge differenceEdge (space.additiveGroup.2.2.2.2.1 zero space.additiveGroup.1).1
  subst differenceImage
  obtain ⟨right, ⟨_, rightStep⟩, _⟩ :=
    existsUnique_stepValue E model vectorCart space.additiveGroup.2.2.1 differenceIn yIn
  have rightEq := space.additiveGroup.2.2.2.1 x negative y difference zero right x xIn negativeIn yIn
    differenceStep negativeY rightStep (space.additiveGroup.2.2.2.2.1 x xIn).2
  subst right
  obtain ⟨differenceGraph, ⟨differenceSpec, differenceMap, _⟩, _⟩ :=
    existsUnique_spanCoefficientGraph E model omegaSpec field space setup independent differenceSpan
  have pivotIn := (generatingSpec pivot).mpr ⟨point, pointIn, pivotEdge⟩
  have graphInfo := (realize_mapsTo E ![differenceGraph, generating, scalars] 0 1 2).mp differenceMap
  obtain ⟨c, cEdge, _⟩ := ((realize_functionOn E ![differenceGraph, generating] 0 1).mp graphInfo.1).2 pivot pivotIn
  have cIn := graphInfo.2 pivot c pivotIn cEdge
  have coefficientSum := independentCoefficientGraph_add E model omegaSpec field space setup independent.1 independent.2
    differenceSpec yGraph xGraph rightStep pivotIn cEdge yOne xOne
  obtain ⟨negativeOne, negativeOneIn, oneNegative, _⟩ := field.scalarLaws.addGroup.2.2.2.2.2 one field.scalarLaws.oneIn
  have coeffZeroEq := field.scalarLaws.addGroup.2.2.2.1 c one negativeOne one scalarZero scalarZero c cIn
    field.scalarLaws.oneIn negativeOneIn coefficientSum oneNegative oneNegative
    (field.scalarLaws.addGroup.2.2.2.2.1 c cIn).2
  have cZero : c = scalarZero := coeffZeroEq.symm
  have differenceZero : difference = zero := by
    by_contra nonzero
    have coefficientNonzero := kernel_pivotCoefficient_ne_zero_of_graph E model omegaSpec field space setup
      chosenSub pointIn reducedSpec originalInj generatingSpec independent linear projectedSpec history restrictedInj
      imageIndependent differenceSpan nonzero differenceEdge pivotEdge differenceSpec cEdge
    exact coefficientNonzero cZero
  subst difference
  have equal := space.additiveGroup.2.2.2.1 x negative y zero zero y x xIn negativeIn yIn
    differenceStep negativeY (space.additiveGroup.2.2.2.2.1 y yIn).1 (space.additiveGroup.2.2.2.2.1 x xIn).2
  exact equal.symm

#print axioms normalized_kernel_unique

theorem existsUnique_normalized_kernel_of_minimal (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      theta chosen point reduced original operator projected restricted image generating
      alphabet evalProduct eval pivot : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (chosenSub : ∀ i, E i chosen → E i theta) (pointIn : E point chosen)
    (reducedSpec : ∀ i, E i reduced ↔ E i chosen ∧ i ≠ point)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (generatingSpec : ∀ v, E v generating ↔ ∃ i, E i chosen ∧ EdgeSpec E original i v)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (projectedSpec : ∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
      EdgeSpec E original i u ∧ EdgeSpec E operator u v)
    (history : History E projected reduced restricted)
    (restrictedInj : Realize E ![restricted, reduced, image] (injection 0 1 2))
    (imageIndependent : Independent E w scalars vectors image scalarZero zero alphabet eval)
    (dependent : IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected chosen)
    (pivotEdge : EdgeSpec E original point pivot) :
    ∃! vector, Spanned E w scalars vectors generating zero alphabet eval vector ∧
      EdgeSpec E operator vector zero ∧ ∃ graph,
        VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph ∧
        EdgeSpec E graph pivot one := by
  obtain ⟨projectedChosen, projectedImage, chosenHistory, chosenImage, chosenFailure⟩ := dependent
  have originalInfo := (realize_injection E ![original, theta, vectors] 0 1 2).mp originalInj
  have originalMap := (realize_mapsTo E ![original, theta, vectors] 0 1 2).mp originalInfo.1
  obtain ⟨originalChosen, originalChosenOn, originalChosenEdges⟩ :=
    exists_graphRestriction E model originalMap.1 chosenSub
  have originalChosenMap : Realize E ![originalChosen, chosen, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![originalChosen, chosen, vectors] 0 1 2).mpr ⟨originalChosenOn, ?_⟩
    intro i v hi edge
    exact originalMap.2 i v (chosenSub i hi) ((originalChosenEdges i v).mp edge).2
  have originalChosenInj : Realize E ![originalChosen, chosen, vectors] (injection 0 1 2) := by
    refine (realize_injection E ![originalChosen, chosen, vectors] 0 1 2).mpr ⟨originalChosenMap, ?_⟩
    intro i j v hi hj iv jv
    exact originalInfo.2 i j v (chosenSub i hi) (chosenSub j hj)
      ((originalChosenEdges i v).mp iv).2 ((originalChosenEdges j v).mp jv).2
  have chosenGenerating (v : M) : E v generating ↔ ∃ i, E i chosen ∧ EdgeSpec E originalChosen i v := by
    rw [generatingSpec v]
    constructor
    · rintro ⟨i, hi, edge⟩
      exact ⟨i, hi, (originalChosenEdges i v).mpr ⟨hi, edge⟩⟩
    · rintro ⟨i, hi, edge⟩
      exact ⟨i, hi, ((originalChosenEdges i v).mp edge).2⟩
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  have projectedChosenMap : Realize E ![projectedChosen, chosen, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![projectedChosen, chosen, vectors] 0 1 2).mpr ⟨chosenHistory.1, ?_⟩
    intro i v hi edge
    obtain ⟨_, u, iu, uv⟩ := (projectedSpec i v).mp ((chosenHistory.2 i v).mp edge).2
    exact opInfo.2 u v (originalMap.2 i u (chosenSub i hi) iu) uv
  have projectedChosenSpec (i v : M) : EdgeSpec E projectedChosen i v ↔ E i chosen ∧ ∃ u,
      EdgeSpec E originalChosen i u ∧ EdgeSpec E operator u v := by
    rw [chosenHistory.2 i v]
    constructor
    · rintro ⟨hi, edge⟩
      obtain ⟨_, u, iu, uv⟩ := (projectedSpec i v).mp edge
      exact ⟨hi, u, (originalChosenEdges i u).mpr ⟨hi, iu⟩, uv⟩
    · rintro ⟨hi, u, iu, uv⟩
      exact ⟨hi, (projectedSpec i v).mpr ⟨chosenSub i hi, u, ((originalChosenEdges i u).mp iu).2, uv⟩⟩
  obtain ⟨kernelVector, kernelSpan, kernelNonzero, kernelEdge⟩ :=
    nonzero_kernel_of_dependent_indexed_image E model omegaSpec field space setup independent linear originalChosenInj
      chosenGenerating projectedChosenMap projectedChosenSpec chosenImage chosenFailure
  obtain ⟨otherPivot, graph, coefficient, otherPivotEdge, graphSpec, coefficientEdge, coefficientIn, coefficientNonzero⟩ :=
    kernel_pivotCoefficient_ne_zero E model omegaSpec field space setup chosenSub pointIn reducedSpec originalInj
      generatingSpec independent linear projectedSpec history restrictedInj imageIndependent kernelSpan kernelNonzero kernelEdge
  obtain ⟨_, _, pivotUnique⟩ := ((realize_functionOn E ![original, theta] 0 1).mp originalMap.1).2 point (chosenSub point pointIn)
  have samePivot := (pivotUnique otherPivot otherPivotEdge).trans (pivotUnique pivot pivotEdge).symm
  subst otherPivot
  have pivotIn := (generatingSpec pivot).mpr ⟨point, pointIn, pivotEdge⟩
  obtain ⟨normalized, normalizedGraph, normalizedSpan, normalizedNonzero, normalizedKernel, normalizedSpec, normalizedOne⟩ :=
    normalize_kernel_at_coordinate E model omegaSpec field space setup independent linear kernelSpan kernelNonzero kernelEdge
      pivotIn graphSpec coefficientEdge coefficientIn coefficientNonzero
  refine ⟨normalized, ⟨normalizedSpan, normalizedKernel, normalizedGraph, normalizedSpec, normalizedOne⟩, ?_⟩
  rintro other ⟨otherSpan, otherKernel, otherGraph, otherSpec, otherOne⟩
  exact normalized_kernel_unique E model omegaSpec field space setup chosenSub pointIn reducedSpec originalInj
    generatingSpec independent linear projectedSpec history restrictedInj imageIndependent otherSpan normalizedSpan
    otherKernel normalizedKernel pivotEdge otherSpec normalizedSpec otherOne normalizedOne

/-- First-order description of a kernel vector whose pivot coefficient is one. -/
def normalizedKernel : Formula 12 :=
  (spannedFormula 0 1 2 3 5 7 8 11).conj ((edge 9 11 5).conj
    (.ex ((rename ![0, 1, 2, 3, 4, 5, 7, 8, 11, 12] vectorCoefficientGraph).conj (edge 12 10 6))))

theorem realize_normalizedKernel (w scalars vectors generating scalarZero zero one alphabet eval operator pivot vector : M) :
    Realize E (Fin.snoc ![w, scalars, vectors, generating, scalarZero, zero, one, alphabet, eval, operator, pivot] vector)
      normalizedKernel ↔ Spanned E w scalars vectors generating zero alphabet eval vector ∧
      EdgeSpec E operator vector zero ∧ ∃ graph,
        VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph ∧
        EdgeSpec E graph pivot one := by
  have env (graph : M) :
      Fin.snoc (Fin.snoc ![w, scalars, vectors, generating, scalarZero, zero, one, alphabet, eval, operator, pivot] vector) graph ∘
        ![0, 1, 2, 3, 4, 5, 7, 8, 11, 12] =
      ![w, scalars, vectors, generating, scalarZero, zero, alphabet, eval, vector, graph] := by
    funext i; fin_cases i <;> rfl
  simp only [normalizedKernel, Realize, realize_spannedFormula, realize_edge, realize_rename, env,
    realize_vectorCoefficientGraph]
  simp

#print axioms realize_normalizedKernel

theorem existsUnique_normalizedKernelFormula (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      theta chosen point reduced original operator projected restricted image generating
      alphabet evalProduct eval pivot : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (chosenSub : ∀ i, E i chosen → E i theta) (pointIn : E point chosen)
    (reducedSpec : ∀ i, E i reduced ↔ E i chosen ∧ i ≠ point)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (generatingSpec : ∀ v, E v generating ↔ ∃ i, E i chosen ∧ EdgeSpec E original i v)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (projectedSpec : ∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
      EdgeSpec E original i u ∧ EdgeSpec E operator u v)
    (history : History E projected reduced restricted)
    (restrictedInj : Realize E ![restricted, reduced, image] (injection 0 1 2))
    (imageIndependent : Independent E w scalars vectors image scalarZero zero alphabet eval)
    (dependent : IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected chosen)
    (pivotEdge : EdgeSpec E original point pivot) :
    ∃! vector, Realize E (Fin.snoc ![w, scalars, vectors, generating, scalarZero, zero, one,
      alphabet, eval, operator, pivot] vector) normalizedKernel := by
  have result := existsUnique_normalized_kernel_of_minimal E model omegaSpec field space setup chosenSub pointIn reducedSpec
    originalInj generatingSpec independent linear projectedSpec history restrictedInj imageIndependent dependent pivotEdge
  simpa only [realize_normalizedKernel] using result

#print axioms existsUnique_normalizedKernelFormula

#print axioms existsUnique_normalized_kernel_of_minimal

#print axioms normalize_kernel_at_coordinate

#print axioms kernel_pivotCoefficient_ne_zero

#print axioms exists_restrictedGeneratorProjection

#print axioms kernel_zero_of_independent_image

end OAI.PartitionConsistency.InternalIndependentImageKernel
