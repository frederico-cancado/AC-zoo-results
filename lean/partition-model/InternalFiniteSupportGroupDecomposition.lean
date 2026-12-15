import InternalSingleCoordinateWords
import InternalGroupCoordinateTracker
import InternalPointwiseGroupEvaluation
import InternalAlignedWordFolds
import InternalFiniteOrdinalTypes
import InternalHomFiniteLift

/-! Decomposition of finite-support group functions into coordinate functions. -/

namespace OAI.PartitionConsistency.InternalFiniteSupportGroupDecomposition

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordCodes InternalWordFold InternalWordInduction InternalZeroWordFold InternalGroupTable
open InternalFiniteSets InternalFiniteOrdinalTypes InternalFunctionSpaces InternalPointwiseLaws InternalPointwiseOperations
open InternalUniformCoordinateVectors InternalSingleCoordinateWords InternalGroupCoordinateTracker
open InternalPointwiseGroupEvaluation InternalAlignedWordFolds InternalPrefixTracker InternalHomFiniteLift
open InternalEvaluationHomomorphism

variable {M : Type*} (E : M → M → Prop)

/-- Every internally finitely supported function is a finite product of
single-coordinate functions. No choice function for the domain is assumed. -/
theorem finiteSupportGroup_decomposes (model : Models E ZF)
    {w domain values valueSquare valueOp zero vectors vectorSquare vectorOp zeroVector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (valueGroup : GroupTable E values valueSquare valueOp zero)
    (vectorGroup : GroupTable E vectors vectorSquare vectorOp zeroVector)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, values] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (pointwise : PointwiseSpec E domain values vectors valueOp vectorOp)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    {vector : M} (vectorIn : E vector vectors) :
    ∃ n tags coefficients word code, E n w ∧
      Realize E ![tags, n, domain] (injection 0 1 2) ∧
      Realize E ![coefficients, n, values] (mapsTo 0 1 2) ∧
      Realize E ![word, n, vectors] (mapsTo 0 1 2) ∧
      OrderedPairSpec E code n word ∧
      WordFold E w vectors vectorOp vectors zeroVector code vector ∧
      ∀ i letter, E i n → EdgeSpec E word i letter →
        ∃ index value, EdgeSpec E tags i index ∧ EdgeSpec E coefficients i value ∧
          ∀ x y, EdgeSpec E letter x y ↔ E x domain ∧
            ((x = index ∧ y = value) ∨ (x ≠ index ∧ y = zero)) := by
  classical
  obtain ⟨vectorMap, support, supportFinite, supportSpec⟩ := (finite vector).mp vectorIn
  obtain ⟨w', hw', n, hn, tags, tagsInjSupport, tagsSurj⟩ := (realize_finiteFormula E support).mp supportFinite
  have sameW := omega_unique E model hw' omegaSpec
  subst w'
  have supportSub (x : M) (hx : E x support) : E x domain := ((supportSpec x).mp hx).1
  have tagInj : Realize E ![tags, n, domain] (injection 0 1 2) :=
    injection_of_codomain_subset E tagsInjSupport supportSub
  have tagMap := ((realize_injection E ![tags, n, domain] 0 1 2).mp tagInj).1
  have tagData := (realize_mapsTo E ![tags, n, domain] 0 1 2).mp tagMap
  have originalData := (realize_mapsTo E ![tags, n, support] 0 1 2).mp
    ((realize_injection E ![tags, n, support] 0 1 2).mp tagsInjSupport).1
  obtain ⟨coefficients, coeffMap, coeffEdges⟩ := exists_composition E model tagMap vectorMap
  obtain ⟨product, family, productSpec, familyMap, familySpec⟩ :=
    exists_uniformCoordinateVectors E model valueGroup.1 finite
  obtain ⟨word, wordMap, wordTerms⟩ :=
    exists_singleCoordinateWord E model productSpec familyMap familySpec tagMap coeffMap
  obtain ⟨code, codePair⟩ := orderedPair_exists E model n word
  have vectorCart : Realize E ![vectorSquare, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![vectorSquare, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![vectorSquare, vectors] 0 1 1).mp vectorGroup.2.1)
  have codeSpec := (realize_wordCode E ![w, vectors, code] 0 1 2).mpr ⟨n, hn, word, wordMap, codePair⟩
  obtain ⟨result, ⟨resultIn, resultFold⟩, _⟩ :=
    existsUnique_wordFold E model omegaSpec vectorCart vectorGroup.2.2.1 vectorGroup.1 codeSpec
  have fold := (realize_wordFold E _ 0 1 2 3 4 5 6).mp resultFold
  have resultOn := ((realize_mapsTo E ![result, domain, values] 0 1 2).mp ((finite result).mp resultIn).1).1
  have vectorOn := ((realize_mapsTo E ![vector, domain, values] 0 1 2).mp vectorMap).1
  have sameCoordinates (coordinate value : M) (vectorEdge : EdgeSpec E vector coordinate value) :
      EdgeSpec E result coordinate value := by
    have coordinateIn := edge_mem_domain E vectorOn vectorEdge
    obtain ⟨evaluation, evalHom, evalSpec⟩ :=
      exists_coordinateGroupHom E model coordinateIn pointwise vectorGroup.1 zeroValues
    obtain ⟨scalarWord, scalarMap, scalarEdges⟩ := exists_composition E model wordMap evalHom.1
    obtain ⟨scalarCode, scalarPair⟩ := orderedPair_exists E model n scalarWord
    obtain ⟨k, _, succK⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 n hn
    have targetCase : (∃ i, E i n ∧ EdgeSpec E tags i coordinate ∧ EdgeSpec E coefficients i value) ∨
        (¬ HasTag E tags coordinate n ∧ value = zero) := by
      by_cases inSupport : E coordinate support
      · obtain ⟨i, hi, tag⟩ := ((realize_surjection E ![tags, n, support] 0 1 2).mp tagsSurj).2 coordinate inSupport
        exact .inl ⟨i, hi, tag, (coeffEdges i value).mpr ⟨hi, coordinate, tag, vectorEdge⟩⟩
      · have noTag : ¬ HasTag E tags coordinate n := by
          rintro ⟨i, hi, tag⟩
          exact inSupport (originalData.2 i coordinate hi tag)
        have valueZero : value = zero := by
          by_contra nonzero
          exact inSupport ((supportSpec coordinate).mpr ⟨coordinateIn, value, vectorEdge, nonzero⟩)
        exact .inr ⟨noTag, valueZero⟩
    have scalarTerms (i : M) (hi : E i n) : ∃ coefficient index letter,
        EdgeSpec E coefficients i coefficient ∧ EdgeSpec E tags i index ∧ EdgeSpec E scalarWord i letter ∧
          ((index = coordinate ∧ letter = coefficient) ∨ (index ≠ coordinate ∧ letter = zero)) := by
      obtain ⟨single, singleEdge, _⟩ := ((realize_functionOn E ![word, n] 0 1).mp
        ((realize_mapsTo E ![word, n, vectors] 0 1 2).mp wordMap).1).2 i hi
      obtain ⟨index, coefficient, tagEdge, coeffEdge, singleSpec⟩ := wordTerms i single hi singleEdge
      have singleIn := ((realize_mapsTo E ![word, n, vectors] 0 1 2).mp wordMap).2 i single hi singleEdge
      by_cases eq : index = coordinate
      · have atCoordinate : EdgeSpec E single coordinate coefficient := (singleSpec coordinate coefficient).mpr
          ⟨coordinateIn, .inl ⟨eq.symm, rfl⟩⟩
        have evalEdge := (evalSpec single coefficient).mpr ⟨singleIn, atCoordinate⟩
        exact ⟨coefficient, index, coefficient, coeffEdge, tagEdge,
          (scalarEdges i coefficient).mpr ⟨hi, single, singleEdge, evalEdge⟩, .inl ⟨eq, rfl⟩⟩
      · have atCoordinate : EdgeSpec E single coordinate zero := (singleSpec coordinate zero).mpr
          ⟨coordinateIn, .inr ⟨fun h => eq h.symm, rfl⟩⟩
        have evalEdge := (evalSpec single zero).mpr ⟨singleIn, atCoordinate⟩
        exact ⟨coefficient, index, zero, coeffEdge, tagEdge,
          (scalarEdges i zero).mpr ⟨hi, single, singleEdge, evalEdge⟩, .inr ⟨eq, rfl⟩⟩
    have scalarFold := tracker_computes_groupCoordinateFold E model omegaSpec hn succK valueGroup
      scalarMap scalarPair tagInj coeffMap scalarTerms targetCase
    have aligned (i x y : M) (hi : E i n) (ex : EdgeSpec E word i x) (ey : EdgeSpec E scalarWord i y) :
        EdgeSpec E evaluation x y := by
      obtain ⟨_, x', ex', evalEdge⟩ := (scalarEdges i y).mp ey
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![word, n] 0 1).mp
        ((realize_mapsTo E ![word, n, vectors] 0 1 2).mp wordMap).1).2 i hi
      have same := (unique x' ex').trans (unique x ex).symm
      exact same ▸ evalEdge
    have operationImage (x y x' y' z z' : M) (hx : E x vectors) (hy : E y vectors)
        (_hx' : E x' values) (_hy' : E y' values) (ex : EdgeSpec E evaluation x x')
        (ey : EdgeSpec E evaluation y y') (step : StepValue E vectorOp x y z)
        (targetStep : StepValue E valueOp x' y' z') : EdgeSpec E evaluation z z' := by
      have zIn : E z vectors := by
        obtain ⟨pair, pairSpec, edge⟩ := step
        have pairIn := ((realize_cartesian E ![vectorSquare, vectors, vectors] 0 1 2).mp vectorCart pair).mpr
          ⟨x, y, hx, hy, pairSpec⟩
        exact ((realize_mapsTo E ![vectorOp, vectorSquare, vectors] 0 1 2).mp vectorGroup.2.2.1).2 pair z pairIn edge
      have zMap := (realize_mapsTo E ![z, domain, values] 0 1 2).mp (pointwise.1 z zIn)
      obtain ⟨zValue, zEdge, _⟩ := ((realize_functionOn E ![z, domain] 0 1).mp zMap.1).2 coordinate coordinateIn
      have zEval := (evalSpec z zValue).mpr ⟨zIn, zEdge⟩
      have calculated := evalHom.2.2 x y z x' y' zValue step ex ey zEval
      have targetCart : Realize E ![valueSquare, values, values] (cartesian 0 1 2) :=
        (realize_cartesian E ![valueSquare, values, values] 0 1 2).mpr
          ((realize_cartesian E ![valueSquare, values] 0 1 1).mp valueGroup.2.1)
      obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model targetCart valueGroup.2.2.1 _hx' _hy'
      have zValueIn := zMap.2 coordinate zValue coordinateIn zEdge
      have z'In : E z' values := by
        obtain ⟨pair, pairSpec, edge⟩ := targetStep
        have pairIn := ((realize_cartesian E ![valueSquare, values, values] 0 1 2).mp targetCart pair).mpr
          ⟨x', y', _hx', _hy', pairSpec⟩
        exact ((realize_mapsTo E ![valueOp, valueSquare, values] 0 1 2).mp valueGroup.2.2.1).2 pair z' pairIn edge
      have eq := (unique zValue ⟨zValueIn, calculated⟩).trans (unique z' ⟨z'In, targetStep⟩).symm
      exact eq ▸ zEval
    have resultEval := wordFold_operationHom E model omegaSpec codePair scalarPair fold scalarFold
      aligned evalHom.2.1 operationImage
    exact ((evalSpec result value).mp resultEval).2
  have eq : result = vector := graph_eq_of_edges E model resultOn vectorOn (fun coordinate value => by
    constructor
    · intro resultEdge
      have coordinateIn := edge_mem_domain E resultOn resultEdge
      obtain ⟨v, vectorEdge, _⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp vectorOn).2 coordinate coordinateIn
      have resultEdge' := sameCoordinates coordinate v vectorEdge
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![result, domain] 0 1).mp resultOn).2 coordinate coordinateIn
      exact ((unique value resultEdge).trans (unique v resultEdge').symm).symm ▸ vectorEdge
    · exact sameCoordinates coordinate value)
  exact ⟨n, tags, coefficients, word, code, hn, tagInj, coeffMap, wordMap, codePair, eq ▸ fold, wordTerms⟩

/-- A homomorphism onto all single-coordinate functions is onto the entire
finite-support group. Finite products and finite choices are internal to ZF. -/
theorem finiteSupportGroup_surjective_of_singleCoordinates (model : Models E ZF)
    {w domain values valueSquare valueOp zero vectors vectorSquare vectorOp zeroVector
      source sourceSquare sourceOp sourceOne hom : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (valueGroup : GroupTable E values valueSquare valueOp zero)
    (vectorGroup : GroupTable E vectors vectorSquare vectorOp zeroVector)
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (homSpec : GroupHomomorphism E source vectors sourceOp vectorOp sourceOne zeroVector hom)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, values] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (pointwise : PointwiseSpec E domain values vectors valueOp vectorOp)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (singleLifts : ∀ index value letter, E index domain → E value values → E letter vectors →
      (∀ x y, EdgeSpec E letter x y ↔ E x domain ∧
        ((x = index ∧ y = value) ∨ (x ≠ index ∧ y = zero))) →
      ∃ preimage, E preimage source ∧ EdgeSpec E hom preimage letter) :
    ∀ vector, E vector vectors → ∃ preimage, E preimage source ∧ EdgeSpec E hom preimage vector := by
  intro vector vectorIn
  obtain ⟨n, tags, coefficients, word, code, hn, tagInj, coeffMap, wordMap, pair, fold, terms⟩ :=
    finiteSupportGroup_decomposes E model omegaSpec valueGroup vectorGroup finite pointwise zeroValues vectorIn
  have tagsMap := ((realize_injection E ![tags, n, domain] 0 1 2).mp tagInj).1
  have tagsInfo := (realize_mapsTo E ![tags, n, domain] 0 1 2).mp tagsMap
  have coeffInfo := (realize_mapsTo E ![coefficients, n, values] 0 1 2).mp coeffMap
  have wordInfo := (realize_mapsTo E ![word, n, vectors] 0 1 2).mp wordMap
  apply finiteWord_has_lift_of_letter_preimages E model omegaSpec hn sourceGroup vectorGroup homSpec wordMap pair _ fold
  intro i letter hi edge
  obtain ⟨index, value, tagEdge, coeffEdge, spec⟩ := terms i letter hi edge
  exact singleLifts index value letter (tagsInfo.2 i index hi tagEdge) (coeffInfo.2 i value hi coeffEdge)
    (wordInfo.2 i letter hi edge) spec

end OAI.PartitionConsistency.InternalFiniteSupportGroupDecomposition
