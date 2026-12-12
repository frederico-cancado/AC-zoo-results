import InternalFiniteCoordinateIndependence
import InternalIndexedCombination
import InternalCoordinateTrackerFold
import InternalCoordinateEvaluation
import InternalFiniteOrdinalTypes

/-! Reconstruction of finitely supported vectors from their coordinate units. -/

namespace OAI.PartitionConsistency.InternalFiniteCoordinateSpanning

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordCodes InternalWordFold InternalWordInduction InternalLinearBasis InternalFunctionSpaces
open InternalFunctionVectorSpace InternalFields InternalPointwiseLaws InternalPointwiseOperations
open InternalScalarActionLaws InternalCoordinateIndependence InternalIndependentSubsets
open InternalIndexedCombination InternalCoordinateEvaluation InternalCoordinateTrackerFold InternalPrefixTracker
open InternalFiniteSets InternalFiniteOrdinalTypes

variable {M : Type*} (E : M → M → Prop)

/-- Every finitely supported function is a finite linear combination of the
corresponding coordinate units. -/
theorem finiteCoordinateUnits_span (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorAdd action actionProduct
      alphabet vectorProduct vectorEval zeroVector units unitImage : M}
    (hOmega : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (zeroIn : E zeroVector vectors)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit → ∀ x y,
      EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (imageSpec : ∀ unit, E unit unitImage ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit) :
    ∀ vector, E vector vectors → ∃ code coefficients,
      Combination E w scalars unitImage alphabet code coefficients ∧
        WordFold E w alphabet vectorEval vectors zeroVector code vector := by
  classical
  intro vector vectorIn
  obtain ⟨vectorMaps, support, supportFinite, supportSpec⟩ := (finite vector).mp vectorIn
  obtain ⟨w', hw', n, hn, tags, tagsInjSupport, tagsSurj⟩ := (realize_finiteFormula E support).mp supportFinite
  have omegaEq := omega_unique E model hw' hOmega
  subst w'
  have supportSub (x : M) (hx : E x support) : E x domain := ((supportSpec x).mp hx).1
  have tagsInj : Realize E ![tags, n, domain] (injection 0 1 2) :=
    injection_of_codomain_subset E tagsInjSupport supportSub
  have tagsInfo := (realize_injection E ![tags, n, domain] 0 1 2).mp tagsInj
  have tagsMap := (realize_mapsTo E ![tags, n, domain] 0 1 2).mp tagsInfo.1
  have originalTags := (realize_injection E ![tags, n, support] 0 1 2).mp tagsInjSupport
  have originalMap := (realize_mapsTo E ![tags, n, support] 0 1 2).mp originalTags.1
  have unitsInfo := (realize_injection E ![units, domain, vectors] 0 1 2).mp unitInj
  have unitsMap := (realize_mapsTo E ![units, domain, vectors] 0 1 2).mp unitsInfo.1
  have unitsImageMap : Realize E ![units, domain, unitImage] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![units, domain, unitImage] 0 1 2).mpr
      ⟨unitsMap.1, fun coordinate unit hc edge => (imageSpec unit).mpr ⟨coordinate, hc, edge⟩⟩
  obtain ⟨unitTags, unitTagsMap, unitTagsEdges⟩ := exists_composition E model tagsInfo.1 unitsImageMap
  have unitTagsInj : Realize E ![unitTags, n, unitImage] (injection 0 1 2) := by
    refine (realize_injection E ![unitTags, n, unitImage] 0 1 2).mpr ⟨unitTagsMap, ?_⟩
    intro i j unit hi hj ei ej
    obtain ⟨_, ci, ti, ui⟩ := (unitTagsEdges i unit).mp ei
    obtain ⟨_, cj, tj, uj⟩ := (unitTagsEdges j unit).mp ej
    have same := unitsInfo.2 ci cj unit (tagsMap.2 i ci hi ti) (tagsMap.2 j cj hj tj) ui uj
    exact tagsInfo.2 i j ci hi hj ti (same.symm ▸ tj)
  obtain ⟨coefficients, coeffMap, coeffEdges⟩ := exists_composition E model tagsInfo.1 vectorMaps
  have imageSub (unit : M) (h : E unit unitImage) : E unit vectors := by
    obtain ⟨coordinate, hc, edge⟩ := (imageSpec unit).mp h
    exact unitsMap.2 coordinate unit hc edge
  obtain ⟨code, word, combination, codePair, wordMap, wordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 imageSub unitTagsInj coeffMap
  have codeSpec := (realize_wordCode E ![w, alphabet, code] 0 1 2).mpr ⟨n, hn, word, wordMap, codePair⟩
  obtain ⟨result, ⟨resultIn, resultFold⟩, _⟩ :=
    existsUnique_wordFold E model hOmega setup.2.1 setup.2.2.1 zeroIn codeSpec
  have fold := (realize_wordFold E ![w, alphabet, vectorEval, vectors, zeroVector, code, result] 0 1 2 3 4 5 6).mp resultFold
  have wordTerms (i : M) (hi : E i n) : ∃ coefficient coordinate unit letter,
      EdgeSpec E coefficients i coefficient ∧ EdgeSpec E tags i coordinate ∧
      EdgeSpec E units coordinate unit ∧ EdgeSpec E word i letter ∧
      OrderedPairSpec E letter coefficient unit := by
    have wordInfo := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap
    obtain ⟨letter, letterEdge, _⟩ := ((realize_functionOn E ![word, n] 0 1).mp wordInfo.1).2 i hi
    obtain ⟨_, coefficient, unit, ce, ue, pair⟩ := (wordEdges i letter).mp letterEdge
    obtain ⟨_, coordinate, te, uedge⟩ := (unitTagsEdges i unit).mp ue
    exact ⟨coefficient, coordinate, unit, letter, ce, te, uedge, letterEdge, pair⟩
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have vectorInfo := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp vectorMaps
  have resultMaps := ((finite result).mp resultIn).1
  have resultInfo := (realize_mapsTo E ![result, domain, scalars] 0 1 2).mp resultMaps
  have sameCoordinates (target value : M) (edge : EdgeSpec E vector target value) :
      EdgeSpec E result target value := by
    have targetIn := edge_mem_domain E vectorInfo.1 edge
    obtain ⟨evaluation, _, evalValues⟩ := exists_coordinateEvaluation E model targetIn (fun f hf => ((finite f).mp hf).1)
    obtain ⟨scalarProduct, scalarEval, scalarProductCart, scalarEvalMap, scalarValues⟩ :=
      exists_scalarCombinationStep E model targetIn (fun f hf => ((finite f).mp hf).1)
        scalarCart field.scalarLaws.addGroup.2.2.1 field.scalarLaws.mulMap setup.1
    obtain ⟨k, _, succK⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 n hn
    have targetCase : (∃ i, E i n ∧ EdgeSpec E tags i target ∧ EdgeSpec E coefficients i value) ∨
        (¬ HasTag E tags target n ∧ value = zero) := by
      by_cases inSupport : E target support
      · obtain ⟨i, hi, tag⟩ := ((realize_surjection E ![tags, n, support] 0 1 2).mp tagsSurj).2 target inSupport
        exact .inl ⟨i, hi, tag, (coeffEdges i value).mpr ⟨hi, target, tag, edge⟩⟩
      · have noTag : ¬ HasTag E tags target n := by
          rintro ⟨i, hi, tag⟩
          exact inSupport (originalMap.2 i target hi tag)
        have valueZero : value = zero := by
          by_contra nonzero
          exact inSupport ((supportSpec target).mpr ⟨targetIn, value, edge, nonzero⟩)
        exact .inr ⟨noTag, valueZero⟩
    have scalarFold := tracker_computes_coordinateFold E model hOmega hn succK field scalarCart scalarValues
      wordMap codePair tagsInj coeffMap targetIn (fun c u e => unitValues c u e target) wordTerms targetCase
    exact coordinate_wordFold_simulation E model hOmega targetIn (fun f hf => ((finite f).mp hf).1) scalarCart
      field.scalarLaws.addGroup.2.2.1 field.scalarLaws.mulMap actionCart actionMap addSpec actionSpec setup
      scalarProductCart scalarEvalMap scalarValues evalValues zeroIn zeroValues fold scalarFold
  have equal : result = vector := graph_eq_of_edges E model resultInfo.1 vectorInfo.1 (fun target value => by
    constructor
    · intro resultEdge
      have targetIn := edge_mem_domain E resultInfo.1 resultEdge
      obtain ⟨v, vectorEdge, _⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp vectorInfo.1).2 target targetIn
      have resultEdge' := sameCoordinates target v vectorEdge
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![result, domain] 0 1).mp resultInfo.1).2 target targetIn
      exact ((unique value resultEdge).trans (unique v resultEdge').symm).symm ▸ vectorEdge
    · exact sameCoordinates target value)
  exact ⟨code, coefficients, combination, equal ▸ fold⟩

/-- In an arbitrary model of ZF, the coordinate units form a basis of the
finitely supported function vector space. -/
theorem exists_finiteCoordinateBasis (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd action actionProduct zeroVector : M}
    (hOmega : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero) :
    ∃ alphabet vectorProduct vectorEval units unitImage,
      CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval ∧
      Realize E ![units, domain, vectors] (injection 0 1 2) ∧
      (∀ coordinate unit, EdgeSpec E units coordinate unit → ∀ x y,
        EdgeSpec E unit x y ↔ E x domain ∧
          ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero))) ∧
      (∀ unit, E unit unitImage ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit) ∧
      BasisSpec E w scalars vectors unitImage zero zeroVector alphabet vectorEval := by
  have addCart : Realize E ![vectorSquare, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![vectorSquare, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![vectorSquare, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨alphabet, vectorProduct, vectorEval, setup⟩ :=
    exists_combinationSetup E model space.productCart space.actionMap addCart space.additiveGroup.2.2.1
  obtain ⟨units, unitImage, unitInj, unitValues, imageSpec, independent⟩ :=
    InternalFiniteCoordinateIndependence.exists_independent_finiteCoordinateUnits E model hOmega field finite
      space.productCart space.actionMap addSpec actionSpec setup space.additiveGroup.1 zeroValues
  have spans := finiteCoordinateUnits_span E model hOmega field finite space.productCart space.actionMap
    addSpec actionSpec setup space.additiveGroup.1 zeroValues unitInj unitValues imageSpec
  exact ⟨alphabet, vectorProduct, vectorEval, units, unitImage, setup, unitInj, unitValues, imageSpec,
    independent.1, spans, independent.2⟩

#print axioms finiteCoordinateUnits_span
#print axioms exists_finiteCoordinateBasis

end OAI.PartitionConsistency.InternalFiniteCoordinateSpanning
