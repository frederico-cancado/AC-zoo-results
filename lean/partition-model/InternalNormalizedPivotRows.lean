import InternalNormalizedPivotRowExists
import InternalCoordinateTrackerFold
import InternalCoordinateEvaluation
import InternalIndependentSubsets
import InternalWordFoldInvariant
import InternalBasisCoordinateScaling
import InternalIndexedCombination
import InternalFiniteOrdinalTypes

/-! Collecting the unique normalized rows and proving their independence. -/

namespace OAI.PartitionConsistency.InternalNormalizedPivotRows

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordCodes InternalWordFold InternalWordInduction InternalLinearBasis InternalFunctionSpaces InternalFunctionVectorSpace
open InternalFields InternalScalarActionLaws InternalPointwiseLaws InternalSubspaceCosets
open InternalFiniteLinearOrder InternalCanonicalPivotCoordinates InternalNormalizedPivotRowExists
open InternalCoordinateTags InternalCoordinateTrackerFold InternalCoordinateEvaluation InternalIndependentSubsets
open InternalWordFoldInvariant InternalBasisCoordinateScaling
open InternalIndexedCombination InternalFiniteOrdinalTypes InternalFiniteSets

variable {M : Type*} (E : M → M → Prop)

def normalizedPivotRow : Formula 6 :=
  (Formula.mem 5 0).conj (.all (.all ((Formula.mem 6 1).imp ((edge 5 6 7).iff
    (((Formula.equal 6 4).conj (Formula.equal 7 3)).disj
      (((Formula.equal 6 4).neg).conj (Formula.equal 7 2)))))))

theorem realize_normalizedPivotRow (subspace pivots zero one pivot row : M) :
    Realize E (Fin.snoc (Fin.snoc ![subspace, pivots, zero, one] pivot) row) normalizedPivotRow ↔
      NormalizedPivotRow E subspace pivots zero one pivot row := by
  simp [normalizedPivotRow, NormalizedPivotRow, Realize, realize_edge, iff_def, Fin.snoc, Fin.castLT, Fin.castPred]

/-- Replacement collects the uniquely normalized rows into an internal
injection from the pivot set into the subspace. -/
theorem exists_normalizedPivotRows (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      subspace relation pivots : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (linear : LinearOn E relation domain) (pivotsFinite : Realize E ![pivots] finiteFormula)
    (pivotSpec : ∀ p, E p pivots ↔ PivotCoordinate E subspace domain zero relation p) :
    ∃ rows rowImage, Realize E ![rows, pivots, subspace] (injection 0 1 2) ∧
      (∀ pivot row, EdgeSpec E rows pivot row ↔ E pivot pivots ∧
        NormalizedPivotRow E subspace pivots zero one pivot row) ∧
      ∀ row, E row rowImage ↔ ∃ pivot, E pivot pivots ∧ EdgeSpec E rows pivot row := by
  have total (pivot : M) (hp : E pivot pivots) :
      ∃! row, Realize E (Fin.snoc (Fin.snoc ![subspace, pivots, zero, one] pivot) row) normalizedPivotRow := by
    obtain ⟨row, spec, unique⟩ := existsUnique_normalizedPivotRow E model omegaSpec field space finite actionSpec
      pointwise zeroValues sub linear pivotsFinite pivotSpec hp
    exact ⟨row, (realize_normalizedPivotRow E subspace pivots zero one pivot row).mpr spec,
      fun other h => unique other ((realize_normalizedPivotRow E subspace pivots zero one pivot other).mp h)⟩
  obtain ⟨rows, rowsOn, rawEdges⟩ := exists_functionGraph E model normalizedPivotRow ![subspace, pivots, zero, one] pivots total
  have rowsEdges (pivot row : M) : EdgeSpec E rows pivot row ↔ E pivot pivots ∧
      NormalizedPivotRow E subspace pivots zero one pivot row :=
    (realize_edge E ![rows, pivot, row] 0 1 2).symm.trans
      ((rawEdges pivot row).trans (and_congr_right fun _ => realize_normalizedPivotRow E subspace pivots zero one pivot row))
  have rowsMap : Realize E ![rows, pivots, subspace] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![rows, pivots, subspace] 0 1 2).mpr
      ⟨rowsOn, fun p row _ edge => ((rowsEdges p row).mp edge).2.1⟩
  have rowsInj : Realize E ![rows, pivots, subspace] (injection 0 1 2) := by
    refine (realize_injection E ![rows, pivots, subspace] 0 1 2).mpr ⟨rowsMap, ?_⟩
    intro p q row hp hq ep eq
    by_contra different
    have rowP := ((rowsEdges p row).mp ep).2
    have rowQ := ((rowsEdges q row).mp eq).2
    have pOne := (rowP.2 p one hp).mpr (.inl ⟨rfl, rfl⟩)
    have pZero := (rowQ.2 p zero hp).mpr (.inr ⟨different, rfl⟩)
    have rowIn := sub.subset row rowP.1
    have rowMap := (realize_mapsTo E ![row, domain, scalars] 0 1 2).mp ((finite row).mp rowIn).1
    have pDomain := ((pivotSpec p).mp hp).1
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![row, domain] 0 1).mp rowMap.1).2 p pDomain
    exact field.distinct ((unique zero pZero).trans (unique one pOne).symm)
  obtain ⟨rowImage, imageSpec⟩ := exists_image E model rowsOn (fun _ h => h)
  exact ⟨rows, rowImage, rowsInj, rowsEdges, imageSpec⟩

/-- Normalized rows indexed by distinct pivots are linearly independent. -/
theorem normalizedPivotRows_independent (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorAdd zeroVector actionProduct action
      alphabet vectorProduct vectorEval subspace pivots rows rowImage : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (functions : ∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (zeroIn : E zeroVector vectors)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (pivotsSub : ∀ p, E p pivots → E p domain)
    (rowsInj : Realize E ![rows, pivots, subspace] (injection 0 1 2))
    (rowsSpec : ∀ p row, EdgeSpec E rows p row → NormalizedPivotRow E subspace pivots zero one p row)
    (imageSpec : ∀ row, E row rowImage ↔ ∃ p, E p pivots ∧ EdgeSpec E rows p row) :
    Independent E w scalars vectors rowImage zero zeroVector alphabet vectorEval := by
  have rowsVectors : Realize E ![rows, pivots, vectors] (injection 0 1 2) :=
    injection_of_codomain_subset E rowsInj sub.subset
  have rowsInfo := (realize_mapsTo E ![rows, pivots, vectors] 0 1 2).mp
    ((realize_injection E ![rows, pivots, vectors] 0 1 2).mp rowsVectors).1
  refine ⟨?_, ?_⟩
  · intro row h
    obtain ⟨p, hp, edge⟩ := (imageSpec row).mp h
    exact rowsInfo.2 p row hp edge
  · intro code coefficients combination zeroFold targetIndex targetCoefficient coefficientEdge
    obtain ⟨n, vectorList, word, hn, coefMap, vectorInj, wordMap, codePair, terms⟩ := combination
    have cm := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coefMap
    have targetIndexIn := edge_mem_domain E cm.1 coefficientEdge
    obtain ⟨image, canonicalImage, getTags⟩ := exists_coordinateTags E model (n := n) (vectorList := vectorList) rowsVectors
    have imageEq : image = rowImage := model_extensionality E model fun x => (canonicalImage x).trans (imageSpec x).symm
    obtain ⟨tags, tagInj, tagValues⟩ := getTags (imageEq.symm ▸ vectorInj)
    have tagMap := ((realize_injection E ![tags, n, pivots] 0 1 2).mp tagInj).1
    have tm := (realize_mapsTo E ![tags, n, pivots] 0 1 2).mp tagMap
    obtain ⟨target, targetTag, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tm.1).2 targetIndex targetIndexIn
    have targetPivot := tm.2 targetIndex target targetIndexIn targetTag
    have targetIn := pivotsSub target targetPivot
    have list := (realize_injection E ![vectorList, n, rowImage] 0 1 2).mp vectorInj
    have lm := (realize_mapsTo E ![vectorList, n, rowImage] 0 1 2).mp list.1
    have wordTerms (i : M) (hi : E i n) : ∃ coefficient p row letter,
        EdgeSpec E coefficients i coefficient ∧ EdgeSpec E tags i p ∧
        EdgeSpec E rows p row ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter coefficient row := by
      obtain ⟨coefficient, vector, letter, coefEdge, vectorEdge, wordEdge, letterPair⟩ := terms i hi
      obtain ⟨p, tagEdge, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tm.1).2 i hi
      obtain ⟨_, row, vectorEdge', rowEdge⟩ := (tagValues i p).mp tagEdge
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![vectorList, n] 0 1).mp lm.1).2 i hi
      have eq := (unique vector vectorEdge).trans (unique row vectorEdge').symm
      subst vector
      exact ⟨coefficient, p, row, letter, coefEdge, tagEdge, rowEdge, wordEdge, letterPair⟩
    have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
      (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
        ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
    obtain ⟨evaluation, _, evaluationValues⟩ := exists_coordinateEvaluation E model targetIn functions
    obtain ⟨scalarProduct, scalarEval, scalarProductCart, scalarEvalMap, scalarValues⟩ :=
      exists_scalarCombinationStep E model targetIn functions scalarCart field.scalarLaws.addGroup.2.2.1
        field.scalarLaws.mulMap setup.1
    obtain ⟨k, _, succK⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 n hn
    have unitValues (p row : M) (edge : EdgeSpec E rows p row) (a : M) :
        EdgeSpec E row target a ↔ E target pivots ∧
          ((target = p ∧ a = one) ∨ (target ≠ p ∧ a = zero)) := by
      exact (rowsSpec p row edge).2 target a targetPivot |>.trans ⟨fun h => ⟨targetPivot, h⟩, And.right⟩
    have scalarFold := tracker_computes_coordinateFold E model omegaSpec hn succK field scalarCart scalarValues
      wordMap codePair tagInj coefMap targetPivot unitValues wordTerms (.inl ⟨_, targetIndexIn, targetTag, coefficientEdge⟩)
    have coordinateValue := coordinate_wordFold_simulation E model omegaSpec targetIn functions scalarCart
      field.scalarLaws.addGroup.2.2.1 field.scalarLaws.mulMap actionCart actionMap pointwise actionSpec setup
      scalarProductCart scalarEvalMap scalarValues evaluationValues zeroIn zeroValues zeroFold scalarFold
    exact ((zeroValues target targetCoefficient).mp coordinateValue).2

private def memberOf : Formula 2 := Formula.mem 1 0

private theorem realize_memberOf (subspace vector : M) :
    Realize E (Fin.snoc ![subspace] vector) memberOf ↔ E vector subspace := by rfl

/-- The value of a finite combination of members of a subspace remains in
that subspace. -/
theorem combinationFold_in_subspace (model : Models E ZF)
    {w scalars vectors add zero action alphabet evalProduct eval subspace generating code coefficients result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (generatingSub : ∀ v, E v generating → E v subspace)
    (combination : Combination E w scalars generating alphabet code coefficients)
    (fold : WordFold E w alphabet eval vectors zero code result) : E result subspace := by
  obtain ⟨n, tags, word, _, coeffMap, tagsInj, _, codePair, _, wordEdges⟩ :=
    combination_wordEdges E model combination
  have coeffInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have tagsInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
    ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  apply (realize_memberOf E subspace result).mp
  apply wordFold_preserves_formula E model memberOf ![subspace] omegaSpec codePair fold
    ((realize_memberOf E subspace zero).mpr sub.zeroIn)
  intro i state letter next hi _ wordEdge invariant step
  have stateSub := (realize_memberOf E subspace state).mp invariant
  obtain ⟨_, a, v, ca, tv, letterPair⟩ := (wordEdges i letter).mp wordEdge
  obtain ⟨_, _, a', v', scaled, otherPair, scale, sum⟩ := (setup.2.2.2 state letter next).mp step
  obtain ⟨eqA, eqV⟩ := orderedPair_injective E otherPair letterPair
  subst a'
  subst v'
  have aIn := coeffInfo.2 i a hi ca
  have vSub := generatingSub v (tagsInfo.2 i v hi tv)
  exact (realize_memberOf E subspace next).mpr
    (sub.addClosed state scaled next stateSub (sub.scaleClosed a v scaled aIn vSub scale) sum)

/-- The normalized rows span the subspace: use the vector's pivot values
as coefficients and apply separation by pivot coordinates. -/
theorem normalizedPivotRows_span (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet vectorProduct vectorEval subspace pivots rows rowImage : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (pivotsFinite : Realize E ![pivots] finiteFormula) (pivotsSub : ∀ p, E p pivots → E p domain)
    (coverage : ∀ v, E v subspace → v ≠ zeroVector → ∃ p a,
      E p pivots ∧ EdgeSpec E v p a ∧ a ≠ zero)
    (rowsInj : Realize E ![rows, pivots, subspace] (injection 0 1 2))
    (rowsSpec : ∀ p row, EdgeSpec E rows p row → NormalizedPivotRow E subspace pivots zero one p row)
    (imageSpec : ∀ row, E row rowImage ↔ ∃ p, E p pivots ∧ EdgeSpec E rows p row) :
    ∀ vector, E vector subspace → ∃ code coefficients,
      Combination E w scalars rowImage alphabet code coefficients ∧
        WordFold E w alphabet vectorEval vectors zeroVector code vector := by
  intro vector vectorSub
  have vectorIn := sub.subset vector vectorSub
  have vectorMap := ((finite vector).mp vectorIn).1
  obtain ⟨w', hw', n, hn, tags, tagsInj, tagsSurj⟩ := (realize_finiteFormula E pivots).mp pivotsFinite
  have omegaEq := omega_unique E model hw' omegaSpec
  subst w'
  have ti := (realize_injection E ![tags, n, pivots] 0 1 2).mp tagsInj
  have tm := (realize_mapsTo E ![tags, n, pivots] 0 1 2).mp ti.1
  have tagsDomain : Realize E ![tags, n, domain] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![tags, n, domain] 0 1 2).mpr ⟨tm.1, fun i p hi edge => pivotsSub p (tm.2 i p hi edge)⟩
  have ri := (realize_injection E ![rows, pivots, subspace] 0 1 2).mp rowsInj
  have rm := (realize_mapsTo E ![rows, pivots, subspace] 0 1 2).mp ri.1
  have rowsImage : Realize E ![rows, pivots, rowImage] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![rows, pivots, rowImage] 0 1 2).mpr
      ⟨rm.1, fun p row hp edge => (imageSpec row).mpr ⟨p, hp, edge⟩⟩
  obtain ⟨rowTags, rowTagsMap, rowTagsEdges⟩ := exists_composition E model ti.1 rowsImage
  have rowTagsInj : Realize E ![rowTags, n, rowImage] (injection 0 1 2) := by
    refine (realize_injection E ![rowTags, n, rowImage] 0 1 2).mpr ⟨rowTagsMap, ?_⟩
    intro i j row hi hj ei ej
    obtain ⟨_, pi, tip, rip⟩ := (rowTagsEdges i row).mp ei
    obtain ⟨_, pj, tjp, rjp⟩ := (rowTagsEdges j row).mp ej
    have same := ri.2 pi pj row (tm.2 i pi hi tip) (tm.2 j pj hj tjp) rip rjp
    exact ti.2 i j pi hi hj tip (same.symm ▸ tjp)
  obtain ⟨coefficients, coeffMap, coeffEdges⟩ := exists_composition E model tagsDomain vectorMap
  have imageSub (row : M) (h : E row rowImage) : E row subspace := by
    obtain ⟨p, hp, edge⟩ := (imageSpec row).mp h
    exact rm.2 p row hp edge
  obtain ⟨code, word, combination, codePair, wordMap, wordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 (fun row h => sub.subset row (imageSub row h)) rowTagsInj coeffMap
  have codeSpec := (realize_wordCode E ![w, alphabet, code] 0 1 2).mpr ⟨n, hn, word, wordMap, codePair⟩
  obtain ⟨result, ⟨_, foldFormula⟩, _⟩ :=
    existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1 space.additiveGroup.1 codeSpec
  have fold := (realize_wordFold E ![w, alphabet, vectorEval, vectors, zeroVector, code, result] 0 1 2 3 4 5 6).mp foldFormula
  have resultSub := combinationFold_in_subspace E model omegaSpec setup sub imageSub combination fold
  have wordTerms (i : M) (hi : E i n) : ∃ coefficient p row letter,
      EdgeSpec E coefficients i coefficient ∧ EdgeSpec E tags i p ∧ EdgeSpec E rows p row ∧
        EdgeSpec E word i letter ∧ OrderedPairSpec E letter coefficient row := by
    have wi := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap
    obtain ⟨letter, edge, _⟩ := ((realize_functionOn E ![word, n] 0 1).mp wi.1).2 i hi
    obtain ⟨_, coefficient, row, ce, rt, letterPair⟩ := (wordEdges i letter).mp edge
    obtain ⟨_, p, tag, rowEdge⟩ := (rowTagsEdges i row).mp rt
    exact ⟨coefficient, p, row, letter, ce, tag, rowEdge, edge, letterPair⟩
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have vm := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp vectorMap
  have samePivot (p a : M) (hp : E p pivots) (edge : EdgeSpec E vector p a) : EdgeSpec E result p a := by
    have pIn := pivotsSub p hp
    obtain ⟨i, hi, tag⟩ := ((realize_surjection E ![tags, n, pivots] 0 1 2).mp tagsSurj).2 p hp
    have coefficientEdge := (coeffEdges i a).mpr ⟨hi, p, tag, edge⟩
    obtain ⟨evaluation, _, evalValues⟩ := exists_coordinateEvaluation E model pIn (fun f hf => ((finite f).mp hf).1)
    obtain ⟨scalarProduct, scalarEval, scalarProductCart, scalarEvalMap, scalarValues⟩ :=
      exists_scalarCombinationStep E model pIn (fun f hf => ((finite f).mp hf).1) scalarCart
        field.scalarLaws.addGroup.2.2.1 field.scalarLaws.mulMap setup.1
    obtain ⟨k, _, succK⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 n hn
    have unitValues (q row : M) (rowEdge : EdgeSpec E rows q row) (v : M) :
        EdgeSpec E row p v ↔ E p pivots ∧ ((p = q ∧ v = one) ∨ (p ≠ q ∧ v = zero)) :=
      ((rowsSpec q row rowEdge).2 p v hp).trans ⟨fun h => ⟨hp, h⟩, And.right⟩
    have scalarFold := tracker_computes_coordinateFold E model omegaSpec hn succK field scalarCart scalarValues
      wordMap codePair tagsInj coeffMap hp unitValues wordTerms (.inl ⟨i, hi, tag, coefficientEdge⟩)
    exact coordinate_wordFold_simulation E model omegaSpec pIn (fun f hf => ((finite f).mp hf).1) scalarCart
      field.scalarLaws.addGroup.2.2.1 field.scalarLaws.mulMap space.productCart space.actionMap pointwise actionSpec setup
      scalarProductCart scalarEvalMap scalarValues evalValues space.additiveGroup.1 zeroValues fold scalarFold
  have resultMap := (realize_mapsTo E ![result, domain, scalars] 0 1 2).mp ((finite result).mp (sub.subset result resultSub)).1
  have agree (p a : M) (hp : E p pivots) : EdgeSpec E result p a ↔ EdgeSpec E vector p a := by
    constructor
    · intro edge
      have pIn := pivotsSub p hp
      obtain ⟨b, vb, _⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp vm.1).2 p pIn
      have rb := samePivot p b hp vb
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![result, domain] 0 1).mp resultMap.1).2 p pIn
      exact ((unique a edge).trans (unique b rb).symm).symm ▸ vb
    · exact samePivot p a hp
  have equal := pivotCoordinates_separate_subspace E model field space finite pointwise zeroValues sub pivotsSub coverage
    resultSub vectorSub agree
  exact ⟨code, coefficients, combination, equal ▸ fold⟩

/-- A subspace with finitely many pivots has a canonical internally indexed
independent spanning family, using ambient combination operations. -/
theorem exists_normalizedRowBasis (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet vectorProduct vectorEval subspace relation pivots : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (linear : LinearOn E relation domain) (pivotsFinite : Realize E ![pivots] finiteFormula)
    (pivotSpec : ∀ p, E p pivots ↔ PivotCoordinate E subspace domain zero relation p) :
    ∃ rows rowImage, Realize E ![rows, pivots, subspace] (injection 0 1 2) ∧
      (∀ pivot row, EdgeSpec E rows pivot row ↔ E pivot pivots ∧
        NormalizedPivotRow E subspace pivots zero one pivot row) ∧
      (∀ row, E row rowImage ↔ ∃ pivot, E pivot pivots ∧ EdgeSpec E rows pivot row) ∧
      Independent E w scalars vectors rowImage zero zeroVector alphabet vectorEval ∧
      ∀ vector, E vector subspace → ∃ code coefficients,
        Combination E w scalars rowImage alphabet code coefficients ∧
          WordFold E w alphabet vectorEval vectors zeroVector code vector := by
  obtain ⟨rows, rowImage, rowsInj, rowsEdges, imageSpec⟩ := exists_normalizedPivotRows E model omegaSpec
    field space finite actionSpec pointwise zeroValues sub linear pivotsFinite pivotSpec
  have pivotsSub (p : M) (hp : E p pivots) : E p domain := ((pivotSpec p).mp hp).1
  have coverage (v : M) (hv : E v subspace) (ne : v ≠ zeroVector) : ∃ p a,
      E p pivots ∧ EdgeSpec E v p a ∧ a ≠ zero := by
    obtain ⟨p, a, hp, edge, aNe, earlier⟩ := nonzero_has_leastCoordinate E model finite space.additiveGroup.1
      zeroValues linear (sub.subset v hv) ne
    exact ⟨p, a, (pivotSpec p).mpr ⟨hp, v, a, hv, edge, aNe, earlier⟩, edge, aNe⟩
  have rowSpec (p row : M) (edge : EdgeSpec E rows p row) :
      NormalizedPivotRow E subspace pivots zero one p row := ((rowsEdges p row).mp edge).2
  have independent := normalizedPivotRows_independent E model omegaSpec field (fun f hf => ((finite f).mp hf).1)
    space.productCart space.actionMap actionSpec pointwise setup space.additiveGroup.1 zeroValues sub pivotsSub rowsInj rowSpec imageSpec
  have spans := normalizedPivotRows_span E model omegaSpec field space finite actionSpec pointwise setup zeroValues
    sub pivotsFinite pivotsSub coverage rowsInj rowSpec imageSpec
  exact ⟨rows, rowImage, rowsInj, rowsEdges, imageSpec, independent, spans⟩

#print axioms exists_normalizedPivotRows
#print axioms normalizedPivotRows_independent
#print axioms combinationFold_in_subspace
#print axioms normalizedPivotRows_span
#print axioms exists_normalizedRowBasis

end OAI.PartitionConsistency.InternalNormalizedPivotRows
