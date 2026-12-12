import InternalFiniteCoordinateSpanning
import InternalBasisCoordinates
import InternalCoordinateTags
import InternalFiniteSupportGroups

/-! Basis coefficients for coordinate units are the actual function values. -/

namespace OAI.PartitionConsistency.InternalCoordinateCoefficientValues

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalWordInduction InternalLinearBasis InternalFunctionSpaces InternalFields
open InternalPointwiseLaws InternalScalarActionLaws InternalCoordinateTags InternalCoordinateEvaluation
open InternalCoordinateTrackerFold InternalPrefixTracker InternalBasisCoordinates InternalBasisCoefficientGraph
open InternalCombinationCodeUnique InternalZeroWordFold
open InternalFunctionVectorSpace InternalIndependentSubsets InternalFiniteSupportGroups
open InternalFiniteCoefficientRealization InternalFiniteRanges InternalVectorSupports

variable {M : Type*} (E : M → M → Prop)

/-- An abstract coefficient graph on the coordinate-unit basis evaluates at
each unit to the original function's value at the corresponding coordinate. -/
theorem coordinateCoefficientGraph_values (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorAdd action actionProduct
      alphabet vectorProduct vectorEval zeroVector units unitImage vector graph coordinate unit value : M}
    (hOmega : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (functions : ∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2))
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
    (imageSpec : ∀ unit, E unit unitImage ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit)
    (graphSpec : VectorCoefficientGraph E w scalars vectors unitImage zero zeroVector alphabet vectorEval vector graph)
    (unitEdge : EdgeSpec E units coordinate unit) :
    EdgeSpec E graph unit value ↔ EdgeSpec E vector coordinate value := by
  obtain ⟨code, graphCombination, fold⟩ := graphSpec
  obtain ⟨coefficients, n, vectorList, word, hn, coeffMap, vectorInj, wordMap, codePair, terms, assignment⟩ := graphCombination
  have unitsInfo := (realize_injection E ![units, domain, vectors] 0 1 2).mp unitInj
  have unitsMap := (realize_mapsTo E ![units, domain, vectors] 0 1 2).mp unitsInfo.1
  have coordinateIn := edge_mem_domain E unitsMap.1 unitEdge
  have unitIn := (imageSpec unit).mpr ⟨coordinate, coordinateIn, unitEdge⟩
  obtain ⟨image, canonicalImage, getTags⟩ := exists_coordinateTags E model (n := n) (vectorList := vectorList) unitInj
  have imageEq : image = unitImage := model_extensionality E model fun x => (canonicalImage x).trans (imageSpec x).symm
  obtain ⟨tags, tagInj, tagValues⟩ := getTags (imageEq.symm ▸ vectorInj)
  have tagMap := (realize_mapsTo E ![tags, n, domain] 0 1 2).mp
    ((realize_injection E ![tags, n, domain] 0 1 2).mp tagInj).1
  have listMap := (realize_mapsTo E ![vectorList, n, unitImage] 0 1 2).mp
    ((realize_injection E ![vectorList, n, unitImage] 0 1 2).mp vectorInj).1
  have wordTerms (i : M) (hi : E i n) : ∃ coefficient target tagUnit letter,
      EdgeSpec E coefficients i coefficient ∧ EdgeSpec E tags i target ∧
      EdgeSpec E units target tagUnit ∧ EdgeSpec E word i letter ∧
      OrderedPairSpec E letter coefficient tagUnit := by
    obtain ⟨coefficient, listed, letter, ce, le, we, pair⟩ := terms i hi
    obtain ⟨target, te, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagMap.1).2 i hi
    obtain ⟨_, tagUnit, le', ue⟩ := (tagValues i target).mp te
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![vectorList, n] 0 1).mp listMap.1).2 i hi
    have eq := (unique listed le).trans (unique tagUnit le').symm
    subst listed
    exact ⟨coefficient, target, tagUnit, letter, ce, te, ue, we, pair⟩
  have forward (v : M) (edge : EdgeSpec E graph unit v) : EdgeSpec E vector coordinate v := by
    have targetCase : (∃ i, E i n ∧ EdgeSpec E tags i coordinate ∧ EdgeSpec E coefficients i v) ∨
        (¬ HasTag E tags coordinate n ∧ v = zero) := by
      rcases ((assignment.2 unit v).mp edge).2 with ⟨i, listed, ce⟩ | ⟨absent, eq⟩
      · have hi := edge_mem_domain E listMap.1 listed
        obtain ⟨target, tag, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagMap.1).2 i hi
        obtain ⟨_, other, otherListed, otherUnit⟩ := (tagValues i target).mp tag
        obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![vectorList, n] 0 1).mp listMap.1).2 i hi
        have eqUnit := (unique other otherListed).trans (unique unit listed).symm
        subst other
        have eqCoord := unitsInfo.2 target coordinate unit (tagMap.2 i target hi tag) coordinateIn otherUnit unitEdge
        exact .inl ⟨i, hi, eqCoord ▸ tag, ce⟩
      · have noTag : ¬ HasTag E tags coordinate n := by
          rintro ⟨i, _, tag⟩
          obtain ⟨_, other, listed, otherUnit⟩ := (tagValues i coordinate).mp tag
          obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![units, domain] 0 1).mp unitsMap.1).2 coordinate coordinateIn
          have eqUnit := (unique other otherUnit).trans (unique unit unitEdge).symm
          exact absent ⟨i, eqUnit ▸ listed⟩
        exact .inr ⟨noTag, eq⟩
    have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
      (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
        ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
    obtain ⟨evaluation, _, evalValues⟩ := exists_coordinateEvaluation E model coordinateIn functions
    obtain ⟨scalarProduct, scalarEval, scalarProductCart, scalarEvalMap, scalarValues⟩ :=
      exists_scalarCombinationStep E model coordinateIn functions scalarCart field.scalarLaws.addGroup.2.2.1
        field.scalarLaws.mulMap setup.1
    obtain ⟨k, _, succK⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 n hn
    have scalarFold := tracker_computes_coordinateFold E model hOmega hn succK field scalarCart scalarValues
      wordMap codePair tagInj coeffMap coordinateIn (fun c u e => unitValues c u e coordinate) wordTerms targetCase
    exact coordinate_wordFold_simulation E model hOmega coordinateIn functions scalarCart
      field.scalarLaws.addGroup.2.2.1 field.scalarLaws.mulMap actionCart actionMap addSpec actionSpec setup
      scalarProductCart scalarEvalMap scalarValues evalValues zeroIn zeroValues fold scalarFold
  constructor
  · exact forward value
  · intro vectorEdge
    obtain ⟨other, otherEdge, _⟩ := ((realize_functionOn E ![graph, unitImage] 0 1).mp assignment.1).2 unit unitIn
    have otherVector := forward other otherEdge
    have vectorIn := wordFold_result_mem E fold
    have vectorMap := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp (functions vector vectorIn)
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp vectorMap.1).2 coordinate coordinateIn
    have eq := (unique other otherVector).trans (unique value vectorEdge).symm
    exact eq ▸ otherEdge

/-- Under the coordinate-unit injection, abstract coefficient support is
exactly the vector's original nonzero coordinate support. -/
theorem coordinateCoefficientSupport_matches (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorAdd action actionProduct
      alphabet vectorProduct vectorEval zeroVector units unitImage vector graph coordinate unit
      coordinateSupport basisSupport : M}
    (hOmega : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (functions : ∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2))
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
    (imageSpec : ∀ unit, E unit unitImage ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit)
    (graphSpec : VectorCoefficientGraph E w scalars vectors unitImage zero zeroVector alphabet vectorEval vector graph)
    (unitEdge : EdgeSpec E units coordinate unit)
    (coordinateSpec : SupportSpec E domain zero vector coordinateSupport)
    (basisSupportSpec : SupportSpec E unitImage zero graph basisSupport) :
    E coordinate coordinateSupport ↔ E unit basisSupport := by
  have unitsMap := (realize_mapsTo E ![units, domain, vectors] 0 1 2).mp
    ((realize_injection E ![units, domain, vectors] 0 1 2).mp unitInj).1
  have coordinateIn := edge_mem_domain E unitsMap.1 unitEdge
  have unitIn := (imageSpec unit).mpr ⟨coordinate, coordinateIn, unitEdge⟩
  have valueSpec (v : M) := coordinateCoefficientGraph_values E model hOmega field functions actionCart actionMap
    addSpec actionSpec setup zeroIn zeroValues unitInj unitValues imageSpec graphSpec (value := v) unitEdge
  constructor
  · intro h
    obtain ⟨_, v, edge, nonzero⟩ := (coordinateSpec coordinate).mp h
    exact (basisSupportSpec unit).mpr ⟨unitIn, v, (valueSpec v).mpr edge, nonzero⟩
  · intro h
    obtain ⟨_, v, edge, nonzero⟩ := (basisSupportSpec unit).mp h
    exact (coordinateSpec coordinate).mpr ⟨coordinateIn, v, (valueSpec v).mp edge, nonzero⟩

/-- For an independent family of finitely supported functions, the vectors
with any specified finite coordinate support form an internally finite set. -/
theorem exists_finite_exactCoordinateSupport_group (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd action actionProduct
      alphabet vectorProduct vectorEval zeroVector units unitImage generating d : M}
    (hOmega : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (functions : ∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit → ∀ x y,
      EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (imageSpec : ∀ unit, E unit unitImage ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit)
    (basisSpec : BasisSpec E w scalars vectors unitImage zero zeroVector alphabet vectorEval)
    (independent : Independent E w scalars vectors generating zero zeroVector alphabet vectorEval)
    (dFinite : Realize E ![d] finiteFormula) (dSub : ∀ x, E x d → E x domain) :
    ∃ group, Realize E ![group] finiteFormula ∧ ∀ v, E v group ↔
      E v generating ∧ SupportSpec E domain zero v d := by
  have ui := (realize_injection E ![units, domain, vectors] 0 1 2).mp unitInj
  have um := (realize_mapsTo E ![units, domain, vectors] 0 1 2).mp ui.1
  obtain ⟨dUnits, dUnitsSpec⟩ := exists_image E model um.1 dSub
  obtain ⟨restricted, restrictedOn, restrictedEdges⟩ := exists_graphRestriction E model um.1 dSub
  have dUnitsFinite : Realize E ![dUnits] finiteFormula :=
    finite_image_of_finite_domain E model restrictedOn dFinite (fun b => by
      rw [dUnitsSpec b]
      constructor
      · rintro ⟨x, hx, edge⟩
        exact ⟨x, hx, (restrictedEdges x b).mpr ⟨hx, edge⟩⟩
      · rintro ⟨x, hx, edge⟩
        exact ⟨x, hx, ((restrictedEdges x b).mp edge).2⟩)
  have dUnitsSub (b : M) (hb : E b dUnits) : E b unitImage := by
    obtain ⟨x, hx, edge⟩ := (dUnitsSpec b).mp hb
    exact (imageSpec b).mpr ⟨x, dSub x hx, edge⟩
  have imageAt (x b : M) (hx : E x domain) (edge : EdgeSpec E units x b) :
      E b dUnits ↔ E x d := by
    constructor
    · intro hb
      obtain ⟨y, hy, ye⟩ := (dUnitsSpec b).mp hb
      have same := ui.2 y x b (dSub y hy) hx ye edge
      exact same ▸ hy
    · intro hd
      exact (dUnitsSpec b).mpr ⟨x, hd, edge⟩
  obtain ⟨finiteSpace, coefficientMap, finiteSpec, coeffInj, _, coeffSpec⟩ :=
    exists_basisCoefficientBijection E model hOmega field space setup basisSpec
  have coeffMap := (realize_injection E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffInj |>.1
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  obtain ⟨group, groupFinite, groupSpec⟩ := exists_finite_exactSupport_group E model hOmega field space setup
    basisSpec finiteSpec coeffMap coeffSpec dUnitsFinite dUnitsSub independent
  have supportEquiv (v graph : M) (vIn : E v vectors) (edge : EdgeSpec E coefficientMap v graph) :
      SupportSpec E unitImage zero graph dUnits ↔ SupportSpec E domain zero v d := by
    obtain ⟨actual, actualSpec⟩ := exists_vectorSupport E model v zero domain
    have actualSupport : SupportSpec E domain zero v actual := actualSpec
    have graphIn := coeffInfo.2 v graph vIn edge
    obtain ⟨_, graphSupport, _, graphSupportSpec⟩ := (finiteSpec graph).mp graphIn
    have graphVector := ((coeffSpec v graph).mp edge).2
    have supportMatch (x b : M) (ue : EdgeSpec E units x b) : E x actual ↔ E b graphSupport :=
      coordinateCoefficientSupport_matches E model hOmega field functions space.productCart space.actionMap
        addSpec actionSpec setup space.additiveGroup.1 zeroValues unitInj unitValues imageSpec graphVector ue
        actualSupport graphSupportSpec
    have actualEq : actual = d ↔ graphSupport = dUnits := by
      constructor
      · intro equal
        apply model_extensionality E model
        intro b
        constructor
        · intro hb
          have bIn := ((graphSupportSpec b).mp hb).1
          obtain ⟨x, hx, ue⟩ := (imageSpec b).mp bIn
          exact (imageAt x b hx ue).mpr (equal ▸ ((supportMatch x b ue).mpr hb))
        · intro hb
          obtain ⟨x, hx, ue⟩ := (dUnitsSpec b).mp hb
          exact (supportMatch x b ue).mp (equal.symm ▸ hx)
      · intro equal
        apply model_extensionality E model
        intro x
        constructor
        · intro hx
          have xIn := ((actualSupport x).mp hx).1
          obtain ⟨b, ue, _⟩ := ((realize_functionOn E ![units, domain] 0 1).mp um.1).2 x xIn
          exact (imageAt x b xIn ue).mp (equal ▸ ((supportMatch x b ue).mp hx))
        · intro hx
          have xIn := dSub x hx
          obtain ⟨b, ue, _⟩ := ((realize_functionOn E ![units, domain] 0 1).mp um.1).2 x xIn
          exact (supportMatch x b ue).mpr (equal.symm ▸ (imageAt x b xIn ue).mpr hx)
    have coordEq : SupportSpec E domain zero v d ↔ actual = d := by
      constructor
      · intro spec
        exact model_extensionality E model fun x => (actualSupport x).trans (spec x).symm
      · intro equal
        exact equal ▸ actualSupport
    have basisEq : SupportSpec E unitImage zero graph dUnits ↔ graphSupport = dUnits := by
      constructor
      · intro spec
        exact model_extensionality E model fun x => (graphSupportSpec x).trans (spec x).symm
      · intro equal
        exact equal ▸ graphSupportSpec
    exact basisEq.trans (actualEq.symm.trans coordEq.symm)
  refine ⟨group, groupFinite, fun v => ?_⟩
  rw [groupSpec v]
  constructor
  · rintro ⟨vIn, graph, edge, support⟩
    exact ⟨vIn, (supportEquiv v graph (independent.1 v vIn) edge).mp support⟩
  · rintro ⟨vIn, support⟩
    obtain ⟨graph, edge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2
      v (independent.1 v vIn)
    exact ⟨vIn, graph, edge, (supportEquiv v graph (independent.1 v vIn) edge).mpr support⟩

#print axioms coordinateCoefficientGraph_values
#print axioms coordinateCoefficientSupport_matches
#print axioms exists_finite_exactCoordinateSupport_group

end OAI.PartitionConsistency.InternalCoordinateCoefficientValues
