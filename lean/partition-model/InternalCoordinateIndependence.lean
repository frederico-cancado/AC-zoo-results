import InternalCoordinateTrackerFold

/-!
# Linear independence of internal coordinate units

The proof evaluates each finite zero combination at one of its coordinates.
The prefix tracker identifies that coordinate's coefficient, so it must be
zero. No external enumeration of an internally finite word is used.
-/

namespace OAI.PartitionConsistency.InternalCoordinateIndependence

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis InternalFields InternalFunctionVectorSpace
open InternalPointwiseLaws InternalScalarActionLaws InternalCoordinateEvaluation
open InternalCoordinateTags InternalCoordinateTrackerFold

variable {M : Type*} (E : M → M → Prop)

/-- The internal image of the coordinate-unit injection is linearly
independent in the finite-list sense used by `BasisSpec`. -/
theorem coordinate_units_independent (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorAdd action actionProduct
      alphabet vectorProduct vectorEval zeroVector units unitImage code coefficients : M}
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
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit →
      ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (imageSpec : ∀ unit, E unit unitImage ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit)
    (combination : Combination E w scalars unitImage alphabet code coefficients)
    (zeroFold : WordFold E w alphabet vectorEval vectors zeroVector code zeroVector) :
    ∀ i c, EdgeSpec E coefficients i c → c = zero := by
  intro targetIndex targetCoefficient coefficientEdge
  obtain ⟨n, vectorList, word, hn, coefMap, vectorInj, wordMap, codePair, terms⟩ := combination
  have cm := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coefMap
  have targetIndexIn := InternalWordInduction.edge_mem_domain E cm.1 coefficientEdge
  obtain ⟨image, canonicalImage, getTags⟩ := exists_coordinateTags E model (n := n) (vectorList := vectorList) unitInj
  have imageEq : image = unitImage := model_extensionality E model fun x => (canonicalImage x).trans (imageSpec x).symm
  have vectorInj' : Realize E ![vectorList, n, image] (injection 0 1 2) := imageEq.symm ▸ vectorInj
  obtain ⟨tags, tagInj, tagValues⟩ := getTags vectorInj'
  have tagMap := ((realize_injection E ![tags, n, domain] 0 1 2).mp tagInj).1
  have tm := (realize_mapsTo E ![tags, n, domain] 0 1 2).mp tagMap
  obtain ⟨target, targetTag, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tm.1).2 targetIndex targetIndexIn
  have targetIn := tm.2 targetIndex target targetIndexIn targetTag
  have list := (realize_injection E ![vectorList, n, unitImage] 0 1 2).mp vectorInj
  have lm := (realize_mapsTo E ![vectorList, n, unitImage] 0 1 2).mp list.1
  have wordTerms (i : M) (hi : E i n) : ∃ coefficient coordinate unit letter,
      EdgeSpec E coefficients i coefficient ∧ EdgeSpec E tags i coordinate ∧
      EdgeSpec E units coordinate unit ∧ EdgeSpec E word i letter ∧
      OrderedPairSpec E letter coefficient unit := by
    obtain ⟨coefficient, vector, letter, coefEdge, vectorEdge, wordEdge, letterPair⟩ := terms i hi
    obtain ⟨coordinate, tagEdge, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tm.1).2 i hi
    obtain ⟨_, unit, vectorEdge', unitEdge⟩ := (tagValues i coordinate).mp tagEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![vectorList, n] 0 1).mp lm.1).2 i hi
    have eq := (unique vector vectorEdge).trans (unique unit vectorEdge').symm
    subst vector
    exact ⟨coefficient, coordinate, unit, letter, coefEdge, tagEdge, unitEdge, wordEdge, letterPair⟩
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  obtain ⟨evaluation, _, evaluationValues⟩ := exists_coordinateEvaluation E model targetIn functions
  obtain ⟨scalarProduct, scalarEval, scalarProductCart, scalarEvalMap, scalarValues⟩ :=
    exists_scalarCombinationStep E model targetIn functions scalarCart field.scalarLaws.addGroup.2.2.1
      field.scalarLaws.mulMap setup.1
  obtain ⟨k, hk, succK⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 n hn
  have scalarFold := tracker_computes_coordinateFold E model hOmega hn succK field scalarCart scalarValues
    wordMap codePair tagInj coefMap targetIn (fun coord unit edge => unitValues coord unit edge target)
    wordTerms (.inl ⟨_, targetIndexIn, targetTag, coefficientEdge⟩)
  have coordinateValue := coordinate_wordFold_simulation E model hOmega targetIn functions scalarCart
    field.scalarLaws.addGroup.2.2.1 field.scalarLaws.mulMap actionCart actionMap addSpec actionSpec setup
    scalarProductCart scalarEvalMap scalarValues evaluationValues zeroIn zeroValues zeroFold scalarFold
  exact ((zeroValues target targetCoefficient).mp coordinateValue).2

end OAI.PartitionConsistency.InternalCoordinateIndependence
