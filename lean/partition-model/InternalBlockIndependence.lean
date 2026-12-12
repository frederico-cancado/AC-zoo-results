import InternalBlockTags
import InternalCoordinateIndependence

/-!
# Independence of disjoint block indicators

Finite choice tags the blocks in one finite combination. Evaluation at a tag
then isolates its coefficient. This does not choose a coordinate for every
block in the family.
-/

namespace OAI.PartitionConsistency.InternalBlockIndependence

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis InternalFields InternalFunctionVectorSpace
open InternalPointwiseLaws InternalScalarActionLaws InternalCoordinateEvaluation
open InternalCoordinateTags InternalCoordinateTrackerFold InternalBlockIndicators InternalBlockTags
open InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

/-- The image of a disjoint block-indicator injection is linearly independent
in the internal finite-list sense. -/
theorem block_indicators_independent (model : Models E ZF)
    {w domain indices blocks scalars scalarSquare add mul zero one vectors vectorAdd action actionProduct
      alphabet vectorProduct vectorEval zeroVector indicators indicatorImage code coefficients : M}
    (hOmega : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (zeroIn : E zeroVector vectors)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (blockGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (indicatorInj : Realize E ![indicators, indices, vectors] (injection 0 1 2))
    (indicatorValues : ∀ a vector, EdgeSpec E indicators a vector → ∃ set,
      EdgeSpec E blocks a set ∧ IndicatorSpec E domain zero one set vector)
    (blockSub : ∀ a set, E a indices → EdgeSpec E blocks a set → ∀ c, E c set → E c domain)
    (blockNonempty : ∀ a set, E a indices → EdgeSpec E blocks a set → ∃ c, E c set)
    (disjoint : ∀ a b sa sb c, E a indices → E b indices → EdgeSpec E blocks a sa →
      EdgeSpec E blocks b sb → E c sa → E c sb → a = b)
    (imageSpec : ∀ vector, E vector indicatorImage ↔
      ∃ a, E a indices ∧ EdgeSpec E indicators a vector)
    (combination : Combination E w scalars indicatorImage alphabet code coefficients)
    (zeroFold : WordFold E w alphabet vectorEval vectors zeroVector code zeroVector) :
    ∀ i c, EdgeSpec E coefficients i c → c = zero := by
  intro targetIndex targetCoefficient coefficientEdge
  obtain ⟨n, vectorList, word, hn, coefMap, vectorInj, wordMap, codePair, terms⟩ := combination
  have cm := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coefMap
  have targetIndexIn := edge_mem_domain E cm.1 coefficientEdge
  have injImage : Realize E ![indicators, indices, indicatorImage] (injection 0 1 2) := by
    have imgMap := (realize_injection E ![indicators, indices, vectors] 0 1 2).mp indicatorInj
    refine (realize_injection E ![indicators, indices, indicatorImage] 0 1 2).mpr ⟨?_, imgMap.2⟩
    have m := (realize_mapsTo E ![indicators, indices, vectors] 0 1 2).mp imgMap.1
    exact (realize_mapsTo E ![indicators, indices, indicatorImage] 0 1 2).mpr
      ⟨m.1, fun a vector ha edge => (imageSpec vector).mpr ⟨a, ha, edge⟩⟩
  obtain ⟨tags, tagInj, tagValues⟩ := exists_blockTags E model hOmega hn injImage vectorInj
    (fun a vector edge => by obtain ⟨set, h, _⟩ := indicatorValues a vector edge; exact ⟨set, h⟩)
    blockSub blockNonempty disjoint imageSpec
  obtain ⟨tagImage, tagInverse, tagImageSpec, tagInverseInj, tagInverseEdges⟩ := exists_injectionImageInverse E model tagInj
  have inverseMap := ((realize_injection E ![tagInverse, tagImage, n] 0 1 2).mp tagInverseInj).1
  have listMap := ((realize_injection E ![vectorList, n, indicatorImage] 0 1 2).mp vectorInj).1
  obtain ⟨units, _, unitEdges⟩ := exists_composition E model inverseMap listMap
  have tm := (realize_mapsTo E ![tags, n, domain] 0 1 2).mp
    ((realize_injection E ![tags, n, domain] 0 1 2).mp tagInj).1
  obtain ⟨target, targetTag, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tm.1).2 targetIndex targetIndexIn
  have targetIn := tm.2 targetIndex target targetIndexIn targetTag
  obtain ⟨targetVector, targetLabel, targetSet, targetList, targetIndicator, targetBlock, targetMember⟩ :=
    tagValues targetIndex target targetIndexIn targetTag
  have list := (realize_injection E ![vectorList, n, indicatorImage] 0 1 2).mp vectorInj
  have listM := (realize_mapsTo E ![vectorList, n, indicatorImage] 0 1 2).mp list.1
  have indicatorM := (realize_mapsTo E ![indicators, indices, vectors] 0 1 2).mp
    ((realize_injection E ![indicators, indices, vectors] 0 1 2).mp indicatorInj).1
  have targetLabelIn := edge_mem_domain E indicatorM.1 targetIndicator
  have valueAtTarget (coordinate unit : M) (edge : EdgeSpec E units coordinate unit) (y : M) :
      EdgeSpec E unit target y ↔ E target domain ∧
        ((target = coordinate ∧ y = one) ∨ (target ≠ coordinate ∧ y = zero)) := by
    obtain ⟨_, i, invEdge, listEdge⟩ := (unitEdges coordinate unit).mp edge
    obtain ⟨_, hi, tagEdge⟩ := (tagInverseEdges coordinate i).mp invEdge
    obtain ⟨vec, label, set, listEdge', indicatorEdge, blockEdge, member⟩ := tagValues i coordinate hi tagEdge
    obtain ⟨_, _, uniqueVec⟩ := ((realize_functionOn E ![vectorList, n] 0 1).mp listM.1).2 i hi
    have eqVec := (uniqueVec vec listEdge').trans (uniqueVec unit listEdge).symm
    subst vec
    obtain ⟨otherSet, otherBlock, indicator⟩ := indicatorValues label unit indicatorEdge
    have labelIn := edge_mem_domain E indicatorM.1 indicatorEdge
    obtain ⟨_, _, uniqueBlock⟩ := ((realize_functionOn E ![blocks, indices] 0 1).mp blockGraph).2 label labelIn
    have sameSet := (uniqueBlock otherSet otherBlock).trans (uniqueBlock set blockEdge).symm
    subst otherSet
    have inSetIff : E target set ↔ target = coordinate := by
      constructor
      · intro h
        have eqLabel := disjoint targetLabel label targetSet set target targetLabelIn labelIn targetBlock blockEdge targetMember h
        subst label
        obtain ⟨_, _, indicatorUnique⟩ := ((realize_functionOn E ![indicators, indices] 0 1).mp indicatorM.1).2 targetLabel targetLabelIn
        have equalVector := (indicatorUnique targetVector targetIndicator).trans (indicatorUnique unit indicatorEdge).symm
        have equalIndex := list.2 targetIndex i targetVector targetIndexIn hi targetList (equalVector ▸ listEdge)
        subst i
        obtain ⟨_, _, tagUnique⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tm.1).2 targetIndex targetIndexIn
        exact (tagUnique target targetTag).trans (tagUnique coordinate tagEdge).symm
      · intro eq
        exact eq.symm ▸ member
    rw [indicator.2 target y, inSetIff]
  have wordTerms (i : M) (hi : E i n) : ∃ coefficient coordinate unit letter,
      EdgeSpec E coefficients i coefficient ∧ EdgeSpec E tags i coordinate ∧
      EdgeSpec E units coordinate unit ∧ EdgeSpec E word i letter ∧
      OrderedPairSpec E letter coefficient unit := by
    obtain ⟨coefficient, vector, letter, coefEdge, vectorEdge, wordEdge, letterPair⟩ := terms i hi
    obtain ⟨coordinate, tagEdge, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tm.1).2 i hi
    have inverseEdge := (tagInverseEdges coordinate i).mpr
      ⟨(tagImageSpec coordinate).mpr ⟨i, hi, tagEdge⟩, hi, tagEdge⟩
    exact ⟨coefficient, coordinate, vector, letter, coefEdge, tagEdge,
      (unitEdges coordinate vector).mpr ⟨(tagImageSpec coordinate).mpr ⟨i, hi, tagEdge⟩, i, inverseEdge, vectorEdge⟩,
      wordEdge, letterPair⟩
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  obtain ⟨evaluation, _, evaluationValues⟩ := exists_coordinateEvaluation E model targetIn (fun f hf => (full f).mp hf)
  obtain ⟨scalarProduct, scalarEval, scalarProductCart, scalarEvalMap, scalarValues⟩ :=
    exists_scalarCombinationStep E model targetIn (fun f hf => (full f).mp hf) scalarCart field.scalarLaws.addGroup.2.2.1
      field.scalarLaws.mulMap setup.1
  obtain ⟨k, hk, succK⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 n hn
  have scalarFold := tracker_computes_coordinateFold E model hOmega hn succK field scalarCart scalarValues
    wordMap codePair tagInj coefMap targetIn valueAtTarget wordTerms (.inl ⟨_, targetIndexIn, targetTag, coefficientEdge⟩)
  have coordinateValue := coordinate_wordFold_simulation E model hOmega targetIn (fun f hf => (full f).mp hf) scalarCart
    field.scalarLaws.addGroup.2.2.1 field.scalarLaws.mulMap actionCart actionMap addSpec actionSpec setup
    scalarProductCart scalarEvalMap scalarValues evaluationValues zeroIn zeroValues zeroFold scalarFold
  exact ((zeroValues target targetCoefficient).mp coordinateValue).2

end OAI.PartitionConsistency.InternalBlockIndependence
