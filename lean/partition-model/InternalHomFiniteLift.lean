import InternalAlignedWordFolds
import InternalEvaluationHomomorphism
import InternalFiniteChoice

/-! Finite folds preserve an internally supplied family of homomorphic lifts. -/

namespace OAI.PartitionConsistency.InternalHomFiniteLift

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordFold InternalWordInduction InternalZeroWordFold
  InternalGroupTable InternalEvaluationHomomorphism InternalAlignedWordFolds InternalFiniteChoice

variable {M : Type*} (E : M → M → Prop)

/-- An internal finite sequence of lifts has a product lifting the product of
its images. The sequence must itself be internal: the theorem does not assume
that arbitrary external choices can be collected into a set. -/
theorem finiteWord_has_lift (model : Models E ZF)
    {w source sourceSquare sourceOp sourceOne target targetSquare targetOp targetOne hom
      n sourceWord targetWord sourceCode targetCode targetResult : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (homSpec : GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom)
    (sourceMap : Realize E ![sourceWord, n, source] (mapsTo 0 1 2))
    (sourcePair : OrderedPairSpec E sourceCode n sourceWord)
    (targetPair : OrderedPairSpec E targetCode n targetWord)
    (aligned : ∀ i x y, E i n → EdgeSpec E sourceWord i x → EdgeSpec E targetWord i y → EdgeSpec E hom x y)
    (targetFold : WordFold E w target targetOp target targetOne targetCode targetResult) :
    ∃ result, E result source ∧ EdgeSpec E hom result targetResult := by
  have sourceCart : Realize E ![sourceSquare, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![sourceSquare, source, source] 0 1 2).mpr
      ((realize_cartesian E ![sourceSquare, source] 0 1 1).mp sourceGroup.2.1)
  have targetCart : Realize E ![targetSquare, target, target] (cartesian 0 1 2) :=
    (realize_cartesian E ![targetSquare, target, target] 0 1 2).mpr
      ((realize_cartesian E ![targetSquare, target] 0 1 1).mp targetGroup.2.1)
  have codeSpec : Realize E ![w, source, sourceCode] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, source, sourceCode] 0 1 2).mpr ⟨n, hn, sourceWord, sourceMap, sourcePair⟩
  obtain ⟨result, ⟨resultIn, resultFold⟩, _⟩ :=
    existsUnique_wordFold E model omegaSpec sourceCart sourceGroup.2.2.1 sourceGroup.1 codeSpec
  have sourceFold := (realize_wordFold E _ 0 1 2 3 4 5 6).mp resultFold
  have homMap := (realize_mapsTo E ![hom, source, target] 0 1 2).mp homSpec.1
  have homOn := (realize_functionOn E ![hom, source] 0 1).mp homMap.1
  refine ⟨result, resultIn, ?_⟩
  apply wordFold_operationHom E model omegaSpec sourcePair targetPair sourceFold targetFold aligned homSpec.2.1
  intro x y x' y' z z' hx hy hx' hy' ex ey sourceStep targetStep
  obtain ⟨out, ⟨outIn, outStep⟩, outUnique⟩ :=
    existsUnique_stepValue E model sourceCart sourceGroup.2.2.1 hx hy
  have outEq := outUnique z ⟨by
    obtain ⟨pair, pairSpec, edge⟩ := sourceStep
    have pairIn : E pair sourceSquare := ((realize_cartesian E ![sourceSquare, source, source] 0 1 2).mp sourceCart pair).mpr
      ⟨x, y, hx, hy, pairSpec⟩
    exact ((realize_mapsTo E ![sourceOp, sourceSquare, source] 0 1 2).mp sourceGroup.2.2.1).2 pair z pairIn edge,
    sourceStep⟩
  subst z
  obtain ⟨image, imageEdge, _⟩ := homOn.2 out outIn
  have imageIn := homMap.2 out image outIn imageEdge
  have imageStep := homSpec.2.2 x y out x' y' image outStep ex ey imageEdge
  obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model targetCart targetGroup.2.2.1 hx' hy'
  have same := (unique image ⟨imageIn, imageStep⟩).trans (unique z' ⟨by
    obtain ⟨pair, pairSpec, edge⟩ := targetStep
    have pairIn : E pair targetSquare := ((realize_cartesian E ![targetSquare, target, target] 0 1 2).mp targetCart pair).mpr
      ⟨x', y', hx', hy', pairSpec⟩
    exact ((realize_mapsTo E ![targetOp, targetSquare, target] 0 1 2).mp targetGroup.2.2.1).2 pair z' pairIn edge,
    targetStep⟩).symm
  exact same ▸ imageEdge

/-- A finite internal word whose letters each have a preimage has a preimage
for its fold. Finite choice is proved internally from ZF. -/
theorem finiteWord_has_lift_of_letter_preimages (model : Models E ZF)
    {w source sourceSquare sourceOp sourceOne target targetSquare targetOp targetOne hom
      n targetWord targetCode targetResult : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (homSpec : GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom)
    (targetMap : Realize E ![targetWord, n, target] (mapsTo 0 1 2))
    (targetPair : OrderedPairSpec E targetCode n targetWord)
    (preimages : ∀ i y, E i n → EdgeSpec E targetWord i y →
      ∃ x, E x source ∧ EdgeSpec E hom x y)
    (targetFold : WordFold E w target targetOp target targetOne targetCode targetResult) :
    ∃ result, E result source ∧ EdgeSpec E hom result targetResult := by
  let p : Formula 4 := .ex ((edge 0 2 4).conj (edge 1 3 4))
  have meaning (i x : M) : Realize E (Fin.snoc (Fin.snoc ![targetWord, hom] i) x) p ↔
      ∃ y, EdgeSpec E targetWord i y ∧ EdgeSpec E hom x y := by
    simp [p, Realize, realize_edge]
  have targetOn := (realize_functionOn E ![targetWord, n] 0 1).mp
    ((realize_mapsTo E ![targetWord, n, target] 0 1 2).mp targetMap).1
  obtain ⟨sourceWord, sourceOn, selection⟩ := exists_bounded_finiteChoiceGraph E model omegaSpec hn p ![targetWord, hom] (by
    intro i hi
    obtain ⟨y, edgeY, _⟩ := targetOn.2 i hi
    obtain ⟨x, xIn, edgeX⟩ := preimages i y hi edgeY
    exact ⟨x, xIn, (meaning i x).mpr ⟨y, edgeY, edgeX⟩⟩)
  have sourceMap : Realize E ![sourceWord, n, source] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![sourceWord, n, source] 0 1 2).mpr
      ⟨sourceOn, fun i x hi edgeX => (selection i x hi edgeX).1⟩
  obtain ⟨sourceCode, sourcePair⟩ := orderedPair_exists E model n sourceWord
  apply finiteWord_has_lift E model omegaSpec hn sourceGroup targetGroup homSpec sourceMap sourcePair targetPair _ targetFold
  intro i x y hi edgeX edgeY
  obtain ⟨other, edgeOther, edgeImage⟩ := (meaning i x).mp (selection i x hi edgeX).2
  obtain ⟨_, _, unique⟩ := targetOn.2 i hi
  have same := (unique other edgeOther).trans (unique y edgeY).symm
  exact same ▸ edgeImage

end OAI.PartitionConsistency.InternalHomFiniteLift
