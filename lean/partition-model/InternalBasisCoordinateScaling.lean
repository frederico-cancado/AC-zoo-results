import InternalBasisCoordinateAddition
import InternalAdditiveFunctional
import InternalFiniteFoldScaling

/-! Scalar multiplication for internal basis coordinate constructions. -/

namespace OAI.PartitionConsistency.InternalBasisCoordinateScaling

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalZeroWordFold
open InternalGroupTable InternalFunctionVectorSpace InternalLinearBasis InternalAdditiveFunctional
open InternalAlignedWordFolds InternalAlignedCombinationAddition InternalCombinationReordering
open InternalFiniteFoldScaling

variable {M : Type*} (E : M → M → Prop)

/-- Multiplication by a fixed scalar is an internally defined additive
endomorphism of the vector space. -/
theorem exists_vectorMultiplier (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action scalar : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (scalarIn : E scalar scalars) :
    ∃ multiplier, AdditiveFunctional E vectors vectors add add multiplier ∧
      ∀ v result, EdgeSpec E multiplier v result ↔ E v vectors ∧ StepValue E action scalar v result := by
  let p : Formula 4 := stepValue 0 1 2 3
  have meaning (v result : M) : Realize E (Fin.snoc (Fin.snoc ![action, scalar] v) result) p ↔
      StepValue E action scalar v result := realize_stepValue E _ 0 1 2 3
  have actionInfo := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  have total (v : M) (hv : E v vectors) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![action, scalar] v) result) p := by
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model scalar v
    have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
      ⟨scalar, v, scalarIn, hv, ordered⟩
    obtain ⟨result, edge, unique⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionInfo.1).2 pair pairIn
    refine ⟨result, (meaning v result).mpr ⟨pair, ordered, edge⟩, ?_⟩
    intro other h
    obtain ⟨pair', ordered', edge'⟩ := (meaning v other).mp h
    have eq := orderedPair_unique E model ordered' ordered
    subst pair'
    exact unique other edge'
  obtain ⟨multiplier, on, edges⟩ := exists_functionGraph E model p ![action, scalar] vectors total
  have spec (v result : M) : EdgeSpec E multiplier v result ↔ E v vectors ∧ StepValue E action scalar v result :=
    (realize_edge E ![multiplier, v, result] 0 1 2).symm.trans
      ((edges v result).trans (and_congr_right fun _ => meaning v result))
  have maps : Realize E ![multiplier, vectors, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![multiplier, vectors, vectors] 0 1 2).mpr ⟨on, ?_⟩
    intro v result hv edge
    obtain ⟨_, pair, ordered, pairEdge⟩ := (spec v result).mp edge
    have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
      ⟨scalar, v, scalarIn, hv, ordered⟩
    exact actionInfo.2 pair result pairIn pairEdge
  refine ⟨multiplier, ⟨maps, ?_⟩, spec⟩
  intro x y xy sx sy sxy sum hx hy xyStep esx esy esxy sumStep
  exact space.vectorDistrib scalar x y xy sx sy sxy sum scalarIn hx hy xyStep
    ((spec x sx).mp esx).2 ((spec y sy).mp esy).2 ((spec xy sxy).mp esxy).2 sumStep

/-- Pointwise scaling of coefficients in two aligned combination words
scales their vector-fold values. -/
theorem combinationFold_scale_aligned (model : Models E ZF)
    {w scalars scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval scalar n tags coeffA coeffB wordA wordB codeA codeB outA outB : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (scalarIn : E scalar scalars)
    (tagMap : Realize E ![tags, n, vectors] (mapsTo 0 1 2))
    (coeffMapA : Realize E ![coeffA, n, scalars] (mapsTo 0 1 2))
    (coeffMapB : Realize E ![coeffB, n, scalars] (mapsTo 0 1 2))
    (wordMapA : Realize E ![wordA, n, alphabet] (mapsTo 0 1 2))
    (wordMapB : Realize E ![wordB, n, alphabet] (mapsTo 0 1 2))
    (pairA : OrderedPairSpec E codeA n wordA) (pairB : OrderedPairSpec E codeB n wordB)
    (wordEdgesA : ∀ i letter, EdgeSpec E wordA i letter ↔ E i n ∧
      ∃ a v, EdgeSpec E coeffA i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v)
    (wordEdgesB : ∀ i letter, EdgeSpec E wordB i letter ↔ E i n ∧
      ∃ a v, EdgeSpec E coeffB i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v)
    (pointwise : ∀ i a b, E i n → EdgeSpec E coeffA i a → EdgeSpec E coeffB i b → StepValue E scalarMul scalar a b)
    (foldA : WordFold E w alphabet eval vectors zero codeA outA)
    (foldB : WordFold E w alphabet eval vectors zero codeB outB) : StepValue E action scalar outA outB := by
  obtain ⟨letterMap, letterMapSpec, letterSpec⟩ := exists_scaledLetterMap E model setup.1 space.productCart space.actionMap
  obtain ⟨scaledA, scaledCodeA, scaledMapA, scaledPairA, scaledEdgesA, scaledFoldA⟩ :=
    exists_scaledWordFold E model omegaSpec hn space.additiveGroup space.actionMap setup letterMapSpec letterSpec wordMapA pairA foldA
  obtain ⟨scaledB, scaledCodeB, scaledMapB, scaledPairB, scaledEdgesB, scaledFoldB⟩ :=
    exists_scaledWordFold E model omegaSpec hn space.additiveGroup space.actionMap setup letterMapSpec letterSpec wordMapB pairB foldB
  obtain ⟨multiplier, functional, multiplierSpec⟩ := exists_vectorMultiplier E model space scalarIn
  have multiplierInfo := (realize_mapsTo E ![multiplier, vectors, vectors] 0 1 2).mp functional.1
  have tagInfo := (realize_mapsTo E ![tags, n, vectors] 0 1 2).mp tagMap
  have coeffInfoA := (realize_mapsTo E ![coeffA, n, scalars] 0 1 2).mp coeffMapA
  have coeffInfoB := (realize_mapsTo E ![coeffB, n, scalars] 0 1 2).mp coeffMapB
  have scaledInfoA := (realize_mapsTo E ![scaledA, n, vectors] 0 1 2).mp scaledMapA
  have scaledTerm (word coeff scaled : M)
      (wordEdges : ∀ i letter, EdgeSpec E word i letter ↔ E i n ∧
        ∃ a v, EdgeSpec E coeff i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v)
      (scaledEdges : ∀ i result, EdgeSpec E scaled i result ↔ E i n ∧
        ∃ letter, EdgeSpec E word i letter ∧ EdgeSpec E letterMap letter result)
      (i result : M) (edge : EdgeSpec E scaled i result) :
      ∃ a v, EdgeSpec E coeff i a ∧ EdgeSpec E tags i v ∧ StepValue E action a v result := by
    obtain ⟨_, letter, wordEdge, letterEdge⟩ := (scaledEdges i result).mp edge
    obtain ⟨_, a, v, ca, tv, pair⟩ := (wordEdges i letter).mp wordEdge
    obtain ⟨_, a', v', pair', step⟩ := (letterSpec letter result).mp letterEdge
    obtain ⟨eqA, eqV⟩ := orderedPair_injective E pair' pair
    subst a'
    subst v'
    exact ⟨a, v, ca, tv, step⟩
  have aligned (i av bv : M) (hi : E i n) (ea : EdgeSpec E scaledA i av)
      (eb : EdgeSpec E scaledB i bv) : EdgeSpec E multiplier av bv := by
    obtain ⟨a, va, ca, ta, actionA⟩ := scaledTerm wordA coeffA scaledA wordEdgesA scaledEdgesA i av ea
    obtain ⟨b, vb, cb, tb, actionB⟩ := scaledTerm wordB coeffB scaledB wordEdgesB scaledEdgesB i bv eb
    obtain ⟨_, _, uniqueTag⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagInfo.1).2 i hi
    have eq := (uniqueTag vb tb).trans (uniqueTag va ta).symm
    subst vb
    have avIn := scaledInfoA.2 i av hi ea
    obtain ⟨image, imageEdge, _⟩ := ((realize_functionOn E ![multiplier, vectors] 0 1).mp multiplierInfo.1).2 av avIn
    have imageStep := ((multiplierSpec av image).mp imageEdge).2
    have same := space.actionAssoc scalar a b va av image bv scalarIn (coeffInfoA.2 i a hi ca)
      (coeffInfoB.2 i b hi cb) (tagInfo.2 i va hi ta) (pointwise i a b hi ca cb) actionA imageStep actionB
    exact same ▸ imageEdge
  have zeroImage := additiveFunctional_zero E model space.additiveGroup space.additiveGroup functional
  have image := wordFold_operationHom E model omegaSpec scaledPairA scaledPairB scaledFoldA scaledFoldB aligned zeroImage
    (by
      intro x y x' y' z z' hx hy hx' hy' ex ey sumV sumS
      exact additiveFunctional_operationImage E space.additiveGroup functional hx hy ex ey sumV sumS)
  exact ((multiplierSpec outA outB).mp image).2

#print axioms combinationFold_scale_aligned

#print axioms exists_vectorMultiplier

end OAI.PartitionConsistency.InternalBasisCoordinateScaling
