import InternalBasisCoordinateAddition
import InternalAdditiveFunctional
import InternalFiniteFoldScaling

/-! Scalar multiplication for internal basis coordinate constructions. -/

namespace OAI.PartitionConsistency.InternalBasisCoordinateScaling

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalZeroWordFold
open InternalGroupTable InternalFunctionVectorSpace InternalLinearBasis InternalAdditiveFunctional
open InternalAlignedWordFolds InternalAlignedCombinationAddition InternalCombinationReordering
open InternalFiniteFoldScaling InternalBasisCoordinates InternalBasisCoefficientGraph
open InternalCombinationCodeUnique InternalBasisCoordinateUniqueness InternalIndexedCombination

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

/-- A combination presentation determines exactly the letter at each
index from the corresponding scalar and tag. -/
theorem combination_wordEdges (model : Models E ZF)
    {w scalars basis alphabet code coefficients : M}
    (combination : Combination E w scalars basis alphabet code coefficients) :
    ∃ n tags word, E n w ∧ Realize E ![coefficients, n, scalars] (mapsTo 0 1 2) ∧
      Realize E ![tags, n, basis] (injection 0 1 2) ∧
      Realize E ![word, n, alphabet] (mapsTo 0 1 2) ∧ OrderedPairSpec E code n word ∧
      (∀ i, E i n → ∃ a v letter, EdgeSpec E coefficients i a ∧ EdgeSpec E tags i v ∧
        EdgeSpec E word i letter ∧ OrderedPairSpec E letter a v) ∧
      ∀ i letter, EdgeSpec E word i letter ↔ E i n ∧
        ∃ a v, EdgeSpec E coefficients i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v := by
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩ := combination
  have ci := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have ti := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp
    ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have wi := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap
  refine ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, ?_⟩
  intro i letter
  constructor
  · intro edge
    have hi := edge_mem_domain E wi.1 edge
    obtain ⟨a, v, l, ca, tv, wl, lp⟩ := terms i hi
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![word, n] 0 1).mp wi.1).2 i hi
    have eq := (unique l wl).trans (unique letter edge).symm
    subst l
    exact ⟨hi, a, v, ca, tv, lp⟩
  · rintro ⟨hi, a, v, ca, tv, lp⟩
    obtain ⟨a', v', l, ca', tv', wl, lp'⟩ := terms i hi
    obtain ⟨_, _, uniqueC⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp ci.1).2 i hi
    obtain ⟨_, _, uniqueT⟩ := ((realize_functionOn E ![tags, n] 0 1).mp ti.1).2 i hi
    have ea := (uniqueC a' ca').trans (uniqueC a ca).symm
    have ev := (uniqueT v' tv').trans (uniqueT v tv).symm
    subst a'
    subst v'
    have eq := orderedPair_unique E model lp' lp
    exact eq ▸ wl

/-- Coefficient graphs commute with scalar multiplication at every basis
vector. -/
theorem basisCoefficientGraph_scale (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval scalar x y graphX graphY basisVector a b : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (scalarIn : E scalar scalars) (basisIn : E basisVector basis)
    (graphSpecX : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval x graphX)
    (graphSpecY : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval y graphY)
    (scale : StepValue E action scalar x y)
    (edgeX : EdgeSpec E graphX basisVector a) (edgeY : EdgeSpec E graphY basisVector b) :
    StepValue E scalarMul scalar a b := by
  classical
  obtain ⟨codeX, graphXSpec, foldX⟩ := graphSpecX
  obtain ⟨codeY, graphYSpec, foldY⟩ := graphSpecY
  have graphXCopy := graphXSpec
  obtain ⟨coeffX, nx, tx, wx, hnx, cmx, tix, wmx, px, termsX, assignX⟩ := graphXSpec
  have combX : Combination E w scalars basis alphabet codeX coeffX := ⟨nx, tx, wx, hnx, cmx, tix, wmx, px, termsX⟩
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, wordEdges⟩ :=
    combination_wordEdges E model combX
  obtain ⟨graph, _, _, assignment⟩ :=
    exists_coefficientAssignment E model omegaSpec hn field.scalarLaws.addGroup.1 tagsInj coeffMap
  have graphSpec : CombinationGraph E w scalars basis scalarZero alphabet codeX graph :=
    ⟨coeffX, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩
  have eqGraph := combinationGraph_unique E model graphSpec graphXCopy
  subst graph
  obtain ⟨multiplier, multiplierFunctional, multiplierEdges⟩ :=
    exists_scalarMultiplier E model field.scalarLaws scalarIn
  obtain ⟨scaledCoeff, scaledMap, scaledEdges⟩ := exists_composition E model coeffMap multiplierFunctional.1
  obtain ⟨scaledCode, scaledWord, scaledComb, scaledPair, scaledWordMap, scaledWordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 basisSpec.1 tagsInj scaledMap
  have scaledCodeSpec : Realize E ![w, alphabet, scaledCode] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, scaledCode] 0 1 2).mpr ⟨n, hn, scaledWord, scaledWordMap, scaledPair⟩
  obtain ⟨scaledValue, ⟨scaledValueIn, scaledFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 scaledCodeSpec
  have scaledFold' := (realize_wordFold E ![w, alphabet, eval, vectors, zero, scaledCode, scaledValue] 0 1 2 3 4 5 6).mp scaledFold
  have tagInfo := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp
    ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have coeffInfo := (realize_mapsTo E ![coeffX, n, scalars] 0 1 2).mp coeffMap
  have tagMap : Realize E ![tags, n, vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![tags, n, vectors] 0 1 2).mpr
      ⟨tagInfo.1, fun i v hi edge => basisSpec.1 v (tagInfo.2 i v hi edge)⟩
  have pointwise (i a b : M) (hi : E i n) (ea : EdgeSpec E coeffX i a) (eb : EdgeSpec E scaledCoeff i b) :
      StepValue E scalarMul scalar a b := by
    obtain ⟨_, a', ea', multEdge⟩ := (scaledEdges i b).mp eb
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![coeffX, n] 0 1).mp coeffInfo.1).2 i hi
    have eq := (unique a' ea').trans (unique a ea).symm
    subst a'
    exact ((multiplierEdges a b).mp multEdge).2
  have vectorScale := combinationFold_scale_aligned E model omegaSpec hn space setup scalarIn tagMap coeffMap scaledMap
    wordMap scaledWordMap pair scaledPair wordEdges scaledWordEdges pointwise foldX scaledFold'
  have xIn := wordFold_result_mem E foldX
  have yIn := wordFold_result_mem E foldY
  have actionInfo := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  obtain ⟨inputPair, inputOrdered⟩ := orderedPair_exists E model scalar x
  have inputIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart inputPair).mpr
    ⟨scalar, x, scalarIn, xIn, inputOrdered⟩
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionInfo.1).2 inputPair inputIn
  have scaleEdge (out : M) (step : StepValue E action scalar x out) : EdgeSpec E action inputPair out := by
    obtain ⟨p, hp, edge⟩ := step
    have eq := orderedPair_unique E model hp inputOrdered
    exact eq ▸ edge
  have sameValue := (unique scaledValue (scaleEdge scaledValue vectorScale)).trans (unique y (scaleEdge y scale)).symm
  subst scaledValue
  obtain ⟨scaledGraph, _, _, scaledAssignment⟩ :=
    exists_coefficientAssignment E model omegaSpec hn field.scalarLaws.addGroup.1 tagsInj scaledMap
  have scaledTerms (i : M) (hi : E i n) : ∃ d v letter, EdgeSpec E scaledCoeff i d ∧
      EdgeSpec E tags i v ∧ EdgeSpec E scaledWord i letter ∧ OrderedPairSpec E letter d v := by
    have info := (realize_mapsTo E ![scaledWord, n, alphabet] 0 1 2).mp scaledWordMap
    obtain ⟨letter, edge, _⟩ := ((realize_functionOn E ![scaledWord, n] 0 1).mp info.1).2 i hi
    obtain ⟨_, d, v, ed, et, lp⟩ := (scaledWordEdges i letter).mp edge
    exact ⟨d, v, letter, ed, et, edge, lp⟩
  have scaledGraphSpec : CombinationGraph E w scalars basis scalarZero alphabet scaledCode scaledGraph :=
    ⟨scaledCoeff, n, tags, scaledWord, hn, scaledMap, tagsInj, scaledWordMap, scaledPair, scaledTerms, scaledAssignment⟩
  have sameGraph := basisCombinationGraph_unique E model omegaSpec field space setup basisSpec scaledGraphSpec graphYSpec scaledFold' foldY
  subst scaledGraph
  have scalarGroup := field.scalarLaws.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  by_cases occurs : ∃ i, E i n ∧ EdgeSpec E tags i basisVector
  · obtain ⟨i, hi, tag⟩ := occurs
    have aIn : E a scalars := by
      have ca : EdgeSpec E coeffX i a := by
        have graphValue := ((assignment.2 basisVector a).mp edgeX).2
        rcases graphValue with ⟨j, tj, cj⟩ | ⟨absent, _⟩
        · have injInfo := (realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj
          have eq := injInfo.2 j i basisVector (edge_mem_domain E tagInfo.1 tj) hi tj tag
          subst j
          exact cj
        · exact (absent ⟨i, tag⟩).elim
      exact coeffInfo.2 i a hi ca
    obtain ⟨d, ⟨_, scalarStep⟩, _⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap scalarIn aIn
    have ca : EdgeSpec E coeffX i a := by
      rcases ((assignment.2 basisVector a).mp edgeX).2 with ⟨j, tj, cj⟩ | ⟨absent, _⟩
      · have injInfo := (realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj
        have eq := injInfo.2 j i basisVector (edge_mem_domain E tagInfo.1 tj) hi tj tag
        subst j
        exact cj
      · exact (absent ⟨i, tag⟩).elim
    have multiplierEdge := (multiplierEdges a d).mpr ⟨aIn, scalarStep⟩
    have scaledCoeffEdge := (scaledEdges i d).mpr ⟨hi, a, ca, multiplierEdge⟩
    have graphEdge := (scaledAssignment.2 basisVector d).mpr ⟨basisIn, .inl ⟨i, tag, scaledCoeffEdge⟩⟩
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![graphY, basis] 0 1).mp scaledAssignment.1).2 basisVector basisIn
    have eq := (unique d graphEdge).trans (unique b edgeY).symm
    exact eq ▸ scalarStep
  · have noTag : ¬ ∃ i, EdgeSpec E tags i basisVector := by
      rintro ⟨i, edge⟩
      exact occurs ⟨i, edge_mem_domain E tagInfo.1 edge, edge⟩
    have az := ((assignment.2 basisVector a).mp edgeX).2
    have eqA : a = scalarZero := by
      rcases az with ⟨i, tag, _⟩ | ⟨_, eq⟩
      · exact (noTag ⟨i, tag⟩).elim
      · exact eq
    have zeroEdge := (scaledAssignment.2 basisVector scalarZero).mpr ⟨basisIn, .inr ⟨noTag, rfl⟩⟩
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![graphY, basis] 0 1).mp scaledAssignment.1).2 basisVector basisIn
    have eqB := (unique b edgeY).trans (unique scalarZero zeroEdge).symm
    subst a
    subst b
    exact field.scalarLaws.zeroAbsorbs scalar scalarIn

/-- A coordinate function defined by coefficient-graph evaluation
commutes with scalar multiplication. -/
theorem basisCoordinate_preserves_scalar (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval coefficientMap coordinate basisVector scalar x y a b : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (basisIn : E basisVector basis) (scalarIn : E scalar scalars)
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (coordinateSpec : ∀ vector value, EdgeSpec E coordinate vector value ↔ E vector vectors ∧
      ∃ graph, EdgeSpec E coefficientMap vector graph ∧ EdgeSpec E graph basisVector value)
    (scale : StepValue E action scalar x y)
    (coordX : EdgeSpec E coordinate x a) (coordY : EdgeSpec E coordinate y b) : StepValue E scalarMul scalar a b := by
  obtain ⟨_, gx, gxEdge, ea⟩ := (coordinateSpec x a).mp coordX
  obtain ⟨_, gy, gyEdge, eb⟩ := (coordinateSpec y b).mp coordY
  exact basisCoefficientGraph_scale E model omegaSpec field space setup basisSpec scalarIn basisIn
    ((coeffSpec x gx).mp gxEdge).2 ((coeffSpec y gy).mp gyEdge).2 scale ea eb

/-- Each supplied basis vector induces an internal additive and
scalar-preserving coordinate functional. -/
theorem exists_linearBasisCoordinate (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval basisVector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (basisIn : E basisVector basis) :
    ∃ coordinate, AdditiveFunctional E vectors scalars add scalarAdd coordinate ∧
      (∀ scalar x y a b, E scalar scalars → E x vectors → StepValue E action scalar x y →
        EdgeSpec E coordinate x a → EdgeSpec E coordinate y b → StepValue E scalarMul scalar a b) ∧
      ∃ coefficientMap,
        (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
          VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
        (∀ vector value, EdgeSpec E coordinate vector value ↔ E vector vectors ∧
          ∃ graph, EdgeSpec E coefficientMap vector graph ∧ EdgeSpec E graph basisVector value) := by
  obtain ⟨coefficientMap, coordinate, _, coordinateMap, coeffSpec, coordinateSpec⟩ :=
    exists_basisCoordinateFunction E model omegaSpec field space setup basisSpec basisIn
  have scalarGroup := field.scalarLaws.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have coordInfo := (realize_mapsTo E ![coordinate, vectors, scalars] 0 1 2).mp coordinateMap
  have additive : AdditiveFunctional E vectors scalars add scalarAdd coordinate := by
    refine ⟨coordinateMap, ?_⟩
    intro x y z a b c sum hx hy sumVector ea eb ec sumScalar
    have step := InternalBasisCoordinateAddition.basisCoordinate_preserves_add E model omegaSpec field space setup basisSpec
      basisIn coeffSpec coordinateSpec sumVector ea eb ec
    have ain := coordInfo.2 x a hx ea
    have bin := coordInfo.2 y b hy eb
    have cin := ((realize_mapsTo E ![coordinate, vectors, scalars] 0 1 2).mp coordinateMap).2 z c
      ((coordinateSpec z c).mp ec).1 ec
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 ain bin
    have sumIn : E sum scalars := by
      obtain ⟨p, ordered, edge⟩ := sumScalar
      have hp := ((realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mp scalarCart p).mpr ⟨a, b, ain, bin, ordered⟩
      exact ((realize_mapsTo E ![scalarAdd, scalarSquare, scalars] 0 1 2).mp scalarGroup.2.2.1).2 p sum hp edge
    exact (unique c ⟨cin, step⟩).trans (unique sum ⟨sumIn, sumScalar⟩).symm
  refine ⟨coordinate, additive, ?_, coefficientMap, coeffSpec, coordinateSpec⟩
  intro scalar x y a b hs hx actionStep ex ey
  exact basisCoordinate_preserves_scalar E model omegaSpec field space setup basisSpec basisIn hs coeffSpec coordinateSpec actionStep ex ey

/-- Every nonzero vector is separated from zero by an internal linear
functional taking a nonzero scalar value. -/
theorem basis_linear_nonzero_separation (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (vectorIn : E vector vectors) (nonzero : vector ≠ zero) :
    ∃ functional value, AdditiveFunctional E vectors scalars add scalarAdd functional ∧
      (∀ scalar x y a b, E scalar scalars → E x vectors → StepValue E action scalar x y →
        EdgeSpec E functional x a → EdgeSpec E functional y b → StepValue E scalarMul scalar a b) ∧
      EdgeSpec E functional vector value ∧ value ≠ scalarZero := by
  obtain ⟨basisVector, coordinate, value, coeffMap, basisIn, _, coordEdge, valueNonzero, coeffSpec, coordSpec⟩ :=
    nonzero_has_nonzero_basisCoordinate E model omegaSpec field space setup basisSpec vectorIn nonzero
  obtain ⟨linearCoordinate, additive, scalarPreserves, coeffMap', coeffSpec', coordSpec'⟩ :=
    exists_linearBasisCoordinate E model omegaSpec field space setup basisSpec basisIn
  obtain ⟨_, graph, graphEdge, valueEdge⟩ := (coordSpec vector value).mp coordEdge
  have graphEdge' := (coeffSpec' vector graph).mpr ((coeffSpec vector graph).mp graphEdge)
  have coordEdge' := (coordSpec' vector value).mpr ⟨vectorIn, graph, graphEdge', valueEdge⟩
  exact ⟨linearCoordinate, value, additive, scalarPreserves, coordEdge', valueNonzero⟩

#print axioms basis_linear_nonzero_separation

#print axioms exists_linearBasisCoordinate
#print axioms basisCoordinate_preserves_scalar

#print axioms basisCoefficientGraph_scale

#print axioms combination_wordEdges

#print axioms combinationFold_scale_aligned

#print axioms exists_vectorMultiplier

end OAI.PartitionConsistency.InternalBasisCoordinateScaling
