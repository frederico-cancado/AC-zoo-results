import InternalBasisCoordinateScaling

/-! Pointwise laws of coefficient graphs over independent sets. -/

namespace OAI.PartitionConsistency.InternalIndependentCoefficientLaws

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalZeroWordFold
open InternalGroupTable InternalFunctionVectorSpace InternalLinearBasis InternalIndexedCombination
open InternalAlignedWordFolds InternalAlignedCombinationAddition InternalCombinationReordering
open InternalFiniteFoldScaling InternalBasisCoordinates InternalBasisCoefficientGraph
open InternalCombinationCodeUnique InternalBasisCoordinateUniqueness InternalBasisPaddingInvariant
open InternalBasisCoordinateAddition InternalBasisCoordinateScaling InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

theorem independentCoefficientGraph_add (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval x y z graphX graphY graphZ basisVector a b c : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSub : ∀ v, E v basis → E v vectors)
    (independent : ∀ code coefficients, Combination E w scalars basis alphabet code coefficients →
      WordFold E w alphabet eval vectors zero code zero → ∀ i c, EdgeSpec E coefficients i c → c = scalarZero)
    (graphSpecX : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval x graphX)
    (graphSpecY : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval y graphY)
    (graphSpecZ : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval z graphZ)
    (sum : StepValue E add x y z) (basisIn : E basisVector basis)
    (edgeX : EdgeSpec E graphX basisVector a) (edgeY : EdgeSpec E graphY basisVector b)
    (edgeZ : EdgeSpec E graphZ basisVector c) : StepValue E scalarAdd a b c := by
  classical
  obtain ⟨codeX, graphXSpec, foldX⟩ := graphSpecX
  obtain ⟨codeY, graphYSpec, foldY⟩ := graphSpecY
  obtain ⟨codeZ, graphZSpec, foldZ⟩ := graphSpecZ
  have gxCopy := graphXSpec
  have gyCopy := graphYSpec
  have gzCopy := graphZSpec
  obtain ⟨coeffX, nx, tx, wx, hnx, cmx, tix, wmx, px, termsX, assignX⟩ := graphXSpec
  obtain ⟨coeffY, ny, ty, wy, hny, cmy, tiy, wmy, py, termsY, assignY⟩ := graphYSpec
  have combX : Combination E w scalars basis alphabet codeX coeffX := ⟨nx, tx, wx, hnx, cmx, tix, wmx, px, termsX⟩
  have combY : Combination E w scalars basis alphabet codeY coeffY := ⟨ny, ty, wy, hny, cmy, tiy, wmy, py, termsY⟩
  obtain ⟨n, tags, paddedX, ca, ga, wa, paddedY, cb, gb, wb, hn, tagsInj,
    combA, foldA, pairA, wordEdgesA, combB, foldB, pairB, wordEdgesB,
    coeffEdgesA, coeffEdgesB, graphA, graphB, supportA, supportB⟩ :=
    exists_commonTagCombinations E model omegaSpec field space setup basisSub combX combY foldX foldY
  have sameA := combinationGraph_unique E model graphA gxCopy
  have sameB := combinationGraph_unique E model graphB gyCopy
  subst ga
  subst gb
  obtain ⟨na, ta, fa, _, coeffMapA, _, wordMapA, pairA', _⟩ := combA
  obtain ⟨nb, tb, fb, _, coeffMapB, _, wordMapB, pairB', _⟩ := combB
  obtain ⟨ea, ewa⟩ := orderedPair_injective E pairA' pairA
  obtain ⟨eb, ewb⟩ := orderedPair_injective E pairB' pairB
  subst na
  subst fa
  subst nb
  subst fb
  obtain ⟨sumCoeff, sumCode, sumWord, sumValue, sumMap, sumEdges, sumComb, sumFold, sumStep, sumPair, sumWordEdges⟩ :=
    exists_sumCombination E model omegaSpec hn field space setup basisSub tagsInj coeffMapA coeffMapB
      wordMapA wordMapB pairA pairB wordEdgesA wordEdgesB foldA foldB
  have xIn := wordFold_result_mem E foldX
  have yIn := wordFold_result_mem E foldY
  have sumIn := wordFold_result_mem E sumFold
  have zIn := wordFold_result_mem E foldZ
  have vectorCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨_, _, uniqueSum⟩ := existsUnique_stepValue E model vectorCart space.additiveGroup.2.2.1 xIn yIn
  have eqSum := (uniqueSum sumValue ⟨sumIn, sumStep⟩).trans (uniqueSum z ⟨zIn, sum⟩).symm
  subst sumValue
  obtain ⟨sumGraph, _, _, sumAssignment⟩ :=
    InternalBasisCoefficientGraph.exists_coefficientAssignment E model omegaSpec hn field.scalarLaws.addGroup.1 tagsInj sumMap
  have sumCombCopy := sumComb
  obtain ⟨ns, ts, ws, _, _, _, sumWordMap, sumPair', _⟩ := sumCombCopy
  obtain ⟨ens, ews⟩ := orderedPair_injective E sumPair' sumPair
  subst ns
  subst ws
  have sumWordInfo := (realize_mapsTo E ![sumWord, n, alphabet] 0 1 2).mp sumWordMap
  have sumTerms (i : M) (hi : E i n) : ∃ d v letter, EdgeSpec E sumCoeff i d ∧
      EdgeSpec E tags i v ∧ EdgeSpec E sumWord i letter ∧ OrderedPairSpec E letter d v := by
    obtain ⟨letter, edge, _⟩ := ((realize_functionOn E ![sumWord, n] 0 1).mp sumWordInfo.1).2 i hi
    obtain ⟨_, d, v, ed, et, pair⟩ := (sumWordEdges i letter).mp edge
    exact ⟨d, v, letter, ed, et, edge, pair⟩
  have sumGraphSpec : CombinationGraph E w scalars basis scalarZero alphabet sumCode sumGraph :=
    ⟨sumCoeff, n, tags, sumWord, hn, sumMap, tagsInj, sumWordMap, sumPair, sumTerms, sumAssignment⟩
  have sameGraph := basisCombinationGraph_unique_of_independent E model omegaSpec field space setup basisSub independent sumGraphSpec gzCopy sumFold foldZ
  subst sumGraph
  have tagInfo := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp
    ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have scalarGroup := field.scalarLaws.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  by_cases occurs : ∃ i, E i n ∧ EdgeSpec E tags i basisVector
  · obtain ⟨i, hi, tag⟩ := occurs
    have caEdge := (coeffEdgesA i a).mpr ⟨hi, basisVector, tag, edgeX⟩
    have cbEdge := (coeffEdgesB i b).mpr ⟨hi, basisVector, tag, edgeY⟩
    have aIn := ((realize_mapsTo E ![ca, n, scalars] 0 1 2).mp coeffMapA).2 i a hi caEdge
    have bIn := ((realize_mapsTo E ![cb, n, scalars] 0 1 2).mp coeffMapB).2 i b hi cbEdge
    obtain ⟨d, ⟨_, scalarStep⟩, _⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 aIn bIn
    have sumCoeffEdge := (sumEdges i d).mpr ⟨hi, a, b, caEdge, cbEdge, scalarStep⟩
    have graphEdge := (sumAssignment.2 basisVector d).mpr ⟨basisIn, .inl ⟨i, tag, sumCoeffEdge⟩⟩
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![graphZ, basis] 0 1).mp sumAssignment.1).2 basisVector basisIn
    have eq := (unique d graphEdge).trans (unique c edgeZ).symm
    exact eq ▸ scalarStep
  · have az : a = scalarZero := by
      by_contra ne
      exact occurs (supportA basisVector a edgeX ne)
    have bz : b = scalarZero := by
      by_contra ne
      exact occurs (supportB basisVector b edgeY ne)
    have noTag : ¬ ∃ i, EdgeSpec E tags i basisVector := by
      rintro ⟨i, edge⟩
      exact occurs ⟨i, edge_mem_domain E tagInfo.1 edge, edge⟩
    have zeroEdge := (sumAssignment.2 basisVector scalarZero).mpr ⟨basisIn, .inr ⟨noTag, rfl⟩⟩
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![graphZ, basis] 0 1).mp sumAssignment.1).2 basisVector basisIn
    have cz := (unique c edgeZ).trans (unique scalarZero zeroEdge).symm
    subst a
    subst b
    subst c
    exact (scalarGroup.2.2.2.2.1 scalarZero scalarGroup.1).1


theorem independentCoefficientGraph_scale (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval scalar x y graphX graphY basisVector a b : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSub : ∀ v, E v basis → E v vectors)
    (independent : ∀ code coefficients, Combination E w scalars basis alphabet code coefficients →
      WordFold E w alphabet eval vectors zero code zero → ∀ i c, EdgeSpec E coefficients i c → c = scalarZero)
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
    exists_indexedCombination E model hn setup.1 basisSub tagsInj scaledMap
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
      ⟨tagInfo.1, fun i v hi edge => basisSub v (tagInfo.2 i v hi edge)⟩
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
  have sameGraph := basisCombinationGraph_unique_of_independent E model omegaSpec field space setup basisSub independent scaledGraphSpec graphYSpec scaledFold' foldY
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


#print axioms independentCoefficientGraph_add
#print axioms independentCoefficientGraph_scale

end OAI.PartitionConsistency.InternalIndependentCoefficientLaws
