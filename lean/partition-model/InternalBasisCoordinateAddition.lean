import InternalBasisCoordinates
import InternalAlignedCombinationAddition
import InternalIndexedCombination
import InternalPointwiseOperations

/-! Addition of the coefficients of encoded basis expansions. -/

namespace OAI.PartitionConsistency.InternalBasisCoordinateAddition

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalZeroWordFold
open InternalGroupTable InternalFunctionVectorSpace InternalLinearBasis InternalIndexedCombination
open InternalAlignedCombinationAddition InternalPointwiseOperations InternalBasisCoordinates
open InternalBasisPaddingInvariant InternalCombinationCodeUnique InternalBasisCoefficientGraph
open InternalBasisCoordinateUniqueness

variable {M : Type*} (E : M → M → Prop)

/-- Add coefficients of aligned combinations pointwise, producing an
encoded combination whose fold is their vector sum. -/
theorem exists_sumCombination (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval n tags coeffA coeffB wordA wordB codeA codeB valueA valueB : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSub : ∀ v, E v basis → E v vectors)
    (tagsInj : Realize E ![tags, n, basis] (injection 0 1 2))
    (coeffMapA : Realize E ![coeffA, n, scalars] (mapsTo 0 1 2))
    (coeffMapB : Realize E ![coeffB, n, scalars] (mapsTo 0 1 2))
    (wordMapA : Realize E ![wordA, n, alphabet] (mapsTo 0 1 2))
    (wordMapB : Realize E ![wordB, n, alphabet] (mapsTo 0 1 2))
    (pairA : OrderedPairSpec E codeA n wordA) (pairB : OrderedPairSpec E codeB n wordB)
    (wordEdgesA : ∀ i letter, EdgeSpec E wordA i letter ↔ E i n ∧
      ∃ a v, EdgeSpec E coeffA i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v)
    (wordEdgesB : ∀ i letter, EdgeSpec E wordB i letter ↔ E i n ∧
      ∃ a v, EdgeSpec E coeffB i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v)
    (foldA : WordFold E w alphabet eval vectors zero codeA valueA)
    (foldB : WordFold E w alphabet eval vectors zero codeB valueB) :
    ∃ sumCoeff sumCode sumWord sumValue,
      Realize E ![sumCoeff, n, scalars] (mapsTo 0 1 2) ∧
      (∀ i c, EdgeSpec E sumCoeff i c ↔ E i n ∧
        ∃ a b, EdgeSpec E coeffA i a ∧ EdgeSpec E coeffB i b ∧ StepValue E scalarAdd a b c) ∧
      Combination E w scalars basis alphabet sumCode sumCoeff ∧
      WordFold E w alphabet eval vectors zero sumCode sumValue ∧ StepValue E add valueA valueB sumValue ∧
      OrderedPairSpec E sumCode n sumWord ∧
      (∀ i letter, EdgeSpec E sumWord i letter ↔ E i n ∧
        ∃ a v, EdgeSpec E sumCoeff i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v) := by
  have scalarGroup := field.scalarLaws.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  obtain ⟨sumCoeff, sumMap, sumEdges⟩ := exists_pointwiseFunction E model scalarCart scalarGroup.2.2.1 coeffMapA coeffMapB
  obtain ⟨sumCode, sumWord, sumCombination, sumPair, sumWordMap, sumWordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 basisSub tagsInj sumMap
  have sumCodeSpec : Realize E ![w, alphabet, sumCode] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, sumCode] 0 1 2).mpr ⟨n, hn, sumWord, sumWordMap, sumPair⟩
  obtain ⟨sumValue, ⟨_, sumFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 sumCodeSpec
  have sumFold' := (realize_wordFold E ![w, alphabet, eval, vectors, zero, sumCode, sumValue] 0 1 2 3 4 5 6).mp sumFold
  have tagInfo := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp
    ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have tagMap : Realize E ![tags, n, vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![tags, n, vectors] 0 1 2).mpr
      ⟨tagInfo.1, fun i v hi edge => basisSub v (tagInfo.2 i v hi edge)⟩
  have infoA := (realize_mapsTo E ![coeffA, n, scalars] 0 1 2).mp coeffMapA
  have infoB := (realize_mapsTo E ![coeffB, n, scalars] 0 1 2).mp coeffMapB
  have pointwise (i a b c : M) (hi : E i n) (ea : EdgeSpec E coeffA i a) (eb : EdgeSpec E coeffB i b)
      (ec : EdgeSpec E sumCoeff i c) : StepValue E scalarAdd a b c := by
    obtain ⟨_, a', b', ea', eb', step⟩ := (sumEdges i c).mp ec
    obtain ⟨_, _, uniqueA⟩ := ((realize_functionOn E ![coeffA, n] 0 1).mp infoA.1).2 i hi
    obtain ⟨_, _, uniqueB⟩ := ((realize_functionOn E ![coeffB, n] 0 1).mp infoB.1).2 i hi
    have eqA := (uniqueA a' ea').trans (uniqueA a ea).symm
    have eqB := (uniqueB b' eb').trans (uniqueB b eb).symm
    subst a'
    subst b'
    exact step
  have sumStep := combinationFold_add_aligned E model omegaSpec hn space setup tagMap coeffMapA coeffMapB sumMap
    wordMapA wordMapB sumWordMap pairA pairB sumPair wordEdgesA wordEdgesB sumWordEdges pointwise foldA foldB sumFold'
  exact ⟨sumCoeff, sumCode, sumWord, sumValue, sumMap, sumEdges, sumCombination, sumFold', sumStep, sumPair, sumWordEdges⟩

/-- The coefficient graphs of a vector sum add pointwise on the basis. -/
theorem basisCoefficientGraph_add (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval x y z graphX graphY graphZ basisVector a b c : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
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
    exists_commonTagCombinations E model omegaSpec field space setup basisSpec.1 combX combY foldX foldY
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
    exists_sumCombination E model omegaSpec hn field space setup basisSpec.1 tagsInj coeffMapA coeffMapB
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
  have sameGraph := basisCombinationGraph_unique E model omegaSpec field space setup basisSpec sumGraphSpec gzCopy sumFold foldZ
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

/-- A coordinate function defined by coefficient-graph evaluation
preserves addition. -/
theorem basisCoordinate_preserves_add (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval coefficientMap coordinate basisVector x y z a b c : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (basisIn : E basisVector basis)
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (coordinateSpec : ∀ vector value, EdgeSpec E coordinate vector value ↔ E vector vectors ∧
      ∃ graph, EdgeSpec E coefficientMap vector graph ∧ EdgeSpec E graph basisVector value)
    (sum : StepValue E add x y z)
    (coordX : EdgeSpec E coordinate x a) (coordY : EdgeSpec E coordinate y b)
    (coordZ : EdgeSpec E coordinate z c) : StepValue E scalarAdd a b c := by
  obtain ⟨_, gx, gxEdge, ea⟩ := (coordinateSpec x a).mp coordX
  obtain ⟨_, gy, gyEdge, eb⟩ := (coordinateSpec y b).mp coordY
  obtain ⟨_, gz, gzEdge, ec⟩ := (coordinateSpec z c).mp coordZ
  exact basisCoefficientGraph_add E model omegaSpec field space setup basisSpec
    ((coeffSpec x gx).mp gxEdge).2 ((coeffSpec y gy).mp gyEdge).2 ((coeffSpec z gz).mp gzEdge).2
    sum basisIn ea eb ec

#print axioms basisCoordinate_preserves_add

#print axioms basisCoefficientGraph_add

#print axioms exists_sumCombination

end OAI.PartitionConsistency.InternalBasisCoordinateAddition
