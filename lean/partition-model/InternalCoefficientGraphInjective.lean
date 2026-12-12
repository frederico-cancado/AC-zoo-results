import InternalBasisCoordinates

/-! Equal coefficient graphs evaluate to equal vectors. -/

namespace OAI.PartitionConsistency.InternalCoefficientGraphInjective

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordFold InternalZeroWordFold InternalLinearBasis InternalFunctionVectorSpace
open InternalPointwiseOperations InternalBasisCoefficientGraph InternalCombinationCodeUnique InternalBasisPaddingInvariant InternalBasisCoordinates

variable {M : Type*} (E : M → M → Prop)

/-- Two finite combinations represented by the same coefficient graph have
the same value. Independence of the generating set is unnecessary. -/
theorem combinationGraph_same_implies_equal (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval codeA codeB graph x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (graphA : CombinationGraph E w scalars generating scalarZero alphabet codeA graph)
    (graphB : CombinationGraph E w scalars generating scalarZero alphabet codeB graph)
    (foldA : WordFold E w alphabet eval vectors zero codeA x)
    (foldB : WordFold E w alphabet eval vectors zero codeB y) : x = y := by
  have copyA := graphA
  have copyB := graphB
  obtain ⟨coeffA, nA, tagsA, wordA, hnA, cmA, tiA, wmA, pairA, termsA, _⟩ := graphA
  obtain ⟨coeffB, nB, tagsB, wordB, hnB, cmB, tiB, wmB, pairB, termsB, _⟩ := graphB
  have combA : Combination E w scalars generating alphabet codeA coeffA :=
    ⟨nA, tagsA, wordA, hnA, cmA, tiA, wmA, pairA, termsA⟩
  have combB : Combination E w scalars generating alphabet codeB coeffB :=
    ⟨nB, tagsB, wordB, hnB, cmB, tiB, wmB, pairB, termsB⟩
  obtain ⟨n, tags, paddedA, ca, ga, wa, paddedB, cb, gb, wb, hn, tagsInj,
    paddedCombA, paddedFoldA, paddedPairA, wordEdgesA, paddedCombB, paddedFoldB, paddedPairB, wordEdgesB,
    coeffEdgesA, coeffEdgesB, graphA', graphB', _, _⟩ :=
    exists_commonTagCombinations E model omegaSpec field space setup generatingSub combA combB foldA foldB
  have gaEq := combinationGraph_unique E model graphA' copyA
  have gbEq := combinationGraph_unique E model graphB' copyB
  subst ga
  subst gb
  obtain ⟨na, ta, fa, _, coeffMapA, _, wordMapA, pairA', _⟩ := paddedCombA
  obtain ⟨nb, tb, fb, _, coeffMapB, _, wordMapB, pairB', _⟩ := paddedCombB
  obtain ⟨eqNa, eqWa⟩ := orderedPair_injective E pairA' paddedPairA
  obtain ⟨eqNb, eqWb⟩ := orderedPair_injective E pairB' paddedPairB
  subst na
  subst fa
  subst nb
  subst fb
  have coeffEq : ca = cb := graph_eq_of_edges E model
    ((realize_mapsTo E ![ca, n, scalars] 0 1 2).mp coeffMapA).1
    ((realize_mapsTo E ![cb, n, scalars] 0 1 2).mp coeffMapB).1
    (fun i a => (coeffEdgesA i a).trans (coeffEdgesB i a).symm)
  subst cb
  have wordEq : wa = wb := graph_eq_of_edges E model
    ((realize_mapsTo E ![wa, n, alphabet] 0 1 2).mp wordMapA).1
    ((realize_mapsTo E ![wb, n, alphabet] 0 1 2).mp wordMapB).1
    (fun i letter => (wordEdgesA i letter).trans (wordEdgesB i letter).symm)
  subst wb
  have codeEq := orderedPair_unique E model paddedPairB paddedPairA
  subst paddedB
  have codeSpec : Realize E ![w, alphabet, paddedA] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, paddedA] 0 1 2).mpr ⟨n, hn, wa, wordMapA, paddedPairA⟩
  obtain ⟨_, _, unique⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1 space.additiveGroup.1 codeSpec
  exact (unique x ⟨wordFold_result_mem E paddedFoldA, (realize_wordFold E _ 0 1 2 3 4 5 6).mpr paddedFoldA⟩).trans
    (unique y ⟨wordFold_result_mem E paddedFoldB, (realize_wordFold E _ 0 1 2 3 4 5 6).mpr paddedFoldB⟩).symm

/-- A shared coefficient graph determines its vector. -/
theorem vectorCoefficientGraph_same_implies_equal (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval graph x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (graphX : VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval x graph)
    (graphY : VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval y graph) : x = y := by
  obtain ⟨codeA, graphA, foldA⟩ := graphX
  obtain ⟨codeB, graphB, foldB⟩ := graphY
  exact combinationGraph_same_implies_equal E model omegaSpec field space setup generatingSub graphA graphB foldA foldB

#print axioms combinationGraph_same_implies_equal
#print axioms vectorCoefficientGraph_same_implies_equal

end OAI.PartitionConsistency.InternalCoefficientGraphInjective
