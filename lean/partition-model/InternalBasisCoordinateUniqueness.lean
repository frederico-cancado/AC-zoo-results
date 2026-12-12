import InternalCoefficientDifference
import InternalBasisPaddingInvariant
import InternalCombinationCodeUnique

/-! Uniqueness of basis coefficient graphs across arbitrary expansions. -/

namespace OAI.PartitionConsistency.InternalBasisCoordinateUniqueness

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold
open InternalLinearBasis InternalFunctionVectorSpace InternalBasisCoefficientGraph InternalCombinationCodeUnique
open InternalBasisPaddingInvariant InternalCoefficientDifference InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

/-- Two encoded basis expansions of the same vector determine the same
coefficient graph on the whole basis. -/
theorem basisCombinationGraph_unique_of_independent (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval codeA codeB graphA graphB value : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSub : ∀ v, E v basis → E v vectors)
    (independent : ∀ code coefficients, Combination E w scalars basis alphabet code coefficients →
      WordFold E w alphabet eval vectors zero code zero → ∀ i c, EdgeSpec E coefficients i c → c = scalarZero)
    (graphSpecA : CombinationGraph E w scalars basis scalarZero alphabet codeA graphA)
    (graphSpecB : CombinationGraph E w scalars basis scalarZero alphabet codeB graphB)
    (foldA : WordFold E w alphabet eval vectors zero codeA value)
    (foldB : WordFold E w alphabet eval vectors zero codeB value) : graphA = graphB := by
  classical
  have graphSpecACopy := graphSpecA
  have graphSpecBCopy := graphSpecB
  obtain ⟨coeffA, nA, tagsA, wordA, hnA, cmA, tiA, wmA, pairA, termsA, assignA⟩ := graphSpecA
  obtain ⟨coeffB, nB, tagsB, wordB, hnB, cmB, tiB, wmB, pairB, termsB, assignB⟩ := graphSpecB
  have combA : Combination E w scalars basis alphabet codeA coeffA :=
    ⟨nA, tagsA, wordA, hnA, cmA, tiA, wmA, pairA, termsA⟩
  have combB : Combination E w scalars basis alphabet codeB coeffB :=
    ⟨nB, tagsB, wordB, hnB, cmB, tiB, wmB, pairB, termsB⟩
  obtain ⟨n, tags, paddedA, ca, ga, wa, paddedB, cb, gb, wb, hn, tagsInj,
    paddedCombA, paddedFoldA, paddedPairA, wordEdgesA, paddedCombB, paddedFoldB, paddedPairB, wordEdgesB,
    coeffEdgesA, coeffEdgesB, graphA', graphB', supportA, supportB⟩ :=
    exists_commonTagCombinations E model omegaSpec field space setup basisSub combA combB foldA foldB
  have gaEq := combinationGraph_unique E model graphA' graphSpecACopy
  have gbEq := combinationGraph_unique E model graphB' graphSpecBCopy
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
  have coeffEq := alignedCombination_coefficients_unique_of_independent E model omegaSpec hn field space setup basisSub independent tagsInj
    coeffMapA coeffMapB wordMapA wordMapB paddedPairA paddedPairB wordEdgesA wordEdgesB paddedFoldA paddedFoldB
  have tagInfo := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp
    ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have onA := assignA.1
  have onB := assignB.1
  have matchingAtoB (v a i : M) (hi : E i n) (tag : EdgeSpec E tags i v) (edge : EdgeSpec E graphA v a) :
      EdgeSpec E graphB v a := by
    have ceA := (coeffEdgesA i a).mpr ⟨hi, v, tag, edge⟩
    have ceB : EdgeSpec E cb i a := coeffEq ▸ ceA
    obtain ⟨_, v', tag', edge'⟩ := (coeffEdgesB i a).mp ceB
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagInfo.1).2 i hi
    have eq := (unique v' tag').trans (unique v tag).symm
    exact eq ▸ edge'
  have matchingBtoA (v a i : M) (hi : E i n) (tag : EdgeSpec E tags i v) (edge : EdgeSpec E graphB v a) :
      EdgeSpec E graphA v a := by
    have ceB := (coeffEdgesB i a).mpr ⟨hi, v, tag, edge⟩
    have ceA : EdgeSpec E ca i a := coeffEq.symm ▸ ceB
    obtain ⟨_, v', tag', edge'⟩ := (coeffEdgesA i a).mp ceA
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagInfo.1).2 i hi
    have eq := (unique v' tag').trans (unique v tag).symm
    exact eq ▸ edge'
  apply graph_eq_of_edges E model onA onB
  intro v a
  constructor
  · intro edge
    by_cases occurs : ∃ i, E i n ∧ EdgeSpec E tags i v
    · obtain ⟨i, hi, tag⟩ := occurs
      exact matchingAtoB v a i hi tag edge
    · have eqA : a = scalarZero := by
        by_contra ne
        exact occurs (supportA v a edge ne)
      have vIn := ((assignA.2 v a).mp edge).1
      obtain ⟨b, eb, _⟩ := ((realize_functionOn E ![graphB, basis] 0 1).mp onB).2 v vIn
      have eqB : b = scalarZero := by
        by_contra ne
        exact occurs (supportB v b eb ne)
      exact eqA.symm ▸ eqB ▸ eb
  · intro edge
    by_cases occurs : ∃ i, E i n ∧ EdgeSpec E tags i v
    · obtain ⟨i, hi, tag⟩ := occurs
      exact matchingBtoA v a i hi tag edge
    · have eqB : a = scalarZero := by
        by_contra ne
        exact occurs (supportB v a edge ne)
      have vIn := ((assignB.2 v a).mp edge).1
      obtain ⟨b, eb, _⟩ := ((realize_functionOn E ![graphA, basis] 0 1).mp onA).2 v vIn
      have eqA : b = scalarZero := by
        by_contra ne
        exact occurs (supportA v b eb ne)
      exact eqB.symm ▸ eqA ▸ eb


theorem basisCombinationGraph_unique (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval codeA codeB graphA graphB value : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (graphSpecA : CombinationGraph E w scalars basis scalarZero alphabet codeA graphA)
    (graphSpecB : CombinationGraph E w scalars basis scalarZero alphabet codeB graphB)
    (foldA : WordFold E w alphabet eval vectors zero codeA value)
    (foldB : WordFold E w alphabet eval vectors zero codeB value) : graphA = graphB := by
  exact basisCombinationGraph_unique_of_independent E model omegaSpec field space setup basisSpec.1 basisSpec.2.2
    graphSpecA graphSpecB foldA foldB

#print axioms basisCombinationGraph_unique_of_independent
#print axioms basisCombinationGraph_unique

end OAI.PartitionConsistency.InternalBasisCoordinateUniqueness
