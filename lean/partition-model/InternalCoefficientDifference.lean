import InternalIndexedCombination
import InternalPointwiseInverses
import InternalPointwiseOperations
import InternalAlignedCombinationAddition

/-! Pointwise differences of internal indexed coefficient lists. -/

namespace OAI.PartitionConsistency.InternalCoefficientDifference

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalPointwiseInverses InternalPointwiseOperations
open InternalWordCodes InternalLinearBasis InternalFunctionVectorSpace InternalIndexedCombination
open InternalAlignedCombinationAddition InternalZeroWordFold

variable {M : Type*} (E : M → M → Prop)

/-- Two internally indexed coefficient functions admit a difference function
satisfying `first + difference = second` at every index. -/
theorem exists_coefficientDifference (model : Models E ZF)
    {indices scalars square add zero first second : M}
    (group : GroupTable E scalars square add zero)
    (comm : ∀ a b ab ba, E a scalars → E b scalars →
      StepValue E add a b ab → StepValue E add b a ba → ab = ba)
    (firstMap : Realize E ![first, indices, scalars] (mapsTo 0 1 2))
    (secondMap : Realize E ![second, indices, scalars] (mapsTo 0 1 2)) :
    ∃ difference, Realize E ![difference, indices, scalars] (mapsTo 0 1 2) ∧
      ∀ i a b d, E i indices → EdgeSpec E first i a → EdgeSpec E second i b →
        EdgeSpec E difference i d → StepValue E add a d b := by
  obtain ⟨inverse, inverseMap, inverseEdges⟩ := exists_productInverse E model group firstMap
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp group.2.1)
  obtain ⟨difference, differenceMap, differenceEdges⟩ :=
    exists_pointwiseFunction E model cart group.2.2.1 secondMap inverseMap
  have firstInfo := (realize_mapsTo E ![first, indices, scalars] 0 1 2).mp firstMap
  have secondInfo := (realize_mapsTo E ![second, indices, scalars] 0 1 2).mp secondMap
  have differenceInfo := (realize_mapsTo E ![difference, indices, scalars] 0 1 2).mp differenceMap
  refine ⟨difference, differenceMap, ?_⟩
  intro i a b d hi fa sb dd
  obtain ⟨_, b', inv, sb', invEdge, bInv⟩ := (differenceEdges i d).mp dd
  obtain ⟨_, invIn, a', fa', aInv, invA⟩ := (inverseEdges i inv).mp invEdge
  obtain ⟨_, _, uniqueA⟩ := ((realize_functionOn E ![first, indices] 0 1).mp firstInfo.1).2 i hi
  obtain ⟨_, _, uniqueB⟩ := ((realize_functionOn E ![second, indices] 0 1).mp secondInfo.1).2 i hi
  have eqA := (uniqueA a' fa').trans (uniqueA a fa).symm
  have eqB := (uniqueB b' sb').trans (uniqueB b sb).symm
  subst a'
  subst b'
  have aIn := firstInfo.2 i a hi fa
  have bIn := secondInfo.2 i b hi sb
  have dIn := differenceInfo.2 i d hi dd
  obtain ⟨da, ⟨daIn, daStep⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 dIn aIn
  have assoc := group.2.2.2.1 b inv a d zero da b bIn invIn aIn bInv invA daStep
    (group.2.2.2.2.1 b bIn).2
  subst da
  obtain ⟨ad, ⟨_, adStep⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 aIn dIn
  have eq := comm a d ad b aIn dIn adStep daStep
  exact eq ▸ adStep

/-- Two combinations over the same tags with the same value have equal
coefficient graphs, by subtracting them and applying basis independence. -/
theorem alignedCombination_coefficients_unique_of_independent (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval n tags coeffA coeffB wordA wordB codeA codeB value : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSub : ∀ v, E v basis → E v vectors)
    (independent : ∀ code coefficients, Combination E w scalars basis alphabet code coefficients →
      WordFold E w alphabet eval vectors zero code zero → ∀ i c, EdgeSpec E coefficients i c → c = scalarZero)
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
    (foldA : WordFold E w alphabet eval vectors zero codeA value)
    (foldB : WordFold E w alphabet eval vectors zero codeB value) : coeffA = coeffB := by
  have scalarGroup := field.scalarLaws.addGroup
  obtain ⟨difference, diffMap, pointwise⟩ := exists_coefficientDifference E model scalarGroup
    field.scalarLaws.addComm coeffMapA coeffMapB
  obtain ⟨diffCode, diffWord, diffCombination, diffPair, diffWordMap, diffWordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 basisSub tagsInj diffMap
  have diffCodeSpec : Realize E ![w, alphabet, diffCode] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, diffCode] 0 1 2).mpr ⟨n, hn, diffWord, diffWordMap, diffPair⟩
  obtain ⟨diffValue, ⟨diffValueIn, diffFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 diffCodeSpec
  have diffFold' := (realize_wordFold E ![w, alphabet, eval, vectors, zero, diffCode, diffValue] 0 1 2 3 4 5 6).mp diffFold
  have tagInfo := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp
    ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have tagMap : Realize E ![tags, n, vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![tags, n, vectors] 0 1 2).mpr
      ⟨tagInfo.1, fun i v hi edge => basisSub v (tagInfo.2 i v hi edge)⟩
  have vectorSum := combinationFold_add_aligned E model omegaSpec hn space setup tagMap coeffMapA diffMap coeffMapB
    wordMapA diffWordMap wordMapB pairA diffPair pairB wordEdgesA diffWordEdges wordEdgesB
    (fun i a d b hi ea ed eb => pointwise i a b d hi ea eb ed) foldA diffFold' foldB
  have valueIn := wordFold_result_mem E foldA
  obtain ⟨inverse, inverseIn, invValue, valueInv⟩ := space.additiveGroup.2.2.2.2.2 value valueIn
  have diffZero := space.additiveGroup.2.2.2.1 inverse value diffValue zero value diffValue zero
    inverseIn valueIn diffValueIn valueInv vectorSum (space.additiveGroup.2.2.2.2.1 diffValue diffValueIn).1 valueInv
  have diffZeroFold : WordFold E w alphabet eval vectors zero diffCode zero := diffZero ▸ diffFold'
  have allZero := independent diffCode difference diffCombination diffZeroFold
  have infoA := (realize_mapsTo E ![coeffA, n, scalars] 0 1 2).mp coeffMapA
  have infoB := (realize_mapsTo E ![coeffB, n, scalars] 0 1 2).mp coeffMapB
  have infoD := (realize_mapsTo E ![difference, n, scalars] 0 1 2).mp diffMap
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have sameAt (i a b : M) (hi : E i n) (ea : EdgeSpec E coeffA i a) (eb : EdgeSpec E coeffB i b) : a = b := by
    obtain ⟨d, ed, _⟩ := ((realize_functionOn E ![difference, n] 0 1).mp infoD.1).2 i hi
    have dz := allZero i d ed
    subst d
    have aIn := infoA.2 i a hi ea
    have bIn := infoB.2 i b hi eb
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 aIn scalarGroup.1
    exact (unique a ⟨aIn, (scalarGroup.2.2.2.2.1 a aIn).2⟩).trans
      (unique b ⟨bIn, pointwise i a b scalarZero hi ea eb ed⟩).symm
  apply InternalPointwiseOperations.graph_eq_of_edges E model infoA.1 infoB.1
  intro i a
  constructor
  · intro edge
    have hi := InternalWordInduction.edge_mem_domain E infoA.1 edge
    obtain ⟨b, eb, _⟩ := ((realize_functionOn E ![coeffB, n] 0 1).mp infoB.1).2 i hi
    exact (sameAt i a b hi edge eb).symm ▸ eb
  · intro edge
    have hi := InternalWordInduction.edge_mem_domain E infoB.1 edge
    obtain ⟨b, eb, _⟩ := ((realize_functionOn E ![coeffA, n] 0 1).mp infoA.1).2 i hi
    exact (sameAt i b a hi eb edge) ▸ eb


theorem alignedCombination_coefficients_unique (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval n tags coeffA coeffB wordA wordB codeA codeB value : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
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
    (foldA : WordFold E w alphabet eval vectors zero codeA value)
    (foldB : WordFold E w alphabet eval vectors zero codeB value) : coeffA = coeffB := by
  exact alignedCombination_coefficients_unique_of_independent E model omegaSpec hn field space setup
    basisSpec.1 basisSpec.2.2 tagsInj coeffMapA coeffMapB wordMapA wordMapB pairA pairB wordEdgesA wordEdgesB foldA foldB

#print axioms alignedCombination_coefficients_unique_of_independent
#print axioms alignedCombination_coefficients_unique

#print axioms exists_coefficientDifference

end OAI.PartitionConsistency.InternalCoefficientDifference
