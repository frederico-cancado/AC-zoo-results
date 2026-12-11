import InternalBasisPaddingInvariant
import InternalAlignedFoldAddition
import InternalCombinationReordering

/-! Addition of internally encoded combinations over the same tags. -/

namespace OAI.PartitionConsistency.InternalAlignedCombinationAddition

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalZeroWordFold
open InternalGroupTable InternalFunctionVectorSpace InternalLinearBasis InternalAlignedFoldAddition
open InternalCombinationReordering

variable {M : Type*} (E : M → M → Prop)

/-- Replace every scalar-vector letter with its scalar-action value,
producing an aligned addition fold with the same value. -/
theorem exists_scaledWordFold (model : Models E ZF)
    {w scalars vectors square add zero product action alphabet evalProduct eval letterMap n word code value : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (group : GroupTable E vectors square add zero)
    (actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (letterMapSpec : Realize E ![letterMap, alphabet, vectors] (mapsTo 0 1 2))
    (letterSpec : ∀ letter result, EdgeSpec E letterMap letter result ↔ E letter alphabet ∧
      ∃ a v, OrderedPairSpec E letter a v ∧ StepValue E action a v result)
    (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E code n word)
    (fold : WordFold E w alphabet eval vectors zero code value) :
    ∃ scaled scaledCode, Realize E ![scaled, n, vectors] (mapsTo 0 1 2) ∧
      OrderedPairSpec E scaledCode n scaled ∧
      (∀ i result, EdgeSpec E scaled i result ↔ E i n ∧
        ∃ letter, EdgeSpec E word i letter ∧ EdgeSpec E letterMap letter result) ∧
      WordFold E w vectors add vectors zero scaledCode value := by
  obtain ⟨scaled, scaledMap, scaledEdges⟩ := exists_composition E model wordMap letterMapSpec
  obtain ⟨scaledCode, scaledPair⟩ := orderedPair_exists E model n scaled
  have codeSpec : Realize E ![w, vectors, scaledCode] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, vectors, scaledCode] 0 1 2).mpr ⟨n, hn, scaled, scaledMap, scaledPair⟩
  have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp group.2.1)
  obtain ⟨out, ⟨_, outFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 codeSpec
  have outFold' := (realize_wordFold E ![w, vectors, add, vectors, zero, scaledCode, out] 0 1 2 3 4 5 6).mp outFold
  have wordInfo := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap
  have aligned (i letter result : M) (hi : E i n) (el : EdgeSpec E word i letter)
      (er : EdgeSpec E scaled i result) : EdgeSpec E letterMap letter result := by
    obtain ⟨_, other, eo, mapEdge⟩ := (scaledEdges i result).mp er
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![word, n] 0 1).mp wordInfo.1).2 i hi
    have eq := (unique other eo).trans (unique letter el).symm
    exact eq ▸ mapEdge
  have same := combinationFold_eq_scaledFold E model omegaSpec group actionMap setup letterSpec
    pair scaledPair aligned fold outFold'
  exact ⟨scaled, scaledCode, scaledMap, scaledPair, scaledEdges, same.symm ▸ outFold'⟩

/-- Scalar coefficients add pointwise in three aligned words only if
their combination-fold values add in the vector space. -/
theorem combinationFold_add_aligned (model : Models E ZF)
    {w scalars scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval n tags coeffA coeffB coeffC wordA wordB wordC codeA codeB codeC outA outB outC : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (tagMap : Realize E ![tags, n, vectors] (mapsTo 0 1 2))
    (coeffMapA : Realize E ![coeffA, n, scalars] (mapsTo 0 1 2))
    (coeffMapB : Realize E ![coeffB, n, scalars] (mapsTo 0 1 2))
    (coeffMapC : Realize E ![coeffC, n, scalars] (mapsTo 0 1 2))
    (wordMapA : Realize E ![wordA, n, alphabet] (mapsTo 0 1 2))
    (wordMapB : Realize E ![wordB, n, alphabet] (mapsTo 0 1 2))
    (wordMapC : Realize E ![wordC, n, alphabet] (mapsTo 0 1 2))
    (pairA : OrderedPairSpec E codeA n wordA) (pairB : OrderedPairSpec E codeB n wordB)
    (pairC : OrderedPairSpec E codeC n wordC)
    (wordEdgesA : ∀ i letter, EdgeSpec E wordA i letter ↔ E i n ∧
      ∃ a v, EdgeSpec E coeffA i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v)
    (wordEdgesB : ∀ i letter, EdgeSpec E wordB i letter ↔ E i n ∧
      ∃ a v, EdgeSpec E coeffB i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v)
    (wordEdgesC : ∀ i letter, EdgeSpec E wordC i letter ↔ E i n ∧
      ∃ a v, EdgeSpec E coeffC i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v)
    (pointwise : ∀ i a b c, E i n → EdgeSpec E coeffA i a → EdgeSpec E coeffB i b →
      EdgeSpec E coeffC i c → StepValue E scalarAdd a b c)
    (foldA : WordFold E w alphabet eval vectors zero codeA outA)
    (foldB : WordFold E w alphabet eval vectors zero codeB outB)
    (foldC : WordFold E w alphabet eval vectors zero codeC outC) : StepValue E add outA outB outC := by
  obtain ⟨letterMap, letterMapSpec, letterSpec⟩ := exists_scaledLetterMap E model setup.1 space.productCart space.actionMap
  obtain ⟨scaledA, scaledCodeA, scaledMapA, scaledPairA, scaledEdgesA, scaledFoldA⟩ :=
    exists_scaledWordFold E model omegaSpec hn space.additiveGroup space.actionMap setup letterMapSpec letterSpec wordMapA pairA foldA
  obtain ⟨scaledB, scaledCodeB, scaledMapB, scaledPairB, scaledEdgesB, scaledFoldB⟩ :=
    exists_scaledWordFold E model omegaSpec hn space.additiveGroup space.actionMap setup letterMapSpec letterSpec wordMapB pairB foldB
  obtain ⟨scaledC, scaledCodeC, scaledMapC, scaledPairC, scaledEdgesC, scaledFoldC⟩ :=
    exists_scaledWordFold E model omegaSpec hn space.additiveGroup space.actionMap setup letterMapSpec letterSpec wordMapC pairC foldC
  have tagInfo := (realize_mapsTo E ![tags, n, vectors] 0 1 2).mp tagMap
  have coeffInfoA := (realize_mapsTo E ![coeffA, n, scalars] 0 1 2).mp coeffMapA
  have coeffInfoB := (realize_mapsTo E ![coeffB, n, scalars] 0 1 2).mp coeffMapB
  have coeffInfoC := (realize_mapsTo E ![coeffC, n, scalars] 0 1 2).mp coeffMapC
  have scaledInfoA := (realize_mapsTo E ![scaledA, n, vectors] 0 1 2).mp scaledMapA
  have scaledInfoB := (realize_mapsTo E ![scaledB, n, vectors] 0 1 2).mp scaledMapB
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
  have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  apply wordFold_add_aligned E model omegaSpec space.additiveGroup space.addComm
    scaledPairA scaledPairB scaledPairC scaledFoldA scaledFoldB scaledFoldC
  intro i av bv cv hi ea eb ec
  obtain ⟨a, va, ca, ta, actionA⟩ := scaledTerm wordA coeffA scaledA wordEdgesA scaledEdgesA i av ea
  obtain ⟨b, vb, cb, tb, actionB⟩ := scaledTerm wordB coeffB scaledB wordEdgesB scaledEdgesB i bv eb
  obtain ⟨c, vc, cc, tc, actionC⟩ := scaledTerm wordC coeffC scaledC wordEdgesC scaledEdgesC i cv ec
  obtain ⟨_, _, uniqueTag⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagInfo.1).2 i hi
  have eqB := (uniqueTag vb tb).trans (uniqueTag va ta).symm
  have eqC := (uniqueTag vc tc).trans (uniqueTag va ta).symm
  subst vb
  subst vc
  have avIn := scaledInfoA.2 i av hi ea
  have bvIn := scaledInfoB.2 i bv hi eb
  obtain ⟨sum, ⟨_, sumStep⟩, _⟩ := existsUnique_stepValue E model cart space.additiveGroup.2.2.1 avIn bvIn
  have eq := space.scalarDistrib a b c va av bv cv sum
    (coeffInfoA.2 i a hi ca) (coeffInfoB.2 i b hi cb) (coeffInfoC.2 i c hi cc)
    (tagInfo.2 i va hi ta) (pointwise i a b c hi ca cb cc) actionA actionB actionC sumStep
  exact eq ▸ sumStep

#print axioms combinationFold_add_aligned

#print axioms exists_scaledWordFold

end OAI.PartitionConsistency.InternalAlignedCombinationAddition
