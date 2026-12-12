import InternalWordPadding
import InternalPaddedCombination
import InternalCommonTagEnumeration
import InternalCombinationCodeUnique

/-! Preserve an encoded combination when its basis tags are extended. -/

namespace OAI.PartitionConsistency.InternalBasisPaddingInvariant

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalZeroWordFold
open InternalLinearBasis InternalBasisCoefficientGraph InternalPaddedCombination InternalFunctionVectorSpace
open InternalWordConcatenationRange InternalWordInjectivity InternalWordPadding InternalCommonTagEnumeration InternalCombinationCodeUnique

variable {M : Type*} (E : M → M → Prop)

/-- The word of an encoded combination is injective because each letter
contains its uniquely tagged basis vector. -/
theorem combination_word_injective (_model : Models E ZF)
    {w scalars basis alphabet code coefficients : M}
    (combination : Combination E w scalars basis alphabet code coefficients) :
    WordInjective E w alphabet code := by
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩ := combination
  have ti := (realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj
  have wi := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap
  have winj : Realize E ![word, n, alphabet] (injection 0 1 2) := by
    refine (realize_injection E ![word, n, alphabet] 0 1 2).mpr ⟨wordMap, ?_⟩
    intro i j letter hi hj il jl
    obtain ⟨ai, vi, li, _, tiEdge, wiEdge, pi⟩ := terms i hi
    obtain ⟨aj, vj, lj, _, tjEdge, wjEdge, pj⟩ := terms j hj
    obtain ⟨_, _, ui⟩ := ((realize_functionOn E ![word, n] 0 1).mp wi.1).2 i hi
    obtain ⟨_, _, uj⟩ := ((realize_functionOn E ![word, n] 0 1).mp wi.1).2 j hj
    have ei := (ui li wiEdge).trans (ui letter il).symm
    have ej := (uj lj wjEdge).trans (uj letter jl).symm
    subst li
    subst lj
    have ev := (orderedPair_injective E pi pj).2
    exact ti.2 i j vi hi hj tiEdge (ev.symm ▸ tjEdge)
  exact ⟨n, word, hn, winj, pair⟩

/-- Extending the enumeration of basis tags and filling new coordinates
with zero yields an encoded combination with the same fold value. -/
theorem exists_extendedTagCombination (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval oldN oldTags oldWord original oldCoefficients newN newTags value : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSub : ∀ v, E v basis → E v vectors)
    (oldLength : E oldN w)
    (oldCoeffMap : Realize E ![oldCoefficients, oldN, scalars] (mapsTo 0 1 2))
    (oldTagsInj : Realize E ![oldTags, oldN, basis] (injection 0 1 2))
    (oldWordMap : Realize E ![oldWord, oldN, alphabet] (mapsTo 0 1 2))
    (oldPair : OrderedPairSpec E original oldN oldWord)
    (oldTerms : ∀ i, E i oldN → ∃ a v letter, EdgeSpec E oldCoefficients i a ∧
      EdgeSpec E oldTags i v ∧ EdgeSpec E oldWord i letter ∧ OrderedPairSpec E letter a v)
    (newLength : E newN w) (newTagsInj : Realize E ![newTags, newN, basis] (injection 0 1 2))
    (cover : ∀ i v, E i oldN → EdgeSpec E oldTags i v → ∃ j, E j newN ∧ EdgeSpec E newTags j v)
    (oldFold : WordFold E w alphabet eval vectors zero original value) :
    ∃ padded paddedCoefficients graph paddedWord,
      Combination E w scalars basis alphabet padded paddedCoefficients ∧
      WordFold E w alphabet eval vectors zero padded value ∧
      CoefficientAssignment E oldTags oldCoefficients scalarZero basis graph ∧
      OrderedPairSpec E padded newN paddedWord ∧
      (∀ i a, EdgeSpec E paddedCoefficients i a ↔ E i newN ∧
        ∃ v, EdgeSpec E newTags i v ∧ EdgeSpec E graph v a) ∧
      (∀ i letter, EdgeSpec E paddedWord i letter ↔ E i newN ∧
        ∃ a v, EdgeSpec E paddedCoefficients i a ∧ EdgeSpec E newTags i v ∧ OrderedPairSpec E letter a v) := by
  classical
  have oldCombination : Combination E w scalars basis alphabet original oldCoefficients :=
    ⟨oldN, oldTags, oldWord, oldLength, oldCoeffMap, oldTagsInj, oldWordMap, oldPair, oldTerms⟩
  obtain ⟨graph, graphMap, _, assignment⟩ :=
    exists_coefficientAssignment E model omegaSpec oldLength field.scalarLaws.addGroup.1 oldTagsInj oldCoeffMap
  obtain ⟨padded, paddedCoefficients, paddedWord, paddedCombination, paddedPair, coeffEdges, wordEdges⟩ :=
    exists_combination_of_coefficientGraph E model newLength setup.1 basisSub newTagsInj graphMap
  have paddedCopy := paddedCombination
  obtain ⟨n', tags', word', hn', coeffMap, tagsInj', wordMap, pair', terms'⟩ := paddedCopy
  obtain ⟨eqN, eqWord⟩ := orderedPair_injective E pair' paddedPair
  subst n'
  subst word'
  have oldWordInfo := (realize_mapsTo E ![oldWord, oldN, alphabet] 0 1 2).mp oldWordMap
  have oldCoeffInfo := (realize_mapsTo E ![oldCoefficients, oldN, scalars] 0 1 2).mp oldCoeffMap
  have paddedCoeffInfo := (realize_mapsTo E ![paddedCoefficients, newN, scalars] 0 1 2).mp coeffMap
  have oldTagInfo := (realize_mapsTo E ![oldTags, oldN, basis] 0 1 2).mp
    ((realize_injection E ![oldTags, oldN, basis] 0 1 2).mp oldTagsInj).1
  have newTagInfo := (realize_mapsTo E ![newTags, newN, basis] 0 1 2).mp
    ((realize_injection E ![newTags, newN, basis] 0 1 2).mp newTagsInj).1
  have retained (letter : M) (occurs : WordOccurs E original letter) : WordOccurs E padded letter := by
    obtain ⟨n, word, i, pair, hi, edge⟩ := occurs
    obtain ⟨eqN, eqWord⟩ := orderedPair_injective E pair oldPair
    subst n
    subst word
    obtain ⟨a, v, oldLetter, ca, tv, wl, lp⟩ := oldTerms i hi
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![oldWord, oldN] 0 1).mp oldWordInfo.1).2 i hi
    have eq := (unique oldLetter wl).trans (unique letter edge).symm
    subst oldLetter
    obtain ⟨j, hj, newTag⟩ := cover i v hi tv
    have newCoefficient := padded_coefficient_original E newTagsInj assignment hj newTag tv ca coeffEdges
    have newWordEdge := (wordEdges j letter).mpr ⟨hj, a, v, newCoefficient, newTag, lp⟩
    exact ⟨newN, paddedWord, j, paddedPair, hj, newWordEdge⟩
  have addedZero (letter : M) (occurs : WordOccurs E padded letter) (absent : ¬ WordOccurs E original letter) :
      ∃ vector, E vector vectors ∧ OrderedPairSpec E letter scalarZero vector := by
    obtain ⟨n, word, i, pair, hi, edge⟩ := occurs
    obtain ⟨eqN, eqWord⟩ := orderedPair_injective E pair paddedPair
    subst n
    subst word
    obtain ⟨_, a, v, ca, tv, lp⟩ := (wordEdges i letter).mp edge
    have noOldTag : ¬ ∃ j, EdgeSpec E oldTags j v := by
      rintro ⟨j, oldTag⟩
      have hj := edge_mem_domain E oldTagInfo.1 oldTag
      obtain ⟨a', oldCoeff, _⟩ := ((realize_functionOn E ![oldCoefficients, oldN] 0 1).mp oldCoeffInfo.1).2 j hj
      have newCoeff := padded_coefficient_original E newTagsInj assignment hi tv oldTag oldCoeff coeffEdges
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![paddedCoefficients, newN] 0 1).mp paddedCoeffInfo.1).2 i hi
      have eqA := (unique a' newCoeff).trans (unique a ca).symm
      subst a'
      obtain ⟨a', v', oldLetter, ca', tv', wl', lp'⟩ := oldTerms j hj
      obtain ⟨_, _, uniqueCoeff⟩ := ((realize_functionOn E ![oldCoefficients, oldN] 0 1).mp oldCoeffInfo.1).2 j hj
      obtain ⟨_, _, uniqueTag⟩ := ((realize_functionOn E ![oldTags, oldN] 0 1).mp oldTagInfo.1).2 j hj
      have eqA' := (uniqueCoeff a' ca').trans (uniqueCoeff a oldCoeff).symm
      have eqV := (uniqueTag v' tv').trans (uniqueTag v oldTag).symm
      subst a'
      subst v'
      have sameLetter := orderedPair_unique E model lp' lp
      subst oldLetter
      exact absent ⟨oldN, oldWord, j, oldPair, hj, wl'⟩
    have zeroCoeff := padded_coefficient_zero E newTagsInj assignment hi tv noOldTag coeffEdges
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![paddedCoefficients, newN] 0 1).mp paddedCoeffInfo.1).2 i hi
    have eqA := (unique a ca).trans (unique scalarZero zeroCoeff).symm
    subst a
    exact ⟨v, basisSub v (newTagInfo.2 i v hi tv), lp⟩
  have paddedCode : Realize E ![w, alphabet, padded] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, padded] 0 1 2).mpr ⟨newN, newLength, paddedWord, wordMap, paddedPair⟩
  obtain ⟨y, ⟨_, paddedFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 paddedCode
  have paddedFold' := (realize_wordFold E ![w, alphabet, eval, vectors, zero, padded, y] 0 1 2 3 4 5 6).mp paddedFold
  have eq := combinationFold_padding_invariant E model omegaSpec field space setup
    (combination_word_injective E model oldCombination) (combination_word_injective E model paddedCombination)
    retained addedZero oldFold paddedFold'
  exact ⟨padded, paddedCoefficients, graph, paddedWord, paddedCombination, eq.symm ▸ paddedFold', assignment, paddedPair, coeffEdges, wordEdges⟩

/-- Two encoded combinations can be padded to the same finite injective
tag enumeration without changing either fold. -/
theorem exists_commonTagCombinations (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval codeA coeffA codeB coeffB valueA valueB : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSub : ∀ v, E v basis → E v vectors)
    (combA : Combination E w scalars basis alphabet codeA coeffA)
    (combB : Combination E w scalars basis alphabet codeB coeffB)
    (foldA : WordFold E w alphabet eval vectors zero codeA valueA)
    (foldB : WordFold E w alphabet eval vectors zero codeB valueB) :
    ∃ n tags paddedA paddedCoeffA graphA wordA paddedB paddedCoeffB graphB wordB,
      E n w ∧ Realize E ![tags, n, basis] (injection 0 1 2) ∧
      Combination E w scalars basis alphabet paddedA paddedCoeffA ∧
      WordFold E w alphabet eval vectors zero paddedA valueA ∧
      OrderedPairSpec E paddedA n wordA ∧
      (∀ i letter, EdgeSpec E wordA i letter ↔ E i n ∧
        ∃ a v, EdgeSpec E paddedCoeffA i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v) ∧
      Combination E w scalars basis alphabet paddedB paddedCoeffB ∧
      WordFold E w alphabet eval vectors zero paddedB valueB ∧
      OrderedPairSpec E paddedB n wordB ∧
      (∀ i letter, EdgeSpec E wordB i letter ↔ E i n ∧
        ∃ a v, EdgeSpec E paddedCoeffB i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v) ∧
      (∀ i a, EdgeSpec E paddedCoeffA i a ↔ E i n ∧ ∃ v, EdgeSpec E tags i v ∧ EdgeSpec E graphA v a) ∧
      (∀ i a, EdgeSpec E paddedCoeffB i a ↔ E i n ∧ ∃ v, EdgeSpec E tags i v ∧ EdgeSpec E graphB v a) ∧
      CombinationGraph E w scalars basis scalarZero alphabet codeA graphA ∧
      CombinationGraph E w scalars basis scalarZero alphabet codeB graphB ∧
      (∀ v a, EdgeSpec E graphA v a → a ≠ scalarZero → ∃ i, E i n ∧ EdgeSpec E tags i v) ∧
      (∀ v a, EdgeSpec E graphB v a → a ≠ scalarZero → ∃ i, E i n ∧ EdgeSpec E tags i v) := by
  obtain ⟨nA, tagsA, wordA, hnA, coeffMapA, tagsInjA, wordMapA, pairA, termsA⟩ := combA
  obtain ⟨nB, tagsB, wordB, hnB, coeffMapB, tagsInjB, wordMapB, pairB, termsB⟩ := combB
  obtain ⟨cover, n, tags, _, _, finite, hn, enInj, enSurj, coverSpec, _, _, _, _⟩ :=
    exists_commonTagEnumeration E model omegaSpec hnA hnB tagsInjA tagsInjB
  have infoA := (realize_mapsTo E ![tagsA, nA, basis] 0 1 2).mp
    ((realize_injection E ![tagsA, nA, basis] 0 1 2).mp tagsInjA).1
  have infoB := (realize_mapsTo E ![tagsB, nB, basis] 0 1 2).mp
    ((realize_injection E ![tagsB, nB, basis] 0 1 2).mp tagsInjB).1
  have coverSub (v : M) (hv : E v cover) : E v basis := by
    rcases (coverSpec v).mp hv with ⟨i, hi, edge⟩ | ⟨i, hi, edge⟩
    · exact infoA.2 i v hi edge
    · exact infoB.2 i v hi edge
  have enInfo := (realize_injection E ![tags, n, cover] 0 1 2).mp enInj
  have enMap := (realize_mapsTo E ![tags, n, cover] 0 1 2).mp enInfo.1
  have tagsInj : Realize E ![tags, n, basis] (injection 0 1 2) :=
    (realize_injection E ![tags, n, basis] 0 1 2).mpr
      ⟨(realize_mapsTo E ![tags, n, basis] 0 1 2).mpr
        ⟨enMap.1, fun i v hi edge => coverSub v (enMap.2 i v hi edge)⟩, enInfo.2⟩
  have onto := (realize_surjection E ![tags, n, cover] 0 1 2).mp enSurj
  have coverA (i v : M) (hi : E i nA) (edge : EdgeSpec E tagsA i v) :
      ∃ j, E j n ∧ EdgeSpec E tags j v := onto.2 v ((coverSpec v).mpr (.inl ⟨i, hi, edge⟩))
  have coverB (i v : M) (hi : E i nB) (edge : EdgeSpec E tagsB i v) :
      ∃ j, E j n ∧ EdgeSpec E tags j v := onto.2 v ((coverSpec v).mpr (.inr ⟨i, hi, edge⟩))
  obtain ⟨paddedA, ca, ga, wa, combA', foldA', assignmentA, pairA', edgeA, wordEdgesA⟩ :=
    exists_extendedTagCombination E model omegaSpec field space setup basisSub hnA coeffMapA tagsInjA wordMapA pairA termsA hn tagsInj coverA foldA
  obtain ⟨paddedB, cb, gb, wb, combB', foldB', assignmentB, pairB', edgeB, wordEdgesB⟩ :=
    exists_extendedTagCombination E model omegaSpec field space setup basisSub hnB coeffMapB tagsInjB wordMapB pairB termsB hn tagsInj coverB foldB
  have supportA (v a : M) (edge : EdgeSpec E ga v a) (ne : a ≠ scalarZero) :
      ∃ i, E i n ∧ EdgeSpec E tags i v := by
    rcases ((assignmentA.2 v a).mp edge).2 with ⟨i, tag, _⟩ | ⟨_, eq⟩
    · exact coverA i v (edge_mem_domain E infoA.1 tag) tag
    · exact (ne eq).elim
  have supportB (v a : M) (edge : EdgeSpec E gb v a) (ne : a ≠ scalarZero) :
      ∃ i, E i n ∧ EdgeSpec E tags i v := by
    rcases ((assignmentB.2 v a).mp edge).2 with ⟨i, tag, _⟩ | ⟨_, eq⟩
    · exact coverB i v (edge_mem_domain E infoB.1 tag) tag
    · exact (ne eq).elim
  have graphA : CombinationGraph E w scalars basis scalarZero alphabet codeA ga :=
    ⟨coeffA, nA, tagsA, wordA, hnA, coeffMapA, tagsInjA, wordMapA, pairA, termsA, assignmentA⟩
  have graphB : CombinationGraph E w scalars basis scalarZero alphabet codeB gb :=
    ⟨coeffB, nB, tagsB, wordB, hnB, coeffMapB, tagsInjB, wordMapB, pairB, termsB, assignmentB⟩
  exact ⟨n, tags, paddedA, ca, ga, wa, paddedB, cb, gb, wb, hn, tagsInj, combA', foldA', pairA', wordEdgesA,
    combB', foldB', pairB', wordEdgesB, edgeA, edgeB, graphA, graphB, supportA, supportB⟩

#print axioms exists_commonTagCombinations

#print axioms exists_extendedTagCombination

#print axioms combination_word_injective

end OAI.PartitionConsistency.InternalBasisPaddingInvariant
