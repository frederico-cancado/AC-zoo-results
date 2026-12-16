module

public import ACZoo.Part05
public import ACZoo.Part06
public import ACZoo.Part07

@[expose] public section

/- InternalCombinationCodeUnique · Frederico Cançado, CC BY 4.0. -/
section

/-! An encoded combination determines its tagged coefficients. -/

namespace OAI.PartitionConsistency.InternalCombinationCodeUnique

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalLinearBasis InternalBasisCoefficientGraph InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

/-- Two presentations of the same encoded combination have the same tag
and coefficient graphs. No independence or choice of basis is needed. -/
theorem combination_presentations_unique (model : Models E ZF)
    {w scalars basis alphabet code n tags word coefficients n' tags' word' coefficients' : M}
    (_hn : E n w)
    (cm : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2))
    (tm : Realize E ![tags, n, basis] (injection 0 1 2))
    (wm : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E code n word)
    (terms : ∀ i, E i n → ∃ a v letter, EdgeSpec E coefficients i a ∧
      EdgeSpec E tags i v ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter a v)
    (hn' : E n' w)
    (cm' : Realize E ![coefficients', n', scalars] (mapsTo 0 1 2))
    (tm' : Realize E ![tags', n', basis] (injection 0 1 2))
    (wm' : Realize E ![word', n', alphabet] (mapsTo 0 1 2))
    (pair' : OrderedPairSpec E code n' word')
    (terms' : ∀ i, E i n' → ∃ a v letter, EdgeSpec E coefficients' i a ∧
      EdgeSpec E tags' i v ∧ EdgeSpec E word' i letter ∧ OrderedPairSpec E letter a v) :
    n = n' ∧ tags = tags' ∧ coefficients = coefficients' := by
  obtain ⟨ne, we⟩ := orderedPair_injective E pair pair'
  subst n'
  subst word'
  have tagMap := ((realize_injection E ![tags, n, basis] 0 1 2).mp tm).1
  have tagMap' := ((realize_injection E ![tags', n, basis] 0 1 2).mp tm').1
  have cv := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp cm
  have cv' := (realize_mapsTo E ![coefficients', n, scalars] 0 1 2).mp cm'
  have tv := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp tagMap
  have tv' := (realize_mapsTo E ![tags', n, basis] 0 1 2).mp tagMap'
  have wv := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wm
  have matchingTerms (i : M) (hi : E i n) :
      ∃ a v, EdgeSpec E coefficients i a ∧ EdgeSpec E coefficients' i a ∧
        EdgeSpec E tags i v ∧ EdgeSpec E tags' i v := by
    obtain ⟨a, v, l, ca, tv, wl, pl⟩ := terms i hi
    obtain ⟨a', v', l', ca', tv', wl', pl'⟩ := terms' i hi
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![word, n] 0 1).mp wv.1).2 i hi
    have le := (unique l wl).trans (unique l' wl').symm
    subst l'
    obtain ⟨ae, ve⟩ := orderedPair_injective E pl pl'
    subst a'
    subst v'
    exact ⟨a, v, ca, ca', tv, tv'⟩
  have tagsEq : tags = tags' := by
    apply graph_eq_of_edges E model tv.1 tv'.1
    intro i v
    constructor
    · intro edge
      have hi := edge_mem_domain E tv.1 edge
      obtain ⟨a, x, _, _, t, t'⟩ := matchingTerms i hi
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tv.1).2 i hi
      have eq := (unique v edge).trans (unique x t).symm
      exact eq.symm ▸ t'
    · intro edge
      have hi := edge_mem_domain E tv'.1 edge
      obtain ⟨a, x, _, _, t, t'⟩ := matchingTerms i hi
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags', n] 0 1).mp tv'.1).2 i hi
      have eq := (unique v edge).trans (unique x t').symm
      exact eq.symm ▸ t
  have coeffEq : coefficients = coefficients' := by
    apply graph_eq_of_edges E model cv.1 cv'.1
    intro i a
    constructor
    · intro edge
      have hi := edge_mem_domain E cv.1 edge
      obtain ⟨b, v, c, c', _, _⟩ := matchingTerms i hi
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp cv.1).2 i hi
      have eq := (unique a edge).trans (unique b c).symm
      exact eq.symm ▸ c'
    · intro edge
      have hi := edge_mem_domain E cv'.1 edge
      obtain ⟨b, v, c, c', _, _⟩ := matchingTerms i hi
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![coefficients', n] 0 1).mp cv'.1).2 i hi
      have eq := (unique a edge).trans (unique b c').symm
      exact eq.symm ▸ c
  exact ⟨rfl, tagsEq, coeffEq⟩

/-- Once tags and coefficients are fixed, the associated graph on the basis
is unique. -/
theorem coefficientAssignment_unique (model : Models E ZF)
    {tags coefficients zero basis graph graph' : M}
    (h : CoefficientAssignment E tags coefficients zero basis graph)
    (h' : CoefficientAssignment E tags coefficients zero basis graph') : graph = graph' := by
  apply graph_eq_of_edges E model h.1 h'.1
  intro vector value
  exact (h.2 vector value).trans (h'.2 vector value).symm

/-- A graph obtained from an encoded combination, retaining its witnesses. -/
def CombinationGraph (w scalars basis zero alphabet code graph : M) : Prop :=
  ∃ coefficients n tags word, E n w ∧
    Realize E ![coefficients, n, scalars] (mapsTo 0 1 2) ∧
    Realize E ![tags, n, basis] (injection 0 1 2) ∧
    Realize E ![word, n, alphabet] (mapsTo 0 1 2) ∧
    OrderedPairSpec E code n word ∧
    (∀ i, E i n → ∃ a v letter, EdgeSpec E coefficients i a ∧
      EdgeSpec E tags i v ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter a v) ∧
    CoefficientAssignment E tags coefficients zero basis graph

/-- Formula defining the coefficient graph of one encoded combination. -/
def combinationGraph : Formula 7 :=
  let terms : Formula 11 := .all ((mem 11 8).imp (.ex (.ex (.ex
    ((edge 7 11 12).conj ((edge 9 11 13).conj ((edge 10 11 14).conj (orderedPair 14 12 13))))))))
  let body : Formula 11 := (mem 8 0).conj ((mapsTo 7 8 1).conj
    ((injection 9 8 2).conj ((mapsTo 10 8 4).conj ((orderedPair 5 8 10).conj
      (terms.conj (rename ![9, 7, 3, 2, 6] coefficientAssignment))))))
  .ex (.ex (.ex (.ex body)))

theorem realize_combinationGraph (w scalars basis zero alphabet code graph : M) :
    Realize E ![w, scalars, basis, zero, alphabet, code, graph] combinationGraph ↔
      CombinationGraph E w scalars basis zero alphabet code graph := by
  have env (coefficients n tags word : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![w, scalars, basis, zero, alphabet, code, graph]
        coefficients) n) tags) word ∘ ![9, 7, 3, 2, 6] = ![tags, coefficients, zero, basis, graph] := by
    funext i; fin_cases i <;> rfl
  simp only [combinationGraph, CombinationGraph, Realize, realize_mapsTo, realize_injection,
    realize_orderedPair, realize_edge, realize_rename, env, realize_coefficientAssignment]
  simp [Fin.snoc, Fin.castLT, Fin.castPred]

/-- An encoded combination has at most one coefficient graph. This is
uniqueness for one code, not uniqueness across different expansions. -/
theorem combinationGraph_unique (model : Models E ZF)
    {w scalars basis zero alphabet code graph graph' : M}
    (h : CombinationGraph E w scalars basis zero alphabet code graph)
    (h' : CombinationGraph E w scalars basis zero alphabet code graph') : graph = graph' := by
  obtain ⟨coefficients, n, tags, word, hn, cm, tm, wm, pair, terms, assignment⟩ := h
  obtain ⟨coefficients', n', tags', word', hn', cm', tm', wm', pair', terms', assignment'⟩ := h'
  obtain ⟨_, tagsEq, coeffEq⟩ := combination_presentations_unique E model hn cm tm wm pair terms
    hn' cm' tm' wm' pair' terms'
  subst tags'
  subst coefficients'
  exact coefficientAssignment_unique E model assignment assignment'

/-- Every encoded combination determines a unique graph, whose support
is internally finite. -/
theorem existsUnique_combinationGraph (model : Models E ZF)
    {w scalars basis zero alphabet code coefficients : M}
    (omegaSpec : Realize E ![w] (omega 0)) (zeroIn : E zero scalars)
    (combination : Combination E w scalars basis alphabet code coefficients) :
    ∃! graph, CombinationGraph E w scalars basis zero alphabet code graph ∧
      Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ InternalFunctionSpaces.SupportSpec E basis zero graph support := by
  obtain ⟨n, tags, word, graph, hn, cm, tm, wm, pair, terms, maps, finite, assignment⟩ :=
    combination_has_coefficientAssignment E model omegaSpec zeroIn combination
  refine ⟨graph, ⟨⟨coefficients, n, tags, word, hn, cm, tm, wm, pair, terms, assignment⟩, maps, finite⟩, ?_⟩
  intro other h
  exact combinationGraph_unique E model h.1 ⟨coefficients, n, tags, word, hn, cm, tm, wm, pair, terms, assignment⟩

/-- Replacement builds the internal map assigning coefficient graphs to a
supplied set of valid combination codes. -/
theorem exists_combinationGraphMap (model : Models E ZF)
    {w scalars basis zero alphabet codes : M}
    (omegaSpec : Realize E ![w] (omega 0)) (zeroIn : E zero scalars)
    (valid : ∀ code, E code codes → ∃ coefficients,
      Combination E w scalars basis alphabet code coefficients) :
    ∃ graphMap, Realize E ![graphMap, codes] (functionOn 0 1) ∧
      ∀ code graph, EdgeSpec E graphMap code graph ↔
        E code codes ∧ CombinationGraph E w scalars basis zero alphabet code graph := by
  have env (code graph : M) : Fin.snoc (Fin.snoc ![w, scalars, basis, zero, alphabet] code) graph =
      ![w, scalars, basis, zero, alphabet, code, graph] := by
    funext i; fin_cases i <;> rfl
  have total (code : M) (hc : E code codes) : ∃! graph,
      Realize E (Fin.snoc (Fin.snoc ![w, scalars, basis, zero, alphabet] code) graph) combinationGraph := by
    obtain ⟨coefficients, combination⟩ := valid code hc
    obtain ⟨graph, ⟨spec, _, _⟩, _⟩ :=
      existsUnique_combinationGraph E model omegaSpec zeroIn combination
    refine ⟨graph, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc ![w, scalars, basis, zero, alphabet] code) graph) combinationGraph
      rw [env]
      exact (realize_combinationGraph E w scalars basis zero alphabet code graph).mpr spec
    intro other h
    rw [env] at h
    exact combinationGraph_unique E model
      ((realize_combinationGraph E w scalars basis zero alphabet code other).mp h) spec
  obtain ⟨graphMap, map, edges⟩ :=
    exists_functionGraph E model combinationGraph ![w, scalars, basis, zero, alphabet] codes total
  refine ⟨graphMap, map, ?_⟩
  intro code graph
  have edge := edges code graph
  rw [env] at edge
  exact (realize_edge E ![graphMap, code, graph] 0 1 2).symm.trans
    (edge.trans (and_congr_right fun _ => realize_combinationGraph E w scalars basis zero alphabet code graph))








end OAI.PartitionConsistency.InternalCombinationCodeUnique

end

/- InternalBasisPaddingInvariant · Frederico Cançado, CC BY 4.0. -/
section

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







end OAI.PartitionConsistency.InternalBasisPaddingInvariant

end

/- InternalCommutativeMedial · Frederico Cançado, CC BY 4.0. -/
section

/-! The four-term interchange law for an internal commutative group. -/

namespace OAI.PartitionConsistency.InternalCommutativeMedial

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable

variable {M : Type*} (E : M → M → Prop)

/-- `(a + b) + (c + d) = (a + c) + (b + d)` for supplied internal
operation-table values. -/
theorem commutative_medial (model : Models E ZF)
    {carrier square op zero a b c d ab cd ac bd left right : M}
    (group : GroupTable E carrier square op zero)
    (comm : ∀ x y xy yx, E x carrier → E y carrier →
      StepValue E op x y xy → StepValue E op y x yx → xy = yx)
    (ha : E a carrier) (hb : E b carrier) (hc : E c carrier) (hd : E d carrier)
    (hab : StepValue E op a b ab) (hcd : StepValue E op c d cd)
    (hac : StepValue E op a c ac) (hbd : StepValue E op b d bd)
    (hleft : StepValue E op ab cd left) (hright : StepValue E op ac bd right) : left = right := by
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have resultIn {x y z : M} (hx : E x carrier) (hy : E y carrier) (step : StepValue E op x y z) : E z carrier := by
    obtain ⟨pair, spec, edge⟩ := step
    have pairIn := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp cart pair).mpr ⟨x, y, hx, hy, spec⟩
    exact ((realize_mapsTo E ![op, square, carrier] 0 1 2).mp group.2.2.1).2 pair z pairIn edge
  have hcdIn := resultIn hc hd hcd
  have hbdIn := resultIn hb hd hbd
  obtain ⟨bc, ⟨bcIn, hbc⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 hb hc
  obtain ⟨cb, ⟨_, hcb⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 hc hb
  have same := comm b c bc cb hb hc hbc hcb
  subst cb
  obtain ⟨bcd, ⟨bcdIn, hbcd⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 bcIn hd
  obtain ⟨b_cd, ⟨_, hb_cd⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 hb hcdIn
  have eqB := group.2.2.2.1 b c d bc cd bcd b_cd hb hc hd hbc hcd hbcd hb_cd
  subst b_cd
  obtain ⟨c_bd, ⟨_, hc_bd⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 hc hbdIn
  have eqC := group.2.2.2.1 c b d bc bd bcd c_bd hc hb hd hcb hbd hbcd hc_bd
  subst c_bd
  obtain ⟨out, ⟨_, hout⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 ha bcdIn
  have leftEq := group.2.2.2.1 a b cd ab bcd left out ha hb hcdIn hab hb_cd hleft hout
  have rightEq := group.2.2.2.1 a c bd ac bcd right out ha hc hbdIn hac hc_bd hright hout
  exact leftEq.trans rightEq.symm



end OAI.PartitionConsistency.InternalCommutativeMedial

end

/- InternalAlignedFoldAddition · Frederico Cançado, CC BY 4.0. -/
section

/-! Addition of folds over aligned internal finite words. -/

namespace OAI.PartitionConsistency.InternalAlignedFoldAddition

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalGraphOperations
open InternalFiniteSets InternalOmegaInduction InternalOmegaBounds InternalOrdinalOrder InternalOrdinalBounds
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalGroupTable
open InternalCommutativeMedial InternalFiniteIndexedFold InternalEnumerationReordering InternalZeroWordFold

variable {M : Type*} (E : M → M → Prop)

/-- Three aligned runs preserve pointwise addition of their states. -/
theorem wordRuns_add (model : Models E ZF)
    {w carrier square op zero n wordA wordB wordC k traceA traceB traceC : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (group : GroupTable E carrier square op zero)
    (comm : ∀ x y xy yx, E x carrier → E y carrier →
      StepValue E op x y xy → StepValue E op y x yx → xy = yx)
    (mapA : Realize E ![wordA, n, carrier] (mapsTo 0 1 2))
    (mapB : Realize E ![wordB, n, carrier] (mapsTo 0 1 2))
    (mapC : Realize E ![wordC, n, carrier] (mapsTo 0 1 2))
    (letters : ∀ i a b c, E i n → EdgeSpec E wordA i a → EdgeSpec E wordB i b →
      EdgeSpec E wordC i c → StepValue E op a b c)
    (runA : RunOn E op carrier zero n wordA k traceA)
    (runB : RunOn E op carrier zero n wordB k traceB)
    (runC : RunOn E op carrier zero n wordC k traceC) :
    ∀ i, E i k → ∀ a b c, EdgeSpec E traceA i a → EdgeSpec E traceB i b →
      EdgeSpec E traceC i c → StepValue E op a b c := by
  obtain ⟨j, hj, hSucc⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 n hn
  have hk : E k w := (successor_unique E model runA.1 hSucc).symm ▸ hj
  have ordW := omega_is_ordinal E model omegaSpec
  have ordK := ordinal_of_mem E model ordW hk
  have wordAInfo := (realize_mapsTo E ![wordA, n, carrier] 0 1 2).mp mapA
  have wordBInfo := (realize_mapsTo E ![wordB, n, carrier] 0 1 2).mp mapB
  have wordCInfo := (realize_mapsTo E ![wordC, n, carrier] 0 1 2).mp mapC
  have wordATotal := ((realize_functionOn E ![wordA, n] 0 1).mp wordAInfo.1).2
  have wordBTotal := ((realize_functionOn E ![wordB, n] 0 1).mp wordBInfo.1).2
  have wordCTotal := ((realize_functionOn E ![wordC, n] 0 1).mp wordCInfo.1).2
  have aInfo := (realize_mapsTo E ![traceA, k, carrier] 0 1 2).mp runA.2.1
  have bInfo := (realize_mapsTo E ![traceB, k, carrier] 0 1 2).mp runB.2.1
  have cInfo := (realize_mapsTo E ![traceC, k, carrier] 0 1 2).mp runC.2.1
  have aTotal := ((realize_functionOn E ![traceA, k] 0 1).mp aInfo.1).2
  have bTotal := ((realize_functionOn E ![traceB, k] 0 1).mp bInfo.1).2
  have cTotal := ((realize_functionOn E ![traceC, k] 0 1).mp cInfo.1).2
  let p : Formula 6 := .all (.all (.all ((mem 5 0).imp
    ((edge 1 5 6).imp ((edge 2 5 7).imp ((edge 3 5 8).imp (stepValue 4 6 7 8)))))))
  have meaning (i : M) : Realize E (Fin.snoc ![k, traceA, traceB, traceC, op] i) p ↔
      ∀ a b c, E i k → EdgeSpec E traceA i a → EdgeSpec E traceB i b → EdgeSpec E traceC i c → StepValue E op a b c := by
    simp [p, Realize, realize_edge, realize_stepValue, Fin.snoc, Fin.castPred, Fin.castLT]
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have all := omega_induction E model omegaSpec p ![k, traceA, traceB, traceC, op] (by
    intro i _ empty
    apply (meaning i).mpr
    intro a b c hi ea eb ec
    obtain ⟨_, _, ua⟩ := aTotal i hi
    obtain ⟨_, _, ub⟩ := bTotal i hi
    obtain ⟨_, _, uc⟩ := cTotal i hi
    have eqA := (ua a ea).trans (ua zero (runA.2.2.1 i empty)).symm
    have eqB := (ub b eb).trans (ub zero (runB.2.2.1 i empty)).symm
    have eqC := (uc c ec).trans (uc zero (runC.2.2.1 i empty)).symm
    subst a
    subst b
    subst c
    exact (group.2.2.2.2.1 zero group.1).1) (by
    intro i j _ _ next ih
    apply (meaning j).mpr
    intro a' b' c' hj ea' eb' ec'
    have hiK := ordinal_transitive E ordK hj ((next i).mpr (.inr rfl))
    have hiN : E i n := ((runA.1 i).mp hiK).elim id (fun eq => by
      subst n
      have same := successor_unique E model next runA.1
      exact (mem_irrefl E model k (same ▸ hj)).elim)
    obtain ⟨a, ea, _⟩ := aTotal i hiK
    obtain ⟨b, eb, _⟩ := bTotal i hiK
    obtain ⟨c, ec, _⟩ := cTotal i hiK
    obtain ⟨la, ela, _⟩ := wordATotal i hiN
    obtain ⟨lb, elb, _⟩ := wordBTotal i hiN
    obtain ⟨lc, elc, _⟩ := wordCTotal i hiN
    have sumOld := (meaning i).mp ih a b c hiK ea eb ec
    have sumLetters := letters i la lb lc hiN ela elb elc
    have aStep := runA.2.2.2 i j a la a' hiN next ea ela ea'
    have bStep := runB.2.2.2 i j b lb b' hiN next eb elb eb'
    have cStep := runC.2.2.2 i j c lc c' hiN next ec elc ec'
    have aIn := aInfo.2 i a hiK ea
    have bIn := bInfo.2 i b hiK eb
    have laIn := wordAInfo.2 i la hiN ela
    have lbIn := wordBInfo.2 i lb hiN elb
    have a'In := aInfo.2 j a' hj ea'
    have b'In := bInfo.2 j b' hj eb'
    obtain ⟨s, ⟨_, step⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 a'In b'In
    have same := commutative_medial E model group comm aIn bIn laIn lbIn sumOld sumLetters aStep bStep cStep step
    exact same.symm ▸ step)
  intro i hi a b c ea eb ec
  exact (meaning i).mp (all i (ordinal_transitive E ordW hk hi)) a b c hi ea eb ec

/-- The fold of a positionwise sum is the sum of the folds, for three
supplied equal-length internal words. -/
theorem wordFold_add_aligned (model : Models E ZF)
    {w carrier square op zero n wordA wordB wordC codeA codeB codeC outA outB outC : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ x y xy yx, E x carrier → E y carrier →
      StepValue E op x y xy → StepValue E op y x yx → xy = yx)
    (pairA : OrderedPairSpec E codeA n wordA) (pairB : OrderedPairSpec E codeB n wordB)
    (pairC : OrderedPairSpec E codeC n wordC)
    (foldA : WordFold E w carrier op carrier zero codeA outA)
    (foldB : WordFold E w carrier op carrier zero codeB outB)
    (foldC : WordFold E w carrier op carrier zero codeC outC)
    (letters : ∀ i a b c, E i n → EdgeSpec E wordA i a → EdgeSpec E wordB i b →
      EdgeSpec E wordC i c → StepValue E op a b c) : StepValue E op outA outB outC := by
  obtain ⟨na, wa, traceA, wrA, pA, edgeA⟩ := foldA
  obtain ⟨lenA, wordEqA⟩ := orderedPair_injective E pA pairA
  subst na
  subst wa
  obtain ⟨nb, wb, traceB, wrB, pB, edgeB⟩ := foldB
  obtain ⟨lenB, wordEqB⟩ := orderedPair_injective E pB pairB
  subst nb
  subst wb
  obtain ⟨nc, wc, traceC, wrC, pC, edgeC⟩ := foldC
  obtain ⟨lenC, wordEqC⟩ := orderedPair_injective E pC pairC
  subst nc
  subst wc
  obtain ⟨na, wa, k, hn, pA, mapA, runA⟩ := wrA
  obtain ⟨lenA, wordEqA⟩ := orderedPair_injective E pA pairA
  subst na
  subst wa
  obtain ⟨nb, wb, k', _, pB, mapB, runB⟩ := wrB
  obtain ⟨lenB, wordEqB⟩ := orderedPair_injective E pB pairB
  subst nb
  subst wb
  obtain ⟨nc, wc, k'', _, pC, mapC, runC⟩ := wrC
  obtain ⟨lenC, wordEqC⟩ := orderedPair_injective E pC pairC
  subst nc
  subst wc
  have eqB := successor_unique E model runB.1 runA.1
  have eqC := successor_unique E model runC.1 runA.1
  subst k'
  subst k''
  have inK : E n k := (runA.1 n).mpr (.inr rfl)
  exact wordRuns_add E model omegaSpec hn group comm mapA mapB mapC letters runA runB runC
    n inK outA outB outC edgeA edgeB edgeC

/-- Finite folds respect pointwise addition, including when their supplied
enumerations differ, assuming reordering invariance. -/
theorem finiteIndexedFold_add_of_pointwise (model : Models E ZF)
    {w carrier square op zero indexSet valuesA valuesB valuesC sumA sumB sumC : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ x y xy yx, E x carrier → E y carrier →
      StepValue E op x y xy → StepValue E op y x yx → xy = yx)
    (valuesBMap : Realize E ![valuesB, indexSet, carrier] (mapsTo 0 1 2))
    (valuesCMap : Realize E ![valuesC, indexSet, carrier] (mapsTo 0 1 2))
    (pointwise : ∀ c a b d, E c indexSet → EdgeSpec E valuesA c a → EdgeSpec E valuesB c b →
      EdgeSpec E valuesC c d → StepValue E op a b d)
    (foldA : FiniteIndexedFold E w carrier op zero indexSet valuesA sumA)
    (foldB : FiniteIndexedFold E w carrier op zero indexSet valuesB sumB)
    (foldC : FiniteIndexedFold E w carrier op zero indexSet valuesC sumC)
    (invariant : ∀ x y a b, WordReordering E w carrier x y →
      WordFold E w carrier op carrier zero x a → WordFold E w carrier op carrier zero y b → a = b) :
    StepValue E op sumA sumB sumC := by
  obtain ⟨n, enumeration, wordA, codeA, hn, enumInj, enumSurj, mapA, valuesAEdges, pairA, wordFoldA⟩ := foldA
  have enumMap := ((realize_injection E ![enumeration, n, indexSet] 0 1 2).mp enumInj).1
  have enumInfo := (realize_mapsTo E ![enumeration, n, indexSet] 0 1 2).mp enumMap
  obtain ⟨wordB, mapB, valuesBEdges⟩ := exists_composition E model enumMap valuesBMap
  obtain ⟨wordC, mapC, valuesCEdges⟩ := exists_composition E model enumMap valuesCMap
  obtain ⟨codeB, pairB⟩ := orderedPair_exists E model n wordB
  obtain ⟨codeC, pairC⟩ := orderedPair_exists E model n wordC
  have codeBSpec := (realize_wordCode E ![w, carrier, codeB] 0 1 2).mpr ⟨n, hn, wordB, mapB, pairB⟩
  have codeCSpec := (realize_wordCode E ![w, carrier, codeC] 0 1 2).mpr ⟨n, hn, wordC, mapC, pairC⟩
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  obtain ⟨canonicalB, ⟨_, foldB'⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 codeBSpec
  obtain ⟨canonicalC, ⟨_, foldC'⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 codeCSpec
  have wordFoldB : WordFold E w carrier op carrier zero codeB canonicalB :=
    (realize_wordFold E ![w, carrier, op, carrier, zero, codeB, canonicalB] 0 1 2 3 4 5 6).mp foldB'
  have wordFoldC : WordFold E w carrier op carrier zero codeC canonicalC :=
    (realize_wordFold E ![w, carrier, op, carrier, zero, codeC, canonicalC] 0 1 2 3 4 5 6).mp foldC'
  have canonicalFoldB : FiniteIndexedFold E w carrier op zero indexSet valuesB canonicalB :=
    ⟨n, enumeration, wordB, codeB, hn, enumInj, enumSurj, mapB, valuesBEdges, pairB, wordFoldB⟩
  have canonicalFoldC : FiniteIndexedFold E w carrier op zero indexSet valuesC canonicalC :=
    ⟨n, enumeration, wordC, codeC, hn, enumInj, enumSurj, mapC, valuesCEdges, pairC, wordFoldC⟩
  have eqB := finiteIndexedFold_unique_of_reordering E model invariant canonicalFoldB foldB
  have eqC := finiteIndexedFold_unique_of_reordering E model invariant canonicalFoldC foldC
  have aligned (i a b c : M) (hi : E i n) (ea : EdgeSpec E wordA i a)
      (eb : EdgeSpec E wordB i b) (ec : EdgeSpec E wordC i c) : StepValue E op a b c := by
    obtain ⟨_, x, ex, va⟩ := (valuesAEdges i a).mp ea
    obtain ⟨_, y, ey, vb⟩ := (valuesBEdges i b).mp eb
    obtain ⟨_, z, ez, vc⟩ := (valuesCEdges i c).mp ec
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![enumeration, n] 0 1).mp enumInfo.1).2 i hi
    have xy := (unique y ey).trans (unique x ex).symm
    have xz := (unique z ez).trans (unique x ex).symm
    subst y
    subst z
    exact pointwise x a b c (enumInfo.2 i x hi ex) va vb vc
  have result := wordFold_add_aligned E model omegaSpec group comm pairA pairB pairC wordFoldA wordFoldB wordFoldC aligned
  exact eqC ▸ eqB ▸ result





end OAI.PartitionConsistency.InternalAlignedFoldAddition

end

/- InternalAlignedCombinationAddition · Frederico Cançado, CC BY 4.0. -/
section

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





end OAI.PartitionConsistency.InternalAlignedCombinationAddition

end

/- InternalFixedFieldBasis · Frederico Cançado, CC BY 4.0. -/
section

/-!
# First-order fixed-field basis hypothesis

The sentence below is a precise target for the preliminary fixed-field
preprint. It is defined here, not asserted as a theorem.
-/

namespace OAI.PartitionConsistency.InternalFixedFieldBasis

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionVectorSpace InternalAlgebraFormulas InternalFields InternalLinearBasis

variable {M : Type*} (E : M → M → Prop)

def BasesForField (scalars _scalarSquare add mul zero one : M) : Prop :=
  ∀ vectors square addOp z product action alphabet foldProduct foldOp w,
    Realize E ![w] (omega 0) →
    VectorSpaceTable E scalars add mul zero one vectors square addOp z product action →
    CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp →
    ∃ basis, BasisSpec E w scalars vectors basis zero z alphabet foldOp

def basesForField {n : ℕ} (scalars scalarSquare add mul zero one : Fin n) : Formula n :=
  let body : Formula 16 := (omega 15).imp
    ((vectorSpaceTable 0 2 3 4 5 6 7 8 9 10 11).imp
      ((combinationSetup 0 6 8 11 12 13 14).imp (.ex (linearBasis 15 0 6 16 4 9 12 14))))
  let quantified : Formula 6 := .all (.all (.all (.all (.all (.all (.all (.all (.all (.all body)))))))))
  rename ![scalars, scalarSquare, add, mul, zero, one] quantified

theorem realize_basesForField {n : ℕ} (v : Fin n → M) (scalars scalarSquare add mul zero one : Fin n) :
    Realize E v (basesForField scalars scalarSquare add mul zero one) ↔
      BasesForField E (v scalars) (v scalarSquare) (v add) (v mul) (v zero) (v one) := by
  simp [basesForField, BasesForField, Realize, realize_omega, realize_vectorSpaceTable,
    realize_combinationSetup, realize_linearBasis, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

/-- The fixed-field basis hypothesis applies to the internally constructed
finitely supported function space on any set of coordinates. -/
theorem basis_for_finiteFunctions (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (bases : BasesForField E scalars scalarSquare add mul zero one) :
    ∃ vectors square addOp z product action alphabet foldProduct foldOp w basis,
      VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ InternalFunctionSpaces.SupportSpec E domain zero f support) ∧
      Realize E ![w] (omega 0) ∧
      CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp ∧
      BasisSpec E w scalars vectors basis zero z alphabet foldOp := by
  obtain ⟨vectors, square, addOp, z, product, action, space, finite⟩ :=
    InternalFunctionVectorSpace.exists_finiteSupportVectorSpace E model (domain := domain) field.scalarLaws
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨alphabet, foldProduct, foldOp, setup⟩ :=
    exists_combinationSetup E model space.productCart space.actionMap addCart space.additiveGroup.2.2.1
  obtain ⟨w, wInd, wLeast⟩ := exists_omega E model
  have omegaW : Realize E ![w] (omega 0) := (realize_omega E ![w] 0).mpr ⟨wInd, wLeast⟩
  obtain ⟨basis, hb⟩ := bases vectors square addOp z product action alphabet foldProduct foldOp w omegaW space setup
  exact ⟨vectors, square, addOp, z, product, action, alphabet, foldProduct, foldOp, w, basis,
    space, finite, omegaW, setup, hb⟩

/-- The exact first-order target corresponding to the fixed-field implication.
This declaration introduces the statement and does not prove it. -/
def fixedFieldBasisImpliesAC : Sentence :=
  .all (.all (.all (.all (.all (.all
    ((fieldTable 0 1 2 3 4 5).imp
      ((basesForField 0 1 2 3 4 5).imp (rename Fin.elim0 AC))))))))

theorem realize_fixedFieldBasisImpliesAC :
    Realize E Fin.elim0 fixedFieldBasisImpliesAC ↔
      ∀ scalars square add mul zero one,
        FieldTable E scalars square add mul zero one →
        BasesForField E scalars square add mul zero one → Realize E Fin.elim0 AC := by
  have envEq (u : Fin 6 → M) : u ∘ Fin.elim0 = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  simp [fixedFieldBasisImpliesAC, Realize, realize_fieldTable, realize_basesForField, envEq,
    Fin.snoc, Fin.castLT, Fin.castPred]

end OAI.PartitionConsistency.InternalFixedFieldBasis

end

/- InternalProductVectorSpace · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal vector spaces of all functions

The manuscript uses both the finite-support space and the full product of
copies of a fixed field. This constructs the latter in arbitrary ZF models.
-/

namespace OAI.PartitionConsistency.InternalProductVectorSpace

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalWordFold InternalGroupTable InternalPointwiseLaws
open InternalPointwiseInverses InternalPointwiseOperations InternalScalarActions
open InternalScalarActionLaws InternalFunctionVectorSpace

variable {M : Type*} (E : M → M → Prop)

/-- An internal scalar group induces a pointwise group on the full function product. -/
theorem exists_productGroup (model : Models E ZF)
    {domain scalars scalarSquare scalarOp zero : M}
    (scalarGroup : GroupTable E scalars scalarSquare scalarOp zero) :
    ∃ vectors square op z,
      GroupTable E vectors square op z ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
      (∀ x y, EdgeSpec E z x y ↔ E x domain ∧ y = zero) ∧
      PointwiseSpec E domain scalars vectors scalarOp op := by
  obtain ⟨vectors, full⟩ := exists_functionSpace E model domain scalars
  obtain ⟨finiteVectors, finite⟩ := exists_finitelySupportedSpace E model domain scalars zero
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  obtain ⟨square, op, cart, maps, values⟩ :=
    exists_pointwiseOperation E model scalarCart scalarGroup.2.2.1 full
  have spec : PointwiseSpec E domain scalars vectors scalarOp op :=
    ⟨fun f hf => (full f).mp hf, values⟩
  obtain ⟨z, hzFinite, zValues⟩ := exists_zeroVector E model scalarGroup.1 finite
  have hz : E z vectors := (full z).mpr ((finite z).mp hzFinite).1
  have cart' : Realize E ![square, vectors] (cartesian 0 1 1) :=
    (realize_cartesian E ![square, vectors] 0 1 1).mpr
      ((realize_cartesian E ![square, vectors, vectors] 0 1 2).mp cart)
  have group : GroupTable E vectors square op z := by
    refine ⟨hz, cart', maps, ?_, pointwise_unit E model scalarGroup spec hz zValues, ?_⟩
    · intro f g h fg gh l r hf hg hh hfg hgh hl hr
      exact pointwise_assoc E model cart maps spec scalarGroup.2.2.2.1 hf hg hh hfg hgh hl hr
    · intro f hf
      obtain ⟨inv, im, iv⟩ := exists_productInverse E model scalarGroup ((full f).mp hf)
      have hi : E inv vectors := (full inv).mpr im
      have inverse := pointwise_inverse_equations E model scalarGroup spec hz hf hi zValues iv
      exact ⟨inv, hi, inverse⟩
  exact ⟨vectors, square, op, z, group, full, zValues, spec⟩

/-- Full products of a scalar algebra satisfying the stated module laws are
internal vector-space tables. -/
theorem exists_productVectorSpaceWithSpecs (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one : M}
    (scalar : ScalarLaws E scalars scalarSquare add mul zero one) :
    ∃ vectors square addOp z product action,
      VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
      PointwiseSpec E domain scalars vectors add addOp ∧
      ActionSpec E domain scalars vectors mul action := by
  obtain ⟨vectors, square, addOp, z, addGroup, full, _, addSpec⟩ :=
    exists_productGroup E model (domain := domain) scalar.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalar.addGroup.2.1)
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp addGroup.2.1)
  obtain ⟨product, action, cart, maps, actionValues⟩ :=
    exists_functionAction E model scalarCart scalar.mulMap full
  have actionSpec : ActionSpec E domain scalars vectors mul action :=
    ⟨fun f hf => (full f).mp hf, actionValues⟩
  refine ⟨vectors, square, addOp, z, product, action, ?_, full, addSpec, actionSpec⟩
  refine ⟨addGroup, ?_, cart, maps, ?_, ?_, ?_, ?_⟩
  · exact fun f g l r hf hg hl hr =>
      pointwise_comm E model addCart addGroup.2.2.1 addSpec scalar.addComm hf hg hl hr
  · exact fun a b ab f bf l r ha hb hab hf hs hbf hl hr =>
      action_assoc E model cart maps actionSpec scalar.mulAssoc ha hb hab hf hs hbf hl hr
  · exact fun f r hf hr =>
      action_identity E model scalarCart scalar.mulMap cart maps actionSpec scalar.oneIn scalar.mulUnit hf hr
  · exact fun a f g fg af ag l r ha hf hg hfg haf hag hl hr =>
      action_distributes_vector_add E model cart maps addCart addGroup.2.2.1
        actionSpec addSpec scalar.vectorDistrib ha hf hg hfg haf hag hl hr
  · exact fun a b ab f af bf l r ha hb hab hf hs haf hbf hl hr =>
      action_distributes_scalar_add E model cart maps addCart addGroup.2.2.1
        actionSpec addSpec scalar.scalarDistrib ha hb hab hf hs haf hbf hl hr

/-- Full function products carry the indicated internal vector-space tables. -/
theorem exists_productVectorSpace (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one : M}
    (scalar : ScalarLaws E scalars scalarSquare add mul zero one) :
    ∃ vectors square addOp z product action,
      VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) := by
  obtain ⟨vectors, square, addOp, z, product, action, space, full, _, _⟩ :=
    exists_productVectorSpaceWithSpecs E model (domain := domain) scalar
  exact ⟨vectors, square, addOp, z, product, action, space, full⟩

end OAI.PartitionConsistency.InternalProductVectorSpace

end

/- InternalProductBasis · Frederico Cançado, CC BY 4.0. -/
section

/-!
# The fixed-field basis hypothesis on function products

The product is the space used in Section 2 of the fixed-field preprint.
This result only applies the encoded basis hypothesis; it does not establish
the subsequent allocation argument or the implication to Choice.
-/

namespace OAI.PartitionConsistency.InternalProductBasis

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionVectorSpace InternalFields InternalLinearBasis InternalFixedFieldBasis
open InternalProductVectorSpace

variable {M : Type*} (E : M → M → Prop)

/-- The encoded fixed-field basis hypothesis supplies a basis of each full
internal function product. -/
theorem basis_for_product (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (bases : BasesForField E scalars scalarSquare add mul zero one) :
    ∃ vectors square addOp z product action alphabet foldProduct foldOp w basis,
      VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
      Realize E ![w] (omega 0) ∧
      CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp ∧
      BasisSpec E w scalars vectors basis zero z alphabet foldOp := by
  obtain ⟨vectors, square, addOp, z, product, action, space, full⟩ :=
    exists_productVectorSpace E model (domain := domain) field.scalarLaws
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨alphabet, foldProduct, foldOp, setup⟩ :=
    exists_combinationSetup E model space.productCart space.actionMap addCart space.additiveGroup.2.2.1
  obtain ⟨w, wInd, wLeast⟩ := exists_omega E model
  have omegaW : Realize E ![w] (omega 0) := (realize_omega E ![w] 0).mpr ⟨wInd, wLeast⟩
  obtain ⟨basis, hb⟩ := bases vectors square addOp z product action alphabet foldProduct foldOp w omegaW space setup
  exact ⟨vectors, square, addOp, z, product, action, alphabet, foldProduct, foldOp, w, basis,
    space, full, omegaW, setup, hb⟩

end OAI.PartitionConsistency.InternalProductBasis

end

/- InternalProductExistence · Frederico Cançado, CC BY 4.0. -/
section

/-!
# First-order existence of full function products

The product table exists for any coordinate set and scalar tables satisfying
the displayed scalar laws. This is the full product, without finite support.
-/

namespace OAI.PartitionConsistency.InternalProductExistence

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionVectorSpace InternalAlgebraFormulas InternalProductVectorSpace

variable {M : Type*} (E : M → M → Prop)

def functionProduct {n : ℕ} (domain scalars vectors : Fin n) : Formula n :=
  rename ![domain, scalars, vectors] (.all ((Formula.mem 3 2).iff (mapsTo 3 0 1)) : Formula 3)

theorem realize_functionProduct {n : ℕ} (v : Fin n → M) (domain scalars vectors : Fin n) :
    Realize E v (functionProduct domain scalars vectors) ↔
      ∀ f, E f (v vectors) ↔ Realize E ![f, v domain, v scalars] (mapsTo 0 1 2) := by
  rw [functionProduct, realize_rename]
  have env : v ∘ ![domain, scalars, vectors] = ![v domain, v scalars, v vectors] := by
    funext i
    fin_cases i <;> rfl
  rw [env]
  change (∀ f, (E f (v vectors) → Realize E (Fin.snoc ![v domain, v scalars, v vectors] f) (mapsTo 3 0 1)) ∧
    (Realize E (Fin.snoc ![v domain, v scalars, v vectors] f) (mapsTo 3 0 1) → E f (v vectors))) ↔ _
  have mapAt (f : M) : Realize E (Fin.snoc ![v domain, v scalars, v vectors] f) (mapsTo 3 0 1) ↔
      Realize E ![f, v domain, v scalars] (mapsTo 0 1 2) := by
    simpa [Fin.snoc, Fin.castLT, Fin.castPred] using
      ((realize_mapsTo E (Fin.snoc ![v domain, v scalars, v vectors] f) 3 0 1).trans
        (realize_mapsTo E ![f, v domain, v scalars] 0 1 2).symm)
  simp only [mapAt, iff_def]

def productVectorExists : Formula 7 :=
  .ex (.ex (.ex (.ex (.ex (.ex
    ((vectorSpaceTable 1 3 4 5 6 7 8 9 10 11 12).conj (functionProduct 0 1 7)))))))

theorem realize_productVectorExists (domain scalars scalarSquare add mul zero one : M) :
    Realize E ![domain, scalars, scalarSquare, add, mul, zero, one] productVectorExists ↔
      ∃ vectors square addOp z product action,
        VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
        (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) := by
  simp [productVectorExists, Realize, realize_vectorSpaceTable, realize_functionProduct]

def productVectorSpacesExist : Sentence :=
  .all (.all (.all (.all (.all (.all (.all
    ((scalarLaws 1 2 3 4 5 6).imp productVectorExists)))))))

theorem realize_productVectorSpacesExist (model : Models E ZF) :
    Realize E Fin.elim0 productVectorSpacesExist := by
  simp only [productVectorSpacesExist, Realize]
  intro domain scalars square add mul zero one h
  let env : Fin 7 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (Fin.snoc (Fin.snoc Fin.elim0 domain) scalars) square) add) mul) zero) one
  have envEq : env = ![domain, scalars, square, add, mul, zero, one] := by
    funext i
    fin_cases i <;> rfl
  change Realize E env (scalarLaws 1 2 3 4 5 6) at h
  change Realize E env productVectorExists
  rw [envEq] at h ⊢
  have laws : ScalarLaws E scalars square add mul zero one :=
    (realize_scalarLaws E ![domain, scalars, square, add, mul, zero, one] 1 2 3 4 5 6).mp h
  exact (realize_productVectorExists E domain scalars square add mul zero one).mpr
    (exists_productVectorSpace E model (domain := domain) laws)

/-- A finite first-order ZF derivation of product-space existence. -/
theorem derives_productVectorSpacesExist :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 productVectorSpacesExist) := by
  classical
  let sentence := productVectorSpacesExist
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_productVectorSpacesExist member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalProductExistence

end

/- InternalProductProjections · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Coordinate projections on an internal product

A subset of the coordinate set determines a projection that preserves values
on the subset and is zero elsewhere. Replacement collects these projections
into an internal operation on the product. The construction is definable in
any ZF model and does not select coordinates or scalars.
-/

namespace OAI.PartitionConsistency.InternalProductProjections

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalPointwiseOperations InternalProductExistence

variable {M : Type*} (E : M → M → Prop)

def projectValue : Formula 5 :=
  ((Formula.mem 3 1).conj (edge 0 3 4)).disj
    (((Formula.mem 3 1).neg).conj (Formula.equal 4 2))

private theorem realize_projectValue (f selected zero x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, selected, zero] x) y) projectValue ↔
      (E x selected ∧ EdgeSpec E f x y) ∨ (¬ E x selected ∧ y = zero) := by
  simp only [projectValue, Realize, realize_edge]
  rfl

/-- The projection of one internal product vector exists. -/
theorem exists_projectionFunction (model : Models E ZF)
    {domain scalars zero selected f : M}
    (zeroIn : E zero scalars)
    (fm : Realize E ![f, domain, scalars] (mapsTo 0 1 2)) :
    ∃ result, Realize E ![result, domain, scalars] (mapsTo 0 1 2) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ((E x selected ∧ EdgeSpec E f x y) ∨ (¬ E x selected ∧ y = zero)) := by
  classical
  have fMap := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp fm
  have fValues := ((realize_functionOn E ![f, domain] 0 1).mp fMap.1).2
  have total (x : M) (hx : E x domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![f, selected, zero] x) y) projectValue := by
    by_cases selectedX : E x selected
    · obtain ⟨y, fy, unique⟩ := fValues x hx
      refine ⟨y, (realize_projectValue E f selected zero x y).mpr (.inl ⟨selectedX, fy⟩), ?_⟩
      intro y' hy'
      rcases (realize_projectValue E f selected zero x y').mp hy' with h | h
      · exact unique y' h.2
      · exact (h.1 selectedX).elim
    · refine ⟨zero, (realize_projectValue E f selected zero x zero).mpr (.inr ⟨selectedX, rfl⟩), ?_⟩
      intro y' hy'
      rcases (realize_projectValue E f selected zero x y').mp hy' with h | h
      · exact (selectedX h.1).elim
      · exact h.2
  obtain ⟨result, graph, edges⟩ := exists_functionGraph E model projectValue ![f, selected, zero] domain total
  have values (x y : M) : EdgeSpec E result x y ↔ E x domain ∧
      ((E x selected ∧ EdgeSpec E f x y) ∨ (¬ E x selected ∧ y = zero)) :=
    (realize_edge E ![result, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_projectValue E f selected zero x y))
  refine ⟨result, (realize_mapsTo E ![result, domain, scalars] 0 1 2).mpr ⟨graph, ?_⟩, values⟩
  intro x y hx hy
  rcases ((values x y).mp hy).2 with h | h
  · exact fMap.2 x y hx h.2
  · exact h.2.symm ▸ zeroIn

def projectionGraphValue : Formula 5 :=
  (functionOn 4 0).conj (.all (.all ((edge 4 5 6).iff
    ((Formula.mem 5 0).conj (rename ![3, 1, 2, 5, 6] projectValue)))))

private theorem realize_projectionGraphValue (domain selected zero f result : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain, selected, zero] f) result) projectionGraphValue ↔
      Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ((E x selected ∧ EdgeSpec E f x y) ∨ (¬ E x selected ∧ y = zero)) := by
  simp [projectionGraphValue, projectValue, Realize, realize_functionOn, realize_edge,
    Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]
  intro _ _
  constructor
  · intro h x y
    refine ⟨(h x y).1, ?_⟩
    rintro ⟨hx, out⟩
    exact (h x y).2 hx out
  · intro h x y
    exact ⟨(h x y).mp, fun hx out => (h x y).mpr ⟨hx, out⟩⟩

/-- A coordinate mask is an internal function from the full product to itself. -/
theorem exists_projectionGraph (model : Models E ZF)
    {domain scalars zero selected vectors : M}
    (zeroIn : E zero scalars)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) :
    ∃ projection, Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
      ∀ f result, EdgeSpec E projection f result ↔ E f vectors ∧
        Realize E ![result, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
          ((E x selected ∧ EdgeSpec E f x y) ∨ (¬ E x selected ∧ y = zero)) := by
  have total (f : M) (hf : E f vectors) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc ![domain, selected, zero] f) result) projectionGraphValue := by
    obtain ⟨result, maps, values⟩ := exists_projectionFunction E model zeroIn ((full f).mp hf)
    have graph := ((realize_mapsTo E ![result, domain, scalars] 0 1 2).mp maps).1
    refine ⟨result, (realize_projectionGraphValue E domain selected zero f result).mpr ⟨graph, values⟩, ?_⟩
    intro other h
    obtain ⟨otherGraph, otherValues⟩ := (realize_projectionGraphValue E domain selected zero f other).mp h
    exact graph_eq_of_edges E model otherGraph graph fun x y => (otherValues x y).trans (values x y).symm
  obtain ⟨projection, graph, edges⟩ :=
    exists_functionGraph E model projectionGraphValue ![domain, selected, zero] vectors total
  have spec (f result : M) : EdgeSpec E projection f result ↔ E f vectors ∧
      Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ((E x selected ∧ EdgeSpec E f x y) ∨ (¬ E x selected ∧ y = zero)) :=
    (realize_edge E ![projection, f, result] 0 1 2).symm.trans
      ((edges f result).trans (and_congr_right fun _ => realize_projectionGraphValue E domain selected zero f result))
  have maps : Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mpr ⟨graph, ?_⟩
    intro f result hf edge
    obtain ⟨_, resultGraph, resultValues⟩ := (spec f result).mp edge
    obtain ⟨canonical, canonicalMap, canonicalValues⟩ := exists_projectionFunction E model zeroIn ((full f).mp hf)
    have eq := graph_eq_of_edges E model resultGraph
      ((realize_mapsTo E ![canonical, domain, scalars] 0 1 2).mp canonicalMap).1
      (fun x y => (resultValues x y).trans (canonicalValues x y).symm)
    exact (full result).mpr (eq.symm ▸ canonicalMap)
  exact ⟨projection, maps, spec⟩

/-- Applying a coordinate projection twice gives the same function. -/
theorem projection_idempotent (model : Models E ZF)
    {domain zero selected vectors projection f g h : M}
    (projectionSpec : ∀ f result, EdgeSpec E projection f result ↔ E f vectors ∧
      Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ((E x selected ∧ EdgeSpec E f x y) ∨ (¬ E x selected ∧ y = zero)))
    (fg : EdgeSpec E projection f g) (gh : EdgeSpec E projection g h) : h = g := by
  classical
  have gSpec := (projectionSpec f g).mp fg
  have hSpec := (projectionSpec g h).mp gh
  apply graph_eq_of_edges E model hSpec.2.1 gSpec.2.1
  intro x y
  rw [hSpec.2.2 x y]
  constructor
  · rintro ⟨hx, (⟨hs, he⟩ | ⟨hn, eq⟩)⟩
    · exact he
    · exact (gSpec.2.2 x y).mpr ⟨hx, .inr ⟨hn, eq⟩⟩
  · intro he
    obtain ⟨hx, (⟨hs, _⟩ | ⟨hn, eq⟩)⟩ := (gSpec.2.2 x y).mp he
    · exact ⟨hx, .inl ⟨hs, he⟩⟩
    · exact ⟨hx, .inr ⟨hn, eq⟩⟩

/-- Any two coordinate-mask projections commute. -/
theorem projections_commute (model : Models E ZF)
    {domain zero selectedP selectedQ vectors p q f pf qf left right : M}
    (pSpec : ∀ f result, EdgeSpec E p f result ↔ E f vectors ∧
      Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ((E x selectedP ∧ EdgeSpec E f x y) ∨ (¬ E x selectedP ∧ y = zero)))
    (qSpec : ∀ f result, EdgeSpec E q f result ↔ E f vectors ∧
      Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ((E x selectedQ ∧ EdgeSpec E f x y) ∨ (¬ E x selectedQ ∧ y = zero)))
    (fp : EdgeSpec E p f pf) (fq : EdgeSpec E q f qf)
    (ql : EdgeSpec E p qf left) (pr : EdgeSpec E q pf right) : left = right := by
  classical
  have hp := (pSpec f pf).mp fp
  have hq := (qSpec f qf).mp fq
  have hl := (pSpec qf left).mp ql
  have hr := (qSpec pf right).mp pr
  apply graph_eq_of_edges E model hl.2.1 hr.2.1
  intro x y
  rw [hl.2.2 x y, hr.2.2 x y, hp.2.2 x y, hq.2.2 x y]
  by_cases xp : E x selectedP <;> by_cases xq : E x selectedQ <;> simp [xp, xq]

end OAI.PartitionConsistency.InternalProductProjections

end

/- InternalProjectionLinearity · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Linearity of internal coordinate projections

The mask projections used in the product-space argument preserve pointwise
addition and scalar multiplication in every model of ZF.
-/

namespace OAI.PartitionConsistency.InternalProjectionLinearity

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalGroupTable InternalPointwiseLaws InternalPointwiseOperations
open InternalScalarActionLaws InternalFunctionVectorSpace InternalProductVectorSpace
open InternalProductProjections

variable {M : Type*} (E : M → M → Prop)

def MaskSpec (domain zero selected vectors projection : M) : Prop :=
  ∀ f result, EdgeSpec E projection f result ↔ E f vectors ∧
    Realize E ![result, domain] (functionOn 0 1) ∧
    ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
      ((E x selected ∧ EdgeSpec E f x y) ∨ (¬ E x selected ∧ y = zero))

private theorem mask_coefficient {domain scalars zero selected vectors projection f pf x a b : M}
    (mask : MaskSpec E domain zero selected vectors projection)
    (full : ∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (fp : EdgeSpec E projection f pf) (hx : E x domain)
    (fa : EdgeSpec E f x a) (pb : EdgeSpec E pf x b) :
    (E x selected → b = a) ∧ (¬ E x selected → b = zero) := by
  have spec := (mask f pf).mp fp
  have values := (spec.2.2 x b).mp pb
  constructor
  · intro selectedX
    rcases values.2 with h | h
    · have graph := ((realize_mapsTo E ![f, domain, scalars] 0 1 2).mp (full f spec.1)).1
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![f, domain] 0 1).mp graph).2 x hx
      exact (unique b h.2).trans (unique a fa).symm
    · exact (h.1 selectedX).elim
  · intro notSelected
    rcases values.2 with h | h
    · exact (notSelected h.1).elim
    · exact h.2

/-- A coordinate projection preserves the pointwise addition table. -/
theorem projection_preserves_add (model : Models E ZF)
    {domain scalars scalarSquare scalarAdd zero vectors addOp selected projection
      f g fg pf pg left right : M}
    (scalarGroup : GroupTable E scalars scalarSquare scalarAdd zero)
    (addSpec : PointwiseSpec E domain scalars vectors scalarAdd addOp)
    (mask : MaskSpec E domain zero selected vectors projection)
    (hf : E f vectors) (hg : E g vectors) (hfg : E fg vectors)
    (hpf : E pf vectors) (hpg : E pg vectors) (hl : E left vectors) (hr : E right vectors)
    (sum : StepValue E addOp f g fg) (projF : EdgeSpec E projection f pf)
    (projG : EdgeSpec E projection g pg) (projSum : EdgeSpec E projection fg left)
    (sumProj : StepValue E addOp pf pg right) : left = right := by
  classical
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have lm := (realize_mapsTo E ![left, domain, scalars] 0 1 2).mp (addSpec.1 left hl)
  have rm := (realize_mapsTo E ![right, domain, scalars] 0 1 2).mp (addSpec.1 right hr)
  apply graph_eq_of_edges E model lm.1 rm.1
  intro x y
  constructor <;> intro edge
  all_goals
    have hx : E x domain := by
      first
      | exact ((mask fg left).mp projSum).2.2 x y |>.mp edge |>.1
      | exact ((addSpec.2 pf pg right hpf hpg).mp sumProj).2 x y |>.mp edge |>.1
    have get (v : M) (hv : E v vectors) : ∃ a, EdgeSpec E v x a ∧ E a scalars := by
      have vm := (realize_mapsTo E ![v, domain, scalars] 0 1 2).mp (addSpec.1 v hv)
      obtain ⟨a, av, _⟩ := ((realize_functionOn E ![v, domain] 0 1).mp vm.1).2 x hx
      exact ⟨a, av, vm.2 x a hx av⟩
    obtain ⟨a, fa, ha⟩ := get f hf
    obtain ⟨b, gb, hb⟩ := get g hg
    obtain ⟨ab, fgab, hab⟩ := get fg hfg
    obtain ⟨ap, pfap, hap⟩ := get pf hpf
    obtain ⟨bp, pgbp, hbp⟩ := get pg hpg
    obtain ⟨l, lv, _⟩ := get left hl
    obtain ⟨r, rv, hrScalar⟩ := get right hr
    have original := pointwise_value E addSpec hf hg sum hx fa gb fgab
    have projected := pointwise_value E addSpec hpf hpg sumProj hx pfap pgbp rv
    have ma := mask_coefficient E mask addSpec.1 projF hx fa pfap
    have mb := mask_coefficient E mask addSpec.1 projG hx gb pgbp
    have ml := mask_coefficient E mask addSpec.1 projSum hx fgab lv
    have eq : l = r := by
      by_cases selectedX : E x selected
      · have ea := ma.1 selectedX
        have eb := mb.1 selectedX
        have el := ml.1 selectedX
        subst ap
        subst bp
        obtain ⟨v, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 ha hb
        exact el.trans ((unique ab ⟨hab, original⟩).trans (unique r ⟨hrScalar, projected⟩).symm)
      · have ea := ma.2 selectedX
        have eb := mb.2 selectedX
        have el := ml.2 selectedX
        subst ap
        subst bp
        obtain ⟨v, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 scalarGroup.1 scalarGroup.1
        have zeroZero := (scalarGroup.2.2.2.2.1 zero scalarGroup.1).1
        exact el.trans ((unique zero ⟨scalarGroup.1, zeroZero⟩).trans (unique r ⟨hrScalar, projected⟩).symm)
    first
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![left, domain] 0 1).mp lm.1).2 x hx
      have yl := (unique y edge).trans (unique l lv).symm
      exact yl.symm ▸ eq.symm ▸ rv
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![right, domain] 0 1).mp rm.1).2 x hx
      have yr := (unique y edge).trans (unique r rv).symm
      exact yr.symm ▸ eq ▸ lv

/-- A coordinate projection commutes with pointwise scalar multiplication. -/
theorem projection_preserves_smul (model : Models E ZF)
    {domain scalars scalarSquare mul zero vectors action selected projection
      a f af pf left right : M}
    (scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2))
    (scalarMap : Realize E ![mul, scalarSquare, scalars] (mapsTo 0 1 2))
    (zeroIn : E zero scalars) (ha : E a scalars)
    (absorbs : StepValue E mul a zero zero)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (mask : MaskSpec E domain zero selected vectors projection)
    (hf : E f vectors) (haf : E af vectors) (hpf : E pf vectors)
    (hl : E left vectors) (hr : E right vectors)
    (scale : StepValue E action a f af) (projF : EdgeSpec E projection f pf)
    (projScale : EdgeSpec E projection af left) (scaleProj : StepValue E action a pf right) :
    left = right := by
  classical
  have lm := (realize_mapsTo E ![left, domain, scalars] 0 1 2).mp (actionSpec.1 left hl)
  have rm := (realize_mapsTo E ![right, domain, scalars] 0 1 2).mp (actionSpec.1 right hr)
  apply graph_eq_of_edges E model lm.1 rm.1
  intro x y
  constructor <;> intro edge
  all_goals
    have hx : E x domain := by
      first
      | exact ((mask af left).mp projScale).2.2 x y |>.mp edge |>.1
      | exact ((actionSpec.2 a pf right ha hpf).mp scaleProj).2 x y |>.mp edge |>.1
    have get (v : M) (hv : E v vectors) : ∃ b, EdgeSpec E v x b ∧ E b scalars := by
      have vm := (realize_mapsTo E ![v, domain, scalars] 0 1 2).mp (actionSpec.1 v hv)
      obtain ⟨b, bv, _⟩ := ((realize_functionOn E ![v, domain] 0 1).mp vm.1).2 x hx
      exact ⟨b, bv, vm.2 x b hx bv⟩
    obtain ⟨b, fb, hb⟩ := get f hf
    obtain ⟨ab, afab, hab⟩ := get af haf
    obtain ⟨bp, pfbp, hbp⟩ := get pf hpf
    obtain ⟨l, lv, _⟩ := get left hl
    obtain ⟨r, rv, hrScalar⟩ := get right hr
    have original := action_value E actionSpec ha hf scale hx fb afab
    have projected := action_value E actionSpec ha hpf scaleProj hx pfbp rv
    have mb := mask_coefficient E mask actionSpec.1 projF hx fb pfbp
    have ml := mask_coefficient E mask actionSpec.1 projScale hx afab lv
    have eq : l = r := by
      by_cases selectedX : E x selected
      · have eb := mb.1 selectedX
        have el := ml.1 selectedX
        subst bp
        obtain ⟨v, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarMap ha hb
        exact el.trans ((unique ab ⟨hab, original⟩).trans (unique r ⟨hrScalar, projected⟩).symm)
      · have eb := mb.2 selectedX
        have el := ml.2 selectedX
        subst bp
        obtain ⟨v, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarMap ha zeroIn
        exact el.trans ((unique zero ⟨zeroIn, absorbs⟩).trans (unique r ⟨hrScalar, projected⟩).symm)
    first
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![left, domain] 0 1).mp lm.1).2 x hx
      have yl := (unique y edge).trans (unique l lv).symm
      exact yl.symm ▸ eq.symm ▸ rv
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![right, domain] 0 1).mp rm.1).2 x hx
      have yr := (unique y edge).trans (unique r rv).symm
      exact yr.symm ▸ eq ▸ lv

/-- A graph is linear when it maps the carrier to itself and preserves the
internal addition and scalar-action tables. -/
def LinearMapSpec (scalars vectors addOp action projection : M) : Prop :=
  Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
  (∀ f g fg pf pg pfg sumProj, E f vectors → E g vectors →
    StepValue E addOp f g fg → EdgeSpec E projection f pf → EdgeSpec E projection g pg →
    EdgeSpec E projection fg pfg → StepValue E addOp pf pg sumProj → pfg = sumProj) ∧
  ∀ a f af pf paf scaleProj, E a scalars → E f vectors →
    StepValue E action a f af → EdgeSpec E projection f pf → EdgeSpec E projection af paf →
    StepValue E action a pf scaleProj → paf = scaleProj

/-- The internally constructed coordinate-mask graph is a linear map. -/
theorem projection_is_linear (model : Models E ZF)
    {domain scalars scalarSquare scalarAdd scalarMul zero vectors addSquare addOp actionProduct action selected projection : M}
    (scalarGroup : GroupTable E scalars scalarSquare scalarAdd zero)
    (mulMap : Realize E ![scalarMul, scalarSquare, scalars] (mapsTo 0 1 2))
    (absorbs : ∀ a, E a scalars → StepValue E scalarMul a zero zero)
    (addCart : Realize E ![addSquare, vectors, vectors] (cartesian 0 1 2))
    (addMap : Realize E ![addOp, addSquare, vectors] (mapsTo 0 1 2))
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors scalarAdd addOp)
    (actionSpec : ActionSpec E domain scalars vectors scalarMul action)
    (projectionMap : Realize E ![projection, vectors, vectors] (mapsTo 0 1 2))
    (mask : MaskSpec E domain zero selected vectors projection) :
    LinearMapSpec E scalars vectors addOp action projection := by
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have projectOut (f g : M) (hf : E f vectors) (h : EdgeSpec E projection f g) : E g vectors :=
    ((realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mp projectionMap).2 f g hf h
  have addOut (f g r : M) (hf : E f vectors) (hg : E g vectors)
      (step : StepValue E addOp f g r) : E r vectors := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![addSquare, vectors, vectors] 0 1 2).mp addCart pair).mpr
      ⟨f, g, hf, hg, ordered⟩
    exact ((realize_mapsTo E ![addOp, addSquare, vectors] 0 1 2).mp addMap).2 pair r hp edge
  have actionOut (a f r : M) (ha : E a scalars) (hf : E f vectors)
      (step : StepValue E action a f r) : E r vectors := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![actionProduct, scalars, vectors] 0 1 2).mp actionCart pair).mpr
      ⟨a, f, ha, hf, ordered⟩
    exact ((realize_mapsTo E ![action, actionProduct, vectors] 0 1 2).mp actionMap).2 pair r hp edge
  refine ⟨projectionMap, ?_, ?_⟩
  · intro f g fg pf pg pfg sumProj hf hg sum projF projG projSum sumProjStep
    have hfg := addOut f g fg hf hg sum
    have hpf := projectOut f pf hf projF
    have hpg := projectOut g pg hg projG
    exact projection_preserves_add E model scalarGroup addSpec mask hf hg hfg hpf hpg
      (projectOut fg pfg hfg projSum) (addOut pf pg sumProj hpf hpg sumProjStep)
      sum projF projG projSum sumProjStep
  · intro a f af pf paf scaleProj ha hf scale projF projScale scaleProjStep
    have haf := actionOut a f af ha hf scale
    have hpf := projectOut f pf hf projF
    exact projection_preserves_smul E model scalarCart mulMap scalarGroup.1 ha (absorbs a ha)
      actionSpec mask hf haf hpf (projectOut af paf haf projScale)
      (actionOut a pf scaleProj ha hpf scaleProjStep) scale projF projScale scaleProjStep

/-- Every internal coordinate mask yields a linear endomorphism of the full
function product over scalar tables satisfying the module laws. -/
theorem exists_productLinearProjection (model : Models E ZF)
    {domain selected scalars scalarSquare add mul zero one : M}
    (scalar : ScalarLaws E scalars scalarSquare add mul zero one) :
    ∃ vectors square addOp z product action projection,
      VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
      MaskSpec E domain zero selected vectors projection ∧
      LinearMapSpec E scalars vectors addOp action projection := by
  obtain ⟨vectors, square, addOp, z, product, action, space, full, addSpec, actionSpec⟩ :=
    exists_productVectorSpaceWithSpecs E model (domain := domain) scalar
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨projection, pMap, pSpec⟩ := exists_projectionGraph E model (selected := selected) scalar.addGroup.1 full
  have mask : MaskSpec E domain zero selected vectors projection := pSpec
  have linear := projection_is_linear E model scalar.addGroup scalar.mulMap scalar.zeroAbsorbs
    addCart space.additiveGroup.2.2.1 space.productCart space.actionMap addSpec actionSpec pMap mask
  exact ⟨vectors, square, addOp, z, product, action, projection, space, full, mask, linear⟩

end OAI.PartitionConsistency.InternalProjectionLinearity

end

/- InternalLinearMapFormulas · Frederico Cançado, CC BY 4.0. -/
section

/-!
# First-order linear endomorphism predicate

The predicate expresses preservation of the two operation tables by an
internal function graph. Its meaning is checked against `LinearMapSpec`.
-/

namespace OAI.PartitionConsistency.InternalLinearMapFormulas

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalProjectionLinearity

variable {M : Type*} (E : M → M → Prop)

def preservesAdd {n : ℕ} (scalars vectors addOp action map : Fin n) : Formula n :=
  rename ![scalars, vectors, addOp, action, map] ((.all (.all (.all (.all (.all (.all (.all ((Formula.mem 5 1).imp ((Formula.mem 6 1).imp ((stepValue 2 5 6 7).imp ((edge 4 5 8).imp ((edge 4 6 9).imp ((edge 4 7 10).imp ((stepValue 2 8 9 11).imp (Formula.equal 10 11))))))))))))))) : Formula 5)

theorem realize_preservesAdd {n : ℕ} (v : Fin n → M) (scalars vectors addOp action map : Fin n) :
    Realize E v (preservesAdd scalars vectors addOp action map) ↔
      ∀ f g fg pf pg pfg sumProj, E f (v vectors) → E g (v vectors) →
        StepValue E (v addOp) f g fg → EdgeSpec E (v map) f pf → EdgeSpec E (v map) g pg →
        EdgeSpec E (v map) fg pfg → StepValue E (v addOp) pf pg sumProj → pfg = sumProj := by
  simp [preservesAdd, Realize, realize_stepValue, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castLT, Fin.castPred]

def preservesScale {n : ℕ} (scalars vectors addOp action map : Fin n) : Formula n :=
  rename ![scalars, vectors, addOp, action, map] ((.all (.all (.all (.all (.all (.all ((Formula.mem 5 0).imp ((Formula.mem 6 1).imp ((stepValue 3 5 6 7).imp ((edge 4 6 8).imp ((edge 4 7 9).imp ((stepValue 3 5 8 10).imp (Formula.equal 9 10))))))))))))) : Formula 5)

theorem realize_preservesScale {n : ℕ} (v : Fin n → M) (scalars vectors addOp action map : Fin n) :
    Realize E v (preservesScale scalars vectors addOp action map) ↔
      ∀ a f af pf paf scaleProj, E a (v scalars) → E f (v vectors) →
        StepValue E (v action) a f af → EdgeSpec E (v map) f pf → EdgeSpec E (v map) af paf →
        StepValue E (v action) a pf scaleProj → paf = scaleProj := by
  simp [preservesScale, Realize, realize_stepValue, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castLT, Fin.castPred]

def linearMap {n : ℕ} (scalars vectors addOp action map : Fin n) : Formula n :=
  (mapsTo map vectors vectors).conj
    ((preservesAdd scalars vectors addOp action map).conj (preservesScale scalars vectors addOp action map))

theorem realize_linearMap {n : ℕ} (v : Fin n → M) (scalars vectors addOp action map : Fin n) :
    Realize E v (linearMap scalars vectors addOp action map) ↔
      LinearMapSpec E (v scalars) (v vectors) (v addOp) (v action) (v map) := by
  change (Realize E v (mapsTo map vectors vectors) ∧
    Realize E v (preservesAdd scalars vectors addOp action map) ∧
    Realize E v (preservesScale scalars vectors addOp action map)) ↔ _
  have mapsEq : Realize E v (mapsTo map vectors vectors) ↔
      Realize E ![v map, v vectors, v vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E v map vectors vectors).trans
      (realize_mapsTo E ![v map, v vectors, v vectors] 0 1 2).symm
  exact and_congr mapsEq (and_congr (realize_preservesAdd E v scalars vectors addOp action map)
    (realize_preservesScale E v scalars vectors addOp action map))

end OAI.PartitionConsistency.InternalLinearMapFormulas

end

/- InternalProjectionExistence · Frederico Cançado, CC BY 4.0. -/
section

/-!
# First-order coordinate projection existence

The predicate identifies the mask projection and asserts that it is a
linear endomorphism of the internally constructed full function product.
-/

namespace OAI.PartitionConsistency.InternalProjectionExistence

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionVectorSpace InternalAlgebraFormulas InternalProductExistence
open InternalProductProjections InternalProjectionLinearity InternalLinearMapFormulas

variable {M : Type*} (E : M → M → Prop)

def maskGraph {n : ℕ} (domain zero selected vectors projection : Fin n) : Formula n :=
  rename ![domain, zero, selected, vectors, projection] (.all (.all
    ((edge 4 5 6).iff ((Formula.mem 5 3).conj
      (rename ![0, 2, 1, 5, 6] projectionGraphValue)))) : Formula 5)

theorem realize_maskGraph {n : ℕ} (v : Fin n → M) (domain zero selected vectors projection : Fin n) :
    Realize E v (maskGraph domain zero selected vectors projection) ↔
      MaskSpec E (v domain) (v zero) (v selected) (v vectors) (v projection) := by
  simp [maskGraph, MaskSpec, projectionGraphValue, projectValue, Realize, realize_functionOn,
    realize_edge, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

  constructor
  · intro h f result
    constructor
    · intro edge
      obtain ⟨hf, graph, values⟩ := (h f result).1 edge
      exact ⟨hf, graph, fun x y => ⟨(values x y).1, fun ⟨hx, out⟩ => (values x y).2 hx out⟩⟩
    · rintro ⟨hf, graph, values⟩
      exact (h f result).2 hf graph.1 graph.2
        (fun x y => ⟨(values x y).mp, fun hx out => (values x y).mpr ⟨hx, out⟩⟩)
  · intro h f result
    constructor
    · intro edge
      obtain ⟨hf, graph, values⟩ := (h f result).mp edge
      exact ⟨hf, graph, fun x y => ⟨(values x y).mp, fun hx out => (values x y).mpr ⟨hx, out⟩⟩⟩
    · intro hf graph1 graph2 values
      exact (h f result).mpr ⟨hf, ⟨graph1, graph2⟩,
        fun x y => ⟨(values x y).1, fun ⟨hx, out⟩ => (values x y).2 hx out⟩⟩

def productProjectionExists : Formula 8 :=
  .ex (.ex (.ex (.ex (.ex (.ex (.ex
    ((vectorSpaceTable 2 4 5 6 7 8 9 10 11 12 13).conj
      ((functionProduct 0 2 8).conj ((maskGraph 0 6 1 8 14).conj (linearMap 2 8 10 13 14))))))))))

theorem realize_productProjectionExists (domain selected scalars scalarSquare add mul zero one : M) :
    Realize E ![domain, selected, scalars, scalarSquare, add, mul, zero, one] productProjectionExists ↔
      ∃ vectors square addOp z product action projection,
        VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
        (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
        MaskSpec E domain zero selected vectors projection ∧
        LinearMapSpec E scalars vectors addOp action projection := by
  simp [productProjectionExists, Realize, realize_vectorSpaceTable, realize_functionProduct,
    realize_maskGraph, realize_linearMap]

def productLinearProjectionsExist : Sentence :=
  .all (.all (.all (.all (.all (.all (.all (.all
    ((scalarLaws 2 3 4 5 6 7).imp productProjectionExists))))))))

theorem realize_productLinearProjectionsExist (model : Models E ZF) :
    Realize E Fin.elim0 productLinearProjectionsExist := by
  simp only [productLinearProjectionsExist, Realize]
  intro domain selected scalars square add mul zero one h
  let env : Fin 8 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 domain) selected) scalars) square) add) mul) zero) one
  have envEq : env = ![domain, selected, scalars, square, add, mul, zero, one] := by
    funext i
    fin_cases i <;> rfl
  change Realize E env (scalarLaws 2 3 4 5 6 7) at h
  change Realize E env productProjectionExists
  rw [envEq] at h ⊢
  have laws : ScalarLaws E scalars square add mul zero one :=
    (realize_scalarLaws E ![domain, selected, scalars, square, add, mul, zero, one] 2 3 4 5 6 7).mp h
  exact (realize_productProjectionExists E domain selected scalars square add mul zero one).mpr
    (exists_productLinearProjection E model (domain := domain) (selected := selected) laws)

/-- A finite first-order ZF derivation of linear coordinate-mask existence. -/
theorem derives_productLinearProjectionsExist :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 productLinearProjectionsExist) := by
  classical
  let sentence := productLinearProjectionsExist
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_productLinearProjectionsExist member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalProjectionExistence

end

/- InternalProjectionFamily · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal indexed families of product projections

Replacement collects the uniquely determined coordinate-mask operators for
an internal family of coordinate sets. Every resulting operator is linear on
the same product-space tables.
-/

namespace OAI.PartitionConsistency.InternalProjectionFamily

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionVectorSpace InternalWordFold InternalGroupTable InternalPointwiseLaws
open InternalScalarActionLaws InternalPointwiseOperations InternalProductProjections
open InternalProjectionLinearity InternalProjectionExistence

variable {M : Type*} (E : M → M → Prop)

def familyValue : Formula 6 := .ex ((edge 3 4 6).conj
  ((mapsTo 5 2 2).conj (maskGraph 0 1 6 2 5)))

private theorem realize_familyValue (domain zero vectors subsets index projection : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain, zero, vectors, subsets] index) projection) familyValue ↔
      ∃ selected, EdgeSpec E subsets index selected ∧
        Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
        MaskSpec E domain zero selected vectors projection := by
  simp [familyValue, Realize, realize_edge, realize_mapsTo, realize_maskGraph]

/-- A selected-coordinate mask determines its output graph uniquely. -/
theorem mask_output_unique (model : Models E ZF)
    {domain zero selected vectors p q f x y : M}
    (pMask : MaskSpec E domain zero selected vectors p)
    (qMask : MaskSpec E domain zero selected vectors q)
    (px : EdgeSpec E p f x) (qy : EdgeSpec E q f y) : x = y := by
  have xp := (pMask f x).mp px
  have yq := (qMask f y).mp qy
  exact graph_eq_of_edges E model xp.2.1 yq.2.1
    (fun i c => (xp.2.2 i c).trans (yq.2.2 i c).symm)

/-- Two internal function graphs satisfying the same mask specification agree. -/
theorem mask_graph_unique (model : Models E ZF)
    {domain zero selected vectors p q : M}
    (pMap : Realize E ![p, vectors, vectors] (mapsTo 0 1 2))
    (qMap : Realize E ![q, vectors, vectors] (mapsTo 0 1 2))
    (pMask : MaskSpec E domain zero selected vectors p)
    (qMask : MaskSpec E domain zero selected vectors q) : p = q := by
  have pm := (realize_mapsTo E ![p, vectors, vectors] 0 1 2).mp pMap
  have qm := (realize_mapsTo E ![q, vectors, vectors] 0 1 2).mp qMap
  have pv := ((realize_functionOn E ![p, vectors] 0 1).mp pm.1).2
  have qv := ((realize_functionOn E ![q, vectors] 0 1).mp qm.1).2
  apply graph_eq_of_edges E model pm.1 qm.1
  intro f result
  constructor
  · intro edge
    have hf := ((pMask f result).mp edge).1
    obtain ⟨other, qedge, _⟩ := qv f hf
    have eq := mask_output_unique E model pMask qMask edge qedge
    exact eq.symm ▸ qedge
  · intro edge
    have hf := ((qMask f result).mp edge).1
    obtain ⟨other, pedge, _⟩ := pv f hf
    have eq := mask_output_unique E model pMask qMask pedge edge
    exact eq ▸ pedge

/-- An internal function assigning coordinate sets determines an internal
function assigning their mask projections. -/
theorem exists_projectionFamily (model : Models E ZF)
    {domain scalars zero vectors indices subsets : M}
    (zeroIn : E zero scalars)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (subsetsGraph : Realize E ![subsets, indices] (functionOn 0 1)) :
    ∃ family, Realize E ![family, indices] (functionOn 0 1) ∧
      ∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
        ∃ selected, EdgeSpec E subsets index selected ∧
          Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
          MaskSpec E domain zero selected vectors projection := by
  have values := ((realize_functionOn E ![subsets, indices] 0 1).mp subsetsGraph).2
  have total (index : M) (hi : E index indices) :
      ∃! projection, Realize E (Fin.snoc (Fin.snoc ![domain, zero, vectors, subsets] index) projection) familyValue := by
    obtain ⟨selected, selectedEdge, selectedUnique⟩ := values index hi
    obtain ⟨projection, projectionMap, mask⟩ := exists_projectionGraph E model (selected := selected) zeroIn full
    refine ⟨projection, (realize_familyValue E domain zero vectors subsets index projection).mpr
      ⟨selected, selectedEdge, projectionMap, mask⟩, ?_⟩
    intro other h
    obtain ⟨selected', selectedEdge', otherMap, otherMask⟩ :=
      (realize_familyValue E domain zero vectors subsets index other).mp h
    have eq := selectedUnique selected' selectedEdge'
    subst selected'
    exact mask_graph_unique E model otherMap projectionMap otherMask mask
  obtain ⟨family, graph, edges⟩ :=
    exists_functionGraph E model familyValue ![domain, zero, vectors, subsets] indices total
  exact ⟨family, graph, fun index projection =>
    (realize_edge E ![family, index, projection] 0 1 2).symm.trans
      ((edges index projection).trans (and_congr_right fun _ =>
        realize_familyValue E domain zero vectors subsets index projection))⟩

/-- All projections in the internal family are linear on the same tables. -/
theorem projectionFamily_linear (model : Models E ZF)
    {domain scalars scalarSquare scalarAdd scalarMul zero vectors addSquare addOp actionProduct action
      indices subsets family : M}
    (scalarGroup : GroupTable E scalars scalarSquare scalarAdd zero)
    (mulMap : Realize E ![scalarMul, scalarSquare, scalars] (mapsTo 0 1 2))
    (absorbs : ∀ a, E a scalars → StepValue E scalarMul a zero zero)
    (addCart : Realize E ![addSquare, vectors, vectors] (cartesian 0 1 2))
    (addMap : Realize E ![addOp, addSquare, vectors] (mapsTo 0 1 2))
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors scalarAdd addOp)
    (actionSpec : ActionSpec E domain scalars vectors scalarMul action)
    (familySpec : ∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
      ∃ selected, EdgeSpec E subsets index selected ∧
        Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
        MaskSpec E domain zero selected vectors projection) :
    ∀ index projection, EdgeSpec E family index projection →
      LinearMapSpec E scalars vectors addOp action projection := by
  intro index projection edge
  obtain ⟨_, selected, _, maps, mask⟩ := (familySpec index projection).mp edge
  exact projection_is_linear E model scalarGroup mulMap absorbs addCart addMap actionCart actionMap
    addSpec actionSpec maps mask

end OAI.PartitionConsistency.InternalProjectionFamily

end

/- InternalCoordinateVectors · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal coordinate vectors

Coordinate functions are built by Replacement, with finite singleton support.
These are set functions in each model of ZF, independent of any field axioms.
-/

namespace OAI.PartitionConsistency.InternalCoordinateVectors

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFunctionSpaces

variable {M : Type*} (E : M → M → Prop)

def coordinateValue : Formula 5 :=
  ((Formula.equal 3 0).conj (Formula.equal 4 2)).disj
    (((Formula.equal 3 0).neg).conj (Formula.equal 4 1))

private theorem realize_coordinateValue (a zero one x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![a, zero, one] x) y) coordinateValue ↔
      (x = a ∧ y = one) ∨ (x ≠ a ∧ y = zero) := by
  simp only [coordinateValue, Realize]
  rfl

/-- A coordinate vector is a function with one distinguished nonzero value. -/
theorem exists_coordinateVector (model : Models E ZF) {domain scalars zero one a : M}
    (hzero : E zero scalars) (hone : E one scalars) (distinct : one ≠ zero)
    (ha : E a domain) :
    ∃ vector, Realize E ![vector, domain, scalars] (mapsTo 0 1 2) ∧
      (∀ x y, EdgeSpec E vector x y ↔ E x domain ∧
        ((x = a ∧ y = one) ∨ (x ≠ a ∧ y = zero))) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero vector support := by
  classical
  have total (x : M) (_ : E x domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![a, zero, one] x) y) coordinateValue := by
    by_cases eq : x = a
    · exact ⟨one, (realize_coordinateValue E a zero one x one).mpr (.inl ⟨eq, rfl⟩),
        fun y hy => ((realize_coordinateValue E a zero one x y).mp hy).elim And.right
          (fun h => (h.1 eq).elim)⟩
    · exact ⟨zero, (realize_coordinateValue E a zero one x zero).mpr (.inr ⟨eq, rfl⟩),
        fun y hy => ((realize_coordinateValue E a zero one x y).mp hy).elim
          (fun h => (eq h.1).elim) And.right⟩
  obtain ⟨vector, graph, edges⟩ := exists_functionGraph E model coordinateValue ![a, zero, one] domain total
  have value (x y : M) : EdgeSpec E vector x y ↔ E x domain ∧
      ((x = a ∧ y = one) ∨ (x ≠ a ∧ y = zero)) :=
    (realize_edge E ![vector, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_coordinateValue E a zero one x y))
  have maps : Realize E ![vector, domain, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mpr ⟨graph, fun x y _ h => by
      rcases ((value x y).mp h).2 with h | h
      · exact h.2.symm ▸ hone
      · exact h.2.symm ▸ hzero⟩
  obtain ⟨empty, he⟩ := model emptySet IsZFAxiom.emptySet
  have emptySpec := (realize_empty E _ 0).mp he
  obtain ⟨support, supportSpec⟩ := exists_adjoin E model empty a
  have finite : Realize E ![support] finiteFormula :=
    adjoin_is_finite E model (empty_is_finite E model emptySpec) (emptySpec a) supportSpec
  refine ⟨vector, maps, value, support, finite, fun x => ?_⟩
  constructor
  · intro hx
    have eq : x = a := ((supportSpec x).mp hx).resolve_left (emptySpec x)
    subst x
    exact ⟨ha, one, (value a one).mpr ⟨ha, .inl ⟨rfl, rfl⟩⟩, distinct⟩
  · rintro ⟨_, c, hval, nonzero⟩
    rcases ((value x c).mp hval).2 with h | h
    · exact (supportSpec x).mpr (.inr h.1)
    · exact (nonzero h.2).elim

end OAI.PartitionConsistency.InternalCoordinateVectors

end

/- InternalCharacterMasks · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Character masks for product coordinates

For a set of coordinates coded as pairs `(a, ν)`, the mask at `α` selects
exactly those pairs with `α ∈ a`. The masks form one internal family.
-/

namespace OAI.PartitionConsistency.InternalCharacterMasks

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalPointwiseOperations InternalProjectionLinearity InternalProjectionFamily
open InternalFields InternalFunctionVectorSpace InternalScalarActionLaws

variable {M : Type*} (E : M → M → Prop)

def selectsCoordinate : Formula 2 :=
  .ex (.ex ((orderedPair 1 2 3).conj (Formula.mem 0 2)))

private theorem realize_selectsCoordinate (index coordinate : M) :
    Realize E (Fin.snoc ![index] coordinate) selectsCoordinate ↔
      ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character := by
  simp only [selectsCoordinate, Realize, realize_orderedPair]
  rfl

def selectedSet : Formula 3 := .all ((Formula.mem 3 2).iff
  ((Formula.mem 3 0).conj (rename ![1, 3] selectsCoordinate)))

private theorem realize_selectedSet (domain index selected : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain] index) selected) selectedSet ↔
      ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
        ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character := by
  simp [selectedSet, selectsCoordinate, Realize, realize_orderedPair, Fin.snoc, Fin.castLT, Fin.castPred,
    Function.comp_def]
  constructor
  · intro h x
    refine ⟨(h x).1, ?_⟩
    rintro ⟨hx, a, ⟨b, pair⟩, ha⟩
    exact (h x).2 hx a b pair ha
  · intro h x
    refine ⟨(h x).mp, ?_⟩
    exact fun hx a b pair ha => (h x).mpr ⟨hx, a, ⟨b, pair⟩, ha⟩

/-- For each bit index, Separation constructs the coordinates where that bit
is present; Replacement collects all those sets in one graph. -/
theorem exists_characterMaskSets (model : Models E ZF) (domain indices : M) :
    ∃ subsets, Realize E ![subsets, indices] (functionOn 0 1) ∧
      ∀ index selected, EdgeSpec E subsets index selected ↔ E index indices ∧
        ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
          ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character := by
  have total (index : M) (_ : E index indices) :
      ∃! selected, Realize E (Fin.snoc (Fin.snoc ![domain] index) selected) selectedSet := by
    obtain ⟨selected, spec⟩ := (realize_separation E selectsCoordinate).mp
      (model _ (IsZFAxiom.separation selectsCoordinate)) ![index] domain
    have meaning (x : M) : E x selected ↔ E x domain ∧
        ∃ a b, OrderedPairSpec E x a b ∧ E index a :=
      (spec x).trans (and_congr_right fun _ => realize_selectsCoordinate E index x)
    refine ⟨selected, (realize_selectedSet E domain index selected).mpr meaning, ?_⟩
    intro other h
    have otherSpec := (realize_selectedSet E domain index other).mp h
    exact model_extensionality E model fun x => (otherSpec x).trans (meaning x).symm
  obtain ⟨subsets, graph, edges⟩ := exists_functionGraph E model selectedSet ![domain] indices total
  exact ⟨subsets, graph, fun index selected =>
    (realize_edge E ![subsets, index, selected] 0 1 2).symm.trans
      ((edges index selected).trans (and_congr_right fun _ => realize_selectedSet E domain index selected))⟩

/-- The bit-indexed character masks determine a single internal family of
product projections. -/
theorem exists_characterProjectionFamily (model : Models E ZF)
    {domain indices scalars zero vectors : M}
    (zeroIn : E zero scalars)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) :
    ∃ subsets family,
      Realize E ![subsets, indices] (functionOn 0 1) ∧
      Realize E ![family, indices] (functionOn 0 1) ∧
      (∀ index selected, EdgeSpec E subsets index selected ↔ E index indices ∧
        ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
          ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character) ∧
      ∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
        ∃ selected, EdgeSpec E subsets index selected ∧
          Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
          MaskSpec E domain zero selected vectors projection := by
  obtain ⟨subsets, subsetGraph, subsetValues⟩ := exists_characterMaskSets E model domain indices
  obtain ⟨family, familyGraph, familyValues⟩ := exists_projectionFamily E model zeroIn full subsetGraph
  exact ⟨subsets, family, subsetGraph, familyGraph, subsetValues, familyValues⟩

/-- A mask sends a coordinate unit function to itself when that coordinate
is selected, and to the zero function otherwise. -/
theorem mask_on_coordinate (model : Models E ZF)
    {domain zero one selected vectors projection coordinate unit zeroVector result : M}
    (mask : MaskSpec E domain zero selected vectors projection)
    (unitGraph : Realize E ![unit, domain] (functionOn 0 1))
    (zeroGraph : Realize E ![zeroVector, domain] (functionOn 0 1))
    (unitValues : ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
      ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (edge : EdgeSpec E projection unit result) :
    (E coordinate selected → result = unit) ∧ (¬ E coordinate selected → result = zeroVector) := by
  classical
  have resultSpec := (mask unit result).mp edge
  constructor
  · intro selectedCoordinate
    apply graph_eq_of_edges E model resultSpec.2.1 unitGraph
    intro x y
    rw [resultSpec.2.2 x y]
    by_cases xs : E x selected
    · simp [xs, unitValues x y]
    · have ne : x ≠ coordinate := fun eq => xs (eq.symm ▸ selectedCoordinate)
      simp [xs, unitValues x y, ne]
  · intro notSelectedCoordinate
    apply graph_eq_of_edges E model resultSpec.2.1 zeroGraph
    intro x y
    rw [resultSpec.2.2 x y, zeroValues x y]
    by_cases xs : E x selected
    · have ne : x ≠ coordinate := fun eq => notSelectedCoordinate (eq ▸ xs)
      simp [xs, unitValues x y, ne]
    · simp [xs]

/-- For a coordinate `(character, slot)`, the corresponding character mask
returns its unit vector exactly when the index belongs to the character. -/
theorem character_projection_coordinate (model : Models E ZF)
    {domain indices zero one vectors subsets family index projection character slot coordinate
      unit zeroVector result : M}
    (subsetValues : ∀ index selected, EdgeSpec E subsets index selected ↔ E index indices ∧
      ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
        ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character)
    (familyValues : ∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
      ∃ selected, EdgeSpec E subsets index selected ∧
        Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
        MaskSpec E domain zero selected vectors projection)
    (projectionEdge : EdgeSpec E family index projection)
    (coordIn : E coordinate domain) (coordPair : OrderedPairSpec E coordinate character slot)
    (unitGraph : Realize E ![unit, domain] (functionOn 0 1))
    (zeroGraph : Realize E ![zeroVector, domain] (functionOn 0 1))
    (unitValues : ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
      ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (resultEdge : EdgeSpec E projection unit result) :
    (E index character → result = unit) ∧ (¬ E index character → result = zeroVector) := by
  obtain ⟨_, selected, selectedEdge, _, mask⟩ := (familyValues index projection).mp projectionEdge
  have selectedSpec := ((subsetValues index selected).mp selectedEdge).2
  have criterion : E coordinate selected ↔ E index character := by
    constructor
    · intro h
      obtain ⟨_, character', slot', pair, bit⟩ := (selectedSpec coordinate).mp h
      obtain ⟨eq, _⟩ := orderedPair_injective E pair coordPair
      exact eq ▸ bit
    · intro bit
      exact (selectedSpec coordinate).mpr ⟨coordIn, character, slot, coordPair, bit⟩
  have result := mask_on_coordinate E model mask unitGraph zeroGraph unitValues zeroValues resultEdge
  exact ⟨fun bit => result.1 (criterion.mpr bit), fun noBit => result.2 (fun h => noBit (criterion.mp h))⟩

/-- A coordinate unit is nonzero when the field's one differs from zero. -/
theorem coordinate_unit_ne_zero {domain zero one coordinate unit zeroVector : M}
    (distinct : zero ≠ one) (coordIn : E coordinate domain)
    (unitValues : ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
      ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero) :
    unit ≠ zeroVector := by
  intro eq
  have edge : EdgeSpec E unit coordinate one := (unitValues coordinate one).mpr ⟨coordIn, .inl ⟨rfl,rfl⟩⟩
  have oneZero := ((zeroValues coordinate one).mp (eq ▸ edge)).2
  exact distinct oneZero.symm

/-- Multiplication by zero sends any product function to the zero function. -/
theorem zero_smul_product (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one vectors action product f result zeroVector : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (actionCart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (hf : E f vectors) (hz : E zeroVector vectors)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (step : StepValue E action zero f result) : result = zeroVector := by
  have zeroIn := field.scalarLaws.addGroup.1
  obtain ⟨pair, pairSpec, edge⟩ := step
  have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp actionCart pair).mpr
    ⟨zero, f, zeroIn, hf, pairSpec⟩
  have resultIn := ((realize_mapsTo E ![action, product, vectors] 0 1 2).mp actionMap).2 pair result pairIn edge
  have resultMap := (realize_mapsTo E ![result, domain, scalars] 0 1 2).mp (actionSpec.1 result resultIn)
  have zeroMap := (realize_mapsTo E ![zeroVector, domain, scalars] 0 1 2).mp (actionSpec.1 zeroVector hz)
  have fMap := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp (actionSpec.1 f hf)
  have actionValues := ((actionSpec.2 zero f result zeroIn hf).mp ⟨pair, pairSpec, edge⟩).2
  apply graph_eq_of_edges E model resultMap.1 zeroMap.1
  intro x y
  constructor
  · intro value
    obtain ⟨hx, scalar, fa, productValue⟩ := (actionValues x y).mp value
    have scalarIn := fMap.2 x scalar hx fa
    have zeroProduct := field.scalarLaws.zeroAbsorbs scalar scalarIn
    have eq := field.mulComm zero scalar y zero zeroIn scalarIn productValue zeroProduct
    exact (zeroValues x y).mpr ⟨hx, eq⟩
  · intro value
    obtain ⟨hx, eq⟩ := (zeroValues x y).mp value
    subst y
    obtain ⟨scalar, fa, _⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fMap.1).2 x hx
    have scalarIn := fMap.2 x scalar hx fa
    have cart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
      (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
        ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
    obtain ⟨productValue, ⟨_, step⟩, _⟩ :=
      existsUnique_stepValue E model cart field.scalarLaws.mulMap zeroIn scalarIn
    have eq := field.mulComm zero scalar productValue zero zeroIn scalarIn step
      (field.scalarLaws.zeroAbsorbs scalar scalarIn)
    exact (actionValues x zero).mpr ⟨hx, scalar, fa, eq ▸ step⟩

/-- Coordinate units are common eigenvectors of the character projections:
the eigenvalue is one or zero according to the character's bit. -/
theorem character_projection_eigenvector (model : Models E ZF)
    {domain indices scalars scalarSquare add mul zero one vectors subsets family index projection
      character slot coordinate unit zeroVector result action product oneResult zeroResult : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (actionCart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (unitIn : E unit vectors) (zeroIn : E zeroVector vectors)
    (subsetValues : ∀ index selected, EdgeSpec E subsets index selected ↔ E index indices ∧
      ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
        ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character)
    (familyValues : ∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
      ∃ selected, EdgeSpec E subsets index selected ∧
        Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
        MaskSpec E domain zero selected vectors projection)
    (projectionEdge : EdgeSpec E family index projection)
    (coordIn : E coordinate domain) (coordPair : OrderedPairSpec E coordinate character slot)
    (unitGraph : Realize E ![unit, domain] (functionOn 0 1))
    (zeroGraph : Realize E ![zeroVector, domain] (functionOn 0 1))
    (unitValues : ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
      ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (resultEdge : EdgeSpec E projection unit result)
    (oneStep : StepValue E action one unit oneResult)
    (zeroStep : StepValue E action zero unit zeroResult) :
    unit ≠ zeroVector ∧
      (E index character → result = oneResult) ∧ (¬ E index character → result = zeroResult) := by
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have oneEq : oneResult = unit := action_identity E model scalarCart field.scalarLaws.mulMap
    actionCart actionMap actionSpec field.scalarLaws.oneIn field.scalarLaws.mulUnit unitIn oneStep
  have zeroEq : zeroResult = zeroVector := zero_smul_product E model field actionCart actionMap
    actionSpec unitIn zeroIn zeroValues zeroStep
  have bit := character_projection_coordinate E model subsetValues familyValues projectionEdge
    coordIn coordPair unitGraph zeroGraph unitValues zeroValues resultEdge
  exact ⟨coordinate_unit_ne_zero E field.distinct coordIn unitValues zeroValues,
    fun h => (bit.1 h).trans oneEq.symm, fun h => (bit.2 h).trans zeroEq.symm⟩

end OAI.PartitionConsistency.InternalCharacterMasks

end

/- InternalCharacterProduct · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Product basis and character projections in one model

The construction combines the full product, its basis supplied by the encoded
fixed-field hypothesis, and a common internal family of linear bit projections.
-/

namespace OAI.PartitionConsistency.InternalCharacterProduct

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionVectorSpace InternalFields InternalLinearBasis InternalFixedFieldBasis
open InternalProductVectorSpace InternalPointwiseLaws InternalScalarActionLaws
open InternalProjectionLinearity InternalProjectionFamily InternalCharacterMasks

variable {M : Type*} (E : M → M → Prop)

/-- The encoded fixed-field basis hypothesis supplies one product basis and
one indexed family of linear character projections on that same product. -/
theorem exists_characterProductSetup (model : Models E ZF)
    {domain indices scalars scalarSquare add mul zero one : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (bases : BasesForField E scalars scalarSquare add mul zero one) :
    ∃ vectors square addOp z product action alphabet foldProduct foldOp w basis subsets family,
      VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
      PointwiseSpec E domain scalars vectors add addOp ∧ ActionSpec E domain scalars vectors mul action ∧
      Realize E ![w] (omega 0) ∧
      CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp ∧
      BasisSpec E w scalars vectors basis zero z alphabet foldOp ∧
      Realize E ![subsets, indices] (functionOn 0 1) ∧
      Realize E ![family, indices] (functionOn 0 1) ∧
      (∀ index selected, EdgeSpec E subsets index selected ↔ E index indices ∧
        ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
          ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character) ∧
      (∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
        ∃ selected, EdgeSpec E subsets index selected ∧
          Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
          MaskSpec E domain zero selected vectors projection) ∧
      ∀ index projection, EdgeSpec E family index projection →
        LinearMapSpec E scalars vectors addOp action projection := by
  obtain ⟨vectors, square, addOp, z, product, action, space, full, addSpec, actionSpec⟩ :=
    exists_productVectorSpaceWithSpecs E model (domain := domain) field.scalarLaws
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨alphabet, foldProduct, foldOp, setup⟩ :=
    exists_combinationSetup E model space.productCart space.actionMap addCart space.additiveGroup.2.2.1
  obtain ⟨w, wInd, wLeast⟩ := exists_omega E model
  have omegaW : Realize E ![w] (omega 0) := (realize_omega E ![w] 0).mpr ⟨wInd, wLeast⟩
  obtain ⟨basis, hb⟩ := bases vectors square addOp z product action alphabet foldProduct foldOp w omegaW space setup
  obtain ⟨subsets, family, subsetGraph, familyGraph, subsetValues, familyValues⟩ :=
    exists_characterProjectionFamily E model (indices := indices) field.scalarLaws.addGroup.1 full
  have linear := projectionFamily_linear E model field.scalarLaws.addGroup field.scalarLaws.mulMap
    field.scalarLaws.zeroAbsorbs addCart space.additiveGroup.2.2.1 space.productCart space.actionMap
    addSpec actionSpec familyValues
  exact ⟨vectors, square, addOp, z, product, action, alphabet, foldProduct, foldOp, w, basis, subsets, family,
    space, full, addSpec, actionSpec, omegaW, setup, hb, subsetGraph, familyGraph, subsetValues, familyValues, linear⟩

end OAI.PartitionConsistency.InternalCharacterProduct

end

/- InternalCoordinateFamily · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal families of coordinate unit vectors

Replacement collects the uniquely defined coordinate unit functions into an
internal injection from the coordinate set to the full product.
-/

namespace OAI.PartitionConsistency.InternalCoordinateFamily

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalCoordinateVectors InternalPointwiseOperations InternalCharacterProduct
open InternalWordFold InternalFunctionSpaces InternalPointwiseLaws InternalPointwiseInverses InternalScalarActionLaws
open InternalFunctionVectorSpace InternalFields InternalLinearBasis InternalFixedFieldBasis InternalProjectionLinearity
open InternalCharacterMasks

variable {M : Type*} (E : M → M → Prop)

def coordinateGraphValue : Formula 5 :=
  (functionOn 4 0).conj (.all (.all ((edge 4 5 6).iff
    ((Formula.mem 5 0).conj (((Formula.equal 5 3).conj (Formula.equal 6 2)).disj
      (((Formula.equal 5 3).neg).conj (Formula.equal 6 1)))))))

private theorem realize_coordinateGraphValue (domain zero one coordinate unit : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain, zero, one] coordinate) unit) coordinateGraphValue ↔
      Realize E ![unit, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)) := by
  simp [coordinateGraphValue, Realize, realize_functionOn, realize_edge, Fin.snoc, Fin.castLT, Fin.castPred]
  intro _ _
  constructor
  · intro h x y
    exact ⟨(h x y).1, fun ⟨hx, out⟩ => (h x y).2 hx out⟩
  · intro h x y
    exact ⟨(h x y).mp, fun hx out => (h x y).mpr ⟨hx, out⟩⟩

/-- The coordinate-unit family is a single internal injection into the full
product, with every member given by its coordinate formula. -/
theorem exists_coordinateUnitFamily (model : Models E ZF)
    {domain scalars zero one vectors : M}
    (zeroIn : E zero scalars) (oneIn : E one scalars) (distinct : one ≠ zero)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) :
    ∃ units, Realize E ![units, domain, vectors] (injection 0 1 2) ∧
      ∀ coordinate unit, EdgeSpec E units coordinate unit ↔ E coordinate domain ∧
        Realize E ![unit, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
          ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)) := by
  have total (coordinate : M) (hc : E coordinate domain) :
      ∃! unit, Realize E (Fin.snoc (Fin.snoc ![domain, zero, one] coordinate) unit) coordinateGraphValue := by
    obtain ⟨unit, maps, values, _⟩ := exists_coordinateVector E model zeroIn oneIn distinct hc
    have graph := ((realize_mapsTo E ![unit, domain, scalars] 0 1 2).mp maps).1
    refine ⟨unit, (realize_coordinateGraphValue E domain zero one coordinate unit).mpr ⟨graph, values⟩, ?_⟩
    intro other h
    obtain ⟨otherGraph, otherValues⟩ := (realize_coordinateGraphValue E domain zero one coordinate other).mp h
    exact graph_eq_of_edges E model otherGraph graph fun x y => (otherValues x y).trans (values x y).symm
  obtain ⟨units, graph, edges⟩ :=
    exists_functionGraph E model coordinateGraphValue ![domain, zero, one] domain total
  have spec (coordinate unit : M) : EdgeSpec E units coordinate unit ↔ E coordinate domain ∧
      Realize E ![unit, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)) :=
    (realize_edge E ![units, coordinate, unit] 0 1 2).symm.trans
      ((edges coordinate unit).trans (and_congr_right fun _ =>
        realize_coordinateGraphValue E domain zero one coordinate unit))
  have maps : Realize E ![units, domain, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![units, domain, vectors] 0 1 2).mpr ⟨graph, ?_⟩
    intro coordinate unit hc edge
    obtain ⟨_, unitGraph, unitValues⟩ := (spec coordinate unit).mp edge
    obtain ⟨canonical, canonicalMap, canonicalValues, _⟩ := exists_coordinateVector E model zeroIn oneIn distinct hc
    have eq := graph_eq_of_edges E model unitGraph
      ((realize_mapsTo E ![canonical, domain, scalars] 0 1 2).mp canonicalMap).1
      (fun x y => (unitValues x y).trans (canonicalValues x y).symm)
    exact (full unit).mpr (eq.symm ▸ canonicalMap)
  have inj : Realize E ![units, domain, vectors] (injection 0 1 2) := by
    refine (realize_injection E ![units, domain, vectors] 0 1 2).mpr ⟨maps, ?_⟩
    intro a b unit ha hb au bu
    by_contra ne
    have av := ((spec a unit).mp au).2.2
    have bv := ((spec b unit).mp bu).2.2
    have aOne : EdgeSpec E unit a one := (av a one).mpr ⟨ha, .inl ⟨rfl,rfl⟩⟩
    have aZero : EdgeSpec E unit a zero := (bv a zero).mpr ⟨ha, .inr ⟨ne,rfl⟩⟩
    have graphU := ((spec a unit).mp au).2.1
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![unit, domain] 0 1).mp graphU).2 a ha
    exact distinct ((unique one aOne).trans (unique zero aZero).symm)
  exact ⟨units, inj, spec⟩

/-- Construct a product basis, linear character masks, and an injective
coordinate-unit family on the same internal vector space. -/
theorem exists_characterProductWithUnits (model : Models E ZF)
    {domain indices scalars scalarSquare add mul zero one : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (bases : BasesForField E scalars scalarSquare add mul zero one) :
    ∃ vectors square addOp z product action alphabet foldProduct foldOp w basis subsets family zeroVector units,
      VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
      PointwiseSpec E domain scalars vectors add addOp ∧ ActionSpec E domain scalars vectors mul action ∧
      Realize E ![w] (omega 0) ∧
      CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp ∧
      BasisSpec E w scalars vectors basis zero z alphabet foldOp ∧
      Realize E ![family, indices] (functionOn 0 1) ∧
      (∀ index selected, EdgeSpec E subsets index selected ↔ E index indices ∧
        ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
          ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character) ∧
      (∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
        ∃ selected, EdgeSpec E subsets index selected ∧
          Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
          MaskSpec E domain zero selected vectors projection) ∧
      (∀ index projection, EdgeSpec E family index projection →
        LinearMapSpec E scalars vectors addOp action projection) ∧
      E zeroVector vectors ∧ zeroVector = z ∧
      (∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero) ∧
      Realize E ![units, domain, vectors] (injection 0 1 2) ∧
      ∀ coordinate unit, EdgeSpec E units coordinate unit ↔ E coordinate domain ∧
        Realize E ![unit, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
          ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)) := by
  obtain ⟨vectors, square, addOp, z, product, action, alphabet, foldProduct, foldOp, w, basis, subsets, family,
    space, full, addSpec, actionSpec, omegaW, setup, hb, _, familyGraph, subsetValues, familyValues, linear⟩ :=
    exists_characterProductSetup E model (domain := domain) (indices := indices) field bases
  obtain ⟨finiteVectors, finite⟩ := exists_finitelySupportedSpace E model domain scalars zero
  obtain ⟨zeroVector, hzFinite, zeroValues⟩ := exists_zeroVector E model field.scalarLaws.addGroup.1 finite
  have hz : E zeroVector vectors := (full zeroVector).mpr ((finite zeroVector).mp hzFinite).1
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  have zeroUnit := pointwise_unit E model field.scalarLaws.addGroup addSpec hz zeroValues z space.additiveGroup.1
  obtain ⟨r, _, unique⟩ := existsUnique_stepValue E model addCart space.additiveGroup.2.2.1 hz space.additiveGroup.1
  have sameZero : zeroVector = z :=
    (unique zeroVector ⟨hz, (space.additiveGroup.2.2.2.2.1 zeroVector hz).2⟩).trans
      (unique z ⟨space.additiveGroup.1, zeroUnit.1⟩).symm
  obtain ⟨units, unitInj, unitValues⟩ := exists_coordinateUnitFamily E model
    field.scalarLaws.addGroup.1 field.scalarLaws.oneIn field.distinct.symm full
  exact ⟨vectors, square, addOp, z, product, action, alphabet, foldProduct, foldOp, w, basis, subsets, family,
    zeroVector, units, space, full, addSpec, actionSpec, omegaW, setup, hb, familyGraph, subsetValues,
    familyValues, linear, hz, sameZero, zeroValues, unitInj, unitValues⟩

/-- Each unit in the internal coordinate family is a nonzero eigenvector of
each bit projection, with eigenvalue determined by its character. -/
theorem coordinateFamily_eigenvector (model : Models E ZF)
    {domain indices scalars scalarSquare add mul zero one vectors product action subsets family zeroVector units
      index projection character slot coordinate unit : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (actionCart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (zeroIn : E zeroVector vectors)
    (zeroGraph : Realize E ![zeroVector, domain] (functionOn 0 1))
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit ↔ E coordinate domain ∧
      Realize E ![unit, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (subsetValues : ∀ index selected, EdgeSpec E subsets index selected ↔ E index indices ∧
      ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
        ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character)
    (familyValues : ∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
      ∃ selected, EdgeSpec E subsets index selected ∧
        Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
        MaskSpec E domain zero selected vectors projection)
    (projectionEdge : EdgeSpec E family index projection)
    (coordPair : OrderedPairSpec E coordinate character slot) (unitEdge : EdgeSpec E units coordinate unit) :
    ∃ result oneResult zeroResult, EdgeSpec E projection unit result ∧
      StepValue E action one unit oneResult ∧ StepValue E action zero unit zeroResult ∧
      unit ≠ zeroVector ∧ (E index character → result = oneResult) ∧
      (¬ E index character → result = zeroResult) := by
  have uv := (unitValues coordinate unit).mp unitEdge
  have unitMap := ((realize_injection E ![units, domain, vectors] 0 1 2).mp unitInj).1
  have unitIn := ((realize_mapsTo E ![units, domain, vectors] 0 1 2).mp unitMap).2 coordinate unit uv.1 unitEdge
  obtain ⟨_, selected, _, projectionMap, _⟩ := (familyValues index projection).mp projectionEdge
  have projectionGraph := ((realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mp projectionMap).1
  obtain ⟨result, resultEdge, _⟩ := ((realize_functionOn E ![projection, vectors] 0 1).mp projectionGraph).2 unit unitIn
  have actionValues (scalar : M) (hs : E scalar scalars) : ∃ result, StepValue E action scalar unit result := by
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model scalar unit
    have hp := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp actionCart pair).mpr
      ⟨scalar, unit, hs, unitIn, ordered⟩
    have graph := ((realize_mapsTo E ![action, product, vectors] 0 1 2).mp actionMap).1
    obtain ⟨result, edge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp graph).2 pair hp
    exact ⟨result, pair, ordered, edge⟩
  obtain ⟨oneResult, oneStep⟩ := actionValues one field.scalarLaws.oneIn
  obtain ⟨zeroResult, zeroStep⟩ := actionValues zero field.scalarLaws.addGroup.1
  have eigen := character_projection_eigenvector E model field actionCart actionMap actionSpec unitIn zeroIn
    subsetValues familyValues projectionEdge uv.1 coordPair uv.2.1 zeroGraph uv.2.2 zeroValues resultEdge oneStep zeroStep
  exact ⟨result, oneResult, zeroResult, resultEdge, oneStep, zeroStep, eigen⟩

end OAI.PartitionConsistency.InternalCoordinateFamily

end

/- InternalCoordinateEvaluation · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Coordinate evaluation for internal linear combinations

Coordinate evaluation is an internal map from the product to its scalars.
A separate scalar transition computes the contribution of each scalar-vector
letter at the selected coordinate.
-/

namespace OAI.PartitionConsistency.InternalCoordinateEvaluation

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalSetOperations InternalWordFold InternalWordFoldSimulation
open InternalLinearBasis InternalPointwiseLaws InternalScalarActionLaws

variable {M : Type*} (E : M → M → Prop)

def coordinateValue : Formula 3 := edge 1 0 2

private theorem realize_coordinateValue (coordinate f c : M) :
    Realize E (Fin.snoc (Fin.snoc ![coordinate] f) c) coordinateValue ↔ EdgeSpec E f coordinate c := by
  simp only [coordinateValue, realize_edge]
  rfl

/-- Evaluating all internal product functions at one internal coordinate is
itself an internal function graph. -/
theorem exists_coordinateEvaluation (model : Models E ZF)
    {domain scalars vectors coordinate : M} (coordIn : E coordinate domain)
    (functions : ∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2)) :
    ∃ evaluation, Realize E ![evaluation, vectors, scalars] (mapsTo 0 1 2) ∧
      ∀ f c, EdgeSpec E evaluation f c ↔ E f vectors ∧ EdgeSpec E f coordinate c := by
  have total (f : M) (hf : E f vectors) :
      ∃! c, Realize E (Fin.snoc (Fin.snoc ![coordinate] f) c) coordinateValue := by
    have maps := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp (functions f hf)
    obtain ⟨c, edge, unique⟩ := ((realize_functionOn E ![f, domain] 0 1).mp maps.1).2 coordinate coordIn
    refine ⟨c, ?_, fun other h => unique other ?_⟩
    · exact (realize_coordinateValue E coordinate f c).mpr edge
    · exact (realize_coordinateValue E coordinate f other).mp h
  obtain ⟨evaluation, graph, edges⟩ := exists_functionGraph E model coordinateValue ![coordinate] vectors total
  have spec (f c : M) : EdgeSpec E evaluation f c ↔ E f vectors ∧ EdgeSpec E f coordinate c :=
    (realize_edge E ![evaluation, f, c] 0 1 2).symm.trans
      ((edges f c).trans (and_congr_right fun _ => realize_coordinateValue E coordinate f c))
  refine ⟨evaluation, (realize_mapsTo E ![evaluation, vectors, scalars] 0 1 2).mpr ⟨graph, ?_⟩, spec⟩
  intro f c hf edge
  have fm := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp (functions f hf)
  exact fm.2 coordinate c coordIn ((spec f c).mp edge).2

def scalarCombinationStep : Formula 5 :=
  .ex (.ex (.ex (.ex (.ex (.ex ((orderedPair 3 5 6).conj ((orderedPair 6 7 8).conj ((edge 8 2 9).conj ((stepValue 1 7 9 10).conj ((stepValue 0 5 10 4)))))))))))

private theorem realize_scalarCombinationStep (add mul coordinate pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![add, mul, coordinate] pair) result) scalarCombinationStep ↔
      ∃ state letter scalar vector coefficient scaled,
        OrderedPairSpec E pair state letter ∧ OrderedPairSpec E letter scalar vector ∧
        EdgeSpec E vector coordinate coefficient ∧ StepValue E mul scalar coefficient scaled ∧
        StepValue E add state scaled result := by
  simp only [scalarCombinationStep, Realize, realize_orderedPair, realize_edge, realize_stepValue]
  rfl

/-- Construct the scalar transition that evaluates each vector letter at a
fixed coordinate before adding its weighted contribution. -/
theorem exists_scalarCombinationStep (model : Models E ZF)
    {domain scalars scalarSquare add mul vectors alphabet coordinate : M}
    (coordIn : E coordinate domain)
    (functions : ∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2))
    (addMap : Realize E ![add, scalarSquare, scalars] (mapsTo 0 1 2))
    (mulMap : Realize E ![mul, scalarSquare, scalars] (mapsTo 0 1 2))
    (alphabetCart : Realize E ![alphabet, scalars, vectors] (cartesian 0 1 2)) :
    ∃ product op,
      Realize E ![product, scalars, alphabet] (cartesian 0 1 2) ∧
      Realize E ![op, product, scalars] (mapsTo 0 1 2) ∧
      ∀ state letter result, StepValue E op state letter result ↔
        E state scalars ∧ E letter alphabet ∧ ∃ scalar vector coefficient scaled,
          OrderedPairSpec E letter scalar vector ∧ EdgeSpec E vector coordinate coefficient ∧
          StepValue E mul scalar coefficient scaled ∧ StepValue E add state scaled result := by
  obtain ⟨product, productCart⟩ := exists_cartesian E model scalars alphabet
  have output (op : M) (maps : Realize E ![op, scalarSquare, scalars] (mapsTo 0 1 2))
      (a b r : M) (ha : E a scalars) (hb : E b scalars) (step : StepValue E op a b r) : E r scalars := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mp scalarCart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![op, scalarSquare, scalars] 0 1 2).mp maps).2 pair r hp edge
  have total (pair : M) (hp : E pair product) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc ![add, mul, coordinate] pair) result) scalarCombinationStep := by
    obtain ⟨state, letter, hs, hl, ordered⟩ :=
      ((realize_cartesian E ![product, scalars, alphabet] 0 1 2).mp productCart pair).mp hp
    obtain ⟨scalar, vector, ha, hv, letterOrder⟩ :=
      ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp alphabetCart letter).mp hl
    have vm := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp (functions vector hv)
    obtain ⟨coefficient, vc, uniqueC⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp vm.1).2 coordinate coordIn
    have hc := vm.2 coordinate coefficient coordIn vc
    obtain ⟨scaled, ⟨scaledIn, scale⟩, uniqueScale⟩ := existsUnique_stepValue E model scalarCart mulMap ha hc
    obtain ⟨result, ⟨_, sum⟩, uniqueSum⟩ := existsUnique_stepValue E model scalarCart addMap hs scaledIn
    refine ⟨result, (realize_scalarCombinationStep E add mul coordinate pair result).mpr
      ⟨state, letter, scalar, vector, coefficient, scaled, ordered, letterOrder, vc, scale, sum⟩, ?_⟩
    intro result' resultSpec
    obtain ⟨state', letter', scalar', vector', coefficient', scaled', ordered', letterOrder', vc', scale', sum'⟩ :=
      (realize_scalarCombinationStep E add mul coordinate pair result').mp resultSpec
    obtain ⟨eqState, eqLetter⟩ := orderedPair_injective E ordered' ordered
    subst state'
    subst letter'
    obtain ⟨eqScalar, eqVector⟩ := orderedPair_injective E letterOrder' letterOrder
    subst scalar'
    subst vector'
    have eqC := uniqueC coefficient' vc'
    subst coefficient'
    have eqScaled := uniqueScale scaled' ⟨output mul mulMap scalar coefficient scaled' ha hc scale', scale'⟩
    subst scaled'
    exact uniqueSum result' ⟨output add addMap state scaled result' hs scaledIn sum', sum'⟩
  obtain ⟨op, graph, edges⟩ :=
    exists_functionGraph E model scalarCombinationStep ![add, mul, coordinate] product total
  have spec (pair result : M) : EdgeSpec E op pair result ↔ E pair product ∧
      ∃ state letter scalar vector coefficient scaled,
        OrderedPairSpec E pair state letter ∧ OrderedPairSpec E letter scalar vector ∧
        EdgeSpec E vector coordinate coefficient ∧ StepValue E mul scalar coefficient scaled ∧
        StepValue E add state scaled result :=
    (realize_edge E ![op, pair, result] 0 1 2).symm.trans
      ((edges pair result).trans (and_congr_right fun _ => realize_scalarCombinationStep E add mul coordinate pair result))
  have maps : Realize E ![op, product, scalars] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![op, product, scalars] 0 1 2).mpr ⟨graph, ?_⟩
    intro pair result hp edge
    obtain ⟨state, letter, hs, hl, ordered⟩ :=
      ((realize_cartesian E ![product, scalars, alphabet] 0 1 2).mp productCart pair).mp hp
    obtain ⟨scalar, vector, ha, hv, letterOrder⟩ :=
      ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp alphabetCart letter).mp hl
    obtain ⟨_, state', letter', scalar', vector', coefficient, scaled, ordered', letterOrder', vc, scale, sum⟩ :=
      (spec pair result).mp edge
    obtain ⟨eqState, eqLetter⟩ := orderedPair_injective E ordered' ordered
    subst state'
    subst letter'
    obtain ⟨eqScalar, eqVector⟩ := orderedPair_injective E letterOrder' letterOrder
    subst scalar'
    subst vector'
    have vm := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp (functions vector hv)
    exact output add addMap state scaled result hs
      (output mul mulMap scalar coefficient scaled ha (vm.2 coordinate coefficient coordIn vc) scale) sum
  refine ⟨product, op, productCart, maps, ?_⟩
  intro state letter result
  constructor
  · rintro ⟨pair, ordered, edge⟩
    obtain ⟨hp, state', letter', scalar, vector, coefficient, scaled, ordered', letterOrder, vc, scale, sum⟩ :=
      (spec pair result).mp edge
    obtain ⟨eqState, eqLetter⟩ := orderedPair_injective E ordered' ordered
    subst state'
    subst letter'
    obtain ⟨state', letter', hs, hl, ordered'⟩ :=
      ((realize_cartesian E ![product, scalars, alphabet] 0 1 2).mp productCart pair).mp hp
    obtain ⟨eqState, eqLetter⟩ := orderedPair_injective E ordered' ordered
    subst state'
    subst letter'
    exact ⟨hs, hl, scalar, vector, coefficient, scaled, letterOrder, vc, scale, sum⟩
  · rintro ⟨hs, hl, scalar, vector, coefficient, scaled, letterOrder, vc, scale, sum⟩
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model state letter
    have hp := ((realize_cartesian E ![product, scalars, alphabet] 0 1 2).mp productCart pair).mpr
      ⟨state, letter, hs, hl, ordered⟩
    exact ⟨pair, ordered, (spec pair result).mpr
      ⟨hp, state, letter, scalar, vector, coefficient, scaled, ordered, letterOrder, vc, scale, sum⟩⟩

/-- Evaluating a vector fold at one coordinate agrees with the scalar fold
that evaluates each of its terms at that coordinate. -/
theorem coordinate_wordFold_simulation (model : Models E ZF)
    {w domain scalars scalarSquare add mul vectors vectorAdd action actionProduct
      alphabet vectorProduct vectorEval zeroVector zero coordinate evaluation scalarProduct scalarEval
      code vectorResult scalarResult : M}
    (hOmega : Realize E ![w] (omega 0)) (coordIn : E coordinate domain)
    (functions : ∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2))
    (addMap : Realize E ![add, scalarSquare, scalars] (mapsTo 0 1 2))
    (mulMap : Realize E ![mul, scalarSquare, scalars] (mapsTo 0 1 2))
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (scalarCart' : Realize E ![scalarProduct, scalars, alphabet] (cartesian 0 1 2))
    (scalarMap : Realize E ![scalarEval, scalarProduct, scalars] (mapsTo 0 1 2))
    (scalarValues : ∀ state letter result, StepValue E scalarEval state letter result ↔
      E state scalars ∧ E letter alphabet ∧ ∃ scalar vector coefficient scaled,
        OrderedPairSpec E letter scalar vector ∧ EdgeSpec E vector coordinate coefficient ∧
        StepValue E mul scalar coefficient scaled ∧ StepValue E add state scaled result)
    (evaluationValues : ∀ f c, EdgeSpec E evaluation f c ↔ E f vectors ∧ EdgeSpec E f coordinate c)
    (zeroIn : E zeroVector vectors)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (vectorFold : WordFold E w alphabet vectorEval vectors zeroVector code vectorResult)
    (scalarFold : WordFold E w alphabet scalarEval scalars zero code scalarResult) :
    EdgeSpec E vectorResult coordinate scalarResult := by
  have output (op product inputs letters outputs a b r : M)
      (cart : Realize E ![product, inputs, letters] (cartesian 0 1 2))
      (maps : Realize E ![op, product, outputs] (mapsTo 0 1 2))
      (ha : E a inputs) (hb : E b letters) (step : StepValue E op a b r) : E r outputs := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![product, inputs, letters] 0 1 2).mp cart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![op, product, outputs] 0 1 2).mp maps).2 pair r hp edge
  have base : EdgeSpec E evaluation zeroVector zero :=
    (evaluationValues zeroVector zero).mpr ⟨zeroIn, (zeroValues coordinate zero).mpr ⟨coordIn, rfl⟩⟩
  have simulate (state value letter next nextValue : M)
      (stateIn : E state vectors) (valueIn : E value scalars) (letterIn : E letter alphabet)
      (related : EdgeSpec E evaluation state value)
      (vectorStep : StepValue E vectorEval state letter next)
      (scalarStep : StepValue E scalarEval value letter nextValue) : EdgeSpec E evaluation next nextValue := by
    obtain ⟨_, _, scalar, vector, scaled, letterPair, scale, sum⟩ := (setup.2.2.2 state letter next).mp vectorStep
    obtain ⟨_, _, scalar', vector', coefficient, term, letterPair', vc, scalarScale, scalarSum⟩ :=
      (scalarValues value letter nextValue).mp scalarStep
    obtain ⟨eqScalar, eqVector⟩ := orderedPair_injective E letterPair' letterPair
    subst scalar'
    subst vector'
    have letterData := ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp setup.1 letter).mp letterIn
    obtain ⟨scalar', vector', scalarIn, vectorIn, letterPair'⟩ := letterData
    obtain ⟨eqScalar, eqVector⟩ := orderedPair_injective E letterPair' letterPair
    subst scalar'
    subst vector'
    have scaledIn := output action actionProduct scalars vectors vectors scalar vector scaled actionCart actionMap scalarIn vectorIn scale
    have nextIn := output vectorEval vectorProduct vectors alphabet vectors state letter next setup.2.1 setup.2.2.1 stateIn letterIn vectorStep
    have scalarNextIn := output scalarEval scalarProduct scalars alphabet scalars value letter nextValue scalarCart' scalarMap valueIn letterIn scalarStep
    have scaledMap := (realize_mapsTo E ![scaled, domain, scalars] 0 1 2).mp (functions scaled scaledIn)
    have nextMap := (realize_mapsTo E ![next, domain, scalars] 0 1 2).mp (functions next nextIn)
    have vectorMap := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp (functions vector vectorIn)
    have coefficientIn := vectorMap.2 coordinate coefficient coordIn vc
    obtain ⟨scaledCoordinate, scaledEdge, _⟩ :=
      ((realize_functionOn E ![scaled, domain] 0 1).mp scaledMap.1).2 coordinate coordIn
    have scaledCoordinateIn := scaledMap.2 coordinate scaledCoordinate coordIn scaledEdge
    obtain ⟨nextCoordinate, nextEdge, _⟩ :=
      ((realize_functionOn E ![next, domain] 0 1).mp nextMap.1).2 coordinate coordIn
    have nextCoordinateIn := nextMap.2 coordinate nextCoordinate coordIn nextEdge
    have stateEdge := ((evaluationValues state value).mp related).2
    have computedScale := action_value E actionSpec scalarIn vectorIn scale coordIn vc scaledEdge
    obtain ⟨_, _, scaleUnique⟩ := existsUnique_stepValue E model scalarCart mulMap scalarIn coefficientIn
    have termIn := output mul scalarSquare scalars scalars scalars scalar coefficient term scalarCart mulMap scalarIn coefficientIn scalarScale
    have eqTerm := (scaleUnique scaledCoordinate ⟨scaledCoordinateIn, computedScale⟩).trans
      (scaleUnique term ⟨termIn, scalarScale⟩).symm
    subst term
    have computedSum := pointwise_value E addSpec stateIn scaledIn sum coordIn stateEdge scaledEdge nextEdge
    obtain ⟨_, _, sumUnique⟩ := existsUnique_stepValue E model scalarCart addMap valueIn scaledCoordinateIn
    have eqResult := (sumUnique nextCoordinate ⟨nextCoordinateIn, computedSum⟩).trans
      (sumUnique nextValue ⟨scalarNextIn, scalarSum⟩).symm
    exact (evaluationValues next nextValue).mpr ⟨nextIn, eqResult ▸ nextEdge⟩
  have related := wordFold_simulate E model hOmega vectorFold scalarFold base simulate
  exact ((evaluationValues vectorResult scalarResult).mp related).2

end OAI.PartitionConsistency.InternalCoordinateEvaluation

end
