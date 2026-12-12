import InternalProductProjections
import InternalBasisCoordinateAddition
import InternalBasisCoordinateScaling

/-! Splitting a finite combination by a definable set of indices. -/

namespace OAI.PartitionConsistency.InternalCombinationMaskSplit

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordFold InternalZeroWordFold InternalFunctionVectorSpace InternalLinearBasis
open InternalFields InternalGroupTable InternalProductProjections InternalIndexedCombination InternalBasisCoordinateAddition
open InternalBasisCoordinateScaling InternalPointwiseOperations InternalAlignedCombinationAddition

variable {M : Type*} (E : M → M → Prop)

/-- Split a coefficient function into its parts on an index set and its
complement; the two values add to the original value at every index. -/
theorem exists_complementaryCoefficientMasks (model : Models E ZF)
    {scalars square add mul zero one n selected coefficients : M}
    (field : FieldTable E scalars square add mul zero one)
    (coeffMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2)) :
    ∃ outside left right, (∀ i, E i outside ↔ E i n ∧ ¬ E i selected) ∧
      Realize E ![left, n, scalars] (mapsTo 0 1 2) ∧
      Realize E ![right, n, scalars] (mapsTo 0 1 2) ∧
      (∀ i a, EdgeSpec E left i a ↔ E i n ∧
        ((E i selected ∧ EdgeSpec E coefficients i a) ∨ (¬ E i selected ∧ a = zero))) ∧
      (∀ i a, EdgeSpec E right i a ↔ E i n ∧
        ((¬ E i selected ∧ EdgeSpec E coefficients i a) ∨ (E i selected ∧ a = zero))) ∧
      ∀ i a b c, E i n → EdgeSpec E left i a → EdgeSpec E right i b →
        EdgeSpec E coefficients i c → StepValue E add a b c := by
  classical
  let predicate : Formula 2 := (Formula.mem 1 0).neg
  obtain ⟨outside, outSpec⟩ := (realize_separation E predicate).mp
    (model _ (IsZFAxiom.separation predicate)) ![selected] n
  have outsideSpec (i : M) : E i outside ↔ E i n ∧ ¬ E i selected := outSpec i
  obtain ⟨left, leftMap, leftEdges⟩ := exists_projectionFunction E model (selected := selected)
    field.scalarLaws.addGroup.1 coeffMap
  obtain ⟨right, rightMap, rawRight⟩ := exists_projectionFunction E model (selected := outside)
    field.scalarLaws.addGroup.1 coeffMap
  have rightEdges (i a : M) : EdgeSpec E right i a ↔ E i n ∧
      ((¬ E i selected ∧ EdgeSpec E coefficients i a) ∨ (E i selected ∧ a = zero)) := by
    rw [rawRight, outsideSpec]
    by_cases hn : E i n <;> by_cases hs : E i selected <;> simp [hn, hs]
  refine ⟨outside, left, right, outsideSpec, leftMap, rightMap, leftEdges, rightEdges, ?_⟩
  intro i a b c hi la rb cc
  have cm := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have cIn := cm.2 i c hi cc
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp cm.1).2 i hi
  by_cases hs : E i selected
  · have aEdge := ((leftEdges i a).mp la).2.resolve_right (fun h => h.1 hs)
    have bZero := ((rightEdges i b).mp rb).2.resolve_left (fun h => h.1 hs)
    have aEq := (unique a aEdge.2).trans (unique c cc).symm
    subst a
    rcases bZero with ⟨_, rfl⟩
    exact (field.scalarLaws.addGroup.2.2.2.2.1 c cIn).2
  · have aZero := ((leftEdges i a).mp la).2.resolve_left (fun h => hs h.1)
    have bEdge := ((rightEdges i b).mp rb).2.resolve_right (fun h => hs h.1)
    have bEq := (unique b bEdge.2).trans (unique c cc).symm
    subst b
    rcases aZero with ⟨_, rfl⟩
    exact (field.scalarLaws.addGroup.2.2.2.2.1 c cIn).1

/-- Split an internal finite combination at any supplied index set. The
new combinations use the original tags and their folds add to the original
fold, even for internally finite nonstandard lengths. -/
theorem combinationFold_split_indices (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval code coefficients result selected : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (combination : Combination E w scalars generating alphabet code coefficients)
    (fold : WordFold E w alphabet eval vectors zero code result) :
    ∃ n tags left right leftCode rightCode leftValue rightValue,
      E n w ∧ Realize E ![tags, n, generating] (injection 0 1 2) ∧
      (∃ originalWord, Realize E ![originalWord, n, alphabet] (mapsTo 0 1 2) ∧
        OrderedPairSpec E code n originalWord ∧ ∀ i letter, EdgeSpec E originalWord i letter ↔ E i n ∧
          ∃ a v, EdgeSpec E coefficients i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v) ∧
      Realize E ![coefficients, n, scalars] (mapsTo 0 1 2) ∧
      (∀ i a, EdgeSpec E left i a ↔ E i n ∧
        ((E i selected ∧ EdgeSpec E coefficients i a) ∨ (¬ E i selected ∧ a = scalarZero))) ∧
      (∀ i a, EdgeSpec E right i a ↔ E i n ∧
        ((¬ E i selected ∧ EdgeSpec E coefficients i a) ∨ (E i selected ∧ a = scalarZero))) ∧
      Combination E w scalars generating alphabet leftCode left ∧
      Combination E w scalars generating alphabet rightCode right ∧
      WordFold E w alphabet eval vectors zero leftCode leftValue ∧
      WordFold E w alphabet eval vectors zero rightCode rightValue ∧
      StepValue E add leftValue rightValue result := by
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, codePair, _, wordEdges⟩ :=
    combination_wordEdges E model combination
  obtain ⟨_, left, right, _, leftMap, rightMap, leftEdges, rightEdges, pointwise⟩ :=
    exists_complementaryCoefficientMasks E model field coeffMap (selected := selected)
  obtain ⟨leftCode, leftWord, leftComb, leftPair, leftWordMap, leftWordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 generatingSub tagsInj leftMap
  obtain ⟨rightCode, rightWord, rightComb, rightPair, rightWordMap, rightWordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 generatingSub tagsInj rightMap
  have leftCodeSpec : Realize E ![w, alphabet, leftCode] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, leftCode] 0 1 2).mpr ⟨n, hn, leftWord, leftWordMap, leftPair⟩
  have rightCodeSpec : Realize E ![w, alphabet, rightCode] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, rightCode] 0 1 2).mpr ⟨n, hn, rightWord, rightWordMap, rightPair⟩
  obtain ⟨leftValue, ⟨_, leftFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 leftCodeSpec
  obtain ⟨rightValue, ⟨_, rightFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 rightCodeSpec
  have lf : WordFold E w alphabet eval vectors zero leftCode leftValue :=
    (realize_wordFold E ![w, alphabet, eval, vectors, zero, leftCode, leftValue] 0 1 2 3 4 5 6).mp leftFold
  have rf : WordFold E w alphabet eval vectors zero rightCode rightValue :=
    (realize_wordFold E ![w, alphabet, eval, vectors, zero, rightCode, rightValue] 0 1 2 3 4 5 6).mp rightFold
  have tagInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
    ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  have tagMap : Realize E ![tags, n, vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![tags, n, vectors] 0 1 2).mpr
      ⟨tagInfo.1, fun i v hi edge => generatingSub v (tagInfo.2 i v hi edge)⟩
  have sum := combinationFold_add_aligned E model omegaSpec hn space setup tagMap leftMap rightMap coeffMap
    leftWordMap rightWordMap wordMap leftPair rightPair codePair leftWordEdges rightWordEdges wordEdges pointwise lf rf fold
  exact ⟨n, tags, left, right, leftCode, rightCode, leftValue, rightValue, hn, tagsInj, ⟨word, wordMap, codePair, wordEdges⟩, coeffMap,
    leftEdges, rightEdges, leftComb, rightComb, lf, rf, sum⟩

#print axioms combinationFold_split_indices

#print axioms exists_complementaryCoefficientMasks

end OAI.PartitionConsistency.InternalCombinationMaskSplit
