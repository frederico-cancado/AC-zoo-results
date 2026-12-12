import InternalNormalizeFunctional
import InternalBasisCoordinateAddition
import InternalBasisCoordinateScaling
import InternalIndexedCombination
import InternalWordFoldLaws

/-! Internally definable finite linear span and its algebraic closure. -/

namespace OAI.PartitionConsistency.InternalLinearSpan

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalZeroWordFold
open InternalGroupTable InternalFunctionVectorSpace InternalLinearBasis InternalBasisPaddingInvariant InternalWordFoldLaws InternalSubspaceCosets
open InternalBasisCoordinateAddition InternalBasisCoordinateScaling InternalIndexedCombination InternalFiniteFoldScaling

variable {M : Type*} (E : M → M → Prop)

def Spanned (w scalars vectors generating zero alphabet eval point : M) : Prop :=
  ∃ code coefficients, Combination E w scalars generating alphabet code coefficients ∧
    WordFold E w alphabet eval vectors zero code point

def spanned : Formula 8 := .ex (.ex ((combination 0 1 3 5 8 9).conj (wordFold 0 5 6 2 4 8 7)))

theorem realize_spanned (w scalars vectors generating zero alphabet eval point : M) :
    Realize E (Fin.snoc ![w, scalars, vectors, generating, zero, alphabet, eval] point) spanned ↔
      Spanned E w scalars vectors generating zero alphabet eval point := by
  simp [spanned, Spanned, Realize, realize_combination, realize_wordFold]

/-- The span of an internal set is an internal subset of the vector carrier. -/
theorem exists_linearSpan (model : Models E ZF)
    {w scalars vectors generating zero alphabet eval : M} :
    ∃ span, ∀ point, E point span ↔ E point vectors ∧ Spanned E w scalars vectors generating zero alphabet eval point := by
  obtain ⟨span, spanSpec⟩ := (realize_separation E spanned).mp (model _ (IsZFAxiom.separation spanned))
    ![w, scalars, vectors, generating, zero, alphabet, eval] vectors
  exact ⟨span, fun point => (spanSpec point).trans (and_congr_right fun _ =>
    realize_spanned E w scalars vectors generating zero alphabet eval point)⟩

/-- Finite spans are closed under vector addition. -/
theorem spanned_add (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval x y z : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (spanX : Spanned E w scalars vectors generating zero alphabet eval x)
    (spanY : Spanned E w scalars vectors generating zero alphabet eval y)
    (sum : StepValue E add x y z) : Spanned E w scalars vectors generating zero alphabet eval z := by
  obtain ⟨codeX, coeffX, combX, foldX⟩ := spanX
  obtain ⟨codeY, coeffY, combY, foldY⟩ := spanY
  obtain ⟨n, tags, paddedX, ca, ga, wa, paddedY, cb, gb, wb, hn, tagsInj,
    combA, foldA, pairA, wordEdgesA, combB, foldB, pairB, wordEdgesB, _, _, _, _, _, _⟩ :=
    exists_commonTagCombinations E model omegaSpec field space setup generatingSub combX combY foldX foldY
  obtain ⟨na, ta, fa, _, coeffMapA, _, wordMapA, pairA', _⟩ := combA
  obtain ⟨nb, tb, fb, _, coeffMapB, _, wordMapB, pairB', _⟩ := combB
  obtain ⟨eqNa, eqWa⟩ := orderedPair_injective E pairA' pairA
  obtain ⟨eqNb, eqWb⟩ := orderedPair_injective E pairB' pairB
  subst na
  subst fa
  subst nb
  subst fb
  obtain ⟨sumCoeff, sumCode, sumWord, sumValue, _, _, sumComb, sumFold, sumStep, _, _⟩ :=
    exists_sumCombination E model omegaSpec hn field space setup generatingSub tagsInj coeffMapA coeffMapB
      wordMapA wordMapB pairA pairB wordEdgesA wordEdgesB foldA foldB
  have xIn := wordFold_result_mem E foldX
  have yIn := wordFold_result_mem E foldY
  have sumIn := wordFold_result_mem E sumFold
  have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  have zIn : E z vectors := by
    obtain ⟨p, ordered, edge⟩ := sum
    have hp := ((realize_cartesian E ![square, vectors, vectors] 0 1 2).mp cart p).mpr ⟨x, y, xIn, yIn, ordered⟩
    exact ((realize_mapsTo E ![add, square, vectors] 0 1 2).mp space.additiveGroup.2.2.1).2 p z hp edge
  obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart space.additiveGroup.2.2.1 xIn yIn
  have eq := (unique sumValue ⟨sumIn, sumStep⟩).trans (unique z ⟨zIn, sum⟩).symm
  exact ⟨sumCode, sumCoeff, sumComb, eq ▸ sumFold⟩

/-- Finite spans are closed under scalar multiplication. -/
theorem spanned_scale (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval scalar x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (scalarIn : E scalar scalars)
    (spanX : Spanned E w scalars vectors generating zero alphabet eval x)
    (scale : StepValue E action scalar x y) : Spanned E w scalars vectors generating zero alphabet eval y := by
  obtain ⟨code, coefficients, combination, fold⟩ := spanX
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, _, wordEdges⟩ :=
    combination_wordEdges E model combination
  obtain ⟨multiplier, multiplierFunctional, multiplierEdges⟩ :=
    exists_scalarMultiplier E model field.scalarLaws scalarIn
  obtain ⟨scaledCoeff, scaledMap, scaledEdges⟩ := exists_composition E model coeffMap multiplierFunctional.1
  obtain ⟨scaledCode, scaledWord, scaledComb, scaledPair, scaledWordMap, scaledWordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 generatingSub tagsInj scaledMap
  have codeSpec : Realize E ![w, alphabet, scaledCode] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, scaledCode] 0 1 2).mpr ⟨n, hn, scaledWord, scaledWordMap, scaledPair⟩
  obtain ⟨result, ⟨_, resultFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 codeSpec
  have resultFold' := (realize_wordFold E ![w, alphabet, eval, vectors, zero, scaledCode, result] 0 1 2 3 4 5 6).mp resultFold
  have tagInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
    ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  have coeffInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have tagMap : Realize E ![tags, n, vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![tags, n, vectors] 0 1 2).mpr
      ⟨tagInfo.1, fun i v hi edge => generatingSub v (tagInfo.2 i v hi edge)⟩
  have pointwise (i a b : M) (hi : E i n) (ea : EdgeSpec E coefficients i a) (eb : EdgeSpec E scaledCoeff i b) :
      StepValue E scalarMul scalar a b := by
    obtain ⟨_, a', ea', multEdge⟩ := (scaledEdges i b).mp eb
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp coeffInfo.1).2 i hi
    have eq := (unique a' ea').trans (unique a ea).symm
    subst a'
    exact ((multiplierEdges a b).mp multEdge).2
  have resultScale := combinationFold_scale_aligned E model omegaSpec hn space setup scalarIn tagMap coeffMap scaledMap
    wordMap scaledWordMap pair scaledPair wordEdges scaledWordEdges pointwise fold resultFold'
  have xIn := wordFold_result_mem E fold
  have actionInfo := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  obtain ⟨inputPair, inputOrdered⟩ := orderedPair_exists E model scalar x
  have inputIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart inputPair).mpr
    ⟨scalar, x, scalarIn, xIn, inputOrdered⟩
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionInfo.1).2 inputPair inputIn
  have stepEdge (out : M) (step : StepValue E action scalar x out) : EdgeSpec E action inputPair out := by
    obtain ⟨p, hp, edge⟩ := step
    have eq := orderedPair_unique E model hp inputOrdered
    exact eq ▸ edge
  have eq := (unique result (stepEdge result resultScale)).trans (unique y (stepEdge y scale)).symm
  exact ⟨scaledCode, scaledCoeff, scaledComb, eq ▸ resultFold'⟩

/-- The empty linear combination spans the zero vector. -/
theorem spanned_zero (model : Models E ZF)
    {w scalars vectors generating zero alphabet evalProduct eval add action : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (zeroIn : E zero vectors) : Spanned E w scalars vectors generating zero alphabet eval zero := by
  obtain ⟨empty, emptyIn, emptySpec⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.1
  have emptyOn : Realize E ![empty, empty] (functionOn 0 1) :=
    (realize_functionOn E ![empty, empty] 0 1).mpr
      ⟨fun p hp => (emptySpec p hp).elim, fun x hx => (emptySpec x hx).elim⟩
  have emptyMap (target : M) : Realize E ![empty, empty, target] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![empty, empty, target] 0 1 2).mpr ⟨emptyOn, fun x y hx _ => (emptySpec x hx).elim⟩
  have emptyInj : Realize E ![empty, empty, generating] (injection 0 1 2) :=
    (realize_injection E ![empty, empty, generating] 0 1 2).mpr
      ⟨emptyMap generating, fun i j a hi _ _ _ => (emptySpec i hi).elim⟩
  obtain ⟨code, pair⟩ := orderedPair_exists E model empty empty
  have combination : Combination E w scalars generating alphabet code empty :=
    ⟨empty, empty, empty, emptyIn, emptyMap scalars, emptyInj, emptyMap alphabet, pair,
      fun i hi => (emptySpec i hi).elim⟩
  have codeSpec : Realize E ![w, alphabet, code] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, code] 0 1 2).mpr ⟨empty, emptyIn, empty, emptyMap alphabet, pair⟩
  obtain ⟨result, ⟨_, fold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1 zeroIn codeSpec
  have fold' : WordFold E w alphabet eval vectors zero code result :=
    (realize_wordFold E ![w, alphabet, eval, vectors, zero, code, result] 0 1 2 3 4 5 6).mp fold
  have eq : result = zero := wordFold_empty_value E emptySpec pair fold'
  exact ⟨code, empty, combination, eq ▸ fold'⟩

/-- The internal finite span is a subspace, including closure under
additive inverses. -/
theorem exists_linearSpanSubspace (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors) :
    ∃ span, SubspaceClosure E scalars vectors add zero action span ∧
      ∀ x, E x span ↔ E x vectors ∧ Spanned E w scalars vectors generating zero alphabet eval x := by
  obtain ⟨span, spanSpec⟩ := exists_linearSpan E model
    (w := w) (scalars := scalars) (vectors := vectors) (generating := generating) (zero := zero) (alphabet := alphabet) (eval := eval)
  have vectorCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  have actionInfo := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  have actionValue (scalar x : M) (hs : E scalar scalars) (hx : E x vectors) :
      ∃ y, E y vectors ∧ StepValue E action scalar x y := by
    obtain ⟨p, pair⟩ := orderedPair_exists E model scalar x
    have hp := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart p).mpr
      ⟨scalar, x, hs, hx, pair⟩
    obtain ⟨y, edge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionInfo.1).2 p hp
    exact ⟨y, actionInfo.2 p y hp edge, p, pair, edge⟩
  refine ⟨span, ?_, spanSpec⟩
  refine ⟨fun x hx => ((spanSpec x).mp hx).1, ?_, ?_, ?_, ?_⟩
  · exact (spanSpec zero).mpr ⟨space.additiveGroup.1, spanned_zero E model omegaSpec setup space.additiveGroup.1⟩
  · intro x y z hx hy sum
    have xData := (spanSpec x).mp hx
    have yData := (spanSpec y).mp hy
    obtain ⟨p, ordered, edge⟩ := sum
    have hp := ((realize_cartesian E ![square, vectors, vectors] 0 1 2).mp vectorCart p).mpr
      ⟨x, y, xData.1, yData.1, ordered⟩
    have zIn := ((realize_mapsTo E ![add, square, vectors] 0 1 2).mp space.additiveGroup.2.2.1).2 p z hp edge
    exact (spanSpec z).mpr ⟨zIn, spanned_add E model omegaSpec field space setup generatingSub xData.2 yData.2 ⟨p, ordered, edge⟩⟩
  · intro x hx
    have xData := (spanSpec x).mp hx
    obtain ⟨negativeOne, negativeIn, oneNeg, _⟩ := field.scalarLaws.addGroup.2.2.2.2.2 one field.scalarLaws.oneIn
    obtain ⟨negative, negativeVectorIn, negativeAction⟩ := actionValue negativeOne x negativeIn xData.1
    have negativeSpan := spanned_scale E model omegaSpec field space setup generatingSub negativeIn xData.2 negativeAction
    obtain ⟨zeroScaled, _, zeroAction⟩ := actionValue scalarZero x field.scalarLaws.addGroup.1 xData.1
    have zeroScaledEq := InternalBasisNonzero.zeroScalar_action E model field space xData.1 zeroAction
    subst zeroScaled
    obtain ⟨sum, ⟨_, sumStep⟩, _⟩ := existsUnique_stepValue E model vectorCart space.additiveGroup.2.2.1 xData.1 negativeVectorIn
    obtain ⟨reverse, ⟨_, reverseStep⟩, _⟩ := existsUnique_stepValue E model vectorCart space.additiveGroup.2.2.1 negativeVectorIn xData.1
    obtain ⟨unitScaled, _, unitAction⟩ := actionValue one x field.scalarLaws.oneIn xData.1
    have unitEq := space.actionUnit x unitScaled xData.1 unitAction
    subst unitScaled
    have sumZero := space.scalarDistrib one negativeOne scalarZero x x negative zero sum field.scalarLaws.oneIn
      negativeIn field.scalarLaws.addGroup.1 xData.1 oneNeg unitAction negativeAction zeroAction sumStep
    have sumEq := space.addComm x negative sum reverse xData.1 negativeVectorIn sumStep reverseStep
    subst sum
    subst reverse
    exact ⟨negative, (spanSpec negative).mpr ⟨negativeVectorIn, negativeSpan⟩, sumStep, reverseStep⟩
  · intro scalar x y scalarIn hx step
    have xData := (spanSpec x).mp hx
    obtain ⟨p, pair, edge⟩ := step
    have hp := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart p).mpr
      ⟨scalar, x, scalarIn, xData.1, pair⟩
    have yIn := actionInfo.2 p y hp edge
    exact (spanSpec y).mpr ⟨yIn, spanned_scale E model omegaSpec field space setup generatingSub scalarIn xData.2 ⟨p, pair, edge⟩⟩

#print axioms exists_linearSpanSubspace

#print axioms spanned_zero

#print axioms spanned_scale

#print axioms exists_linearSpan
#print axioms spanned_add

end OAI.PartitionConsistency.InternalLinearSpan
