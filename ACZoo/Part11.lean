module

public import ACZoo.Part01
public import ACZoo.Part02
public import ACZoo.Part03
public import ACZoo.Part04
public import ACZoo.Part05
public import ACZoo.Part06
public import ACZoo.Part07
public import ACZoo.Part08
public import ACZoo.Part09
public import ACZoo.Part10

@[expose] public section

/- InternalNormalizeFunctional · Frederico Cançado, CC BY 4.0. -/
section

/-! Normalize an internal linear functional at a nonzero value. -/

namespace OAI.PartitionConsistency.InternalNormalizeFunctional

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionVectorSpace InternalFields InternalAdditiveFunctional
open InternalFiniteFoldScaling InternalBasisCoordinateScaling InternalFixedFieldBasis
open InternalFunctionalDecomposition InternalLinearBasis InternalSubspaceCosets

variable {M : Type*} (E : M → M → Prop)

/-- Scaling the values of an internal linear functional by a field element
produces another internal linear functional. -/
theorem exists_scaledScalarFunctional (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action hom factor : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (_space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (functional : AdditiveFunctional E vectors scalars add scalarAdd hom)
    (scalePreserves : ∀ scalar x y a b, E scalar scalars → E x vectors → StepValue E action scalar x y →
      EdgeSpec E hom x a → EdgeSpec E hom y b → StepValue E scalarMul scalar a b)
    (factorIn : E factor scalars) :
    ∃ scaled, AdditiveFunctional E vectors scalars add scalarAdd scaled ∧
      (∀ scalar x y a b, E scalar scalars → E x vectors → StepValue E action scalar x y →
        EdgeSpec E scaled x a → EdgeSpec E scaled y b → StepValue E scalarMul scalar a b) ∧
      (∀ x b, EdgeSpec E scaled x b ↔ E x vectors ∧ ∃ a, EdgeSpec E hom x a ∧ StepValue E scalarMul factor a b) := by
  obtain ⟨multiplier, multiplierFunctional, multiplierEdges⟩ :=
    exists_scalarMultiplier E model field.scalarLaws factorIn
  obtain ⟨scaled, scaledMap, scaledEdges⟩ := exists_composition E model functional.1 multiplierFunctional.1
  have homInfo := (realize_mapsTo E ![hom, vectors, scalars] 0 1 2).mp functional.1
  have multiplierInfo := (realize_mapsTo E ![multiplier, scalars, scalars] 0 1 2).mp multiplierFunctional.1
  have scaledInfo := (realize_mapsTo E ![scaled, vectors, scalars] 0 1 2).mp scaledMap
  have valueSpec (x b : M) : EdgeSpec E scaled x b ↔ E x vectors ∧
      ∃ a, EdgeSpec E hom x a ∧ StepValue E scalarMul factor a b := by
    rw [scaledEdges x b]
    constructor
    · rintro ⟨hx, a, ha, image⟩
      exact ⟨hx, a, ha, ((multiplierEdges a b).mp image).2⟩
    · rintro ⟨hx, a, ha, step⟩
      exact ⟨hx, a, ha, (multiplierEdges a b).mpr ⟨homInfo.2 x a hx ha, step⟩⟩
  have scalarGroup := field.scalarLaws.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have outMem (x y out : M) (hx : E x scalars) (hy : E y scalars) (step : StepValue E scalarAdd x y out) : E out scalars := by
    obtain ⟨p, pair, edge⟩ := step
    have hp := ((realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mp scalarCart p).mpr ⟨x, y, hx, hy, pair⟩
    exact ((realize_mapsTo E ![scalarAdd, scalarSquare, scalars] 0 1 2).mp scalarGroup.2.2.1).2 p out hp edge
  have addProof : AdditiveFunctional E vectors scalars add scalarAdd scaled := by
    refine ⟨scaledMap, ?_⟩
    intro x y z ax ay az s hx hy addXY ex ey ez addImages
    obtain ⟨_, fx, hfx, max⟩ := (scaledEdges x ax).mp ex
    obtain ⟨_, fy, hfy, may⟩ := (scaledEdges y ay).mp ey
    obtain ⟨hz, fz, hfz, maz⟩ := (scaledEdges z az).mp ez
    have fxIn := homInfo.2 x fx hx hfx
    have fyIn := homInfo.2 y fy hy hfy
    obtain ⟨sum, ⟨sumIn, sumStep⟩, _⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 fxIn fyIn
    have eqF := functional.2 x y z fx fy fz sum hx hy addXY hfx hfy hfz sumStep
    subst fz
    exact multiplierFunctional.2 fx fy sum ax ay az s fxIn fyIn sumStep max may maz addImages
  refine ⟨scaled, addProof, ?_, valueSpec⟩
  intro scalar x y a b scalarIn xIn actionStep ex ey
  obtain ⟨_, fx, hfx, factorFx⟩ := (valueSpec x a).mp ex
  obtain ⟨yIn, fy, hfy, factorFy⟩ := (valueSpec y b).mp ey
  have fxIn := homInfo.2 x fx xIn hfx
  have fyIn := homInfo.2 y fy yIn hfy
  have aIn := scaledInfo.2 x a xIn ex
  have bIn := scaledInfo.2 y b yIn ey
  have scalarFx := scalePreserves scalar x y fx fy scalarIn xIn actionStep hfx hfy
  obtain ⟨sf, ⟨sfIn, sfStep⟩, _⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap scalarIn factorIn
  obtain ⟨fs, ⟨fsIn, fsStep⟩, _⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap factorIn scalarIn
  have eqSF := field.mulComm scalar factor sf fs scalarIn factorIn sfStep fsStep
  subst fs
  obtain ⟨middle, ⟨middleIn, middleStep⟩, _⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap sfIn fxIn
  obtain ⟨result, ⟨resultIn, resultStep⟩, _⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap scalarIn aIn
  have leftAssoc := field.scalarLaws.mulAssoc scalar factor fx sf a middle result scalarIn factorIn fxIn sfStep factorFx middleStep resultStep
  have rightAssoc := field.scalarLaws.mulAssoc factor scalar fx sf fy middle b factorIn scalarIn fxIn fsStep scalarFx middleStep factorFy
  have eq := leftAssoc.symm.trans rightAssoc
  exact eq ▸ resultStep

/-- An encoded basis yields a normalized linear separator for each
nonzero vector. -/
theorem basis_normalized_point_separation (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval point : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : InternalLinearBasis.CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : InternalLinearBasis.BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (pointIn : E point vectors) (nonzero : point ≠ zero) :
    ∃ separator, AdditiveFunctional E vectors scalars add scalarAdd separator ∧
      (∀ scalar x y a b, E scalar scalars → E x vectors → StepValue E action scalar x y →
        EdgeSpec E separator x a → EdgeSpec E separator y b → StepValue E scalarMul scalar a b) ∧
      EdgeSpec E separator point one := by
  obtain ⟨functional, value, additive, scalarPreserves, edge, ne⟩ :=
    basis_linear_nonzero_separation E model omegaSpec field space setup basisSpec pointIn nonzero
  have info := (realize_mapsTo E ![functional, vectors, scalars] 0 1 2).mp additive.1
  have valueIn := info.2 point value pointIn edge
  obtain ⟨inverse, inverseIn, valueInverse⟩ := field.inverse value valueIn ne
  have group := field.scalarLaws.addGroup
  have cart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp group.2.1)
  obtain ⟨reversed, ⟨_, inverseValue⟩, _⟩ :=
    existsUnique_stepValue E model cart field.scalarLaws.mulMap inverseIn valueIn
  have eq := field.mulComm value inverse one reversed valueIn inverseIn valueInverse inverseValue
  have inverseOne : StepValue E scalarMul inverse value one := eq.symm ▸ inverseValue
  obtain ⟨separator, separatorAdd, separatorScale, separatorEdges⟩ :=
    exists_scaledScalarFunctional E model field space additive scalarPreserves inverseIn
  have separatorOne := (separatorEdges point one).mpr ⟨pointIn, value, edge, inverseOne⟩
  exact ⟨separator, separatorAdd, separatorScale, separatorOne⟩

/-- The fixed-field basis hypothesis supplies a normalized separator
for every nonzero vector of every internal vector space over the field. -/
theorem bases_normalized_point_separation (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action point : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (pointIn : E point vectors) (nonzero : point ≠ zero) :
    ∃ separator, AdditiveFunctional E vectors scalars add scalarAdd separator ∧
      (∀ scalar x y a b, E scalar scalars → E x vectors → StepValue E action scalar x y →
        EdgeSpec E separator x a → EdgeSpec E separator y b → StepValue E scalarMul scalar a b) ∧
      EdgeSpec E separator point one := by
  obtain ⟨w, wInd, wLeast⟩ := exists_omega E model
  have omegaSpec : Realize E ![w] (omega 0) := (realize_omega E ![w] 0).mpr ⟨wInd, wLeast⟩
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨alphabet, evalProduct, eval, setup⟩ := exists_combinationSetup E model
    space.productCart space.actionMap addCart space.additiveGroup.2.2.1
  obtain ⟨basis, basisSpec⟩ := bases vectors square add zero product action alphabet evalProduct eval w omegaSpec space setup
  exact basis_normalized_point_separation E model omegaSpec field space setup basisSpec pointIn nonzero

/-- Under the fixed-field basis hypothesis every scalar linear functional
on an internal subspace extends to the ambient vector space. -/
theorem scalarFunctional_extension_of_bases (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action subspace hom : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (functional : AdditiveFunctional E subspace scalars add scalarAdd hom)
    (scalePreserves : ∀ scalar x z value result, E scalar scalars → E x subspace →
      StepValue E action scalar x z → EdgeSpec E hom x value → EdgeSpec E hom z result → StepValue E scalarMul scalar value result) :
    ∃ extension, AdditiveFunctional E vectors scalars add scalarAdd extension ∧
      (∀ scalar x z value result, E scalar scalars → E x vectors → StepValue E action scalar x z →
        EdgeSpec E extension x value → EdgeSpec E extension z result → StepValue E scalarMul scalar value result) ∧
      ∀ x value, E x subspace → EdgeSpec E hom x value → EdgeSpec E extension x value := by
  apply scalarFunctional_extension_of_point_separation E model field space sub functional scalePreserves
  intro quotient qSquare qAdd qZero qProduct qAction point qSpace pointIn nonzero
  exact bases_normalized_point_separation E model field bases qSpace pointIn nonzero








end OAI.PartitionConsistency.InternalNormalizeFunctional

end

/- InternalLinearSpan · Frederico Cançado, CC BY 4.0. -/
section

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










end OAI.PartitionConsistency.InternalLinearSpan

end

/- InternalCoordinateTags · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Recovering coordinates from a finite list of unit vectors

The internal injection of coordinate units is inverted on its image, then
composed with the injective vector list of a finite combination.
-/

namespace OAI.PartitionConsistency.InternalCoordinateTags

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteRanges InternalLinearBasis

variable {M : Type*} (E : M → M → Prop)

/-- An internal injection is a bijection onto its internal image, and its
inverse identifies the unique source of each image point. -/
theorem exists_injectionImageInverse (model : Models E ZF)
    {domain codomain units : M} (inj : Realize E ![units, domain, codomain] (injection 0 1 2)) :
    ∃ image inverse,
      (∀ unit, E unit image ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit) ∧
      Realize E ![inverse, image, domain] (injection 0 1 2) ∧
      ∀ unit coordinate, EdgeSpec E inverse unit coordinate ↔
        E unit image ∧ E coordinate domain ∧ EdgeSpec E units coordinate unit := by
  have injs := (realize_injection E ![units, domain, codomain] 0 1 2).mp inj
  have um := (realize_mapsTo E ![units, domain, codomain] 0 1 2).mp injs.1
  obtain ⟨image, imageSpec⟩ := exists_image E model um.1 (fun _ h => h)
  have into : Realize E ![units, domain, image] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![units, domain, image] 0 1 2).mpr
      ⟨um.1, fun a b ha edge => (imageSpec b).mpr ⟨a, ha, edge⟩⟩
  have imageInj : Realize E ![units, domain, image] (injection 0 1 2) :=
    (realize_injection E ![units, domain, image] 0 1 2).mpr ⟨into, injs.2⟩
  have imageSurj : Realize E ![units, domain, image] (surjection 0 1 2) :=
    (realize_surjection E ![units, domain, image] 0 1 2).mpr ⟨into, fun _ h => (imageSpec _).mp h⟩
  obtain ⟨inverse, inverseInj, _, inverseEdges⟩ := exists_inverse_bijection E model imageInj imageSurj
  exact ⟨image, inverse, imageSpec, inverseInj, inverseEdges⟩

/-- A finite injective list of unit vectors has an injective internal list of
the corresponding coordinates, with the same positions. -/
theorem exists_coordinateTags (model : Models E ZF)
    {domain codomain units n vectorList : M}
    (unitInj : Realize E ![units, domain, codomain] (injection 0 1 2)) :
    ∃ image,
      (∀ unit, E unit image ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit) ∧
      (Realize E ![vectorList, n, image] (injection 0 1 2) →
        ∃ tags, Realize E ![tags, n, domain] (injection 0 1 2) ∧
          ∀ i coordinate, EdgeSpec E tags i coordinate ↔ E i n ∧
            ∃ unit, EdgeSpec E vectorList i unit ∧ EdgeSpec E units coordinate unit) := by
  obtain ⟨image, inverse, imageSpec, inverseInj, inverseEdges⟩ := exists_injectionImageInverse E model unitInj
  refine ⟨image, imageSpec, ?_⟩
  intro listInj
  have list := (realize_injection E ![vectorList, n, image] 0 1 2).mp listInj
  have inverse := (realize_injection E ![inverse, image, domain] 0 1 2).mp inverseInj
  obtain ⟨tags, tagsMap, tagsEdges⟩ := exists_composition E model list.1 inverse.1
  have tagsInj : Realize E ![tags, n, domain] (injection 0 1 2) := by
    refine (realize_injection E ![tags, n, domain] 0 1 2).mpr ⟨tagsMap, ?_⟩
    intro a b c ha hb ac bc
    obtain ⟨_, ua, aUa, uaC⟩ := (tagsEdges a c).mp ac
    obtain ⟨_, ub, bUb, ubC⟩ := (tagsEdges b c).mp bc
    have lmap := (realize_mapsTo E ![vectorList, n, image] 0 1 2).mp list.1
    have eq := inverse.2 ua ub c (lmap.2 a ua ha aUa) (lmap.2 b ub hb bUb) uaC ubC
    exact list.2 a b ua ha hb aUa (eq.symm ▸ bUb)
  refine ⟨tags, tagsInj, fun i coordinate => ?_⟩
  rw [tagsEdges]
  constructor
  · rintro ⟨hi, unit, listEdge, invEdge⟩
    exact ⟨hi, unit, listEdge, ((inverseEdges unit coordinate).mp invEdge).2.2⟩
  · rintro ⟨hi, unit, listEdge, unitEdge⟩
    have lmap := (realize_mapsTo E ![vectorList, n, image] 0 1 2).mp list.1
    have unitImage := lmap.2 i unit hi listEdge
    have umap := (realize_mapsTo E ![units, domain, codomain] 0 1 2).mp
      ((realize_injection E ![units, domain, codomain] 0 1 2).mp unitInj).1
    have coordIn := InternalWordInduction.edge_mem_domain E umap.1 unitEdge
    exact ⟨hi, unit, listEdge, (inverseEdges unit coordinate).mpr ⟨unitImage, coordIn, unitEdge⟩⟩

end OAI.PartitionConsistency.InternalCoordinateTags

end

/- InternalCoordinateTrackerFold · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Evaluating finite combinations of coordinate units

A prefix tracker is a scalar fold run for a finite injectively tagged list
of coordinate units. At a listed coordinate, its final value is exactly the
coefficient attached to that coordinate.
-/

namespace OAI.PartitionConsistency.InternalCoordinateTrackerFold

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalOmegaBounds InternalOrdinalBounds InternalOrdinalOrder
open InternalWordFold InternalFields InternalPrefixTracker

variable {M : Type*} (E : M → M → Prop)

/-- A prefix tracker computes the scalar fold of an internally finite list of
coordinate units. It returns the listed coefficient, or zero for an absent tag. -/
theorem tracker_computes_coordinateFold (model : Models E ZF)
    {w n k domain scalars scalarSquare add mul zero one alphabet scalarEval
      units tags coefficients word code target targetCoefficient : M}
    (hOmega : Realize E ![w] (omega 0)) (hn : E n w) (succK : SuccessorSpec E k n)
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2))
    (scalarEvalSpec : ∀ state letter result, StepValue E scalarEval state letter result ↔
      E state scalars ∧ E letter alphabet ∧ ∃ scalar vector coefficient scaled,
        OrderedPairSpec E letter scalar vector ∧ EdgeSpec E vector target coefficient ∧
        StepValue E mul scalar coefficient scaled ∧ StepValue E add state scaled result)
    (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (codePair : OrderedPairSpec E code n word)
    (tagInj : Realize E ![tags, n, domain] (injection 0 1 2))
    (coefMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2))
    (targetIn : E target domain)
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit →
      ∀ y, EdgeSpec E unit target y ↔ E target domain ∧
        ((target = coordinate ∧ y = one) ∨ (target ≠ coordinate ∧ y = zero)))
    (wordTerms : ∀ i, E i n → ∃ coefficient coordinate unit letter,
      EdgeSpec E coefficients i coefficient ∧ EdgeSpec E tags i coordinate ∧
      EdgeSpec E units coordinate unit ∧ EdgeSpec E word i letter ∧
      OrderedPairSpec E letter coefficient unit)
    (targetCase : (∃ i, E i n ∧ EdgeSpec E tags i target ∧ EdgeSpec E coefficients i targetCoefficient) ∨
      (¬ HasTag E tags target n ∧ targetCoefficient = zero)) :
    WordFold E w alphabet scalarEval scalars zero code targetCoefficient := by
  classical
  obtain ⟨tracker, trackerMap, trackerSpec⟩ := exists_prefixTracker E model hOmega hn succK tagInj coefMap
    field.scalarLaws.addGroup.1
  have wordSpec := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap
  have coef := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coefMap
  have tm := (realize_mapsTo E ![tracker, k, scalars] 0 1 2).mp trackerMap
  have ordN := ordinal_of_mem E model (omega_is_ordinal E model hOmega) hn
  have nextInK (i next : M) (hi : E i n) (succ : SuccessorSpec E next i) : E next k := by
    have ordI := ordinal_of_mem E model ordN hi
    have ordNext := ordinal_successor E model ordI succ
    have sub (x : M) (hx : E x next) : E x n := by
      rcases (succ x).mp hx with h | eq
      · exact ordinal_transitive E ordN hi h
      · exact eq.symm ▸ hi
    rcases ordinal_eq_or_mem_of_subset E model ordNext ordN sub with eq | lt
    · exact (succK next).mpr (.inr eq)
    · exact (succK next).mpr (.inl lt)
  have run : RunOn E scalarEval scalars zero n word k tracker := by
    refine ⟨succK, trackerMap, ?_, ?_⟩
    · intro empty emptySpec
      have emptyIn : E empty k := by
        obtain ⟨z, zw, hz⟩ := ((realize_omega E ![w] 0).mp hOmega).1.1
        have eq : empty = z := model_extensionality E model
          (fun x => ⟨fun h => (emptySpec x h).elim, fun h => (hz x h).elim⟩)
        have emptyW : E empty w := eq.symm ▸ zw
        have emptyOrd := ordinal_of_mem E model (omega_is_ordinal E model hOmega) emptyW
        have sub : ∀ x, E x empty → E x n := fun x hx => (emptySpec x hx).elim
        rcases ordinal_eq_or_mem_of_subset E model emptyOrd ordN sub with same | before
        · exact (succK empty).mpr (.inr same)
        · exact (succK empty).mpr (.inl before)
      have noTag : ¬ HasTag E tags target empty := by
        rintro ⟨i, hi, _⟩
        exact emptySpec i hi
      exact (trackerSpec empty zero).mpr ⟨emptyIn, .inr ⟨noTag, rfl⟩⟩
    · intro i next old letter new hi succ oldEdge letterEdge newEdge
      have nextIn := nextInK i next hi succ
      have iIn : E i k := (succK i).mpr (.inl hi)
      obtain ⟨coefficient, coordinate, unit, termLetter, coefEdge, tagEdge, unitEdge, termEdge, letterPair⟩ := wordTerms i hi
      obtain ⟨_, _, wordUnique⟩ := ((realize_functionOn E ![word, n] 0 1).mp wordSpec.1).2 i hi
      have letterEq := (wordUnique termLetter termEdge).trans (wordUnique letter letterEdge).symm
      subst termLetter
      have coefIn := coef.2 i coefficient hi coefEdge
      have letterIn := wordSpec.2 i letter hi letterEdge
      have oldIn := tm.2 i old iIn oldEdge
      have newIn := tm.2 next new nextIn newEdge
      by_cases eq : coordinate = target
      · subst coordinate
        have changes := tracker_hit E model hOmega hn succK tagInj trackerSpec hi nextIn succ tagEdge coefEdge
        obtain ⟨_, _, oldUnique⟩ := ((realize_functionOn E ![tracker, k] 0 1).mp tm.1).2 i iIn
        obtain ⟨_, _, newUnique⟩ := ((realize_functionOn E ![tracker, k] 0 1).mp tm.1).2 next nextIn
        have oldEq := (oldUnique old oldEdge).trans (oldUnique zero changes.1).symm
        have newEq := (newUnique new newEdge).trans (newUnique coefficient changes.2).symm
        subst old
        subst new
        have unitAt : EdgeSpec E unit target one := (unitValues target unit unitEdge one).mpr
          ⟨targetIn, .inl ⟨rfl,rfl⟩⟩
        obtain ⟨scaled, ⟨scaledIn, scale⟩, _⟩ :=
          existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap coefIn field.scalarLaws.oneIn
        have scaleEq := field.mulComm coefficient one scaled coefficient coefIn field.scalarLaws.oneIn scale
          (field.scalarLaws.mulUnit coefficient coefIn)
        subst scaled
        exact (scalarEvalSpec zero letter coefficient).mpr ⟨field.scalarLaws.addGroup.1, letterIn,
          coefficient, unit, one, coefficient, letterPair, unitAt,
          scale, (field.scalarLaws.addGroup.2.2.2.2.1 coefficient coefIn).1⟩
      · have prefixSub : ∀ j, E j i → E j n := fun j hj => ordinal_transitive E ordN hi hj
        have same := tracker_miss E tagInj coefMap trackerSpec prefixSub hi succ tagEdge eq oldEdge newEdge
        subst new
        have targetNe : target ≠ coordinate := fun h => eq h.symm
        have unitAt : EdgeSpec E unit target zero := (unitValues coordinate unit unitEdge zero).mpr
          ⟨targetIn, .inr ⟨targetNe,rfl⟩⟩
        exact (scalarEvalSpec old letter old).mpr ⟨oldIn, letterIn, coefficient, unit, zero, zero,
          letterPair, unitAt, field.scalarLaws.zeroAbsorbs coefficient coefIn,
          (field.scalarLaws.addGroup.2.2.2.2.1 old oldIn).2⟩
  have finalEdge : EdgeSpec E tracker n targetCoefficient :=
    (trackerSpec n targetCoefficient).mpr ⟨(succK n).mpr (.inr rfl), targetCase⟩
  exact ⟨n, word, tracker, ⟨n, word, k, hn, codePair, wordMap, run⟩, codePair, finalEdge⟩

end OAI.PartitionConsistency.InternalCoordinateTrackerFold

end

/- InternalCoordinateIndependence · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Linear independence of internal coordinate units

The proof evaluates each finite zero combination at one of its coordinates.
The prefix tracker identifies that coordinate's coefficient, so it must be
zero. No external enumeration of an internally finite word is used.
-/

namespace OAI.PartitionConsistency.InternalCoordinateIndependence

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis InternalFields InternalFunctionVectorSpace
open InternalPointwiseLaws InternalScalarActionLaws InternalCoordinateEvaluation
open InternalCoordinateTags InternalCoordinateTrackerFold

variable {M : Type*} (E : M → M → Prop)

/-- The internal image of the coordinate-unit injection is linearly
independent in the finite-list sense used by `BasisSpec`. -/
theorem coordinate_units_independent (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorAdd action actionProduct
      alphabet vectorProduct vectorEval zeroVector units unitImage code coefficients : M}
    (hOmega : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (functions : ∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (zeroIn : E zeroVector vectors)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit →
      ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (imageSpec : ∀ unit, E unit unitImage ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit)
    (combination : Combination E w scalars unitImage alphabet code coefficients)
    (zeroFold : WordFold E w alphabet vectorEval vectors zeroVector code zeroVector) :
    ∀ i c, EdgeSpec E coefficients i c → c = zero := by
  intro targetIndex targetCoefficient coefficientEdge
  obtain ⟨n, vectorList, word, hn, coefMap, vectorInj, wordMap, codePair, terms⟩ := combination
  have cm := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coefMap
  have targetIndexIn := InternalWordInduction.edge_mem_domain E cm.1 coefficientEdge
  obtain ⟨image, canonicalImage, getTags⟩ := exists_coordinateTags E model (n := n) (vectorList := vectorList) unitInj
  have imageEq : image = unitImage := model_extensionality E model fun x => (canonicalImage x).trans (imageSpec x).symm
  have vectorInj' : Realize E ![vectorList, n, image] (injection 0 1 2) := imageEq.symm ▸ vectorInj
  obtain ⟨tags, tagInj, tagValues⟩ := getTags vectorInj'
  have tagMap := ((realize_injection E ![tags, n, domain] 0 1 2).mp tagInj).1
  have tm := (realize_mapsTo E ![tags, n, domain] 0 1 2).mp tagMap
  obtain ⟨target, targetTag, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tm.1).2 targetIndex targetIndexIn
  have targetIn := tm.2 targetIndex target targetIndexIn targetTag
  have list := (realize_injection E ![vectorList, n, unitImage] 0 1 2).mp vectorInj
  have lm := (realize_mapsTo E ![vectorList, n, unitImage] 0 1 2).mp list.1
  have wordTerms (i : M) (hi : E i n) : ∃ coefficient coordinate unit letter,
      EdgeSpec E coefficients i coefficient ∧ EdgeSpec E tags i coordinate ∧
      EdgeSpec E units coordinate unit ∧ EdgeSpec E word i letter ∧
      OrderedPairSpec E letter coefficient unit := by
    obtain ⟨coefficient, vector, letter, coefEdge, vectorEdge, wordEdge, letterPair⟩ := terms i hi
    obtain ⟨coordinate, tagEdge, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tm.1).2 i hi
    obtain ⟨_, unit, vectorEdge', unitEdge⟩ := (tagValues i coordinate).mp tagEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![vectorList, n] 0 1).mp lm.1).2 i hi
    have eq := (unique vector vectorEdge).trans (unique unit vectorEdge').symm
    subst vector
    exact ⟨coefficient, coordinate, unit, letter, coefEdge, tagEdge, unitEdge, wordEdge, letterPair⟩
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  obtain ⟨evaluation, _, evaluationValues⟩ := exists_coordinateEvaluation E model targetIn functions
  obtain ⟨scalarProduct, scalarEval, scalarProductCart, scalarEvalMap, scalarValues⟩ :=
    exists_scalarCombinationStep E model targetIn functions scalarCart field.scalarLaws.addGroup.2.2.1
      field.scalarLaws.mulMap setup.1
  obtain ⟨k, hk, succK⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 n hn
  have scalarFold := tracker_computes_coordinateFold E model hOmega hn succK field scalarCart scalarValues
    wordMap codePair tagInj coefMap targetIn (fun coord unit edge => unitValues coord unit edge target)
    wordTerms (.inl ⟨_, targetIndexIn, targetTag, coefficientEdge⟩)
  have coordinateValue := coordinate_wordFold_simulation E model hOmega targetIn functions scalarCart
    field.scalarLaws.addGroup.2.2.1 field.scalarLaws.mulMap actionCart actionMap addSpec actionSpec setup
    scalarProductCart scalarEvalMap scalarValues evaluationValues zeroIn zeroValues zeroFold scalarFold
  exact ((zeroValues target targetCoefficient).mp coordinateValue).2

end OAI.PartitionConsistency.InternalCoordinateIndependence

end

/- InternalIndependentSubsets · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Restricting internal linearly independent families

Finite combinations over a subset are also combinations over the containing
set. This lets coordinate-unit independence pass to each character slice.
-/

namespace OAI.PartitionConsistency.InternalIndependentSubsets

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis

variable {M : Type*} (E : M → M → Prop)

/-- A finite combination over a subset is a finite combination over the
larger set, with the same code and coefficient graph. -/
theorem combination_mono {w scalars small large alphabet code coefficients : M}
    (sub : ∀ x, E x small → E x large)
    (h : Combination E w scalars small alphabet code coefficients) :
    Combination E w scalars large alphabet code coefficients := by
  obtain ⟨length, vectors, word, hn, coef, inj, wordMap, pair, terms⟩ := h
  have old := (realize_injection E ![vectors, length, small] 0 1 2).mp inj
  have oldMap := (realize_mapsTo E ![vectors, length, small] 0 1 2).mp old.1
  have newMap : Realize E ![vectors, length, large] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![vectors, length, large] 0 1 2).mpr
      ⟨oldMap.1, fun x y hx edge => sub y (oldMap.2 x y hx edge)⟩
  have newInj : Realize E ![vectors, length, large] (injection 0 1 2) :=
    (realize_injection E ![vectors, length, large] 0 1 2).mpr ⟨newMap, old.2⟩
  exact ⟨length, vectors, word, hn, coef, newInj, wordMap, pair, terms⟩

def Independent (w scalars vectors set scalarZero vectorZero alphabet eval : M) : Prop :=
  (∀ x, E x set → E x vectors) ∧
  ∀ code coefficients, Combination E w scalars set alphabet code coefficients →
    WordFold E w alphabet eval vectors vectorZero code vectorZero →
      ∀ i c, EdgeSpec E coefficients i c → c = scalarZero

/-- Every internal subset of an independent set is independent. -/
theorem independent_subset {w scalars vectors small large scalarZero vectorZero alphabet eval : M}
    (independent : Independent E w scalars vectors large scalarZero vectorZero alphabet eval)
    (sub : ∀ x, E x small → E x large) : Independent E w scalars vectors small scalarZero vectorZero alphabet eval := by
  refine ⟨fun x hx => independent.1 x (sub x hx), ?_⟩
  intro code coefficients h fold i c edge
  exact independent.2 code coefficients (combination_mono E sub h) fold i c edge

end OAI.PartitionConsistency.InternalIndependentSubsets

end

/- InternalCompressedWitnessSpan · Frederico Cançado, CC BY 4.0. -/
section

/-! Compressed-character witnesses lie in the selected coordinate span. -/

namespace OAI.PartitionConsistency.InternalCompressedWitnessSpan

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalCoefficientGraphInjective InternalFiniteCoefficientRealization
open InternalCompressedWitnessUnique InternalLinearSpan InternalIndependentSubsets

variable {M : Type*} (E : M → M → Prop)

/-- A compressed-character witness lies in the finite linear span of its
selected basis subset. The subset itself need not be finite for this lemma. -/
theorem compressedWitness_spanned (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap d character vector graph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSub : ∀ v, E v basis → E v vectors)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (witness : CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph) :
    Spanned E w scalars vectors d zero alphabet eval vector := by
  have graphSpec := ((coeffSpec vector graph).mp witness.2.2.1).2
  have graphIn := ((realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap).2
    vector graph witness.1 witness.2.2.1
  obtain ⟨graphMap, support, finite, supportSpec⟩ := (finiteSpec graph).mp graphIn
  have supportSub (b : M) (hb : E b support) : E b d := by
    obtain ⟨bIn, a, edge, nonzero⟩ := (supportSpec b).mp hb
    exact witness.2.2.2.1 b a bIn edge nonzero
  obtain ⟨other, otherSpec, code, coefficients, combination, fold⟩ :=
    finiteCoefficientGraph_has_vector_supported E model omegaSpec space setup basisSub graphMap finite supportSpec
  have same := vectorCoefficientGraph_same_implies_equal E model omegaSpec field space setup basisSub graphSpec otherSpec
  exact ⟨code, coefficients, combination_mono E supportSub combination, same.symm ▸ fold⟩



end OAI.PartitionConsistency.InternalCompressedWitnessSpan

end

/- InternalBasisSpanSupport · Frederico Cançado, CC BY 4.0. -/
section

/-! Support and span relative to an internal basis. -/

namespace OAI.PartitionConsistency.InternalBasisSpanSupport

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalBasisCoordinateUniqueness InternalBasisCoefficientGraph
open InternalCoefficientGraphInjective InternalFiniteCoefficientRealization InternalLinearSpan InternalIndependentSubsets InternalCombinationCodeUnique

variable {M : Type*} (E : M → M → Prop)

/-- A basis coefficient graph supported in a selected subset represents a
vector in the span of that subset. -/
theorem basisSupported_spanned (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval d vector graph support : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSub : ∀ v, E v basis → E v vectors)
    (graphSpec : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (graphMap : Realize E ![graph, basis, scalars] (mapsTo 0 1 2))
    (finiteSupport : Realize E ![support] finiteFormula)
    (supportSpec : SupportSpec E basis scalarZero graph support)
    (supportSub : ∀ b, E b support → E b d) : Spanned E w scalars vectors d zero alphabet eval vector := by
  obtain ⟨other, otherSpec, code, coefficients, combination, fold⟩ :=
    finiteCoefficientGraph_has_vector_supported E model omegaSpec space setup basisSub graphMap finiteSupport supportSpec
  have same := vectorCoefficientGraph_same_implies_equal E model omegaSpec field space setup basisSub graphSpec otherSpec
  exact ⟨code, coefficients, combination_mono E supportSub combination, same.symm ▸ fold⟩

/-- A vector in the span of a basis subset has no nonzero coefficient
outside that subset. -/
theorem spanned_independent_supported (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval d vector graph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors basis scalarZero zero alphabet eval)
    (selectedSub : ∀ v, E v d → E v basis)
    (graphSpec : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (spanned : Spanned E w scalars vectors d zero alphabet eval vector) :
    ∀ b a, E b basis → EdgeSpec E graph b a → a ≠ scalarZero → E b d := by
  obtain ⟨code, coefficients, combination, fold⟩ := spanned
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩ := combination
  have tagsInfo := (realize_injection E ![tags, n, d] 0 1 2).mp tagsInj
  have tagsMap := (realize_mapsTo E ![tags, n, d] 0 1 2).mp tagsInfo.1
  have tagsBasis : Realize E ![tags, n, basis] (injection 0 1 2) :=
    (realize_injection E ![tags, n, basis] 0 1 2).mpr
      ⟨(realize_mapsTo E ![tags, n, basis] 0 1 2).mpr
        ⟨tagsMap.1, fun i v hi edge => selectedSub v (tagsMap.2 i v hi edge)⟩, tagsInfo.2⟩
  obtain ⟨assigned, _, _, assignment⟩ :=
    exists_coefficientAssignment E model omegaSpec hn field.scalarLaws.addGroup.1 tagsBasis coeffMap
  have assignedSpec : CombinationGraph E w scalars basis scalarZero alphabet code assigned :=
    ⟨coefficients, n, tags, word, hn, coeffMap, tagsBasis, wordMap, pair, terms, assignment⟩
  obtain ⟨otherCode, otherSpec, otherFold⟩ := graphSpec
  have same := basisCombinationGraph_unique_of_independent E model omegaSpec field space setup independent.1 independent.2 otherSpec assignedSpec otherFold fold
  subst assigned
  intro b a _ edge nonzero
  rcases ((assignment.2 b a).mp edge).2 with ⟨i, tag, _⟩ | ⟨_, zeroEq⟩
  · exact tagsMap.2 i b (edge_mem_domain E tagsMap.1 tag) tag
  · exact (nonzero zeroEq).elim

/-- A vector in the span of a basis subset has no nonzero coefficient
outside that subset. -/
theorem spanned_basis_supported (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval d vector graph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (selectedSub : ∀ v, E v d → E v basis)
    (graphSpec : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (spanned : Spanned E w scalars vectors d zero alphabet eval vector) :
    ∀ b a, E b basis → EdgeSpec E graph b a → a ≠ scalarZero → E b d :=
  spanned_independent_supported E model omegaSpec field space setup ⟨basisSpec.1, basisSpec.2.2⟩ selectedSub graphSpec spanned





end OAI.PartitionConsistency.InternalBasisSpanSupport

end

/- InternalCombinationSupportedSpan · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite combinations are spanned by their nonzero tagged generators. -/

namespace OAI.PartitionConsistency.InternalCombinationSupportedSpan

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalLinearSpan
open InternalFields InternalBasisSpanSupport InternalBasisCoordinates InternalBasisCoefficientGraph InternalCombinationCodeUnique
open InternalIndexedCombination InternalCombinationMaskSplit InternalBasisCoordinateScaling InternalWordCodes InternalZeroWordFold
open InternalAlignedCombinationAddition InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

/-- If every tag carrying a nonzero coefficient belongs to a selected set,
the finite combination value belongs to the selected set's span. -/
theorem combination_nonzeroTags_spanned (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating selected alphabet evalProduct eval n tags word code coefficients result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (hn : E n w) (coeffMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2))
    (tagsInj : Realize E ![tags, n, generating] (injection 0 1 2))
    (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E code n word)
    (terms : ∀ i, E i n → ∃ a v letter, EdgeSpec E coefficients i a ∧
      EdgeSpec E tags i v ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter a v)
    (fold : WordFold E w alphabet eval vectors zero code result)
    (selectedTags : ∀ i v a, EdgeSpec E tags i v → EdgeSpec E coefficients i a → a ≠ scalarZero → E v selected) :
    Spanned E w scalars vectors selected zero alphabet eval result := by
  obtain ⟨graph, graphMap, ⟨support, supportFinite, supportSpec⟩, assignment⟩ :=
    exists_coefficientAssignment E model omegaSpec hn field.scalarLaws.addGroup.1 tagsInj coeffMap
  have graphSpec : CombinationGraph E w scalars generating scalarZero alphabet code graph :=
    ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩
  have vectorGraph : VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval result graph :=
    ⟨code, graphSpec, fold⟩
  apply basisSupported_spanned E model omegaSpec field space setup generatingSub vectorGraph graphMap supportFinite supportSpec
  intro v hv
  obtain ⟨_, a, edge, ne⟩ := (supportSpec v).mp hv
  rcases ((assignment.2 v a).mp edge).2 with ⟨i, tag, coeff⟩ | ⟨_, eq⟩
  · exact selectedTags i v a tag coeff ne
  · exact (ne eq).elim

def taggedIn : Formula 3 := .ex ((edge 0 2 3).conj (Formula.mem 3 1))

private theorem realize_taggedIn (tags selected i : M) :
    Realize E (Fin.snoc ![tags, selected] i) taggedIn ↔ ∃ v, EdgeSpec E tags i v ∧ E v selected := by
  simp [taggedIn, Realize, realize_edge]

/-- The indices whose tags lie in a selected family form an internal set. -/
theorem exists_taggedIndexSet (model : Models E ZF) {n tags selected : M} :
    ∃ indices, ∀ i, E i indices ↔ E i n ∧ ∃ v, EdgeSpec E tags i v ∧ E v selected := by
  obtain ⟨indices, spec⟩ := (realize_separation E taggedIn).mp
    (model _ (IsZFAxiom.separation taggedIn)) ![tags, selected] n
  exact ⟨indices, fun i => (spec i).trans (and_congr_right fun _ => realize_taggedIn E tags selected i)⟩

/-- Given an explicitly tagged finite combination, split it into a value in
the span of a selected family and a value in the span of its complement. -/
theorem combinationFold_split_taggedFamily (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating selected alphabet evalProduct eval n tags word code coefficients result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (hn : E n w) (coeffMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2))
    (tagsInj : Realize E ![tags, n, generating] (injection 0 1 2))
    (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E code n word)
    (wordEdges : ∀ i letter, EdgeSpec E word i letter ↔ E i n ∧
      ∃ a v, EdgeSpec E coefficients i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v)
    (fold : WordFold E w alphabet eval vectors zero code result) :
    ∃ outside left right leftCode rightCode leftValue rightValue,
      (∀ v, E v outside ↔ E v generating ∧ ¬ E v selected) ∧
      Combination E w scalars generating alphabet leftCode left ∧
      Combination E w scalars generating alphabet rightCode right ∧
      WordFold E w alphabet eval vectors zero leftCode leftValue ∧
      WordFold E w alphabet eval vectors zero rightCode rightValue ∧
      Spanned E w scalars vectors selected zero alphabet eval leftValue ∧
      Spanned E w scalars vectors outside zero alphabet eval rightValue ∧
      StepValue E add leftValue rightValue result ∧
      (∃ leftWord, Realize E ![leftWord, n, alphabet] (mapsTo 0 1 2) ∧
        OrderedPairSpec E leftCode n leftWord ∧ ∀ i, E i n → ∃ a v letter,
          EdgeSpec E left i a ∧ EdgeSpec E tags i v ∧ EdgeSpec E leftWord i letter ∧
            OrderedPairSpec E letter a v) ∧
      (∀ i v a, EdgeSpec E tags i v → EdgeSpec E left i a → a ≠ scalarZero → E v selected) ∧
      (∀ i v a, EdgeSpec E tags i v → EdgeSpec E coefficients i a → E v selected → EdgeSpec E left i a) := by
  classical
  obtain ⟨indices, indexSpec⟩ := exists_taggedIndexSet E model (n := n) (tags := tags) (selected := selected)
  let p : Formula 2 := (Formula.mem 1 0).neg
  obtain ⟨outside, outsideRaw⟩ := (realize_separation E p).mp (model _ (IsZFAxiom.separation p)) ![selected] generating
  have outsideSpec (v : M) : E v outside ↔ E v generating ∧ ¬ E v selected := outsideRaw v
  obtain ⟨_, left, right, _, leftMap, rightMap, leftEdges, rightEdges, pointwise⟩ :=
    exists_complementaryCoefficientMasks E model field coeffMap (selected := indices)
  obtain ⟨leftCode, leftWord, leftComb, leftPair, leftWordMap, leftWordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 generatingSub tagsInj leftMap
  obtain ⟨rightCode, rightWord, rightComb, rightPair, rightWordMap, rightWordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 generatingSub tagsInj rightMap
  have codeSpec (c f : M) (wm : Realize E ![f, n, alphabet] (mapsTo 0 1 2))
      (pairSpec : OrderedPairSpec E c n f) : Realize E ![w, alphabet, c] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, c] 0 1 2).mpr ⟨n, hn, f, wm, pairSpec⟩
  obtain ⟨leftValue, ⟨_, leftFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 (codeSpec leftCode leftWord leftWordMap leftPair)
  obtain ⟨rightValue, ⟨_, rightFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 (codeSpec rightCode rightWord rightWordMap rightPair)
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
    leftWordMap rightWordMap wordMap leftPair rightPair pair leftWordEdges rightWordEdges wordEdges pointwise lf rf fold
  have termsFor (coeff word' : M) (wm : Realize E ![word', n, alphabet] (mapsTo 0 1 2))
      (we : ∀ i letter, EdgeSpec E word' i letter ↔ E i n ∧ ∃ a v,
        EdgeSpec E coeff i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v) :
      ∀ i, E i n → ∃ a v letter, EdgeSpec E coeff i a ∧ EdgeSpec E tags i v ∧
        EdgeSpec E word' i letter ∧ OrderedPairSpec E letter a v := by
    intro i hi
    obtain ⟨letter, edge, _⟩ := ((realize_functionOn E ![word', n] 0 1).mp
      ((realize_mapsTo E ![word', n, alphabet] 0 1 2).mp wm).1).2 i hi
    obtain ⟨_, a, v, ca, tv, lp⟩ := (we i letter).mp edge
    exact ⟨a, v, letter, ca, tv, edge, lp⟩
  have leftNonzero (i v a : M) (tag : EdgeSpec E tags i v) (coeff : EdgeSpec E left i a)
      (ne : a ≠ scalarZero) : E v selected := by
    rcases ((leftEdges i a).mp coeff).2 with ⟨hi, _⟩ | ⟨_, azero⟩
    · obtain ⟨_, u, tu, hu⟩ := (indexSpec i).mp hi
      have iIn := edge_mem_domain E tagInfo.1 tag
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagInfo.1).2 i iIn
      have eq := (unique u tu).trans (unique v tag).symm
      exact eq ▸ hu
    · exact (ne azero).elim
  have lspan : Spanned E w scalars vectors selected zero alphabet eval leftValue := by
    exact combination_nonzeroTags_spanned E model omegaSpec field space setup generatingSub hn leftMap tagsInj
      leftWordMap leftPair (termsFor left leftWord leftWordMap leftWordEdges) lf leftNonzero
  have rspan : Spanned E w scalars vectors outside zero alphabet eval rightValue := by
    apply combination_nonzeroTags_spanned E model omegaSpec field space setup generatingSub hn rightMap tagsInj
      rightWordMap rightPair (termsFor right rightWord rightWordMap rightWordEdges) rf
    intro i v a tag coeff ne
    rcases ((rightEdges i a).mp coeff).2 with ⟨hi, _⟩ | ⟨_, azero⟩
    · have iIn := edge_mem_domain E tagInfo.1 tag
      have notSelected : ¬ E v selected := fun hv => hi ((indexSpec i).mpr ⟨iIn, v, tag, hv⟩)
      exact (outsideSpec v).mpr ⟨tagInfo.2 i v iIn tag, notSelected⟩
    · exact (ne azero).elim
  refine ⟨outside, left, right, leftCode, rightCode, leftValue, rightValue, outsideSpec,
    leftComb, rightComb, lf, rf, lspan, rspan, sum, ⟨leftWord, leftWordMap, leftPair,
      termsFor left leftWord leftWordMap leftWordEdges⟩, leftNonzero, ?_⟩
  intro i v a tag coeff selectedIn
  have iIn := edge_mem_domain E tagInfo.1 tag
  exact (leftEdges i a).mpr ⟨iIn, .inl ⟨(indexSpec i).mpr ⟨iIn, v, tag, selectedIn⟩, coeff⟩⟩






end OAI.PartitionConsistency.InternalCombinationSupportedSpan

end

/- InternalIndependentSpanCoordinates · Frederico Cançado, CC BY 4.0. -/
section

/-! Coefficient graphs on the span of an independent internal set. -/

namespace OAI.PartitionConsistency.InternalIndependentSpanCoordinates

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalLinearBasis InternalFunctionVectorSpace InternalFunctionSpaces
open InternalCombinationCodeUnique InternalBasisCoordinateUniqueness InternalBasisCoordinates
open InternalLinearSpan InternalIndependentSubsets

variable {M : Type*} (E : M → M → Prop)

/-- Every vector in the span of an independent set has a unique
finite-support coefficient graph. -/
theorem existsUnique_spanCoefficientGraph (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval point : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (spanned : Spanned E w scalars vectors generating zero alphabet eval point) :
    ∃! graph, VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval point graph ∧
      Realize E ![graph, generating, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E generating scalarZero graph support := by
  obtain ⟨code, coefficients, combination, fold⟩ := spanned
  obtain ⟨graph, ⟨graphSpec, maps, finite⟩, _⟩ :=
    existsUnique_combinationGraph E model omegaSpec field.scalarLaws.addGroup.1 combination
  refine ⟨graph, ⟨⟨code, graphSpec, fold⟩, maps, finite⟩, ?_⟩
  rintro other ⟨⟨otherCode, otherGraph, otherFold⟩, _, _⟩
  exact basisCombinationGraph_unique_of_independent E model omegaSpec field space setup independent.1 independent.2
    otherGraph graphSpec otherFold fold

/-- Replacement gives one internal function assigning coefficient graphs
to all vectors in a supplied span. -/
theorem exists_spanCoefficientMap (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval span : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (spanSpec : ∀ x, E x span ↔ E x vectors ∧ Spanned E w scalars vectors generating zero alphabet eval x) :
    ∃ coefficientMap, Realize E ![coefficientMap, span] (functionOn 0 1) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector span ∧
        VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph →
        Realize E ![graph, generating, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E generating scalarZero graph support) := by
  let params : Fin 8 → M := ![w, scalars, vectors, generating, scalarZero, zero, alphabet, eval]
  have env (vector graph : M) : Fin.snoc (Fin.snoc params vector) graph =
      ![w, scalars, vectors, generating, scalarZero, zero, alphabet, eval, vector, graph] := by
    funext i; fin_cases i <;> rfl
  have total (vector : M) (hv : E vector span) : ∃! graph,
      Realize E (Fin.snoc (Fin.snoc params vector) graph) vectorCoefficientGraph := by
    obtain ⟨graph, ⟨spec, _, _⟩, _⟩ :=
      existsUnique_spanCoefficientGraph E model omegaSpec field space setup independent ((spanSpec vector).mp hv).2
    refine ⟨graph, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc params vector) graph) vectorCoefficientGraph
      rw [env]
      exact (realize_vectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph).mpr spec
    · intro other h
      rw [env] at h
      obtain ⟨code, graphOther, foldOther⟩ :=
        (realize_vectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector other).mp h
      obtain ⟨code', graph', fold'⟩ := spec
      exact basisCombinationGraph_unique_of_independent E model omegaSpec field space setup independent.1 independent.2
        graphOther graph' foldOther fold'
  obtain ⟨coefficientMap, on, edges⟩ := exists_functionGraph E model vectorCoefficientGraph params span total
  have spec (vector graph : M) : EdgeSpec E coefficientMap vector graph ↔ E vector span ∧
      VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph := by
    have edge := edges vector graph
    rw [env] at edge
    exact (realize_edge E ![coefficientMap, vector, graph] 0 1 2).symm.trans
      (edge.trans (and_congr_right fun _ => realize_vectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph))
  refine ⟨coefficientMap, on, spec, ?_⟩
  intro vector graph edge
  have ⟨hv, ⟨code, graphSpec, fold⟩⟩ := (spec vector graph).mp edge
  obtain ⟨canonical, ⟨⟨code', graphSpec', fold'⟩, maps, finite⟩, _⟩ :=
    existsUnique_spanCoefficientGraph E model omegaSpec field space setup independent ((spanSpec vector).mp hv).2
  have same := basisCombinationGraph_unique_of_independent E model omegaSpec field space setup independent.1 independent.2
    graphSpec graphSpec' fold fold'
  exact same.symm ▸ ⟨maps, finite⟩




end OAI.PartitionConsistency.InternalIndependentSpanCoordinates

end

/- InternalIndependentCoefficientLaws · Frederico Cançado, CC BY 4.0. -/
section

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





end OAI.PartitionConsistency.InternalIndependentCoefficientLaws

end

/- InternalGeneratorCombination · Frederico Cançado, CC BY 4.0. -/
section

/-! The one-term representation of a generating vector. -/

namespace OAI.PartitionConsistency.InternalGeneratorCombination

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordFoldLaws InternalZeroWordFold
open InternalGroupTable InternalFunctionVectorSpace InternalLinearBasis InternalIndexedCombination
open InternalBasisCoefficientGraph InternalBasisCoordinates InternalFunctionSpaces InternalLinearSpan

variable {M : Type*} (E : M → M → Prop)

/-- Every generator has a one-term expansion and a one-hot coefficient
graph, without choosing from the generating set. -/
theorem generator_has_oneHotCoefficients (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval generator : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors) (generatorIn : E generator generating) :
    ∃ graph, VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval generator graph ∧
      Realize E ![graph, generating, scalars] (mapsTo 0 1 2) ∧
      (∀ x a, EdgeSpec E graph x a ↔ E x generating ∧
        ((x = generator ∧ a = one) ∨ (x ≠ generator ∧ a = scalarZero))) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E generating scalarZero graph support := by
  classical
  obtain ⟨empty, emptyIn, emptySpec⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.1
  obtain ⟨n, hn, succ⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 empty emptyIn
  have singleton (i : M) (hi : E i n) : i = empty := ((succ i).mp hi).resolve_left (emptySpec i)
  let constant : Formula 3 := Formula.equal 2 0
  have constantGraph (v target : M) (hv : E v target) :
      ∃ graph, Realize E ![graph, n, target] (mapsTo 0 1 2) ∧
        ∀ i a, EdgeSpec E graph i a ↔ E i n ∧ a = v := by
    obtain ⟨graph, on, edges⟩ := exists_functionGraph E model constant ![v] n (by
      intro i _
      exact ⟨v, rfl, fun a h => h⟩)
    have spec (i a : M) : EdgeSpec E graph i a ↔ E i n ∧ a = v := by
      have meaning : Realize E (Fin.snoc (Fin.snoc ![v] i) a) constant ↔ a = v := by rfl
      exact (realize_edge E ![graph, i, a] 0 1 2).symm.trans
        ((edges i a).trans (and_congr_right fun _ => meaning))
    refine ⟨graph, (realize_mapsTo E ![graph, n, target] 0 1 2).mpr ⟨on, ?_⟩, spec⟩
    intro i a _ edge
    exact ((spec i a).mp edge).2.symm ▸ hv
  obtain ⟨coefficients, coeffMap, coeffValues⟩ := constantGraph one scalars field.scalarLaws.oneIn
  obtain ⟨tags, tagMap, tagValues⟩ := constantGraph generator generating generatorIn
  have tagInj : Realize E ![tags, n, generating] (injection 0 1 2) := by
    refine (realize_injection E ![tags, n, generating] 0 1 2).mpr ⟨tagMap, ?_⟩
    intro i j a hi hj _ _
    exact (singleton i hi).trans (singleton j hj).symm
  obtain ⟨code, word, combination, pair, wordMap, wordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 generatingSub tagInj coeffMap
  obtain ⟨before, beforeWord, letter, beforePair, beforeMap, letterIn, append⟩ :=
    decompose_successor_word E model succ pair wordMap
  have beforeCode : Realize E ![w, alphabet, before] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, before] 0 1 2).mpr ⟨empty, emptyIn, beforeWord, beforeMap, beforePair⟩
  have codeSpec : Realize E ![w, alphabet, code] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, code] 0 1 2).mpr ⟨n, hn, word, wordMap, pair⟩
  obtain ⟨beforeValue, ⟨_, beforeFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 beforeCode
  obtain ⟨result, ⟨resultIn, resultFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 codeSpec
  have beforeFold' : WordFold E w alphabet eval vectors zero before beforeValue :=
    (realize_wordFold E ![w, alphabet, eval, vectors, zero, before, beforeValue] 0 1 2 3 4 5 6).mp beforeFold
  have resultFold' : WordFold E w alphabet eval vectors zero code result :=
    (realize_wordFold E ![w, alphabet, eval, vectors, zero, code, result] 0 1 2 3 4 5 6).mp resultFold
  have beforeEq := wordFold_empty_value E emptySpec beforePair beforeFold'
  subst beforeValue
  have appendInfo := (realize_wordAppend E ![before, letter, code] 0 1 2).mp append
  obtain ⟨k, f, k', g, beforePair', succ', pair', _, appendEdges⟩ := appendInfo
  obtain ⟨ek, ef⟩ := orderedPair_injective E pair' pair
  subst k'
  subst g
  obtain ⟨ek', ef'⟩ := orderedPair_injective E beforePair' beforePair
  subst k
  subst f
  have letterEdge := (appendEdges empty letter).mpr (.inr ⟨rfl, rfl⟩)
  obtain ⟨_, a, v, ca, tv, letterPair⟩ := (wordEdges empty letter).mp letterEdge
  have ea := ((coeffValues empty a).mp ca).2
  have ev := ((tagValues empty v).mp tv).2
  subst a
  subst v
  have step := wordFold_append_value E model omegaSpec setup.2.1 setup.2.2.1 space.additiveGroup.1 append beforeFold' resultFold'
  obtain ⟨_, _, a, v, scaled, letterPair', scaledStep, sumStep⟩ := (setup.2.2.2 zero letter result).mp step
  obtain ⟨ea, ev⟩ := orderedPair_injective E letterPair' letterPair
  subst a
  subst v
  have scaledEq := space.actionUnit generator scaled (generatingSub generator generatorIn) scaledStep
  subst scaled
  have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart space.additiveGroup.2.2.1
    space.additiveGroup.1 (generatingSub generator generatorIn)
  have resultEq := (unique result ⟨resultIn, sumStep⟩).trans
    (unique generator ⟨generatingSub generator generatorIn, (space.additiveGroup.2.2.2.2.1 generator (generatingSub generator generatorIn)).1⟩).symm
  subst result
  obtain ⟨graph, graphMap, finite, assignment⟩ :=
    exists_coefficientAssignment E model omegaSpec hn field.scalarLaws.addGroup.1 tagInj coeffMap
  have graphSpec : InternalCombinationCodeUnique.CombinationGraph E w scalars generating scalarZero alphabet code graph :=
    ⟨coefficients, n, tags, word, hn, coeffMap, tagInj, wordMap, pair, by
      intro i hi
      obtain ⟨l, edge, _⟩ := ((realize_functionOn E ![word, n] 0 1).mp
        ((realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap).1).2 i hi
      obtain ⟨_, a, v, ca, tv, lp⟩ := (wordEdges i l).mp edge
      exact ⟨a, v, l, ca, tv, edge, lp⟩, assignment⟩
  have values (x a : M) : EdgeSpec E graph x a ↔ E x generating ∧
      ((x = generator ∧ a = one) ∨ (x ≠ generator ∧ a = scalarZero)) := by
    rw [assignment.2 x a]
    constructor
    · rintro ⟨hx, (⟨i, tag, coefficient⟩ | ⟨absent, eq⟩)⟩
      · exact ⟨hx, .inl ⟨((tagValues i x).mp tag).2, ((coeffValues i a).mp coefficient).2⟩⟩
      · refine ⟨hx, .inr ⟨?_, eq⟩⟩
        intro same
        subst x
        have emptyInN : E empty n := (succ empty).mpr (.inr rfl)
        exact absent ⟨empty, (tagValues empty generator).mpr ⟨emptyInN, rfl⟩⟩
    · rintro ⟨hx, (⟨eqX, eqA⟩ | ⟨ne, eqA⟩)⟩
      · subst x
        subst a
        have emptyInN : E empty n := (succ empty).mpr (.inr rfl)
        exact ⟨hx, .inl ⟨empty, (tagValues empty generator).mpr ⟨emptyInN, rfl⟩,
          (coeffValues empty one).mpr ⟨emptyInN, rfl⟩⟩⟩
      · exact ⟨hx, .inr ⟨fun ⟨i, tag⟩ => ne ((tagValues i x).mp tag).2, eqA⟩⟩
  exact ⟨graph, ⟨code, graphSpec, resultFold'⟩, graphMap, values, finite⟩



end OAI.PartitionConsistency.InternalGeneratorCombination

end

/- InternalIndependentPivotDisjoint · Frederico Cançado, CC BY 4.0. -/
section

/-! Independent generators have disjoint pivot lines and complementary spans. -/

namespace OAI.PartitionConsistency.InternalIndependentPivotDisjoint

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalLinearBasis InternalIndependentSubsets InternalLinearSpan
open InternalBasisCoordinates InternalIndependentSpanCoordinates InternalIndependentCoefficientLaws
open InternalGeneratorCombination InternalBasisSpanSupport InternalBasisNonzero InternalBasisCoefficientGraph

variable {M : Type*} (E : M → M → Prop)

/-- If an independent generator is outside a subset, no nonzero multiple
of it belongs to the span of that subset. -/
theorem independent_pivot_multiple_in_other_span (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval other pivot scalar vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (otherSub : ∀ v, E v other → E v generating)
    (pivotIn : E pivot generating) (pivotOutside : ¬ E pivot other)
    (scalarIn : E scalar scalars) (scale : StepValue E action scalar pivot vector)
    (otherSpan : Spanned E w scalars vectors other zero alphabet eval vector) :
    scalar = scalarZero ∧ vector = zero := by
  have fullSpan : Spanned E w scalars vectors generating zero alphabet eval vector := by
    obtain ⟨code, coefficients, combination, fold⟩ := otherSpan
    exact ⟨code, coefficients, combination_mono E otherSub combination, fold⟩
  obtain ⟨graph, ⟨graphSpec, graphMap, _⟩, _⟩ :=
    existsUnique_spanCoefficientGraph E model omegaSpec field space setup independent fullSpan
  obtain ⟨pivotGraph, pivotSpec, _, pivotValues, _⟩ :=
    generator_has_oneHotCoefficients E model omegaSpec field space setup independent.1 pivotIn
  have pivotOne : EdgeSpec E pivotGraph pivot one := (pivotValues pivot one).mpr ⟨pivotIn, .inl ⟨rfl, rfl⟩⟩
  have graphInfo := (realize_mapsTo E ![graph, generating, scalars] 0 1 2).mp graphMap
  obtain ⟨a, aEdge, _⟩ := ((realize_functionOn E ![graph, generating] 0 1).mp graphInfo.1).2 pivot pivotIn
  have aIn := graphInfo.2 pivot a pivotIn aEdge
  have outside := spanned_independent_supported E model omegaSpec field space setup independent otherSub graphSpec otherSpan
  have aZero : a = scalarZero := by
    classical
    by_contra ne
    exact pivotOutside (outside pivot a pivotIn aEdge ne)
  have mul := independentCoefficientGraph_scale E model omegaSpec field space setup independent.1 independent.2
    scalarIn pivotIn pivotSpec graphSpec scale pivotOne aEdge
  have aEq := field.mulComm scalar one a scalar scalarIn field.scalarLaws.oneIn mul
    (field.scalarLaws.mulUnit scalar scalarIn)
  have scalarZeroEq := aEq.symm.trans aZero
  exact ⟨scalarZeroEq, zeroScalar_action E model field space (independent.1 pivot pivotIn) (scalarZeroEq ▸ scale)⟩

/-- Every member of an internal independent family is nonzero. -/
theorem independent_generator_ne_zero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval pivot : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (pivotIn : E pivot generating) : pivot ≠ zero := by
  intro equal
  obtain ⟨graph, ⟨code, graphSpec, fold⟩, _, values, _⟩ :=
    generator_has_oneHotCoefficients E model omegaSpec field space setup independent.1 pivotIn
  have graphEdge := (values pivot one).mpr ⟨pivotIn, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩ := graphSpec
  have combination : Combination E w scalars generating alphabet code coefficients :=
    ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩
  rcases ((assignment.2 pivot one).mp graphEdge).2 with ⟨i, _, coefficient⟩ | ⟨_, impossible⟩
  · have zeroFold : WordFold E w alphabet eval vectors zero code zero := equal ▸ fold
    exact field.distinct (independent.2 code coefficients combination zeroFold i one coefficient).symm
  · exact field.distinct impossible.symm




end OAI.PartitionConsistency.InternalIndependentPivotDisjoint

end

/- InternalOrdinalPresentationUnique · Frederico Cançado, CC BY 4.0. -/
section

/-! Uniqueness of the graph as well as the ordinal in an order presentation. -/

namespace OAI.PartitionConsistency.InternalOrdinalPresentationUnique

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWellOrderCodes InternalPointedCollapse InternalPointwiseOperations InternalOrdinalBounds InternalOrdinalOrder

variable {M : Type*} (E : M → M → Prop)

/-- An internal well-order has a unique ordinal presentation graph. -/
theorem ordinalPresentation_graph_unique (model : Models E ZF)
    {domain rel a b f g : M}
    (p : OrdinalPresentation E domain rel a f) (q : OrdinalPresentation E domain rel b g) : f = g := by
  have ontoF := (realize_surjection E ![f, domain, a] 0 1 2).mp p.surjection
  have ontoG := (realize_surjection E ![g, domain, b] 0 1 2).mp q.surjection
  have collapse {o h : M} (pres : OrdinalPresentation E domain rel o h) (x u : M)
      (hx : E x domain) (hu : EdgeSpec E h x u) (z : M) :
      E z u ↔ ∃ y, E y domain ∧ EdgeSpec E rel y x ∧ EdgeSpec E h y z := by
    have onto := (realize_surjection E ![h, domain, o] 0 1 2).mp pres.surjection
    constructor
    · intro hzu
      have inO := ordinal_transitive E pres.ordinal
        (((realize_mapsTo E ![h, domain, o] 0 1 2).mp onto.1).2 x u hx hu) hzu
      obtain ⟨y, hy, hz⟩ := onto.2 z inO
      exact ⟨y, hy, (pres.order y x z u hy hx hz hu).mpr hzu, hz⟩
    · rintro ⟨y, hy, before, hz⟩
      exact (pres.order y x z u hy hx hz hu).mp before
  have agrees := collapses_agree E model ontoF.1 ontoG.1 (EdgeSpec E rel) (collapse p) (collapse q)
  have fOn := ((realize_mapsTo E ![f, domain, a] 0 1 2).mp ontoF.1).1
  have gOn := ((realize_mapsTo E ![g, domain, b] 0 1 2).mp ontoG.1).1
  have fValues := (realize_functionOn E ![f, domain] 0 1).mp fOn
  have gValues := (realize_functionOn E ![g, domain] 0 1).mp gOn
  apply graph_eq_of_edges E model fOn gOn
  intro x y
  constructor
  · intro xy
    obtain ⟨pair, pairIn, pairSpec⟩ := xy
    obtain ⟨x', hx', y', pairSpec'⟩ := fValues.1 pair pairIn
    obtain ⟨eqX, eqY⟩ := orderedPair_injective E pairSpec' pairSpec
    subst x'
    subst y'
    obtain ⟨z, xz, _⟩ := gValues.2 x hx'
    exact (agrees x y z hx' ⟨pair, pairIn, pairSpec⟩ xz).symm ▸ xz
  · intro xy
    obtain ⟨pair, pairIn, pairSpec⟩ := xy
    obtain ⟨x', hx', y', pairSpec'⟩ := gValues.1 pair pairIn
    obtain ⟨eqX, eqY⟩ := orderedPair_injective E pairSpec' pairSpec
    subst x'
    subst y'
    obtain ⟨z, xz, _⟩ := fValues.2 x hx'
    exact agrees x z y hx' xz ⟨pair, pairIn, pairSpec⟩ ▸ xz



end OAI.PartitionConsistency.InternalOrdinalPresentationUnique

end

/- InternalSortedFiniteSubsets · Frederico Cançado, CC BY 4.0. -/
section

/-! Canonical increasing word codes for finite subsets of a well-order. -/

namespace OAI.PartitionConsistency.InternalSortedFiniteSubsets

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteOrdinalTypes InternalWellOrderCodes InternalOrdinalPresentationUnique
open InternalWordCodes InternalPointwiseOperations InternalLeastCodes InternalEmbeddingOrdinals

variable {M : Type*} (E : M → M → Prop)

def SortedCode (w rel subset code : M) : Prop :=
  ∃ n forward inverse, E n w ∧ OrdinalPresentation E subset rel n forward ∧
    Realize E ![inverse, n, subset] (injection 0 1 2) ∧
    Realize E ![inverse, n, subset] (surjection 0 1 2) ∧
    (∀ i x, EdgeSpec E inverse i x ↔ E i n ∧ E x subset ∧ EdgeSpec E forward x i) ∧
    OrderedPairSpec E code n inverse

def sortedCode : Formula 4 :=
  .ex (.ex (.ex ((Formula.mem 4 0).conj ((ordinalPresentation 2 1 4 5).conj
    ((injection 6 4 2).conj ((surjection 6 4 2).conj
      ((Formula.all (Formula.all ((edge 6 7 8).iff ((Formula.mem 7 4).conj
        ((Formula.mem 8 2).conj (edge 5 8 7)))))).conj (orderedPair 3 4 6))))))))

theorem realize_sortedCode (w rel subset code : M) :
    Realize E (Fin.snoc (Fin.snoc ![w, rel] subset) code) sortedCode ↔ SortedCode E w rel subset code := by
  simp [sortedCode, SortedCode, Realize, realize_ordinalPresentation, realize_injection, realize_surjection,
    realize_edge, realize_orderedPair, iff_def]

/-- Finite subsets of an internally well-ordered set have canonical finite
increasing enumerations, including when the model's finite length is nonstandard. -/
theorem exists_unique_sortedCode (model : Models E ZF)
    {w carrier rel subset : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (order : WellOrderCode E carrier rel)
    (sub : ∀ x, E x subset → E x carrier)
    (finite : Realize E ![subset] finiteFormula) :
    ∃! code, SortedCode E w rel subset code := by
  have restricted : WellOrderCode E subset rel := ⟨
    fun x hx => order.irrefl x (sub x hx),
    fun x y z hx hy hz => order.trans x y z (sub x hx) (sub y hy) (sub z hz),
    fun x y hx hy => order.total x y (sub x hx) (sub y hy),
    fun s hs inhabited => order.minimum s (fun x hx => sub x (hs x hx)) inhabited⟩
  obtain ⟨n, forward, presentation⟩ := exists_ordinalPresentation E model restricted
  have nIn := finiteOrderType_mem_omega E model omegaSpec finite presentation
  obtain ⟨inverse, invInj, invSurj, invEdges⟩ :=
    exists_inverse_bijection E model presentation.injection presentation.surjection
  obtain ⟨code, codePair⟩ := orderedPair_exists E model n inverse
  refine ⟨code, ⟨n, forward, inverse, nIn, presentation, invInj, invSurj, invEdges, codePair⟩, ?_⟩
  intro other h
  obtain ⟨n', forward', inverse', _, pres', invInj', _, invEdges', otherPair⟩ := h
  have sameN := ordinalPresentation_unique E model pres' presentation
  have sameForward := ordinalPresentation_graph_unique E model pres' presentation
  subst n'
  subst forward'
  have invOn : Realize E ![inverse, n] (functionOn 0 1) :=
    ((realize_mapsTo E ![inverse, n, subset] 0 1 2).mp
      ((realize_injection E ![inverse, n, subset] 0 1 2).mp invInj).1).1
  have invOn' : Realize E ![inverse', n] (functionOn 0 1) :=
    ((realize_mapsTo E ![inverse', n, subset] 0 1 2).mp
      ((realize_injection E ![inverse', n, subset] 0 1 2).mp invInj').1).1
  have sameInverse := graph_eq_of_edges E model invOn' invOn fun i x => (invEdges' i x).trans (invEdges i x).symm
  subst inverse'
  exact orderedPair_unique E model otherPair codePair

/-- A single internal injection sends each finite subset to its uniquely
sorted finite word over the well-ordered carrier. -/
theorem exists_sortedCodeInjection (model : Models E ZF)
    {w carrier rel finiteSubsets words : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (order : WellOrderCode E carrier rel)
    (finiteSpec : ∀ s, E s finiteSubsets ↔ (∀ x, E x s → E x carrier) ∧ Realize E ![s] finiteFormula)
    (wordsSpec : Realize E ![words, w, carrier] (wordCodesSet 0 1 2)) :
    ∃ graph, Realize E ![graph, finiteSubsets, words] (injection 0 1 2) ∧
      ∀ subset code, EdgeSpec E graph subset code ↔ E subset finiteSubsets ∧ SortedCode E w rel subset code := by
  have total (subset : M) (hs : E subset finiteSubsets) : ∃! code,
      Realize E (Fin.snoc (Fin.snoc ![w, rel] subset) code) sortedCode := by
    obtain ⟨code, spec, unique⟩ := exists_unique_sortedCode E model omegaSpec order
      ((finiteSpec subset).mp hs).1 ((finiteSpec subset).mp hs).2
    exact ⟨code, (realize_sortedCode E w rel subset code).mpr spec,
      fun other h => unique other ((realize_sortedCode E w rel subset other).mp h)⟩
  obtain ⟨graph, on, raw⟩ := exists_functionGraph E model sortedCode ![w, rel] finiteSubsets total
  have edges (subset code : M) : EdgeSpec E graph subset code ↔ E subset finiteSubsets ∧ SortedCode E w rel subset code :=
    (realize_edge E ![graph, subset, code] 0 1 2).symm.trans
      ((raw subset code).trans (and_congr_right fun _ => realize_sortedCode E w rel subset code))
  have maps : Realize E ![graph, finiteSubsets, words] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![graph, finiteSubsets, words] 0 1 2).mpr ⟨on, ?_⟩
    intro subset code hs edge
    obtain ⟨_, n, forward, inverse, hn, pres, invInj, _, _, codePair⟩ := (edges subset code).mp edge
    have invMap := (realize_mapsTo E ![inverse, n, subset] 0 1 2).mp
      ((realize_injection E ![inverse, n, subset] 0 1 2).mp invInj).1
    have carrierMap : Realize E ![inverse, n, carrier] (mapsTo 0 1 2) :=
      (realize_mapsTo E ![inverse, n, carrier] 0 1 2).mpr
        ⟨invMap.1, fun i x hi edge => ((finiteSpec subset).mp hs).1 x (invMap.2 i x hi edge)⟩
    apply ((realize_wordCodesSet E ![words, w, carrier] 0 1 2).mp wordsSpec code).mpr
    exact (realize_wordCode E ![w, carrier, code] 0 1 2).mpr ⟨n, hn, inverse, carrierMap, codePair⟩
  have injective : Realize E ![graph, finiteSubsets, words] (injection 0 1 2) := by
    apply (realize_injection E ![graph, finiteSubsets, words] 0 1 2).mpr
    refine ⟨maps, ?_⟩
    intro s t code hs ht sc tc
    obtain ⟨_, n, f, g, hn, hp, gi, gs, gedges, sp⟩ := (edges s code).mp sc
    obtain ⟨_, n', f', g', hn', hp', gi', gs', gedges', tp⟩ := (edges t code).mp tc
    obtain ⟨sameN, sameG⟩ := orderedPair_injective E sp tp
    subst n'
    subst g'
    have surS := (realize_surjection E ![g, n, s] 0 1 2).mp gs
    have surT := (realize_surjection E ![g, n, t] 0 1 2).mp gs'
    have mapS := (realize_mapsTo E ![g, n, s] 0 1 2).mp surS.1
    have mapT := (realize_mapsTo E ![g, n, t] 0 1 2).mp surT.1
    apply model_extensionality E model
    intro x
    constructor
    · intro hx
      obtain ⟨i, hi, edge⟩ := surS.2 x hx
      exact mapT.2 i x hi edge
    · intro hx
      obtain ⟨i, hi, edge⟩ := surT.2 x hx
      exact mapS.2 i x hi edge
  exact ⟨graph, injective, edges⟩

/-- If finite words over a well-ordered carrier are well-orderable, then so
is its set of finite subsets. -/
theorem finiteSubsets_wellorderable_of_words (model : Models E ZF)
    {w carrier rel finiteSubsets words : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (order : WellOrderCode E carrier rel)
    (finiteSpec : ∀ s, E s finiteSubsets ↔ (∀ x, E x s → E x carrier) ∧ Realize E ![s] finiteFormula)
    (wordsSpec : Realize E ![words, w, carrier] (wordCodesSet 0 1 2))
    (wordsWellorderable : Realize E ![words] (wellorderable 0)) :
    Realize E ![finiteSubsets] (wellorderable 0) := by
  obtain ⟨graph, inject, _⟩ := exists_sortedCodeInjection E model omegaSpec order finiteSpec wordsSpec
  exact wellorderable_of_injects E model ⟨graph, inject⟩ wordsWellorderable






end OAI.PartitionConsistency.InternalSortedFiniteSubsets

end

/- InternalFiniteLinearSortedSupports · Frederico Cançado, CC BY 4.0. -/
section

/-! Canonical increasing enumerations of finite supports in linear orders. -/

namespace OAI.PartitionConsistency.InternalFiniteLinearSortedSupports

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFiniteRanges InternalFiniteLinearOrder InternalWellOrderCodes
open InternalSortedFiniteSubsets InternalSubsetLexOrder InternalCodedSections

variable {M : Type*} (E : M → M → Prop)

/-- The restriction of a linear order to an internally finite set is an
internal well-order, even if the ambient linear order is not a well-order. -/
theorem finite_linear_restriction_wellOrder (model : Models E ZF) {carrier relation subset : M}
    (linear : LinearOn E relation carrier) (finite : Realize E ![subset] finiteFormula)
    (sub : ∀ x, E x subset → E x carrier) : WellOrderCode E subset relation := by
  refine ⟨fun x hx => linear.1 x (sub x hx),
    fun x y z hx hy hz => linear.2.1 x y z (sub x hx) (sub y hy) (sub z hz),
    fun x y hx hy => linear.2.2 x y (sub x hx) (sub y hy), ?_⟩
  intro selected selectedSub inhabited
  have selectedFinite := finite_of_subset E model finite selectedSub
  have selectedCarrier (x : M) (hx : E x selected) : E x carrier := sub x (selectedSub x hx)
  obtain ⟨least, leastSpec, _⟩ := finite_set_has_unique_least E model selectedFinite selectedCarrier linear inhabited
  refine ⟨least, leastSpec.1, fun y hy before => ?_⟩
  rcases leastSpec.2 y hy with equal | after
  · subst y
    exact linear.1 least (selectedCarrier least leastSpec.1) before
  · exact linear.1 least (selectedCarrier least leastSpec.1)
      (linear.2.1 least y least (selectedCarrier least leastSpec.1) (selectedCarrier y hy)
        (selectedCarrier least leastSpec.1) after before)

/-- Every finite subset of an internal linear order has one canonical
increasing finite enumeration. -/
theorem exists_unique_linearSortedCode (model : Models E ZF) {w carrier relation subset : M}
    (omegaSpec : Realize E ![w] (omega 0)) (linear : LinearOn E relation carrier)
    (finite : Realize E ![subset] finiteFormula) (sub : ∀ x, E x subset → E x carrier) :
    ∃! code, SortedCode E w relation subset code := by
  have restricted := finite_linear_restriction_wellOrder E model linear finite sub
  exact exists_unique_sortedCode E model omegaSpec restricted (fun _ h => h) finite

/-- Replacement constructs all the canonical sorted enumerations for an
internal family of finite subsets of a linearly ordered carrier. -/
theorem exists_linearSortedSupportCodes (model : Models E ZF) {w carrier relation family : M}
    (omegaSpec : Realize E ![w] (omega 0)) (linear : LinearOn E relation carrier)
    (familySpec : ∀ s, E s family → Realize E ![s] finiteFormula ∧ ∀ x, E x s → E x carrier) :
    ∃ codes, Realize E ![codes, family] (functionOn 0 1) ∧
      ∀ s code, EdgeSpec E codes s code ↔ E s family ∧ SortedCode E w relation s code := by
  have total (s : M) (hs : E s family) :
      ∃! code, Realize E (Fin.snoc (Fin.snoc ![w, relation] s) code) sortedCode := by
    obtain ⟨finite, sub⟩ := familySpec s hs
    obtain ⟨code, spec, unique⟩ := exists_unique_linearSortedCode E model omegaSpec linear finite sub
    exact ⟨code, (realize_sortedCode E w relation s code).mpr spec,
      fun other h => unique other ((realize_sortedCode E w relation s other).mp h)⟩
  obtain ⟨codes, on, edges⟩ := exists_functionGraph E model sortedCode ![w, relation] family total
  exact ⟨codes, on, fun s code =>
    (realize_edge E ![codes, s, code] 0 1 2).symm.trans
      ((edges s code).trans (and_congr_right fun _ => realize_sortedCode E w relation s code))⟩

/-- A carrier coded by an ordinal powerset admits a linear order and a
uniform sorted enumeration for every supplied finite support. -/
theorem codedDomain_has_sortedSupportCodes (model : Models E ZF) {w domain family : M}
    (omegaSpec : Realize E ![w] (omega 0)) (coded : CodedByOrdinalPowerset E domain)
    (familySpec : ∀ s, E s family → Realize E ![s] finiteFormula ∧ ∀ x, E x s → E x domain) :
    ∃ relation codes, LinearOn E relation domain ∧ Realize E ![codes, family] (functionOn 0 1) ∧
      ∀ s code, EdgeSpec E codes s code ↔ E s family ∧ SortedCode E w relation s code := by
  obtain ⟨ordinal, power, graph, ord, powerSpec, embedding⟩ := coded
  obtain ⟨relation, linear⟩ := exists_order_of_subsetEmbedding E model ord powerSpec embedding
  obtain ⟨codes, on, edges⟩ := exists_linearSortedSupportCodes E model omegaSpec linear familySpec
  exact ⟨relation, codes, linear, on, edges⟩






end OAI.PartitionConsistency.InternalFiniteLinearSortedSupports

end

/- InternalCanonicalPivotCoordinates · Frederico Cançado, CC BY 4.0. -/
section

/-! Canonical pivot coordinates for sets of finitely supported functions. -/

namespace OAI.PartitionConsistency.InternalCanonicalPivotCoordinates

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFiniteLinearOrder InternalFunctionSpaces InternalPointwiseOperations
open InternalWordFold InternalFunctionVectorSpace InternalPointwiseLaws InternalSubspaceCosets InternalFields

variable {M : Type*} (E : M → M → Prop)

/-- A pivot is the least nonzero coordinate of some member of the family. -/
def PivotCoordinate (family domain zero relation coordinate : M) : Prop :=
  E coordinate domain ∧ ∃ vector value, E vector family ∧ EdgeSpec E vector coordinate value ∧ value ≠ zero ∧
    ∀ earlier, E earlier domain → EdgeSpec E relation earlier coordinate → EdgeSpec E vector earlier zero

def pivotCoordinate : Formula 5 :=
  .ex (.ex ((Formula.mem 5 0).conj ((edge 5 4 6).conj (((Formula.equal 6 2).neg).conj
    (.all (((Formula.mem 7 1).conj (edge 3 7 4)).imp (edge 5 7 2)))))))

private theorem realize_pivotCoordinate (family domain zero relation coordinate : M) :
    Realize E (Fin.snoc ![family, domain, zero, relation] coordinate) pivotCoordinate ↔
      ∃ vector value, E vector family ∧ EdgeSpec E vector coordinate value ∧ value ≠ zero ∧
        ∀ earlier, E earlier domain → EdgeSpec E relation earlier coordinate → EdgeSpec E vector earlier zero := by
  simp [pivotCoordinate, Realize, realize_edge, Fin.snoc, Fin.castLT, Fin.castPred]

/-- A nonzero finitely supported function has a least nonzero coordinate in
any internal linear order on its coordinate domain. -/
theorem nonzero_has_leastCoordinate (model : Models E ZF)
    {domain scalars zero vectors zeroVector relation vector : M}
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (zeroIn : E zeroVector vectors)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (linear : LinearOn E relation domain) (vectorIn : E vector vectors) (nonzero : vector ≠ zeroVector) :
    ∃ coordinate value, E coordinate domain ∧ EdgeSpec E vector coordinate value ∧ value ≠ zero ∧
      ∀ earlier, E earlier domain → EdgeSpec E relation earlier coordinate → EdgeSpec E vector earlier zero := by
  classical
  obtain ⟨maps, support, supportFinite, supportSpec⟩ := (finite vector).mp vectorIn
  have vm := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp maps
  have zm := (realize_mapsTo E ![zeroVector, domain, scalars] 0 1 2).mp ((finite zeroVector).mp zeroIn).1
  have supportSub (x : M) (hx : E x support) : E x domain := ((supportSpec x).mp hx).1
  have inhabited : ∃ x, E x support := by
    by_contra empty
    apply nonzero
    apply graph_eq_of_edges E model vm.1 zm.1
    intro x y
    constructor
    · intro edge
      have xIn := InternalWordInduction.edge_mem_domain E vm.1 edge
      have yZero : y = zero := by
        by_contra yNe
        exact empty ⟨x, (supportSpec x).mpr ⟨xIn, y, edge, yNe⟩⟩
      exact (zeroValues x y).mpr ⟨xIn, yZero⟩
    · intro edge
      obtain ⟨xIn, yZero⟩ := (zeroValues x y).mp edge
      obtain ⟨v, ve, _⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp vm.1).2 x xIn
      have vZero : v = zero := by
        by_contra vNe
        exact empty ⟨x, (supportSpec x).mpr ⟨xIn, v, ve, vNe⟩⟩
      exact (vZero.trans yZero.symm) ▸ ve
  obtain ⟨coordinate, least, _⟩ := finite_set_has_unique_least E model supportFinite supportSub linear inhabited
  obtain ⟨coordinateIn, value, valueEdge, valueNe⟩ := (supportSpec coordinate).mp least.1
  refine ⟨coordinate, value, coordinateIn, valueEdge, valueNe, ?_⟩
  intro earlier earlierIn before
  have notSupport : ¬ E earlier support := by
    intro earlierSupport
    rcases least.2 earlier earlierSupport with equal | after
    · subst earlier
      exact linear.1 coordinate coordinateIn before
    · exact linear.1 coordinate coordinateIn
        (linear.2.1 coordinate earlier coordinate coordinateIn earlierIn coordinateIn after before)
  obtain ⟨v, edge, _⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp vm.1).2 earlier earlierIn
  have eq : v = zero := by
    by_contra ne
    exact notSupport ((supportSpec earlier).mpr ⟨earlierIn, v, edge, ne⟩)
  exact eq ▸ edge

/-- Separation collects all pivot coordinates, and every nonzero member has
a nonzero entry at one of those pivots. -/
theorem exists_pivotCoordinateSet (model : Models E ZF)
    {domain scalars zero vectors zeroVector relation family : M}
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (zeroIn : E zeroVector vectors)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (linear : LinearOn E relation domain) (familySub : ∀ v, E v family → E v vectors) :
    ∃ pivots, (∀ p, E p pivots ↔ PivotCoordinate E family domain zero relation p) ∧
      ∀ v, E v family → v ≠ zeroVector → ∃ p a,
        E p pivots ∧ EdgeSpec E v p a ∧ a ≠ zero := by
  obtain ⟨pivots, spec⟩ := (realize_separation E pivotCoordinate).mp
    (model _ (IsZFAxiom.separation pivotCoordinate)) ![family, domain, zero, relation] domain
  have pivotSpec (p : M) : E p pivots ↔ PivotCoordinate E family domain zero relation p :=
    (spec p).trans (and_congr_right fun _ => realize_pivotCoordinate E family domain zero relation p)
  refine ⟨pivots, pivotSpec, ?_⟩
  intro v hv ne
  obtain ⟨p, a, hp, edge, aNe, before⟩ :=
    nonzero_has_leastCoordinate E model finite zeroIn zeroValues linear (familySub v hv) ne
  exact ⟨p, a, (pivotSpec p).mpr ⟨hp, v, a, hv, edge, aNe, before⟩, edge, aNe⟩

/-- If every nonzero vector in a subspace has a nonzero pivot entry, then
the pivot coordinates separate the subspace's vectors. -/
theorem pivotCoordinates_separate_subspace (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      subspace pivots x y : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (zeroValues : ∀ a b, EdgeSpec E zeroVector a b ↔ E a domain ∧ b = zero)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (pivotsSub : ∀ p, E p pivots → E p domain)
    (coverage : ∀ v, E v subspace → v ≠ zeroVector → ∃ p a,
      E p pivots ∧ EdgeSpec E v p a ∧ a ≠ zero)
    (hx : E x subspace) (hy : E y subspace)
    (agree : ∀ p a, E p pivots → (EdgeSpec E x p a ↔ EdgeSpec E y p a)) : x = y := by
  classical
  have xIn := sub.subset x hx
  have yIn := sub.subset y hy
  obtain ⟨negative, negativeSub, yNegative, negativeY⟩ := sub.inverseClosed y hy
  have negativeIn := sub.subset negative negativeSub
  have vectorCart : Realize E ![vectorSquare, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![vectorSquare, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![vectorSquare, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨difference, ⟨differenceIn, differenceStep⟩, _⟩ :=
    existsUnique_stepValue E model vectorCart space.additiveGroup.2.2.1 xIn negativeIn
  have differenceSub := sub.addClosed x negative difference hx negativeSub differenceStep
  have differenceZero : difference = zeroVector := by
    by_contra ne
    obtain ⟨p, value, hp, differenceValue, valueNe⟩ := coverage difference differenceSub ne
    have pIn := pivotsSub p hp
    have xMap := (realize_mapsTo E ![x, domain, scalars] 0 1 2).mp ((finite x).mp xIn).1
    have nMap := (realize_mapsTo E ![negative, domain, scalars] 0 1 2).mp ((finite negative).mp negativeIn).1
    have dMap := (realize_mapsTo E ![difference, domain, scalars] 0 1 2).mp ((finite difference).mp differenceIn).1
    obtain ⟨a, xa, _⟩ := ((realize_functionOn E ![x, domain] 0 1).mp xMap.1).2 p pIn
    obtain ⟨b, nb, _⟩ := ((realize_functionOn E ![negative, domain] 0 1).mp nMap.1).2 p pIn
    have ya := (agree p a hp).mp xa
    have aIn := xMap.2 p a pIn xa
    have bIn := nMap.2 p b pIn nb
    have valueIn := dMap.2 p value pIn differenceValue
    have scalarDifference := pointwise_value E pointwise xIn negativeIn differenceStep pIn xa nb differenceValue
    have scalarZero := pointwise_value E pointwise yIn negativeIn yNegative pIn ya nb
      ((zeroValues p zero).mpr ⟨pIn, rfl⟩)
    have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
      (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
        ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.addGroup.2.2.1 aIn bIn
    exact valueNe ((unique value ⟨valueIn, scalarDifference⟩).trans
      (unique zero ⟨field.scalarLaws.addGroup.1, scalarZero⟩).symm)
  subst difference
  have equal := space.additiveGroup.2.2.2.1 x negative y zeroVector zeroVector y x xIn negativeIn yIn
    differenceStep negativeY (space.additiveGroup.2.2.2.2.1 y yIn).1
    (space.additiveGroup.2.2.2.2.1 x xIn).2
  exact equal.symm

/-- A normalized pivot row has value one at its own pivot and zero at all
other pivots. Membership in the subspace is part of the specification. -/
def NormalizedPivotRow (subspace pivots zero one pivot vector : M) : Prop :=
  E vector subspace ∧ ∀ p a, E p pivots →
    (EdgeSpec E vector p a ↔ (p = pivot ∧ a = one) ∨ (p ≠ pivot ∧ a = zero))

/-- For a given pivot, at most one normalized row exists in the subspace.
This is the uniqueness half of the canonical replacement construction. -/
theorem normalizedPivotRow_unique (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      subspace pivots pivot x y : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (zeroValues : ∀ a b, EdgeSpec E zeroVector a b ↔ E a domain ∧ b = zero)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (pivotsSub : ∀ p, E p pivots → E p domain)
    (coverage : ∀ v, E v subspace → v ≠ zeroVector → ∃ p a,
      E p pivots ∧ EdgeSpec E v p a ∧ a ≠ zero)
    (rowX : NormalizedPivotRow E subspace pivots zero one pivot x)
    (rowY : NormalizedPivotRow E subspace pivots zero one pivot y) : x = y := by
  apply pivotCoordinates_separate_subspace E model field space finite pointwise zeroValues sub pivotsSub coverage rowX.1 rowY.1
  intro p a hp
  exact (rowX.2 p a hp).trans (rowY.2 p a hp).symm






end OAI.PartitionConsistency.InternalCanonicalPivotCoordinates

end

/- InternalPivotRowNormalization · Frederico Cançado, CC BY 4.0. -/
section

/-! Normalize a pivot witness without choosing from a family of subspaces. -/

namespace OAI.PartitionConsistency.InternalPivotRowNormalization

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalFields
open InternalScalarActionLaws InternalPointwiseLaws InternalSubspaceCosets InternalCanonicalPivotCoordinates

variable {M : Type*} (E : M → M → Prop)

/-- Every pivot coordinate has a subspace witness normalized to one there,
still vanishing at every earlier coordinate. Entries at later pivots are
not yet eliminated. -/
theorem pivot_has_normalized_leadingWitness (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      subspace relation pivot : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (isPivot : PivotCoordinate E subspace domain zero relation pivot) :
    ∃ row, E row subspace ∧ EdgeSpec E row pivot one ∧
      ∀ earlier, E earlier domain → EdgeSpec E relation earlier pivot → EdgeSpec E row earlier zero := by
  obtain ⟨pivotIn, vector, value, vectorSub, vectorValue, valueNe, earlierZero⟩ := isPivot
  have vectorIn := sub.subset vector vectorSub
  have vm := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp (actionSpec.1 vector vectorIn)
  have valueIn := vm.2 pivot value pivotIn vectorValue
  obtain ⟨inverse, inverseIn, valueInverse⟩ := field.inverse value valueIn valueNe
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  obtain ⟨reverse, ⟨_, inverseValue⟩, _⟩ :=
    existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap inverseIn valueIn
  have equal := field.mulComm value inverse one reverse valueIn inverseIn valueInverse inverseValue
  have inverseOne : StepValue E mul inverse value one := equal.symm ▸ inverseValue
  obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model inverse vector
  have pairIn := ((realize_cartesian E ![actionProduct, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
    ⟨inverse, vector, inverseIn, vectorIn, pairSpec⟩
  have actionOn := ((realize_mapsTo E ![action, actionProduct, vectors] 0 1 2).mp space.actionMap).1
  obtain ⟨row, rowEdge, _⟩ := ((realize_functionOn E ![action, actionProduct] 0 1).mp actionOn).2 pair pairIn
  have scale : StepValue E action inverse vector row := ⟨pair, pairSpec, rowEdge⟩
  have rowSub := sub.scaleClosed inverse vector row inverseIn vectorSub scale
  have values := ((actionSpec.2 inverse vector row inverseIn vectorIn).mp scale).2
  refine ⟨row, rowSub, (values pivot one).mpr ⟨pivotIn, value, vectorValue, inverseOne⟩, ?_⟩
  intro earlier earlierIn before
  exact (values earlier zero).mpr ⟨earlierIn, zero, earlierZero earlier earlierIn before,
    field.scalarLaws.zeroAbsorbs inverse inverseIn⟩

/-- A normalized pivot row can clear that coordinate in any subspace vector.
All coordinates at which the pivot row is zero retain their values. -/
theorem eliminate_normalizedPivot (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      subspace pivot vector row : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (pivotIn : E pivot domain) (vectorSub : E vector subspace) (rowSub : E row subspace)
    (rowOne : EdgeSpec E row pivot one) :
    ∃ result, E result subspace ∧ EdgeSpec E result pivot zero ∧
      ∀ coordinate value, E coordinate domain → EdgeSpec E row coordinate zero →
        EdgeSpec E vector coordinate value → EdgeSpec E result coordinate value := by
  have vectorIn := sub.subset vector vectorSub
  have rowIn := sub.subset row rowSub
  have vectorMap := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp (actionSpec.1 vector vectorIn)
  obtain ⟨value, vectorValue, _⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp vectorMap.1).2 pivot pivotIn
  have valueIn := vectorMap.2 pivot value pivotIn vectorValue
  obtain ⟨negative, negativeIn, sumZero, _⟩ := field.scalarLaws.addGroup.2.2.2.2.2 value valueIn
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  obtain ⟨reverse, ⟨_, negOne⟩, _⟩ :=
    existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap negativeIn field.scalarLaws.oneIn
  have eq := field.mulComm one negative negative reverse field.scalarLaws.oneIn negativeIn
    (field.scalarLaws.mulUnit negative negativeIn) negOne
  have negTimesOne : StepValue E mul negative one negative := eq.symm ▸ negOne
  obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model negative row
  have pairIn := ((realize_cartesian E ![actionProduct, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
    ⟨negative, row, negativeIn, rowIn, pairSpec⟩
  have actionInfo := (realize_mapsTo E ![action, actionProduct, vectors] 0 1 2).mp space.actionMap
  obtain ⟨term, termEdge, _⟩ := ((realize_functionOn E ![action, actionProduct] 0 1).mp actionInfo.1).2 pair pairIn
  have termIn := actionInfo.2 pair term pairIn termEdge
  have scale : StepValue E action negative row term := ⟨pair, pairSpec, termEdge⟩
  have termSub := sub.scaleClosed negative row term negativeIn rowSub scale
  have termValues := ((actionSpec.2 negative row term negativeIn rowIn).mp scale).2
  have termPivot : EdgeSpec E term pivot negative :=
    (termValues pivot negative).mpr ⟨pivotIn, one, rowOne, negTimesOne⟩
  have vectorCart : Realize E ![vectorSquare, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![vectorSquare, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![vectorSquare, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨result, ⟨_, sum⟩, _⟩ :=
    existsUnique_stepValue E model vectorCart space.additiveGroup.2.2.1 vectorIn termIn
  have resultSub := sub.addClosed vector term result vectorSub termSub sum
  have resultValues := ((pointwise.2 vector term result vectorIn termIn).mp sum).2
  refine ⟨result, resultSub, (resultValues pivot zero).mpr ⟨pivotIn, value, negative, vectorValue, termPivot, sumZero⟩, ?_⟩
  intro coordinate a coordinateIn rowZero vectorA
  have termZero : EdgeSpec E term coordinate zero :=
    (termValues coordinate zero).mpr ⟨coordinateIn, zero, rowZero, field.scalarLaws.zeroAbsorbs negative negativeIn⟩
  have aIn := vectorMap.2 coordinate a coordinateIn vectorA
  exact (resultValues coordinate a).mpr ⟨coordinateIn, a, zero, vectorA, termZero,
    (field.scalarLaws.addGroup.2.2.2.2.1 a aIn).2⟩




end OAI.PartitionConsistency.InternalPivotRowNormalization

end

/- InternalPivotEliminationOperation · Frederico Cançado, CC BY 4.0. -/
section

/-! A definable internal transition for repeated pivot elimination. -/

namespace OAI.PartitionConsistency.InternalPivotEliminationOperation

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalFields InternalGroupTable
open InternalScalarActionLaws InternalPointwiseInverses InternalPointwiseLaws InternalSetOperations InternalSubspaceCosets

variable {M : Type*} (E : M → M → Prop)

def PivotClear (scalars add zero action vectorAdd vector pivot row result : M) : Prop :=
  ∃ value negative term, E value scalars ∧ E negative scalars ∧ EdgeSpec E vector pivot value ∧
    StepValue E add value negative zero ∧ StepValue E add negative value zero ∧
    StepValue E action negative row term ∧ StepValue E vectorAdd vector term result

def pivotClear : Formula 9 :=
  .ex (.ex (.ex ((Formula.mem 9 0).conj ((Formula.mem 10 0).conj ((edge 5 6 9).conj
    ((stepValue 1 9 10 2).conj ((stepValue 1 10 9 2).conj
      ((stepValue 3 10 7 11).conj (stepValue 4 5 11 8)))))))))

theorem realize_pivotClear (scalars add zero action vectorAdd vector pivot row result : M) :
    Realize E ![scalars, add, zero, action, vectorAdd, vector, pivot, row, result] pivotClear ↔
      PivotClear E scalars add zero action vectorAdd vector pivot row result := by
  simp [pivotClear, PivotClear, Realize, realize_edge, realize_stepValue]

/-- Pivot clearing has a uniquely determined result for arbitrary vectors
and coordinates, regardless of whether the supplied row is normalized. -/
theorem existsUnique_pivotClear (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      vector pivot row : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (functions : ∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (vectorIn : E vector vectors) (pivotIn : E pivot domain) (rowIn : E row vectors) :
    ∃! result, E result vectors ∧ PivotClear E scalars add zero action vectorAdd vector pivot row result := by
  have vectorMap := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp (functions vector vectorIn)
  obtain ⟨value, valueEdge, valueUnique⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp vectorMap.1).2 pivot pivotIn
  have valueIn := vectorMap.2 pivot value pivotIn valueEdge
  obtain ⟨negative, negativeIn, rightInv, leftInv⟩ := field.scalarLaws.addGroup.2.2.2.2.2 value valueIn
  obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model negative row
  have pairIn := ((realize_cartesian E ![actionProduct, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
    ⟨negative, row, negativeIn, rowIn, pairSpec⟩
  have actionInfo := (realize_mapsTo E ![action, actionProduct, vectors] 0 1 2).mp space.actionMap
  obtain ⟨term, termEdge, termUnique⟩ := ((realize_functionOn E ![action, actionProduct] 0 1).mp actionInfo.1).2 pair pairIn
  have termIn := actionInfo.2 pair term pairIn termEdge
  have scale : StepValue E action negative row term := ⟨pair, pairSpec, termEdge⟩
  have vectorCart : Realize E ![vectorSquare, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![vectorSquare, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![vectorSquare, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨result, ⟨resultIn, sum⟩, sumUnique⟩ :=
    existsUnique_stepValue E model vectorCart space.additiveGroup.2.2.1 vectorIn termIn
  refine ⟨result, ⟨resultIn, value, negative, term, valueIn, negativeIn, valueEdge, rightInv, leftInv, scale, sum⟩, ?_⟩
  rintro other ⟨otherIn, value', negative', term', valueIn', negativeIn', valueEdge', rightInv', leftInv', scale', sum'⟩
  have sameValue := (valueUnique value' valueEdge').trans (valueUnique value valueEdge).symm
  subst value'
  have sameNegative := scalar_inverse_unique E field.scalarLaws.addGroup valueIn negativeIn' negativeIn rightInv' leftInv
  subst negative'
  obtain ⟨pair', pairSpec', termEdge'⟩ := scale'
  have samePair := orderedPair_unique E model pairSpec' pairSpec
  subst pair'
  have sameTerm := (termUnique term' termEdge').trans (termUnique term termEdge).symm
  subst term'
  exact sumUnique other ⟨otherIn, sum'⟩

/-- Clearing with a normalized row stays in the subspace, makes the chosen
coordinate zero, and preserves every coordinate where that row is zero. -/
theorem pivotClear_normalized_properties (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one vectors vectorAdd zeroVector action
      subspace vector pivot row result : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (pivotIn : E pivot domain) (vectorSub : E vector subspace) (rowSub : E row subspace)
    (rowOne : EdgeSpec E row pivot one)
    (clear : PivotClear E scalars add zero action vectorAdd vector pivot row result) :
    E result subspace ∧ EdgeSpec E result pivot zero ∧
      ∀ coordinate value, E coordinate domain → EdgeSpec E row coordinate zero →
        EdgeSpec E vector coordinate value → EdgeSpec E result coordinate value := by
  obtain ⟨value, negative, term, valueIn, negativeIn, vectorValue, sumZero, _, scale, sum⟩ := clear
  have vectorIn := sub.subset vector vectorSub
  have rowIn := sub.subset row rowSub
  have termSub := sub.scaleClosed negative row term negativeIn rowSub scale
  have termIn := sub.subset term termSub
  have resultSub := sub.addClosed vector term result vectorSub termSub sum
  have termValues := ((actionSpec.2 negative row term negativeIn rowIn).mp scale).2
  have resultValues := ((pointwise.2 vector term result vectorIn termIn).mp sum).2
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  obtain ⟨reverse, ⟨_, negOne⟩, _⟩ :=
    existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap negativeIn field.scalarLaws.oneIn
  have equal := field.mulComm one negative negative reverse field.scalarLaws.oneIn negativeIn
    (field.scalarLaws.mulUnit negative negativeIn) negOne
  have negTimesOne : StepValue E mul negative one negative := equal.symm ▸ negOne
  have termPivot := (termValues pivot negative).mpr ⟨pivotIn, one, rowOne, negTimesOne⟩
  refine ⟨resultSub, (resultValues pivot zero).mpr ⟨pivotIn, value, negative, vectorValue, termPivot, sumZero⟩, ?_⟩
  intro coordinate a coordinateIn rowZero vectorA
  have termZero := (termValues coordinate zero).mpr
    ⟨coordinateIn, zero, rowZero, field.scalarLaws.zeroAbsorbs negative negativeIn⟩
  have vectorMap := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp (actionSpec.1 vector vectorIn)
  have aIn := vectorMap.2 coordinate a coordinateIn vectorA
  exact (resultValues coordinate a).mpr ⟨coordinateIn, a, zero, vectorA, termZero,
    (field.scalarLaws.addGroup.2.2.2.2.1 a aIn).2⟩

def clearPair : Formula 7 :=
  .ex (.ex (.ex (.ex ((orderedPair 5 7 8).conj ((orderedPair 8 9 10).conj
    (rename ![0, 1, 2, 3, 4, 7, 9, 10, 6] pivotClear))))))

private theorem realize_clearPair (scalars add zero action vectorAdd pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![scalars, add, zero, action, vectorAdd] pair) result) clearPair ↔
      ∃ vector letter pivot row, OrderedPairSpec E pair vector letter ∧ OrderedPairSpec E letter pivot row ∧
        PivotClear E scalars add zero action vectorAdd vector pivot row result := by
  have env (vector letter pivot row : M) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc (Fin.snoc ![scalars, add, zero, action, vectorAdd] pair) result) vector) letter) pivot) row) ∘
        ![0, 1, 2, 3, 4, 7, 9, 10, 6] = ![scalars, add, zero, action, vectorAdd, vector, pivot, row, result] := by
    funext i; fin_cases i <;> rfl
  simp only [clearPair, Realize, realize_rename, realize_orderedPair, env, realize_pivotClear]
  rfl

/-- One internal operation clears an arbitrary coordinate using an arbitrary
row. It is suitable as the transition of an internal finite-word fold. -/
theorem exists_pivotClearOperation (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (functions : ∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2)) :
    ∃ alphabet product operation,
      Realize E ![alphabet, domain, vectors] (cartesian 0 1 2) ∧
      Realize E ![product, vectors, alphabet] (cartesian 0 1 2) ∧
      Realize E ![operation, product, vectors] (mapsTo 0 1 2) ∧
      ∀ vector letter pivot row result, E vector vectors → E pivot domain → E row vectors →
        OrderedPairSpec E letter pivot row →
        (StepValue E operation vector letter result ↔
          PivotClear E scalars add zero action vectorAdd vector pivot row result) := by
  obtain ⟨alphabet, alphabetCart⟩ := exists_cartesian E model domain vectors
  obtain ⟨product, productCart⟩ := exists_cartesian E model vectors alphabet
  let params : Fin 5 → M := ![scalars, add, zero, action, vectorAdd]
  have total (pair : M) (pairIn : E pair product) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc params pair) result) clearPair := by
    obtain ⟨vector, letter, vectorIn, letterIn, pairSpec⟩ :=
      ((realize_cartesian E ![product, vectors, alphabet] 0 1 2).mp productCart pair).mp pairIn
    obtain ⟨pivot, row, pivotIn, rowIn, letterSpec⟩ :=
      ((realize_cartesian E ![alphabet, domain, vectors] 0 1 2).mp alphabetCart letter).mp letterIn
    obtain ⟨result, ⟨_, spec⟩, unique⟩ := existsUnique_pivotClear E model field space functions vectorIn pivotIn rowIn
    refine ⟨result, (realize_clearPair E scalars add zero action vectorAdd pair result).mpr
      ⟨vector, letter, pivot, row, pairSpec, letterSpec, spec⟩, ?_⟩
    intro other otherSpec
    obtain ⟨vector', letter', pivot', row', pairSpec', letterSpec', spec'⟩ :=
      (realize_clearPair E scalars add zero action vectorAdd pair other).mp otherSpec
    obtain ⟨eqVector, eqLetter⟩ := orderedPair_injective E pairSpec' pairSpec
    subst vector'
    subst letter'
    obtain ⟨eqPivot, eqRow⟩ := orderedPair_injective E letterSpec' letterSpec
    subst pivot'
    subst row'
    obtain ⟨value, negative, term, valueIn, negativeIn, valueEdge, rn, ln, scale, sum⟩ := spec'
    obtain ⟨actionPair, actionPairSpec, actionEdge⟩ := scale
    have actionPairIn := ((realize_cartesian E ![actionProduct, scalars, vectors] 0 1 2).mp space.productCart actionPair).mpr
      ⟨negative, row, negativeIn, rowIn, actionPairSpec⟩
    have termIn := ((realize_mapsTo E ![action, actionProduct, vectors] 0 1 2).mp space.actionMap).2 actionPair term actionPairIn actionEdge
    obtain ⟨sumPair, sumPairSpec, sumEdge⟩ := sum
    have addCart : Realize E ![vectorSquare, vectors, vectors] (cartesian 0 1 2) :=
      (realize_cartesian E ![vectorSquare, vectors, vectors] 0 1 2).mpr
        ((realize_cartesian E ![vectorSquare, vectors] 0 1 1).mp space.additiveGroup.2.1)
    have sumPairIn := ((realize_cartesian E ![vectorSquare, vectors, vectors] 0 1 2).mp addCart sumPair).mpr
      ⟨vector, term, vectorIn, termIn, sumPairSpec⟩
    have otherIn := ((realize_mapsTo E ![vectorAdd, vectorSquare, vectors] 0 1 2).mp space.additiveGroup.2.2.1).2 sumPair other sumPairIn sumEdge
    exact unique other ⟨otherIn, value, negative, term, valueIn, negativeIn, valueEdge, rn, ln,
      ⟨actionPair, actionPairSpec, actionEdge⟩, ⟨sumPair, sumPairSpec, sumEdge⟩⟩
  obtain ⟨operation, on, edges⟩ := exists_functionGraph E model clearPair params product total
  have edgeSpec (pair result : M) : EdgeSpec E operation pair result ↔ E pair product ∧
      ∃ vector letter pivot row, OrderedPairSpec E pair vector letter ∧ OrderedPairSpec E letter pivot row ∧
        PivotClear E scalars add zero action vectorAdd vector pivot row result :=
    (realize_edge E ![operation, pair, result] 0 1 2).symm.trans
      ((edges pair result).trans (and_congr_right fun _ => realize_clearPair E scalars add zero action vectorAdd pair result))
  have operationMap : Realize E ![operation, product, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![operation, product, vectors] 0 1 2).mpr ⟨on, ?_⟩
    intro pair result pairIn edge
    obtain ⟨vector, letter, vectorIn, letterIn, pairSpec⟩ :=
      ((realize_cartesian E ![product, vectors, alphabet] 0 1 2).mp productCart pair).mp pairIn
    obtain ⟨pivot, row, pivotIn, rowIn, letterSpec⟩ :=
      ((realize_cartesian E ![alphabet, domain, vectors] 0 1 2).mp alphabetCart letter).mp letterIn
    obtain ⟨_, _, unique⟩ := total pair pairIn
    have resultFormula := ((edges pair result).mp ((realize_edge E ![operation, pair, result] 0 1 2).mpr edge)).2
    have same := unique result resultFormula
    obtain ⟨expected, ⟨expectedIn, expectedSpec⟩, _⟩ := existsUnique_pivotClear E model field space functions vectorIn pivotIn rowIn
    have expectedFormula := (realize_clearPair E scalars add zero action vectorAdd pair expected).mpr
      ⟨vector, letter, pivot, row, pairSpec, letterSpec, expectedSpec⟩
    exact ((unique expected expectedFormula).trans same.symm).symm ▸ expectedIn
  refine ⟨alphabet, product, operation, alphabetCart, productCart, operationMap, ?_⟩
  intro vector letter pivot row result vectorIn pivotIn rowIn letterSpec
  constructor
  · rintro ⟨pair, pairSpec, edge⟩
    obtain ⟨_, vector', letter', pivot', row', pairSpec', letterSpec', spec⟩ := (edgeSpec pair result).mp edge
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairSpec' pairSpec
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E letterSpec' letterSpec
    exact spec
  · intro spec
    obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model vector letter
    have letterIn := ((realize_cartesian E ![alphabet, domain, vectors] 0 1 2).mp alphabetCart letter).mpr
      ⟨pivot, row, pivotIn, rowIn, letterSpec⟩
    have pairIn := ((realize_cartesian E ![product, vectors, alphabet] 0 1 2).mp productCart pair).mpr
      ⟨vector, letter, vectorIn, letterIn, pairSpec⟩
    exact ⟨pair, pairSpec, (edgeSpec pair result).mpr ⟨pairIn, vector, letter, pivot, row, pairSpec, letterSpec, spec⟩⟩





end OAI.PartitionConsistency.InternalPivotEliminationOperation

end

/- InternalWordFoldInvariant · Frederico Cançado, CC BY 4.0. -/
section

/-! First-order invariants of internal finite-word fold runs. -/

namespace OAI.PartitionConsistency.InternalWordFoldInvariant

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalGraphOperations
open InternalFiniteSets InternalOmegaInduction InternalOmegaBounds InternalOrdinalOrder InternalOrdinalBounds
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold
open InternalFunctionVectorSpace InternalFields InternalScalarActionLaws InternalPointwiseLaws
open InternalSubspaceCosets InternalPivotEliminationOperation

variable {M : Type*} (E : M → M → Prop)

def traceInvariant {n : ℕ} (p : Formula (n + 1)) : Formula (n + 3) :=
  let k : Fin (n + 4) := (Fin.last n).castSucc.castSucc.castSucc
  let trace : Fin (n + 4) := (Fin.last (n + 1)).castSucc.castSucc
  let index : Fin (n + 4) := (Fin.last (n + 2)).castSucc
  let state : Fin (n + 4) := Fin.last (n + 3)
  let env : Fin (n + 1) → Fin (n + 4) :=
    Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc) state
  .all (((Formula.mem index k).conj (edge trace index state)).imp (rename env p))

private theorem realize_traceInvariant {n : ℕ} (p : Formula (n + 1)) (params : Fin n → M)
    (k trace index : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc params k) trace) index) (traceInvariant p) ↔
      ∀ state, E index k → EdgeSpec E trace index state → Realize E (Fin.snoc params state) p := by
  have env (state : M) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params k) trace) index) state) ∘
        Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc) (Fin.last (n + 3)) =
          Fin.snoc params state := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  simp only [traceInvariant, Realize, realize_rename, realize_edge, Fin.snoc_castSucc, Fin.snoc_last, env]
  exact forall_congr' fun _ => and_imp

/-- Every state of an internal finite run satisfies a first-order invariant
that holds initially and is preserved by each letter actually in the word. -/
theorem wordRun_preserves_formula {n : ℕ} (model : Models E ZF)
    (p : Formula (n + 1)) (params : Fin n → M)
    {w alphabet op states initial length word k trace : M}
    (hOmega : Realize E ![w] (omega 0)) (lengthIn : E length w)
    (wordMap : Realize E ![word, length, alphabet] (mapsTo 0 1 2))
    (run : RunOn E op states initial length word k trace)
    (base : Realize E (Fin.snoc params initial) p)
    (step : ∀ i state letter next, E i length → E state states → EdgeSpec E word i letter →
      Realize E (Fin.snoc params state) p → StepValue E op state letter next →
        Realize E (Fin.snoc params next) p) :
    ∀ i, E i k → ∀ state, EdgeSpec E trace i state → Realize E (Fin.snoc params state) p := by
  obtain ⟨k', hk', nextK⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 length lengthIn
  have kIn : E k w := (successor_unique E model run.1 nextK).symm ▸ hk'
  have ordW := omega_is_ordinal E model hOmega
  have ordK := ordinal_of_mem E model ordW kIn
  have wordInfo := (realize_mapsTo E ![word, length, alphabet] 0 1 2).mp wordMap
  have traceInfo := (realize_mapsTo E ![trace, k, states] 0 1 2).mp run.2.1
  let invariantParams : Fin (n + 2) → M := Fin.snoc (Fin.snoc params k) trace
  have all := omega_induction E model hOmega (traceInvariant p) invariantParams (by
    intro i _ empty
    apply (realize_traceInvariant E p params k trace i).mpr
    intro state hi edge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![trace, k] 0 1).mp traceInfo.1).2 i hi
    have same := (unique state edge).trans (unique initial (run.2.2.1 i empty)).symm
    exact same.symm ▸ base) (by
    intro i j _ _ successor ih
    apply (realize_traceInvariant E p params k trace j).mpr
    intro next hj edgeNext
    have hiK := ordinal_transitive E ordK hj ((successor i).mpr (.inr rfl))
    have hiLength : E i length := ((run.1 i).mp hiK).elim id (fun eq => by
      subst length
      have same := successor_unique E model successor run.1
      exact (mem_irrefl E model k (same ▸ hj)).elim)
    obtain ⟨state, stateEdge, _⟩ := ((realize_functionOn E ![trace, k] 0 1).mp traceInfo.1).2 i hiK
    obtain ⟨letter, letterEdge, _⟩ := ((realize_functionOn E ![word, length] 0 1).mp wordInfo.1).2 i hiLength
    have old := (realize_traceInvariant E p params k trace i).mp ih state hiK stateEdge
    exact step i state letter next hiLength (traceInfo.2 i state hiK stateEdge) letterEdge old
      (run.2.2.2 i j state letter next hiLength successor stateEdge letterEdge edgeNext))
  intro i hi state edge
  exact (realize_traceInvariant E p params k trace i).mp (all i (ordinal_transitive E ordW kIn hi)) state hi edge

/-- The result of an internal word fold satisfies every such invariant. -/
theorem wordFold_preserves_formula {n : ℕ} (model : Models E ZF)
    (p : Formula (n + 1)) (params : Fin n → M)
    {w alphabet op states initial code result length word : M}
    (hOmega : Realize E ![w] (omega 0))
    (pair : OrderedPairSpec E code length word)
    (fold : WordFold E w alphabet op states initial code result)
    (base : Realize E (Fin.snoc params initial) p)
    (step : ∀ i state letter next, E i length → E state states → EdgeSpec E word i letter →
      Realize E (Fin.snoc params state) p → StepValue E op state letter next →
        Realize E (Fin.snoc params next) p) :
    Realize E (Fin.snoc params result) p := by
  obtain ⟨n', word', trace, wordRun, pair', finalEdge⟩ := fold
  obtain ⟨sameN, sameWord⟩ := orderedPair_injective E pair' pair
  subst n'
  subst word'
  obtain ⟨n', word', k, hn, pair', wordMap, run⟩ := wordRun
  obtain ⟨sameN, sameWord⟩ := orderedPair_injective E pair' pair
  subst n'
  subst word'
  exact wordRun_preserves_formula E model p params hOmega hn wordMap run base step
    length ((run.1 length).mpr (.inr rfl)) result finalEdge

def stableAt : Formula 4 := (Formula.mem 3 0).conj (edge 3 1 2)

private theorem realize_stableAt (subspace coordinate value vector : M) :
    Realize E (Fin.snoc ![subspace, coordinate, value] vector) stableAt ↔
      E vector subspace ∧ EdgeSpec E vector coordinate value := by
  simp [stableAt, Realize, realize_edge]

/-- A finite sequence of normalized pivot clearings stays in the subspace
and preserves any coordinate where every clearing row is zero. -/
theorem pivotClearFold_preserves_coordinate (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorAdd zeroVector action
      alphabet operation subspace initial code result length word fixed value : M}
    (hOmega : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (operationSpec : ∀ vector letter pivot row result, E vector vectors → E pivot domain → E row vectors →
      OrderedPairSpec E letter pivot row → (StepValue E operation vector letter result ↔
        PivotClear E scalars add zero action vectorAdd vector pivot row result))
    (pair : OrderedPairSpec E code length word)
    (fold : WordFold E w alphabet operation vectors initial code result)
    (initialSub : E initial subspace) (fixedIn : E fixed domain)
    (initialValue : EdgeSpec E initial fixed value)
    (letters : ∀ i letter, E i length → EdgeSpec E word i letter →
      ∃ pivot row, E pivot domain ∧ E row subspace ∧ OrderedPairSpec E letter pivot row ∧
        EdgeSpec E row pivot one ∧ EdgeSpec E row fixed zero) :
    E result subspace ∧ EdgeSpec E result fixed value := by
  apply (realize_stableAt E subspace fixed value result).mp
  apply wordFold_preserves_formula E model stableAt ![subspace, fixed, value] hOmega pair fold
    ((realize_stableAt E subspace fixed value initial).mpr ⟨initialSub, initialValue⟩)
  intro i state letter next hi stateIn wordEdge invariant operationStep
  obtain ⟨stateSub, stateValue⟩ := (realize_stableAt E subspace fixed value state).mp invariant
  obtain ⟨pivot, row, pivotIn, rowSub, letterPair, rowOne, rowZero⟩ := letters i letter hi wordEdge
  have clear := (operationSpec state letter pivot row next stateIn pivotIn (sub.subset row rowSub) letterPair).mp operationStep
  obtain ⟨nextSub, _, preserve⟩ :=
    pivotClear_normalized_properties E model field actionSpec pointwise sub pivotIn stateSub rowSub rowOne clear
  exact (realize_stableAt E subspace fixed value next).mpr
    ⟨nextSub, preserve fixed value fixedIn rowZero stateValue⟩





end OAI.PartitionConsistency.InternalWordFoldInvariant

end
