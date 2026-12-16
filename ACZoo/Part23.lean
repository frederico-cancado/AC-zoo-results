module

public import ACZoo.Part01
public import ACZoo.Part02
public import ACZoo.Part04
public import ACZoo.Part05
public import ACZoo.Part08
public import ACZoo.Part09
public import ACZoo.Part10
public import ACZoo.Part13
public import ACZoo.Part14
public import ACZoo.Part15
public import ACZoo.Part16
public import ACZoo.Part21
public import ACZoo.Part22

@[expose] public section

/- InternalBlockNormalizedFunctional · Frederico Cançado, CC BY 4.0. -/
section

/-! A normalized functional for disjoint block indicators. -/

namespace OAI.PartitionConsistency.InternalBlockNormalizedFunctional

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalLinearBasis InternalFields InternalFunctionVectorSpace
open InternalPointwiseLaws InternalScalarActionLaws InternalBlockIndicators InternalBlockIndependence
open InternalIndependentSubsets InternalIndependentFunctionalExtension InternalFixedFieldBasis InternalAdditiveFunctional

variable {M : Type*} (E : M → M → Prop)

/-- A supplied injective family of disjoint nonempty block indicators admits
an ambient normalized functional under the fixed-field basis hypothesis. -/
theorem block_indicators_have_normalized_functional (model : Models E ZF)
    {w domain indices blocks scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector
      actionProduct action alphabet vectorProduct vectorEval indicators : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (bases : BasesForField E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (indicatorInj : Realize E ![indicators, indices, vectors] (injection 0 1 2))
    (indicatorEdges : ∀ i vector, EdgeSpec E indicators i vector ↔ E i indices ∧
      ∃ block, EdgeSpec E blocks i block ∧ IndicatorSpec E domain zero one block vector)
    (blockSub : ∀ i block, E i indices → EdgeSpec E blocks i block → ∀ c, E c block → E c domain)
    (blockNonempty : ∀ i block, E i indices → EdgeSpec E blocks i block → ∃ c, E c block)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices → EdgeSpec E blocks i bi →
      EdgeSpec E blocks j bj → E c bi → E c bj → i = j) :
    ∃ hom, AdditiveFunctional E vectors scalars vectorAdd add hom ∧
      (∀ scalar x z value result, E scalar scalars → E x vectors → StepValue E action scalar x z →
        EdgeSpec E hom x value → EdgeSpec E hom z result → StepValue E mul scalar value result) ∧
      ∀ i block indicator, E i indices → EdgeSpec E blocks i block →
        IndicatorSpec E domain zero one block indicator → EdgeSpec E hom indicator one := by
  have injInfo := (realize_injection E ![indicators, indices, vectors] 0 1 2).mp indicatorInj
  have mapInfo := (realize_mapsTo E ![indicators, indices, vectors] 0 1 2).mp injInfo.1
  obtain ⟨image, imageSpec⟩ := exists_image E model mapInfo.1 (fun _ h => h)
  have independent : Independent E w scalars vectors image zero zeroVector alphabet vectorEval := by
    refine ⟨?_, ?_⟩
    · intro vector hv
      obtain ⟨i, hi, edge⟩ := (imageSpec vector).mp hv
      exact mapInfo.2 i vector hi edge
    · intro code coeff comb fold i c edge
      exact block_indicators_independent E model omegaSpec field full space.productCart space.actionMap addSpec actionSpec
        setup space.additiveGroup.1 zeroValues blocksGraph indicatorInj
        (fun a vector edge => ((indicatorEdges a vector).mp edge).2) blockSub blockNonempty disjoint imageSpec comb fold i c edge
  obtain ⟨hom, functional, scale, normalized⟩ :=
    independent_has_normalized_functional_of_bases E model omegaSpec field bases space setup independent
  refine ⟨hom, functional, scale, ?_⟩
  intro i block indicator hi hb hs
  have edge := (indicatorEdges i indicator).mpr ⟨hi, block, hb, hs⟩
  exact normalized indicator ((imageSpec indicator).mpr ⟨i, hi, edge⟩)

/-- Finite nonempty disjoint blocks have an ambient normalized functional. -/
theorem finite_blocks_have_normalized_functional (model : Models E ZF)
    {w domain indices blocks scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector
      actionProduct action alphabet vectorProduct vectorEval finiteVectors : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (bases : BasesForField E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (finiteSpace : ∀ f, E f finiteVectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ InternalFunctionSpaces.SupportSpec E domain zero f support)
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blockSub : ∀ i block, E i indices → EdgeSpec E blocks i block → ∀ c, E c block → E c domain)
    (blockFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockNonempty : ∀ i block, E i indices → EdgeSpec E blocks i block → ∃ c, E c block)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices → EdgeSpec E blocks i bi →
      EdgeSpec E blocks j bj → E c bi → E c bj → i = j) :
    ∃ hom, AdditiveFunctional E vectors scalars vectorAdd add hom ∧
      (∀ scalar x z value result, E scalar scalars → E x vectors → StepValue E action scalar x z →
        EdgeSpec E hom x value → EdgeSpec E hom z result → StepValue E mul scalar value result) ∧
      ∀ i block indicator, E i indices → EdgeSpec E blocks i block →
        IndicatorSpec E domain zero one block indicator → EdgeSpec E hom indicator one := by
  obtain ⟨indicators, inj, indicatorEdges⟩ := exists_blockIndicatorInjection E model
    field.scalarLaws.addGroup.1 field.scalarLaws.oneIn field.distinct.symm blocksGraph blockSub blockFinite blockNonempty disjoint finiteSpace
  have info := (realize_injection E ![indicators, indices, finiteVectors] 0 1 2).mp inj
  have map := (realize_mapsTo E ![indicators, indices, finiteVectors] 0 1 2).mp info.1
  have ambientInj : Realize E ![indicators, indices, vectors] (injection 0 1 2) :=
    (realize_injection E ![indicators, indices, vectors] 0 1 2).mpr
      ⟨(realize_mapsTo E ![indicators, indices, vectors] 0 1 2).mpr
        ⟨map.1, fun i vector hi edge => (full vector).mpr ((finiteSpace vector).mp (map.2 i vector hi edge)).1⟩, info.2⟩
  exact block_indicators_have_normalized_functional E model omegaSpec field bases space setup full addSpec actionSpec
    zeroValues blocksGraph ambientInj indicatorEdges blockSub blockNonempty disjoint




end OAI.PartitionConsistency.InternalBlockNormalizedFunctional

end

/- InternalBasisBlockSplitting · Frederico Cançado, CC BY 4.0. -/
section

/-! Linear splitting from the fixed-field basis hypothesis. -/

namespace OAI.PartitionConsistency.InternalBasisBlockSplitting

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFields InternalPointwiseLaws
open InternalScalarActionLaws InternalLinearBasis InternalFunctionVectorSpace InternalBlockIndicators
open InternalConditionalLinearSplitting InternalBlockNormalizedFunctional InternalBlockRetraction InternalWeightedBlockAdditivity

variable {M : Type*} (E : M → M → Prop)

theorem exists_linearSplitting_of_bases (model : Models E ZF)
    {w domain indices blocks scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector
      units vectorProduct vectorAction alphabet evalProduct eval big small bigSquare smallSquare bigAdd smallAdd bigZero smallZero
      bigProduct smallProduct bigAction smallAction : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars scalarSquare add mul zero one)
    (bases : InternalFixedFieldBasis.BasesForField E scalars scalarSquare add mul zero one)
    (vectorSpace : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector vectorProduct vectorAction)
    (setup : CombinationSetup E scalars vectors vectorAdd vectorAction alphabet evalProduct eval)
    (vectorActionSpec : ActionSpec E domain scalars vectors mul vectorAction)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (bigSpace : ∀ f, E f big ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (smallSpace : ∀ f, E f small ↔ Realize E ![f, indices, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E indices zero f support)
    (bigGroup : GroupTable E big bigSquare bigAdd bigZero)
    (smallGroup : GroupTable E small smallSquare smallAdd smallZero)
    (bigAddSpec : PointwiseSpec E domain scalars big add bigAdd)
    (smallAddSpec : PointwiseSpec E indices scalars small add smallAdd)
    (bigActionSpec : ActionSpec E domain scalars big mul bigAction)
    (smallActionSpec : ActionSpec E indices scalars small mul smallAction)
    (bigCart : Realize E ![bigProduct, scalars, big] (cartesian 0 1 2))
    (smallCart : Realize E ![smallProduct, scalars, small] (cartesian 0 1 2))
    (bigActionMap : Realize E ![bigAction, bigProduct, big] (mapsTo 0 1 2))
    (smallActionMap : Realize E ![smallAction, smallProduct, small] (mapsTo 0 1 2))
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blocksFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blocksNonempty : ∀ i block, E i indices → EdgeSpec E blocks i block → ∃ c, E c block)
    (blocksSubset : ∀ i block c, E i indices → EdgeSpec E blocks i block → E c block → E c domain)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (unitsMap : Realize E ![units, domain, vectors] (mapsTo 0 1 2))
    (unitValues : ∀ c unit, EdgeSpec E units c unit → ∀ target a,
      EdgeSpec E unit target a ↔ E target domain ∧
        ((target = c ∧ a = one) ∨ (target ≠ c ∧ a = zero)))
    : ∃ expand retract,
      LinearBetween E scalars small big smallAdd bigAdd smallAction bigAction expand ∧
      LinearBetween E scalars big small bigAdd smallAdd bigAction smallAction retract ∧
      ∀ source expanded result, E source small → EdgeSpec E expand source expanded →
        EdgeSpec E retract expanded result → result = source := by
  obtain ⟨hom, functional, _, indicatorOne⟩ := finite_blocks_have_normalized_functional E model omegaSpec field bases
    vectorSpace setup full bigSpace pointwise vectorActionSpec zeroValues blocksGraph (fun i b hi hb c hc => blocksSubset i b c hi hb hc) blocksFinite blocksNonempty disjoint
  exact exists_conditionalLinearSplitting E model omegaSpec field vectorSpace.additiveGroup full pointwise bigSpace smallSpace
    bigGroup smallGroup bigAddSpec smallAddSpec bigActionSpec smallActionSpec bigCart smallCart bigActionMap smallActionMap
    blocksGraph blocksFinite blocksSubset disjoint unitsMap unitValues functional indicatorOne



end OAI.PartitionConsistency.InternalBasisBlockSplitting

end

/- InternalConstructedBlockSplittingWithSpecs · Frederico Cançado, CC BY 4.0. -/
section

/-! Constructed block splitting under fixed-field bases. -/

namespace OAI.PartitionConsistency.InternalConstructedBlockSplittingWithSpecs

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFields InternalPointwiseLaws
open InternalScalarActionLaws InternalLinearBasis InternalFunctionVectorSpace InternalFunctionVectorSpaceSpecs
open InternalCoordinateFamily InternalBasisBlockSplitting InternalWeightedBlockAdditivity
open InternalFixedFieldBasis

variable {M : Type*} (E : M → M → Prop)

/-- Construct both finite-support vector spaces and the linear retraction
for a supplied family of disjoint nonempty finite blocks. -/
theorem exists_constructedBlockSplitting_withSpecs (model : Models E ZF)
    {w domain indices blocks scalars scalarSquare add mul zero one : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (bases : BasesForField E scalars scalarSquare add mul zero one)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blocksFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blocksNonempty : ∀ i block, E i indices → EdgeSpec E blocks i block → ∃ c, E c block)
    (blocksSubset : ∀ i block c, E i indices → EdgeSpec E blocks i block → E c block → E c domain)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j) :
    ∃ big bigSquare bigAdd bigZero bigProduct bigAction small smallSquare smallAdd smallZero smallProduct smallAction expand retract,
      VectorSpaceTable E scalars add mul zero one big bigSquare bigAdd bigZero bigProduct bigAction ∧
      VectorSpaceTable E scalars add mul zero one small smallSquare smallAdd smallZero smallProduct smallAction ∧
      (∀ f, E f big ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) ∧
      (∀ f, E f small ↔ Realize E ![f, indices, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E indices zero f support) ∧
      PointwiseSpec E domain scalars big add bigAdd ∧
      ActionSpec E domain scalars big mul bigAction ∧
      PointwiseSpec E indices scalars small add smallAdd ∧
      ActionSpec E indices scalars small mul smallAction ∧
      LinearBetween E scalars small big smallAdd bigAdd smallAction bigAction expand ∧
      LinearBetween E scalars big small bigAdd smallAdd bigAction smallAction retract ∧
      ∀ source expanded result, E source small → EdgeSpec E expand source expanded →
        EdgeSpec E retract expanded result → result = source := by
  obtain ⟨vectors, vectorSquare, vectorAdd, zeroVector, vectorProduct, vectorAction,
    vectorSpace, full, zeroValues, pointwise, vectorActionSpec⟩ :=
    exists_productVectorSpaceWithZeroSpec E model (domain := domain) field.scalarLaws
  obtain ⟨big, bigSquare, bigAdd, bigZero, bigProduct, bigAction, bigSpaceLaws, bigSpace, _, bigAddSpec, bigActionSpec⟩ :=
    exists_finiteSupportVectorSpaceWithSpecs E model (domain := domain) field.scalarLaws
  obtain ⟨small, smallSquare, smallAdd, smallZero, smallProduct, smallAction, smallSpaceLaws, smallSpace, _, smallAddSpec, smallActionSpec⟩ :=
    exists_finiteSupportVectorSpaceWithSpecs E model (domain := indices) field.scalarLaws
  have vectorCart : Realize E ![vectorSquare, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E _ 0 1 2).mpr ((realize_cartesian E ![vectorSquare, vectors] 0 1 1).mp vectorSpace.additiveGroup.2.1)
  obtain ⟨alphabet, evalProduct, eval, setup⟩ := exists_combinationSetup E model vectorSpace.productCart vectorSpace.actionMap
    vectorCart vectorSpace.additiveGroup.2.2.1
  obtain ⟨units, unitInj, unitEdges⟩ := exists_coordinateUnitFamily E model field.scalarLaws.addGroup.1
    field.scalarLaws.oneIn field.distinct.symm full
  have unitsMap := ((realize_injection E ![units, domain, vectors] 0 1 2).mp unitInj).1
  have unitValues (c unit : M) (edge : EdgeSpec E units c unit) (target a : M) :
      EdgeSpec E unit target a ↔ E target domain ∧ ((target = c ∧ a = one) ∨ (target ≠ c ∧ a = zero)) :=
    ((unitEdges c unit).mp edge).2.2 target a
  obtain ⟨expand, retract, expandLinear, retractLinear, composite⟩ :=
    exists_linearSplitting_of_bases E model omegaSpec field bases vectorSpace setup vectorActionSpec zeroValues full pointwise
      bigSpace smallSpace bigSpaceLaws.additiveGroup smallSpaceLaws.additiveGroup bigAddSpec smallAddSpec
      bigActionSpec smallActionSpec bigSpaceLaws.productCart smallSpaceLaws.productCart bigSpaceLaws.actionMap smallSpaceLaws.actionMap
      blocksGraph blocksFinite blocksNonempty blocksSubset disjoint unitsMap unitValues
  exact ⟨big, bigSquare, bigAdd, bigZero, bigProduct, bigAction, small, smallSquare, smallAdd, smallZero, smallProduct, smallAction,
    expand, retract, bigSpaceLaws, smallSpaceLaws, bigSpace, smallSpace, bigAddSpec, bigActionSpec, smallAddSpec, smallActionSpec,
    expandLinear, retractLinear, composite⟩



end OAI.PartitionConsistency.InternalConstructedBlockSplittingWithSpecs

end

/- InternalProductBasisIsomorphism · Frederico Cançado, CC BY 4.0. -/
section

/-! Retain the product basis through padding, allocation and block splitting. -/

namespace OAI.PartitionConsistency.InternalProductBasisIsomorphism

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteSets InternalCardinalMinima InternalHartogs InternalHartogsInitial
open InternalFunctionSpaces InternalFunctionVectorSpace InternalLinearBasis InternalBasisCoordinates
open InternalPointwiseLaws InternalScalarActionLaws InternalFixedFieldBasis InternalFiniteOrdinalTypes
open InternalConstructedProductData InternalPaddedCharacterCodes InternalProductAssociativity
open InternalProposalAllocationLanguage InternalCountableWellOrders InternalConstructedBlockSplittingWithSpecs
open InternalBasisCoordinateIsomorphism
open InternalWeightedBlockAdditivity

variable {M : Type*} (E : M → M → Prop)

/-- From the encoded fixed-field basis principle, construct a product with
an encoded basis, disjoint allocated blocks in that basis, and the induced
finite-support splitting for an ordinal-subset character family. -/
theorem bases_productBasis_with_coordinateIsomorphism (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one indices characters : M}
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (ordinalIndices : Realize E ![indices] (ordinal 0))
    (charactersSub : ∀ c, E c characters → ∀ i, E i c → E i indices) :
    ∃ w padded codeOrdinal codes codeGraph theta domain vectors square add zero product action alphabet evalProduct eval basis allocation
      big bigSquare bigAdd bigZero bigProduct bigAction small smallSquare smallAdd smallZero smallProduct smallAction expand retract coordinate inverse,
      Realize E ![w] (omega 0) ∧
      Realize E ![padded, characters, w] (cartesian 0 1 2) ∧
      Realize E ![codeOrdinal] (ordinal 0) ∧
      (∀ c, E c codes → ∀ i, E i c → E i codeOrdinal) ∧
      Realize E ![codeGraph, padded, codes] (injection 0 1 2) ∧
      Realize E ![codeGraph, padded, codes] (surjection 0 1 2) ∧
      Realize E ![domain, codes, theta] (cartesian 0 1 2) ∧
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action ∧
      CombinationSetup E scalars vectors add action alphabet evalProduct eval ∧
      BasisSpec E w scalars vectors basis scalarZero zero alphabet eval ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
      PointwiseSpec E domain scalars vectors scalarAdd add ∧ ActionSpec E domain scalars vectors scalarMul action ∧
      Realize E ![allocation, characters] (functionOn 0 1) ∧
      (∀ c set, E c characters → EdgeSpec E allocation c set →
        Realize E ![set] finiteFormula ∧ (∃ b, E b set) ∧ ∀ b, E b set → E b basis) ∧
      (∀ a b as bs x, E a characters → E b characters → EdgeSpec E allocation a as →
        EdgeSpec E allocation b bs → E x as → E x bs → a = b) ∧
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one big bigSquare bigAdd bigZero bigProduct bigAction ∧
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one small smallSquare smallAdd smallZero smallProduct smallAction ∧
      (∀ f, E f big ↔ Realize E ![f, basis, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero f support) ∧
      (∀ f, E f small ↔ Realize E ![f, characters, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E characters scalarZero f support) ∧
      PointwiseSpec E characters scalars small scalarAdd smallAdd ∧
      ActionSpec E characters scalars small scalarMul smallAction ∧
      Realize E ![coordinate, vectors, big] (injection 0 1 2) ∧
      Realize E ![coordinate, vectors, big] (surjection 0 1 2) ∧
      LinearBetween E scalars vectors big add bigAdd action bigAction coordinate ∧
      LinearBetween E scalars big vectors bigAdd add bigAction action inverse ∧
      (∀ graph vector, EdgeSpec E inverse graph vector ↔ E graph big ∧ E vector vectors ∧
        EdgeSpec E coordinate vector graph) ∧
      LinearBetween E scalars small big smallAdd bigAdd smallAction bigAction expand ∧
      LinearBetween E scalars big small bigAdd smallAdd bigAction smallAction retract ∧
      ∀ source expanded result, E source small → EdgeSpec E expand source expanded →
        EdgeSpec E retract expanded result → result = source := by
  obtain ⟨w, wInductive, wLeast⟩ := exists_omega E model
  have hw := (realize_omega E ![w] 0).mpr ⟨wInductive, wLeast⟩
  obtain ⟨padded, paddedCart⟩ := exists_cartesian E model characters w
  obtain ⟨codeOrdinal, codes, codeGraph, codeOrdinalSpec, codesSub, codeInj, codeSurj⟩ :=
    exists_ordinalCodedPadding E model hw ordinalIndices charactersSub paddedCart
  obtain ⟨otherW, theta, characterFinite, hartogsTarget, bound, basis, eligibles, priorities, runs,
    domain, vectors, square, add, zero, product, action, alphabet, evalProduct, eval, characterFiniteSpec, otherOmega,
    hartogsProduct, hartogs, characterHartogs, coordinateProduct, space, setup, basisSpec, full, addSpec, actionSpec,
    eligiblesOn, prioritiesOn, runsOn, priorityOrder, good⟩ :=
    bases_construct_uniformCharacterHartogs_withProductData E model field bases codeOrdinalSpec codesSub
  have sameW := omega_unique E model otherOmega hw
  subst otherW
  obtain ⟨ownerTarget, ownerProduct⟩ := exists_cartesian E model codes w
  obtain ⟨outer, outerCart⟩ := exists_cartesian E model padded w
  have absorbsPadded := omegaProduct_absorbs_omega E model hw paddedCart outerCart
  have absorbsCodes := absorption_of_bijection E model codeInj codeSurj outerCart ownerProduct absorbsPadded
  have ownerHartogs := characterHartogs_of_absorption E model hw ownerProduct characterHartogs absorbsCodes
  obtain ⟨allocatedCodes, allocatedOn, allocatedProps, allocatedDisjoint⟩ :=
    allocation_of_uniformRuns E model hw codeOrdinalSpec codesSub ownerProduct ownerHartogs runsOn
      (fun c graph hc edge => (good c graph hc edge).1) eligiblesOn prioritiesOn priorityOrder
      (fun c graph i set hc edge hi be => (good c graph hc edge).2 i set hi be)
  obtain ⟨zeroTag, zeroIn, _⟩ := ((realize_omega E ![w] 0).mp hw).1.1
  obtain ⟨swapped, swappedCart⟩ := exists_cartesian E model w characters
  have intoPadded : Injects E characters padded :=
    injects_trans E model (injects_right_factor E model swappedCart zeroIn)
      (product_injects_swapped E model swappedCart paddedCart)
  obtain ⟨indexMap, indexInj⟩ := injects_trans E model intoPadded ⟨codeGraph, codeInj⟩
  obtain ⟨allocation, allocOn, props, disjoint⟩ :=
    allocation_pullback E model indexInj allocatedOn allocatedProps allocatedDisjoint
  obtain ⟨big, bigSquare, bigAdd, bigZero, bigProduct, bigAction, small, smallSquare, smallAdd, smallZero,
    smallProduct, smallAction, expand, retract, bigLaws, smallLaws, bigSpace, smallSpace, bigAddSpec, bigActionSpec, smallAddSpec, smallActionSpec,
    expandLinear, retractLinear, composite⟩ :=
    exists_constructedBlockSplitting_withSpecs E model hw field bases allocOn
      (fun i b hi hb => (props i b hi hb).1) (fun i b hi hb => (props i b hi hb).2.1)
      (fun i b c hi hb hc => (props i b hi hb).2.2 c hc) disjoint
  obtain ⟨coordinate, inverse, coordInj, coordSurj, _, _, coordLinear, inverseLinear, _, inverseSpec⟩ :=
    exists_basisCoordinateLinearIsomorphism E model hw field space setup basisSpec bigSpace bigAddSpec bigActionSpec
  exact ⟨w, padded, codeOrdinal, codes, codeGraph, theta, domain, vectors, square, add, zero, product, action,
    alphabet, evalProduct, eval, basis, allocation, big, bigSquare, bigAdd, bigZero, bigProduct, bigAction,
    small, smallSquare, smallAdd, smallZero, smallProduct, smallAction, expand, retract, coordinate, inverse, hw, paddedCart,
    codeOrdinalSpec, codesSub, codeInj, codeSurj, coordinateProduct, space, setup, basisSpec, full, addSpec, actionSpec,
    allocOn, props, disjoint, bigLaws, smallLaws, bigSpace, smallSpace, smallAddSpec, smallActionSpec, coordInj, coordSurj, coordLinear, inverseLinear, inverseSpec,
    expandLinear, retractLinear, composite⟩



end OAI.PartitionConsistency.InternalProductBasisIsomorphism

end

/- InternalProductCharacterRetraction · Frederico Cançado, CC BY 4.0. -/
section

/-! The finite-support character space is a direct summand of the product. -/

namespace OAI.PartitionConsistency.InternalProductCharacterRetraction

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionSpaces InternalFunctionVectorSpace InternalLinearBasis InternalBasisCoordinates
open InternalPointwiseLaws InternalScalarActionLaws InternalFixedFieldBasis InternalWeightedBlockAdditivity
open InternalBasisCoordinateIsomorphism InternalProductBasisIsomorphism

variable {M : Type*} (E : M → M → Prop)

/-- Under encoded fixed-field bases, the finite-support space on any family
of ordinal subsets is a linear retract of a constructed function product. -/
theorem bases_characterSpace_retracts_from_product (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one indices characters : M}
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (ordinalIndices : Realize E ![indices] (ordinal 0))
    (charactersSub : ∀ c, E c characters → ∀ i, E i c → E i indices) :
    ∃ w domain vectors square add zero product action basis alphabet evalProduct eval
      small smallSquare smallAdd smallZero smallProduct smallAction embed retract,
      Realize E ![w] (omega 0) ∧
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action ∧
      CombinationSetup E scalars vectors add action alphabet evalProduct eval ∧
      BasisSpec E w scalars vectors basis scalarZero zero alphabet eval ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
      PointwiseSpec E domain scalars vectors scalarAdd add ∧ ActionSpec E domain scalars vectors scalarMul action ∧
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one small smallSquare smallAdd smallZero smallProduct smallAction ∧
      (∀ f, E f small ↔ Realize E ![f, characters, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E characters scalarZero f support) ∧
      PointwiseSpec E characters scalars small scalarAdd smallAdd ∧
      ActionSpec E characters scalars small scalarMul smallAction ∧
      LinearBetween E scalars small vectors smallAdd add smallAction action embed ∧
      LinearBetween E scalars vectors small add smallAdd action smallAction retract ∧
      ∀ source embedded result, E source small → EdgeSpec E embed source embedded →
        EdgeSpec E retract embedded result → result = source := by
  obtain ⟨w, padded, codeOrdinal, codes, codeGraph, theta, domain, vectors, square, add, zero, product, action,
    alphabet, evalProduct, eval, basis, allocation, big, bigSquare, bigAdd, bigZero, bigProduct, bigAction,
    small, smallSquare, smallAdd, smallZero, smallProduct, smallAction, expand, oldRetract, coordinate, inverse,
    hw, paddedCart, codeOrdinalSpec, codesSub, codeInj, codeSurj, coordinateProduct, space, setup, basisSpec,
    full, addSpec, actionSpec, allocOn, props, disjoint, bigLaws, smallLaws, bigSpace, smallSpace,
    smallAddSpec, smallActionSpec, coordInj, coordSurj, coordLinear, inverseLinear, inverseSpec, expandLinear, oldRetractLinear, composite⟩ :=
    bases_productBasis_with_coordinateIsomorphism E model field bases ordinalIndices charactersSub
  obtain ⟨embed, embedLinear, embedSpec⟩ := linearBetween_compose E model bigLaws expandLinear inverseLinear
  obtain ⟨retract, retractLinear, retractSpec⟩ := linearBetween_compose E model bigLaws coordLinear oldRetractLinear
  have coordOn := ((realize_mapsTo E ![coordinate, vectors, big] 0 1 2).mp coordLinear.1).1
  refine ⟨w, domain, vectors, square, add, zero, product, action, basis, alphabet, evalProduct, eval,
    small, smallSquare, smallAdd, smallZero, smallProduct, smallAction, embed, retract,
    hw, space, setup, basisSpec, full, addSpec, actionSpec, smallLaws, smallSpace, smallAddSpec, smallActionSpec, embedLinear, retractLinear, ?_⟩
  intro source embedded result sourceIn embedEdge retractEdge
  obtain ⟨_, middle, expanded, inverseEdge⟩ := (embedSpec source embedded).mp embedEdge
  obtain ⟨embeddedIn, other, coordinateEdge, retracted⟩ := (retractSpec embedded result).mp retractEdge
  have inverseData := (inverseSpec middle embedded).mp inverseEdge
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![coordinate, vectors] 0 1).mp coordOn).2 embedded embeddedIn
  have same := (unique middle inverseData.2.2).trans (unique other coordinateEdge).symm
  subst other
  exact composite source middle result sourceIn expanded retracted



end OAI.PartitionConsistency.InternalProductCharacterRetraction

end

/- InternalRetractMapExtension · Frederico Cançado, CC BY 4.0. -/
section

/-! Linear retracts of products inherit extension from the basis hypothesis. -/

namespace OAI.PartitionConsistency.InternalRetractMapExtension

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalFunctionSpaces InternalFunctionVectorSpace InternalFields InternalFixedFieldBasis
open InternalPointwiseLaws InternalScalarActionLaws InternalSubspaceCosets InternalWeightedBlockAdditivity
open InternalBasisCoordinateIsomorphism InternalProductMapExtension InternalProductCharacterRetraction
open InternalHeterogeneousActions InternalBasisNonzero InternalCharacterMasks

variable {M : Type*} (E : M → M → Prop)

/-- The zero vector of a pointwise function product is the constant-zero graph. -/
theorem product_zero_spec (model : Models E ZF)
    {domain scalars scalarSquare scalarAdd scalarMul scalarZero one
      products productSquare productAdd productZero productProduct productAction : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      products productSquare productAdd productZero productProduct productAction)
    (full : ∀ f, E f products ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (actionSpec : ActionSpec E domain scalars products scalarMul productAction) :
    ∀ x y, EdgeSpec E productZero x y ↔ E x domain ∧ y = scalarZero := by
  obtain ⟨finiteSpace, finiteSpec⟩ := exists_finitelySupportedSpace E model domain scalars scalarZero
  obtain ⟨constant, constantIn, constantValues⟩ := exists_zeroVector E model field.scalarLaws.addGroup.1 finiteSpec
  have constantProduct : E constant products := (full constant).mpr ((finiteSpec constant).mp constantIn).1
  obtain ⟨result, ⟨_, step⟩, _⟩ := existsUnique_heterogeneousStepValue E model
    space.productCart space.actionMap field.scalarLaws.addGroup.1 space.additiveGroup.1
  have eqZero := zeroScalar_action E model field space space.additiveGroup.1 step
  have eqConstant := zero_smul_product E model field space.productCart space.actionMap actionSpec
    space.additiveGroup.1 constantProduct constantValues step
  have eq : productZero = constant := eqZero.symm.trans eqConstant
  exact eq.symm ▸ constantValues

/-- A linear retract of a full function product has the same extension
property as the product, assuming the encoded basis principle. -/
theorem bases_extend_linearMap_to_retract (model : Models E ZF)
    {w domain scalars scalarSquare scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction values
      small smallSquare smallAdd smallZero smallProduct smallAction
      products productSquare productAdd productZero productProduct productAction hom embed retract : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (baseSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction)
    (sub : SubspaceClosure E scalars base baseAdd baseZero baseAction values)
    (smallSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      small smallSquare smallAdd smallZero smallProduct smallAction)
    (productSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      products productSquare productAdd productZero productProduct productAction)
    (productFull : ∀ f, E f products ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (productAddSpec : PointwiseSpec E domain scalars products scalarAdd productAdd)
    (productActionSpec : ActionSpec E domain scalars products scalarMul productAction)
    (homLinear : LinearBetween E scalars values small baseAdd smallAdd baseAction smallAction hom)
    (embedLinear : LinearBetween E scalars small products smallAdd productAdd smallAction productAction embed)
    (retractLinear : LinearBetween E scalars products small productAdd smallAdd productAction smallAction retract)
    (retraction : ∀ source embedded result, E source small → EdgeSpec E embed source embedded →
      EdgeSpec E retract embedded result → result = source) :
    ∃ extension, LinearBetween E scalars base small baseAdd smallAdd baseAction smallAction extension ∧
      ∀ x y, E x values → EdgeSpec E hom x y → EdgeSpec E extension x y := by
  have zeroSpec := product_zero_spec E model field productSpace productFull productActionSpec
  obtain ⟨composite, compositeLinear, compositeSpec⟩ :=
    linearBetween_compose E model smallSpace homLinear embedLinear
  obtain ⟨productExtension, extensionLinear, extensionAgreement⟩ :=
    bases_extend_linearMap_to_product E model omegaSpec field bases baseSpace sub productSpace productFull
      productAddSpec productActionSpec zeroSpec compositeLinear
  obtain ⟨extension, linear, extensionSpec⟩ :=
    linearBetween_compose E model productSpace extensionLinear retractLinear
  refine ⟨extension, linear, ?_⟩
  intro x y hx edge
  have homInfo := (realize_mapsTo E ![hom, values, small] 0 1 2).mp homLinear.1
  have yIn := homInfo.2 x y hx edge
  have embedInfo := (realize_mapsTo E ![embed, small, products] 0 1 2).mp embedLinear.1
  obtain ⟨p, ep, _⟩ := ((realize_functionOn E ![embed, small] 0 1).mp embedInfo.1).2 y yIn
  have pIn := embedInfo.2 y p yIn ep
  have originalEdge := (compositeSpec x p).mpr ⟨hx, y, edge, ep⟩
  have extensionEdge := extensionAgreement x p hx originalEdge
  have retractInfo := (realize_mapsTo E ![retract, products, small] 0 1 2).mp retractLinear.1
  obtain ⟨result, re, _⟩ := ((realize_functionOn E ![retract, products] 0 1).mp retractInfo.1).2 p pIn
  have eq := retraction y p result yIn ep re
  subst result
  exact (extensionSpec x y).mpr ⟨sub.subset x hx, p, extensionEdge, re⟩

/-- Under encoded bases, the finitely supported space on a family of ordinal
subsets has the linear extension property for all internal subspaces. -/
theorem bases_characterSpace_has_extension_property (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one indices characters : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (ordinalIndices : Realize E ![indices] (ordinal 0))
    (charactersSub : ∀ c, E c characters → ∀ i, E i c → E i indices) :
    ∃ small smallSquare smallAdd smallZero smallProduct smallAction,
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
        small smallSquare smallAdd smallZero smallProduct smallAction ∧
      (∀ f, E f small ↔ Realize E ![f, characters, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E characters scalarZero f support) ∧
      PointwiseSpec E characters scalars small scalarAdd smallAdd ∧
      ActionSpec E characters scalars small scalarMul smallAction ∧
      ∀ base baseSquare baseAdd baseZero baseProduct baseAction values hom,
        VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
          base baseSquare baseAdd baseZero baseProduct baseAction →
        SubspaceClosure E scalars base baseAdd baseZero baseAction values →
        LinearBetween E scalars values small baseAdd smallAdd baseAction smallAction hom →
        ∃ extension, LinearBetween E scalars base small baseAdd smallAdd baseAction smallAction extension ∧
          ∀ x y, E x values → EdgeSpec E hom x y → EdgeSpec E extension x y := by
  obtain ⟨w, domain, products, productSquare, productAdd, productZero, productProduct, productAction,
    basis, alphabet, evalProduct, eval, small, smallSquare, smallAdd, smallZero, smallProduct, smallAction,
    embed, retract, hw, productSpace, setup, basisSpec, full, addSpec, actionSpec, smallSpace, finite,
    smallAddSpec, smallActionSpec, embedLinear, retractLinear, retraction⟩ :=
    bases_characterSpace_retracts_from_product E model field bases ordinalIndices charactersSub
  refine ⟨small, smallSquare, smallAdd, smallZero, smallProduct, smallAction, smallSpace, finite, smallAddSpec, smallActionSpec, ?_⟩
  intro base baseSquare baseAdd baseZero baseProduct baseAction values hom baseSpace sub homLinear
  exact bases_extend_linearMap_to_retract E model hw field bases baseSpace sub smallSpace productSpace
    full addSpec actionSpec homLinear embedLinear retractLinear retraction

end OAI.PartitionConsistency.InternalRetractMapExtension

end

/- InternalPointwiseTableUniqueness · Frederico Cançado, CC BY 4.0. -/
section

/-! Pointwise specifications uniquely determine internal operation graphs. -/

namespace OAI.PartitionConsistency.InternalPointwiseTableUniqueness

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalPointwiseLaws InternalPointwiseOperations InternalScalarActionLaws

variable {M : Type*} (E : M → M → Prop)

/-- Binary operation graphs on the same Cartesian product are equal when
all their internal step values agree. -/
theorem operation_eq_of_steps (model : Models E ZF)
    {left right output squareA squareB opA opB : M}
    (cartA : Realize E ![squareA, left, right] (cartesian 0 1 2))
    (cartB : Realize E ![squareB, left, right] (cartesian 0 1 2))
    (mapsA : Realize E ![opA, squareA, output] (mapsTo 0 1 2))
    (mapsB : Realize E ![opB, squareB, output] (mapsTo 0 1 2))
    (same : ∀ x y result, E x left → E y right →
      (StepValue E opA x y result ↔ StepValue E opB x y result)) : opA = opB := by
  have squareEq : squareB = squareA := model_extensionality E model fun p =>
    (((realize_cartesian E ![squareB, left, right] 0 1 2).mp cartB p).trans
      ((realize_cartesian E ![squareA, left, right] 0 1 2).mp cartA p).symm)
  subst squareB
  have onA := ((realize_mapsTo E ![opA, squareA, output] 0 1 2).mp mapsA).1
  have onB := ((realize_mapsTo E ![opB, squareA, output] 0 1 2).mp mapsB).1
  apply graph_eq_of_edges E model onA onB
  intro pair result
  constructor <;> intro edge
  all_goals
    have hp : E pair squareA := by
      first | exact edge_mem_domain E onA edge | exact edge_mem_domain E onB edge
    obtain ⟨x, y, hx, hy, ordered⟩ :=
      ((realize_cartesian E ![squareA, left, right] 0 1 2).mp cartA pair).mp hp
    first
    | have step : StepValue E opB x y result := (same x y result hx hy).mp ⟨pair, ordered, edge⟩
      obtain ⟨other, otherPair, otherEdge⟩ := step
      have eq := orderedPair_unique E model otherPair ordered
      exact eq ▸ otherEdge
    | have step : StepValue E opA x y result := (same x y result hx hy).mpr ⟨pair, ordered, edge⟩
      obtain ⟨other, otherPair, otherEdge⟩ := step
      have eq := orderedPair_unique E model otherPair ordered
      exact eq ▸ otherEdge

/-- A pointwise operation table is determined by its scalar operation and
its common function carrier. -/
theorem pointwiseOperation_unique (model : Models E ZF)
    {domain scalars vectors scalarOp squareA squareB opA opB : M}
    (cartA : Realize E ![squareA, vectors, vectors] (cartesian 0 1 2))
    (cartB : Realize E ![squareB, vectors, vectors] (cartesian 0 1 2))
    (mapsA : Realize E ![opA, squareA, vectors] (mapsTo 0 1 2))
    (mapsB : Realize E ![opB, squareB, vectors] (mapsTo 0 1 2))
    (specA : PointwiseSpec E domain scalars vectors scalarOp opA)
    (specB : PointwiseSpec E domain scalars vectors scalarOp opB) : opA = opB := by
  apply operation_eq_of_steps E model cartA cartB mapsA mapsB
  intro x y result hx hy
  exact (specA.2 x y result hx hy).trans (specB.2 x y result hx hy).symm

/-- A pointwise scalar-action table is determined by its scalar operation
and its common function carrier. -/
theorem pointwiseAction_unique (model : Models E ZF)
    {domain scalars vectors scalarOp productA productB actionA actionB : M}
    (cartA : Realize E ![productA, scalars, vectors] (cartesian 0 1 2))
    (cartB : Realize E ![productB, scalars, vectors] (cartesian 0 1 2))
    (mapsA : Realize E ![actionA, productA, vectors] (mapsTo 0 1 2))
    (mapsB : Realize E ![actionB, productB, vectors] (mapsTo 0 1 2))
    (specA : ActionSpec E domain scalars vectors scalarOp actionA)
    (specB : ActionSpec E domain scalars vectors scalarOp actionB) : actionA = actionB := by
  apply operation_eq_of_steps E model cartA cartB mapsA mapsB
  intro x y result hx hy
  exact (specA.2 x y result hx hy).trans (specB.2 x y result hx hy).symm

end OAI.PartitionConsistency.InternalPointwiseTableUniqueness

end

/- InternalCodedFiniteSpaceInjective · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite-support spaces on ordinal-powerset-coded sets have extension. -/

namespace OAI.PartitionConsistency.InternalCodedFiniteSpaceInjective

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionSpaces InternalFunctionVectorSpace InternalFields InternalFixedFieldBasis
open InternalPointwiseLaws InternalScalarActionLaws InternalSubspaceCosets InternalWeightedBlockAdditivity
open InternalBasisCoordinateIsomorphism InternalRetractMapExtension InternalConstructedBlockSplittingWithSpecs
open InternalPointwiseTableUniqueness InternalFiniteSingletonMap InternalOwnerHartogs InternalProductAssociativity
open InternalCodedSections InternalPowerSets

variable {M : Type*} (E : M → M → Prop)

/-- Under encoded fixed-field bases, the finite-support space on any set
injecting into an ordinal powerset has the linear extension property. -/
theorem bases_codedFiniteSpace_has_extension_property (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one basis : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (coding : CodedByOrdinalPowerset E basis) :
    ∃ small smallSquare smallAdd smallZero smallProduct smallAction,
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
        small smallSquare smallAdd smallZero smallProduct smallAction ∧
      (∀ f, E f small ↔ Realize E ![f, basis, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero f support) ∧
      PointwiseSpec E basis scalars small scalarAdd smallAdd ∧
      ActionSpec E basis scalars small scalarMul smallAction ∧
      ∀ base baseSquare baseAdd baseZero baseProduct baseAction values hom,
        VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
          base baseSquare baseAdd baseZero baseProduct baseAction →
        SubspaceClosure E scalars base baseAdd baseZero baseAction values →
        LinearBetween E scalars values small baseAdd smallAdd baseAction smallAction hom →
        ∃ extension, LinearBetween E scalars base small baseAdd smallAdd baseAction smallAction extension ∧
          ∀ x y, E x values → EdgeSpec E hom x y → EdgeSpec E extension x y := by
  obtain ⟨ordinal, power, code, ordinalSpec, powerSpec, codeInj⟩ := coding
  have powerSub (c : M) (hc : E c power) : ∀ i, E i c → E i ordinal := (powerSpec c).mp hc
  obtain ⟨injectiveSpace, injectiveSquare, injectiveAdd, injectiveZero, injectiveProduct, injectiveAction,
    injectiveLaws, injectiveFinite, injectiveAddSpec, injectiveActionSpec, extensionProperty⟩ :=
    bases_characterSpace_has_extension_property E model field bases ordinalSpec powerSub
  obtain ⟨finiteSets, finiteSetsSpec⟩ := exists_finiteSubsetSet E model power
  obtain ⟨singletons, singletonMap, singletonEdges⟩ := exists_finiteSingletonMap E model finiteSetsSpec
  have singletonOn := ((realize_mapsTo E ![singletons, power, finiteSets] 0 1 2).mp singletonMap).1
  have singletonProps (x set : M) (hx : E x power) (edge : EdgeSpec E singletons x set) :
      Realize E ![set] finiteFormula ∧ (∃ c, E c set) ∧ ∀ c, E c set → E c power := by
    have setIn := ((realize_mapsTo E ![singletons, power, finiteSets] 0 1 2).mp singletonMap).2 x set hx edge
    have spec := (singletonEdges x set).mp edge
    exact ⟨((finiteSetsSpec set).mp setIn).2, ⟨x, (spec.2 x).mpr rfl⟩,
      ((finiteSetsSpec set).mp setIn).1⟩
  have singletonDisjoint (x y xs ys c : M) (hx : E x power) (hy : E y power)
      (ex : EdgeSpec E singletons x xs) (ey : EdgeSpec E singletons y ys)
      (cx : E c xs) (cy : E c ys) : x = y := by
    have ex' := ((singletonEdges x xs).mp ex).2 c |>.mp cx
    have ey' := ((singletonEdges y ys).mp ey).2 c |>.mp cy
    exact ex'.symm.trans ey'
  obtain ⟨blocks, blocksOn, blockProps, blockDisjoint⟩ :=
    allocation_pullback E model codeInj singletonOn singletonProps singletonDisjoint
  obtain ⟨big, bigSquare, bigAdd, bigZero, bigProduct, bigAction,
    small, smallSquare, smallAdd, smallZero, smallProduct, smallAction, expand, retract,
    bigSpace, smallSpace, bigFinite, smallFinite, bigAddSpec, bigActionSpec, smallAddSpec, smallActionSpec,
    expandLinear, retractLinear, retraction⟩ :=
    exists_constructedBlockSplitting_withSpecs E model omegaSpec field bases blocksOn
      (fun i b hi hb => (blockProps i b hi hb).1) (fun i b hi hb => (blockProps i b hi hb).2.1)
      (fun i b c hi hb hc => (blockProps i b hi hb).2.2 c hc) blockDisjoint
  have carrierEq : big = injectiveSpace := model_extensionality E model fun f =>
    (bigFinite f).trans (injectiveFinite f).symm
  subst big
  have bigCart : Realize E ![bigSquare, injectiveSpace, injectiveSpace] (cartesian 0 1 2) :=
    (realize_cartesian E ![bigSquare, injectiveSpace, injectiveSpace] 0 1 2).mpr
      ((realize_cartesian E ![bigSquare, injectiveSpace] 0 1 1).mp bigSpace.additiveGroup.2.1)
  have injCart : Realize E ![injectiveSquare, injectiveSpace, injectiveSpace] (cartesian 0 1 2) :=
    (realize_cartesian E ![injectiveSquare, injectiveSpace, injectiveSpace] 0 1 2).mpr
      ((realize_cartesian E ![injectiveSquare, injectiveSpace] 0 1 1).mp injectiveLaws.additiveGroup.2.1)
  have addEq : bigAdd = injectiveAdd := pointwiseOperation_unique E model bigCart injCart
    bigSpace.additiveGroup.2.2.1 injectiveLaws.additiveGroup.2.2.1 bigAddSpec injectiveAddSpec
  subst bigAdd
  have actionEq : bigAction = injectiveAction := pointwiseAction_unique E model bigSpace.productCart
    injectiveLaws.productCart bigSpace.actionMap injectiveLaws.actionMap bigActionSpec injectiveActionSpec
  subst bigAction
  refine ⟨small, smallSquare, smallAdd, smallZero, smallProduct, smallAction,
    smallSpace, smallFinite, smallAddSpec, smallActionSpec, ?_⟩
  intro base baseSquare baseAdd baseZero baseProduct baseAction values hom baseSpace sub homLinear
  obtain ⟨composite, compositeLinear, compositeSpec⟩ := linearBetween_compose E model smallSpace homLinear expandLinear
  obtain ⟨extended, extendedLinear, agrees⟩ := extensionProperty base baseSquare baseAdd baseZero baseProduct baseAction
    values composite baseSpace sub compositeLinear
  obtain ⟨result, resultLinear, resultSpec⟩ := linearBetween_compose E model injectiveLaws extendedLinear retractLinear
  refine ⟨result, resultLinear, ?_⟩
  intro x y hx edge
  have homInfo := (realize_mapsTo E ![hom, values, small] 0 1 2).mp homLinear.1
  have hy := homInfo.2 x y hx edge
  have expandInfo := (realize_mapsTo E ![expand, small, injectiveSpace] 0 1 2).mp expandLinear.1
  obtain ⟨z, ez, _⟩ := ((realize_functionOn E ![expand, small] 0 1).mp expandInfo.1).2 y hy
  have hz := expandInfo.2 y z hy ez
  have initial := (compositeSpec x z).mpr ⟨hx, y, edge, ez⟩
  have extEdge := agrees x z hx initial
  have retractInfo := (realize_mapsTo E ![retract, injectiveSpace, small] 0 1 2).mp retractLinear.1
  obtain ⟨other, eo, _⟩ := ((realize_functionOn E ![retract, injectiveSpace] 0 1).mp retractInfo.1).2 z hz
  have eq := retraction y z other hy ez eo
  subst other
  exact (resultSpec x y).mpr ⟨sub.subset x hx, z, extEdge, eo⟩

end OAI.PartitionConsistency.InternalCodedFiniteSpaceInjective

end

/- InternalCodedBasisRetraction · Frederico Cançado, CC BY 4.0. -/
section

/-! Retracting a subspace with an ordinal-subset indexed basis. -/

namespace OAI.PartitionConsistency.InternalCodedBasisRetraction

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionSpaces InternalFunctionVectorSpace InternalFields InternalFixedFieldBasis
open InternalLinearBasis InternalPointwiseLaws InternalScalarActionLaws InternalSubspaceCosets
open InternalWeightedBlockAdditivity InternalBasisCoordinateIsomorphism InternalRetractMapExtension
open InternalSubspaceRetractTransport InternalProjectionLinearity InternalCodedFiniteSpaceInjective InternalCodedSections

variable {M : Type*} (E : M → M → Prop)

/-- Under the encoded basis hypothesis, a subspace with a supplied basis
which injects into an ordinal powerset is a linear retract of its ambient space. -/
theorem bases_retract_subspace_with_codedBasis (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction subspace
      subSquare subAdd subProduct subAction basis alphabet evalProduct eval : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (sub : SubspaceClosure E scalars source sourceAdd sourceZero sourceAction subspace)
    (subSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      subspace subSquare subAdd sourceZero subProduct subAction)
    (addForward : ∀ x y z, StepValue E subAdd x y z → StepValue E sourceAdd x y z)
    (addBack : ∀ x y z, E x subspace → E y subspace → StepValue E sourceAdd x y z → StepValue E subAdd x y z)
    (actionForward : ∀ scalar x y, StepValue E subAction scalar x y → StepValue E sourceAction scalar x y)
    (actionBack : ∀ scalar x y, E scalar scalars → E x subspace → StepValue E sourceAction scalar x y → StepValue E subAction scalar x y)
    (setup : CombinationSetup E scalars subspace subAdd subAction alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars subspace basis scalarZero sourceZero alphabet eval)
    (coding : CodedByOrdinalPowerset E basis) :
    ∃ operator, LinearMapSpec E scalars source sourceAdd sourceAction operator ∧
      (∀ x y, E x source → EdgeSpec E operator x y → E y subspace) ∧
      ∀ x, E x subspace → EdgeSpec E operator x x := by
  obtain ⟨small, smallSquare, smallAdd, smallZero, smallProduct, smallAction, smallSpace, finite,
    smallAddSpec, smallActionSpec, extensionProperty⟩ :=
    bases_codedFiniteSpace_has_extension_property E model omegaSpec field bases coding
  obtain ⟨coordinate, inverse, coordInj, _, _, _, coordLinear, inverseLinear, _, inverseSpec⟩ :=
    exists_basisCoordinateLinearIsomorphism E model omegaSpec field subSpace setup basisSpec finite smallAddSpec smallActionSpec
  have retraction (x y z : M) (hx : E x subspace) (xy : EdgeSpec E coordinate x y)
      (yz : EdgeSpec E inverse y z) : z = x := by
    have info := (inverseSpec y z).mp yz
    have injective := (realize_injection E ![coordinate, subspace, small] 0 1 2).mp coordInj
    exact (injective.2 x z y hx info.2.1 xy info.2.2).symm
  exact subspace_retraction_of_split_extension E model space sub subSpace addForward addBack actionForward actionBack
    smallSpace coordLinear inverseLinear retraction
    (fun hom homLinear => extensionProperty source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      subspace hom space sub homLinear)

end OAI.PartitionConsistency.InternalCodedBasisRetraction

end

/- InternalFiberCoefficientSum · Frederico Cançado, CC BY 4.0. -/
section

/-! Restrict a finite-support vector to a fiber and sum its coefficients. -/

namespace OAI.PartitionConsistency.InternalFiberCoefficientSum

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFiniteSupportMask InternalFiniteCoefficientSum

variable {M : Type*} (E : M → M → Prop)

def fiberMember : Formula 3 := edge 0 2 1

private theorem realize_fiberMember (projection index x : M) :
    Realize E (Fin.snoc ![projection, index] x) fiberMember ↔ EdgeSpec E projection x index := by
  simp only [fiberMember, realize_edge]
  rfl

/-- Mask a finitely supported coefficient graph to one fiber of an internal
map, and form its uniquely defined finite sum. -/
theorem exists_fiberCoefficientSum (model : Models E ZF)
    {w domain projection scalars square add zero finiteSpace vector index : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E scalars square add zero)
    (comm : ∀ a b ab ba, E a scalars → E b scalars →
      StepValue E add a b ab → StepValue E add b a ba → ab = ba)
    (finiteSpec : ∀ f, E f finiteSpace ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (vectorIn : E vector finiteSpace) :
    ∃ masked result, E masked finiteSpace ∧ E result scalars ∧
      (∀ x y, EdgeSpec E masked x y ↔ E x domain ∧
        ((EdgeSpec E projection x index ∧ EdgeSpec E vector x y) ∨
          (¬ EdgeSpec E projection x index ∧ y = zero))) ∧
      CoefficientSum E w scalars add zero domain masked result := by
  obtain ⟨fiber, fiberSpec⟩ := (realize_separation E fiberMember).mp
    (model _ (IsZFAxiom.separation fiberMember)) ![projection, index] domain
  have fiberMeaning (x : M) : E x fiber ↔ E x domain ∧ EdgeSpec E projection x index :=
    (fiberSpec x).trans (and_congr_right fun _ => realize_fiberMember E projection index x)
  obtain ⟨mask, maskMap, maskEdges⟩ := exists_finiteSupportMask E model group.1 finiteSpec (selected := fiber)
  have maskInfo := (realize_mapsTo E ![mask, finiteSpace, finiteSpace] 0 1 2).mp maskMap
  obtain ⟨masked, edge, _⟩ := ((realize_functionOn E ![mask, finiteSpace] 0 1).mp maskInfo.1).2 vector vectorIn
  have maskedIn := maskInfo.2 vector masked vectorIn edge
  have maskedValues (x y : M) : EdgeSpec E masked x y ↔ E x domain ∧
      ((EdgeSpec E projection x index ∧ EdgeSpec E vector x y) ∨
        (¬ EdgeSpec E projection x index ∧ y = zero)) := by
    have raw := ((maskEdges vector masked).mp edge).2.2 x y
    constructor
    · intro h
      obtain ⟨hx, hv | hv⟩ := raw.mp h
      · exact ⟨hx, .inl ⟨((fiberMeaning x).mp hv.1).2, hv.2⟩⟩
      · exact ⟨hx, .inr ⟨fun hp => hv.1 ((fiberMeaning x).mpr ⟨hx, hp⟩), hv.2⟩⟩
    · rintro ⟨hx, hv | hv⟩
      · exact raw.mpr ⟨hx, .inl ⟨(fiberMeaning x).mpr ⟨hx, hv.1⟩, hv.2⟩⟩
      · exact raw.mpr ⟨hx, .inr ⟨fun hf => hv.1 ((fiberMeaning x).mp hf).2, hv.2⟩⟩
  obtain ⟨maps, support, finite, supportSpec⟩ := (finiteSpec masked).mp maskedIn
  obtain ⟨result, ⟨resultIn, sum⟩, _⟩ :=
    existsUnique_coefficientSum E model omegaSpec group comm maps finite supportSpec
  exact ⟨masked, result, maskedIn, resultIn, maskedValues, sum⟩

end OAI.PartitionConsistency.InternalFiberCoefficientSum

end

/- InternalFiberSumGraph · Frederico Cançado, CC BY 4.0. -/
section

/-! Uniformly sum the coefficients on every fiber. -/

namespace OAI.PartitionConsistency.InternalFiberSumGraph

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionSpaces InternalPointwiseOperations
open InternalFiniteCoefficientSum InternalFiberCoefficientSum

variable {M : Type*} (E : M → M → Prop)

def FiberMaskSpec (domain projection zero vector index masked : M) : Prop :=
  Realize E ![masked, domain] (functionOn 0 1) ∧
  ∀ x y, EdgeSpec E masked x y ↔ E x domain ∧
    ((EdgeSpec E projection x index ∧ EdgeSpec E vector x y) ∨
      (¬ EdgeSpec E projection x index ∧ y = zero))

def fiberMask : Formula 6 :=
  (functionOn 5 0).conj (.all (.all ((edge 5 6 7).iff ((Formula.mem 6 0).conj
    (((edge 1 6 4).conj (edge 3 6 7)).disj (((edge 1 6 4).neg).conj (Formula.equal 7 2)))))))

private theorem realize_fiberMask (domain projection zero vector index masked : M) :
    Realize E ![domain, projection, zero, vector, index, masked] fiberMask ↔
      FiberMaskSpec E domain projection zero vector index masked := by
  simp [fiberMask, FiberMaskSpec, Realize, realize_functionOn, realize_edge,
    Fin.snoc, Fin.castLT, Fin.castPred]
  intro _ _
  constructor
  · intro h x y
    exact ⟨(h x y).1, fun ⟨hx, hy⟩ => (h x y).2 hx hy⟩
  · intro h x y
    exact ⟨(h x y).mp, fun hx hy => (h x y).mpr ⟨hx, hy⟩⟩

def fiberSum : Formula 9 :=
  .ex ((rename ![0, 1, 2, 3, 7, 9] fiberMask).conj
    (rename ![4, 5, 6, 2, 0, 9, 8] coefficientSum))

theorem realize_fiberSum (domain projection zero vector w scalars add index result : M) :
    Realize E ![domain, projection, zero, vector, w, scalars, add, index, result] fiberSum ↔
      ∃ masked, FiberMaskSpec E domain projection zero vector index masked ∧
        CoefficientSum E w scalars add zero domain masked result := by
  have envMask (masked : M) : Fin.snoc ![domain, projection, zero, vector, w, scalars, add, index, result] masked ∘
      ![0, 1, 2, 3, 7, 9] = ![domain, projection, zero, vector, index, masked] := by
    funext i; fin_cases i <;> rfl
  have envSum (masked : M) : Fin.snoc ![domain, projection, zero, vector, w, scalars, add, index, result] masked ∘
      ![4, 5, 6, 2, 0, 9, 8] = ![w, scalars, add, zero, domain, masked, result] := by
    funext i; fin_cases i <;> rfl
  simp only [fiberSum, Realize, realize_rename, envMask, envSum, realize_fiberMask, realize_coefficientSum]

private theorem sum_output {w scalars add zero domain graph result : M}
    (sum : CoefficientSum E w scalars add zero domain graph result) : E result scalars := by
  obtain ⟨_, _, n, enumeration, letters, code, _, _, _, _, _, _, fold⟩ := sum
  obtain ⟨length, word, trace, ⟨n', f', k, _, _, _, run⟩, _, edge⟩ := fold
  have info := (realize_mapsTo E ![trace, k, scalars] 0 1 2).mp run.2.1
  exact info.2 length result (edge_mem_domain E info.1 edge) edge

/-- One internal scalar-valued function records the finite coefficient sum
on each fiber of the given graph. -/
theorem exists_fiberSumGraph (model : Models E ZF)
    {w domain codomain projection scalars square add zero finiteSpace vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E scalars square add zero)
    (comm : ∀ a b ab ba, E a scalars → E b scalars →
      StepValue E add a b ab → StepValue E add b a ba → ab = ba)
    (finiteSpec : ∀ f, E f finiteSpace ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (vectorIn : E vector finiteSpace) :
    ∃ result, Realize E ![result, codomain, scalars] (mapsTo 0 1 2) ∧
      ∀ index value, EdgeSpec E result index value ↔ E index codomain ∧
        ∃ masked, FiberMaskSpec E domain projection zero vector index masked ∧
          CoefficientSum E w scalars add zero domain masked value := by
  let φ : Formula 9 := fiberSum
  let params : Fin 7 → M := ![domain, projection, zero, vector, w, scalars, add]
  have meaning (index value : M) :
      Realize E (Fin.snoc (Fin.snoc params index) value) φ ↔
        ∃ masked, FiberMaskSpec E domain projection zero vector index masked ∧
          CoefficientSum E w scalars add zero domain masked value := by
    have env : Fin.snoc (Fin.snoc params index) value =
        ![domain, projection, zero, vector, w, scalars, add, index, value] := by
      funext i; fin_cases i <;> rfl
    rw [env]
    exact realize_fiberSum E domain projection zero vector w scalars add index value
  have maskUnique (index a b : M) (ha : FiberMaskSpec E domain projection zero vector index a)
      (hb : FiberMaskSpec E domain projection zero vector index b) : b = a :=
    graph_eq_of_edges E model hb.1 ha.1 fun x y => (hb.2 x y).trans (ha.2 x y).symm
  have total (index : M) (_ : E index codomain) :
      ∃! value, Realize E (Fin.snoc (Fin.snoc params index) value) φ := by
    obtain ⟨masked, result, maskedIn, resultIn, edges, sum⟩ :=
      exists_fiberCoefficientSum E model omegaSpec group comm finiteSpec vectorIn (index := index)
    obtain ⟨maps, support, fs, ss⟩ := (finiteSpec masked).mp maskedIn
    have mspec : FiberMaskSpec E domain projection zero vector index masked :=
      ⟨((realize_mapsTo E ![masked, domain, scalars] 0 1 2).mp maps).1, edges⟩
    obtain ⟨_, _, unique⟩ := existsUnique_coefficientSum E model omegaSpec group comm maps fs ss
    refine ⟨result, (meaning index result).mpr ⟨masked, mspec, sum⟩, ?_⟩
    intro other ho
    obtain ⟨otherMask, otherSpec, otherSum⟩ := (meaning index other).mp ho
    have eq := maskUnique index masked otherMask mspec otherSpec
    subst otherMask
    exact (unique other ⟨sum_output E otherSum, otherSum⟩).trans (unique result ⟨resultIn, sum⟩).symm
  obtain ⟨result, graph, edges⟩ := exists_functionGraph E model φ params codomain total
  have spec (index value : M) : EdgeSpec E result index value ↔ E index codomain ∧
      ∃ masked, FiberMaskSpec E domain projection zero vector index masked ∧
        CoefficientSum E w scalars add zero domain masked value :=
    (realize_edge E ![result, index, value] 0 1 2).symm.trans
      ((edges index value).trans (and_congr_right fun _ => meaning index value))
  refine ⟨result, (realize_mapsTo E ![result, codomain, scalars] 0 1 2).mpr ⟨graph, ?_⟩, spec⟩
  intro index value _ edge
  obtain ⟨_, _, _, sum⟩ := (spec index value).mp edge
  exact sum_output E sum

end OAI.PartitionConsistency.InternalFiberSumGraph

end

/- InternalFiberSumFinite · Frederico Cançado, CC BY 4.0. -/
section

/-! Fiber sums of finite-support vectors have finite support. -/

namespace OAI.PartitionConsistency.InternalFiberSumFinite

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFiniteRanges InternalFiniteIndexedFold
open InternalFiniteCoefficientSum InternalFiberSumGraph

variable {M : Type*} (E : M → M → Prop)

/-- A nonzero fiber sum has a nonzero input coefficient in that fiber. -/
theorem nonzero_fiberSum_has_input (model : Models E ZF)
    {w domain projection scalars square add zero vector index masked value : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E scalars square add zero)
    (mask : FiberMaskSpec E domain projection zero vector index masked)
    (sum : CoefficientSum E w scalars add zero domain masked value) (nonzero : value ≠ zero) :
    ∃ x a, E x domain ∧ EdgeSpec E projection x index ∧ EdgeSpec E vector x a ∧ a ≠ zero := by
  obtain ⟨support, _, fold⟩ := sum
  obtain ⟨x, a, _, edge, ne⟩ := finiteIndexedFold_nonzero_has_input E model omegaSpec group fold nonzero
  obtain ⟨hx, h | h⟩ := (mask.2 x a).mp edge
  · exact ⟨x, a, hx, h.1, h.2, ne⟩
  · exact (ne h.2).elim

/-- The support of the fiber-sum graph is contained in the image of the
original finite support under the projection. -/
theorem exists_finiteFiberSumGraph (model : Models E ZF)
    {w domain codomain projection scalars square add zero finiteSpace vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E scalars square add zero)
    (comm : ∀ a b ab ba, E a scalars → E b scalars →
      StepValue E add a b ab → StepValue E add b a ba → ab = ba)
    (projectionOn : Realize E ![projection, domain] (functionOn 0 1))
    (finiteSpec : ∀ f, E f finiteSpace ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (vectorIn : E vector finiteSpace) :
    ∃ result, Realize E ![result, codomain, scalars] (mapsTo 0 1 2) ∧
      (∀ index value, EdgeSpec E result index value ↔ E index codomain ∧
        ∃ masked, FiberMaskSpec E domain projection zero vector index masked ∧
          CoefficientSum E w scalars add zero domain masked value) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E codomain zero result support := by
  obtain ⟨result, maps, resultSpec⟩ := exists_fiberSumGraph E model omegaSpec group comm finiteSpec vectorIn
  obtain ⟨_, inputSupport, inputFinite, inputSpec⟩ := (finiteSpec vector).mp vectorIn
  have sub (x : M) (hx : E x inputSupport) : E x domain := ((inputSpec x).mp hx).1
  obtain ⟨restricted, restrictedOn, restrictedEdges⟩ := exists_graphRestriction E model projectionOn sub
  obtain ⟨image, imageSpec⟩ := exists_image E model projectionOn sub
  have imageFinite : Realize E ![image] finiteFormula := by
    apply finite_image_of_finite_domain E model restrictedOn inputFinite
    intro i
    exact (imageSpec i).trans ⟨fun ⟨x, hx, edge⟩ => ⟨x, hx, (restrictedEdges x i).mpr ⟨hx, edge⟩⟩,
      fun ⟨x, hx, edge⟩ => ⟨x, hx, ((restrictedEdges x i).mp edge).2⟩⟩
  obtain ⟨support, supportSpec⟩ := InternalVectorSupports.exists_vectorSupport E model result zero codomain
  have supportFinite : Realize E ![support] finiteFormula := by
    apply finite_of_subset E model imageFinite
    intro index hi
    obtain ⟨_, value, edge, ne⟩ := (supportSpec index).mp hi
    obtain ⟨_, masked, mask, sum⟩ := (resultSpec index value).mp edge
    obtain ⟨x, a, hx, projectionEdge, originalEdge, nonzero⟩ :=
      nonzero_fiberSum_has_input E model omegaSpec group mask sum ne
    exact (imageSpec index).mpr ⟨x, (inputSpec x).mpr ⟨hx, a, originalEdge, nonzero⟩, projectionEdge⟩
  exact ⟨result, maps, resultSpec, support, supportFinite, supportSpec⟩

end OAI.PartitionConsistency.InternalFiberSumFinite

end

/- InternalFiberSumMap · Frederico Cançado, CC BY 4.0. -/
section

/-! Uniform construction of the map sending a vector to its fiber sums. -/

namespace OAI.PartitionConsistency.InternalFiberSumMap

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalPointwiseOperations
open InternalFiniteCoefficientSum InternalFiberSumGraph InternalFiberSumFinite

variable {M : Type*} (E : M → M → Prop)

def fiberSumVector : Formula 9 :=
  (functionOn 8 1).conj (.all (.all ((edge 8 9 10).iff ((Formula.mem 9 1).conj
    (rename ![0, 2, 3, 7, 4, 5, 6, 9, 10] fiberSum)))))

private theorem realize_fiberSumVector (domain codomain projection zero w scalars add vector result : M) :
    Realize E ![domain, codomain, projection, zero, w, scalars, add, vector, result] fiberSumVector ↔
      Realize E ![result, codomain] (functionOn 0 1) ∧
      ∀ index value, EdgeSpec E result index value ↔ E index codomain ∧
        ∃ masked, FiberMaskSpec E domain projection zero vector index masked ∧
          CoefficientSum E w scalars add zero domain masked value := by
  let env : Fin 9 → M := ![domain, codomain, projection, zero, w, scalars, add, vector, result]
  have ren (index value : M) : Fin.snoc (Fin.snoc env index) value ∘
      ![0, 2, 3, 7, 4, 5, 6, 9, 10] = ![domain, projection, zero, vector, w, scalars, add, index, value] := by
    funext i; fin_cases i <;> rfl
  have graph : Realize E env (functionOn 8 1) ↔ Realize E ![result, codomain] (functionOn 0 1) := by
    simpa [env] using (realize_functionOn E env 8 1).trans (realize_functionOn E ![result, codomain] 0 1).symm
  change Realize E env fiberSumVector ↔ _
  simp only [fiberSumVector, Realize, realize_edge, realize_rename, ren, realize_fiberSum, graph]
  simp [env, Fin.snoc, Fin.castLT, Fin.castPred]
  intro _
  constructor
  · intro h x y
    exact ⟨(h x y).1, fun ⟨hx, masked, hm, hs⟩ => (h x y).2 hx masked hm hs⟩
  · intro h x y
    exact ⟨(h x y).mp, fun hx masked hm hs => (h x y).mpr ⟨hx, masked, hm, hs⟩⟩

/-- One internal map sends each finite-support coefficient vector to the
finite-support vector of sums over the fibers. -/
theorem exists_fiberSumMap (model : Models E ZF)
    {w domain codomain projection scalars square add zero source target : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E scalars square add zero)
    (comm : ∀ a b ab ba, E a scalars → E b scalars →
      StepValue E add a b ab → StepValue E add b a ba → ab = ba)
    (projectionOn : Realize E ![projection, domain] (functionOn 0 1))
    (sourceSpec : ∀ f, E f source ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (targetSpec : ∀ f, E f target ↔ Realize E ![f, codomain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E codomain zero f support) :
    ∃ pushforward, Realize E ![pushforward, source, target] (mapsTo 0 1 2) ∧
      ∀ vector result, EdgeSpec E pushforward vector result ↔ E vector source ∧
        Realize E ![result, codomain] (functionOn 0 1) ∧
        ∀ index value, EdgeSpec E result index value ↔ E index codomain ∧
          ∃ masked, FiberMaskSpec E domain projection zero vector index masked ∧
            CoefficientSum E w scalars add zero domain masked value := by
  let params : Fin 7 → M := ![domain, codomain, projection, zero, w, scalars, add]
  have meaning (vector result : M) :
      Realize E (Fin.snoc (Fin.snoc params vector) result) fiberSumVector ↔
        Realize E ![result, codomain] (functionOn 0 1) ∧
        ∀ index value, EdgeSpec E result index value ↔ E index codomain ∧
          ∃ masked, FiberMaskSpec E domain projection zero vector index masked ∧
            CoefficientSum E w scalars add zero domain masked value := by
    have env : Fin.snoc (Fin.snoc params vector) result =
        ![domain, codomain, projection, zero, w, scalars, add, vector, result] := by
      funext i; fin_cases i <;> rfl
    rw [env]
    exact realize_fiberSumVector E domain codomain projection zero w scalars add vector result
  have total (vector : M) (hv : E vector source) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc params vector) result) fiberSumVector := by
    obtain ⟨result, maps, edges, _, _, _⟩ :=
      exists_finiteFiberSumGraph E model omegaSpec group comm projectionOn sourceSpec hv
    have graph := ((realize_mapsTo E ![result, codomain, scalars] 0 1 2).mp maps).1
    refine ⟨result, (meaning vector result).mpr ⟨graph, edges⟩, ?_⟩
    intro other ho
    obtain ⟨otherGraph, otherEdges⟩ := (meaning vector other).mp ho
    exact graph_eq_of_edges E model otherGraph graph fun x y => (otherEdges x y).trans (edges x y).symm
  obtain ⟨pushforward, graph, edges⟩ := exists_functionGraph E model fiberSumVector params source total
  have spec (vector result : M) : EdgeSpec E pushforward vector result ↔ E vector source ∧
      Realize E ![result, codomain] (functionOn 0 1) ∧
      ∀ index value, EdgeSpec E result index value ↔ E index codomain ∧
        ∃ masked, FiberMaskSpec E domain projection zero vector index masked ∧
          CoefficientSum E w scalars add zero domain masked value :=
    (realize_edge E ![pushforward, vector, result] 0 1 2).symm.trans
      ((edges vector result).trans (and_congr_right fun _ => meaning vector result))
  refine ⟨pushforward, (realize_mapsTo E ![pushforward, source, target] 0 1 2).mpr ⟨graph, ?_⟩, spec⟩
  intro vector result hv edge
  obtain ⟨_, resultOn, resultEdges⟩ := (spec vector result).mp edge
  obtain ⟨canonical, cm, ce, support, fs, ss⟩ :=
    exists_finiteFiberSumGraph E model omegaSpec group comm projectionOn sourceSpec hv
  have eq := graph_eq_of_edges E model resultOn
    ((realize_mapsTo E ![canonical, codomain, scalars] 0 1 2).mp cm).1
    (fun x y => (resultEdges x y).trans (ce x y).symm)
  subst result
  exact (targetSpec canonical).mpr ⟨cm, support, fs, ss⟩

end OAI.PartitionConsistency.InternalFiberSumMap

end

/- InternalLinearMapKernel · Frederico Cançado, CC BY 4.0. -/
section

/-! Internal kernels of linear maps between vector spaces. -/

namespace OAI.PartitionConsistency.InternalLinearMapKernel

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionVectorSpace InternalFields InternalSubspaceCosets
open InternalWeightedBlockAdditivity InternalHeterogeneousActions InternalScalarVectorCancellation
open InternalDiagonalFunctionalComplete

variable {M : Type*} (E : M → M → Prop)

def kernelMember : Formula 3 := edge 0 2 1

private theorem realize_kernelMember (hom targetZero x : M) :
    Realize E (Fin.snoc ![hom, targetZero] x) kernelMember ↔ EdgeSpec E hom x targetZero := by
  simp only [kernelMember, realize_edge]
  rfl

/-- The kernel of a linear map on an internal subspace is an internal
subspace of the ambient vector space. -/
theorem exists_linearMapKernel (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction subspace
      target targetSquare targetAdd targetZero targetProduct targetAction hom : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (sourceSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (sub : SubspaceClosure E scalars source sourceAdd sourceZero sourceAction subspace)
    (targetSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (linear : LinearBetween E scalars subspace target sourceAdd targetAdd sourceAction targetAction hom) :
    ∃ kernel, (∀ x, E x kernel ↔ E x subspace ∧ EdgeSpec E hom x targetZero) ∧
      SubspaceClosure E scalars source sourceAdd sourceZero sourceAction kernel := by
  obtain ⟨kernel, kernelSpec⟩ := (realize_separation E kernelMember).mp
    (model _ (IsZFAxiom.separation kernelMember)) ![hom, targetZero] subspace
  have spec (x : M) : E x kernel ↔ E x subspace ∧ EdgeSpec E hom x targetZero :=
    (kernelSpec x).trans (and_congr_right fun _ => realize_kernelMember E hom targetZero x)
  have hm := (realize_mapsTo E ![hom, subspace, target] 0 1 2).mp linear.1
  have homValue (x : M) (hx : E x subspace) : ∃ y, E y target ∧ EdgeSpec E hom x y := by
    obtain ⟨y, edge, _⟩ := ((realize_functionOn E ![hom, subspace] 0 1).mp hm.1).2 x hx
    exact ⟨y, hm.2 x y hx edge, edge⟩
  have zeroEdge := linearBetween_subspace_zero E model field sourceSpace sub targetSpace linear
  refine ⟨kernel, spec, ?_⟩
  refine ⟨fun x hx => sub.subset x ((spec x).mp hx).1, (spec sourceZero).mpr ⟨sub.zeroIn, zeroEdge⟩, ?_, ?_, ?_⟩
  · intro x y z hx hy step
    obtain ⟨hxW, hxZero⟩ := (spec x).mp hx
    obtain ⟨hyW, hyZero⟩ := (spec y).mp hy
    have hzW := sub.addClosed x y z hxW hyW step
    obtain ⟨value, _, hzValue⟩ := homValue z hzW
    have targetStep := (targetSpace.additiveGroup.2.2.2.2.1 targetZero targetSpace.additiveGroup.1).1
    have same := linear.2.1 x y z targetZero targetZero value targetZero hxW hyW step hxZero hyZero hzValue targetStep
    exact (spec z).mpr ⟨hzW, same ▸ hzValue⟩
  · intro x hx
    obtain ⟨hxW, hxZero⟩ := (spec x).mp hx
    obtain ⟨inverse, inverseW, inverseStep, reverseStep⟩ := sub.inverseClosed x hxW
    obtain ⟨value, valueIn, inverseEdge⟩ := homValue inverse inverseW
    have targetStep := (targetSpace.additiveGroup.2.2.2.2.1 value valueIn).1
    have same := linear.2.1 x inverse sourceZero targetZero value targetZero value hxW inverseW
      inverseStep hxZero inverseEdge zeroEdge targetStep
    exact ⟨inverse, (spec inverse).mpr ⟨inverseW, same.symm ▸ inverseEdge⟩, inverseStep, reverseStep⟩
  · intro scalar x z hs hx step
    obtain ⟨hxW, hxZero⟩ := (spec x).mp hx
    have hzW := sub.scaleClosed scalar x z hs hxW step
    obtain ⟨value, _, hzValue⟩ := homValue z hzW
    obtain ⟨out, ⟨_, zeroAction⟩, _⟩ := existsUnique_heterogeneousStepValue E model
      targetSpace.productCart targetSpace.actionMap hs targetSpace.additiveGroup.1
    have zeroEq := scalar_action_zero E model field targetSpace hs zeroAction
    subst out
    have same := linear.2.2 scalar x z targetZero value targetZero hs hxW step hxZero hzValue zeroAction
    exact (spec z).mpr ⟨hzW, same ▸ hzValue⟩

end OAI.PartitionConsistency.InternalLinearMapKernel

end

/- InternalFiberSumLinearity · Frederico Cançado, CC BY 4.0. -/
section

/-! The internal fiber-sum map is linear. -/

namespace OAI.PartitionConsistency.InternalFiberSumLinearity

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionSpaces InternalFunctionVectorSpace InternalFields
open InternalPointwiseLaws InternalPointwiseOperations InternalScalarActionLaws InternalWeightedBlockAdditivity
open InternalFiniteCoefficientSum InternalCoefficientSumLinearity InternalFiberCoefficientSum InternalFiberSumGraph

variable {M : Type*} (E : M → M → Prop)

/-- The internally constructed map summing coefficients over fibers preserves
addition and scalar multiplication. -/
theorem fiberSumMap_linear (model : Models E ZF)
    {w domain codomain projection scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetSquare targetAdd targetZero targetProduct targetAction pushforward : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (sourceSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (targetSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (sourceSpec : ∀ f, E f source ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero f support)
    (sourceAddSpec : PointwiseSpec E domain scalars source scalarAdd sourceAdd)
    (sourceActionSpec : ActionSpec E domain scalars source scalarMul sourceAction)
    (targetAddSpec : PointwiseSpec E codomain scalars target scalarAdd targetAdd)
    (targetActionSpec : ActionSpec E codomain scalars target scalarMul targetAction)
    (pushMap : Realize E ![pushforward, source, target] (mapsTo 0 1 2))
    (pushSpec : ∀ vector result, EdgeSpec E pushforward vector result ↔ E vector source ∧
      Realize E ![result, codomain] (functionOn 0 1) ∧
      ∀ index value, EdgeSpec E result index value ↔ E index codomain ∧
        ∃ masked, FiberMaskSpec E domain projection scalarZero vector index masked ∧
          CoefficientSum E w scalars scalarAdd scalarZero domain masked value) :
    LinearBetween E scalars source target sourceAdd targetAdd sourceAction targetAction pushforward := by
  have pushInfo := (realize_mapsTo E ![pushforward, source, target] 0 1 2).mp pushMap
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have sourceCart : Realize E ![sourceSquare, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![sourceSquare, source, source] 0 1 2).mpr
      ((realize_cartesian E ![sourceSquare, source] 0 1 1).mp sourceSpace.additiveGroup.2.1)
  have targetCart : Realize E ![targetSquare, target, target] (cartesian 0 1 2) :=
    (realize_cartesian E ![targetSquare, target, target] 0 1 2).mpr
      ((realize_cartesian E ![targetSquare, target] 0 1 1).mp targetSpace.additiveGroup.2.1)
  have binaryMem (carrier square op a b c : M)
      (cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2))
      (maps : Realize E ![op, square, carrier] (mapsTo 0 1 2))
      (ha : E a carrier) (hb : E b carrier) (step : StepValue E op a b c) : E c carrier := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp cart pair).mpr ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![op, square, carrier] 0 1 2).mp maps).2 pair c hp edge
  have actionMem (carrier product op a b c : M)
      (cart : Realize E ![product, scalars, carrier] (cartesian 0 1 2))
      (maps : Realize E ![op, product, carrier] (mapsTo 0 1 2))
      (ha : E a scalars) (hb : E b carrier) (step : StepValue E op a b c) : E c carrier := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![product, scalars, carrier] 0 1 2).mp cart pair).mpr ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![op, product, carrier] 0 1 2).mp maps).2 pair c hp edge
  have maskData (f index masked : M) (hf : E f source)
      (mask : FiberMaskSpec E domain projection scalarZero f index masked) :
      Realize E ![masked, domain, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero masked support := by
    obtain ⟨canonical, _, canonicalIn, _, edges, _⟩ :=
      exists_fiberCoefficientSum E model omegaSpec field.scalarLaws.addGroup field.scalarLaws.addComm sourceSpec hf (index := index)
    have data := (sourceSpec canonical).mp canonicalIn
    have eq := graph_eq_of_edges E model mask.1
      ((realize_mapsTo E ![canonical, domain, scalars] 0 1 2).mp data.1).1
      (fun x y => (mask.2 x y).trans (edges x y).symm)
    exact eq.symm ▸ data
  have maskAdd (f g fg mf mg mfg index : M) (hf : E f source) (hg : E g source)
      (step : StepValue E sourceAdd f g fg)
      (af : FiberMaskSpec E domain projection scalarZero f index mf)
      (ag : FiberMaskSpec E domain projection scalarZero g index mg)
      (ac : FiberMaskSpec E domain projection scalarZero fg index mfg) :
      ∀ x a b c, E x domain → EdgeSpec E mf x a → EdgeSpec E mg x b → EdgeSpec E mfg x c →
        StepValue E scalarAdd a b c := by
    intro x a b c hx ea eb ec
    classical
    by_cases hp : EdgeSpec E projection x index
    · have fa := (((af.2 x a).mp ea).2.resolve_right (fun h => h.1 hp)).2
      have gb := (((ag.2 x b).mp eb).2.resolve_right (fun h => h.1 hp)).2
      have fc := (((ac.2 x c).mp ec).2.resolve_right (fun h => h.1 hp)).2
      exact pointwise_value E sourceAddSpec hf hg step hx fa gb fc
    · have ea0 := (((af.2 x a).mp ea).2.resolve_left (fun h => hp h.1)).2
      have eb0 := (((ag.2 x b).mp eb).2.resolve_left (fun h => hp h.1)).2
      have ec0 := (((ac.2 x c).mp ec).2.resolve_left (fun h => hp h.1)).2
      subst a; subst b; subst c
      exact (field.scalarLaws.addGroup.2.2.2.2.1 scalarZero field.scalarLaws.addGroup.1).1
  have maskScale (scalar f sf mf ms index : M) (hs : E scalar scalars) (hf : E f source)
      (step : StepValue E sourceAction scalar f sf)
      (af : FiberMaskSpec E domain projection scalarZero f index mf)
      (asf : FiberMaskSpec E domain projection scalarZero sf index ms) :
      ∀ x a b, E x domain → EdgeSpec E mf x a → EdgeSpec E ms x b → StepValue E scalarMul scalar a b := by
    intro x a b hx ea eb
    classical
    by_cases hp : EdgeSpec E projection x index
    · have fa := (((af.2 x a).mp ea).2.resolve_right (fun h => h.1 hp)).2
      have sb := (((asf.2 x b).mp eb).2.resolve_right (fun h => h.1 hp)).2
      exact InternalScalarActionLaws.action_value E sourceActionSpec hs hf step hx fa sb
    · have ea0 := (((af.2 x a).mp ea).2.resolve_left (fun h => hp h.1)).2
      have eb0 := (((asf.2 x b).mp eb).2.resolve_left (fun h => hp h.1)).2
      subst a; subst b
      exact field.scalarLaws.zeroAbsorbs scalar hs
  refine ⟨pushMap, ?_, ?_⟩
  · intro f g fg pf pg pfg sum hf hg sourceStep ef eg efg targetStep
    have hfg := binaryMem source sourceSquare sourceAdd f g fg sourceCart sourceSpace.additiveGroup.2.2.1 hf hg sourceStep
    have hpf := pushInfo.2 f pf hf ef
    have hpg := pushInfo.2 g pg hg eg
    have hpfg := pushInfo.2 fg pfg hfg efg
    have hsum := binaryMem target targetSquare targetAdd pf pg sum targetCart targetSpace.additiveGroup.2.2.1 hpf hpg targetStep
    have pm := (realize_mapsTo E ![pfg, codomain, scalars] 0 1 2).mp (targetAddSpec.1 pfg hpfg)
    have sm := (realize_mapsTo E ![sum, codomain, scalars] 0 1 2).mp (targetAddSpec.1 sum hsum)
    apply graph_eq_of_edges E model pm.1 sm.1
    intro i y
    constructor <;> intro edge
    all_goals
      have hi : E i codomain := by
        first | exact edge_mem_domain E pm.1 edge | exact edge_mem_domain E sm.1 edge
      have get (p : M) (hp : E p target) : ∃ a, EdgeSpec E p i a := by
        have maps := (realize_mapsTo E ![p, codomain, scalars] 0 1 2).mp (targetAddSpec.1 p hp)
        obtain ⟨a, pa, _⟩ := ((realize_functionOn E ![p, codomain] 0 1).mp maps.1).2 i hi
        exact ⟨a, pa⟩
      obtain ⟨a, pa⟩ := get pf hpf
      obtain ⟨b, pb⟩ := get pg hpg
      obtain ⟨c, pc⟩ := get pfg hpfg
      obtain ⟨r, pr⟩ := get sum hsum
      obtain ⟨_, mf, fm, fs⟩ := ((pushSpec f pf).mp ef).2.2 i a |>.mp pa
      obtain ⟨_, mg, gm, gs⟩ := ((pushSpec g pg).mp eg).2.2 i b |>.mp pb
      obtain ⟨_, mc, cm, cs⟩ := ((pushSpec fg pfg).mp efg).2.2 i c |>.mp pc
      obtain ⟨fmap, ffin⟩ := maskData f i mf hf fm
      obtain ⟨gmap, gfin⟩ := maskData g i mg hg gm
      obtain ⟨cmap, cfin⟩ := maskData fg i mc hfg cm
      have sumStep := coefficientSum_add E model omegaSpec field.scalarLaws.addGroup field.scalarLaws.addComm
        fmap gmap cmap (maskAdd f g fg mf mg mc i hf hg sourceStep fm gm cm) fs gs cs ffin gfin cfin
      have actual := pointwise_value E targetAddSpec hpf hpg targetStep hi pa pb pr
      have scalarInfo := (realize_mapsTo E ![pf, codomain, scalars] 0 1 2).mp (targetAddSpec.1 pf hpf)
      have scalarInfoB := (realize_mapsTo E ![pg, codomain, scalars] 0 1 2).mp (targetAddSpec.1 pg hpg)
      have ha := scalarInfo.2 i a hi pa
      have hb := scalarInfoB.2 i b hi pb
      obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.addGroup.2.2.1 ha hb
      have eq := (unique c ⟨pm.2 i c hi pc, sumStep⟩).trans (unique r ⟨sm.2 i r hi pr, actual⟩).symm
      first
      | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![pfg, codomain] 0 1).mp pm.1).2 i hi
        have ey := (unique y edge).trans (unique c pc).symm
        exact ey.symm ▸ eq ▸ pr
      | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![sum, codomain] 0 1).mp sm.1).2 i hi
        have ey := (unique y edge).trans (unique r pr).symm
        exact ey.symm ▸ eq.symm ▸ pc
  · intro scalar f sf pf ps scaled hs hf sourceStep ef es targetStep
    have hsf := actionMem source sourceProduct sourceAction scalar f sf sourceSpace.productCart sourceSpace.actionMap hs hf sourceStep
    have hpf := pushInfo.2 f pf hf ef
    have hps := pushInfo.2 sf ps hsf es
    have hscaled := actionMem target targetProduct targetAction scalar pf scaled targetSpace.productCart targetSpace.actionMap hs hpf targetStep
    have pm := (realize_mapsTo E ![ps, codomain, scalars] 0 1 2).mp (targetAddSpec.1 ps hps)
    have sm := (realize_mapsTo E ![scaled, codomain, scalars] 0 1 2).mp (targetAddSpec.1 scaled hscaled)
    apply graph_eq_of_edges E model pm.1 sm.1
    intro i y
    constructor <;> intro edge
    all_goals
      have hi : E i codomain := by
        first | exact edge_mem_domain E pm.1 edge | exact edge_mem_domain E sm.1 edge
      have get (p : M) (hp : E p target) : ∃ a, EdgeSpec E p i a ∧ E a scalars := by
        have maps := (realize_mapsTo E ![p, codomain, scalars] 0 1 2).mp (targetAddSpec.1 p hp)
        obtain ⟨a, pa, _⟩ := ((realize_functionOn E ![p, codomain] 0 1).mp maps.1).2 i hi
        exact ⟨a, pa, maps.2 i a hi pa⟩
      obtain ⟨a, pa, ha⟩ := get pf hpf
      obtain ⟨b, pb, hb⟩ := get ps hps
      obtain ⟨r, pr, hr⟩ := get scaled hscaled
      obtain ⟨_, mf, fm, fs⟩ := ((pushSpec f pf).mp ef).2.2 i a |>.mp pa
      obtain ⟨_, ms, msm, ss⟩ := ((pushSpec sf ps).mp es).2.2 i b |>.mp pb
      obtain ⟨fmap, ffin⟩ := maskData f i mf hf fm
      obtain ⟨smap, sfin⟩ := maskData sf i ms hsf msm
      have sumStep := coefficientSum_scale E model omegaSpec field.scalarLaws hs fmap smap
        (maskScale scalar f sf mf ms i hs hf sourceStep fm msm) fs ss ffin sfin
      have actual := InternalScalarActionLaws.action_value E targetActionSpec hs hpf targetStep hi pa pr
      obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap hs ha
      have eq := (unique b ⟨hb, sumStep⟩).trans (unique r ⟨hr, actual⟩).symm
      first
      | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![ps, codomain] 0 1).mp pm.1).2 i hi
        have ey := (unique y edge).trans (unique b pb).symm
        exact ey.symm ▸ eq ▸ pr
      | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![scaled, codomain] 0 1).mp sm.1).2 i hi
        have ey := (unique y edge).trans (unique r pr).symm
        exact ey.symm ▸ eq.symm ▸ pb

/-- Construct the internal linear map induced by a function on indices. -/
theorem exists_fiberSumLinearMap (model : Models E ZF)
    {w domain codomain projection scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetSquare targetAdd targetZero targetProduct targetAction : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (sourceSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (targetSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (sourceSpec : ∀ f, E f source ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero f support)
    (targetSpec : ∀ f, E f target ↔ Realize E ![f, codomain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E codomain scalarZero f support)
    (projectionOn : Realize E ![projection, domain] (functionOn 0 1))
    (sourceAddSpec : PointwiseSpec E domain scalars source scalarAdd sourceAdd)
    (sourceActionSpec : ActionSpec E domain scalars source scalarMul sourceAction)
    (targetAddSpec : PointwiseSpec E codomain scalars target scalarAdd targetAdd)
    (targetActionSpec : ActionSpec E codomain scalars target scalarMul targetAction)
    : ∃ pushforward, LinearBetween E scalars source target sourceAdd targetAdd sourceAction targetAction pushforward ∧
      (∀ vector result, EdgeSpec E pushforward vector result ↔ E vector source ∧
        Realize E ![result, codomain] (functionOn 0 1) ∧
        ∀ index value, EdgeSpec E result index value ↔ E index codomain ∧
          ∃ masked, FiberMaskSpec E domain projection scalarZero vector index masked ∧
            CoefficientSum E w scalars scalarAdd scalarZero domain masked value) := by
  obtain ⟨pushforward, maps, spec⟩ := InternalFiberSumMap.exists_fiberSumMap E model omegaSpec
    field.scalarLaws.addGroup field.scalarLaws.addComm projectionOn sourceSpec targetSpec
  exact ⟨pushforward, fiberSumMap_linear E model omegaSpec field sourceSpace targetSpace sourceSpec
    sourceAddSpec sourceActionSpec targetAddSpec targetActionSpec maps spec, spec⟩

/-- Construct the fiber-sum map and its augmentation kernel. -/
theorem exists_fiberSumLinearMap_with_kernel (model : Models E ZF)
    {w domain codomain projection scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetSquare targetAdd targetZero targetProduct targetAction : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (sourceSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (targetSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (sourceSpec : ∀ f, E f source ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero f support)
    (targetSpec : ∀ f, E f target ↔ Realize E ![f, codomain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E codomain scalarZero f support)
    (projectionOn : Realize E ![projection, domain] (functionOn 0 1))
    (sourceAddSpec : PointwiseSpec E domain scalars source scalarAdd sourceAdd)
    (sourceActionSpec : ActionSpec E domain scalars source scalarMul sourceAction)
    (targetAddSpec : PointwiseSpec E codomain scalars target scalarAdd targetAdd)
    (targetActionSpec : ActionSpec E codomain scalars target scalarMul targetAction)
    : ∃ pushforward kernel,
      LinearBetween E scalars source target sourceAdd targetAdd sourceAction targetAction pushforward ∧
      (∀ vector result, EdgeSpec E pushforward vector result ↔ E vector source ∧
        Realize E ![result, codomain] (functionOn 0 1) ∧
        ∀ index value, EdgeSpec E result index value ↔ E index codomain ∧
          ∃ masked, FiberMaskSpec E domain projection scalarZero vector index masked ∧
            CoefficientSum E w scalars scalarAdd scalarZero domain masked value) ∧
      (∀ f, E f kernel ↔ E f source ∧ EdgeSpec E pushforward f targetZero) ∧
      InternalSubspaceCosets.SubspaceClosure E scalars source sourceAdd sourceZero sourceAction kernel := by
  obtain ⟨pushforward, linear, spec⟩ := exists_fiberSumLinearMap E model omegaSpec field sourceSpace targetSpace
    sourceSpec targetSpec projectionOn sourceAddSpec sourceActionSpec targetAddSpec targetActionSpec
  have sourceCart : Realize E ![sourceSquare, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![sourceSquare, source, source] 0 1 2).mpr
      ((realize_cartesian E ![sourceSquare, source] 0 1 1).mp sourceSpace.additiveGroup.2.1)
  have whole : InternalSubspaceCosets.SubspaceClosure E scalars source sourceAdd sourceZero sourceAction source := by
    refine ⟨fun _ hx => hx, sourceSpace.additiveGroup.1, ?_, sourceSpace.additiveGroup.2.2.2.2.2, ?_⟩
    · intro x y z hx hy step
      obtain ⟨pair, ordered, edge⟩ := step
      have hp := ((realize_cartesian E ![sourceSquare, source, source] 0 1 2).mp sourceCart pair).mpr
        ⟨x, y, hx, hy, ordered⟩
      exact ((realize_mapsTo E ![sourceAdd, sourceSquare, source] 0 1 2).mp sourceSpace.additiveGroup.2.2.1).2 pair z hp edge
    · intro a x y ha hx step
      obtain ⟨pair, ordered, edge⟩ := step
      have hp := ((realize_cartesian E ![sourceProduct, scalars, source] 0 1 2).mp sourceSpace.productCart pair).mpr
        ⟨a, x, ha, hx, ordered⟩
      exact ((realize_mapsTo E ![sourceAction, sourceProduct, source] 0 1 2).mp sourceSpace.actionMap).2 pair y hp edge
  obtain ⟨kernel, kernelSpec, kernelSub⟩ :=
    InternalLinearMapKernel.exists_linearMapKernel E model field sourceSpace whole targetSpace linear
  exact ⟨pushforward, kernel, linear, spec, kernelSpec, kernelSub⟩

end OAI.PartitionConsistency.InternalFiberSumLinearity

end

/- InternalLinearKernelCosets · Frederico Cançado, CC BY 4.0. -/
section

/-! Equal images differ by an internal kernel vector. -/

namespace OAI.PartitionConsistency.InternalLinearKernelCosets

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionVectorSpace InternalFields InternalSubspaceCosets
open InternalWeightedBlockAdditivity InternalLinearMapKernel InternalDiagonalFunctionalComplete

variable {M : Type*} (E : M → M → Prop)

/-- An internal vector space is a subspace of itself. -/
theorem whole_is_subspace {scalars scalarAdd scalarMul scalarZero one
    source square add zero product action : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one source square add zero product action) :
    SubspaceClosure E scalars source add zero action source := by
  have cart : Realize E ![square, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, source, source] 0 1 2).mpr
      ((realize_cartesian E ![square, source] 0 1 1).mp space.additiveGroup.2.1)
  refine ⟨fun _ hx => hx, space.additiveGroup.1, ?_, space.additiveGroup.2.2.2.2.2, ?_⟩
  · intro x y z hx hy step
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![square, source, source] 0 1 2).mp cart pair).mpr ⟨x, y, hx, hy, ordered⟩
    exact ((realize_mapsTo E ![add, square, source] 0 1 2).mp space.additiveGroup.2.2.1).2 pair z hp edge
  · intro scalar x y hs hx step
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![product, scalars, source] 0 1 2).mp space.productCart pair).mpr
      ⟨scalar, x, hs, hx, ordered⟩
    exact ((realize_mapsTo E ![action, product, source] 0 1 2).mp space.actionMap).2 pair y hp edge

/-- Two vectors with the same image under an internal linear map are related
by addition of a vector in its internal kernel. -/
theorem equal_images_kernel_coset (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetSquare targetAdd targetZero targetProduct targetAction hom kernel x y image : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (sourceSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (targetSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (linear : LinearBetween E scalars source target sourceAdd targetAdd sourceAction targetAction hom)
    (kernelSpec : ∀ v, E v kernel ↔ E v source ∧ EdgeSpec E hom v targetZero)
    (hx : E x source) (hy : E y source)
    (imageX : EdgeSpec E hom x image) (imageY : EdgeSpec E hom y image) :
    CosetRelated E sourceAdd kernel x y := by
  have sourceCart : Realize E ![sourceSquare, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![sourceSquare, source, source] 0 1 2).mpr
      ((realize_cartesian E ![sourceSquare, source] 0 1 1).mp sourceSpace.additiveGroup.2.1)
  have targetCart : Realize E ![targetSquare, target, target] (cartesian 0 1 2) :=
    (realize_cartesian E ![targetSquare, target, target] 0 1 2).mpr
      ((realize_cartesian E ![targetSquare, target] 0 1 1).mp targetSpace.additiveGroup.2.1)
  have homInfo := (realize_mapsTo E ![hom, source, target] 0 1 2).mp linear.1
  have imageIn := homInfo.2 x image hx imageX
  have zeroEdge := linearBetween_subspace_zero E model field sourceSpace (whole_is_subspace E sourceSpace) targetSpace linear
  obtain ⟨neg, negIn, xNeg, _⟩ := sourceSpace.additiveGroup.2.2.2.2.2 x hx
  obtain ⟨k, ⟨kIn, negY⟩, _⟩ := existsUnique_stepValue E model sourceCart sourceSpace.additiveGroup.2.2.1 negIn hy
  obtain ⟨out, ⟨_, xk⟩, _⟩ := existsUnique_stepValue E model sourceCart sourceSpace.additiveGroup.2.2.1 hx kIn
  have outEq := sourceSpace.additiveGroup.2.2.2.1 x neg y sourceZero k y out hx negIn hy
    xNeg negY (sourceSpace.additiveGroup.2.2.2.2.1 y hy).1 xk
  obtain ⟨negImage, negEdge, _⟩ := ((realize_functionOn E ![hom, source] 0 1).mp homInfo.1).2 neg negIn
  have negImageIn := homInfo.2 neg negImage negIn negEdge
  obtain ⟨kImage, kEdge, _⟩ := ((realize_functionOn E ![hom, source] 0 1).mp homInfo.1).2 k kIn
  have kImageIn := homInfo.2 k kImage kIn kEdge
  obtain ⟨first, ⟨_, firstStep⟩, _⟩ := existsUnique_stepValue E model targetCart
    targetSpace.additiveGroup.2.2.1 imageIn negImageIn
  have firstEq := linear.2.1 x neg sourceZero image negImage targetZero first hx negIn xNeg
    imageX negEdge zeroEdge firstStep
  subst first
  obtain ⟨second, ⟨_, secondStep⟩, _⟩ := existsUnique_stepValue E model targetCart
    targetSpace.additiveGroup.2.2.1 negImageIn imageIn
  have secondEq := targetSpace.addComm image negImage targetZero second imageIn negImageIn firstStep secondStep
  have kEq := linear.2.1 neg y k negImage image kImage second negIn hy negY negEdge imageY kEdge secondStep
  have kZero : kImage = targetZero := kEq.trans secondEq.symm
  have kernelIn := (kernelSpec k).mpr ⟨kIn, kZero ▸ kEdge⟩
  exact ⟨k, kernelIn, outEq ▸ xk⟩

end OAI.PartitionConsistency.InternalLinearKernelCosets

end

/- InternalFiberSumCoordinates · Frederico Cançado, CC BY 4.0. -/
section

/-! Images of coordinate vectors under the internal fiber-sum map. -/

namespace OAI.PartitionConsistency.InternalFiberSumCoordinates

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionSpaces InternalPointwiseLaws
open InternalFiniteCoefficientSum InternalSingleValueSum InternalFiberSumGraph

variable {M : Type*} (E : M → M → Prop)

/-- The fiber-sum map sends the vector supported at `selected` with value `v`
to the vector supported at its image with the same value. -/
theorem fiberSumMap_coordinate (model : Models E ZF)
    {w domain codomain projection scalars square add zero source target pushforward
      selected image vector result v : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E scalars square add zero)
    (comm : ∀ a b ab ba, E a scalars → E b scalars →
      StepValue E add a b ab → StepValue E add b a ba → ab = ba)
    (projectionMap : Realize E ![projection, domain, codomain] (mapsTo 0 1 2))
    (sourceSpec : ∀ f, E f source ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (targetSpec : ∀ f, E f target ↔ Realize E ![f, codomain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E codomain zero f support)
    (pushMap : Realize E ![pushforward, source, target] (mapsTo 0 1 2))
    (pushSpec : ∀ f g, EdgeSpec E pushforward f g ↔ E f source ∧
      Realize E ![g, codomain] (functionOn 0 1) ∧
      ∀ index value, EdgeSpec E g index value ↔ E index codomain ∧
        ∃ masked, FiberMaskSpec E domain projection zero f index masked ∧
          CoefficientSum E w scalars add zero domain masked value)
    (selectedIn : E selected domain) (valueIn : E v scalars)
    (projectionEdge : EdgeSpec E projection selected image)
    (vectorIn : E vector source)
    (vectorValues : ∀ x a, EdgeSpec E vector x a ↔ E x domain ∧
      ((x = selected ∧ a = v) ∨ (x ≠ selected ∧ a = zero)))
    (pushEdge : EdgeSpec E pushforward vector result) :
    ∀ index value, EdgeSpec E result index value ↔ E index codomain ∧
      ((index = image ∧ value = v) ∨ (index ≠ image ∧ value = zero)) := by
  classical
  have projectionInfo := (realize_mapsTo E ![projection, domain, codomain] 0 1 2).mp projectionMap
  have imageIn := projectionInfo.2 selected image selectedIn projectionEdge
  have vectorData := (sourceSpec vector).mp vectorIn
  have vectorOn := ((realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp vectorData.1).1
  have pushInfo := (realize_mapsTo E ![pushforward, source, target] 0 1 2).mp pushMap
  have resultIn := pushInfo.2 vector result vectorIn pushEdge
  have resultOn := ((realize_mapsTo E ![result, codomain, scalars] 0 1 2).mp ((targetSpec result).mp resultIn).1).1
  have originalZero (x a : M) (ne : x ≠ selected) (edge : EdgeSpec E vector x a) : a = zero :=
    ((vectorValues x a).mp edge).2.elim (fun h => (ne h.1).elim) And.right
  have maskOnImage : FiberMaskSpec E domain projection zero vector image vector := by
    refine ⟨vectorOn, ?_⟩
    intro x a
    constructor
    · intro edge
      have hx := ((vectorValues x a).mp edge).1
      by_cases hp : EdgeSpec E projection x image
      · exact ⟨hx, .inl ⟨hp, edge⟩⟩
      · have ne : x ≠ selected := fun eq => hp (eq.symm ▸ projectionEdge)
        exact ⟨hx, .inr ⟨hp, originalZero x a ne edge⟩⟩
    · rintro ⟨hx, h | h⟩
      · exact h.2
      · have ne : x ≠ selected := fun eq => h.1 (eq.symm ▸ projectionEdge)
        exact (vectorValues x a).mpr ⟨hx, .inr ⟨ne, h.2⟩⟩
  obtain ⟨support, finite, supportSpec⟩ := vectorData.2
  have vectorSum := singleValue_coefficientSum E model omegaSpec group comm valueIn selectedIn
    vectorData.1 vectorValues finite supportSpec
  have imageValue : EdgeSpec E result image v :=
    (((pushSpec vector result).mp pushEdge).2.2 image v).mpr ⟨imageIn, vector, maskOnImage, vectorSum⟩
  obtain ⟨zeroVector, zeroIn, zeroValues⟩ := exists_zeroVector E model group.1 sourceSpec
  obtain ⟨zeroMap, zeroSupport, zeroFinite, zeroSupportSpec⟩ := (sourceSpec zeroVector).mp zeroIn
  have zeroCoordinate (x a : M) : EdgeSpec E zeroVector x a ↔ E x domain ∧
      ((x = selected ∧ a = zero) ∨ (x ≠ selected ∧ a = zero)) := by
    rw [zeroValues x a]
    constructor
    · rintro ⟨hx, rfl⟩
      by_cases eq : x = selected
      · exact ⟨hx, .inl ⟨eq, rfl⟩⟩
      · exact ⟨hx, .inr ⟨eq, rfl⟩⟩
    · rintro ⟨hx, h | h⟩ <;> exact ⟨hx, h.2⟩
  have zeroSum := singleValue_coefficientSum E model omegaSpec group comm group.1 selectedIn
    zeroMap zeroCoordinate zeroFinite zeroSupportSpec
  have outside (index : M) (hi : E index codomain) (ne : index ≠ image) : EdgeSpec E result index zero := by
    have selectedNot : ¬ EdgeSpec E projection selected index := by
      intro other
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![projection, domain] 0 1).mp projectionInfo.1).2 selected selectedIn
      exact ne ((unique index other).trans (unique image projectionEdge).symm)
    have maskZero : FiberMaskSpec E domain projection zero vector index zeroVector := by
      refine ⟨((realize_mapsTo E ![zeroVector, domain, scalars] 0 1 2).mp zeroMap).1, ?_⟩
      intro x a
      constructor
      · intro edge
        obtain ⟨hx, eq⟩ := (zeroValues x a).mp edge
        by_cases hp : EdgeSpec E projection x index
        · have xn : x ≠ selected := fun e => selectedNot (e ▸ hp)
          exact ⟨hx, .inl ⟨hp, (vectorValues x a).mpr ⟨hx, .inr ⟨xn, eq⟩⟩⟩⟩
        · exact ⟨hx, .inr ⟨hp, eq⟩⟩
      · rintro ⟨hx, h | h⟩
        · have xn : x ≠ selected := fun e => selectedNot (e ▸ h.1)
          exact (zeroValues x a).mpr ⟨hx, originalZero x a xn h.2⟩
        · exact (zeroValues x a).mpr ⟨hx, h.2⟩
    exact (((pushSpec vector result).mp pushEdge).2.2 index zero).mpr ⟨hi, zeroVector, maskZero, zeroSum⟩
  intro index value
  constructor
  · intro edge
    have hi := edge_mem_domain E resultOn edge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![result, codomain] 0 1).mp resultOn).2 index hi
    by_cases eq : index = image
    · subst index
      exact ⟨hi, .inl ⟨rfl, (unique value edge).trans (unique v imageValue).symm⟩⟩
    · exact ⟨hi, .inr ⟨eq, (unique value edge).trans (unique zero (outside index hi eq)).symm⟩⟩
  · rintro ⟨hi, h | h⟩
    · obtain ⟨rfl, rfl⟩ := h
      exact imageValue
    · obtain ⟨ne, rfl⟩ := h
      exact outside index hi ne

/-- Coordinate vectors lying over the same index differ by a vector in the
augmentation kernel of the linear fiber-sum map. -/
theorem sameFiber_coordinates_kernel_coset (model : Models E ZF)
    {w domain codomain projection scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetSquare targetAdd targetZero targetProduct targetAction pushforward kernel
      x y image ex ey value : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (sourceSpace : InternalFunctionVectorSpace.VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (targetSpace : InternalFunctionVectorSpace.VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (projectionMap : Realize E ![projection, domain, codomain] (mapsTo 0 1 2))
    (sourceSpec : ∀ f, E f source ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero f support)
    (targetSpec : ∀ f, E f target ↔ Realize E ![f, codomain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E codomain scalarZero f support)
    (linear : InternalWeightedBlockAdditivity.LinearBetween E scalars source target sourceAdd targetAdd sourceAction targetAction pushforward)
    (pushSpec : ∀ f g, EdgeSpec E pushforward f g ↔ E f source ∧
      Realize E ![g, codomain] (functionOn 0 1) ∧
      ∀ index a, EdgeSpec E g index a ↔ E index codomain ∧
        ∃ masked, FiberMaskSpec E domain projection scalarZero f index masked ∧
          CoefficientSum E w scalars scalarAdd scalarZero domain masked a)
    (kernelSpec : ∀ f, E f kernel ↔ E f source ∧ EdgeSpec E pushforward f targetZero)
    (hx : E x domain) (hy : E y domain) (valueIn : E value scalars)
    (px : EdgeSpec E projection x image) (py : EdgeSpec E projection y image)
    (exIn : E ex source) (eyIn : E ey source)
    (exValues : ∀ i a, EdgeSpec E ex i a ↔ E i domain ∧
      ((i = x ∧ a = value) ∨ (i ≠ x ∧ a = scalarZero)))
    (eyValues : ∀ i a, EdgeSpec E ey i a ↔ E i domain ∧
      ((i = y ∧ a = value) ∨ (i ≠ y ∧ a = scalarZero))) :
    InternalSubspaceCosets.CosetRelated E sourceAdd kernel ex ey := by
  have info := (realize_mapsTo E ![pushforward, source, target] 0 1 2).mp linear.1
  obtain ⟨outX, edgeX, _⟩ := ((realize_functionOn E ![pushforward, source] 0 1).mp info.1).2 ex exIn
  obtain ⟨outY, edgeY, _⟩ := ((realize_functionOn E ![pushforward, source] 0 1).mp info.1).2 ey eyIn
  have outXIn := info.2 ex outX exIn edgeX
  have outYIn := info.2 ey outY eyIn edgeY
  have outXValues := fiberSumMap_coordinate E model omegaSpec field.scalarLaws.addGroup field.scalarLaws.addComm
    projectionMap sourceSpec targetSpec linear.1 pushSpec hx valueIn px exIn exValues edgeX
  have outYValues := fiberSumMap_coordinate E model omegaSpec field.scalarLaws.addGroup field.scalarLaws.addComm
    projectionMap sourceSpec targetSpec linear.1 pushSpec hy valueIn py eyIn eyValues edgeY
  have outXOn := ((realize_mapsTo E ![outX, codomain, scalars] 0 1 2).mp ((targetSpec outX).mp outXIn).1).1
  have outYOn := ((realize_mapsTo E ![outY, codomain, scalars] 0 1 2).mp ((targetSpec outY).mp outYIn).1).1
  have eq := InternalPointwiseOperations.graph_eq_of_edges E model outYOn outXOn
    (fun i a => (outYValues i a).trans (outXValues i a).symm)
  change outY = outX at eq
  subst outY
  exact InternalLinearKernelCosets.equal_images_kernel_coset E model field sourceSpace targetSpace linear kernelSpec exIn eyIn edgeX edgeY

end OAI.PartitionConsistency.InternalFiberSumCoordinates

end

/- InternalKernelComplementFibers · Frederico Cançado, CC BY 4.0. -/
section

/-! A complement of a kernel-fixing map is constant on the map's fibers. -/

namespace OAI.PartitionConsistency.InternalKernelComplementFibers

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFields InternalSubspaceCosets
open InternalWeightedBlockAdditivity InternalProjectionLinearity InternalLinearComplement InternalLinearKernelCosets

variable {M : Type*} (E : M → M → Prop)

/-- If an internal linear endomorphism fixes the kernel of a linear map,
its complementary endomorphism is constant on each fiber of that map. -/
theorem exists_complement_constant_on_fibers (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetSquare targetAdd targetZero targetProduct targetAction hom kernel operator : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (sourceSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (targetSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (linear : LinearBetween E scalars source target sourceAdd targetAdd sourceAction targetAction hom)
    (kernelSpec : ∀ v, E v kernel ↔ E v source ∧ EdgeSpec E hom v targetZero)
    (operatorLinear : LinearMapSpec E scalars source sourceAdd sourceAction operator)
    (fixes : ∀ k, E k kernel → EdgeSpec E operator k k) :
    ∃ complement, LinearMapSpec E scalars source sourceAdd sourceAction complement ∧
      (∀ x tx cx, E x source → EdgeSpec E operator x tx → EdgeSpec E complement x cx →
        StepValue E sourceAdd tx cx x) ∧
      ∀ x y image cx cy, E x source → E y source → EdgeSpec E hom x image → EdgeSpec E hom y image →
        EdgeSpec E complement x cx → EdgeSpec E complement y cy → cx = cy := by
  obtain ⟨complement, complementLinear, equation⟩ := exists_linearComplement E model sourceSpace operatorLinear
  have compInfo := (realize_mapsTo E ![complement, source, source] 0 1 2).mp complementLinear.1
  have kills (k : M) (hk : E k kernel) : EdgeSpec E complement k sourceZero := by
    have kIn := ((kernelSpec k).mp hk).1
    obtain ⟨ck, ckEdge, _⟩ := ((realize_functionOn E ![complement, source] 0 1).mp compInfo.1).2 k kIn
    have eq := (complement_swaps_zero_and_fixed E model sourceSpace complementLinear.1 equation kIn ckEdge).1 (fixes k hk)
    exact eq ▸ ckEdge
  refine ⟨complement, complementLinear, equation, ?_⟩
  intro x y image cx cy hx hy hxImage hyImage xEdge yEdge
  obtain ⟨k, hk, xk⟩ := equal_images_kernel_coset E model field sourceSpace targetSpace linear kernelSpec hx hy hxImage hyImage
  have kIn := ((kernelSpec k).mp hk).1
  have cxIn := compInfo.2 x cx hx xEdge
  have zeroStep := (sourceSpace.additiveGroup.2.2.2.2.1 cx cxIn).2
  have eq := complementLinear.2.1 x k y cx sourceZero cy cx hx kIn xk xEdge (kills k hk) yEdge zeroStep
  exact eq.symm

end OAI.PartitionConsistency.InternalKernelComplementFibers

end

/- InternalKernelRetractionFiberSupports · Frederico Cançado, CC BY 4.0. -/
section

/-! A kernel retraction yields finite supports meeting the fibers. -/

namespace OAI.PartitionConsistency.InternalKernelRetractionFiberSupports

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFunctionVectorSpace InternalFields
open InternalHeterogeneousActions InternalPointwiseOperations InternalProjectionLinearity InternalWeightedBlockAdditivity
open InternalUniformCoordinateVectors InternalFiberSumCoordinates InternalFiberSumGraph InternalFiberSumFinite
open InternalKernelComplementFibers InternalVectorSupports InternalCodedFiniteSupports InternalFiniteCoefficientSum

variable {M : Type*} (E : M → M → Prop)

/-- A linear retraction onto the augmentation kernel gives an internal finite
support witness for the original surjection. -/
theorem kernelRetraction_gives_fiberSupports (model : Models E ZF)
    {w domain codomain projection scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetSquare targetAdd targetZero targetProduct targetAction pushforward kernel operator : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (onto : Realize E ![projection, domain, codomain] (surjection 0 1 2))
    (sourceSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (targetSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (sourceSpec : ∀ f, E f source ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero f support)
    (targetSpec : ∀ f, E f target ↔ Realize E ![f, codomain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E codomain scalarZero f support)
    (linear : LinearBetween E scalars source target sourceAdd targetAdd sourceAction targetAction pushforward)
    (pushSpec : ∀ f g, EdgeSpec E pushforward f g ↔ E f source ∧
      Realize E ![g, codomain] (functionOn 0 1) ∧
      ∀ index a, EdgeSpec E g index a ↔ E index codomain ∧
        ∃ masked, FiberMaskSpec E domain projection scalarZero f index masked ∧
          CoefficientSum E w scalars scalarAdd scalarZero domain masked a)
    (kernelSpec : ∀ f, E f kernel ↔ E f source ∧ EdgeSpec E pushforward f targetZero)
    (operatorLinear : LinearMapSpec E scalars source sourceAdd sourceAction operator)
    (operatorRange : ∀ f g, E f source → EdgeSpec E operator f g → E g kernel)
    (operatorFixes : ∀ k, E k kernel → EdgeSpec E operator k k) :
    ∃ supports, FiniteSupportWitness E domain codomain projection supports := by
  have projectionMap := ((realize_surjection E ![projection, domain, codomain] 0 1 2).mp onto).1
  obtain ⟨coordinateProduct, family, coordCart, coordMap, coordSpec⟩ :=
    exists_uniformCoordinateVectors E model field.scalarLaws.addGroup.1 sourceSpec
  obtain ⟨complement, complementLinear, equation, constant⟩ :=
    exists_complement_constant_on_fibers E model field sourceSpace targetSpace linear kernelSpec operatorLinear operatorFixes
  let φ : Formula 4 := stepValue 0 2 1 3
  have meaning (x vector : M) : Realize E (Fin.snoc (Fin.snoc ![family, one] x) vector) φ ↔
      StepValue E family x one vector := by
    simpa [φ, Fin.snoc, Fin.castLT, Fin.castPred] using (realize_stepValue E (Fin.snoc (Fin.snoc ![family, one] x) vector) 0 2 1 3)
  have coordinateTotal (x : M) (hx : E x domain) :
      ∃! vector, Realize E (Fin.snoc (Fin.snoc ![family, one] x) vector) φ := by
    obtain ⟨vector, ⟨_, step⟩, unique⟩ :=
      existsUnique_heterogeneousStepValue E model coordCart coordMap hx field.scalarLaws.oneIn
    refine ⟨vector, (meaning x vector).mpr step, ?_⟩
    intro other ho
    have otherStep := (meaning x other).mp ho
    obtain ⟨pair, ordered, edge⟩ := otherStep
    have hp := ((realize_cartesian E ![coordinateProduct, domain, scalars] 0 1 2).mp coordCart pair).mpr
      ⟨x, one, hx, field.scalarLaws.oneIn, ordered⟩
    have otherIn := ((realize_mapsTo E ![family, coordinateProduct, source] 0 1 2).mp coordMap).2 pair other hp edge
    exact unique other ⟨otherIn, pair, ordered, edge⟩
  obtain ⟨coordinates, coordinatesOn, coordEdges⟩ := exists_functionGraph E model φ ![family, one] domain coordinateTotal
  have coordEdge (x vector : M) : EdgeSpec E coordinates x vector ↔ E x domain ∧ StepValue E family x one vector :=
    (realize_edge E ![coordinates, x, vector] 0 1 2).symm.trans
      ((coordEdges x vector).trans (and_congr_right fun _ => meaning x vector))
  have coordinatesMap : Realize E ![coordinates, domain, source] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![coordinates, domain, source] 0 1 2).mpr ⟨coordinatesOn, ?_⟩
    intro x vector hx edge
    obtain ⟨_, pair, ordered, familyEdge⟩ := (coordEdge x vector).mp edge
    have hp := ((realize_cartesian E ![coordinateProduct, domain, scalars] 0 1 2).mp coordCart pair).mpr
      ⟨x, one, hx, field.scalarLaws.oneIn, ordered⟩
    exact ((realize_mapsTo E ![family, coordinateProduct, source] 0 1 2).mp coordMap).2 pair vector hp familyEdge
  obtain ⟨localVectors, localMap, localEdges⟩ := exists_composition E model coordinatesMap complementLinear.1
  have coordInfo := (realize_mapsTo E ![coordinates, domain, source] 0 1 2).mp coordinatesMap
  have compInfo := (realize_mapsTo E ![complement, source, source] 0 1 2).mp complementLinear.1
  have opInfo := (realize_mapsTo E ![operator, source, source] 0 1 2).mp operatorLinear.1
  have pushInfo := (realize_mapsTo E ![pushforward, source, target] 0 1 2).mp linear.1
  have localInfo := (realize_mapsTo E ![localVectors, domain, source] 0 1 2).mp localMap
  have targetOn (f : M) (hf : E f target) : Realize E ![f, codomain] (functionOn 0 1) :=
    ((realize_mapsTo E ![f, codomain, scalars] 0 1 2).mp ((targetSpec f).mp hf).1).1
  have coordinateValues (x vector : M) (hx : E x domain) (edge : EdgeSpec E coordinates x vector) :
      ∀ t a, EdgeSpec E vector t a ↔ E t domain ∧
        ((t = x ∧ a = one) ∨ (t ≠ x ∧ a = scalarZero)) :=
    ((coordSpec x one vector hx field.scalarLaws.oneIn).mp ((coordEdge x vector).mp edge).2).2
  have pushCoordinate (x vector image output : M) (hx : E x domain)
      (p : EdgeSpec E projection x image) (ce : EdgeSpec E coordinates x vector)
      (pe : EdgeSpec E pushforward vector output) :
      ∀ i a, EdgeSpec E output i a ↔ E i codomain ∧
        ((i = image ∧ a = one) ∨ (i ≠ image ∧ a = scalarZero)) :=
    fiberSumMap_coordinate E model omegaSpec field.scalarLaws.addGroup field.scalarLaws.addComm
      projectionMap sourceSpec targetSpec linear.1 pushSpec hx field.scalarLaws.oneIn p
      (coordInfo.2 x vector hx ce) (coordinateValues x vector hx ce) pe
  apply exists_fiberSupports_of_vectors E model onto localInfo.1
  · intro x y i vx vy hx hy px py lx ly
    obtain ⟨_, ex, exEdge, cxEdge⟩ := (localEdges x vx).mp lx
    obtain ⟨_, ey, eyEdge, cyEdge⟩ := (localEdges y vy).mp ly
    have exIn := coordInfo.2 x ex hx exEdge
    have eyIn := coordInfo.2 y ey hy eyEdge
    obtain ⟨outX, pushX, _⟩ := ((realize_functionOn E ![pushforward, source] 0 1).mp pushInfo.1).2 ex exIn
    obtain ⟨outY, pushY, _⟩ := ((realize_functionOn E ![pushforward, source] 0 1).mp pushInfo.1).2 ey eyIn
    have oxIn := pushInfo.2 ex outX exIn pushX
    have oyIn := pushInfo.2 ey outY eyIn pushY
    have valuesX := pushCoordinate x ex i outX hx px exEdge pushX
    have valuesY := pushCoordinate y ey i outY hy py eyEdge pushY
    have eq := graph_eq_of_edges E model (targetOn outY oyIn) (targetOn outX oxIn)
      (fun j a => (valuesY j a).trans (valuesX j a).symm)
    subst outY
    exact constant ex ey outX vx vy exIn eyIn pushX pushY cxEdge cyEdge
  · intro x vector hx edge
    have vectorIn := localInfo.2 x vector hx edge
    exact ((sourceSpec vector).mp vectorIn).2
  · intro x i vector hx px edge
    obtain ⟨_, ex, exEdge, complementEdge⟩ := (localEdges x vector).mp edge
    have exIn := coordInfo.2 x ex hx exEdge
    have vectorIn := compInfo.2 ex vector exIn complementEdge
    obtain ⟨part, partEdge, _⟩ := ((realize_functionOn E ![operator, source] 0 1).mp opInfo.1).2 ex exIn
    have partKernel := operatorRange ex part exIn partEdge
    have partIn := ((kernelSpec part).mp partKernel).1
    have partPush := ((kernelSpec part).mp partKernel).2
    obtain ⟨imageEx, imageExEdge, _⟩ := ((realize_functionOn E ![pushforward, source] 0 1).mp pushInfo.1).2 ex exIn
    obtain ⟨imageV, imageVEdge, _⟩ := ((realize_functionOn E ![pushforward, source] 0 1).mp pushInfo.1).2 vector vectorIn
    have imageVIn := pushInfo.2 vector imageV vectorIn imageVEdge
    have decomposition := equation ex part vector exIn partEdge complementEdge
    have identityStep := (targetSpace.additiveGroup.2.2.2.2.1 imageV imageVIn).1
    have same := linear.2.1 part vector ex targetZero imageV imageEx imageV partIn vectorIn
      decomposition partPush imageVEdge imageExEdge identityStep
    have imageValues := pushCoordinate x ex i imageEx hx px exEdge imageExEdge
    have iIn := ((realize_mapsTo E ![projection, domain, codomain] 0 1 2).mp projectionMap).2 x i hx px
    have oneEdge : EdgeSpec E imageEx i one := (imageValues i one).mpr ⟨iIn, .inl ⟨rfl, rfl⟩⟩
    have imageVOne : EdgeSpec E imageV i one := same ▸ oneEdge
    obtain ⟨_, masked, mask, sum⟩ := ((pushSpec vector imageV).mp imageVEdge).2.2 i one |>.mp imageVOne
    obtain ⟨z, c, hz, pz, vc, nc⟩ :=
      nonzero_fiberSum_has_input E model omegaSpec field.scalarLaws.addGroup mask sum (Ne.symm field.distinct)
    exact ⟨z, c, hz, vc, nc, pz⟩

/-- A kernel retraction supplies a section when the domain is ordinal-powerset coded. -/
theorem kernelRetraction_gives_codedSection (model : Models E ZF)
    {w domain codomain projection scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetSquare targetAdd targetZero targetProduct targetAction pushforward kernel operator : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (onto : Realize E ![projection, domain, codomain] (surjection 0 1 2))
    (sourceSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (targetSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (sourceSpec : ∀ f, E f source ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero f support)
    (targetSpec : ∀ f, E f target ↔ Realize E ![f, codomain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E codomain scalarZero f support)
    (linear : LinearBetween E scalars source target sourceAdd targetAdd sourceAction targetAction pushforward)
    (pushSpec : ∀ f g, EdgeSpec E pushforward f g ↔ E f source ∧
      Realize E ![g, codomain] (functionOn 0 1) ∧
      ∀ index a, EdgeSpec E g index a ↔ E index codomain ∧
        ∃ masked, FiberMaskSpec E domain projection scalarZero f index masked ∧
          CoefficientSum E w scalars scalarAdd scalarZero domain masked a)
    (kernelSpec : ∀ f, E f kernel ↔ E f source ∧ EdgeSpec E pushforward f targetZero)
    (operatorLinear : LinearMapSpec E scalars source sourceAdd sourceAction operator)
    (operatorRange : ∀ f g, E f source → EdgeSpec E operator f g → E g kernel)
    (operatorFixes : ∀ k, E k kernel → EdgeSpec E operator k k)
    (coding : InternalCodedSections.CodedByOrdinalPowerset E domain) :
    ∃ sectionGraph, InternalCodedSections.Section E projection domain codomain sectionGraph := by
  obtain ⟨supports, witness⟩ := kernelRetraction_gives_fiberSupports E model omegaSpec field onto
    sourceSpace targetSpace sourceSpec targetSpec linear pushSpec kernelSpec operatorLinear operatorRange operatorFixes
  exact section_of_coded_finiteSupports E model coding witness

end OAI.PartitionConsistency.InternalKernelRetractionFiberSupports

end

/- InternalCodedKernelSection · Frederico Cançado, CC BY 4.0. -/
section

/-! A coded augmentation-kernel basis yields a section. -/

namespace OAI.PartitionConsistency.InternalCodedKernelSection

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionSpaces InternalFunctionVectorSpace InternalFields InternalFixedFieldBasis
open InternalLinearBasis InternalSubspaceCosets InternalWeightedBlockAdditivity InternalCodedSections
open InternalFiniteCoefficientSum InternalFiberSumGraph InternalCodedBasisRetraction InternalKernelRetractionFiberSupports

variable {M : Type*} (E : M → M → Prop)

/-- Under encoded fixed-field bases, a coded basis of the augmentation kernel
provides a section of the given coded surjection. -/
theorem codedKernelBasis_gives_codedSection (model : Models E ZF)
    {w domain codomain projection scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetSquare targetAdd targetZero targetProduct targetAction pushforward kernel
      subSquare subAdd subProduct subAction basis alphabet evalProduct eval : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (onto : Realize E ![projection, domain, codomain] (surjection 0 1 2))
    (sourceSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (targetSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (sourceSpec : ∀ f, E f source ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero f support)
    (targetSpec : ∀ f, E f target ↔ Realize E ![f, codomain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E codomain scalarZero f support)
    (linear : LinearBetween E scalars source target sourceAdd targetAdd sourceAction targetAction pushforward)
    (pushSpec : ∀ f g, EdgeSpec E pushforward f g ↔ E f source ∧
      Realize E ![g, codomain] (functionOn 0 1) ∧
      ∀ index a, EdgeSpec E g index a ↔ E index codomain ∧
        ∃ masked, FiberMaskSpec E domain projection scalarZero f index masked ∧
          CoefficientSum E w scalars scalarAdd scalarZero domain masked a)
    (kernelSpec : ∀ f, E f kernel ↔ E f source ∧ EdgeSpec E pushforward f targetZero)
    (kernelSub : SubspaceClosure E scalars source sourceAdd sourceZero sourceAction kernel)
    (kernelSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      kernel subSquare subAdd sourceZero subProduct subAction)
    (addForward : ∀ x y z, StepValue E subAdd x y z → StepValue E sourceAdd x y z)
    (addBack : ∀ x y z, E x kernel → E y kernel → StepValue E sourceAdd x y z → StepValue E subAdd x y z)
    (actionForward : ∀ a x y, StepValue E subAction a x y → StepValue E sourceAction a x y)
    (actionBack : ∀ a x y, E a scalars → E x kernel → StepValue E sourceAction a x y → StepValue E subAction a x y)
    (setup : CombinationSetup E scalars kernel subAdd subAction alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars kernel basis scalarZero sourceZero alphabet eval)
    (basisCoding : CodedByOrdinalPowerset E basis)
    (domainCoding : CodedByOrdinalPowerset E domain) :
    ∃ sectionGraph, Section E projection domain codomain sectionGraph := by
  obtain ⟨operator, operatorLinear, operatorRange, operatorFixes⟩ :=
    bases_retract_subspace_with_codedBasis E model omegaSpec field bases sourceSpace kernelSub kernelSpace
      addForward addBack actionForward actionBack setup basisSpec basisCoding
  exact kernelRetraction_gives_codedSection E model omegaSpec field onto sourceSpace targetSpace sourceSpec targetSpec
    linear pushSpec kernelSpec operatorLinear operatorRange operatorFixes domainCoding

end OAI.PartitionConsistency.InternalCodedKernelSection

end

/- InternalCodedSubspaceBasisReduction · Frederico Cançado, CC BY 4.0. -/
section

/-! The remaining coded-basis lemma implies the fixed-field choice result. -/

namespace OAI.PartitionConsistency.InternalCodedSubspaceBasisReduction

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionSpaces InternalFunctionVectorSpace InternalFunctionVectorSpaceSpecs
open InternalFields InternalFixedFieldBasis InternalLinearBasis InternalSubspaceCosets InternalSubspaceVectorSpace
open InternalFiberSumLinearity InternalCodedSections InternalCodedKernelSection

variable {M : Type*} (E : M → M → Prop)

/-- The precise remaining basis-coding statement for subspaces of finite
support function spaces over a fixed internal field. -/
def CodedBasisForFiniteSubspaces (scalars scalarAdd scalarMul scalarZero one : M) : Prop :=
  ∀ w domain source sourceSquare sourceAdd sourceZero sourceProduct sourceAction kernel
    kernelSquare kernelAdd kernelProduct kernelAction alphabet evalProduct eval,
    Realize E ![w] (omega 0) → CodedByOrdinalPowerset E domain →
    VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction →
    (∀ f, E f source ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero f support) →
    SubspaceClosure E scalars source sourceAdd sourceZero sourceAction kernel →
    VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      kernel kernelSquare kernelAdd sourceZero kernelProduct kernelAction →
    (∀ x y z, StepValue E kernelAdd x y z → StepValue E sourceAdd x y z) →
    (∀ x y z, E x kernel → E y kernel → StepValue E sourceAdd x y z → StepValue E kernelAdd x y z) →
    (∀ a x y, StepValue E kernelAction a x y → StepValue E sourceAction a x y) →
    (∀ a x y, E a scalars → E x kernel → StepValue E sourceAction a x y → StepValue E kernelAction a x y) →
    CombinationSetup E scalars kernel kernelAdd kernelAction alphabet evalProduct eval →
    ∃ basis, BasisSpec E w scalars kernel basis scalarZero sourceZero alphabet eval ∧
      CodedByOrdinalPowerset E basis

/-- Assuming the stated coded-basis lemma, the encoded fixed-field basis
principle gives sections for all ordinal-powerset-coded surjections. -/
theorem codedSections_of_codedSubspaceBases (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (codedBases : CodedBasisForFiniteSubspaces E scalars scalarAdd scalarMul scalarZero one) :
    CodedSectionPrinciple E := by
  intro domain codomain projection onto domainCoding
  obtain ⟨w, wInductive, wLeast⟩ := exists_omega E model
  have hw := (realize_omega E ![w] 0).mpr ⟨wInductive, wLeast⟩
  obtain ⟨source, sourceSquare, sourceAdd, sourceZero, sourceProduct, sourceAction,
    sourceSpace, sourceSpec, _, sourceAddSpec, sourceActionSpec⟩ :=
    exists_finiteSupportVectorSpaceWithSpecs E model (domain := domain) field.scalarLaws
  obtain ⟨target, targetSquare, targetAdd, targetZero, targetProduct, targetAction,
    targetSpace, targetSpec, _, targetAddSpec, targetActionSpec⟩ :=
    exists_finiteSupportVectorSpaceWithSpecs E model (domain := codomain) field.scalarLaws
  have projectionOn := ((realize_mapsTo E ![projection, domain, codomain] 0 1 2).mp
    ((realize_surjection E ![projection, domain, codomain] 0 1 2).mp onto).1).1
  obtain ⟨pushforward, kernel, linear, pushSpec, kernelSpec, kernelSub⟩ :=
    exists_fiberSumLinearMap_with_kernel E model hw field sourceSpace targetSpace sourceSpec targetSpec
      projectionOn sourceAddSpec sourceActionSpec targetAddSpec targetActionSpec
  obtain ⟨kernelSquare, kernelAdd, kernelProduct, kernelAction, kernelSpace,
    addForward, addBack, actionForward, actionBack⟩ := exists_subspaceVectorSpace E model sourceSpace kernelSub
  have kernelCart : Realize E ![kernelSquare, kernel, kernel] (cartesian 0 1 2) :=
    (realize_cartesian E ![kernelSquare, kernel, kernel] 0 1 2).mpr
      ((realize_cartesian E ![kernelSquare, kernel] 0 1 1).mp kernelSpace.additiveGroup.2.1)
  obtain ⟨alphabet, evalProduct, eval, setup⟩ := exists_combinationSetup E model
    kernelSpace.productCart kernelSpace.actionMap kernelCart kernelSpace.additiveGroup.2.2.1
  obtain ⟨basis, basisSpec, basisCoding⟩ := codedBases w domain source sourceSquare sourceAdd sourceZero
    sourceProduct sourceAction kernel kernelSquare kernelAdd kernelProduct kernelAction alphabet evalProduct eval
    hw domainCoding sourceSpace sourceSpec kernelSub kernelSpace addForward addBack actionForward actionBack setup
  exact codedKernelBasis_gives_codedSection E model hw field bases onto sourceSpace targetSpace sourceSpec targetSpec
    linear pushSpec kernelSpec kernelSub kernelSpace addForward addBack actionForward actionBack setup basisSpec basisCoding domainCoding

/-- The explicit coded-basis lemma, together with the encoded fixed-field
basis principle, implies AC in every model of ZF. -/
theorem AC_of_codedSubspaceBases (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (codedBases : CodedBasisForFiniteSubspaces E scalars scalarAdd scalarMul scalarZero one) :
    Realize E Fin.elim0 AC :=
  AC_of_codedSections E model (codedSections_of_codedSubspaceBases E model field bases codedBases)

end OAI.PartitionConsistency.InternalCodedSubspaceBasisReduction

end

/- InternalFixedFieldChoiceComplete · Frederico Cançado, CC BY 4.0. -/
section

/-! Fixed-field basis hypothesis implies choice in internal models of ZF. -/

namespace OAI.PartitionConsistency.InternalFixedFieldChoiceComplete

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionSpaces InternalFunctionVectorSpace InternalFunctionVectorSpaceSpecs
open InternalFields InternalFixedFieldBasis InternalLinearBasis InternalSubspaceCosets InternalSubspaceVectorSpace
open InternalFiberSumLinearity InternalCodedSections InternalCodedKernelSection InternalCodedInheritedBasis

variable {M : Type*} (E : M → M → Prop)

/-- The fixed-field basis principle gives sections of every surjection whose
domain embeds into the powerset of an ordinal. -/
theorem codedSections_of_fixedFieldBases (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one) :
    CodedSectionPrinciple E := by
  intro domain codomain projection onto domainCoding
  obtain ⟨w, wInductive, wLeast⟩ := exists_omega E model
  have hw := (realize_omega E ![w] 0).mpr ⟨wInductive, wLeast⟩
  obtain ⟨source, sourceSquare, sourceAdd, sourceZero, sourceProduct, sourceAction,
    sourceSpace, sourceSpec, sourceZeroValues, sourceAddSpec, sourceActionSpec⟩ :=
    exists_finiteSupportVectorSpaceWithSpecs E model (domain := domain) field.scalarLaws
  obtain ⟨target, targetSquare, targetAdd, targetZero, targetProduct, targetAction,
    targetSpace, targetSpec, _, targetAddSpec, targetActionSpec⟩ :=
    exists_finiteSupportVectorSpaceWithSpecs E model (domain := codomain) field.scalarLaws
  have projectionOn := ((realize_mapsTo E ![projection, domain, codomain] 0 1 2).mp
    ((realize_surjection E ![projection, domain, codomain] 0 1 2).mp onto).1).1
  obtain ⟨pushforward, kernel, linear, pushSpec, kernelSpec, kernelSub⟩ :=
    exists_fiberSumLinearMap_with_kernel E model hw field sourceSpace targetSpace sourceSpec targetSpec
      projectionOn sourceAddSpec sourceActionSpec targetAddSpec targetActionSpec
  obtain ⟨kernelSquare, kernelAdd, kernelProduct, kernelAction, kernelSpace,
    addForward, addBack, actionForward, actionBack⟩ := exists_subspaceVectorSpace E model sourceSpace kernelSub
  have kernelCart : Realize E ![kernelSquare, kernel, kernel] (cartesian 0 1 2) :=
    (realize_cartesian E ![kernelSquare, kernel, kernel] 0 1 2).mpr
      ((realize_cartesian E ![kernelSquare, kernel] 0 1 1).mp kernelSpace.additiveGroup.2.1)
  obtain ⟨alphabet, evalProduct, eval, setup⟩ := exists_combinationSetup E model
    kernelSpace.productCart kernelSpace.actionMap kernelCart kernelSpace.additiveGroup.2.2.1
  obtain ⟨basis, basisSpec, basisCoding⟩ := pointwiseFiniteSubspace_has_codedBasis E model hw field bases domainCoding
    sourceSpace sourceSpec sourceAddSpec sourceActionSpec sourceZeroValues kernelSub kernelSpace
    addForward addBack actionForward actionBack setup
  exact codedKernelBasis_gives_codedSection E model hw field bases onto sourceSpace targetSpace sourceSpec targetSpec
    linear pushSpec kernelSpec kernelSub kernelSpace addForward addBack actionForward actionBack setup basisSpec basisCoding domainCoding

/-- In every model of ZF, a basis for every vector space over a fixed field
implies the internal axiom of choice. -/
theorem AC_of_fixedFieldBases (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one) :
    Realize E Fin.elim0 AC :=
  AC_of_codedSections E model (codedSections_of_fixedFieldBases E model field bases)

/-- The first-order fixed-field basis-implies-choice target holds in every
model of ZF. -/
theorem realize_fixedFieldBasisImpliesAC_of_ZF (model : Models E ZF) :
    Realize E Fin.elim0 fixedFieldBasisImpliesAC := by
  apply (realize_fixedFieldBasisImpliesAC E).mpr
  intro scalars square add mul zero one field bases
  exact AC_of_fixedFieldBases E model field bases

/-- First-order completeness converts the all-models result to a finite
formal derivation from the ZF theory. -/
theorem derives_fixedFieldBasisImpliesAC :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 fixedFieldBasisImpliesAC) := by
  classical
  let sentence := fixedFieldBasisImpliesAC
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_fixedFieldBasisImpliesAC_of_ZF member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩







end OAI.PartitionConsistency.InternalFixedFieldChoiceComplete

end

/- InternalFixedFieldBasisEquivalence · Frederico Cançado, CC BY 4.0. -/
section

/-! The encoded fixed-field basis principle is equivalent to Choice. -/

namespace OAI.PartitionConsistency.InternalFixedFieldBasisEquivalence

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFields InternalFixedFieldBasis InternalLinearBasis InternalLeastCodes
open InternalFullChoiceGraphs InternalFixedFieldChoiceComplete InternalGreedyBasis

variable {M : Type*} (E : M → M → Prop)

/-- In every model of ZF, Choice gives a basis for every internally encoded
vector space over each internally encoded field. -/
theorem basesForField_of_AC (model : Models E ZF) (choice : Realize E Fin.elim0 AC)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one) :
    BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one := by
  intro vectors square add zero product action alphabet evalProduct eval w omegaSpec space setup
  have ordered := all_sets_wellorderable_of_AC E model choice vectors
  obtain ⟨bound, forward, boundOrd, injective, surjective⟩ :=
    exists_ordinalBijection_of_wellorderable E model ordered
  obtain ⟨enumeration, _, enumSurj, _⟩ := exists_inverse_bijection E model injective surjective
  exact basis_of_ordinal_surjection E model omegaSpec field space setup boundOrd enumSurj

/-- For each internal field, the encoded basis principle is equivalent to
the internal Axiom of Choice. -/
def fixedFieldBasisIffAC : Sentence :=
  .all (.all (.all (.all (.all (.all
    ((fieldTable 0 1 2 3 4 5).imp
      ((basesForField 0 1 2 3 4 5).iff (rename Fin.elim0 AC))))))))

theorem realize_fixedFieldBasisIffAC :
    Realize E Fin.elim0 fixedFieldBasisIffAC ↔
      ∀ scalars square add mul zero one,
        FieldTable E scalars square add mul zero one →
        (BasesForField E scalars square add mul zero one ↔ Realize E Fin.elim0 AC) := by
  have envEq (u : Fin 6 → M) : u ∘ Fin.elim0 = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  simp [fixedFieldBasisIffAC, Formula.iff, Realize, realize_fieldTable, realize_basesForField, envEq,
    Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

/-- The encoded equivalence holds in every model of the full first-order ZF
theory. -/
theorem realize_fixedFieldBasisIffAC_of_ZF (model : Models E ZF) :
    Realize E Fin.elim0 fixedFieldBasisIffAC := by
  apply (realize_fixedFieldBasisIffAC E).mpr
  intro scalars square add mul zero one field
  exact ⟨AC_of_fixedFieldBases E model field, fun choice => basesForField_of_AC E model choice field⟩

/-- First-order completeness yields a finite derivation of the encoded
fixed-field basis equivalence from ZF. -/
theorem derives_fixedFieldBasisIffAC :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 fixedFieldBasisIffAC) := by
  classical
  let sentence := fixedFieldBasisIffAC
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_fixedFieldBasisIffAC_of_ZF member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalFixedFieldBasisEquivalence

end
