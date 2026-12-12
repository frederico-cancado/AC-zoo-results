import InternalConstructedProductData
import InternalPaddedCharacterCodes
import InternalConstructedBlockSplittingWithSpecs
import InternalBasisCoordinateIsomorphism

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

#print axioms bases_productBasis_with_coordinateIsomorphism

end OAI.PartitionConsistency.InternalProductBasisIsomorphism
