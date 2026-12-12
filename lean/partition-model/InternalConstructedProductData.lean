import InternalConstructedCharacterHartogsProposals

/-! Retain the product-space basis alongside the uniform proposal construction. -/

namespace OAI.PartitionConsistency.InternalConstructedProductData

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionSpaces InternalBasisCoordinates InternalWellOrderCodes InternalOrdinalRecursion
open InternalFunctionVectorSpace InternalLinearBasis InternalProjectionLinearity InternalSortedFiniteSubsets
open InternalPointwiseLaws InternalScalarActionLaws InternalHartogs InternalPointReachabilitySystem
open InternalConstructedCharacterHartogsProposals InternalEmbeddingOrdinals InternalCardinalMinima
open InternalOwnerHartogs InternalCoordinateFamily InternalFixedFieldBasis InternalFiniteOrdinalTypes
open InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

theorem bases_construct_uniformCharacterHartogs_withProductData (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one indices characters : M}
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (ordinalIndices : Realize E ![indices] (ordinal 0))
    (charactersSub : ∀ c, E c characters → ∀ i, E i c → E i indices) :
    ∃ w theta characterFinite hartogsTarget bound basis eligibles priorities runs
      domain vectors square add zero product action alphabet evalProduct eval,
      (∀ a, E a characterFinite ↔ (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula) ∧
      Realize E ![w] (omega 0) ∧
      Realize E ![hartogsTarget, characterFinite, w] (cartesian 0 1 2) ∧
      Realize E ![hartogsTarget, theta] (hartogsFor 0 1) ∧
      Realize E ![characters, bound] (hartogsFor 0 1) ∧
      Realize E ![domain, characters, theta] (cartesian 0 1 2) ∧
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action ∧
      CombinationSetup E scalars vectors add action alphabet evalProduct eval ∧
      BasisSpec E w scalars vectors basis scalarZero zero alphabet eval ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
      PointwiseSpec E domain scalars vectors scalarAdd add ∧
      ActionSpec E domain scalars vectors scalarMul action ∧
      Realize E ![eligibles, basis] (functionOn 0 1) ∧
      Realize E ![priorities, basis] (functionOn 0 1) ∧
      Realize E ![runs, characters] (functionOn 0 1) ∧
      (∀ point eligible priority, EdgeSpec E eligibles point eligible → EdgeSpec E priorities point priority →
        WellOrderCode E eligible priority) ∧
      ∀ character graph, E character characters → EdgeSpec E runs character graph →
        Realize E ![graph, bound] (functionOn 0 1) ∧
        ∀ i block, E i bound → EdgeSpec E graph i block →
          Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
          (∀ b, E b block → E b basis ∧ ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible) ∧
          ∀ j old b, E j i → EdgeSpec E graph j old → E b old → ¬ E b block := by
  obtain ⟨characterFinite, w, hartogsTarget, theta, characterFiniteSpec, omegaSpec, hartogsProduct, hartogs⟩ :=
    exists_finiteSubsetHartogsSetup E model characters
  have ordinalTheta := ((realize_hartogsFor E ![hartogsTarget, theta] 0 1).mp hartogs).1
  obtain ⟨bound, boundSpec, _⟩ := existsUnique_hartogs E model characters
  have characterHartogs := (realize_hartogsFor E ![characters, bound] 0 1).mpr boundSpec
  have ordinalBound := boundSpec.1
  obtain ⟨domain, coordinateProduct⟩ := exists_cartesian E model characters theta
  obtain ⟨vectors, square, add, zero, product, action, alphabet, evalProduct, eval, otherW, basis,
    coordinateSubsets, family, zeroVector, units, space, full, addSpec, actionSpec, otherOmega, setup,
    basisSpec, familyOn, coordinateSubsetValues, familyValues, familyLinear, zeroIn, sameZero, zeroValues, unitInj, unitValues⟩ :=
      exists_characterProductWithUnits E model (domain := domain) (indices := indices) field bases
  have sameW := omega_unique E model otherOmega omegaSpec
  subst otherW
  subst zeroVector
  have zeroGraph := ((realize_mapsTo E ![zero, domain, scalars] 0 1 2).mp ((full zero).mp zeroIn)).1
  obtain ⟨eligibles, priorities, runs, eligibleOn, prioritiesOn, runsOn, prioritySpec, good⟩ :=
    exists_constructedUniformCharacterHartogsProposals E model omegaSpec field space setup basisSpec ordinalTheta ordinalBound characterHartogs ordinalIndices charactersSub
      familyOn (fun i op _ edge => familyLinear i op edge) characterFiniteSpec hartogsProduct hartogs coordinateProduct full
      addSpec actionSpec zeroGraph zeroValues unitInj unitValues coordinateSubsetValues familyValues scalarZero
  exact ⟨w, theta, characterFinite, hartogsTarget, bound, basis, eligibles, priorities, runs,
    domain, vectors, square, add, zero, product, action, alphabet, evalProduct, eval, characterFiniteSpec, omegaSpec,
    hartogsProduct, hartogs, characterHartogs, coordinateProduct, space, setup, basisSpec, full, addSpec, actionSpec,
    eligibleOn, prioritiesOn, runsOn, prioritySpec, good⟩


#print axioms bases_construct_uniformCharacterHartogs_withProductData

end OAI.PartitionConsistency.InternalConstructedProductData
