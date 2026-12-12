import InternalProductBasisIsomorphism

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

#print axioms bases_characterSpace_retracts_from_product

end OAI.PartitionConsistency.InternalProductCharacterRetraction
