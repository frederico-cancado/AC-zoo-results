import InternalCharacterMasks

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
