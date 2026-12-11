import InternalFixedFieldBasis
import InternalProductVectorSpace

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
