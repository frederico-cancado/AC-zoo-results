import InternalCoordinateTransposeAgreement
import InternalNormalizeFunctional
import InternalVectorValuedDirectSum
import InternalDirectSumSubspace

/-! Product-valued linear maps extend from subspaces under the basis hypothesis. -/

namespace OAI.PartitionConsistency.InternalProductMapExtension

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalFunctionSpaces InternalFunctionVectorSpace InternalFields InternalFixedFieldBasis
open InternalPointwiseLaws InternalScalarActionLaws InternalHeterogeneousActionLaws InternalSubspaceCosets
open InternalWeightedBlockAdditivity InternalVectorValuedDirectSum InternalDirectSumSubspace
open InternalDiagonalFunctionalComplete InternalNormalizeFunctional InternalUniformCoordinateVectors
open InternalCoordinateTranspose InternalCoordinateLinearity InternalCoordinateTransposeLinear InternalCoordinateTransposeAgreement

variable {M : Type*} (E : M → M → Prop)

/-- If every internal vector space over the given field has a basis, every
internal linear map from an internal subspace into a full function product
extends to the ambient vector space. -/
theorem bases_extend_linearMap_to_product (model : Models E ZF)
    {w domain scalars scalarSquare scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction values
      products productSquare productAdd productZero productProduct productAction hom : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (baseSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction)
    (sub : SubspaceClosure E scalars base baseAdd baseZero baseAction values)
    (productSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      products productSquare productAdd productZero productProduct productAction)
    (productFull : ∀ f, E f products ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (productAddSpec : PointwiseSpec E domain scalars products scalarAdd productAdd)
    (productActionSpec : ActionSpec E domain scalars products scalarMul productAction)
    (productZeroSpec : ∀ x y, EdgeSpec E productZero x y ↔ E x domain ∧ y = scalarZero)
    (homLinear : LinearBetween E scalars values products baseAdd productAdd baseAction productAction hom) :
    ∃ extension, LinearBetween E scalars base products baseAdd productAdd baseAction productAction extension ∧
      ∀ x y, E x values → EdgeSpec E hom x y → EdgeSpec E extension x y := by
  obtain ⟨vectors, square, addOp, z, product, action, directSpace, finite, zeroValues, addSpec, actionSpec⟩ :=
    exists_vectorValuedDirectSum E model field baseSpace
  obtain ⟨inputs, inputSub, inputFull⟩ :=
    exists_directSumSubspace E model baseSpace sub directSpace finite zeroValues addSpec actionSpec
  obtain ⟨sumMap, sumLinear, sumScale, sumSpec⟩ :=
    exists_diagonalSumFunctional_of_linear E model omegaSpec field baseSpace sub productSpace
      productAddSpec productActionSpec productZeroSpec homLinear inputSub
      (fun f hf => (inputFull f).mp hf) addSpec actionSpec
  obtain ⟨functional, functionalLinear, functionalScale, agrees⟩ :=
    scalarFunctional_extension_of_bases E model field bases directSpace inputSub sumLinear sumScale
  obtain ⟨coordinateProduct, family, coordinateCart, coordinateMap, familySpec⟩ :=
    exists_uniformCoordinateVectors E model baseSpace.additiveGroup.1 finite
  have coordinateSpec (i v f : M) (hi : E i domain) (hv : E v base)
      (step : StepValue E family i v f) : CoordinateSpec E domain baseZero i v f :=
    (familySpec i v f hi hv).mp step
  obtain ⟨extension, extensionMap, extensionSpec⟩ :=
    exists_coordinateTranspose E model coordinateCart coordinateMap functionalLinear.1 productFull
  have extensionLinear := coordinateTranspose_linear E model field baseSpace addSpec actionSpec
    coordinateCart coordinateMap coordinateSpec functionalLinear functionalScale productSpace
    productAddSpec productActionSpec extensionMap extensionSpec
  have agreement := coordinateTranspose_agrees E model omegaSpec field baseSpace sub productSpace productFull
    productZeroSpec homLinear finite inputFull coordinateCart coordinateMap coordinateSpec sumSpec
    functionalLinear.1 agrees extensionMap extensionSpec
  exact ⟨extension, extensionLinear, agreement⟩

end OAI.PartitionConsistency.InternalProductMapExtension
