import InternalDiagonalSumLinearity
import InternalBasisNonzero

/-! The diagonal functional with zero preservation derived from linearity. -/

namespace OAI.PartitionConsistency.InternalDiagonalFunctionalComplete

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFields InternalBasisNonzero
open InternalHeterogeneousActions InternalPointwiseLaws InternalScalarActionLaws
open InternalHeterogeneousActionLaws InternalSubspaceCosets InternalWeightedBlockAdditivity
open InternalAdditiveFunctional InternalFunctionSpaces InternalFiniteCoefficientSum
open InternalDiagonalSumMap InternalDiagonalSumLinearity

variable {M : Type*} (E : M → M → Prop)

/-- A linear map from an internal subspace to another internal vector space
sends the ambient zero vector to the target zero. -/
theorem linearBetween_subspace_zero (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction values
      target targetSquare targetAdd targetZero targetProduct targetAction hom : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (baseSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction)
    (sub : SubspaceClosure E scalars base baseAdd baseZero baseAction values)
    (targetSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (linear : LinearBetween E scalars values target baseAdd targetAdd baseAction targetAction hom) :
    EdgeSpec E hom baseZero targetZero := by
  have info := (realize_mapsTo E ![hom, values, target] 0 1 2).mp linear.1
  obtain ⟨image, imageEdge, _⟩ := ((realize_functionOn E ![hom, values] 0 1).mp info.1).2 baseZero sub.zeroIn
  have imageIn := info.2 baseZero image sub.zeroIn imageEdge
  obtain ⟨a, ⟨_, baseStep⟩, _⟩ := existsUnique_heterogeneousStepValue E model
    baseSpace.productCart baseSpace.actionMap field.scalarLaws.addGroup.1 baseSpace.additiveGroup.1
  obtain ⟨b, ⟨_, targetStep⟩, _⟩ := existsUnique_heterogeneousStepValue E model
    targetSpace.productCart targetSpace.actionMap field.scalarLaws.addGroup.1 imageIn
  have ea := zeroScalar_action E model field baseSpace baseSpace.additiveGroup.1 baseStep
  have eb := zeroScalar_action E model field targetSpace imageIn targetStep
  subst a
  subst b
  have same := linear.2.2 scalarZero baseZero baseZero image image targetZero
    field.scalarLaws.addGroup.1 sub.zeroIn baseStep imageEdge imageEdge targetStep
  exact same ▸ imageEdge

/-- Construct the diagonal scalar functional with the zero-image condition
proved from the product-valued map's linearity. -/
theorem exists_diagonalSumFunctional_of_linear (model : Models E ZF)
    {w domain scalars scalarSquare scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction values
      products productSquare productAdd productZero productProduct productAction hom
      vectors addOp vectorZero action inputs : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (baseSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction)
    (sub : SubspaceClosure E scalars base baseAdd baseZero baseAction values)
    (productSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      products productSquare productAdd productZero productProduct productAction)
    (productAddSpec : PointwiseSpec E domain scalars products scalarAdd productAdd)
    (productActionSpec : ActionSpec E domain scalars products scalarMul productAction)
    (productZeroSpec : ∀ x y, EdgeSpec E productZero x y ↔ E x domain ∧ y = scalarZero)
    (homLinear : LinearBetween E scalars values products baseAdd productAdd baseAction productAction hom)
    (inputsSub : SubspaceClosure E scalars vectors addOp vectorZero action inputs)
    (inputsSpec : ∀ f, E f inputs → Realize E ![f, domain, values] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain baseZero f support)
    (inputAddSpec : PointwiseSpec E domain base vectors baseAdd addOp)
    (inputActionSpec : HeterogeneousActionSpec E domain scalars base vectors baseAction action) :
    ∃ sumMap, AdditiveFunctional E inputs scalars addOp scalarAdd sumMap ∧
      (∀ scalar f sf a b, E scalar scalars → E f inputs → StepValue E action scalar f sf →
        EdgeSpec E sumMap f a → EdgeSpec E sumMap sf b → StepValue E scalarMul scalar a b) ∧
      (∀ f result, EdgeSpec E sumMap f result ↔ E f inputs ∧
        ∃ graph, DiagonalGraph E domain f hom graph ∧
          CoefficientSum E w scalars scalarAdd scalarZero domain graph result) := by
  have zeroEdge := linearBetween_subspace_zero E model field baseSpace sub productSpace homLinear
  have zeroImage (g x y : M) (edge : EdgeSpec E hom baseZero g) (hx : E x domain)
      (gy : EdgeSpec E g x y) : y = scalarZero := by
    have info := (realize_mapsTo E ![hom, values, products] 0 1 2).mp homLinear.1
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![hom, values] 0 1).mp info.1).2 baseZero sub.zeroIn
    have eq := (unique g edge).trans (unique productZero zeroEdge).symm
    subst g
    exact ((productZeroSpec x y).mp gy).2
  exact exists_diagonalSumFunctional E model omegaSpec field productSpace productAddSpec productActionSpec
    homLinear zeroImage inputsSub inputsSpec inputAddSpec inputActionSpec

end OAI.PartitionConsistency.InternalDiagonalFunctionalComplete
