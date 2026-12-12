import InternalProductMapExtension
import InternalProductCharacterRetraction
import InternalCharacterMasks
import InternalPointwiseLaws
import InternalFiniteRanges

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
