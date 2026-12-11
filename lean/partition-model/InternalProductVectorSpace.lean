import InternalFunctionVectorSpace

/-!
# Internal vector spaces of all functions

The manuscript uses both the finite-support space and the full product of
copies of a fixed field. This constructs the latter in arbitrary ZF models.
-/

namespace OAI.PartitionConsistency.InternalProductVectorSpace

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalWordFold InternalGroupTable InternalPointwiseLaws
open InternalPointwiseInverses InternalPointwiseOperations InternalScalarActions
open InternalScalarActionLaws InternalFunctionVectorSpace

variable {M : Type*} (E : M → M → Prop)

/-- An internal scalar group induces a pointwise group on the full function product. -/
theorem exists_productGroup (model : Models E ZF)
    {domain scalars scalarSquare scalarOp zero : M}
    (scalarGroup : GroupTable E scalars scalarSquare scalarOp zero) :
    ∃ vectors square op z,
      GroupTable E vectors square op z ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
      (∀ x y, EdgeSpec E z x y ↔ E x domain ∧ y = zero) ∧
      PointwiseSpec E domain scalars vectors scalarOp op := by
  obtain ⟨vectors, full⟩ := exists_functionSpace E model domain scalars
  obtain ⟨finiteVectors, finite⟩ := exists_finitelySupportedSpace E model domain scalars zero
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  obtain ⟨square, op, cart, maps, values⟩ :=
    exists_pointwiseOperation E model scalarCart scalarGroup.2.2.1 full
  have spec : PointwiseSpec E domain scalars vectors scalarOp op :=
    ⟨fun f hf => (full f).mp hf, values⟩
  obtain ⟨z, hzFinite, zValues⟩ := exists_zeroVector E model scalarGroup.1 finite
  have hz : E z vectors := (full z).mpr ((finite z).mp hzFinite).1
  have cart' : Realize E ![square, vectors] (cartesian 0 1 1) :=
    (realize_cartesian E ![square, vectors] 0 1 1).mpr
      ((realize_cartesian E ![square, vectors, vectors] 0 1 2).mp cart)
  have group : GroupTable E vectors square op z := by
    refine ⟨hz, cart', maps, ?_, pointwise_unit E model scalarGroup spec hz zValues, ?_⟩
    · intro f g h fg gh l r hf hg hh hfg hgh hl hr
      exact pointwise_assoc E model cart maps spec scalarGroup.2.2.2.1 hf hg hh hfg hgh hl hr
    · intro f hf
      obtain ⟨inv, im, iv⟩ := exists_productInverse E model scalarGroup ((full f).mp hf)
      have hi : E inv vectors := (full inv).mpr im
      have inverse := pointwise_inverse_equations E model scalarGroup spec hz hf hi zValues iv
      exact ⟨inv, hi, inverse⟩
  exact ⟨vectors, square, op, z, group, full, zValues, spec⟩

/-- Full products of a scalar algebra satisfying the stated module laws are
internal vector-space tables. -/
theorem exists_productVectorSpaceWithSpecs (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one : M}
    (scalar : ScalarLaws E scalars scalarSquare add mul zero one) :
    ∃ vectors square addOp z product action,
      VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
      PointwiseSpec E domain scalars vectors add addOp ∧
      ActionSpec E domain scalars vectors mul action := by
  obtain ⟨vectors, square, addOp, z, addGroup, full, _, addSpec⟩ :=
    exists_productGroup E model (domain := domain) scalar.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalar.addGroup.2.1)
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp addGroup.2.1)
  obtain ⟨product, action, cart, maps, actionValues⟩ :=
    exists_functionAction E model scalarCart scalar.mulMap full
  have actionSpec : ActionSpec E domain scalars vectors mul action :=
    ⟨fun f hf => (full f).mp hf, actionValues⟩
  refine ⟨vectors, square, addOp, z, product, action, ?_, full, addSpec, actionSpec⟩
  refine ⟨addGroup, ?_, cart, maps, ?_, ?_, ?_, ?_⟩
  · exact fun f g l r hf hg hl hr =>
      pointwise_comm E model addCart addGroup.2.2.1 addSpec scalar.addComm hf hg hl hr
  · exact fun a b ab f bf l r ha hb hab hf hs hbf hl hr =>
      action_assoc E model cart maps actionSpec scalar.mulAssoc ha hb hab hf hs hbf hl hr
  · exact fun f r hf hr =>
      action_identity E model scalarCart scalar.mulMap cart maps actionSpec scalar.oneIn scalar.mulUnit hf hr
  · exact fun a f g fg af ag l r ha hf hg hfg haf hag hl hr =>
      action_distributes_vector_add E model cart maps addCart addGroup.2.2.1
        actionSpec addSpec scalar.vectorDistrib ha hf hg hfg haf hag hl hr
  · exact fun a b ab f af bf l r ha hb hab hf hs haf hbf hl hr =>
      action_distributes_scalar_add E model cart maps addCart addGroup.2.2.1
        actionSpec addSpec scalar.scalarDistrib ha hb hab hf hs haf hbf hl hr

/-- Full function products carry the indicated internal vector-space tables. -/
theorem exists_productVectorSpace (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one : M}
    (scalar : ScalarLaws E scalars scalarSquare add mul zero one) :
    ∃ vectors square addOp z product action,
      VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) := by
  obtain ⟨vectors, square, addOp, z, product, action, space, full, _, _⟩ :=
    exists_productVectorSpaceWithSpecs E model (domain := domain) scalar
  exact ⟨vectors, square, addOp, z, product, action, space, full⟩

end OAI.PartitionConsistency.InternalProductVectorSpace
