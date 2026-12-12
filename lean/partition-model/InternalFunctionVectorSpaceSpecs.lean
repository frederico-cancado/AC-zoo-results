import InternalProductVectorSpace

/-! Vector-space constructions retaining their pointwise specifications. -/

namespace OAI.PartitionConsistency.InternalFunctionVectorSpaceSpecs

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalWordFold InternalGroupTable InternalPointwiseLaws
open InternalPointwiseInverses InternalPointwiseOperations InternalScalarActions
open InternalScalarActionLaws InternalFunctionVectorSpace InternalProductVectorSpace

variable {M : Type*} (E : M → M → Prop)

theorem exists_finiteSupportVectorSpaceWithSpecs (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one : M}
    (scalar : ScalarLaws E scalars scalarSquare add mul zero one) :
    ∃ vectors square addOp z product action,
      VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) ∧
      (∀ x y, EdgeSpec E z x y ↔ E x domain ∧ y = zero) ∧
      PointwiseSpec E domain scalars vectors add addOp ∧
      ActionSpec E domain scalars vectors mul action := by
  obtain ⟨vectors, square, addOp, z, addGroup, finite, zValues, addSpec⟩ :=
    exists_finiteSupportGroup E model scalar.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalar.addGroup.2.1)
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp addGroup.2.1)
  obtain ⟨product, action, cart, maps, actionValues⟩ :=
    exists_finiteSupportAction E model scalar.addGroup.1 scalarCart scalar.mulMap scalar.zeroAbsorbs finite
  have actionSpec : ActionSpec E domain scalars vectors mul action :=
    ⟨fun f hf => ((finite f).mp hf).1, actionValues⟩
  refine ⟨vectors, square, addOp, z, product, action, ?_, finite, zValues, addSpec, actionSpec⟩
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

theorem exists_productVectorSpaceWithZeroSpec (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one : M}
    (scalar : ScalarLaws E scalars scalarSquare add mul zero one) :
    ∃ vectors square addOp z product action,
      VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
      (∀ x y, EdgeSpec E z x y ↔ E x domain ∧ y = zero) ∧
      PointwiseSpec E domain scalars vectors add addOp ∧
      ActionSpec E domain scalars vectors mul action := by
  obtain ⟨vectors, square, addOp, z, addGroup, full, zValues, addSpec⟩ :=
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
  refine ⟨vectors, square, addOp, z, product, action, ?_, full, zValues, addSpec, actionSpec⟩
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


#print axioms exists_finiteSupportVectorSpaceWithSpecs
#print axioms exists_productVectorSpaceWithZeroSpec

end OAI.PartitionConsistency.InternalFunctionVectorSpaceSpecs
