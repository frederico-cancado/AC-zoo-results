import InternalScalarActionLaws

/-!
# Internal vector-space laws for finitely supported functions

The scalar laws are explicit hypotheses about internal operation tables. The
result constructs an internal additive group and scalar action and verifies
all four module laws by the previously checked pointwise arguments.
-/

namespace OAI.PartitionConsistency.InternalFunctionVectorSpace

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalWordFold InternalGroupTable InternalPointwiseLaws
open InternalPointwiseInverses InternalScalarActions InternalScalarActionLaws

variable {M : Type*} (E : M → M → Prop)

structure ScalarLaws (scalars square add mul zero one : M) : Prop where
  addGroup : GroupTable E scalars square add zero
  oneIn : E one scalars
  mulMap : Realize E ![mul, square, scalars] (mapsTo 0 1 2)
  zeroAbsorbs : ∀ a, E a scalars → StepValue E mul a zero zero
  addComm : ∀ a b l r, E a scalars → E b scalars →
    StepValue E add a b l → StepValue E add b a r → l = r
  mulAssoc : ∀ a b c ab bc l r, E a scalars → E b scalars → E c scalars →
    StepValue E mul a b ab → StepValue E mul b c bc →
    StepValue E mul ab c l → StepValue E mul a bc r → l = r
  mulUnit : ∀ a, E a scalars → StepValue E mul one a a
  vectorDistrib : ∀ a b c bc ab ac l r, E a scalars → E b scalars → E c scalars →
    StepValue E add b c bc → StepValue E mul a b ab → StepValue E mul a c ac →
    StepValue E mul a bc l → StepValue E add ab ac r → l = r
  scalarDistrib : ∀ a b c ab ac bc l r, E a scalars → E b scalars → E c scalars →
    StepValue E add a b ab → StepValue E mul a c ac → StepValue E mul b c bc →
    StepValue E mul ab c l → StepValue E add ac bc r → l = r

/-- An internal additive group and an internal scalar action satisfying the
usual module identities, expressed in terms of the operation graphs. -/
structure VectorSpaceTable (scalars add mul zero one vectors square addOp z product action : M) : Prop where
  additiveGroup : GroupTable E vectors square addOp z
  addComm : ∀ f g l r, E f vectors → E g vectors →
    StepValue E addOp f g l → StepValue E addOp g f r → l = r
  productCart : Realize E ![product, scalars, vectors] (cartesian 0 1 2)
  actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2)
  actionAssoc : ∀ a b ab f bf l r, E a scalars → E b scalars → E ab scalars → E f vectors →
    StepValue E mul a b ab → StepValue E action b f bf → StepValue E action a bf l →
    StepValue E action ab f r → l = r
  actionUnit : ∀ f r, E f vectors → StepValue E action one f r → r = f
  vectorDistrib : ∀ a f g fg af ag l r, E a scalars → E f vectors → E g vectors →
    StepValue E addOp f g fg → StepValue E action a f af → StepValue E action a g ag →
    StepValue E action a fg l → StepValue E addOp af ag r → l = r
  scalarDistrib : ∀ a b ab f af bf l r, E a scalars → E b scalars → E ab scalars → E f vectors →
    StepValue E add a b ab → StepValue E action a f af → StepValue E action b f bf →
    StepValue E action ab f l → StepValue E addOp af bf r → l = r

/-- Construct the finitely supported function vector-space tables over scalar
operations satisfying the indicated algebraic laws. -/
theorem exists_finiteSupportVectorSpace (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one : M}
    (scalar : ScalarLaws E scalars scalarSquare add mul zero one) :
    ∃ vectors square addOp z product action,
      VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) := by
  obtain ⟨vectors, square, addOp, z, addGroup, finite, _, addSpec⟩ :=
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
  refine ⟨vectors, square, addOp, z, product, action, ?_, finite⟩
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

end OAI.PartitionConsistency.InternalFunctionVectorSpace
