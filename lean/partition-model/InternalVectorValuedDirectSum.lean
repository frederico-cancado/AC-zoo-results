import InternalHeterogeneousActionLaws
import InternalScalarVectorCancellation

/-!
# Internal vector-valued direct sums

Construct the finite-support function space over an arbitrary internal vector
space, with operations defined pointwise in the model of ZF.
-/

namespace OAI.PartitionConsistency.InternalVectorValuedDirectSum

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalWordFold InternalGroupTable InternalPointwiseLaws
open InternalPointwiseInverses InternalFunctionVectorSpace InternalFields
open InternalHeterogeneousActions InternalHeterogeneousActionLaws InternalScalarVectorCancellation

variable {M : Type*} (E : M → M → Prop)

/-- The model contains the direct sum of copies of any internal vector space.
The resulting pointwise tables and their evaluation laws are returned together. -/
theorem exists_vectorValuedDirectSum (model : Models E ZF)
    {domain scalars scalarSquare scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction) :
    ∃ vectors square addOp z product action,
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
        vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, base] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain baseZero f support) ∧
      (∀ x y, EdgeSpec E z x y ↔ E x domain ∧ y = baseZero) ∧
      PointwiseSpec E domain base vectors baseAdd addOp ∧
      HeterogeneousActionSpec E domain scalars base vectors baseAction action := by
  obtain ⟨vectors, square, addOp, z, addGroup, finite, zeroValues, addSpec⟩ :=
    exists_finiteSupportGroup E model space.additiveGroup
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp addGroup.2.1)
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have scalarResult (op a b r : M)
      (opMap : Realize E ![op, scalarSquare, scalars] (mapsTo 0 1 2))
      (ha : E a scalars) (hb : E b scalars) (step : StepValue E op a b r) : E r scalars := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mp scalarCart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![op, scalarSquare, scalars] 0 1 2).mp opMap).2 pair r hp edge
  have baseUnit (v : M) (hv : E v base) : StepValue E baseAction one v v := by
    obtain ⟨r, ⟨_, step⟩, _⟩ := existsUnique_heterogeneousStepValue E model
      space.productCart space.actionMap field.scalarLaws.oneIn hv
    have eq := space.actionUnit v r hv step
    exact eq ▸ step
  have absorbs (scalar : M) (hs : E scalar scalars) :
      StepValue E baseAction scalar baseZero baseZero := by
    obtain ⟨result, ⟨_, step⟩, _⟩ := existsUnique_heterogeneousStepValue E model
      space.productCart space.actionMap hs space.additiveGroup.1
    have eq := scalar_action_zero E model field space hs step
    exact eq ▸ step
  obtain ⟨product, action, cart, maps, actionValues⟩ :=
    exists_heterogeneousFiniteSupportAction E model space.additiveGroup.1
      space.productCart space.actionMap absorbs finite
  have actionSpec : HeterogeneousActionSpec E domain scalars base vectors baseAction action :=
    ⟨fun f hf => ((finite f).mp hf).1, actionValues⟩
  refine ⟨vectors, square, addOp, z, product, action, ?_, finite, zeroValues, addSpec, actionSpec⟩
  refine ⟨addGroup, ?_, cart, maps, ?_, ?_, ?_, ?_⟩
  · exact fun f g l r hf hg hl hr =>
      pointwise_comm E model addCart addGroup.2.2.1 addSpec space.addComm hf hg hl hr
  · exact fun a b ab f bf l r ha hb hab hf hs hbf hl hr =>
      action_assoc E model cart maps actionSpec
        (fun a b c ab bc l r ha hb hc hs hbc hl hr =>
          (space.actionAssoc a b ab c bc r l ha hb
            (scalarResult scalarMul a b ab field.scalarLaws.mulMap ha hb hs) hc hs hbc hr hl).symm)
        ha hb hab hf hs hbf hl hr
  · exact fun f r hf hr =>
      action_identity E model space.productCart space.actionMap cart maps actionSpec
        field.scalarLaws.oneIn baseUnit hf hr
  · exact fun a f g fg af ag l r ha hf hg hfg haf hag hl hr =>
      action_distributes_vector_add E model cart maps addCart addGroup.2.2.1
        actionSpec addSpec space.vectorDistrib ha hf hg hfg haf hag hl hr
  · exact fun a b ab f af bf l r ha hb hab hf hs haf hbf hl hr =>
      action_distributes_scalar_add E model cart maps addCart addGroup.2.2.1
        actionSpec addSpec
        (fun a b c ab ac bc l r ha hb hc hs hac hbc hl hr =>
          space.scalarDistrib a b ab c ac bc l r ha hb
            (scalarResult scalarAdd a b ab field.scalarLaws.addGroup.2.2.1 ha hb hs)
            hc hs hac hbc hl hr)
        ha hb hab hf hs haf hbf hl hr

end OAI.PartitionConsistency.InternalVectorValuedDirectSum
