import InternalSubspaceCosets

/-! Restrict the operation tables of an internal vector space to a subspace. -/

namespace OAI.PartitionConsistency.InternalSubspaceVectorSpace

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordFold InternalGroupTable InternalFunctionVectorSpace InternalSubspaceCosets

variable {M : Type*} (E : M → M → Prop)

/-- Restrict an internal binary operation to smaller input carriers when its
outputs lie in the specified smaller output carrier. -/
theorem exists_restrictedBinaryOperation (model : Models E ZF)
    {left right output leftSmall rightSmall outputSmall product operation : M}
    (cart : Realize E ![product, left, right] (cartesian 0 1 2))
    (maps : Realize E ![operation, product, output] (mapsTo 0 1 2))
    (leftSub : ∀ x, E x leftSmall → E x left)
    (rightSub : ∀ x, E x rightSmall → E x right)
    (closed : ∀ x y z, E x leftSmall → E y rightSmall → StepValue E operation x y z → E z outputSmall) :
    ∃ smallProduct smallOperation,
      Realize E ![smallProduct, leftSmall, rightSmall] (cartesian 0 1 2) ∧
      Realize E ![smallOperation, smallProduct, outputSmall] (mapsTo 0 1 2) ∧
      (∀ x y z, StepValue E smallOperation x y z → StepValue E operation x y z) ∧
      ∀ x y z, E x leftSmall → E y rightSmall → StepValue E operation x y z → StepValue E smallOperation x y z := by
  obtain ⟨smallProduct, smallCart⟩ := exists_cartesian E model leftSmall rightSmall
  have subset (pair : M) (hp : E pair smallProduct) : E pair product := by
    obtain ⟨x, y, hx, hy, ordered⟩ :=
      ((realize_cartesian E ![smallProduct, leftSmall, rightSmall] 0 1 2).mp smallCart pair).mp hp
    exact ((realize_cartesian E ![product, left, right] 0 1 2).mp cart pair).mpr
      ⟨x, y, leftSub x hx, rightSub y hy, ordered⟩
  have operationInfo := (realize_mapsTo E ![operation, product, output] 0 1 2).mp maps
  obtain ⟨smallOperation, graph, edges⟩ := exists_graphRestriction E model operationInfo.1 subset
  have smallMap : Realize E ![smallOperation, smallProduct, outputSmall] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![smallOperation, smallProduct, outputSmall] 0 1 2).mpr ⟨graph, ?_⟩
    intro pair result hp edge
    obtain ⟨x, y, hx, hy, ordered⟩ :=
      ((realize_cartesian E ![smallProduct, leftSmall, rightSmall] 0 1 2).mp smallCart pair).mp hp
    exact closed x y result hx hy ⟨pair, ordered, ((edges pair result).mp edge).2⟩
  refine ⟨smallProduct, smallOperation, smallCart, smallMap, ?_, ?_⟩
  · intro x y z step
    obtain ⟨pair, ordered, edge⟩ := step
    exact ⟨pair, ordered, ((edges pair z).mp edge).2⟩
  · intro x y z hx hy step
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![smallProduct, leftSmall, rightSmall] 0 1 2).mp smallCart pair).mpr
      ⟨x, y, hx, hy, ordered⟩
    exact ⟨pair, ordered, (edges pair z).mpr ⟨hp, edge⟩⟩

/-- A closed internal subspace carries the inherited vector-space operations,
with exact comparison of the restricted and ambient operation graphs. -/
theorem exists_subspaceVectorSpace (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action subspace : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (sub : SubspaceClosure E scalars vectors add zero action subspace) :
    ∃ subSquare subAdd subProduct subAction,
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
        subspace subSquare subAdd zero subProduct subAction ∧
      (∀ x y z, StepValue E subAdd x y z → StepValue E add x y z) ∧
      (∀ x y z, E x subspace → E y subspace → StepValue E add x y z → StepValue E subAdd x y z) ∧
      (∀ scalar x y, StepValue E subAction scalar x y → StepValue E action scalar x y) ∧
      ∀ scalar x y, E scalar scalars → E x subspace → StepValue E action scalar x y → StepValue E subAction scalar x y := by
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨subSquare, subAdd, subCart, subMaps, addForward, addBack⟩ :=
    exists_restrictedBinaryOperation E model addCart space.additiveGroup.2.2.1 sub.subset sub.subset sub.addClosed
  obtain ⟨subProduct, subAction, actionCart, actionMaps, actionForward, actionBack⟩ :=
    exists_restrictedBinaryOperation E model space.productCart space.actionMap
      (fun _ h => h) sub.subset sub.scaleClosed
  have group : GroupTable E subspace subSquare subAdd zero := by
    refine ⟨sub.zeroIn, (realize_cartesian E ![subSquare, subspace] 0 1 1).mpr
      ((realize_cartesian E ![subSquare, subspace, subspace] 0 1 2).mp subCart), subMaps, ?_, ?_, ?_⟩
    · intro a b c ab bc x y ha hb hc hab hbc hx hy
      exact space.additiveGroup.2.2.2.1 a b c ab bc x y (sub.subset a ha) (sub.subset b hb) (sub.subset c hc)
        (addForward a b ab hab) (addForward b c bc hbc) (addForward ab c x hx) (addForward a bc y hy)
    · intro a ha
      have unit := space.additiveGroup.2.2.2.2.1 a (sub.subset a ha)
      exact ⟨addBack zero a a sub.zeroIn ha unit.1, addBack a zero a ha sub.zeroIn unit.2⟩
    · intro a ha
      obtain ⟨b, hb, ab, ba⟩ := sub.inverseClosed a ha
      exact ⟨b, hb, addBack a b zero ha hb ab, addBack b a zero hb ha ba⟩
  refine ⟨subSquare, subAdd, subProduct, subAction, ?_, addForward, addBack, actionForward, actionBack⟩
  refine ⟨group, ?_, actionCart, actionMaps, ?_, ?_, ?_, ?_⟩
  · intro f g l r hf hg hl hr
    exact space.addComm f g l r (sub.subset f hf) (sub.subset g hg) (addForward f g l hl) (addForward g f r hr)
  · intro a b ab f bf l r ha hb hab hf hs hbf hl hr
    exact space.actionAssoc a b ab f bf l r ha hb hab (sub.subset f hf) hs
      (actionForward b f bf hbf) (actionForward a bf l hl) (actionForward ab f r hr)
  · intro f r hf hr
    exact space.actionUnit f r (sub.subset f hf) (actionForward one f r hr)
  · intro a f g fg af ag l r ha hf hg hfg haf hag hl hr
    exact space.vectorDistrib a f g fg af ag l r ha (sub.subset f hf) (sub.subset g hg)
      (addForward f g fg hfg) (actionForward a f af haf) (actionForward a g ag hag)
      (actionForward a fg l hl) (addForward af ag r hr)
  · intro a b ab f af bf l r ha hb hab hf hs haf hbf hl hr
    exact space.scalarDistrib a b ab f af bf l r ha hb hab (sub.subset f hf) hs
      (actionForward a f af haf) (actionForward b f bf hbf)
      (actionForward ab f l hl) (addForward af bf r hr)

end OAI.PartitionConsistency.InternalSubspaceVectorSpace
