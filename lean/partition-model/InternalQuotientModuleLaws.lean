import InternalQuotientGroup
import InternalFunctionVectorSpace

/-! Scalar-action laws transferred through an internal surjection. -/

namespace OAI.PartitionConsistency.InternalQuotientModuleLaws

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionVectorSpace InternalQuotientGroup
open InternalQuotientAction

variable {M : Type*} (E : M → M → Prop)

/-- A functional operation graph has a unique result on each ordered pair. -/
theorem operation_value_unique (model : Models E ZF) {op domain x y a b : M}
    (graph : Realize E ![op, domain] (functionOn 0 1))
    (left : StepValue E op x y a) (right : StepValue E op x y b) : a = b := by
  obtain ⟨p, pp, ep⟩ := left
  obtain ⟨q, pq, eq⟩ := right
  have same : q = p := orderedPair_unique E model pq pp
  subst q
  have domainIn := edge_mem_domain E graph ep
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![op, domain] 0 1).mp graph).2 p domainIn
  exact (unique a ep).trans (unique b eq).symm

/-- Associativity and the identity law of a scalar action descend through a
surjective action homomorphism. -/
theorem quotientAction_assoc_and_unit (model : Models E ZF)
    {scalars add mul zero one source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetProduct targetAction projection : M}
    (sourceSpace : VectorSpaceTable E scalars add mul zero one source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (oneIn : E one scalars)
    (surj : Realize E ![projection, source, target] (surjection 0 1 2))
    (targetMap : Realize E ![targetAction, targetProduct, target] (mapsTo 0 1 2))
    (preserves : ∀ scalar x z cls result, E scalar scalars → E x source →
      EdgeSpec E projection x cls → EdgeSpec E projection z result →
      StepValue E sourceAction scalar x z → StepValue E targetAction scalar cls result) :
    (∀ a b ab f bf l r, E a scalars → E b scalars → E ab scalars → E f target →
      StepValue E mul a b ab → StepValue E targetAction b f bf → StepValue E targetAction a bf l →
      StepValue E targetAction ab f r → l = r) ∧
    ∀ f r, E f target → StepValue E targetAction one f r → r = f := by
  have onto := (realize_surjection E ![projection, source, target] 0 1 2).mp surj
  have pm := (realize_mapsTo E ![projection, source, target] 0 1 2).mp onto.1
  have actionInfo := (realize_mapsTo E ![sourceAction, sourceProduct, source] 0 1 2).mp sourceSpace.actionMap
  have targetGraph := ((realize_mapsTo E ![targetAction, targetProduct, target] 0 1 2).mp targetMap).1
  have image (x : M) (hx : E x source) : ∃ cls, E cls target ∧ EdgeSpec E projection x cls := by
    obtain ⟨cls, edge, _⟩ := ((realize_functionOn E ![projection, source] 0 1).mp pm.1).2 x hx
    exact ⟨cls, pm.2 x cls hx edge, edge⟩
  have actionResult (a x : M) (ha : E a scalars) (hx : E x source) :
      ∃ y, E y source ∧ StepValue E sourceAction a x y := by
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model a x
    have pairIn := ((realize_cartesian E ![sourceProduct, scalars, source] 0 1 2).mp sourceSpace.productCart pair).mpr
      ⟨a, x, ha, hx, ordered⟩
    obtain ⟨y, edge, _⟩ := ((realize_functionOn E ![sourceAction, sourceProduct] 0 1).mp actionInfo.1).2 pair pairIn
    exact ⟨y, actionInfo.2 pair y pairIn edge, pair, ordered, edge⟩
  constructor
  · intro a b ab f bf l r ha hb hab hf scalarStep bfStep leftStep rightStep
    obtain ⟨u, hu, pu⟩ := onto.2 f hf
    obtain ⟨bu, hbu, bStep⟩ := actionResult b u hb hu
    obtain ⟨left, hleft, sourceLeft⟩ := actionResult a bu ha hbu
    obtain ⟨right, hright, sourceRight⟩ := actionResult ab u hab hu
    have same := sourceSpace.actionAssoc a b ab u bu left right ha hb hab hu scalarStep bStep sourceLeft sourceRight
    subst right
    obtain ⟨bf', _, pbu⟩ := image bu hbu
    obtain ⟨result, _, pleft⟩ := image left hleft
    have bfLift := preserves b u bu f bf' hb hu pu pbu bStep
    have sameBF := operation_value_unique E model targetGraph bfStep bfLift
    subst bf'
    have leftLift := preserves a bu left bf result ha hbu pbu pleft sourceLeft
    have rightLift := preserves ab u left f result hab hu pu pleft sourceRight
    exact (operation_value_unique E model targetGraph leftStep leftLift).trans
      (operation_value_unique E model targetGraph rightStep rightLift).symm
  · intro f r hf resultStep
    obtain ⟨u, hu, pu⟩ := onto.2 f hf
    obtain ⟨unitValue, _, unitStep⟩ := actionResult one u oneIn hu
    have same := sourceSpace.actionUnit u unitValue hu unitStep
    subst unitValue
    exact operation_value_unique E model targetGraph resultStep (preserves one u u f f oneIn hu pu pu unitStep)

/-- Both distributive laws transfer through a surjective map preserving
addition and scalar action. -/
theorem quotientAction_distributive (model : Models E ZF)
    {scalars add mul zero one source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetSquare targetAdd targetProduct targetAction projection : M}
    (sourceSpace : VectorSpaceTable E scalars add mul zero one source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (surj : Realize E ![projection, source, target] (surjection 0 1 2))
    (targetAddMap : Realize E ![targetAdd, targetSquare, target] (mapsTo 0 1 2))
    (targetActionMap : Realize E ![targetAction, targetProduct, target] (mapsTo 0 1 2))
    (preservesAdd : ∀ x y z a b c, E x source → E y source → EdgeSpec E projection x a →
      EdgeSpec E projection y b → EdgeSpec E projection z c → StepValue E sourceAdd x y z → StepValue E targetAdd a b c)
    (preservesAction : ∀ scalar x z cls result, E scalar scalars → E x source →
      EdgeSpec E projection x cls → EdgeSpec E projection z result →
      StepValue E sourceAction scalar x z → StepValue E targetAction scalar cls result) :
    (∀ a f g fg af ag l r, E a scalars → E f target → E g target →
      StepValue E targetAdd f g fg → StepValue E targetAction a f af → StepValue E targetAction a g ag →
      StepValue E targetAction a fg l → StepValue E targetAdd af ag r → l = r) ∧
    ∀ a b ab f af bf l r, E a scalars → E b scalars → E ab scalars → E f target →
      StepValue E add a b ab → StepValue E targetAction a f af → StepValue E targetAction b f bf →
      StepValue E targetAction ab f l → StepValue E targetAdd af bf r → l = r := by
  have onto := (realize_surjection E ![projection, source, target] 0 1 2).mp surj
  have pm := (realize_mapsTo E ![projection, source, target] 0 1 2).mp onto.1
  have targetAddGraph := ((realize_mapsTo E ![targetAdd, targetSquare, target] 0 1 2).mp targetAddMap).1
  have targetActionGraph := ((realize_mapsTo E ![targetAction, targetProduct, target] 0 1 2).mp targetActionMap).1
  have sourceCart : Realize E ![sourceSquare, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![sourceSquare, source, source] 0 1 2).mpr
      ((realize_cartesian E ![sourceSquare, source] 0 1 1).mp sourceSpace.additiveGroup.2.1)
  have actionInfo := (realize_mapsTo E ![sourceAction, sourceProduct, source] 0 1 2).mp sourceSpace.actionMap
  have image (x : M) (hx : E x source) : ∃ cls, E cls target ∧ EdgeSpec E projection x cls := by
    obtain ⟨cls, edge, _⟩ := ((realize_functionOn E ![projection, source] 0 1).mp pm.1).2 x hx
    exact ⟨cls, pm.2 x cls hx edge, edge⟩
  have sumResult (x y : M) (hx : E x source) (hy : E y source) :
      ∃ z, E z source ∧ StepValue E sourceAdd x y z := by
    obtain ⟨z, ⟨hz, step⟩, _⟩ := existsUnique_stepValue E model sourceCart sourceSpace.additiveGroup.2.2.1 hx hy
    exact ⟨z, hz, step⟩
  have actionResult (a x : M) (ha : E a scalars) (hx : E x source) :
      ∃ y, E y source ∧ StepValue E sourceAction a x y := by
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model a x
    have pairIn := ((realize_cartesian E ![sourceProduct, scalars, source] 0 1 2).mp sourceSpace.productCart pair).mpr
      ⟨a, x, ha, hx, ordered⟩
    obtain ⟨y, edge, _⟩ := ((realize_functionOn E ![sourceAction, sourceProduct] 0 1).mp actionInfo.1).2 pair pairIn
    exact ⟨y, actionInfo.2 pair y pairIn edge, pair, ordered, edge⟩
  constructor
  · intro a f g fg af ag l r ha hf hg fgStep afStep agStep leftStep rightStep
    obtain ⟨u, hu, pu⟩ := onto.2 f hf
    obtain ⟨v, hv, pv⟩ := onto.2 g hg
    obtain ⟨uv, huv, uvStep⟩ := sumResult u v hu hv
    obtain ⟨au, hau, auStep⟩ := actionResult a u ha hu
    obtain ⟨av, hav, avStep⟩ := actionResult a v ha hv
    obtain ⟨left, hleft, leftSource⟩ := actionResult a uv ha huv
    obtain ⟨right, _, rightSource⟩ := sumResult au av hau hav
    have same := sourceSpace.vectorDistrib a u v uv au av left right ha hu hv uvStep auStep avStep leftSource rightSource
    subst right
    obtain ⟨fg', _, puv⟩ := image uv huv
    obtain ⟨af', _, pau⟩ := image au hau
    obtain ⟨ag', _, pav⟩ := image av hav
    obtain ⟨result, _, pleft⟩ := image left hleft
    have eqFG := operation_value_unique E model targetAddGraph fgStep (preservesAdd u v uv f g fg' hu hv pu pv puv uvStep)
    have eqAF := operation_value_unique E model targetActionGraph afStep (preservesAction a u au f af' ha hu pu pau auStep)
    have eqAG := operation_value_unique E model targetActionGraph agStep (preservesAction a v av g ag' ha hv pv pav avStep)
    subst fg'; subst af'; subst ag'
    have leftLift := preservesAction a uv left fg result ha huv puv pleft leftSource
    have rightLift := preservesAdd au av left af ag result hau hav pau pav pleft rightSource
    exact (operation_value_unique E model targetActionGraph leftStep leftLift).trans
      (operation_value_unique E model targetAddGraph rightStep rightLift).symm
  · intro a b ab f af bf l r ha hb hab hf scalarStep afStep bfStep leftStep rightStep
    obtain ⟨u, hu, pu⟩ := onto.2 f hf
    obtain ⟨au, hau, auStep⟩ := actionResult a u ha hu
    obtain ⟨bu, hbu, buStep⟩ := actionResult b u hb hu
    obtain ⟨left, hleft, leftSource⟩ := actionResult ab u hab hu
    obtain ⟨right, _, rightSource⟩ := sumResult au bu hau hbu
    have same := sourceSpace.scalarDistrib a b ab u au bu left right ha hb hab hu scalarStep auStep buStep leftSource rightSource
    subst right
    obtain ⟨af', _, pau⟩ := image au hau
    obtain ⟨bf', _, pbu⟩ := image bu hbu
    obtain ⟨result, _, pleft⟩ := image left hleft
    have eqAF := operation_value_unique E model targetActionGraph afStep (preservesAction a u au f af' ha hu pu pau auStep)
    have eqBF := operation_value_unique E model targetActionGraph bfStep (preservesAction b u bu f bf' hb hu pu pbu buStep)
    subst af'; subst bf'
    have leftLift := preservesAction ab u left f result hab hu pu pleft leftSource
    have rightLift := preservesAdd au bu left af bf result hau hbu pau pbu pleft rightSource
    exact (operation_value_unique E model targetActionGraph leftStep leftLift).trans
      (operation_value_unique E model targetAddGraph rightStep rightLift).symm

/-- A compatible internal quotient of a vector-space table has a vector-space
table, and the quotient projection preserves addition and scalar action. -/
theorem exists_quotientVectorSpace_of_compatibleSurjection (model : Models E ZF)
    {scalars add mul zero one source sourceSquare sourceAdd sourceZero sourceProduct sourceAction target projection : M}
    (sourceSpace : VectorSpaceTable E scalars add mul zero one source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (oneIn : E one scalars)
    (surj : Realize E ![projection, source, target] (surjection 0 1 2))
    (addCongruent : ∀ x x' y y' z z' a b c c', E x source → E x' source → E y source → E y' source →
      EdgeSpec E projection x a → EdgeSpec E projection x' a → EdgeSpec E projection y b →
      EdgeSpec E projection y' b → StepValue E sourceAdd x y z → StepValue E sourceAdd x' y' z' →
      EdgeSpec E projection z c → EdgeSpec E projection z' c' → c = c')
    (actionCongruent : ∀ scalar x x' z z' cls c c', E scalar scalars → E x source → E x' source →
      EdgeSpec E projection x cls → EdgeSpec E projection x' cls →
      StepValue E sourceAction scalar x z → StepValue E sourceAction scalar x' z' →
      EdgeSpec E projection z c → EdgeSpec E projection z' c' → c = c') :
    ∃ targetSquare targetAdd targetZero targetProduct targetAction,
      VectorSpaceTable E scalars add mul zero one target targetSquare targetAdd targetZero targetProduct targetAction ∧
      EdgeSpec E projection sourceZero targetZero ∧
      (∀ x y z a b c, E x source → E y source → EdgeSpec E projection x a →
        EdgeSpec E projection y b → EdgeSpec E projection z c → StepValue E sourceAdd x y z → StepValue E targetAdd a b c) ∧
      ∀ scalar x z cls result, E scalar scalars → E x source → EdgeSpec E projection x cls →
        EdgeSpec E projection z result → StepValue E sourceAction scalar x z → StepValue E targetAction scalar cls result := by
  obtain ⟨targetSquare, targetAdd, targetZero, targetGroup, zeroEdge, preservesAdd⟩ :=
    exists_quotientGroup E model sourceSpace.additiveGroup surj addCongruent
  obtain ⟨targetProduct, targetAction, targetCart, targetMap, actionValues⟩ :=
    exists_descendedAction E model surj sourceSpace.productCart sourceSpace.actionMap actionCongruent
  have pm := (realize_mapsTo E ![projection, source, target] 0 1 2).mp
    ((realize_surjection E ![projection, source, target] 0 1 2).mp surj).1
  have preservesAction (scalar x z cls result : M) (hs : E scalar scalars) (hx : E x source)
      (px : EdgeSpec E projection x cls) (pz : EdgeSpec E projection z result)
      (step : StepValue E sourceAction scalar x z) : StepValue E targetAction scalar cls result :=
    (actionValues scalar cls result).mpr ⟨hs, pm.2 x cls hx px, x, z, hx, px, step, pz⟩
  have comm := quotientGroup_commutative E model sourceSpace.additiveGroup targetGroup surj sourceSpace.addComm preservesAdd
  have laws := quotientAction_assoc_and_unit E model sourceSpace oneIn surj targetMap preservesAction
  have distrib := quotientAction_distributive E model sourceSpace surj targetGroup.2.2.1 targetMap preservesAdd preservesAction
  exact ⟨targetSquare, targetAdd, targetZero, targetProduct, targetAction,
    ⟨targetGroup, comm, targetCart, targetMap, laws.1, laws.2, distrib.1, distrib.2⟩,
    zeroEdge, preservesAdd, preservesAction⟩

#print axioms exists_quotientVectorSpace_of_compatibleSurjection

#print axioms quotientAction_distributive

#print axioms quotientAction_assoc_and_unit

end OAI.PartitionConsistency.InternalQuotientModuleLaws
