import InternalQuotientAction
import InternalGroupTable

/-! Transfer internal group laws through a surjective homomorphism. -/

namespace OAI.PartitionConsistency.InternalQuotientGroup

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalDefinableQuotient

variable {M : Type*} (E : M → M → Prop)

/-- A surjective operation-preserving map transfers an internal group table
to the target operation, using only pointwise preimages. -/
theorem groupTable_of_surjectiveHom (model : Models E ZF)
    {source sourceSquare sourceOp sourceZero target targetSquare targetOp targetZero projection : M}
    (group : GroupTable E source sourceSquare sourceOp sourceZero)
    (surj : Realize E ![projection, source, target] (surjection 0 1 2))
    (targetCart : Realize E ![targetSquare, target, target] (cartesian 0 1 2))
    (targetMap : Realize E ![targetOp, targetSquare, target] (mapsTo 0 1 2))
    (zeroEdge : EdgeSpec E projection sourceZero targetZero)
    (preserves : ∀ x y z a b c, E x source → E y source →
      EdgeSpec E projection x a → EdgeSpec E projection y b → EdgeSpec E projection z c →
      StepValue E sourceOp x y z → StepValue E targetOp a b c) :
    GroupTable E target targetSquare targetOp targetZero := by
  have onto := (realize_surjection E ![projection, source, target] 0 1 2).mp surj
  have pm := (realize_mapsTo E ![projection, source, target] 0 1 2).mp onto.1
  have zeroIn := pm.2 sourceZero targetZero group.1 zeroEdge
  have sourceCart : Realize E ![sourceSquare, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![sourceSquare, source, source] 0 1 2).mpr
      ((realize_cartesian E ![sourceSquare, source] 0 1 1).mp group.2.1)
  have sourceResult (x y : M) (hx : E x source) (hy : E y source) :
      ∃ z, E z source ∧ StepValue E sourceOp x y z := by
    obtain ⟨z, ⟨hz, step⟩, _⟩ := existsUnique_stepValue E model sourceCart group.2.2.1 hx hy
    exact ⟨z, hz, step⟩
  have image (x : M) (hx : E x source) : ∃ a, E a target ∧ EdgeSpec E projection x a := by
    obtain ⟨a, edge, _⟩ := ((realize_functionOn E ![projection, source] 0 1).mp pm.1).2 x hx
    exact ⟨a, pm.2 x a hx edge, edge⟩
  have targetResultMem (a b c : M) (ha : E a target) (hb : E b target)
      (step : StepValue E targetOp a b c) : E c target := by
    obtain ⟨pair, ordered, edge⟩ := step
    have inProduct := ((realize_cartesian E ![targetSquare, target, target] 0 1 2).mp targetCart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![targetOp, targetSquare, target] 0 1 2).mp targetMap).2 pair c inProduct edge
  have targetUnique (a b c d : M) (ha : E a target) (hb : E b target)
      (hc : StepValue E targetOp a b c) (hd : StepValue E targetOp a b d) : c = d := by
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model targetCart targetMap ha hb
    exact (unique c ⟨targetResultMem a b c ha hb hc, hc⟩).trans
      (unique d ⟨targetResultMem a b d ha hb hd, hd⟩).symm
  have cart' : Realize E ![targetSquare, target] (cartesian 0 1 1) :=
    (realize_cartesian E ![targetSquare, target] 0 1 1).mpr
      ((realize_cartesian E ![targetSquare, target, target] 0 1 2).mp targetCart)
  refine ⟨zeroIn, cart', targetMap, ?_, ?_, ?_⟩
  · intro a b c ab bc l r ha hb hc hab hbc hl hr
    obtain ⟨u, hu, pu⟩ := onto.2 a ha
    obtain ⟨v, hv, pv⟩ := onto.2 b hb
    obtain ⟨t, ht, pt⟩ := onto.2 c hc
    obtain ⟨uv, huv, suv⟩ := sourceResult u v hu hv
    obtain ⟨vt, hvt, svt⟩ := sourceResult v t hv ht
    obtain ⟨left, hleft, sl⟩ := sourceResult uv t huv ht
    obtain ⟨right, hright, sr⟩ := sourceResult u vt hu hvt
    have same := group.2.2.2.1 u v t uv vt left right hu hv ht suv svt sl sr
    subst right
    obtain ⟨aUV, haUV, puv⟩ := image uv huv
    obtain ⟨aVT, haVT, pvt⟩ := image vt hvt
    obtain ⟨out, _, pout⟩ := image left hleft
    have liftUV := preserves u v uv a b aUV hu hv pu pv puv suv
    have liftVT := preserves v t vt b c aVT hv ht pv pt pvt svt
    have liftL := preserves uv t left aUV c out huv ht puv pt pout sl
    have liftR := preserves u vt left a aVT out hu hvt pu pvt pout sr
    have eqUV := targetUnique a b ab aUV ha hb hab liftUV
    have eqVT := targetUnique b c bc aVT hb hc hbc liftVT
    subst aUV; subst aVT
    have habIn := targetResultMem a b ab ha hb hab
    have hbcIn := targetResultMem b c bc hb hc hbc
    exact (targetUnique ab c l out habIn hc hl liftL).trans
      (targetUnique a bc r out ha hbcIn hr liftR).symm
  · intro a ha
    obtain ⟨u, hu, pu⟩ := onto.2 a ha
    exact ⟨preserves sourceZero u u targetZero a a group.1 hu zeroEdge pu pu (group.2.2.2.2.1 u hu).1,
      preserves u sourceZero u a targetZero a hu group.1 pu zeroEdge pu (group.2.2.2.2.1 u hu).2⟩
  · intro a ha
    obtain ⟨u, hu, pu⟩ := onto.2 a ha
    obtain ⟨v, hv, uv, vu⟩ := group.2.2.2.2.2 u hu
    obtain ⟨b, hb, pv⟩ := image v hv
    exact ⟨b, hb, preserves u v sourceZero a b targetZero hu hv pu pv zeroEdge uv,
      preserves v u sourceZero b a targetZero hv hu pv pu zeroEdge vu⟩

/-- A compatible surjective projection carries a group structure on its
quotient and becomes a homomorphism. -/
theorem exists_quotientGroup (model : Models E ZF)
    {source sourceSquare sourceOp sourceZero target projection : M}
    (group : GroupTable E source sourceSquare sourceOp sourceZero)
    (surj : Realize E ![projection, source, target] (surjection 0 1 2))
    (congruent : ∀ x x' y y' z z' a b c c', E x source → E x' source → E y source → E y' source →
      EdgeSpec E projection x a → EdgeSpec E projection x' a → EdgeSpec E projection y b →
      EdgeSpec E projection y' b → StepValue E sourceOp x y z → StepValue E sourceOp x' y' z' →
      EdgeSpec E projection z c → EdgeSpec E projection z' c' → c = c') :
    ∃ targetSquare targetOp targetZero, GroupTable E target targetSquare targetOp targetZero ∧
      EdgeSpec E projection sourceZero targetZero ∧
      ∀ x y z a b c, E x source → E y source → EdgeSpec E projection x a →
        EdgeSpec E projection y b → EdgeSpec E projection z c →
        StepValue E sourceOp x y z → StepValue E targetOp a b c := by
  have sourceCart : Realize E ![sourceSquare, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![sourceSquare, source, source] 0 1 2).mpr
      ((realize_cartesian E ![sourceSquare, source] 0 1 1).mp group.2.1)
  obtain ⟨targetSquare, targetOp, targetCart, targetMap, values⟩ :=
    exists_descendedBinaryOperation E model surj sourceCart group.2.2.1 congruent
  have pm := (realize_mapsTo E ![projection, source, target] 0 1 2).mp
    ((realize_surjection E ![projection, source, target] 0 1 2).mp surj).1
  obtain ⟨targetZero, zeroEdge, _⟩ := ((realize_functionOn E ![projection, source] 0 1).mp pm.1).2 sourceZero group.1
  have preserves (x y z a b c : M) (hx : E x source) (hy : E y source)
      (px : EdgeSpec E projection x a) (py : EdgeSpec E projection y b)
      (pz : EdgeSpec E projection z c) (step : StepValue E sourceOp x y z) : StepValue E targetOp a b c :=
    (values a b c).mpr ⟨pm.2 x a hx px, pm.2 y b hy py, x, y, z, hx, hy, px, py, step, pz⟩
  exact ⟨targetSquare, targetOp, targetZero,
    groupTable_of_surjectiveHom E model group surj targetCart targetMap zeroEdge preserves, zeroEdge, preserves⟩

/-- A surjective homomorphic image of an internal commutative group is
commutative. -/
theorem quotientGroup_commutative (model : Models E ZF)
    {source sourceSquare sourceOp sourceZero target targetSquare targetOp targetZero projection : M}
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceZero)
    (targetGroup : GroupTable E target targetSquare targetOp targetZero)
    (surj : Realize E ![projection, source, target] (surjection 0 1 2))
    (sourceComm : ∀ x y xy yx, E x source → E y source → StepValue E sourceOp x y xy →
      StepValue E sourceOp y x yx → xy = yx)
    (preserves : ∀ x y z a b c, E x source → E y source →
      EdgeSpec E projection x a → EdgeSpec E projection y b → EdgeSpec E projection z c →
      StepValue E sourceOp x y z → StepValue E targetOp a b c) :
    ∀ a b ab ba, E a target → E b target → StepValue E targetOp a b ab →
      StepValue E targetOp b a ba → ab = ba := by
  intro a b ab ba ha hb hab hba
  have onto := (realize_surjection E ![projection, source, target] 0 1 2).mp surj
  have pm := (realize_mapsTo E ![projection, source, target] 0 1 2).mp onto.1
  obtain ⟨x, hx, px⟩ := onto.2 a ha
  obtain ⟨y, hy, py⟩ := onto.2 b hb
  have scart : Realize E ![sourceSquare, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![sourceSquare, source, source] 0 1 2).mpr
      ((realize_cartesian E ![sourceSquare, source] 0 1 1).mp sourceGroup.2.1)
  have tcart : Realize E ![targetSquare, target, target] (cartesian 0 1 2) :=
    (realize_cartesian E ![targetSquare, target, target] 0 1 2).mpr
      ((realize_cartesian E ![targetSquare, target] 0 1 1).mp targetGroup.2.1)
  obtain ⟨xy, ⟨hxy, xyStep⟩, _⟩ := existsUnique_stepValue E model scart sourceGroup.2.2.1 hx hy
  obtain ⟨yx, ⟨_, yxStep⟩, _⟩ := existsUnique_stepValue E model scart sourceGroup.2.2.1 hy hx
  have same := sourceComm x y xy yx hx hy xyStep yxStep
  subst yx
  obtain ⟨c, pc, _⟩ := ((realize_functionOn E ![projection, source] 0 1).mp pm.1).2 xy hxy
  have hc := pm.2 xy c hxy pc
  have hcAB := preserves x y xy a b c hx hy px py pc xyStep
  have hcBA := preserves y x xy b a c hy hx py px pc yxStep
  have resultMem (u v z : M) (hu : E u target) (hv : E v target) (step : StepValue E targetOp u v z) : E z target := by
    obtain ⟨pair, ordered, edge⟩ := step
    have inProduct := ((realize_cartesian E ![targetSquare, target, target] 0 1 2).mp tcart pair).mpr ⟨u, v, hu, hv, ordered⟩
    exact ((realize_mapsTo E ![targetOp, targetSquare, target] 0 1 2).mp targetGroup.2.2.1).2 pair z inProduct edge
  obtain ⟨_, _, uniqueAB⟩ := existsUnique_stepValue E model tcart targetGroup.2.2.1 ha hb
  obtain ⟨_, _, uniqueBA⟩ := existsUnique_stepValue E model tcart targetGroup.2.2.1 hb ha
  exact ((uniqueAB ab ⟨resultMem a b ab ha hb hab, hab⟩).trans (uniqueAB c ⟨hc, hcAB⟩).symm).trans
    ((uniqueBA ba ⟨resultMem b a ba hb ha hba, hba⟩).trans (uniqueBA c ⟨hc, hcBA⟩).symm).symm

#print axioms quotientGroup_commutative

#print axioms exists_quotientGroup

#print axioms groupTable_of_surjectiveHom

end OAI.PartitionConsistency.InternalQuotientGroup
