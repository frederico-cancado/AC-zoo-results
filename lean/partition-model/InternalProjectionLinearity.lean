import InternalProductProjections

/-!
# Linearity of internal coordinate projections

The mask projections used in the product-space argument preserve pointwise
addition and scalar multiplication in every model of ZF.
-/

namespace OAI.PartitionConsistency.InternalProjectionLinearity

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalGroupTable InternalPointwiseLaws InternalPointwiseOperations
open InternalScalarActionLaws InternalFunctionVectorSpace InternalProductVectorSpace
open InternalProductProjections

variable {M : Type*} (E : M → M → Prop)

def MaskSpec (domain zero selected vectors projection : M) : Prop :=
  ∀ f result, EdgeSpec E projection f result ↔ E f vectors ∧
    Realize E ![result, domain] (functionOn 0 1) ∧
    ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
      ((E x selected ∧ EdgeSpec E f x y) ∨ (¬ E x selected ∧ y = zero))

private theorem mask_coefficient {domain scalars zero selected vectors projection f pf x a b : M}
    (mask : MaskSpec E domain zero selected vectors projection)
    (full : ∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (fp : EdgeSpec E projection f pf) (hx : E x domain)
    (fa : EdgeSpec E f x a) (pb : EdgeSpec E pf x b) :
    (E x selected → b = a) ∧ (¬ E x selected → b = zero) := by
  have spec := (mask f pf).mp fp
  have values := (spec.2.2 x b).mp pb
  constructor
  · intro selectedX
    rcases values.2 with h | h
    · have graph := ((realize_mapsTo E ![f, domain, scalars] 0 1 2).mp (full f spec.1)).1
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![f, domain] 0 1).mp graph).2 x hx
      exact (unique b h.2).trans (unique a fa).symm
    · exact (h.1 selectedX).elim
  · intro notSelected
    rcases values.2 with h | h
    · exact (notSelected h.1).elim
    · exact h.2

/-- A coordinate projection preserves the pointwise addition table. -/
theorem projection_preserves_add (model : Models E ZF)
    {domain scalars scalarSquare scalarAdd zero vectors addOp selected projection
      f g fg pf pg left right : M}
    (scalarGroup : GroupTable E scalars scalarSquare scalarAdd zero)
    (addSpec : PointwiseSpec E domain scalars vectors scalarAdd addOp)
    (mask : MaskSpec E domain zero selected vectors projection)
    (hf : E f vectors) (hg : E g vectors) (hfg : E fg vectors)
    (hpf : E pf vectors) (hpg : E pg vectors) (hl : E left vectors) (hr : E right vectors)
    (sum : StepValue E addOp f g fg) (projF : EdgeSpec E projection f pf)
    (projG : EdgeSpec E projection g pg) (projSum : EdgeSpec E projection fg left)
    (sumProj : StepValue E addOp pf pg right) : left = right := by
  classical
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have lm := (realize_mapsTo E ![left, domain, scalars] 0 1 2).mp (addSpec.1 left hl)
  have rm := (realize_mapsTo E ![right, domain, scalars] 0 1 2).mp (addSpec.1 right hr)
  apply graph_eq_of_edges E model lm.1 rm.1
  intro x y
  constructor <;> intro edge
  all_goals
    have hx : E x domain := by
      first
      | exact ((mask fg left).mp projSum).2.2 x y |>.mp edge |>.1
      | exact ((addSpec.2 pf pg right hpf hpg).mp sumProj).2 x y |>.mp edge |>.1
    have get (v : M) (hv : E v vectors) : ∃ a, EdgeSpec E v x a ∧ E a scalars := by
      have vm := (realize_mapsTo E ![v, domain, scalars] 0 1 2).mp (addSpec.1 v hv)
      obtain ⟨a, av, _⟩ := ((realize_functionOn E ![v, domain] 0 1).mp vm.1).2 x hx
      exact ⟨a, av, vm.2 x a hx av⟩
    obtain ⟨a, fa, ha⟩ := get f hf
    obtain ⟨b, gb, hb⟩ := get g hg
    obtain ⟨ab, fgab, hab⟩ := get fg hfg
    obtain ⟨ap, pfap, hap⟩ := get pf hpf
    obtain ⟨bp, pgbp, hbp⟩ := get pg hpg
    obtain ⟨l, lv, _⟩ := get left hl
    obtain ⟨r, rv, hrScalar⟩ := get right hr
    have original := pointwise_value E addSpec hf hg sum hx fa gb fgab
    have projected := pointwise_value E addSpec hpf hpg sumProj hx pfap pgbp rv
    have ma := mask_coefficient E mask addSpec.1 projF hx fa pfap
    have mb := mask_coefficient E mask addSpec.1 projG hx gb pgbp
    have ml := mask_coefficient E mask addSpec.1 projSum hx fgab lv
    have eq : l = r := by
      by_cases selectedX : E x selected
      · have ea := ma.1 selectedX
        have eb := mb.1 selectedX
        have el := ml.1 selectedX
        subst ap
        subst bp
        obtain ⟨v, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 ha hb
        exact el.trans ((unique ab ⟨hab, original⟩).trans (unique r ⟨hrScalar, projected⟩).symm)
      · have ea := ma.2 selectedX
        have eb := mb.2 selectedX
        have el := ml.2 selectedX
        subst ap
        subst bp
        obtain ⟨v, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 scalarGroup.1 scalarGroup.1
        have zeroZero := (scalarGroup.2.2.2.2.1 zero scalarGroup.1).1
        exact el.trans ((unique zero ⟨scalarGroup.1, zeroZero⟩).trans (unique r ⟨hrScalar, projected⟩).symm)
    first
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![left, domain] 0 1).mp lm.1).2 x hx
      have yl := (unique y edge).trans (unique l lv).symm
      exact yl.symm ▸ eq.symm ▸ rv
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![right, domain] 0 1).mp rm.1).2 x hx
      have yr := (unique y edge).trans (unique r rv).symm
      exact yr.symm ▸ eq ▸ lv

/-- A coordinate projection commutes with pointwise scalar multiplication. -/
theorem projection_preserves_smul (model : Models E ZF)
    {domain scalars scalarSquare mul zero vectors action selected projection
      a f af pf left right : M}
    (scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2))
    (scalarMap : Realize E ![mul, scalarSquare, scalars] (mapsTo 0 1 2))
    (zeroIn : E zero scalars) (ha : E a scalars)
    (absorbs : StepValue E mul a zero zero)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (mask : MaskSpec E domain zero selected vectors projection)
    (hf : E f vectors) (haf : E af vectors) (hpf : E pf vectors)
    (hl : E left vectors) (hr : E right vectors)
    (scale : StepValue E action a f af) (projF : EdgeSpec E projection f pf)
    (projScale : EdgeSpec E projection af left) (scaleProj : StepValue E action a pf right) :
    left = right := by
  classical
  have lm := (realize_mapsTo E ![left, domain, scalars] 0 1 2).mp (actionSpec.1 left hl)
  have rm := (realize_mapsTo E ![right, domain, scalars] 0 1 2).mp (actionSpec.1 right hr)
  apply graph_eq_of_edges E model lm.1 rm.1
  intro x y
  constructor <;> intro edge
  all_goals
    have hx : E x domain := by
      first
      | exact ((mask af left).mp projScale).2.2 x y |>.mp edge |>.1
      | exact ((actionSpec.2 a pf right ha hpf).mp scaleProj).2 x y |>.mp edge |>.1
    have get (v : M) (hv : E v vectors) : ∃ b, EdgeSpec E v x b ∧ E b scalars := by
      have vm := (realize_mapsTo E ![v, domain, scalars] 0 1 2).mp (actionSpec.1 v hv)
      obtain ⟨b, bv, _⟩ := ((realize_functionOn E ![v, domain] 0 1).mp vm.1).2 x hx
      exact ⟨b, bv, vm.2 x b hx bv⟩
    obtain ⟨b, fb, hb⟩ := get f hf
    obtain ⟨ab, afab, hab⟩ := get af haf
    obtain ⟨bp, pfbp, hbp⟩ := get pf hpf
    obtain ⟨l, lv, _⟩ := get left hl
    obtain ⟨r, rv, hrScalar⟩ := get right hr
    have original := action_value E actionSpec ha hf scale hx fb afab
    have projected := action_value E actionSpec ha hpf scaleProj hx pfbp rv
    have mb := mask_coefficient E mask actionSpec.1 projF hx fb pfbp
    have ml := mask_coefficient E mask actionSpec.1 projScale hx afab lv
    have eq : l = r := by
      by_cases selectedX : E x selected
      · have eb := mb.1 selectedX
        have el := ml.1 selectedX
        subst bp
        obtain ⟨v, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarMap ha hb
        exact el.trans ((unique ab ⟨hab, original⟩).trans (unique r ⟨hrScalar, projected⟩).symm)
      · have eb := mb.2 selectedX
        have el := ml.2 selectedX
        subst bp
        obtain ⟨v, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarMap ha zeroIn
        exact el.trans ((unique zero ⟨zeroIn, absorbs⟩).trans (unique r ⟨hrScalar, projected⟩).symm)
    first
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![left, domain] 0 1).mp lm.1).2 x hx
      have yl := (unique y edge).trans (unique l lv).symm
      exact yl.symm ▸ eq.symm ▸ rv
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![right, domain] 0 1).mp rm.1).2 x hx
      have yr := (unique y edge).trans (unique r rv).symm
      exact yr.symm ▸ eq ▸ lv

/-- A graph is linear when it maps the carrier to itself and preserves the
internal addition and scalar-action tables. -/
def LinearMapSpec (scalars vectors addOp action projection : M) : Prop :=
  Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
  (∀ f g fg pf pg pfg sumProj, E f vectors → E g vectors →
    StepValue E addOp f g fg → EdgeSpec E projection f pf → EdgeSpec E projection g pg →
    EdgeSpec E projection fg pfg → StepValue E addOp pf pg sumProj → pfg = sumProj) ∧
  ∀ a f af pf paf scaleProj, E a scalars → E f vectors →
    StepValue E action a f af → EdgeSpec E projection f pf → EdgeSpec E projection af paf →
    StepValue E action a pf scaleProj → paf = scaleProj

/-- The internally constructed coordinate-mask graph is a linear map. -/
theorem projection_is_linear (model : Models E ZF)
    {domain scalars scalarSquare scalarAdd scalarMul zero vectors addSquare addOp actionProduct action selected projection : M}
    (scalarGroup : GroupTable E scalars scalarSquare scalarAdd zero)
    (mulMap : Realize E ![scalarMul, scalarSquare, scalars] (mapsTo 0 1 2))
    (absorbs : ∀ a, E a scalars → StepValue E scalarMul a zero zero)
    (addCart : Realize E ![addSquare, vectors, vectors] (cartesian 0 1 2))
    (addMap : Realize E ![addOp, addSquare, vectors] (mapsTo 0 1 2))
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors scalarAdd addOp)
    (actionSpec : ActionSpec E domain scalars vectors scalarMul action)
    (projectionMap : Realize E ![projection, vectors, vectors] (mapsTo 0 1 2))
    (mask : MaskSpec E domain zero selected vectors projection) :
    LinearMapSpec E scalars vectors addOp action projection := by
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have projectOut (f g : M) (hf : E f vectors) (h : EdgeSpec E projection f g) : E g vectors :=
    ((realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mp projectionMap).2 f g hf h
  have addOut (f g r : M) (hf : E f vectors) (hg : E g vectors)
      (step : StepValue E addOp f g r) : E r vectors := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![addSquare, vectors, vectors] 0 1 2).mp addCart pair).mpr
      ⟨f, g, hf, hg, ordered⟩
    exact ((realize_mapsTo E ![addOp, addSquare, vectors] 0 1 2).mp addMap).2 pair r hp edge
  have actionOut (a f r : M) (ha : E a scalars) (hf : E f vectors)
      (step : StepValue E action a f r) : E r vectors := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![actionProduct, scalars, vectors] 0 1 2).mp actionCart pair).mpr
      ⟨a, f, ha, hf, ordered⟩
    exact ((realize_mapsTo E ![action, actionProduct, vectors] 0 1 2).mp actionMap).2 pair r hp edge
  refine ⟨projectionMap, ?_, ?_⟩
  · intro f g fg pf pg pfg sumProj hf hg sum projF projG projSum sumProjStep
    have hfg := addOut f g fg hf hg sum
    have hpf := projectOut f pf hf projF
    have hpg := projectOut g pg hg projG
    exact projection_preserves_add E model scalarGroup addSpec mask hf hg hfg hpf hpg
      (projectOut fg pfg hfg projSum) (addOut pf pg sumProj hpf hpg sumProjStep)
      sum projF projG projSum sumProjStep
  · intro a f af pf paf scaleProj ha hf scale projF projScale scaleProjStep
    have haf := actionOut a f af ha hf scale
    have hpf := projectOut f pf hf projF
    exact projection_preserves_smul E model scalarCart mulMap scalarGroup.1 ha (absorbs a ha)
      actionSpec mask hf haf hpf (projectOut af paf haf projScale)
      (actionOut a pf scaleProj ha hpf scaleProjStep) scale projF projScale scaleProjStep

/-- Every internal coordinate mask yields a linear endomorphism of the full
function product over scalar tables satisfying the module laws. -/
theorem exists_productLinearProjection (model : Models E ZF)
    {domain selected scalars scalarSquare add mul zero one : M}
    (scalar : ScalarLaws E scalars scalarSquare add mul zero one) :
    ∃ vectors square addOp z product action projection,
      VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
      MaskSpec E domain zero selected vectors projection ∧
      LinearMapSpec E scalars vectors addOp action projection := by
  obtain ⟨vectors, square, addOp, z, product, action, space, full, addSpec, actionSpec⟩ :=
    exists_productVectorSpaceWithSpecs E model (domain := domain) scalar
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨projection, pMap, pSpec⟩ := exists_projectionGraph E model (selected := selected) scalar.addGroup.1 full
  have mask : MaskSpec E domain zero selected vectors projection := pSpec
  have linear := projection_is_linear E model scalar.addGroup scalar.mulMap scalar.zeroAbsorbs
    addCart space.additiveGroup.2.2.1 space.productCart space.actionMap addSpec actionSpec pMap mask
  exact ⟨vectors, square, addOp, z, product, action, projection, space, full, mask, linear⟩

end OAI.PartitionConsistency.InternalProjectionLinearity
