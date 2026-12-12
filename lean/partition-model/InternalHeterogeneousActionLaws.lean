import InternalScalarActionLaws
import InternalHeterogeneousActions

/-! Pointwise module laws for functions whose values and scalars have different carriers. -/

namespace OAI.PartitionConsistency.InternalHeterogeneousActionLaws

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalWordFold InternalPointwiseOperations InternalPointwiseLaws

variable {M : Type*} (E : M → M → Prop)

def HeterogeneousActionSpec (domain scalars values vectors scalarOp action : M) : Prop :=
  (∀ f, E f vectors → Realize E ![f, domain, values] (mapsTo 0 1 2)) ∧
  ∀ scalar f result, E scalar scalars → E f vectors →
    (StepValue E action scalar f result ↔ Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ∃ a, EdgeSpec E f x a ∧ StepValue E scalarOp scalar a y)

/-- Evaluating an internal scalar action agrees with the scalar operation at
that coordinate. -/
theorem action_value {domain scalars values vectors scalarOp action scalar f result x a b : M}
    (spec : HeterogeneousActionSpec E domain scalars values vectors scalarOp action)
    (hs : E scalar scalars) (hf : E f vectors) (step : StepValue E action scalar f result)
    (hx : E x domain) (fa : EdgeSpec E f x a) (rb : EdgeSpec E result x b) :
    StepValue E scalarOp scalar a b := by
  obtain ⟨_, edges⟩ := (spec.2 scalar f result hs hf).mp step
  obtain ⟨_, a', fa', step'⟩ := (edges x b).mp rb
  have fm := (realize_mapsTo E ![f, domain, values] 0 1 2).mp (spec.1 f hf)
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fm.1).2 x hx
  have eq := (unique a' fa').trans (unique a fa).symm
  exact eq ▸ step'

private theorem action_output_mem {scalars vectors product action scalar f r : M}
    (cart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (maps : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (hs : E scalar scalars) (hf : E f vectors) (step : StepValue E action scalar f r) : E r vectors := by
  obtain ⟨pair, ordered, edge⟩ := step
  have hp := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp cart pair).mpr
    ⟨scalar, f, hs, hf, ordered⟩
  exact ((realize_mapsTo E ![action, product, vectors] 0 1 2).mp maps).2 pair r hp edge

/-- Associativity of scalar multiplication lifts to scalar action on vectors. -/
theorem action_assoc (model : Models E ZF)
    {domain scalars values vectors scalarOp scalarMul action product a b ab f bf left right : M}
    (cart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (maps : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (spec : HeterogeneousActionSpec E domain scalars values vectors scalarOp action)
    (assoc : ∀ a b c ab bc l r, E a scalars → E b scalars → E c values →
      StepValue E scalarMul a b ab → StepValue E scalarOp b c bc →
      StepValue E scalarOp ab c l → StepValue E scalarOp a bc r → l = r)
    (ha : E a scalars) (hb : E b scalars) (hab : E ab scalars) (hf : E f vectors)
    (scalarStep : StepValue E scalarMul a b ab)
    (bfStep : StepValue E action b f bf) (leftStep : StepValue E action a bf left)
    (rightStep : StepValue E action ab f right) : left = right := by
  have hbf := action_output_mem E cart maps hb hf bfStep
  have hl := action_output_mem E cart maps ha hbf leftStep
  have hr := action_output_mem E cart maps hab hf rightStep
  have lm := (realize_mapsTo E ![left, domain, values] 0 1 2).mp (spec.1 left hl)
  have rm := (realize_mapsTo E ![right, domain, values] 0 1 2).mp (spec.1 right hr)
  apply graph_eq_of_edges E model lm.1 rm.1
  intro x y
  constructor <;> intro edge
  all_goals
    have hx : E x domain := by
      first
      | exact ((spec.2 a bf left ha hbf).mp leftStep).2 x y |>.mp edge |>.1
      | exact ((spec.2 ab f right hab hf).mp rightStep).2 x y |>.mp edge |>.1
    have get (v : M) (hv : E v vectors) : ∃ c, EdgeSpec E v x c ∧ E c values := by
      have vm := (realize_mapsTo E ![v, domain, values] 0 1 2).mp (spec.1 v hv)
      obtain ⟨c, cv, _⟩ := ((realize_functionOn E ![v, domain] 0 1).mp vm.1).2 x hx
      exact ⟨c, cv, vm.2 x c hx cv⟩
    obtain ⟨c, fc, hc⟩ := get f hf
    obtain ⟨bc, bcval, _⟩ := get bf hbf
    obtain ⟨l, lv, _⟩ := get left hl
    obtain ⟨r, rv, _⟩ := get right hr
    have eq := assoc a b c ab bc r l ha hb hc scalarStep
      (action_value E spec hb hf bfStep hx fc bcval)
      (action_value E spec hab hf rightStep hx fc rv)
      (action_value E spec ha hbf leftStep hx bcval lv)
    first
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![left, domain] 0 1).mp lm.1).2 x hx
      have yl := (unique y edge).trans (unique l lv).symm
      exact yl.symm ▸ eq ▸ rv
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![right, domain] 0 1).mp rm.1).2 x hx
      have yr := (unique y edge).trans (unique r rv).symm
      exact yr.symm ▸ eq.symm ▸ lv

/-- A scalar left identity acts as the identity on all vectors. -/
theorem action_identity (model : Models E ZF)
    {domain scalars values vectors scalarSquare scalarOp action product one f result : M}
    (scalarCart : Realize E ![scalarSquare, scalars, values] (cartesian 0 1 2))
    (scalarMap : Realize E ![scalarOp, scalarSquare, values] (mapsTo 0 1 2))
    (cart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (maps : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (spec : HeterogeneousActionSpec E domain scalars values vectors scalarOp action)
    (oneIn : E one scalars)
    (unit : ∀ a, E a values → StepValue E scalarOp one a a)
    (hf : E f vectors) (step : StepValue E action one f result) : result = f := by
  have hr := action_output_mem E cart maps oneIn hf step
  have fm := (realize_mapsTo E ![f, domain, values] 0 1 2).mp (spec.1 f hf)
  have rm := (realize_mapsTo E ![result, domain, values] 0 1 2).mp (spec.1 result hr)
  apply graph_eq_of_edges E model rm.1 fm.1
  intro x y
  constructor
  · intro ry
    obtain ⟨hx, a, fa, scalarStep⟩ := ((spec.2 one f result oneIn hf).mp step).2 x y |>.mp ry
    have ha := fm.2 x a hx fa
    have hy := rm.2 x y hx ry
    obtain ⟨v, _, unique⟩ := InternalHeterogeneousActions.existsUnique_heterogeneousStepValue E model scalarCart scalarMap oneIn ha
    have eq : y = a := (unique y ⟨hy, scalarStep⟩).trans (unique a ⟨ha, unit a ha⟩).symm
    exact eq.symm ▸ fa
  · intro fy
    obtain ⟨pair, hp, ordered⟩ := fy
    have edge : EdgeSpec E f x y := ⟨pair, hp, ordered⟩
    obtain ⟨x', hx', y', ordered'⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fm.1).1 pair hp
    have eq := orderedPair_injective E ordered ordered'
    have hx : E x domain := eq.1.symm ▸ hx'
    exact (((spec.2 one f result oneIn hf).mp step).2 x y).mpr
      ⟨hx, y, edge, unit y (fm.2 x y hx edge)⟩

private theorem binary_output_mem {vectors square op f g r : M}
    (cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2))
    (maps : Realize E ![op, square, vectors] (mapsTo 0 1 2))
    (hf : E f vectors) (hg : E g vectors) (step : StepValue E op f g r) : E r vectors := by
  obtain ⟨pair, ordered, edge⟩ := step
  have hp := ((realize_cartesian E ![square, vectors, vectors] 0 1 2).mp cart pair).mpr
    ⟨f, g, hf, hg, ordered⟩
  exact ((realize_mapsTo E ![op, square, vectors] 0 1 2).mp maps).2 pair r hp edge

/-- Scalar multiplication distributes over vector addition when the scalar
operations satisfy the corresponding distributive law. -/
theorem action_distributes_vector_add (model : Models E ZF)
    {domain scalars values vectors mul add action addOp product addSquare
      a f g fg af ag left right : M}
    (actionCart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (addCart : Realize E ![addSquare, vectors, vectors] (cartesian 0 1 2))
    (addMap : Realize E ![addOp, addSquare, vectors] (mapsTo 0 1 2))
    (actionSpec : HeterogeneousActionSpec E domain scalars values vectors mul action)
    (addSpec : PointwiseSpec E domain values vectors add addOp)
    (distrib : ∀ a b c bc ab ac l r, E a scalars → E b values → E c values →
      StepValue E add b c bc → StepValue E mul a b ab → StepValue E mul a c ac →
      StepValue E mul a bc l → StepValue E add ab ac r → l = r)
    (ha : E a scalars) (hf : E f vectors) (hg : E g vectors)
    (hfg : StepValue E addOp f g fg) (haf : StepValue E action a f af)
    (hag : StepValue E action a g ag) (hl : StepValue E action a fg left)
    (hr : StepValue E addOp af ag right) : left = right := by
  have hfgM := binary_output_mem E addCart addMap hf hg hfg
  have hafM := action_output_mem E actionCart actionMap ha hf haf
  have hagM := action_output_mem E actionCart actionMap ha hg hag
  have hlM := action_output_mem E actionCart actionMap ha hfgM hl
  have hrM := binary_output_mem E addCart addMap hafM hagM hr
  have lm := (realize_mapsTo E ![left, domain, values] 0 1 2).mp (actionSpec.1 left hlM)
  have rm := (realize_mapsTo E ![right, domain, values] 0 1 2).mp (actionSpec.1 right hrM)
  apply graph_eq_of_edges E model lm.1 rm.1
  intro x y
  constructor <;> intro edge
  all_goals
    have hx : E x domain := by
      first
      | exact ((actionSpec.2 a fg left ha hfgM).mp hl).2 x y |>.mp edge |>.1
      | exact ((addSpec.2 af ag right hafM hagM).mp hr).2 x y |>.mp edge |>.1
    have get (v : M) (hv : E v vectors) : ∃ c, EdgeSpec E v x c ∧ E c values := by
      have vm := (realize_mapsTo E ![v, domain, values] 0 1 2).mp (actionSpec.1 v hv)
      obtain ⟨c, cv, _⟩ := ((realize_functionOn E ![v, domain] 0 1).mp vm.1).2 x hx
      exact ⟨c, cv, vm.2 x c hx cv⟩
    obtain ⟨b, fb, hb⟩ := get f hf
    obtain ⟨c, gc, hc⟩ := get g hg
    obtain ⟨bc, fgbc, _⟩ := get fg hfgM
    obtain ⟨ab, afab, _⟩ := get af hafM
    obtain ⟨ac, agac, _⟩ := get ag hagM
    obtain ⟨l, lv, _⟩ := get left hlM
    obtain ⟨r, rv, _⟩ := get right hrM
    have eq := distrib a b c bc ab ac l r ha hb hc
      (pointwise_value E addSpec hf hg hfg hx fb gc fgbc)
      (action_value E actionSpec ha hf haf hx fb afab)
      (action_value E actionSpec ha hg hag hx gc agac)
      (action_value E actionSpec ha hfgM hl hx fgbc lv)
      (pointwise_value E addSpec hafM hagM hr hx afab agac rv)
    first
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![left, domain] 0 1).mp lm.1).2 x hx
      have yl := (unique y edge).trans (unique l lv).symm
      exact yl.symm ▸ eq.symm ▸ rv
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![right, domain] 0 1).mp rm.1).2 x hx
      have yr := (unique y edge).trans (unique r rv).symm
      exact yr.symm ▸ eq ▸ lv

/-- Scalar addition distributes through the action on a fixed vector. -/
theorem action_distributes_scalar_add (model : Models E ZF)
    {domain scalars values vectors mul add scalarAdd action addOp product addSquare
      a b ab f af bf left right : M}
    (actionCart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (addCart : Realize E ![addSquare, vectors, vectors] (cartesian 0 1 2))
    (addMap : Realize E ![addOp, addSquare, vectors] (mapsTo 0 1 2))
    (actionSpec : HeterogeneousActionSpec E domain scalars values vectors mul action)
    (addSpec : PointwiseSpec E domain values vectors add addOp)
    (distrib : ∀ a b c ab ac bc l r, E a scalars → E b scalars → E c values →
      StepValue E scalarAdd a b ab → StepValue E mul a c ac → StepValue E mul b c bc →
      StepValue E mul ab c l → StepValue E add ac bc r → l = r)
    (ha : E a scalars) (hb : E b scalars) (hab : E ab scalars) (hf : E f vectors)
    (habStep : StepValue E scalarAdd a b ab) (haf : StepValue E action a f af)
    (hbf : StepValue E action b f bf) (hl : StepValue E action ab f left)
    (hr : StepValue E addOp af bf right) : left = right := by
  have hafM := action_output_mem E actionCart actionMap ha hf haf
  have hbfM := action_output_mem E actionCart actionMap hb hf hbf
  have hlM := action_output_mem E actionCart actionMap hab hf hl
  have hrM := binary_output_mem E addCart addMap hafM hbfM hr
  have lm := (realize_mapsTo E ![left, domain, values] 0 1 2).mp (actionSpec.1 left hlM)
  have rm := (realize_mapsTo E ![right, domain, values] 0 1 2).mp (actionSpec.1 right hrM)
  apply graph_eq_of_edges E model lm.1 rm.1
  intro x y
  constructor <;> intro edge
  all_goals
    have hx : E x domain := by
      first
      | exact ((actionSpec.2 ab f left hab hf).mp hl).2 x y |>.mp edge |>.1
      | exact ((addSpec.2 af bf right hafM hbfM).mp hr).2 x y |>.mp edge |>.1
    have get (v : M) (hv : E v vectors) : ∃ c, EdgeSpec E v x c ∧ E c values := by
      have vm := (realize_mapsTo E ![v, domain, values] 0 1 2).mp (actionSpec.1 v hv)
      obtain ⟨c, cv, _⟩ := ((realize_functionOn E ![v, domain] 0 1).mp vm.1).2 x hx
      exact ⟨c, cv, vm.2 x c hx cv⟩
    obtain ⟨c, fc, hc⟩ := get f hf
    obtain ⟨ac, afac, _⟩ := get af hafM
    obtain ⟨bc, bfbc, _⟩ := get bf hbfM
    obtain ⟨l, lv, _⟩ := get left hlM
    obtain ⟨r, rv, _⟩ := get right hrM
    have eq := distrib a b c ab ac bc l r ha hb hc habStep
      (action_value E actionSpec ha hf haf hx fc afac)
      (action_value E actionSpec hb hf hbf hx fc bfbc)
      (action_value E actionSpec hab hf hl hx fc lv)
      (pointwise_value E addSpec hafM hbfM hr hx afac bfbc rv)
    first
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![left, domain] 0 1).mp lm.1).2 x hx
      have yl := (unique y edge).trans (unique l lv).symm
      exact yl.symm ▸ eq.symm ▸ rv
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![right, domain] 0 1).mp rm.1).2 x hx
      have yr := (unique y edge).trans (unique r rv).symm
      exact yr.symm ▸ eq ▸ lv

end OAI.PartitionConsistency.InternalHeterogeneousActionLaws
