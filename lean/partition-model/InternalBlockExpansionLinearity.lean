import InternalBlockExpansion
import InternalWeightedBlockAdditivity

/-! Pointwise linearity of expansion along disjoint blocks. -/

namespace OAI.PartitionConsistency.InternalBlockExpansionLinearity

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFields InternalFunctionSpaces
open InternalPointwiseLaws InternalPointwiseOperations InternalScalarActionLaws
open InternalWeightedBlockAdditivity InternalBlockExpansion

variable {M : Type*} (E : M → M → Prop)

/-- Two total internal graphs are equal when their values agree at every
point of their common domain. -/
theorem graphs_eq_of_pointwise (model : Models E ZF) {domain left right : M}
    (leftGraph : Realize E ![left, domain] (functionOn 0 1))
    (rightGraph : Realize E ![right, domain] (functionOn 0 1))
    (equal : ∀ c a b, E c domain → EdgeSpec E left c a → EdgeSpec E right c b → a = b) : left = right := by
  apply graph_eq_of_edges E model leftGraph rightGraph
  intro c a
  constructor <;> intro edge
  all_goals
    have hc : E c domain := by
      first | exact edge_mem_domain E leftGraph edge | exact edge_mem_domain E rightGraph edge
    obtain ⟨l, hl, ul⟩ := ((realize_functionOn E ![left, domain] 0 1).mp leftGraph).2 c hc
    obtain ⟨r, hr, ur⟩ := ((realize_functionOn E ![right, domain] 0 1).mp rightGraph).2 c hc
    have same := equal c l r hc hl hr
    first
    | have eq := (ul a edge).trans (ul l hl).symm
      exact eq.symm ▸ same.symm ▸ hr
    | have eq := (ur a edge).trans (ur r hr).symm
      exact eq.symm ▸ same ▸ hl

/-- At a point in a block, expansion has that block's coefficient. -/
theorem expansion_owner_value {indices blocks zero source domain expanded i block point a b : M}
    (expansion : Expansion E indices blocks zero source domain expanded)
    (hi : E i indices) (edge : EdgeSpec E blocks i block) (hp : E point block)
    (hd : E point domain) (sourceEdge : EdgeSpec E source i a) (expandedEdge : EdgeSpec E expanded point b) : b = a := by
  have expected := (expansion.2 point a).mpr ⟨hd, .inl ⟨i, block, hi, edge, hp, sourceEdge⟩⟩
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![expanded, domain] 0 1).mp expansion.1).2 point hd
  exact (unique b expandedEdge).trans (unique a expected).symm

theorem expansion_unowned_value {indices blocks zero source domain expanded point b : M}
    (expansion : Expansion E indices blocks zero source domain expanded)
    (unowned : ¬ BlockOwner E indices blocks point) (edge : EdgeSpec E expanded point b) : b = zero := by
  rcases ((expansion.2 point b).mp edge).2 with ⟨i, block, hi, hb, hp, _⟩ | ⟨_, eq⟩
  · exact (unowned ⟨i, block, hi, hb, hp⟩).elim
  · exact eq

/-- Expansion commutes with a pointwise binary operation that sends two
zeros to zero. -/
theorem expansion_preserves_binary (model : Models E ZF)
    {domain indices blocks scalars square scalarOp zero inputs outputs inputOp outputOp
      f g fg ef eg efg expected : M}
    (scalarCart : Realize E ![square, scalars, scalars] (cartesian 0 1 2))
    (scalarMap : Realize E ![scalarOp, square, scalars] (mapsTo 0 1 2))
    (zeroIn : E zero scalars) (zeroStep : StepValue E scalarOp zero zero zero)
    (inputSpec : PointwiseSpec E indices scalars inputs scalarOp inputOp)
    (outputSpec : PointwiseSpec E domain scalars outputs scalarOp outputOp)
    (hf : E f inputs) (hg : E g inputs) (hfg : E fg inputs)
    (hef : E ef outputs) (heg : E eg outputs) (hefg : E efg outputs) (hexpected : E expected outputs)
    (sourceStep : StepValue E inputOp f g fg) (outputStep : StepValue E outputOp ef eg expected)
    (expF : Expansion E indices blocks zero f domain ef)
    (expG : Expansion E indices blocks zero g domain eg)
    (expFG : Expansion E indices blocks zero fg domain efg) : efg = expected := by
  classical
  have fm := (realize_mapsTo E ![f, indices, scalars] 0 1 2).mp (inputSpec.1 f hf)
  have gm := (realize_mapsTo E ![g, indices, scalars] 0 1 2).mp (inputSpec.1 g hg)
  have fgm := (realize_mapsTo E ![fg, indices, scalars] 0 1 2).mp (inputSpec.1 fg hfg)
  have em := (realize_mapsTo E ![efg, domain, scalars] 0 1 2).mp (outputSpec.1 efg hefg)
  have xm := (realize_mapsTo E ![expected, domain, scalars] 0 1 2).mp (outputSpec.1 expected hexpected)
  have efm := (realize_mapsTo E ![ef, domain, scalars] 0 1 2).mp (outputSpec.1 ef hef)
  have egm := (realize_mapsTo E ![eg, domain, scalars] 0 1 2).mp (outputSpec.1 eg heg)
  apply graphs_eq_of_pointwise E model em.1 xm.1
  intro c u v hc eu ev
  obtain ⟨p, ep, _⟩ := ((realize_functionOn E ![ef, domain] 0 1).mp efm.1).2 c hc
  obtain ⟨q, eq, _⟩ := ((realize_functionOn E ![eg, domain] 0 1).mp egm.1).2 c hc
  have outStep := pointwise_value E outputSpec hef heg outputStep hc ep eq ev
  have uIn := em.2 c u hc eu
  have vIn := xm.2 c v hc ev
  by_cases owner : BlockOwner E indices blocks c
  · obtain ⟨i, block, hi, bi, cb⟩ := owner
    obtain ⟨a, ea, _⟩ := ((realize_functionOn E ![f, indices] 0 1).mp fm.1).2 i hi
    obtain ⟨b, eb, _⟩ := ((realize_functionOn E ![g, indices] 0 1).mp gm.1).2 i hi
    obtain ⟨d, ed, _⟩ := ((realize_functionOn E ![fg, indices] 0 1).mp fgm.1).2 i hi
    have hp := expansion_owner_value E expF hi bi cb hc ea ep
    have hq := expansion_owner_value E expG hi bi cb hc eb eq
    have hu := expansion_owner_value E expFG hi bi cb hc ed eu
    have inStep := pointwise_value E inputSpec hf hg sourceStep hi ea eb ed
    have aIn := fm.2 i a hi ea
    have bIn := gm.2 i b hi eb
    subst p; subst q; subst u
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarMap aIn bIn
    exact (unique d ⟨uIn, inStep⟩).trans (unique v ⟨vIn, outStep⟩).symm
  · have hp := expansion_unowned_value E expF owner ep
    have hq := expansion_unowned_value E expG owner eq
    have hu := expansion_unowned_value E expFG owner eu
    subst p; subst q; subst u
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarMap zeroIn zeroIn
    exact (unique zero ⟨zeroIn, zeroStep⟩).trans (unique v ⟨vIn, outStep⟩).symm

/-- Expansion commutes with a pointwise scalar action that sends zero to zero. -/
theorem expansion_preserves_action (model : Models E ZF)
    {domain indices blocks scalars square scalarOp zero inputs outputs inputAction outputAction
      scalar f sf ef esf expected : M}
    (scalarCart : Realize E ![square, scalars, scalars] (cartesian 0 1 2))
    (scalarMap : Realize E ![scalarOp, square, scalars] (mapsTo 0 1 2))
    (zeroIn : E zero scalars) (scalarIn : E scalar scalars)
    (zeroStep : StepValue E scalarOp scalar zero zero)
    (inputSpec : ActionSpec E indices scalars inputs scalarOp inputAction)
    (outputSpec : ActionSpec E domain scalars outputs scalarOp outputAction)
    (hf : E f inputs) (hsf : E sf inputs)
    (hef : E ef outputs) (hesf : E esf outputs) (hexpected : E expected outputs)
    (sourceStep : StepValue E inputAction scalar f sf) (outputStep : StepValue E outputAction scalar ef expected)
    (expF : Expansion E indices blocks zero f domain ef)
    (expSF : Expansion E indices blocks zero sf domain esf) : esf = expected := by
  classical
  have fm := (realize_mapsTo E ![f, indices, scalars] 0 1 2).mp (inputSpec.1 f hf)
  have sfm := (realize_mapsTo E ![sf, indices, scalars] 0 1 2).mp (inputSpec.1 sf hsf)
  have em := (realize_mapsTo E ![esf, domain, scalars] 0 1 2).mp (outputSpec.1 esf hesf)
  have xm := (realize_mapsTo E ![expected, domain, scalars] 0 1 2).mp (outputSpec.1 expected hexpected)
  have efm := (realize_mapsTo E ![ef, domain, scalars] 0 1 2).mp (outputSpec.1 ef hef)
  apply graphs_eq_of_pointwise E model em.1 xm.1
  intro c u v hc eu ev
  obtain ⟨p, ep, _⟩ := ((realize_functionOn E ![ef, domain] 0 1).mp efm.1).2 c hc
  have outStep := action_value E outputSpec scalarIn hef outputStep hc ep ev
  have uIn := em.2 c u hc eu
  have vIn := xm.2 c v hc ev
  by_cases owner : BlockOwner E indices blocks c
  · obtain ⟨i, block, hi, bi, cb⟩ := owner
    obtain ⟨a, ea, _⟩ := ((realize_functionOn E ![f, indices] 0 1).mp fm.1).2 i hi
    obtain ⟨d, ed, _⟩ := ((realize_functionOn E ![sf, indices] 0 1).mp sfm.1).2 i hi
    have hp := expansion_owner_value E expF hi bi cb hc ea ep
    have hu := expansion_owner_value E expSF hi bi cb hc ed eu
    have inStep := action_value E inputSpec scalarIn hf sourceStep hi ea ed
    have aIn := fm.2 i a hi ea
    subst p; subst u
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarMap scalarIn aIn
    exact (unique d ⟨uIn, inStep⟩).trans (unique v ⟨vIn, outStep⟩).symm
  · have hp := expansion_unowned_value E expF owner ep
    have hu := expansion_unowned_value E expSF owner eu
    subst p; subst u
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarMap scalarIn zeroIn
    exact (unique zero ⟨zeroIn, zeroStep⟩).trans (unique v ⟨vIn, outStep⟩).symm

/-- The internal block expansion map is linear for the supplied pointwise
vector-space operations. -/
theorem blockExpansionMap_is_linear (model : Models E ZF)
    {domain indices blocks scalars scalarSquare add mul zero one inputs outputs inputSquare outputSquare
      inputAdd outputAdd inputZero outputZero inputProduct outputProduct inputAction outputAction map : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (inputGroup : GroupTable E inputs inputSquare inputAdd inputZero)
    (outputGroup : GroupTable E outputs outputSquare outputAdd outputZero)
    (inputAddSpec : PointwiseSpec E indices scalars inputs add inputAdd)
    (outputAddSpec : PointwiseSpec E domain scalars outputs add outputAdd)
    (inputActionSpec : ActionSpec E indices scalars inputs mul inputAction)
    (outputActionSpec : ActionSpec E domain scalars outputs mul outputAction)
    (inputCart : Realize E ![inputProduct, scalars, inputs] (cartesian 0 1 2))
    (outputCart : Realize E ![outputProduct, scalars, outputs] (cartesian 0 1 2))
    (inputActionMap : Realize E ![inputAction, inputProduct, inputs] (mapsTo 0 1 2))
    (outputActionMap : Realize E ![outputAction, outputProduct, outputs] (mapsTo 0 1 2))
    (mapSpec : Realize E ![map, inputs, outputs] (mapsTo 0 1 2))
    (mapEdges : ∀ source result, EdgeSpec E map source result → Expansion E indices blocks zero source domain result) :
    LinearBetween E scalars inputs outputs inputAdd outputAdd inputAction outputAction map := by
  have outputMem (source result : M) (hs : E source inputs) (edge : EdgeSpec E map source result) : E result outputs :=
    ((realize_mapsTo E ![map, inputs, outputs] 0 1 2).mp mapSpec).2 source result hs edge
  have stepMem {left right product op result : M}
      (cart : Realize E ![product, left, right] (cartesian 0 1 2))
      (maps : Realize E ![op, product, right] (mapsTo 0 1 2))
      {x y : M} (hx : E x left) (hy : E y right) (step : StepValue E op x y result) : E result right := by
    obtain ⟨pair, spec, edge⟩ := step
    have inProduct := ((realize_cartesian E ![product, left, right] 0 1 2).mp cart pair).mpr ⟨x, y, hx, hy, spec⟩
    exact ((realize_mapsTo E ![op, product, right] 0 1 2).mp maps).2 pair result inProduct edge
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have inputAddCart : Realize E ![inputSquare, inputs, inputs] (cartesian 0 1 2) :=
    (realize_cartesian E ![inputSquare, inputs, inputs] 0 1 2).mpr
      ((realize_cartesian E ![inputSquare, inputs] 0 1 1).mp inputGroup.2.1)
  have outputAddCart : Realize E ![outputSquare, outputs, outputs] (cartesian 0 1 2) :=
    (realize_cartesian E ![outputSquare, outputs, outputs] 0 1 2).mpr
      ((realize_cartesian E ![outputSquare, outputs] 0 1 1).mp outputGroup.2.1)
  refine ⟨mapSpec, ?_, ?_⟩
  · intro f g fg pf pg pfg sum hf hg fgStep fEdge gEdge fgEdge sumStep
    have hfg := stepMem inputAddCart inputGroup.2.2.1 hf hg fgStep
    have hpf := outputMem f pf hf fEdge
    have hpg := outputMem g pg hg gEdge
    have hpfg := outputMem fg pfg hfg fgEdge
    have hsum := stepMem outputAddCart outputGroup.2.2.1 hpf hpg sumStep
    exact expansion_preserves_binary E model scalarCart field.scalarLaws.addGroup.2.2.1
      field.scalarLaws.addGroup.1 ((field.scalarLaws.addGroup.2.2.2.2.1 zero field.scalarLaws.addGroup.1).1)
      inputAddSpec outputAddSpec hf hg hfg hpf hpg hpfg hsum fgStep sumStep
      (mapEdges f pf fEdge) (mapEdges g pg gEdge) (mapEdges fg pfg fgEdge)
  · intro scalar f sf pf ps scaled hScalar hf sfStep fEdge sfEdge scaledStep
    have hsf := stepMem inputCart inputActionMap hScalar hf sfStep
    have hpf := outputMem f pf hf fEdge
    have hps := outputMem sf ps hsf sfEdge
    have hscaled := stepMem outputCart outputActionMap hScalar hpf scaledStep
    exact expansion_preserves_action E model scalarCart field.scalarLaws.mulMap field.scalarLaws.addGroup.1 hScalar
      (field.scalarLaws.zeroAbsorbs scalar hScalar) inputActionSpec outputActionSpec hf hsf hpf hps hscaled
      sfStep scaledStep (mapEdges f pf fEdge) (mapEdges sf ps sfEdge)

#print axioms blockExpansionMap_is_linear

#print axioms expansion_preserves_action

#print axioms expansion_preserves_binary

end OAI.PartitionConsistency.InternalBlockExpansionLinearity
