import InternalFiniteSupportOperations
import InternalGroupTable

/-!
# Algebraic laws of pointwise operations

These results lift scalar operation laws to an internal set of function
graphs closed under the pointwise operation. They apply to both the full
product and the finitely supported space.
-/

namespace OAI.PartitionConsistency.InternalPointwiseLaws

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalPointwiseOperations InternalGroupTable

variable {M : Type*} (E : M → M → Prop)

def PointwiseSpec (domain scalars carrier scalarOp op : M) : Prop :=
  (∀ f, E f carrier → Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
  ∀ f g result, E f carrier → E g carrier →
    (StepValue E op f g result ↔ Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ StepValue E scalarOp a b y)

/-- The value of a pointwise operation at a coordinate is the scalar operation
on the two coordinate values. -/
theorem pointwise_value {domain scalars carrier scalarOp op f g r x a b c : M}
    (spec : PointwiseSpec E domain scalars carrier scalarOp op)
    (hf : E f carrier) (hg : E g carrier) (step : StepValue E op f g r)
    (hx : E x domain) (ha : EdgeSpec E f x a) (hb : EdgeSpec E g x b)
    (hc : EdgeSpec E r x c) : StepValue E scalarOp a b c := by
  obtain ⟨_, values⟩ := (spec.2 f g r hf hg).mp step
  obtain ⟨_, a', b', ha', hb', hab⟩ := (values x c).mp hc
  have fgraph := ((realize_mapsTo E ![f, domain, scalars] 0 1 2).mp (spec.1 f hf)).1
  have ggraph := ((realize_mapsTo E ![g, domain, scalars] 0 1 2).mp (spec.1 g hg)).1
  obtain ⟨_, _, uniqueF⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fgraph).2 x hx
  obtain ⟨_, _, uniqueG⟩ := ((realize_functionOn E ![g, domain] 0 1).mp ggraph).2 x hx
  have ea : a' = a := (uniqueF a' ha').trans (uniqueF a ha).symm
  have eb : b' = b := (uniqueG b' hb').trans (uniqueG b hb).symm
  exact ea ▸ eb ▸ hab

private theorem step_output_mem {carrier square op a b c : M}
    (cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2))
    (maps : Realize E ![op, square, carrier] (mapsTo 0 1 2))
    (ha : E a carrier) (hb : E b carrier) (step : StepValue E op a b c) : E c carrier := by
  obtain ⟨pair, ordered, edge⟩ := step
  have hp := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp cart pair).mpr
    ⟨a, b, ha, hb, ordered⟩
  exact ((realize_mapsTo E ![op, square, carrier] 0 1 2).mp maps).2 pair c hp edge

/-- Associativity of the scalar operation lifts to the pointwise table. -/
theorem pointwise_assoc (model : Models E ZF)
    {domain scalars carrier scalarOp op square f g h fg gh left right : M}
    (cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2))
    (maps : Realize E ![op, square, carrier] (mapsTo 0 1 2))
    (spec : PointwiseSpec E domain scalars carrier scalarOp op)
    (assoc : ∀ a b c ab bc l r, E a scalars → E b scalars → E c scalars →
      StepValue E scalarOp a b ab → StepValue E scalarOp b c bc →
      StepValue E scalarOp ab c l → StepValue E scalarOp a bc r → l = r)
    (hf : E f carrier) (hg : E g carrier) (hh : E h carrier)
    (hfg : StepValue E op f g fg) (hgh : StepValue E op g h gh)
    (hl : StepValue E op fg h left) (hr : StepValue E op f gh right) : left = right := by
  have hfgM := step_output_mem E cart maps hf hg hfg
  have hghM := step_output_mem E cart maps hg hh hgh
  have hlM := step_output_mem E cart maps hfgM hh hl
  have hrM := step_output_mem E cart maps hf hghM hr
  have lm := (realize_mapsTo E ![left, domain, scalars] 0 1 2).mp (spec.1 left hlM)
  have rm := (realize_mapsTo E ![right, domain, scalars] 0 1 2).mp (spec.1 right hrM)
  apply graph_eq_of_edges E model lm.1 rm.1
  intro x y
  constructor <;> intro edge
  all_goals
    have hx : E x domain := by
      first
      | exact ((spec.2 fg h left hfgM hh).mp hl).2 x y |>.mp edge |>.1
      | exact ((spec.2 f gh right hf hghM).mp hr).2 x y |>.mp edge |>.1
    have get (v : M) (hv : E v carrier) : ∃ a, EdgeSpec E v x a ∧ E a scalars := by
      have vm := (realize_mapsTo E ![v, domain, scalars] 0 1 2).mp (spec.1 v hv)
      obtain ⟨a, av, _⟩ := ((realize_functionOn E ![v, domain] 0 1).mp vm.1).2 x hx
      exact ⟨a, av, vm.2 x a hx av⟩
    obtain ⟨a, fa, ha⟩ := get f hf
    obtain ⟨b, gb, hb⟩ := get g hg
    obtain ⟨c, hc, hcs⟩ := get h hh
    obtain ⟨ab, fgab, _⟩ := get fg hfgM
    obtain ⟨bc, ghbc, _⟩ := get gh hghM
    obtain ⟨l, lv, _⟩ := get left hlM
    obtain ⟨r, rv, _⟩ := get right hrM
    have eq := assoc a b c ab bc l r ha hb hcs
      (pointwise_value E spec hf hg hfg hx fa gb fgab)
      (pointwise_value E spec hg hh hgh hx gb hc ghbc)
      (pointwise_value E spec hfgM hh hl hx fgab hc lv)
      (pointwise_value E spec hf hghM hr hx fa ghbc rv)
    first
    | have ul := ((realize_functionOn E ![left, domain] 0 1).mp lm.1).2 x hx
      obtain ⟨_, _, unique⟩ := ul
      have yl := (unique y edge).trans (unique l lv).symm
      exact yl.symm ▸ eq.symm ▸ rv
    | have ur := ((realize_functionOn E ![right, domain] 0 1).mp rm.1).2 x hx
      obtain ⟨_, _, unique⟩ := ur
      have yr := (unique y edge).trans (unique r rv).symm
      exact yr.symm ▸ eq ▸ lv

/-- Commutativity of a scalar operation lifts to its pointwise table. -/
theorem pointwise_comm (model : Models E ZF)
    {domain scalars carrier scalarOp op square f g left right : M}
    (cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2))
    (maps : Realize E ![op, square, carrier] (mapsTo 0 1 2))
    (spec : PointwiseSpec E domain scalars carrier scalarOp op)
    (comm : ∀ a b l r, E a scalars → E b scalars →
      StepValue E scalarOp a b l → StepValue E scalarOp b a r → l = r)
    (hf : E f carrier) (hg : E g carrier)
    (hl : StepValue E op f g left) (hr : StepValue E op g f right) : left = right := by
  have hlM := step_output_mem E cart maps hf hg hl
  have hrM := step_output_mem E cart maps hg hf hr
  have lm := (realize_mapsTo E ![left, domain, scalars] 0 1 2).mp (spec.1 left hlM)
  have rm := (realize_mapsTo E ![right, domain, scalars] 0 1 2).mp (spec.1 right hrM)
  apply graph_eq_of_edges E model lm.1 rm.1
  intro x y
  constructor <;> intro edge
  all_goals
    have hx : E x domain := by
      first
      | exact ((spec.2 f g left hf hg).mp hl).2 x y |>.mp edge |>.1
      | exact ((spec.2 g f right hg hf).mp hr).2 x y |>.mp edge |>.1
    have get (v : M) (hv : E v carrier) : ∃ a, EdgeSpec E v x a ∧ E a scalars := by
      have vm := (realize_mapsTo E ![v, domain, scalars] 0 1 2).mp (spec.1 v hv)
      obtain ⟨a, av, _⟩ := ((realize_functionOn E ![v, domain] 0 1).mp vm.1).2 x hx
      exact ⟨a, av, vm.2 x a hx av⟩
    obtain ⟨a, fa, ha⟩ := get f hf
    obtain ⟨b, gb, hb⟩ := get g hg
    obtain ⟨l, lv, _⟩ := get left hlM
    obtain ⟨r, rv, _⟩ := get right hrM
    have eq := comm a b l r ha hb
      (pointwise_value E spec hf hg hl hx fa gb lv)
      (pointwise_value E spec hg hf hr hx gb fa rv)
    first
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![left, domain] 0 1).mp lm.1).2 x hx
      have yl := (unique y edge).trans (unique l lv).symm
      exact yl.symm ▸ eq.symm ▸ rv
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![right, domain] 0 1).mp rm.1).2 x hx
      have yr := (unique y edge).trans (unique r rv).symm
      exact yr.symm ▸ eq ▸ lv

private def constantValue : Formula 3 := Formula.equal 2 0

/-- The constant zero function belongs to the internally finite-support space. -/
theorem exists_zeroVector (model : Models E ZF) {domain scalars zero finiteSpace : M}
    (zeroIn : E zero scalars)
    (finite : ∀ f, E f finiteSpace ↔
      Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧
        InternalFunctionSpaces.SupportSpec E domain zero f support) :
    ∃ z, E z finiteSpace ∧ ∀ x y, EdgeSpec E z x y ↔ E x domain ∧ y = zero := by
  have total (x : M) (_ : E x domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![zero] x) y) constantValue := by
    exact ⟨zero, rfl, fun _ h => h⟩
  obtain ⟨z, graph, edges⟩ := exists_functionGraph E model constantValue ![zero] domain total
  have values (x y : M) : EdgeSpec E z x y ↔ E x domain ∧ y = zero :=
    (realize_edge E ![z, x, y] 0 1 2).symm.trans (edges x y)
  have maps : Realize E ![z, domain, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![z, domain, scalars] 0 1 2).mpr
      ⟨graph, fun x y _ hy => ((values x y).mp hy).2.symm ▸ zeroIn⟩
  obtain ⟨empty, he⟩ := model emptySet IsZFAxiom.emptySet
  have emptySpec := (realize_empty E _ 0).mp he
  have supp : InternalFunctionSpaces.SupportSpec E domain zero z empty := by
    intro x
    constructor
    · intro hx
      exact (emptySpec x hx).elim
    · rintro ⟨_, y, edge, ne⟩
      exact (ne ((values x y).mp edge).2).elim
  exact ⟨z, (finite z).mpr ⟨maps, empty, empty_is_finite E model emptySpec, supp⟩, values⟩

/-- The constant identity function is a two-sided identity for pointwise
multiplication whenever the scalar table is a group. -/
theorem pointwise_unit (model : Models E ZF)
    {domain scalars carrier scalarSquare scalarOp zero op z : M}
    (scalarGroup : GroupTable E scalars scalarSquare scalarOp zero)
    (spec : PointwiseSpec E domain scalars carrier scalarOp op)
    (hz : E z carrier)
    (zValues : ∀ x y, EdgeSpec E z x y ↔ E x domain ∧ y = zero) :
    ∀ f, E f carrier → StepValue E op z f f ∧ StepValue E op f z f := by
  intro f hf
  have fm := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp (spec.1 f hf)
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have vals (x y : M) (hx : E x domain) (fy : EdgeSpec E f x y) : E y scalars :=
    fm.2 x y hx fy
  constructor
  · apply (spec.2 z f f hz hf).mpr
    refine ⟨fm.1, fun x y => ⟨?_, ?_⟩⟩
    · intro edge
      obtain ⟨p, hp, ordered⟩ := edge
      have fedge : EdgeSpec E f x y := ⟨p, hp, ordered⟩
      obtain ⟨a, ha, b, ordered'⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fm.1).1 p hp
      have same := orderedPair_injective E ordered ordered'
      have inDomain : E x domain := same.1.symm ▸ ha
      exact ⟨inDomain, zero, y, (zValues x zero).mpr ⟨inDomain, rfl⟩, fedge,
        (scalarGroup.2.2.2.2.1 y (vals x y inDomain fedge)).1⟩
    · rintro ⟨hx, a, b, za, fb, step⟩
      have az : a = zero := ((zValues x a).mp za).2
      subst a
      have bin := vals x b hx fb
      have yin := step_output_mem E scalarCart scalarGroup.2.2.1 scalarGroup.1 bin step
      obtain ⟨c, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 scalarGroup.1 bin
      have eq : y = b := (unique y ⟨yin, step⟩).trans
        (unique b ⟨bin, (scalarGroup.2.2.2.2.1 b bin).1⟩).symm
      exact eq.symm ▸ fb
  · apply (spec.2 f z f hf hz).mpr
    refine ⟨fm.1, fun x y => ⟨?_, ?_⟩⟩
    · intro edge
      obtain ⟨p, hp, ordered⟩ := edge
      have fedge : EdgeSpec E f x y := ⟨p, hp, ordered⟩
      obtain ⟨a, ha, b, ordered'⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fm.1).1 p hp
      have same := orderedPair_injective E ordered ordered'
      have hx : E x domain := same.1.symm ▸ ha
      exact ⟨hx, y, zero, fedge, (zValues x zero).mpr ⟨hx, rfl⟩,
        (scalarGroup.2.2.2.2.1 y (vals x y hx fedge)).2⟩
    · rintro ⟨hx, a, b, fa, zb, step⟩
      have bz : b = zero := ((zValues x b).mp zb).2
      subst b
      have ain := vals x a hx fa
      have yin := step_output_mem E scalarCart scalarGroup.2.2.1 ain scalarGroup.1 step
      obtain ⟨c, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 ain scalarGroup.1
      have eq : y = a := (unique y ⟨yin, step⟩).trans
        (unique a ⟨ain, (scalarGroup.2.2.2.2.1 a ain).2⟩).symm
      exact eq.symm ▸ fa

end OAI.PartitionConsistency.InternalPointwiseLaws
