import InternalFunctionSpaces
import InternalWordFold

/-!
# Pointwise operations on internal function spaces

A binary operation on the scalar set induces a definable operation on its
internal function product. This is the carrier-level construction for vector
addition; no properties of the operation are assumed beyond totality.
-/

namespace OAI.PartitionConsistency.InternalPointwiseOperations

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalWordFold

variable {M : Type*} (E : M → M → Prop)

private def pointwiseValue : Formula 5 :=
  .ex (.ex ((edge 0 3 5).conj ((edge 1 3 6).conj (stepValue 2 5 6 4))))

private theorem realize_pointwiseValue (f g op x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, g, op] x) y) pointwiseValue ↔
      ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ StepValue E op a b y := by
  simp only [pointwiseValue, Realize, realize_edge, realize_stepValue]
  rfl

/-- Apply an internal total scalar operation pointwise to two internal functions. -/
theorem exists_pointwiseFunction (model : Models E ZF)
    {domain scalars product op f g : M}
    (cart : Realize E ![product, scalars, scalars] (cartesian 0 1 2))
    (operation : Realize E ![op, product, scalars] (mapsTo 0 1 2))
    (hf : Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (hg : Realize E ![g, domain, scalars] (mapsTo 0 1 2)) :
    ∃ result, Realize E ![result, domain, scalars] (mapsTo 0 1 2) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ StepValue E op a b y := by
  have fm := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp hf
  have gm := (realize_mapsTo E ![g, domain, scalars] 0 1 2).mp hg
  have fv := ((realize_functionOn E ![f, domain] 0 1).mp fm.1).2
  have gv := ((realize_functionOn E ![g, domain] 0 1).mp gm.1).2
  have opm := (realize_mapsTo E ![op, product, scalars] 0 1 2).mp operation
  have output_mem (a b y : M) (ha : E a scalars) (hb : E b scalars)
      (h : StepValue E op a b y) : E y scalars := by
    obtain ⟨pair, ordered, edge⟩ := h
    have hp := ((realize_cartesian E ![product, scalars, scalars] 0 1 2).mp cart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact opm.2 pair y hp edge
  have total (x : M) (hx : E x domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![f, g, op] x) y) pointwiseValue := by
    obtain ⟨a, av, au⟩ := fv x hx
    obtain ⟨b, bv, bu⟩ := gv x hx
    have ha := fm.2 x a hx av
    have hb := gm.2 x b hx bv
    obtain ⟨y, ⟨_, yv⟩, yu⟩ := existsUnique_stepValue E model cart operation ha hb
    refine ⟨y, (realize_pointwiseValue E f g op x y).mpr ⟨a, b, av, bv, yv⟩, ?_⟩
    intro y' hy'
    obtain ⟨a', b', av', bv', yv'⟩ := (realize_pointwiseValue E f g op x y').mp hy'
    have ea := au a' av'
    have eb := bu b' bv'
    subst a'
    subst b'
    exact yu y' ⟨output_mem a b y' ha hb yv', yv'⟩
  obtain ⟨result, graph, edges⟩ := exists_functionGraph E model pointwiseValue ![f, g, op] domain total
  have value (x y : M) : EdgeSpec E result x y ↔ E x domain ∧
      ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ StepValue E op a b y :=
    (realize_edge E ![result, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_pointwiseValue E f g op x y))
  refine ⟨result, (realize_mapsTo E ![result, domain, scalars] 0 1 2).mpr ⟨graph, ?_⟩, value⟩
  intro x y hx hy
  obtain ⟨_, a, b, av, bv, h⟩ := (value x y).mp hy
  exact output_mem a b y (fm.2 x a hx av) (gm.2 x b hx bv) h

/-- Internal function graphs are equal when they have the same edges. -/
theorem graph_eq_of_edges (model : Models E ZF) {f g domain : M}
    (hf : Realize E ![f, domain] (functionOn 0 1))
    (hg : Realize E ![g, domain] (functionOn 0 1))
    (same : ∀ x y, EdgeSpec E f x y ↔ EdgeSpec E g x y) : f = g := by
  have ff := ((realize_functionOn E ![f, domain] 0 1).mp hf).1
  have gg := ((realize_functionOn E ![g, domain] 0 1).mp hg).1
  apply model_extensionality E model
  intro p
  constructor
  · intro hp
    obtain ⟨x, _, y, ordered⟩ := ff p hp
    obtain ⟨q, hq, orderedQ⟩ := (same x y).mp ⟨p, hp, ordered⟩
    exact (orderedPair_unique E model orderedQ ordered) ▸ hq
  · intro hp
    obtain ⟨x, _, y, ordered⟩ := gg p hp
    obtain ⟨q, hq, orderedQ⟩ := (same x y).mpr ⟨p, hp, ordered⟩
    exact (orderedPair_unique E model orderedQ ordered) ▸ hq

private def pointwisePair : Formula 4 :=
  .ex (.ex ((orderedPair 2 4 5).conj ((functionOn 3 0).conj
    (.all (.all ((edge 3 6 7).iff
      ((Formula.mem 6 0).conj (rename ![4, 5, 1, 6, 7] pointwiseValue))))))))

private theorem realize_pointwisePair (domain op pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain, op] pair) result) pointwisePair ↔
      ∃ f g, OrderedPairSpec E pair f g ∧ Realize E ![result, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
          ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ StepValue E op a b y := by
  simp [pointwisePair, pointwiseValue, Realize, realize_orderedPair, realize_functionOn, realize_edge,
    realize_stepValue, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]
  constructor
  · rintro ⟨f, g, hp, hf, h⟩
    exact ⟨f, g, hp, hf, fun x y => ⟨(h x y).1, fun ⟨hx, a, b, ha, hb, hc⟩ =>
      (h x y).2 hx a b ha hb hc⟩⟩
  · rintro ⟨f, g, hp, hf, h⟩
    exact ⟨f, g, hp, hf, fun x y => ⟨(h x y).mp, fun hx a b ha hb hc =>
      (h x y).mpr ⟨hx, a, b, ha, hb, hc⟩⟩⟩

/-- The pointwise scalar operation forms one internal operation table on the
full function product. -/
theorem exists_pointwiseOperation (model : Models E ZF)
    {domain scalars scalarSquare op functionSpace : M}
    (cart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2))
    (operation : Realize E ![op, scalarSquare, scalars] (mapsTo 0 1 2))
    (space : ∀ f, E f functionSpace ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) :
    ∃ functionSquare functionOp,
      Realize E ![functionSquare, functionSpace, functionSpace] (cartesian 0 1 2) ∧
      Realize E ![functionOp, functionSquare, functionSpace] (mapsTo 0 1 2) ∧
      ∀ f g result, E f functionSpace → E g functionSpace →
        (StepValue E functionOp f g result ↔
          Realize E ![result, domain] (functionOn 0 1) ∧
          ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
            ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ StepValue E op a b y) := by
  obtain ⟨square, squareSpec⟩ := InternalSetOperations.exists_cartesian E model functionSpace functionSpace
  have total (pair : M) (hp : E pair square) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc ![domain, op] pair) result) pointwisePair := by
    obtain ⟨f, g, hf, hg, ordered⟩ :=
      ((realize_cartesian E ![square, functionSpace, functionSpace] 0 1 2).mp squareSpec pair).mp hp
    obtain ⟨result, maps, edges⟩ := exists_pointwiseFunction E model cart operation ((space f).mp hf) ((space g).mp hg)
    have graph := ((realize_mapsTo E ![result, domain, scalars] 0 1 2).mp maps).1
    refine ⟨result, (realize_pointwisePair E domain op pair result).mpr ⟨f, g, ordered, graph, edges⟩, ?_⟩
    intro other otherSpec
    obtain ⟨f', g', ordered', otherGraph, otherEdges⟩ :=
      (realize_pointwisePair E domain op pair other).mp otherSpec
    obtain ⟨eqF, eqG⟩ := orderedPair_injective E ordered' ordered
    subst f'
    subst g'
    exact graph_eq_of_edges E model otherGraph graph fun x y => (otherEdges x y).trans (edges x y).symm
  obtain ⟨functionOp, opGraph, opEdges⟩ :=
    exists_functionGraph E model pointwisePair ![domain, op] square total
  have spec (pair result : M) : EdgeSpec E functionOp pair result ↔ E pair square ∧
      ∃ f g, OrderedPairSpec E pair f g ∧ Realize E ![result, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
          ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ StepValue E op a b y :=
    (realize_edge E ![functionOp, pair, result] 0 1 2).symm.trans
      ((opEdges pair result).trans (and_congr_right fun _ => realize_pointwisePair E domain op pair result))
  have maps : Realize E ![functionOp, square, functionSpace] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![functionOp, square, functionSpace] 0 1 2).mpr ⟨opGraph, ?_⟩
    intro pair result hp edge
    obtain ⟨f, g, hf, hg, ordered⟩ :=
      ((realize_cartesian E ![square, functionSpace, functionSpace] 0 1 2).mp squareSpec pair).mp hp
    obtain ⟨_, f', g', ordered', graph, values⟩ := (spec pair result).mp edge
    obtain ⟨eqF, eqG⟩ := orderedPair_injective E ordered' ordered
    subst f'
    subst g'
    obtain ⟨canonical, canonMap, canonValues⟩ :=
      exists_pointwiseFunction E model cart operation ((space f).mp hf) ((space g).mp hg)
    have eq := graph_eq_of_edges E model graph
      ((realize_mapsTo E ![canonical, domain, scalars] 0 1 2).mp canonMap).1
      (fun x y => (values x y).trans (canonValues x y).symm)
    exact (space result).mpr (eq.symm ▸ canonMap)
  refine ⟨square, functionOp, squareSpec, maps, ?_⟩
  intro f g result hf hg
  constructor
  · rintro ⟨pair, ordered, edge⟩
    obtain ⟨_, f', g', ordered', graph, values⟩ := (spec pair result).mp edge
    obtain ⟨eqF, eqG⟩ := orderedPair_injective E ordered' ordered
    subst f'
    subst g'
    exact ⟨graph, values⟩
  · rintro ⟨graph, values⟩
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model f g
    have hp := ((realize_cartesian E ![square, functionSpace, functionSpace] 0 1 2).mp squareSpec pair).mpr
      ⟨f, g, hf, hg, ordered⟩
    exact ⟨pair, ordered, (spec pair result).mpr ⟨hp, f, g, ordered, graph, values⟩⟩

end OAI.PartitionConsistency.InternalPointwiseOperations
