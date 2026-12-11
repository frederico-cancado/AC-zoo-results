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

end OAI.PartitionConsistency.InternalPointwiseOperations
