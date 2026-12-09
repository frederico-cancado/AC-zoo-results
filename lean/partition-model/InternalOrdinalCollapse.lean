import InternalFiniteSets
import InternalLexicographicOrder

/-!
# The ordinal range of an internal collapse graph

The recursion equation puts the images of all predecessors in the value at
each point. Linearity and Foundation make the graph injective. Replacement
collects its transitive, membership-linearly-ordered range as an ordinal.
-/

namespace OAI.PartitionConsistency.InternalOrdinalCollapse

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalOrdinalBounds InternalFiniteSets

variable {M : Type*} (E : M → M → Prop)

theorem ordinal_range_of_recursiveGraph (model : Models E ZF) {d f : M}
    {before : M → M → Prop}
    (transitive : ∀ x y z, E x d → E y d → E z d → before x y → before y z → before x z)
    (linear : ∀ x y, E x d → E y d → x = y ∨ before x y ∨ before y x)
    (graph : Realize E ![f, d] (functionOn 0 1))
    (equation : ∀ x y, E x d → EdgeSpec E f x y → ∀ z,
      E z y ↔ ∃ w, E w d ∧ before w x ∧ EdgeSpec E f w z) :
    ∃ o, Realize E ![o] (ordinal 0) ∧
      Realize E ![f, d, o] (injection 0 1 2) ∧ Realize E ![f, d, o] (surjection 0 1 2) ∧
      ∀ x y u v, E x d → E y d → EdgeSpec E f x u → EdgeSpec E f y v →
        (before x y ↔ E u v) := by
  have forward (x y u v : M) (hx : E x d) (hy : E y d)
      (hu : EdgeSpec E f x u) (hv : EdgeSpec E f y v) (ord : before x y) : E u v :=
    (equation y v hy hv u).mpr ⟨x, hx, ord, hu⟩
  have injective (x y v : M) (hx : E x d) (hy : E y d)
      (hX : EdgeSpec E f x v) (hY : EdgeSpec E f y v) : x = y := by
    rcases linear x y hx hy with eq | lt | gt
    · exact eq
    · exact (mem_irrefl E model v (forward x y v v hx hy hX hY lt)).elim
    · exact (mem_irrefl E model v (forward y x v v hy hx hY hX gt)).elim
  have reflect (x y u v : M) (hx : E x d) (hy : E y d) (hu : EdgeSpec E f x u)
      (hv : EdgeSpec E f y v) : before x y ↔ E u v := by
    refine ⟨forward x y u v hx hy hu hv, fun hs => ?_⟩
    obtain ⟨w, hw, hwy, hwU⟩ := (equation y v hy hv u).mp hs
    exact (injective w x u hw hx hwU hu) ▸ hwy
  obtain ⟨o, range⟩ := exists_image E model graph (fun _ h => h)
  have transO : Realize E ![o] (transitiveSet 0) := by
    refine (realize_transitiveSet E ![o] 0).mpr fun u v hu hv => ?_
    obtain ⟨x, hx, hxu⟩ := (range u).mp hu
    obtain ⟨y, hy, _, hyv⟩ := (equation x u hx hxu v).mp hv
    exact (range v).mpr ⟨y, hy, hyv⟩
  have single := ((realize_functionOn E ![f, d] 0 1).mp graph).2
  have linearO : Realize E ![o] (membershipLinear 0) := by
    refine (realize_membershipLinear E ![o] 0).mpr ⟨fun u _ => mem_irrefl E model u, ?_, ?_⟩
    · intro u v w hu hv hw huv hvw
      obtain ⟨x, hx, hXu⟩ := (range u).mp hu
      obtain ⟨y, hy, hYv⟩ := (range v).mp hv
      obtain ⟨z, hz, hZw⟩ := (range w).mp hw
      exact forward x z u w hx hz hXu hZw (transitive x y z hx hy hz
        ((reflect x y u v hx hy hXu hYv).mpr huv) ((reflect y z v w hy hz hYv hZw).mpr hvw))
    · intro u v hu hv
      obtain ⟨x, hx, hXu⟩ := (range u).mp hu
      obtain ⟨y, hy, hYv⟩ := (range v).mp hv
      rcases linear x y hx hy with eq | lt | gt
      · subst y
        obtain ⟨w, _, unique⟩ := single x hx
        exact .inl ((unique u hXu).trans (unique v hYv).symm)
      · exact .inr (.inl (forward x y u v hx hy hXu hYv lt))
      · exact .inr (.inr (forward y x v u hy hx hYv hXu gt))
  have maps : Realize E ![f, d, o] (mapsTo 0 1 2) := (realize_mapsTo E ![f, d, o] 0 1 2).mpr
    ⟨graph, fun x y hx hxy => (range y).mpr ⟨x, hx, hxy⟩⟩
  exact ⟨o, ordinal_of_transitive_linear E model transO linearO,
    (realize_injection E ![f, d, o] 0 1 2).mpr ⟨maps, injective⟩,
    (realize_surjection E ![f, d, o] 0 1 2).mpr ⟨maps, fun y => (range y).mp⟩, reflect⟩

end OAI.PartitionConsistency.InternalOrdinalCollapse
