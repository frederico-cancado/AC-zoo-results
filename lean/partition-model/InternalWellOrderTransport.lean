import InternalWellOrderCodes
import InternalGraphOperations

/-! Transport an internal well-order through a bijection. -/

namespace OAI.PartitionConsistency.InternalWellOrderTransport

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWellOrderCodes

variable {M : Type*} (E : M → M → Prop)

/-- An order-preserving internal bijection transports a well-order to its
codomain, without invoking a choice principle in the model. -/
theorem wellOrder_of_bijection (model : Models E ZF)
    {source target sourceRel targetRel f : M}
    (sourceOrder : WellOrderCode E source sourceRel)
    (inject : Realize E ![f, source, target] (injection 0 1 2))
    (surject : Realize E ![f, source, target] (surjection 0 1 2))
    (preserves : ∀ x y u v, E x source → E y source → EdgeSpec E f x u → EdgeSpec E f y v →
      (EdgeSpec E targetRel u v ↔ EdgeSpec E sourceRel x y)) :
    WellOrderCode E target targetRel := by
  obtain ⟨inverse, inverseInj, _, inverseEdges⟩ := exists_inverse_bijection E model inject surject
  have invMap := (realize_mapsTo E ![inverse, target, source] 0 1 2).mp
    ((realize_injection E ![inverse, target, source] 0 1 2).mp inverseInj).1
  have values := ((realize_functionOn E ![inverse, target] 0 1).mp invMap.1).2
  have back (u x : M) (edge : EdgeSpec E inverse u x) : E x source ∧ EdgeSpec E f x u :=
    ⟨((inverseEdges u x).mp edge).2.1, ((inverseEdges u x).mp edge).2.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu before
    obtain ⟨x, ux, _⟩ := values u hu
    have ⟨hx, xu⟩ := back u x ux
    exact sourceOrder.irrefl x hx ((preserves x x u u hx hx xu xu).mp before)
  · intro u v t hu hv ht uv vt
    obtain ⟨x, ux, _⟩ := values u hu
    obtain ⟨y, vy, _⟩ := values v hv
    obtain ⟨z, tz, _⟩ := values t ht
    have ⟨hx, xu⟩ := back u x ux
    have ⟨hy, yv⟩ := back v y vy
    have ⟨hz, zt⟩ := back t z tz
    exact (preserves x z u t hx hz xu zt).mpr (sourceOrder.trans x y z hx hy hz
      ((preserves x y u v hx hy xu yv).mp uv) ((preserves y z v t hy hz yv zt).mp vt))
  · intro u v hu hv
    obtain ⟨x, ux, _⟩ := values u hu
    obtain ⟨y, vy, _⟩ := values v hv
    have ⟨hx, xu⟩ := back u x ux
    have ⟨hy, yv⟩ := back v y vy
    rcases sourceOrder.total x y hx hy with eq | before | after
    · subst y
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![f, source] 0 1).mp
        ((realize_mapsTo E ![f, source, target] 0 1 2).mp
          ((realize_injection E ![f, source, target] 0 1 2).mp inject).1).1).2 x hx
      exact .inl ((unique u xu).trans (unique v yv).symm)
    · exact .inr (.inl ((preserves x y u v hx hy xu yv).mpr before))
    · exact .inr (.inr ((preserves y x v u hy hx yv xu).mpr after))
  · intro subset sub inhabited
    obtain ⟨image, imageSpec⟩ := exists_image E model invMap.1 sub
    have imageSub (x : M) (hx : E x image) : E x source := by
      obtain ⟨u, hu, ux⟩ := (imageSpec x).mp hx
      exact (back u x ux).1
    obtain ⟨u, hu⟩ := inhabited
    obtain ⟨x, ux, _⟩ := values u (sub u hu)
    have imageHas : ∃ x, E x image := ⟨x, (imageSpec x).mpr ⟨u, hu, ux⟩⟩
    obtain ⟨least, leastIn, minimum⟩ := sourceOrder.minimum image imageSub imageHas
    obtain ⟨winner, winnerIn, winnerBack⟩ := (imageSpec least).mp leastIn
    have ⟨leastSource, leastForward⟩ := back winner least winnerBack
    refine ⟨winner, winnerIn, ?_⟩
    intro other otherIn before
    obtain ⟨y, otherBack, _⟩ := values other (sub other otherIn)
    have ⟨ySource, yForward⟩ := back other y otherBack
    exact minimum y ((imageSpec y).mpr ⟨other, otherIn, otherBack⟩)
      ((preserves y least other winner ySource leastSource yForward leastForward).mp before)

#print axioms wellOrder_of_bijection

end OAI.PartitionConsistency.InternalWellOrderTransport
