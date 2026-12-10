import InternalGraphOperations
import InternalOrdinalBounds

/-!
# Uniqueness of pointed membership codes in ZF

The last paragraph of Frederico Cançado's *Bases over one fixed field and
the axiom of choice* uses uniqueness of transitive collapse to separate
codes for distinct points. The argument uses internal Foundation and
Extensionality, so the external membership relation need not be
well-founded.
-/

namespace OAI.PartitionConsistency.InternalPointedCollapse

open Formula SetLanguage InternalGraphs InternalSlices InternalOrdinalBounds

variable {M : Type*} (E : M → M → Prop)

/-- A point belongs to the image of a disagreement between two graphs. -/
private def disagreement : Formula 4 :=
  .ex ((Formula.mem 4 0).conj ((edge 1 4 3).conj (edge 2 4 3).neg))

private theorem realize_disagreement (domain f g x : M) :
    Realize E (Fin.snoc ![domain, f, g] x) disagreement ↔
      ∃ a, E a domain ∧ EdgeSpec E f a x ∧ ¬ EdgeSpec E g a x := by
  simp [disagreement, Realize, realize_edge, Fin.snoc, Fin.castLT]

/-- Two internal function graphs realizing the same predecessor relation as
membership agree at every code vertex. Surjectivity onto the entire supplied
bounds is unnecessary. -/
theorem collapses_agree (model : Models E ZF) {domain f g fBound gBound : M}
    (fMap : Realize E ![f, domain, fBound] (mapsTo 0 1 2))
    (gMap : Realize E ![g, domain, gBound] (mapsTo 0 1 2))
    (r : M → M → Prop)
    (fCollapse : ∀ a x, E a domain → EdgeSpec E f a x → ∀ z,
      E z x ↔ ∃ b, E b domain ∧ r b a ∧ EdgeSpec E f b z)
    (gCollapse : ∀ a x, E a domain → EdgeSpec E g a x → ∀ z,
      E z x ↔ ∃ b, E b domain ∧ r b a ∧ EdgeSpec E g b z) :
    ∀ a x y, E a domain → EdgeSpec E f a x → EdgeSpec E g a y → x = y := by
  let fValues := (realize_mapsTo E ![f, domain, fBound] 0 1 2).mp fMap
  let gValues := (realize_mapsTo E ![g, domain, gBound] 0 1 2).mp gMap
  have fOn := (realize_functionOn E ![f, domain] 0 1).mp fValues.1
  have gOn := (realize_functionOn E ![g, domain] 0 1).mp gValues.1
  obtain ⟨bad, spec⟩ := (realize_separation E disagreement).mp
    (model _ (IsZFAxiom.separation disagreement)) ![domain, f, g] fBound
  have member (x : M) : E x bad ↔
      E x fBound ∧ ∃ a, E a domain ∧ EdgeSpec E f a x ∧ ¬ EdgeSpec E g a x :=
    (spec x).trans (and_congr_right fun _ => realize_disagreement E domain f g x)
  have noFailures : ¬ ∃ x, E x bad := by
    intro anyFailure
    obtain ⟨x, hx, minimal⟩ := foundation_minimal E model anyFailure
    obtain ⟨_, a, ha, fa, notGa⟩ := (member x).mp hx
    obtain ⟨y, ga, _⟩ := gOn.2 a ha
    have lowerAgrees {b z : M} (hb : E b domain) (inside : E z x) (fb : EdgeSpec E f b z) :
        EdgeSpec E g b z := by
      by_contra disagree
      exact minimal z ((member z).mpr ⟨fValues.2 b z hb fb, b, hb, fb, disagree⟩) inside
    have same : x = y := model_extensionality E model fun z => by
      constructor
      · intro hz
        obtain ⟨b, hb, predecessor, fb⟩ := (fCollapse a x ha fa z).mp hz
        exact (gCollapse a y ha ga z).mpr ⟨b, hb, predecessor, lowerAgrees hb hz fb⟩
      · intro hz
        obtain ⟨b, hb, predecessor, gb⟩ := (gCollapse a y ha ga z).mp hz
        obtain ⟨w, fw, _⟩ := fOn.2 b hb
        have inside := (fCollapse a x ha fa w).mpr ⟨b, hb, predecessor, fw⟩
        obtain ⟨_, _, uniq⟩ := gOn.2 b hb
        have eq := (uniq z gb).trans (uniq w (lowerAgrees hb inside fw)).symm
        exact eq.symm ▸ inside
    exact notGa (same.symm ▸ ga)
  intro a x y ha fx gy
  obtain ⟨_, _, unique⟩ := gOn.2 a ha
  have gx : EdgeSpec E g a x := by
    by_contra absent
    exact noFailures ⟨x, (member x).mpr ⟨fValues.2 a x ha fx, a, ha, fx, absent⟩⟩
  exact (unique x gx).trans (unique y gy).symm

end OAI.PartitionConsistency.InternalPointedCollapse
