import InternalNSTreeCosets
import InternalNSGeneration

/-!
# Internal Schreier transversals

A free generating family reaches the whole group. Thus every right coset
meets the connected partial transversal. Replacement gives an internal
function selecting its unique representative.
-/

namespace OAI.PartitionConsistency.InternalNSTree

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
open InternalWordFold InternalGroupTable InternalNSPrinciples InternalNSGeneration

variable {M : Type*} (E : M → M → Prop)

/-- The transversal together with the nontrivial Schreier generators.
The label of a generator is a pair of a representative and a basis index.
The generator itself is determined by the equation `h * s(r * g) = r * g`. -/
structure SchreierData (G m e H B genMap reps s L u : M) : Prop where
  basisMaps : Realize E ![genMap, B, G] (mapsTo 0 1 2)
  incl : ∀ x, E x reps → E x G
  unit : E e reps
  maps : Realize E ![s, G, reps] (mapsTo 0 1 2)
  rep : ∀ x y, EdgeSpec E s x y ↔ E x G ∧ E y reps ∧ InCoset E m H x y
  connected : ∀ S, E e S →
    (∀ a g x y, EdgeSpec E genMap a g → E x reps → E y reps →
      StepValue E m x g y → (E x S ↔ E y S)) →
    ∀ x, E x reps → E x S
  mem : ∀ p, E p L ↔ ∃ r a g y, OrderedPairSpec E p r a ∧ E r reps ∧
    EdgeSpec E genMap a g ∧ StepValue E m r g y ∧ ¬ E y reps
  genMaps : Realize E ![u, L, H] (mapsTo 0 1 2)
  gen : ∀ p h, EdgeSpec E u p h ↔ E p L ∧ E h H ∧ ∃ r a g y t,
    OrderedPairSpec E p r a ∧ EdgeSpec E genMap a g ∧ StepValue E m r g y ∧
      EdgeSpec E s y t ∧ StepValue E m h t y

theorem exists_transversal (model : Models E ZF) (choice : Realize E Fin.elim0 AC)
    {G sq m e H hs n B genMap : M} (grp : GroupTable E G sq m e)
    (grpH : GroupTable E H hs n e) (sub : Subgroup E G m H n) (free : FreeOn E B G m e genMap) :
    ∃ reps s, (∀ x, E x reps → E x G) ∧ E e reps ∧
      Realize E ![s, G, reps] (mapsTo 0 1 2) ∧
      (∀ x y, EdgeSpec E s x y ↔ E x G ∧ E y reps ∧ ∃ h, E h H ∧ StepValue E m h y x) ∧
      (∀ S, E e S →
        (∀ a g x y, EdgeSpec E genMap a g → E x reps → E y reps →
          StepValue E m x g y → (E x S ↔ E y S)) →
        ∀ x, E x reps → E x S) := by
  obtain ⟨reps, J, incl, unit, unique, connected, member, base, closed⟩ :=
    exists_partial_transversal E model choice grp grpH sub free
  have cover := generated_right E model grp free J base closed
  let p : Formula 5 := (Formula.mem 4 0).conj
    (.ex ((Formula.mem 5 1).conj (stepValue 2 5 4 3)))
  have meaning (x y : M) : Realize E (Fin.snoc (Fin.snoc ![reps, H, m] x) y) p ↔
      E y reps ∧ InCoset E m H x y := by
    simp only [p, Realize, InCoset, realize_stepValue]
    rfl
  have total (x : M) (hx : E x G) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![reps, H, m] x) y) p := by
    obtain ⟨y, hy, xy⟩ := ((member x).mp (cover x hx)).2
    refine ⟨y, (meaning x y).mpr ⟨hy, xy⟩, fun z hz => ?_⟩
    obtain ⟨hz', xz⟩ := (meaning x z).mp hz
    exact unique z y hz' hy (coset_trans E model grp grpH sub (incl z hz') hx (incl y hy)
      (coset_symm E model grp grpH sub hx (incl z hz') xz) xy)
  obtain ⟨s, graph, raw⟩ := exists_functionGraph E model p ![reps, H, m] G total
  have spec (x y : M) : EdgeSpec E s x y ↔ E x G ∧ E y reps ∧ InCoset E m H x y :=
    (realize_edge E ![s, x, y] 0 1 2).symm.trans ((raw x y).trans (and_congr Iff.rfl (meaning x y)))
  exact ⟨reps, s, incl, unit, (realize_mapsTo E ![s, G, reps] 0 1 2).mpr
    ⟨graph, fun x y _ h => ((spec x y).mp h).2.1⟩, spec, connected⟩

end OAI.PartitionConsistency.InternalNSTree
