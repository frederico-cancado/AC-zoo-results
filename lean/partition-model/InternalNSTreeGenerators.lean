import InternalNSTreeTransversal

/-!
# Constructing the internal Schreier generators

The index set is separated from the product of the transversal and the
basis. Right cancellation makes the generator associated with each
retained pair unique, so Replacement gives its graph.
-/

namespace OAI.PartitionConsistency.InternalNSTree

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalSetOperations
open InternalWordFold InternalGroupTable InternalNSPrinciples InternalNSGeneration

variable {M : Type*} (E : M → M → Prop)

private def label : Formula 4 :=
  .ex (.ex (.ex (.ex ((orderedPair 3 4 5).conj ((Formula.mem 4 0).conj
    ((edge 1 5 6).conj ((stepValue 2 4 6 7).conj (Formula.mem 7 0).neg)))))))

private theorem realize_label (reps genMap m p : M) :
    Realize E (Fin.snoc ![reps, genMap, m] p) label ↔
      ∃ r a g y, OrderedPairSpec E p r a ∧ E r reps ∧
        EdgeSpec E genMap a g ∧ StepValue E m r g y ∧ ¬ E y reps := by
  simp only [label, Realize, realize_orderedPair, realize_edge, realize_stepValue]
  rfl

private def generator : Formula 6 :=
  (Formula.mem 5 0).conj (.ex (.ex (.ex (.ex (.ex ((orderedPair 4 6 7).conj
    ((edge 1 7 8).conj ((stepValue 2 6 8 9).conj
      ((edge 3 9 10).conj (stepValue 2 5 10 9))))))))))

private theorem realize_generator (H genMap m s p h : M) :
    Realize E (Fin.snoc (Fin.snoc ![H, genMap, m, s] p) h) generator ↔
      E h H ∧ ∃ r a g y t, OrderedPairSpec E p r a ∧ EdgeSpec E genMap a g ∧
        StepValue E m r g y ∧ EdgeSpec E s y t ∧ StepValue E m h t y := by
  simp only [generator, Realize, realize_orderedPair, realize_edge, realize_stepValue]
  rfl

theorem exists_schreier_data (model : Models E ZF) (choice : Realize E Fin.elim0 AC)
    {G sq m e H hs n B genMap : M} (grp : GroupTable E G sq m e)
    (grpH : GroupTable E H hs n e) (sub : Subgroup E G m H n) (free : FreeOn E B G m e genMap) :
    ∃ reps s L u, SchreierData E G m e H B genMap reps s L u := by
  obtain ⟨reps, s, incl, unit, maps, rep, connected⟩ :=
    exists_transversal E model choice grp grpH sub free
  obtain ⟨product, cart⟩ := exists_cartesian E model reps B
  obtain ⟨L, rawL⟩ := (realize_separation E label).mp
    (model _ (IsZFAxiom.separation label)) ![reps, genMap, m] product
  have labels (p : M) : E p L ↔ ∃ r a g y, OrderedPairSpec E p r a ∧ E r reps ∧
      EdgeSpec E genMap a g ∧ StepValue E m r g y ∧ ¬ E y reps := by
    rw [rawL p, realize_label]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨r, a, g, _, pair, hr, ag, _, _⟩ := h
    exact ((realize_cartesian E ![product, reps, B] 0 1 2).mp cart p).mpr
      ⟨r, a, hr, dom E (free.maps E) ag, pair⟩
  have total (p : M) (hp : E p L) :
      ∃! h, Realize E (Fin.snoc (Fin.snoc ![H, genMap, m, s] p) h) generator := by
    obtain ⟨r, a, g, y, pair, _, ag, ry, _⟩ := (labels p).mp hp
    obtain ⟨t, yt⟩ := val E maps (prod_mem E grp ry).2.2
    obtain ⟨h, hh, ht⟩ := ((rep y t).mp yt).2.2
    refine ⟨h, (realize_generator E H genMap m s p h).mpr ⟨hh, r, a, g, y, t, pair, ag, ry, yt, ht⟩,
      fun k hk => ?_⟩
    obtain ⟨_, r', a', g', y', t', pair', ag', ry', yt', kt⟩ :=
      (realize_generator E H genMap m s p k).mp hk
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair' pair
    obtain rfl := single E (free.maps E) ag' ag
    obtain rfl := prod_eq E model grp ry' ry
    obtain rfl := single E maps yt' yt
    exact cancel_right E model grp kt ht
  obtain ⟨u, onL, rawU⟩ := exists_functionGraph E model generator ![H, genMap, m, s] L total
  have spec (p h : M) : EdgeSpec E u p h ↔ E p L ∧ E h H ∧ ∃ r a g y t,
      OrderedPairSpec E p r a ∧ EdgeSpec E genMap a g ∧ StepValue E m r g y ∧
        EdgeSpec E s y t ∧ StepValue E m h t y :=
    (realize_edge E ![u, p, h] 0 1 2).symm.trans
      ((rawU p h).trans (and_congr Iff.rfl (realize_generator E H genMap m s p h)))
  have genMaps : Realize E ![u, L, H] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![u, L, H] 0 1 2).mpr ⟨onL, fun p h _ hu => ((spec p h).mp hu).2.1⟩
  exact ⟨reps, s, L, u, free.maps E, incl, unit, maps, rep, connected, labels, genMaps, spec⟩

end OAI.PartitionConsistency.InternalNSTree
