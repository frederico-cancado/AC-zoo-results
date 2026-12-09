import InternalDisjointUnion
import InternalGraphOperations
import InternalFiniteSets

/-!
# Internal bijections for cardinal normal forms

First-order formulas and Replacement transport a product along a bijection
of its second factor and assemble a bijection from two disjoint parts.
-/

namespace OAI.PartitionConsistency.InternalCardinalOperations

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalDisjointUnion InternalAntichains InternalFiniteSets

variable {M : Type*} (E : M → M → Prop)

def productValue : Formula 3 :=
  .ex (.ex (.ex ((orderedPair 1 3 4).conj ((orderedPair 2 3 5).conj (edge 0 4 5)))))

theorem realize_productValue (f p q : M) :
    Realize E (Fin.snoc (Fin.snoc ![f] p) q) productValue ↔
      ∃ a x y, OrderedPairSpec E p a x ∧ OrderedPairSpec E q a y ∧ EdgeSpec E f x y := by
  simp [productValue, Realize, realize_orderedPair, realize_edge]

theorem exists_productBijection_right (model : Models E ZF) {f A B C P Q : M}
    (inject : Realize E ![f, B, C] (injection 0 1 2))
    (surject : Realize E ![f, B, C] (surjection 0 1 2))
    (hP : Realize E ![P, A, B] (cartesian 0 1 2))
    (hQ : Realize E ![Q, A, C] (cartesian 0 1 2)) :
    ∃ g, Realize E ![g, P, Q] (injection 0 1 2) ∧ Realize E ![g, P, Q] (surjection 0 1 2) := by
  have left := (realize_cartesian E ![P, A, B] 0 1 2).mp hP
  have right := (realize_cartesian E ![Q, A, C] 0 1 2).mp hQ
  have inj := (realize_injection E ![f, B, C] 0 1 2).mp inject
  have onto := (realize_surjection E ![f, B, C] 0 1 2).mp surject
  have maps := (realize_mapsTo E ![f, B, C] 0 1 2).mp inj.1
  have applyF := ((realize_functionOn E ![f, B] 0 1).mp maps.1).2
  have coordinates (p a x : M) (hp : E p P) (pair : OrderedPairSpec E p a x) : E a A ∧ E x B := by
    obtain ⟨v, w, hv, hw, pair'⟩ := (left p).mp hp
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair' pair
    exact ⟨hv, hw⟩
  have total (p : M) (hp : E p P) : ∃! q, Realize E (Fin.snoc (Fin.snoc ![f] p) q) productValue := by
    obtain ⟨a, x, ha, hx, hPair⟩ := (left p).mp hp
    obtain ⟨y, hy, unique⟩ := applyF x hx
    obtain ⟨q, pairQ⟩ := orderedPair_exists E model a y
    refine ⟨q, (realize_productValue E f p q).mpr ⟨a, x, y, hPair, pairQ, hy⟩, fun q' h' => ?_⟩
    obtain ⟨a', x', y', pairP', pairQ', hy'⟩ := (realize_productValue E f p q').mp h'
    obtain ⟨ea, ex⟩ := orderedPair_injective E pairP' hPair
    subst a'
    subst x'
    exact orderedPair_unique E model ((unique y' hy') ▸ pairQ') pairQ
  obtain ⟨g, hg, hEdge⟩ := exists_functionGraph E model productValue ![f] P total
  have edgeG (p q : M) : EdgeSpec E g p q ↔ E p P ∧
      ∃ a x y, OrderedPairSpec E p a x ∧ OrderedPairSpec E q a y ∧ EdgeSpec E f x y :=
    (realize_edge E ![g, p, q] 0 1 2).symm.trans
      ((hEdge p q).trans (and_congr_right fun _ => realize_productValue E f p q))
  have into : Realize E ![g, P, Q] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![g, P, Q] 0 1 2).mpr ⟨hg, fun p q hp h => ?_⟩
    obtain ⟨_, a, x, y, pairP, pairQ, hxy⟩ := (edgeG p q).mp h
    obtain ⟨ha, hx⟩ := coordinates p a x hp pairP
    exact (right q).mpr ⟨a, y, ha, maps.2 x y hx hxy, pairQ⟩
  refine ⟨g, (realize_injection E ![g, P, Q] 0 1 2).mpr ⟨into, ?_⟩,
    (realize_surjection E ![g, P, Q] 0 1 2).mpr ⟨into, ?_⟩⟩
  · intro p p' q hp hp' h h'
    obtain ⟨_, a, x, y, pairP, pairQ, hxy⟩ := (edgeG p q).mp h
    obtain ⟨_, a', x', y', pairP', pairQ', hxy'⟩ := (edgeG p' q).mp h'
    obtain ⟨ea, ey⟩ := orderedPair_injective E pairQ' pairQ
    subst a'
    subst y'
    have ex := inj.2 x x' y (coordinates p a x hp pairP).2 (coordinates p' a x' hp' pairP').2 hxy hxy'
    exact orderedPair_unique E model (ex ▸ pairP) pairP'
  · intro q hq
    obtain ⟨a, y, ha, hy, pairQ⟩ := (right q).mp hq
    obtain ⟨x, hx, hxy⟩ := onto.2 y hy
    obtain ⟨p, pairP⟩ := orderedPair_exists E model a x
    have hp := (left p).mpr ⟨a, x, ha, hx, pairP⟩
    exact ⟨p, hp, (edgeG p q).mpr ⟨hp, a, x, y, pairP, pairQ, hxy⟩⟩

def sumValue : Formula 8 := .ex
  (((Formula.mem 8 2).conj ((orderedPair 6 4 8).conj (edge 0 8 7))).disj
    ((Formula.mem 8 3).conj ((orderedPair 6 5 8).conj (edge 1 8 7))))

theorem realize_sumValue (f g P Q l r p y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, g, P, Q, l, r] p) y) sumValue ↔
      ∃ x, (E x P ∧ OrderedPairSpec E p l x ∧ EdgeSpec E f x y) ∨
        (E x Q ∧ OrderedPairSpec E p r x ∧ EdgeSpec E g x y) := by
  simp [sumValue, Realize, realize_orderedPair, realize_edge]

theorem exists_bijection_of_disjointParts (model : Models E ZF) {f g P Q Y W X D l r : M}
    (distinct : l ≠ r) (hD : Realize E ![D, P, Q, l, r] (disjointUnion 0 1 2 3 4))
    (hY : Realize E ![f, P, Y] (injection 0 1 2))
    (ontoY : Realize E ![f, P, Y] (surjection 0 1 2))
    (hW : Realize E ![g, Q, W] (injection 0 1 2))
    (ontoW : Realize E ![g, Q, W] (surjection 0 1 2))
    (cover : ∀ x, E x X ↔ E x Y ∨ E x W) (disjoint : ∀ x, E x Y → ¬ E x W) :
    ∃ h, Realize E ![h, D, X] (injection 0 1 2) ∧ Realize E ![h, D, X] (surjection 0 1 2) := by
  have domain := (realize_disjointUnion E ![D, P, Q, l, r] 0 1 2 3 4).mp hD
  have injF := (realize_injection E ![f, P, Y] 0 1 2).mp hY
  have injG := (realize_injection E ![g, Q, W] 0 1 2).mp hW
  have mapF := (realize_mapsTo E ![f, P, Y] 0 1 2).mp injF.1
  have mapG := (realize_mapsTo E ![g, Q, W] 0 1 2).mp injG.1
  have singleF := ((realize_functionOn E ![f, P] 0 1).mp mapF.1).2
  have singleG := ((realize_functionOn E ![g, Q] 0 1).mp mapG.1).2
  have total (p : M) (hp : E p D) : ∃! y, Realize E (Fin.snoc (Fin.snoc ![f, g, P, Q, l, r] p) y) sumValue := by
    obtain ⟨x, left | right⟩ := (domain p).mp hp
    · obtain ⟨y, hy, unique⟩ := singleF x left.1
      refine ⟨y, (realize_sumValue E f g P Q l r p y).mpr ⟨x, .inl ⟨left.1, left.2, hy⟩⟩, fun z hz => ?_⟩
      obtain ⟨u, h | h⟩ := (realize_sumValue E f g P Q l r p z).mp hz
      · exact unique z ((orderedPair_injective E h.2.1 left.2).2 ▸ h.2.2)
      · exact (distinct (orderedPair_injective E left.2 h.2.1).1).elim
    · obtain ⟨y, hy, unique⟩ := singleG x right.1
      refine ⟨y, (realize_sumValue E f g P Q l r p y).mpr ⟨x, .inr ⟨right.1, right.2, hy⟩⟩, fun z hz => ?_⟩
      obtain ⟨u, h | h⟩ := (realize_sumValue E f g P Q l r p z).mp hz
      · exact (distinct (orderedPair_injective E h.2.1 right.2).1).elim
      · exact unique z ((orderedPair_injective E h.2.1 right.2).2 ▸ h.2.2)
  obtain ⟨h, hh, hEdges⟩ := exists_functionGraph E model sumValue ![f, g, P, Q, l, r] D total
  have edges (p y : M) : EdgeSpec E h p y ↔ E p D ∧
      ∃ x, (E x P ∧ OrderedPairSpec E p l x ∧ EdgeSpec E f x y) ∨
        (E x Q ∧ OrderedPairSpec E p r x ∧ EdgeSpec E g x y) :=
    (realize_edge E ![h, p, y] 0 1 2).symm.trans
      ((hEdges p y).trans (and_congr_right fun _ => realize_sumValue E f g P Q l r p y))
  have into : Realize E ![h, D, X] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![h, D, X] 0 1 2).mpr ⟨hh, fun p y _ hP => ?_⟩
    obtain ⟨_, x, left | right⟩ := (edges p y).mp hP
    · exact (cover y).mpr (.inl (mapF.2 x y left.1 left.2.2))
    · exact (cover y).mpr (.inr (mapG.2 x y right.1 right.2.2))
  refine ⟨h, (realize_injection E ![h, D, X] 0 1 2).mpr ⟨into, ?_⟩,
    (realize_surjection E ![h, D, X] 0 1 2).mpr ⟨into, ?_⟩⟩
  · intro p q y _ _ hp hq
    obtain ⟨_, x, hP | hP⟩ := (edges p y).mp hp <;> obtain ⟨_, z, hQ | hQ⟩ := (edges q y).mp hq
    · exact orderedPair_unique E model ((injF.2 x z y hP.1 hQ.1 hP.2.2 hQ.2.2) ▸ hP.2.1) hQ.2.1
    · exact (disjoint y (mapF.2 x y hP.1 hP.2.2) (mapG.2 z y hQ.1 hQ.2.2)).elim
    · exact (disjoint y (mapF.2 z y hQ.1 hQ.2.2) (mapG.2 x y hP.1 hP.2.2)).elim
    · exact orderedPair_unique E model ((injG.2 x z y hP.1 hQ.1 hP.2.2 hQ.2.2) ▸ hP.2.1) hQ.2.1
  · intro y hy
    rcases (cover y).mp hy with left | right
    · obtain ⟨x, hx, hxy⟩ := ((realize_surjection E ![f, P, Y] 0 1 2).mp ontoY).2 y left
      obtain ⟨p, pair⟩ := orderedPair_exists E model l x
      have hp := (domain p).mpr ⟨x, .inl ⟨hx, pair⟩⟩
      exact ⟨p, hp, (edges p y).mpr ⟨hp, x, .inl ⟨hx, pair, hxy⟩⟩⟩
    · obtain ⟨x, hx, hxy⟩ := ((realize_surjection E ![g, Q, W] 0 1 2).mp ontoW).2 y right
      obtain ⟨p, pair⟩ := orderedPair_exists E model r x
      have hp := (domain p).mpr ⟨x, .inr ⟨hx, pair⟩⟩
      exact ⟨p, hp, (edges p y).mpr ⟨hp, x, .inr ⟨hx, pair, hxy⟩⟩⟩

theorem exists_composition_bijection (model : Models E ZF) {f g a b c : M}
    (iF : Realize E ![f, a, b] (injection 0 1 2)) (sF : Realize E ![f, a, b] (surjection 0 1 2))
    (iG : Realize E ![g, b, c] (injection 0 1 2)) (sG : Realize E ![g, b, c] (surjection 0 1 2)) :
    ∃ h, Realize E ![h, a, c] (injection 0 1 2) ∧ Realize E ![h, a, c] (surjection 0 1 2) := by
  have injF := (realize_injection E ![f, a, b] 0 1 2).mp iF
  have injG := (realize_injection E ![g, b, c] 0 1 2).mp iG
  have mapF := (realize_mapsTo E ![f, a, b] 0 1 2).mp injF.1
  have surF := (realize_surjection E ![f, a, b] 0 1 2).mp sF
  have surG := (realize_surjection E ![g, b, c] 0 1 2).mp sG
  obtain ⟨h, hh, edges⟩ := exists_composition E model injF.1 injG.1
  refine ⟨h, (realize_injection E ![h, a, c] 0 1 2).mpr ⟨hh, ?_⟩,
    (realize_surjection E ![h, a, c] 0 1 2).mpr ⟨hh, ?_⟩⟩
  · intro x y z hx hy hxz hyz
    obtain ⟨_, u, hxu, huz⟩ := (edges x z).mp hxz
    obtain ⟨_, v, hyv, hvz⟩ := (edges y z).mp hyz
    have same := injG.2 u v z (mapF.2 x u hx hxu) (mapF.2 y v hy hyv) huz hvz
    exact injF.2 x y u hx hy hxu (same.symm ▸ hyv)
  · intro z hz
    obtain ⟨y, hy, hyz⟩ := surG.2 z hz
    obtain ⟨x, hx, hxy⟩ := surF.2 y hy
    exact ⟨x, hx, (edges x z).mpr ⟨hx, y, hxy, hyz⟩⟩

theorem exists_empty_bijection (model : Models E ZF) {a b : M}
    (ha : EmptySpec E a) (hb : EmptySpec E b) :
    ∃ f, Realize E ![f, a, b] (injection 0 1 2) ∧ Realize E ![f, a, b] (surjection 0 1 2) := by
  obtain ⟨f, hf⟩ := model emptySet IsZFAxiom.emptySet
  have empty := (realize_empty E _ 0).mp hf
  have graph : Realize E ![f, a] (functionOn 0 1) := (realize_functionOn E ![f, a] 0 1).mpr
      ⟨fun p hp => (empty p hp).elim, fun x hx => (ha x hx).elim⟩
  have into : Realize E ![f, a, b] (mapsTo 0 1 2) := (realize_mapsTo E ![f, a, b] 0 1 2).mpr
      ⟨graph, fun x _ hx _ => (ha x hx).elim⟩
  exact ⟨f, (realize_injection E ![f, a, b] 0 1 2).mpr ⟨into, fun x _ _ hx => (ha x hx).elim⟩,
    (realize_surjection E ![f, a, b] 0 1 2).mpr ⟨into, fun y hy => (hb y hy).elim⟩⟩

end OAI.PartitionConsistency.InternalCardinalOperations
