import InternalGraphOperations
import InternalOrdinalBounds

/-!
# Adjoining one element to an internal finite set

The proof extends the original enumeration by one new edge at the internal
successor of its domain. It works for lengths in the model's own omega.
-/

namespace OAI.PartitionConsistency.InternalFiniteSets

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalAntichains InternalOrdinalBounds InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

theorem exists_adjoin (model : Models E ZF) (a x : M) :
    ∃ b, ∀ y, E y b ↔ E y a ∨ y = x := by
  obtain ⟨single, hsingle⟩ := unorderedPair_exists E model x x
  obtain ⟨b, hb⟩ := exists_binaryUnion E model a single
  exact ⟨b, fun y => by rw [hb y, hsingle y, or_self]⟩

theorem mem_irrefl (model : Models E ZF) (x : M) : ¬ E x x := by
  intro hx
  obtain ⟨s, hs⟩ := unorderedPair_exists E model x x
  have hxs := (hs x).mpr (.inl rfl)
  obtain ⟨m, hm, hmin⟩ := foundation_minimal E model ⟨x, hxs⟩
  have eq := ((hs m).mp hm).elim id id
  exact hmin x hxs (eq.symm ▸ hx)

theorem ordinal_successor (model : Models E ZF) {a b : M}
    (ha : Realize E ![a] (ordinal 0)) (successor : SuccessorSpec E b a) :
    Realize E ![b] (ordinal 0) := by
  have transA := (realize_transitiveSet E ![a] 0).mp ha.1
  have linearA := (realize_membershipLinear E ![a] 0).mp ha.2.1
  apply ordinal_of_transitive_linear E model
  · refine (realize_transitiveSet E ![b] 0).mpr fun x y hb hy => (successor y).mpr (.inl ?_)
    exact ((successor x).mp hb).elim (fun hx => transA x y hx hy) (fun eq => eq ▸ hy)
  · refine (realize_membershipLinear E ![b] 0).mpr ⟨fun x _ => mem_irrefl E model x, ?_, ?_⟩
    · intro x y z _ _ hz hxy hyz
      rcases (successor z).mp hz with old | newest
      · have hy := transA z y old hyz
        exact linearA.2.1 x y z (transA y x hy hxy) hy old hxy hyz
      · subst z
        exact transA y x hyz hxy
    · intro x y hx hy
      rcases (successor x).mp hx with oldX | newX <;> rcases (successor y).mp hy with oldY | newY
      · exact linearA.2.2 x y oldX oldY
      · exact .inr (.inl (newY.symm ▸ oldX))
      · exact .inr (.inr (newX.symm ▸ oldY))
      · exact .inl (newX.trans newY.symm)

/-- An internal set of ordinals is contained in an ordinal. -/
theorem exists_ordinalCover (model : Models E ZF) {s : M}
    (members : ∀ x, E x s → Realize E ![x] (ordinal 0)) :
    ∃ a, Realize E ![a] (ordinal 0) ∧ ∀ x, E x s → E x a := by
  obtain ⟨u, hU, bound⟩ := exists_ordinalBound E model members
  obtain ⟨a, hA⟩ := exists_adjoin E model u u
  refine ⟨a, ordinal_successor E model hU hA, fun x hx => ?_⟩
  have sub (y : M) (hy : E y x) := (bound y).mpr ⟨x, hx, hy⟩
  rcases InternalOrdinalOrder.ordinal_eq_or_mem_of_subset E model (members x hx) hU sub with eq | lt
  · exact (hA x).mpr (.inr eq)
  · exact (hA x).mpr (.inl lt)

def addedEdge : Formula 5 :=
  ((Formula.equal 3 1).conj (Formula.equal 4 2)).disj
    ((Formula.equal 3 1).neg.conj (edge 0 3 4))

theorem realize_addedEdge (f a b x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, a, b] x) y) addedEdge ↔
      (x = a ∧ y = b) ∨ (x ≠ a ∧ EdgeSpec E f x y) := by
  simp only [addedEdge, Realize, realize_edge]
  rfl

/-- Extend an internal graph by prescribing a value at one fresh argument. -/
theorem exists_extendedGraph (model : Models E ZF) {f d d' a b : M}
    (hf : Realize E ![f, d] (functionOn 0 1)) (ha : ¬ E a d)
    (adjoin : ∀ x, E x d' ↔ E x d ∨ x = a) :
    ∃ g, Realize E ![g, d'] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E g x y ↔ (x = a ∧ y = b) ∨ (E x d ∧ EdgeSpec E f x y) := by
  classical
  have single := ((realize_functionOn E ![f, d] 0 1).mp hf).2
  have total (x : M) (hx : E x d') :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![f, a, b] x) y) addedEdge := by
    by_cases same : x = a
    · exact ⟨b, (realize_addedEdge E f a b x b).mpr (.inl ⟨same, rfl⟩), fun y hy =>
        ((realize_addedEdge E f a b x y).mp hy).elim And.right (fun h => (h.1 same).elim)⟩
    · have old := ((adjoin x).mp hx).resolve_right same
      obtain ⟨y, hy, hyUnique⟩ := single x old
      refine ⟨y, (realize_addedEdge E f a b x y).mpr (.inr ⟨same, hy⟩), fun z hz => ?_⟩
      exact ((realize_addedEdge E f a b x z).mp hz).elim (fun h => (same h.1).elim)
        (fun h => hyUnique z h.2)
  obtain ⟨g, hg, hEdges⟩ := exists_functionGraph E model addedEdge ![f, a, b] d' total
  refine ⟨g, hg, fun x y => ?_⟩
  have meaning : Realize E ![g, x, y] (edge 0 1 2) ↔ EdgeSpec E g x y :=
    realize_edge E ![g, x, y] 0 1 2
  rw [← meaning, hEdges, realize_addedEdge E f a b x y, adjoin x]
  constructor
  · rintro ⟨hx, fresh | old⟩
    · exact .inl fresh
    · exact .inr ⟨hx.resolve_right old.1, old.2⟩
  · rintro (fresh | old)
    · exact ⟨.inr fresh.1, .inl fresh⟩
    · exact ⟨.inl old.1, .inr ⟨fun eq => ha (eq ▸ old.1), old.2⟩⟩

theorem realize_finiteFormula (a : M) : Realize E ![a] finiteFormula ↔
    ∃ w, Realize E ![w] (omega 0) ∧ ∃ n, E n w ∧ ∃ f,
      Realize E ![f, n, a] (injection 0 1 2) ∧ Realize E ![f, n, a] (surjection 0 1 2) := by
  change (∃ w, Realize E (Fin.snoc ![a] w) (omega 1) ∧ ∃ n, E n w ∧ ∃ f,
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc ![a] w) n) f) (injection 3 2 0) ∧
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc ![a] w) n) f) (surjection 3 2 0)) ↔ _
  apply exists_congr
  intro w
  refine and_congr ((realize_omega E _ 1).trans (realize_omega E ![w] 0).symm) ?_
  apply exists_congr
  intro n
  refine and_congr Iff.rfl ?_
  apply exists_congr
  intro f
  exact and_congr (injection_normalize E _ 3 2 0) (surjection_normalize E _ 3 2 0)

theorem adjoin_is_finite (model : Models E ZF) {s t b : M}
    (hs : Realize E ![s] finiteFormula) (hb : ¬ E b s)
    (add : ∀ y, E y t ↔ E y s ∨ y = b) : Realize E ![t] finiteFormula := by
  obtain ⟨w, hw, n, hn, f, hi, hs⟩ := (realize_finiteFormula E s).mp hs
  obtain ⟨n', hn', addN⟩ := ((realize_omega E ![w] 0).mp hw).1.2 n hn
  have iffInj := (realize_injection E ![f, n, s] 0 1 2).mp hi
  have iffSurj := (realize_surjection E ![f, n, s] 0 1 2).mp hs
  have maps := (realize_mapsTo E ![f, n, s] 0 1 2).mp iffInj.1
  obtain ⟨g, hg, edges⟩ := exists_extendedGraph E model maps.1 (mem_irrefl E model n) addN
  have function : Realize E ![g, n', t] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![g, n', t] 0 1 2).mpr ⟨hg, fun x y _ h => ?_⟩
    rcases (edges x y).mp h with h | h
    · exact (add y).mpr (.inr h.2)
    · exact (add y).mpr (.inl (maps.2 x y h.1 h.2))
  refine (realize_finiteFormula E t).mpr ⟨w, hw, n', hn', g, ?_, ?_⟩
  · refine (realize_injection E ![g, n', t] 0 1 2).mpr ⟨function, fun x y z _ _ hx hy => ?_⟩
    rcases (edges x z).mp hx with hX | hX <;> rcases (edges y z).mp hy with hY | hY
    · exact hX.1.trans hY.1.symm
    · exact (hb (hX.2 ▸ maps.2 y z hY.1 hY.2)).elim
    · exact (hb (hY.2 ▸ maps.2 x z hX.1 hX.2)).elim
    · exact iffInj.2 x y z hX.1 hY.1 hX.2 hY.2
  · refine (realize_surjection E ![g, n', t] 0 1 2).mpr ⟨function, fun y hy => ?_⟩
    rcases (add y).mp hy with old | new
    · obtain ⟨x, hx, val⟩ := iffSurj.2 y old
      exact ⟨x, (addN x).mpr (.inl hx), (edges x y).mpr (.inr ⟨hx, val⟩)⟩
    · exact ⟨n, (addN n).mpr (.inr rfl), (edges n y).mpr (.inl ⟨rfl, new⟩)⟩

end OAI.PartitionConsistency.InternalFiniteSets
