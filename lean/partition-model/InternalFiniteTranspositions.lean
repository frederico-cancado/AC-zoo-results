import InternalFiniteRanges
import InternalEnumerationReordering

/-! Definable transpositions and cancellation of successor bijections. -/

namespace OAI.PartitionConsistency.InternalFiniteTranspositions

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteRanges InternalOmegaInduction InternalEnumerationReordering

variable {M : Type*} (E : M → M → Prop)

def SwapValue (a b x y : M) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ x ≠ a ∧ y = a) ∨ (x ≠ a ∧ x ≠ b ∧ y = x)

def swapValue : Formula 4 :=
  (((Formula.equal 2 0).conj (Formula.equal 3 1)).disj
    (((Formula.equal 2 1).conj (((Formula.equal 2 0).neg).conj (Formula.equal 3 0))).disj
    (((Formula.equal 2 0).neg).conj (((Formula.equal 2 1).neg).conj (Formula.equal 3 2)))))

theorem realize_swapValue (a b x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![a, b] x) y) swapValue ↔ SwapValue a b x y := by
  simp [swapValue, SwapValue, Realize]

theorem swapValue_symm {a b x y : M} (h : SwapValue a b x y) : SwapValue a b y x := by
  classical
  rcases h with ⟨xa, yb⟩ | ⟨xb, ne, ya⟩ | ⟨neA, neB, yx⟩
  · by_cases eq : a = b
    · exact .inl ⟨yb.trans eq.symm, xa.trans eq⟩
    · exact .inr (.inl ⟨yb, fun h => eq (h.symm.trans yb), xa⟩)
  · exact .inl ⟨ya, xb⟩
  · exact .inr (.inr ⟨fun h => neA (yx.symm.trans h), fun h => neB (yx.symm.trans h), yx.symm⟩)

theorem swapValue_unique {a b x y z : M} (hy : SwapValue a b x y) (hz : SwapValue a b x z) : y = z := by
  classical
  rcases hy with ⟨xa, yb⟩ | ⟨xb, na, ya⟩ | ⟨na, nb, yx⟩ <;>
    rcases hz with ⟨xa', zb⟩ | ⟨xb', na', za⟩ | ⟨na', nb', zx⟩
  all_goals first | exact yb.trans zb.symm | exact (na' xa).elim | exact (na xa').elim |
    exact (nb' xb).elim | exact (nb xb').elim | exact ya.trans za.symm | exact yx.trans zx.symm

/-- Swapping two members of an internal set is an internal involutive
bijection, including when the two members coincide. -/
theorem exists_transposition (model : Models E ZF) {domain a b : M}
    (ha : E a domain) (hb : E b domain) :
    ∃ swap, Realize E ![swap, domain, domain] (injection 0 1 2) ∧
      Realize E ![swap, domain, domain] (surjection 0 1 2) ∧
      ∀ x y, EdgeSpec E swap x y ↔ E x domain ∧ SwapValue a b x y := by
  classical
  have total (x : M) (_ : E x domain) : ∃! y,
      Realize E (Fin.snoc (Fin.snoc ![a, b] x) y) swapValue := by
    by_cases xa : x = a
    · refine ⟨b, (realize_swapValue E a b x b).mpr (.inl ⟨xa, rfl⟩), ?_⟩
      intro y hy
      exact swapValue_unique ((realize_swapValue E a b x y).mp hy) (.inl ⟨xa, rfl⟩)
    · by_cases xb : x = b
      · refine ⟨a, (realize_swapValue E a b x a).mpr (.inr (.inl ⟨xb, xa, rfl⟩)), ?_⟩
        intro y hy
        exact swapValue_unique ((realize_swapValue E a b x y).mp hy) (.inr (.inl ⟨xb, xa, rfl⟩))
      · refine ⟨x, (realize_swapValue E a b x x).mpr (.inr (.inr ⟨xa, xb, rfl⟩)), ?_⟩
        intro y hy
        exact swapValue_unique ((realize_swapValue E a b x y).mp hy) (.inr (.inr ⟨xa, xb, rfl⟩))
  obtain ⟨swap, graph, edges⟩ := exists_functionGraph E model swapValue ![a, b] domain total
  have edge (x y : M) : EdgeSpec E swap x y ↔ E x domain ∧ SwapValue a b x y :=
    (realize_edge E ![swap, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_swapValue E a b x y))
  have maps : Realize E ![swap, domain, domain] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![swap, domain, domain] 0 1 2).mpr ⟨graph, ?_⟩
    intro x y hx h
    rcases ((edge x y).mp h).2 with ⟨_, eq⟩ | ⟨_, _, eq⟩ | ⟨_, _, eq⟩
    · exact eq.symm ▸ hb
    · exact eq.symm ▸ ha
    · exact eq.symm ▸ hx
  refine ⟨swap, (realize_injection E ![swap, domain, domain] 0 1 2).mpr ⟨maps, ?_⟩,
    (realize_surjection E ![swap, domain, domain] 0 1 2).mpr ⟨maps, ?_⟩, edge⟩
  · intro x y z _ _ ex ey
    exact swapValue_unique (swapValue_symm ((edge x z).mp ex).2) (swapValue_symm ((edge y z).mp ey).2)
  · intro y hy
    obtain ⟨x, hx, _⟩ := ((realize_functionOn E ![swap, domain] 0 1).mp graph).2 y hy
    have xIn := ((realize_mapsTo E ![swap, domain, domain] 0 1 2).mp maps).2 y x hy hx
    exact ⟨x, xIn, (edge x y).mpr ⟨xIn, swapValue_symm ((edge y x).mp hx).2⟩⟩

/-- Cancel the last element from a bijection between two successor sets.
The proof uses a definable transposition and Foundation, and works for
internally finite or nonstandard successor indices alike. -/
theorem successor_bijection_restrict (model : Models E ZF) {n nSucc m mSucc f : M}
    (succN : SuccessorSpec E nSucc n) (succM : SuccessorSpec E mSucc m)
    (finj : Realize E ![f, nSucc, mSucc] (injection 0 1 2))
    (fsurj : Realize E ![f, nSucc, mSucc] (surjection 0 1 2)) :
    ∃ g, Realize E ![g, n, m] (injection 0 1 2) ∧
      Realize E ![g, n, m] (surjection 0 1 2) := by
  have fi := (realize_injection E ![f, nSucc, mSucc] 0 1 2).mp finj
  have fs := (realize_surjection E ![f, nSucc, mSucc] 0 1 2).mp fsurj
  have fm := (realize_mapsTo E ![f, nSucc, mSucc] 0 1 2).mp fi.1
  have nIn : E n nSucc := (succN n).mpr (.inr rfl)
  have mIn : E m mSucc := (succM m).mpr (.inr rfl)
  obtain ⟨last, lastEdge, _⟩ := ((realize_functionOn E ![f, nSucc] 0 1).mp fm.1).2 n nIn
  have lastIn := fm.2 n last nIn lastEdge
  obtain ⟨swap, swapInj, swapSurj, swapEdges⟩ := exists_transposition E model lastIn mIn
  have si := (realize_injection E ![swap, mSucc, mSucc] 0 1 2).mp swapInj
  have ss := (realize_surjection E ![swap, mSucc, mSucc] 0 1 2).mp swapSurj
  have sm := (realize_mapsTo E ![swap, mSucc, mSucc] 0 1 2).mp si.1
  obtain ⟨h, hMap, hEdges⟩ := exists_composition E model fi.1 si.1
  have hm := (realize_mapsTo E ![h, nSucc, mSucc] 0 1 2).mp hMap
  have hInj (x y z : M) (hx : E x nSucc) (hy : E y nSucc)
      (ex : EdgeSpec E h x z) (ey : EdgeSpec E h y z) : x = y := by
    obtain ⟨_, a, fa, sa⟩ := (hEdges x z).mp ex
    obtain ⟨_, b, fb, sb⟩ := (hEdges y z).mp ey
    have equal := si.2 a b z (fm.2 x a hx fa) (fm.2 y b hy fb) sa sb
    exact fi.2 x y a hx hy fa (equal.symm ▸ fb)
  have hSurj (y : M) (hy : E y mSucc) : ∃ x, E x nSucc ∧ EdgeSpec E h x y := by
    obtain ⟨z, hz, sz⟩ := ss.2 y hy
    obtain ⟨x, hx, fx⟩ := fs.2 z hz
    exact ⟨x, hx, (hEdges x y).mpr ⟨hx, z, fx, sz⟩⟩
  have lastToLast : EdgeSpec E h n m := (hEdges n m).mpr
    ⟨nIn, last, lastEdge, (swapEdges last m).mpr ⟨lastIn, .inl ⟨rfl, rfl⟩⟩⟩
  have sub (x : M) (hx : E x n) : E x nSucc := (succN x).mpr (.inl hx)
  obtain ⟨g, graph, edges⟩ := exists_graphRestriction E model hm.1 sub
  have maps : Realize E ![g, n, m] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![g, n, m] 0 1 2).mpr ⟨graph, ?_⟩
    intro x y hx edge
    have hy := hm.2 x y (sub x hx) ((edges x y).mp edge).2
    rcases (succM y).mp hy with old | eq
    · exact old
    · have xEq : x = n := hInj x n m (sub x hx) nIn (eq ▸ ((edges x y).mp edge).2) lastToLast
      exact (mem_irrefl E model n (xEq ▸ hx)).elim
  refine ⟨g, (realize_injection E ![g, n, m] 0 1 2).mpr ⟨maps, ?_⟩,
    (realize_surjection E ![g, n, m] 0 1 2).mpr ⟨maps, ?_⟩⟩
  · intro x y z hx hy ex ey
    exact hInj x y z (sub x hx) (sub y hy) ((edges x z).mp ex).2 ((edges y z).mp ey).2
  · intro y hy
    obtain ⟨x, hx, edge⟩ := hSurj y ((succM y).mpr (.inl hy))
    rcases (succN x).mp hx with old | eq
    · exact ⟨x, old, (edges x y).mpr ⟨old, edge⟩⟩
    · have hnEdge : EdgeSpec E h n y := eq ▸ edge
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![h, nSucc] 0 1).mp hm.1).2 n nIn
      have same := (unique y hnEdge).trans (unique m lastToLast).symm
      exact (mem_irrefl E model m (same ▸ hy)).elim

def finiteBijectionRigid : Formula 2 :=
  .all ((mem 2 0).imp (.all ((injection 3 1 2).imp
    ((surjection 3 1 2).imp (Formula.equal 1 2)))))

theorem realize_finiteBijectionRigid (w n : M) : Realize E ![w, n] finiteBijectionRigid ↔
    ∀ m, E m w → ∀ f, Realize E ![f, n, m] (injection 0 1 2) →
      Realize E ![f, n, m] (surjection 0 1 2) → n = m := by
  change (∀ m, E m w → ∀ f,
    Realize E (Fin.snoc (Fin.snoc ![w, n] m) f) (injection 3 1 2) →
    Realize E (Fin.snoc (Fin.snoc ![w, n] m) f) (surjection 3 1 2) → n = m) ↔ _
  apply forall_congr' fun m => imp_congr_right fun _ => forall_congr' fun f => ?_
  exact imp_congr (injection_normalize E _ 3 1 2)
    (imp_congr (surjection_normalize E _ 3 1 2) Iff.rfl)

attribute [irreducible] finiteBijectionRigid

set_option maxHeartbeats 300000 in
/-- Internal natural ordinals connected by an internal bijection are equal. -/
theorem omega_bijection_eq (model : Models E ZF) {w n m f : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w) (hm : E m w)
    (inj : Realize E ![f, n, m] (injection 0 1 2))
    (surj : Realize E ![f, n, m] (surjection 0 1 2)) : n = m := by
  have envEq (i : M) : (Fin.snoc (![w] : Fin 1 → M) i : Fin 2 → M) = ![w, i] := by
    funext j
    fin_cases j <;> rfl
  have base (z : M) (_ : E z w) (empty : EmptySpec E z) :
      Realize E (Fin.snoc ![w] z) finiteBijectionRigid := by
    rw [envEq]
    apply (realize_finiteBijectionRigid E w z).mpr
    intro target _ map _ onto
    have ontoInfo := (realize_surjection E ![map, z, target] 0 1 2).mp onto
    apply model_extensionality E model
    intro x
    constructor
    · intro hx
      exact (empty x hx).elim
    · intro hx
      obtain ⟨i, hi, _⟩ := ontoInfo.2 x hx
      exact (empty i hi).elim
  have step (before next : M) (_ : E before w) (_ : E next w) (successor : SuccessorSpec E next before)
      (ih : Realize E (Fin.snoc ![w] before) finiteBijectionRigid) :
      Realize E (Fin.snoc ![w] next) finiteBijectionRigid := by
    rw [envEq] at ih ⊢
    apply (realize_finiteBijectionRigid E w next).mpr
    intro target hTarget map injective onto
    rcases omega_zero_or_successor E model omegaSpec hTarget with empty | ⟨pred, predIn, succTarget⟩
    · have nextIn : E before next := (successor before).mpr (.inr rfl)
      have maps := (realize_mapsTo E ![map, next, target] 0 1 2).mp
        ((realize_injection E ![map, next, target] 0 1 2).mp injective).1
      obtain ⟨value, edge, _⟩ := ((realize_functionOn E ![map, next] 0 1).mp maps.1).2 before nextIn
      exact (empty value (maps.2 before value nextIn edge)).elim
    · obtain ⟨restricted, restrictedInj, restrictedSurj⟩ :=
        successor_bijection_restrict E model successor succTarget injective onto
      have predEq := (realize_finiteBijectionRigid E w before).mp ih pred predIn restricted restrictedInj restrictedSurj
      apply model_extensionality E model
      intro x
      exact (successor x).trans ((or_congr (by rw [predEq]) (by rw [predEq])).trans (succTarget x).symm)
  have claim := omega_induction E (n := 1) model omegaSpec finiteBijectionRigid ![w] base step
  have atN := claim n hn
  rw [envEq] at atN
  exact (realize_finiteBijectionRigid E w n).mp atN m hm f inj surj

/-- Reordered internal words have the same internal length. -/
theorem wordReordering_same_length (model : Models E ZF) {w alphabet left right n m f g : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (reordering : WordReordering E w alphabet left right)
    (leftPair : OrderedPairSpec E left n f) (rightPair : OrderedPairSpec E right m g) : n = m := by
  obtain ⟨n', m', f', g', p, hn, hm, leftPair', rightPair', _, _, inj, surj, _⟩ := reordering
  obtain ⟨eqN, _⟩ := orderedPair_injective E leftPair' leftPair
  obtain ⟨eqM, _⟩ := orderedPair_injective E rightPair' rightPair
  subst n'
  subst m'
  exact omega_bijection_eq E model omegaSpec hn hm inj surj

#print axioms wordReordering_same_length

#print axioms omega_bijection_eq

#print axioms successor_bijection_restrict

#print axioms exists_transposition

end OAI.PartitionConsistency.InternalFiniteTranspositions
