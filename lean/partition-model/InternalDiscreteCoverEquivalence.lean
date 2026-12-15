import InternalDiscreteCover
import InternalBoundedSelectionEquivalence

/-! First-order encoding of the point-bounded discrete-cover equivalence. -/

namespace OAI.PartitionConsistency.InternalDiscreteCoverEquivalence

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalOrdinalCoverSelections InternalBoundedSelectionEquivalence InternalDiscreteCover

set_option maxHeartbeats 200000

variable {M : Type*} (E : M → M → Prop)

def coverSubsets {n : ℕ} (space family : Fin n) : Formula n :=
  rename ![space, family]
    (.all ((Formula.mem 2 1).imp (subset 2 0)) : Formula 2)

theorem realize_coverSubsets {n : ℕ} (v : Fin n → M) (space family : Fin n) :
    Realize E v (coverSubsets space family) ↔
      ∀ u, E u (v family) → ∀ x, E x u → E x (v space) := by
  simp [coverSubsets, Realize, realize_subset, Function.comp_def, Fin.snoc, Fin.castLT]

def coversSpace {n : ℕ} (space family : Fin n) : Formula n :=
  rename ![space, family]
    (.all ((Formula.mem 2 0).imp (.ex ((Formula.mem 3 1).conj
      (Formula.mem 2 3)))) : Formula 2)

theorem realize_coversSpace {n : ℕ} (v : Fin n → M) (space family : Fin n) :
    Realize E v (coversSpace space family) ↔
      ∀ x, E x (v space) → ∃ u, E u (v family) ∧ E x u := by
  simp [coversSpace, Realize, Fin.snoc, Fin.castLT]

def subfamilies {n : ℕ} (family eta parts : Fin n) : Formula n :=
  rename ![family, eta, parts] (.all (.all
    (((Formula.mem 3 1).conj (edge 2 3 4)).imp (subset 4 0))) : Formula 3)

theorem realize_subfamilies {n : ℕ} (v : Fin n → M) (family eta parts : Fin n) :
    Realize E v (subfamilies family eta parts) ↔
      ∀ i layer u, E i (v eta) → EdgeSpec E (v parts) i layer →
        E u layer → E u (v family) := by
  simp only [subfamilies, Realize, realize_rename, realize_edge, realize_subset,
    Function.comp_apply, Fin.snoc, Fin.castLT, and_imp]
  exact ⟨fun h i layer u hi edge hu => h i layer hi edge u hu,
    fun h i layer hi edge u hu => h i layer u hi edge hu⟩

def incidenceSet {n : ℕ} (layer point incident : Fin n) : Formula n :=
  rename ![layer, point, incident] (.all ((Formula.mem 3 2).iff
    ((Formula.mem 3 0).conj (Formula.mem 1 3))) : Formula 3)

theorem realize_incidenceSet {n : ℕ} (v : Fin n → M) (layer point incident : Fin n) :
    Realize E v (incidenceSet layer point incident) ↔
      ∀ u, E u (v incident) ↔ E u (v layer) ∧ E (v point) u := by
  simp [incidenceSet, Realize, iff_def, Fin.snoc, Fin.castLT]

def pointBounded {n : ℕ} (bound space eta parts : Fin n) : Formula n :=
  rename ![bound, space, eta, parts] (.all (.all (.all
    (((Formula.mem 4 2).conj ((edge 3 4 5).conj (Formula.mem 6 1))).imp
      (.ex ((incidenceSet 5 6 7).conj (.ex (injection 8 7 0))))))) : Formula 4)

theorem realize_pointBounded {n : ℕ} (v : Fin n → M) (bound space eta parts : Fin n) :
    Realize E v (pointBounded bound space eta parts) ↔
      ∀ i layer x, E i (v eta) → EdgeSpec E (v parts) i layer → E x (v space) →
        ∃ incident, (∀ u, E u incident ↔ E u layer ∧ E x u) ∧
          ∃ f, Realize E ![f, incident, v bound] (injection 0 1 2) := by
  simp [pointBounded, Realize, realize_edge, realize_incidenceSet, realize_injection,
    Function.comp_def, Fin.snoc, Fin.castLT, and_imp]

def coverResultFormula {n : ℕ} (bound family space : Fin n) : Formula n :=
  rename ![bound, family, space] (.ex (.ex
    ((ordinal 3).conj ((functionOn 4 3).conj ((coversSet 1 3 4).conj
      ((subfamilies 1 3 4).conj (pointBounded 0 2 3 4)))))) : Formula 3)

private theorem realize_ordinal_at {n : ℕ} (v : Fin n → M) (a : Fin n) :
    Realize E v (ordinal a) ↔ Realize E ![v a] (ordinal 0) := by
  have env : v ∘ ![a] = ![v a] ∘ ![0] := by
    funext i
    fin_cases i
    rfl
  simp only [ordinal, transitiveSet, membershipLinear, membershipWellFounded, Realize,
    realize_rename, env]

theorem realize_coverResultFormula {n : ℕ} (v : Fin n → M) (bound family space : Fin n) :
    Realize E v (coverResultFormula bound family space) ↔
      CoverResult E (v bound) (v family) (v space) := by
  simp [coverResultFormula, CoverResult, Realize, realize_ordinal_at, realize_functionOn,
    realize_coversSet, realize_subfamilies, realize_pointBounded,
    Function.comp_def, Fin.snoc, Fin.castLT]

def discreteCoverFormula {n : ℕ} (bound : Fin n) : Formula n :=
  rename ![bound] (.all (.all
    (((coverSubsets 1 2).conj (coversSpace 1 2)).imp
      (coverResultFormula 0 2 1))) : Formula 1)

theorem realize_discreteCoverFormula {n : ℕ} (v : Fin n → M) (bound : Fin n) :
    Realize E v (discreteCoverFormula bound) ↔ DiscreteCoverDecomposition E (v bound) := by
  simp [discreteCoverFormula, DiscreteCoverDecomposition, Realize,
    realize_coverSubsets, realize_coversSpace, realize_coverResultFormula,
    Function.comp_def, Fin.snoc, Fin.castLT, and_imp]

def discreteCoverIffMultipleSelection : Sentence :=
  .all ((discreteCoverFormula 0).iff (multipleSelection 0))

theorem realize_discreteCoverIffMultipleSelection (model : Models E ZF) :
    Realize E Fin.elim0 discreteCoverIffMultipleSelection := by
  intro bound
  have equivalence := discreteCover_iff_boundedMultipleSelection E model (bound := bound)
  have hc := realize_discreteCoverFormula E (Fin.snoc Fin.elim0 bound) 0
  have hm := realize_multipleSelection E (Fin.snoc Fin.elim0 bound) 0
  change (Realize E (Fin.snoc Fin.elim0 bound) (discreteCoverFormula 0) →
    Realize E (Fin.snoc Fin.elim0 bound) (multipleSelection 0)) ∧
    (Realize E (Fin.snoc Fin.elim0 bound) (multipleSelection 0) →
    Realize E (Fin.snoc Fin.elim0 bound) (discreteCoverFormula 0))
  exact ⟨fun h => hm.mpr (equivalence.mp (hc.mp h)),
    fun h => hc.mpr (equivalence.mpr (hm.mp h))⟩

/-- ZF derives the encoded discrete-open-cover and bounded multiple-selection
equivalence, with arbitrary individual injection bounds. -/
theorem derives_discreteCoverIffMultipleSelection :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 discreteCoverIffMultipleSelection) := by
  classical
  let sentence := discreteCoverIffMultipleSelection
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_discreteCoverIffMultipleSelection member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

def unionSet {n : ℕ} (family union : Fin n) : Formula n :=
  rename ![family, union] (.all ((Formula.mem 2 1).iff
    (.ex ((Formula.mem 3 0).conj (Formula.mem 2 3)))) : Formula 2)

theorem realize_unionSet {n : ℕ} (v : Fin n → M) (family union : Fin n) :
    Realize E v (unionSet family union) ↔
      ∀ x, E x (v union) ↔ ∃ u, E u (v family) ∧ E x u := by
  simp [unionSet, Realize, iff_def, Fin.snoc, Fin.castLT]

def intersectionSet {n : ℕ} (left right inter : Fin n) : Formula n :=
  rename ![left, right, inter] (.all ((Formula.mem 3 2).iff
    ((Formula.mem 3 0).conj (Formula.mem 3 1))) : Formula 3)

theorem realize_intersectionSet {n : ℕ} (v : Fin n → M) (left right inter : Fin n) :
    Realize E v (intersectionSet left right inter) ↔
      ∀ x, E x (v inter) ↔ E x (v left) ∧ E x (v right) := by
  simp [intersectionSet, Realize, iff_def, Fin.snoc, Fin.castLT]

def topologyFormula {n : ℕ} (space opens : Fin n) : Formula n :=
  let hasEmpty : Formula 2 := .ex ((empty 2).conj (Formula.mem 2 1))
  let unionClosed : Formula 2 := .all ((subset 2 1).imp
    (.ex ((unionSet 2 3).conj (Formula.mem 3 1))))
  let interClosed : Formula 2 := .all (.all
    (((Formula.mem 2 1).conj (Formula.mem 3 1)).imp
      (.ex ((intersectionSet 2 3 4).conj (Formula.mem 4 1)))))
  rename ![space, opens]
    ((coverSubsets 0 1).conj ((Formula.mem 0 1).conj
      (hasEmpty.conj (unionClosed.conj interClosed))) : Formula 2)

theorem realize_topologyFormula {n : ℕ} (v : Fin n → M) (space opens : Fin n) :
    Realize E v (topologyFormula space opens) ↔ Topology E (v space) (v opens) := by
  simp [topologyFormula, Topology, Realize, realize_coverSubsets, realize_empty, EmptySpec,
    realize_subset, realize_unionSet, realize_intersectionSet,
    Function.comp_def, Fin.snoc, Fin.castLT, and_imp]

def topologicalCoverFormula {n : ℕ} (bound : Fin n) : Formula n :=
  rename ![bound] (.all (.all (.all
    (((topologyFormula 1 2).conj ((subset 3 2).conj (coversSpace 1 3))).imp
      (coverResultFormula 0 3 1)))) : Formula 1)

theorem realize_topologicalCoverFormula {n : ℕ} (v : Fin n → M) (bound : Fin n) :
    Realize E v (topologicalCoverFormula bound) ↔ TopologicalCoverDecomposition E (v bound) := by
  simp [topologicalCoverFormula, TopologicalCoverDecomposition, Realize, realize_topologyFormula,
    realize_subset, realize_coversSpace, realize_coverResultFormula,
    Function.comp_def, Fin.snoc, Fin.castLT, and_imp]

def topologicalCoverIffMultipleSelection : Sentence :=
  .all ((topologicalCoverFormula 0).iff (multipleSelection 0))

theorem realize_topologicalCoverIffMultipleSelection (model : Models E ZF) :
    Realize E Fin.elim0 topologicalCoverIffMultipleSelection := by
  intro bound
  have equivalence := topologicalCover_iff_boundedMultipleSelection E model (bound := bound)
  have hc := realize_topologicalCoverFormula E (Fin.snoc Fin.elim0 bound) 0
  have hm := realize_multipleSelection E (Fin.snoc Fin.elim0 bound) 0
  change (Realize E (Fin.snoc Fin.elim0 bound) (topologicalCoverFormula 0) →
    Realize E (Fin.snoc Fin.elim0 bound) (multipleSelection 0)) ∧
    (Realize E (Fin.snoc Fin.elim0 bound) (multipleSelection 0) →
    Realize E (Fin.snoc Fin.elim0 bound) (topologicalCoverFormula 0))
  exact ⟨fun h => hm.mpr (equivalence.mp (hc.mp h)),
    fun h => hc.mpr (equivalence.mpr (hm.mp h))⟩

/-- The full topological open-cover equivalence has a finite derivation from
the encoded first-order theory ZF. -/
theorem derives_topologicalCoverIffMultipleSelection :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 topologicalCoverIffMultipleSelection) := by
  classical
  let sentence := topologicalCoverIffMultipleSelection
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_topologicalCoverIffMultipleSelection member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalDiscreteCoverEquivalence
