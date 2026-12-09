import Init

/-!
# The fiber selector in the fixed-field bases preprint

Section 3 of Frederico Cançado, *Bases over one fixed field and the axiom of
choice* (2026-12-07), defines a section by taking the least member of a finite
support in each fiber. This module checks that last step as a total functional
relation. The input packages the finite-support facts to be proved from the
linear retraction. The result uses decidable order and fiber equality and
does not invoke Lean's choice axiom.
-/

namespace ACZoo.FixedFieldRetractionSection

universe u v

variable {Domain : Type u} {Target : Type v}

/-- A finite support attached to a representative that depends only on its fiber. -/
structure FiberSupports (map : Domain → Target) where
  support : Domain → List Domain
  constant : ∀ {x y}, map x = map y → support x = support y
  meets : ∀ x, ∃ y, y ∈ support x ∧ map y = map x

variable {map : Domain → Target} (data : FiberSupports map) (lt : Domain → Domain → Prop)

/-- The point selected by this graph is least in the support inside its own fiber. -/
def Selects (target : Target) (y : Domain) : Prop :=
  map y = target ∧
    ∀ x, map x = target →
      y ∈ data.support x ∧ ∀ z, z ∈ data.support x → map z = target → ¬ lt z y

private theorem exists_least_list_member [DecidableRel lt]
    (irrefl : ∀ x, ¬ lt x x)
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (xs : List Domain) (nonempty : ∃ y, y ∈ xs) :
    ∃ y, y ∈ xs ∧ ∀ z, z ∈ xs → ¬ lt z y := by
  induction xs with
  | nil => obtain ⟨y, hy⟩ := nonempty; exact (List.not_mem_nil hy).elim
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨x, List.mem_cons_self, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact irrefl z
      · exact (List.not_mem_nil h).elim
    | cons first tail =>
      obtain ⟨y, hy, hLeast⟩ := ih ⟨first, List.mem_cons_self⟩
      by_cases hxy : lt x y
      · refine ⟨x, List.mem_cons_self, ?_⟩
        intro z hz hzx
        rcases List.mem_cons.mp hz with rfl | h
        · exact irrefl z hzx
        · exact hLeast z h (trans hzx hxy)
      · refine ⟨y, List.mem_cons_of_mem x hy, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | h
        · exact hxy
        · exact hLeast z h

theorem selects_total [DecidableEq Target] [DecidableRel lt]
    (irrefl : ∀ x, ¬ lt x x)
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (surjective : ∀ target, ∃ x, map x = target) (target : Target) :
    ∃ y, Selects data lt target y := by
  obtain ⟨x, hx⟩ := surjective target
  let fiberSupport := (data.support x).filter fun z => decide (map z = target)
  have memFiber (z : Domain) : z ∈ fiberSupport ↔ z ∈ data.support x ∧ map z = target := by
    exact ⟨fun h => let ⟨hz, hp⟩ := List.mem_filter.mp h; ⟨hz, of_decide_eq_true hp⟩,
      fun ⟨hz, hp⟩ => List.mem_filter.mpr ⟨hz, decide_eq_true hp⟩⟩
  obtain ⟨z, hz, hzImage⟩ := data.meets x
  obtain ⟨y, hy, hLeast⟩ := exists_least_list_member lt irrefl trans fiberSupport
    ⟨z, (memFiber z).mpr ⟨hz, hzImage.trans hx⟩⟩
  obtain ⟨hySupport, hyImage⟩ := (memFiber y).mp hy
  refine ⟨y, hyImage, ?_⟩
  intro x' hx'
  have hEq := data.constant (hx'.trans hx.symm)
  rw [hEq]
  exact ⟨hySupport, fun z hz hzi => hLeast z ((memFiber z).mpr ⟨hz, hzi⟩)⟩

theorem selects_unique (total : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    {target : Target} {y z : Domain} (hy : Selects data lt target y)
    (hz : Selects data lt target z) : y = z := by
  obtain ⟨hyIn, hyLeast⟩ := hy.2 y hy.1
  obtain ⟨hzIn, hzLeast⟩ := hz.2 y hy.1
  rcases total y z with h | h | h
  · exact (hzLeast y hyIn hy.1 h).elim
  · exact h
  · exact (hyLeast z hzIn hz.1 h).elim

/-- The canonical graph of a right inverse of `map`. -/
theorem section_graph [DecidableEq Target] [DecidableRel lt]
    (irrefl : ∀ x, ¬ lt x x)
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (total : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (surjective : ∀ target, ∃ x, map x = target) :
    ∀ target, ∃ y, Selects data lt target y ∧ map y = target ∧
      ∀ z, Selects data lt target z → z = y := by
  intro target
  obtain ⟨y, hy⟩ := selects_total data lt irrefl trans surjective target
  exact ⟨y, hy, hy.1, fun z hz => selects_unique data lt total hz hy⟩

end ACZoo.FixedFieldRetractionSection
