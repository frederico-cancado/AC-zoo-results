import InternalOrdinalOrder
import InternalSetOperations

/-!
# An internal ordinal bound for a set of internal ordinals

The union is transitive by the transitivity of its members, linearly ordered
by comparison of internal ordinals, and internally well-founded by Foundation.
-/

namespace OAI.PartitionConsistency.InternalOrdinalBounds

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
open InternalOrdinalOrder InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

theorem realize_transitiveSet {n : ℕ} (v : Fin n → M) (a : Fin n) :
    Realize E v (transitiveSet a) ↔ ∀ x y, E x (v a) → E y x → E y (v a) := by
  unfold transitiveSet
  rw [realize_rename]
  rfl

theorem realize_membershipLinear {n : ℕ} (v : Fin n → M) (a : Fin n) :
    Realize E v (membershipLinear a) ↔
      (∀ x, E x (v a) → ¬ E x x) ∧
      (∀ x y z, E x (v a) → E y (v a) → E z (v a) → E x y → E y z → E x z) ∧
      (∀ x y, E x (v a) → E y (v a) → x = y ∨ E x y ∨ E y x) := by
  simp only [membershipLinear, Realize, realize_rename, and_imp]
  rfl

theorem foundation_minimal (model : Models E ZF) {a : M} (has : ∃ x, E x a) :
    ∃ m, E m a ∧ ∀ w, E w a → ¬ E w m := by
  have φ := model foundation IsZFAxiom.foundation
  have one := φ a
  obtain ⟨m, hm, least⟩ := one ((realize_nonempty E (Fin.snoc Fin.elim0 a) 0).mpr has)
  exact ⟨m, hm, fun w hw hwm => least w hwm hw⟩

theorem ordinal_of_transitive_linear (model : Models E ZF) {x : M}
    (trans : Realize E ![x] (transitiveSet 0)) (linear : Realize E ![x] (membershipLinear 0)) :
    Realize E ![x] (ordinal 0) :=
  ⟨trans, linear, (realize_membershipWellFounded E ![x] 0).mpr fun _ _ has => foundation_minimal E model has⟩

theorem ordinal_of_mem (model : Models E ZF) {a x : M}
    (ordinalA : Realize E ![a] (ordinal 0)) (hx : E x a) :
    Realize E ![x] (ordinal 0) := by
  have linear := (realize_membershipLinear E ![a] 0).mp ordinalA.2.1
  have memA (y : M) (hy : E y x) := ordinal_transitive E ordinalA hx hy
  apply ordinal_of_transitive_linear E model
  · refine (realize_transitiveSet E ![x] 0).mpr fun y z hy hz => ?_
    exact linear.2.1 z y x (ordinal_transitive E ordinalA (memA y hy) hz) (memA y hy) hx hz hy
  · exact (realize_membershipLinear E ![x] 0).mpr
      ⟨fun y hy => linear.1 y (memA y hy),
        fun y z w hy hz hw => linear.2.1 y z w (memA y hy) (memA z hz) (memA w hw),
        fun y z hy hz => linear.2.2 y z (memA y hy) (memA z hz)⟩

/-- The union of a model set of ordinals is an ordinal containing every
element of every ordinal in the family. -/
theorem exists_ordinalBound (model : Models E ZF) {family : M}
    (allOrdinal : ∀ a, E a family → Realize E ![a] (ordinal 0)) :
    ∃ bound, Realize E ![bound] (ordinal 0) ∧
      (∀ x, E x bound ↔ ∃ a, E a family ∧ E x a) := by
  obtain ⟨u, hU⟩ := exists_union E model family
  have each (x : M) (hx : E x u) : Realize E ![x] (ordinal 0) := by
    obtain ⟨a, ha, hxa⟩ := (hU x).mp hx
    exact ordinal_of_mem E model (allOrdinal a ha) hxa
  refine ⟨u, ordinal_of_transitive_linear E model ?_ ?_, hU⟩
  · refine (realize_transitiveSet E ![u] 0).mpr fun x y hx hy => ?_
    obtain ⟨a, ha, hxa⟩ := (hU x).mp hx
    exact (hU y).mpr ⟨a, ha, ordinal_transitive E (allOrdinal a ha) hxa hy⟩
  · refine (realize_membershipLinear E ![u] 0).mpr ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, ha, hxa⟩ := (hU x).mp hx
      exact ((realize_membershipLinear E ![a] 0).mp (allOrdinal a ha).2.1).1 x hxa
    · intro x y z _ _ hz hxy hyz
      exact ordinal_transitive E (each z hz) hyz hxy
    · intro x y hx hy
      exact ordinal_trichotomy E model (each x hx) (each y hy)

end OAI.PartitionConsistency.InternalOrdinalBounds
