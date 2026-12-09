import FreeWordConjugacy
import WeightedRotations

/-!
# The distinguished conjugate of weight one

This module combines free-word cyclic reduction and conjugacy with the
integer-weight argument on page 2 of the Nielsen–Schreier preprint. The
characterization of the selected word depends only on the conjugacy class and
the integer weights on the signed generators.
-/

namespace ACZoo.NielsenSchreier.FreeWord

universe u

variable {Letter : Type u} (inv : Letter → Letter) (weight : Letter → Int)

private theorem weight_inverse (negates : ∀ a, weight (inv a) = -weight a) (word : List Letter) :
    ((inverseWord inv word).map weight).sum = -(word.map weight).sum := by
  induction word with
  | nil => rfl
  | cons a tail ih =>
    rw [show a :: tail = [a] ++ tail from rfl, inverseWord_append, inverseWord_singleton]
    simp only [List.map_append, List.sum_append, ih, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, negates, Int.add_zero]
    omega

theorem equivalent_preserves_weight (negates : ∀ a, weight (inv a) = -weight a)
    {word other : List Letter} (h : Equivalent inv word other) :
    (word.map weight).sum = (other.map weight).sum := by
  induction h with
  | refl => rfl
  | delete before a suffix =>
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, negates]
    omega
  | symm _ ih => exact ih.symm
  | trans _ _ ihLeft ihRight => exact ihLeft.trans ihRight

theorem conjugate_preserves_weight (negates : ∀ a, weight (inv a) = -weight a)
    {word other : List Letter} (h : Conjugate inv word other) :
    (word.map weight).sum = (other.map weight).sum := by
  obtain ⟨conjugator, h⟩ := h
  have equal := equivalent_preserves_weight inv weight negates h
  simp only [conjugateSpelling, List.map_append, List.sum_append, weight_inverse inv weight negates] at equal
  omega

/-- In a weight-one free-word conjugacy class, the cyclically reduced word of least
integer weight tuple exists and is unique. -/
theorem exists_unique_distinguished_conjugate [DecidableEq Letter]
    (involutive : ∀ a, inv (inv a) = a) (fixedFree : ∀ a, inv a ≠ a)
    (negates : ∀ a, weight (inv a) = -weight a) (word : List Letter) (one : (word.map weight).sum = 1) :
    ∃ least : List Letter,
      (CyclicallyReduced inv least ∧ Conjugate inv word least ∧
        ∀ w, CyclicallyReduced inv w → Conjugate inv word w → ¬ w.map weight < least.map weight) ∧
      ∀ other : List Letter,
        (CyclicallyReduced inv other ∧ Conjugate inv word other ∧
          ∀ w, CyclicallyReduced inv w → Conjugate inv word w → ¬ w.map weight < other.map weight) →
        other = least := by
  obtain ⟨cyclic, hCyclic, hConj⟩ := exists_cyclicallyReduced_conjugate inv involutive fixedFree word
  have hWeight := (conjugate_preserves_weight inv weight negates hConj).symm.trans one
  have nonempty : cyclic ≠ [] := by
    rintro rfl
    simp at hWeight
  let representative (w : List Letter) := CyclicallyReduced inv w ∧ Conjugate inv word w
  have rotations (w : List Letter) : representative w ↔ ∃ cut < cyclic.length, w = rotateAt cyclic cut := by
    refine Iff.trans ?_ (rotation_iff_cut nonempty)
    constructor
    · rintro ⟨hCyclicW, hConjW⟩
      have relate := conjugate_trans inv (conjugate_symm inv involutive hConj) hConjW
      exact (conjugate_iff_rotation inv involutive fixedFree nonempty hCyclic hCyclicW).mp relate
    · intro h
      exact ⟨cyclicallyReduced_rotation inv hCyclic h,
        conjugate_trans inv hConj (conjugate_of_rotation inv involutive h)⟩
  obtain ⟨least, ⟨⟨hLeastCyclic, hLeastConj⟩, hLeastMin⟩, unique⟩ :=
    exists_unique_leastRotation weight cyclic representative hWeight rotations
  exact ⟨least, ⟨hLeastCyclic, hLeastConj, fun w hC hK => hLeastMin w ⟨hC, hK⟩⟩,
    fun w ⟨hCyclicW, hConjW, hMinW⟩ => unique w ⟨⟨hCyclicW, hConjW⟩, fun v hv => hMinW v hv.1 hv.2⟩⟩

end ACZoo.NielsenSchreier.FreeWord
