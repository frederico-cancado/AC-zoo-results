import InternalSlices

/-!
# Comparison of internal ordinals

All well-foundedness here refers to subsets in the model. This is the
comparison needed to minimize internal ordinal witnesses.
-/

namespace OAI.PartitionConsistency.InternalOrdinalOrder

open Formula SetLanguage InternalGraphs InternalSlices

variable {M : Type*} (E : M → M → Prop)

theorem ordinal_transitive {a : M} (h : Realize E ![a] (ordinal 0)) {x y : M}
    (hy : E y a) (hxy : E x y) : E x a := by
  have trans : Realize E ![a] (transitiveSet 0) := h.1
  unfold transitiveSet at trans
  rw [realize_rename] at trans
  exact trans y x hy hxy

/-- The first ordinal element outside an internal set. -/
theorem exists_minimal_difference (model : Models E ZF) {a b : M}
    (ordA : Realize E ![a] (ordinal 0)) (witness : ∃ x, E x a ∧ ¬ E x b) :
    ∃ m, E m a ∧ ¬ E m b ∧ ∀ x, E x m → E x b := by
  classical
  let φ : Formula 2 := (Formula.mem 1 0).neg
  obtain ⟨d, diff⟩ := (SetLanguage.realize_separation E φ).mp
    (model _ (IsZFAxiom.separation φ)) ![b] a
  have spec (m : M) : E m d ↔ E m a ∧ ¬ E m b := diff m
  have wf := (realize_membershipWellFounded E ![a] 0).mp ordA.2.2
  obtain ⟨u, hu⟩ := witness
  obtain ⟨m, hm, least⟩ := wf d (fun x hx => ((spec x).mp hx).1) ⟨u, (spec u).mpr hu⟩
  have hm' := (spec m).mp hm
  refine ⟨m, hm'.1, hm'.2, fun x hx => ?_⟩
  by_contra outside
  exact least x ((spec x).mpr ⟨ordinal_transitive E ordA hm'.1 hx, outside⟩) hx

theorem ordinal_subset_total (model : Models E ZF) {a b : M}
    (ordA : Realize E ![a] (ordinal 0)) (ordB : Realize E ![b] (ordinal 0)) :
    (∀ x, E x a → E x b) ∨ (∀ x, E x b → E x a) := by
  classical
  by_contra bothFail
  have failA : ¬ ∀ x, E x a → E x b := fun h => bothFail (.inl h)
  have failB : ¬ ∀ x, E x b → E x a := fun h => bothFail (.inr h)
  push Not at failA failB
  obtain ⟨u, huA, huB, smallU⟩ := exists_minimal_difference E model ordA failA
  obtain ⟨v, hvB, hvA, smallV⟩ := exists_minimal_difference E model ordB failB
  have inclusion {a b u v : M} (ordA : Realize E ![a] (ordinal 0))
      (ordB : Realize E ![b] (ordinal 0)) (huA : E u a) (hvB : E v b) (hvA : ¬ E v a)
      (smallU : ∀ x, E x u → E x b) : ∀ x, E x u → E x v := by
    intro x hx
    have hxA := ordinal_transitive E ordA huA hx
    rcases ordinal_comparable E ![b] 0 ordB (smallU x hx) hvB with eq | lt | gt
    · exact (hvA (eq ▸ hxA)).elim
    · exact lt
    · exact (hvA (ordinal_transitive E ordA hxA gt)).elim
  have uv : u = v := model_extensionality E model fun x =>
    ⟨inclusion ordA ordB huA hvB hvA smallU x, inclusion ordB ordA hvB huA huB smallV x⟩
  exact huB (uv.symm ▸ hvB)

theorem ordinal_eq_or_mem_of_subset (model : Models E ZF) {a b : M}
    (ordA : Realize E ![a] (ordinal 0)) (ordB : Realize E ![b] (ordinal 0))
    (sub : ∀ x, E x a → E x b) : a = b ∨ E a b := by
  classical
  by_cases contains : ∀ x, E x b → E x a
  · exact .inl (model_extensionality E model fun x => ⟨sub x, contains x⟩)
  · push Not at contains
    obtain ⟨m, hmB, hmA, least⟩ := exists_minimal_difference E model ordB contains
    have same : a = m := model_extensionality E model fun x => by
      refine ⟨fun hx => ?_, least x⟩
      rcases ordinal_comparable E ![b] 0 ordB (sub x hx) hmB with eq | lt | gt
      · exact (hmA (eq ▸ hx)).elim
      · exact lt
      · exact (hmA (ordinal_transitive E ordA hx gt)).elim
    exact .inr (same.symm ▸ hmB)

theorem ordinal_trichotomy (model : Models E ZF) {a b : M}
    (ordA : Realize E ![a] (ordinal 0)) (ordB : Realize E ![b] (ordinal 0)) :
    a = b ∨ E a b ∨ E b a := by
  rcases ordinal_subset_total E model ordA ordB with left | right
  · exact (ordinal_eq_or_mem_of_subset E model ordA ordB left).elim .inl (fun h => .inr (.inl h))
  · exact (ordinal_eq_or_mem_of_subset E model ordB ordA right).elim
      (fun eq => .inl eq.symm) (fun h => .inr (.inr h))

/-- A definable class of internal ordinals with any witness has a unique least
member. Only Separation below one witness and the model's ordinal order enter
the proof. -/
theorem existsUnique_leastOrdinal {n : ℕ} (model : Models E ZF)
    (p : Formula (n + 1)) (v : Fin n → M)
    (witness : ∃ a, Realize E ![a] (ordinal 0) ∧ Realize E (Fin.snoc v a) p) :
    ∃! a, Realize E ![a] (ordinal 0) ∧ Realize E (Fin.snoc v a) p ∧
      ∀ b, Realize E ![b] (ordinal 0) → Realize E (Fin.snoc v b) p → ¬ E b a := by
  classical
  obtain ⟨a, ordA, ha⟩ := witness
  let φ : Formula (n + 1) := (ordinal (Fin.last n)).conj p
  obtain ⟨D, hD⟩ := (SetLanguage.realize_separation E φ).mp
    (model _ (IsZFAxiom.separation φ)) v a
  have ord (x : M) : Realize E (Fin.snoc v x) (ordinal (Fin.last n)) ↔
      Realize E ![x] (ordinal 0) := by
    have env : Fin.snoc v x ∘ ![Fin.last n] = ![x] ∘ ![0] := by
      funext j
      fin_cases j
      change (Fin.snoc v x : Fin (n + 1) → M) (Fin.last n) = x
      simp only [Fin.snoc_last]
    simp only [ordinal, transitiveSet, membershipLinear, membershipWellFounded, Realize,
      realize_rename, env]
  have spec (x : M) : E x D ↔ E x a ∧ Realize E ![x] (ordinal 0) ∧ Realize E (Fin.snoc v x) p :=
    (hD x).trans (and_congr_right fun _ => and_congr_left fun _ => ord x)
  have least : ∃ m, Realize E ![m] (ordinal 0) ∧ Realize E (Fin.snoc v m) p ∧
      ∀ b, Realize E ![b] (ordinal 0) → Realize E (Fin.snoc v b) p → ¬ E b m := by
    by_cases has : ∃ x, E x D
    · obtain ⟨m, hm, minimal⟩ := (realize_membershipWellFounded E ![a] 0).mp ordA.2.2 D
        (fun x hx => ((spec x).mp hx).1) has
      obtain ⟨hmA, hmOrd, hmP⟩ := (spec m).mp hm
      refine ⟨m, hmOrd, hmP, fun b hb hp before => ?_⟩
      exact minimal b ((spec b).mpr ⟨ordinal_transitive E ordA hmA before, hb, hp⟩) before
    · exact ⟨a, ordA, ha, fun b hb hp before => has ⟨b, (spec b).mpr ⟨before, hb, hp⟩⟩⟩
  obtain ⟨m, hm, hP, minimal⟩ := least
  refine ⟨m, ⟨hm, hP, minimal⟩, fun b hb => ?_⟩
  rcases ordinal_trichotomy E model hb.1 hm with eq | lt | gt
  · exact eq
  · exact (minimal b hb.1 hb.2.1 lt).elim
  · exact (hb.2.2 m hm hP gt).elim

end OAI.PartitionConsistency.InternalOrdinalOrder
