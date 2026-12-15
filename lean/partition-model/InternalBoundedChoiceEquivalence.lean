import InternalBoundedOrdinalChoice
import InternalBoundedSelectionEquivalence

/-! First-order form of bounded multiple selection plus bounded ordinal choice. -/

namespace OAI.PartitionConsistency.InternalBoundedChoiceEquivalence

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalOrdinalChoice
open InternalOrdinalCoverSelections InternalBoundedOrdinalChoice InternalBoundedSelectionEquivalence

variable {M : Type*} (E : M → M → Prop)

private theorem realize_ordinal_at {n : ℕ} (v : Fin n → M) (a : Fin n) :
    Realize E v (ordinal a) ↔ Realize E ![v a] (ordinal 0) := by
  have env : v ∘ ![a] = ![v a] ∘ ![0] := by
    funext i
    fin_cases i
    rfl
  simp only [ordinal, transitiveSet, membershipLinear, membershipWellFounded, Realize, realize_rename, env]

/-- Ordinal-indexed choice for families whose members individually inject into
one specified bound. -/
def boundedOrdinalChoiceFormula {n : ℕ} (bound : Fin n) : Formula n :=
  rename ![bound] (.all ((ordinal 1).imp (.all
    (((nonemptyFamily 2 1).conj (boundedPieces 0 1 2)).imp
      (.ex (choiceForFamily 3 1 2))))) : Formula 1)

theorem realize_boundedOrdinalChoiceFormula {n : ℕ} (v : Fin n → M) (bound : Fin n) :
    Realize E v (boundedOrdinalChoiceFormula bound) ↔ BoundedOrdinalChoice E (v bound) := by
  simp [boundedOrdinalChoiceFormula, BoundedOrdinalChoice, Realize, realize_ordinal_at,
    realize_nonemptyFamily, realize_boundedPieces, realize_choiceForFamily,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT, and_imp]

/-- For each nonempty ordinal bound, the two bounded principles together are
exactly Choice. -/
def boundedPrinciplesIffAC : Sentence :=
  .all (((ordinal 0).conj (nonempty 0)).imp
    (((multipleSelection 0).conj (boundedOrdinalChoiceFormula 0)).iff (rename Fin.elim0 AC)))

/-- The encoded equivalence holds in every model of ZF. -/
theorem realize_boundedPrinciplesIffAC (model : Models E ZF) :
    Realize E Fin.elim0 boundedPrinciplesIffAC := by
  intro bound conditions
  have ord : Realize E ![bound] (ordinal 0) :=
    (realize_ordinal_at E (Fin.snoc Fin.elim0 bound) 0).mp conditions.1
  have nonempty : ∃ x, E x bound := (realize_nonempty E (Fin.snoc Fin.elim0 bound) 0).mp conditions.2
  have equivalence := boundedPrinciples_iff_AC E model ord nonempty
  have hm := realize_multipleSelection E (Fin.snoc Fin.elim0 bound) 0
  have ho := realize_boundedOrdinalChoiceFormula E (Fin.snoc Fin.elim0 bound) 0
  have env : Fin.snoc (Fin.elim0 : Fin 0 → M) bound ∘ Fin.elim0 = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  change ((Realize E (Fin.snoc Fin.elim0 bound) (multipleSelection 0) ∧
    Realize E (Fin.snoc Fin.elim0 bound) (boundedOrdinalChoiceFormula 0)) →
      Realize E (Fin.snoc Fin.elim0 bound) (rename Fin.elim0 AC)) ∧
    (Realize E (Fin.snoc Fin.elim0 bound) (rename Fin.elim0 AC) →
      (Realize E (Fin.snoc Fin.elim0 bound) (multipleSelection 0) ∧
        Realize E (Fin.snoc Fin.elim0 bound) (boundedOrdinalChoiceFormula 0)))
  rw [realize_rename, env]
  exact ⟨fun h => equivalence.mp ⟨hm.mp h.1, ho.mp h.2⟩,
    fun h => ⟨hm.mpr (equivalence.mpr h).1, ho.mpr (equivalence.mpr h).2⟩⟩

/-- First-order completeness yields a finite ZF derivation of the encoded
bounded-principles/Choice equivalence. -/
theorem derives_boundedPrinciplesIffAC :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 boundedPrinciplesIffAC) := by
  classical
  let sentence := boundedPrinciplesIffAC
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_boundedPrinciplesIffAC member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalBoundedChoiceEquivalence
