import InternalGreedyBasis
import InternalFullChoiceGraphs
import InternalFixedFieldChoiceComplete
import InternalLeastCodes

/-! The encoded fixed-field basis principle is equivalent to Choice. -/

namespace OAI.PartitionConsistency.InternalFixedFieldBasisEquivalence

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFields InternalFixedFieldBasis InternalLinearBasis InternalLeastCodes
open InternalFullChoiceGraphs InternalFixedFieldChoiceComplete InternalGreedyBasis

variable {M : Type*} (E : M → M → Prop)

/-- In every model of ZF, Choice gives a basis for every internally encoded
vector space over each internally encoded field. -/
theorem basesForField_of_AC (model : Models E ZF) (choice : Realize E Fin.elim0 AC)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one) :
    BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one := by
  intro vectors square add zero product action alphabet evalProduct eval w omegaSpec space setup
  have ordered := all_sets_wellorderable_of_AC E model choice vectors
  obtain ⟨bound, forward, boundOrd, injective, surjective⟩ :=
    exists_ordinalBijection_of_wellorderable E model ordered
  obtain ⟨enumeration, _, enumSurj, _⟩ := exists_inverse_bijection E model injective surjective
  exact basis_of_ordinal_surjection E model omegaSpec field space setup boundOrd enumSurj

/-- For each internal field, the encoded basis principle is equivalent to
the internal Axiom of Choice. -/
def fixedFieldBasisIffAC : Sentence :=
  .all (.all (.all (.all (.all (.all
    ((fieldTable 0 1 2 3 4 5).imp
      ((basesForField 0 1 2 3 4 5).iff (rename Fin.elim0 AC))))))))

theorem realize_fixedFieldBasisIffAC :
    Realize E Fin.elim0 fixedFieldBasisIffAC ↔
      ∀ scalars square add mul zero one,
        FieldTable E scalars square add mul zero one →
        (BasesForField E scalars square add mul zero one ↔ Realize E Fin.elim0 AC) := by
  have envEq (u : Fin 6 → M) : u ∘ Fin.elim0 = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  simp [fixedFieldBasisIffAC, Formula.iff, Realize, realize_fieldTable, realize_basesForField, envEq,
    Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

/-- The encoded equivalence holds in every model of the full first-order ZF
theory. -/
theorem realize_fixedFieldBasisIffAC_of_ZF (model : Models E ZF) :
    Realize E Fin.elim0 fixedFieldBasisIffAC := by
  apply (realize_fixedFieldBasisIffAC E).mpr
  intro scalars square add mul zero one field
  exact ⟨AC_of_fixedFieldBases E model field, fun choice => basesForField_of_AC E model choice field⟩

/-- First-order completeness yields a finite derivation of the encoded
fixed-field basis equivalence from ZF. -/
theorem derives_fixedFieldBasisIffAC :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 fixedFieldBasisIffAC) := by
  classical
  let sentence := fixedFieldBasisIffAC
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_fixedFieldBasisIffAC_of_ZF member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalFixedFieldBasisEquivalence
