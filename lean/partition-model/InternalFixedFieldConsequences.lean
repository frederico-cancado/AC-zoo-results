import InternalFixedFieldBasisEquivalence

/-!
# Consequences of the fixed-field basis equivalence

These statements retain the internal field, vector-space and basis encodings.
In particular, a witness to failure of Choice produces an internal vector-space
presentation for which the encoded basis predicate has no witness.
-/

namespace OAI.PartitionConsistency.InternalFixedFieldConsequences

open Formula SetLanguage InternalFields InternalFixedFieldBasis InternalLinearBasis
open InternalFunctionVectorSpace InternalAntichains InternalFixedFieldBasisEquivalence

variable {M : Type*} (E : M → M → Prop)

/-- A single internal field whose spaces all have bases implies internal Choice. -/
theorem AC_of_some_field_with_bases (model : Models E ZF)
    (witness : ∃ scalars square add mul zero one,
      FieldTable E scalars square add mul zero one ∧
        BasesForField E scalars square add mul zero one) : Realize E Fin.elim0 AC := by
  obtain ⟨scalars, square, add, mul, zero, one, field, bases⟩ := witness
  exact (realize_fixedFieldBasisIffAC E).mp
    (realize_fixedFieldBasisIffAC_of_ZF E model) scalars square add mul zero one field |>.mp bases

/-- If internal Choice fails, every internal field has an internally presented
vector space and compatible finite-combination setup with no encoded basis. -/
theorem exists_space_without_basis_of_not_AC (model : Models E ZF)
    (notChoice : ¬ Realize E Fin.elim0 AC)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one) :
    ∃ vectors square add zero product action alphabet foldProduct foldOp w,
      Realize E ![w] (omega 0) ∧
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero
        product action ∧
      CombinationSetup E scalars vectors add action alphabet foldProduct foldOp ∧
      ∀ basis, ¬ BasisSpec E w scalars vectors basis scalarZero zero alphabet foldOp := by
  classical
  have notBases : ¬ BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one := by
    intro bases
    exact notChoice (AC_of_some_field_with_bases E model
      ⟨scalars, scalarSquare, scalarAdd, scalarMul, scalarZero, one, field, bases⟩)
  unfold BasesForField at notBases
  push Not at notBases
  exact notBases


/-- The encoded statement that the basis property of some field implies Choice. -/
def someFieldBasesImpliesAC : Sentence :=
  (.ex (.ex (.ex (.ex (.ex (.ex
    ((fieldTable 0 1 2 3 4 5).conj (basesForField 0 1 2 3 4 5))))))) : Sentence).imp AC

/-- Semantic interpretation of the existential-field sentence in every ZF model. -/
theorem realize_someFieldBasesImpliesAC (model : Models E ZF) :
    Realize E Fin.elim0 someFieldBasesImpliesAC := by
  intro witness
  have meaning : ∃ scalars square add mul zero one,
      FieldTable E scalars square add mul zero one ∧
        BasesForField E scalars square add mul zero one := by
    simpa [someFieldBasesImpliesAC, Realize, realize_fieldTable, realize_basesForField,
      Fin.snoc, Fin.castLT, Fin.castPred] using witness
  exact AC_of_some_field_with_bases E model meaning

/-- A finite first-order derivation of the existential-field consequence from ZF. -/
theorem derives_someFieldBasesImpliesAC :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 someFieldBasesImpliesAC) := by
  classical
  let sentence := someFieldBasesImpliesAC
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_someFieldBasesImpliesAC member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalFixedFieldConsequences
