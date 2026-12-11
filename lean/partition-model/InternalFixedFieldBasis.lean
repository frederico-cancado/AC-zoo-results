import InternalLinearBasis

/-!
# First-order fixed-field basis hypothesis

The sentence below is a precise target for the preliminary fixed-field
preprint. It is defined here, not asserted as a theorem.
-/

namespace OAI.PartitionConsistency.InternalFixedFieldBasis

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionVectorSpace InternalAlgebraFormulas InternalFields InternalLinearBasis

variable {M : Type*} (E : M → M → Prop)

def BasesForField (scalars _scalarSquare add mul zero one : M) : Prop :=
  ∀ vectors square addOp z product action alphabet foldProduct foldOp w,
    Realize E ![w] (omega 0) →
    VectorSpaceTable E scalars add mul zero one vectors square addOp z product action →
    CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp →
    ∃ basis, BasisSpec E w scalars vectors basis zero z alphabet foldOp

def basesForField {n : ℕ} (scalars scalarSquare add mul zero one : Fin n) : Formula n :=
  let body : Formula 16 := (omega 15).imp
    ((vectorSpaceTable 0 2 3 4 5 6 7 8 9 10 11).imp
      ((combinationSetup 0 6 8 11 12 13 14).imp (.ex (linearBasis 15 0 6 16 4 9 12 14))))
  let quantified : Formula 6 := .all (.all (.all (.all (.all (.all (.all (.all (.all (.all body)))))))))
  rename ![scalars, scalarSquare, add, mul, zero, one] quantified

theorem realize_basesForField {n : ℕ} (v : Fin n → M) (scalars scalarSquare add mul zero one : Fin n) :
    Realize E v (basesForField scalars scalarSquare add mul zero one) ↔
      BasesForField E (v scalars) (v scalarSquare) (v add) (v mul) (v zero) (v one) := by
  simp [basesForField, BasesForField, Realize, realize_omega, realize_vectorSpaceTable,
    realize_combinationSetup, realize_linearBasis, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

/-- The fixed-field basis hypothesis applies to the internally constructed
finitely supported function space on any set of coordinates. -/
theorem basis_for_finiteFunctions (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (bases : BasesForField E scalars scalarSquare add mul zero one) :
    ∃ vectors square addOp z product action alphabet foldProduct foldOp w basis,
      VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ InternalFunctionSpaces.SupportSpec E domain zero f support) ∧
      Realize E ![w] (omega 0) ∧
      CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp ∧
      BasisSpec E w scalars vectors basis zero z alphabet foldOp := by
  obtain ⟨vectors, square, addOp, z, product, action, space, finite⟩ :=
    InternalFunctionVectorSpace.exists_finiteSupportVectorSpace E model (domain := domain) field.scalarLaws
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨alphabet, foldProduct, foldOp, setup⟩ :=
    exists_combinationSetup E model space.productCart space.actionMap addCart space.additiveGroup.2.2.1
  obtain ⟨w, wInd, wLeast⟩ := exists_omega E model
  have omegaW : Realize E ![w] (omega 0) := (realize_omega E ![w] 0).mpr ⟨wInd, wLeast⟩
  obtain ⟨basis, hb⟩ := bases vectors square addOp z product action alphabet foldProduct foldOp w omegaW space setup
  exact ⟨vectors, square, addOp, z, product, action, alphabet, foldProduct, foldOp, w, basis,
    space, finite, omegaW, setup, hb⟩

/-- The exact first-order target corresponding to the fixed-field implication.
This declaration introduces the statement and does not prove it. -/
def fixedFieldBasisImpliesAC : Sentence :=
  .all (.all (.all (.all (.all (.all
    ((fieldTable 0 1 2 3 4 5).imp
      ((basesForField 0 1 2 3 4 5).imp (rename Fin.elim0 AC))))))))

theorem realize_fixedFieldBasisImpliesAC :
    Realize E Fin.elim0 fixedFieldBasisImpliesAC ↔
      ∀ scalars square add mul zero one,
        FieldTable E scalars square add mul zero one →
        BasesForField E scalars square add mul zero one → Realize E Fin.elim0 AC := by
  have envEq (u : Fin 6 → M) : u ∘ Fin.elim0 = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  simp [fixedFieldBasisImpliesAC, Realize, realize_fieldTable, realize_basesForField, envEq,
    Fin.snoc, Fin.castLT, Fin.castPred]

end OAI.PartitionConsistency.InternalFixedFieldBasis
