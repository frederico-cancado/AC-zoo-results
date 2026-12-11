import InternalVectorSpaceExistence

/-!
# Internal fields and finitely supported vector spaces

The predicate includes an additive abelian group, a commutative associative
multiplication with identity, both distributive laws, distinct zero and one,
and multiplicative inverses for all nonzero scalars.
-/

namespace OAI.PartitionConsistency.InternalFields

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalFunctionVectorSpace InternalAlgebraFormulas InternalVectorSpaceExistence
open InternalWordFold

variable {M : Type*} (E : M → M → Prop)

structure FieldTable (scalars square add mul zero one : M) : Prop where
  scalarLaws : ScalarLaws E scalars square add mul zero one
  distinct : zero ≠ one
  mulComm : ∀ a b l r, E a scalars → E b scalars →
    StepValue E mul a b l → StepValue E mul b a r → l = r
  inverse : ∀ a, E a scalars → a ≠ zero → ∃ b, E b scalars ∧ StepValue E mul a b one

def nonzeroInverse {n : ℕ} (scalars mul zero one : Fin n) : Formula n :=
  rename ![scalars, mul, zero, one] (.all ((Formula.mem 4 0).imp
    (((Formula.equal 4 2).neg).imp (.ex ((Formula.mem 5 0).conj (stepValue 1 4 5 3))))) : Formula 4)

theorem realize_nonzeroInverse {n : ℕ} (v : Fin n → M) (scalars mul zero one : Fin n) :
    Realize E v (nonzeroInverse scalars mul zero one) ↔
      ∀ a, E a (v scalars) → a ≠ v zero → ∃ b, E b (v scalars) ∧ StepValue E (v mul) a b (v one) := by
  simp [nonzeroInverse, Realize, realize_stepValue, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

def fieldTable {n : ℕ} (scalars square add mul zero one : Fin n) : Formula n :=
  (scalarLaws scalars square add mul zero one).conj (((Formula.equal zero one).neg).conj
    ((operationComm scalars mul).conj (nonzeroInverse scalars mul zero one)))

theorem realize_fieldTable {n : ℕ} (v : Fin n → M) (scalars square add mul zero one : Fin n) :
    Realize E v (fieldTable scalars square add mul zero one) ↔
      FieldTable E (v scalars) (v square) (v add) (v mul) (v zero) (v one) := by
  change (Realize E v (scalarLaws scalars square add mul zero one) ∧ v zero ≠ v one ∧
    Realize E v (operationComm scalars mul) ∧ Realize E v (nonzeroInverse scalars mul zero one)) ↔ _
  constructor
  · rintro ⟨laws, distinct, comm, inv⟩
    exact ⟨(realize_scalarLaws E v scalars square add mul zero one).mp laws, distinct,
      (realize_operationComm E v scalars mul).mp comm, (realize_nonzeroInverse E v scalars mul zero one).mp inv⟩
  · intro f
    exact ⟨(realize_scalarLaws E v scalars square add mul zero one).mpr f.scalarLaws, f.distinct,
      (realize_operationComm E v scalars mul).mpr f.mulComm,
      (realize_nonzeroInverse E v scalars mul zero one).mpr f.inverse⟩

/-- Every internally presented field supplies the finitely supported function
vector space on any internal set of coordinates. -/
theorem field_finiteVectorSpace (model : Models E ZF)
    {domain scalars square add mul zero one : M}
    (field : FieldTable E scalars square add mul zero one) :
    Realize E ![domain, scalars, square, add, mul, zero, one] finiteVectorExists := by
  exact (realize_finiteVectorExists E domain scalars square add mul zero one).mpr
    (exists_finiteSupportVectorSpace E model (domain := domain) field.scalarLaws)

def fieldVectorSpacesExist : Sentence :=
  .all (.all (.all (.all (.all (.all (.all
    ((fieldTable 1 2 3 4 5 6).imp finiteVectorExists)))))))

theorem realize_fieldVectorSpacesExist (model : Models E ZF) :
    Realize E Fin.elim0 fieldVectorSpacesExist := by
  simp only [fieldVectorSpacesExist, Realize]
  intro domain scalars square add mul zero one h
  let env : Fin 7 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (Fin.snoc (Fin.snoc Fin.elim0 domain) scalars) square) add) mul) zero) one
  have envEq : env = ![domain, scalars, square, add, mul, zero, one] := by
    funext i
    fin_cases i <;> rfl
  change Realize E env (fieldTable 1 2 3 4 5 6) at h
  change Realize E env finiteVectorExists
  rw [envEq] at h ⊢
  exact field_finiteVectorSpace E model
    ((realize_fieldTable E ![domain, scalars, square, add, mul, zero, one] 1 2 3 4 5 6).mp h)

/-- A finite first-order ZF derivation of the field-specialized existence sentence. -/
theorem derives_fieldVectorSpacesExist :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 fieldVectorSpacesExist) := by
  classical
  let sentence := fieldVectorSpacesExist
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_fieldVectorSpacesExist member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalFields
