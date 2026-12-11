import InternalAlgebraFormulas

/-!
# First-order existence of finitely supported vector spaces

This sentence states that every set of coordinates and every scalar table
satisfying the displayed scalar laws admit the corresponding finitely
supported function vector space.
-/

namespace OAI.PartitionConsistency.InternalVectorSpaceExistence

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalFunctionVectorSpace InternalAlgebraFormulas

variable {M : Type*} (E : M → M → Prop)

def finiteVectorExists : Formula 7 :=
  .ex (.ex (.ex (.ex (.ex (.ex
    ((vectorSpaceTable 1 3 4 5 6 7 8 9 10 11 12).conj (finiteFunctions 0 1 5 7)))))))

theorem realize_finiteVectorExists (domain scalars scalarSquare add mul zero one : M) :
    Realize E ![domain, scalars, scalarSquare, add, mul, zero, one] finiteVectorExists ↔
      ∃ vectors square addOp z product action,
        VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
        (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
          ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) := by
  simp [finiteVectorExists, Realize, realize_vectorSpaceTable, realize_finiteFunctions]

def finiteVectorSpacesExist : Sentence :=
  .all (.all (.all (.all (.all (.all (.all
    ((scalarLaws 1 2 3 4 5 6).imp finiteVectorExists)))))))

theorem realize_finiteVectorSpacesExist (model : Models E ZF) :
    Realize E Fin.elim0 finiteVectorSpacesExist := by
  simp only [finiteVectorSpacesExist, Realize]
  intro domain scalars square add mul zero one h
  let env : Fin 7 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (Fin.snoc (Fin.snoc Fin.elim0 domain) scalars) square) add) mul) zero) one
  have envEq : env = ![domain, scalars, square, add, mul, zero, one] := by
    funext i
    fin_cases i <;> rfl
  change Realize E env (scalarLaws 1 2 3 4 5 6) at h
  change Realize E env finiteVectorExists
  rw [envEq] at h ⊢
  have laws : ScalarLaws E scalars square add mul zero one :=
    (realize_scalarLaws E ![domain, scalars, square, add, mul, zero, one] 1 2 3 4 5 6).mp h
  have proof := exists_finiteSupportVectorSpace E model (domain := domain) laws
  exact (realize_finiteVectorExists E domain scalars square add mul zero one).mpr proof

/-- A finite first-order ZF derivation of the existence sentence. -/
theorem derives_finiteVectorSpacesExist :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 finiteVectorSpacesExist) := by
  classical
  let sentence := finiteVectorSpacesExist
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_finiteVectorSpacesExist member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalVectorSpaceExistence
