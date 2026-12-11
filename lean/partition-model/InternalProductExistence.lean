import InternalProductVectorSpace
import InternalAlgebraFormulas

/-!
# First-order existence of full function products

The product table exists for any coordinate set and scalar tables satisfying
the displayed scalar laws. This is the full product, without finite support.
-/

namespace OAI.PartitionConsistency.InternalProductExistence

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionVectorSpace InternalAlgebraFormulas InternalProductVectorSpace

variable {M : Type*} (E : M → M → Prop)

def functionProduct {n : ℕ} (domain scalars vectors : Fin n) : Formula n :=
  rename ![domain, scalars, vectors] (.all ((Formula.mem 3 2).iff (mapsTo 3 0 1)) : Formula 3)

theorem realize_functionProduct {n : ℕ} (v : Fin n → M) (domain scalars vectors : Fin n) :
    Realize E v (functionProduct domain scalars vectors) ↔
      ∀ f, E f (v vectors) ↔ Realize E ![f, v domain, v scalars] (mapsTo 0 1 2) := by
  rw [functionProduct, realize_rename]
  have env : v ∘ ![domain, scalars, vectors] = ![v domain, v scalars, v vectors] := by
    funext i
    fin_cases i <;> rfl
  rw [env]
  change (∀ f, (E f (v vectors) → Realize E (Fin.snoc ![v domain, v scalars, v vectors] f) (mapsTo 3 0 1)) ∧
    (Realize E (Fin.snoc ![v domain, v scalars, v vectors] f) (mapsTo 3 0 1) → E f (v vectors))) ↔ _
  have mapAt (f : M) : Realize E (Fin.snoc ![v domain, v scalars, v vectors] f) (mapsTo 3 0 1) ↔
      Realize E ![f, v domain, v scalars] (mapsTo 0 1 2) := by
    simpa [Fin.snoc, Fin.castLT, Fin.castPred] using
      ((realize_mapsTo E (Fin.snoc ![v domain, v scalars, v vectors] f) 3 0 1).trans
        (realize_mapsTo E ![f, v domain, v scalars] 0 1 2).symm)
  simp only [mapAt, iff_def]

def productVectorExists : Formula 7 :=
  .ex (.ex (.ex (.ex (.ex (.ex
    ((vectorSpaceTable 1 3 4 5 6 7 8 9 10 11 12).conj (functionProduct 0 1 7)))))))

theorem realize_productVectorExists (domain scalars scalarSquare add mul zero one : M) :
    Realize E ![domain, scalars, scalarSquare, add, mul, zero, one] productVectorExists ↔
      ∃ vectors square addOp z product action,
        VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
        (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) := by
  simp [productVectorExists, Realize, realize_vectorSpaceTable, realize_functionProduct]

def productVectorSpacesExist : Sentence :=
  .all (.all (.all (.all (.all (.all (.all
    ((scalarLaws 1 2 3 4 5 6).imp productVectorExists)))))))

theorem realize_productVectorSpacesExist (model : Models E ZF) :
    Realize E Fin.elim0 productVectorSpacesExist := by
  simp only [productVectorSpacesExist, Realize]
  intro domain scalars square add mul zero one h
  let env : Fin 7 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (Fin.snoc (Fin.snoc Fin.elim0 domain) scalars) square) add) mul) zero) one
  have envEq : env = ![domain, scalars, square, add, mul, zero, one] := by
    funext i
    fin_cases i <;> rfl
  change Realize E env (scalarLaws 1 2 3 4 5 6) at h
  change Realize E env productVectorExists
  rw [envEq] at h ⊢
  have laws : ScalarLaws E scalars square add mul zero one :=
    (realize_scalarLaws E ![domain, scalars, square, add, mul, zero, one] 1 2 3 4 5 6).mp h
  exact (realize_productVectorExists E domain scalars square add mul zero one).mpr
    (exists_productVectorSpace E model (domain := domain) laws)

/-- A finite first-order ZF derivation of product-space existence. -/
theorem derives_productVectorSpacesExist :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 productVectorSpacesExist) := by
  classical
  let sentence := productVectorSpacesExist
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_productVectorSpacesExist member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalProductExistence
