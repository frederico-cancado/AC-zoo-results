import InternalLinearMapFormulas

/-!
# First-order coordinate projection existence

The predicate identifies the mask projection and asserts that it is a
linear endomorphism of the internally constructed full function product.
-/

namespace OAI.PartitionConsistency.InternalProjectionExistence

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionVectorSpace InternalAlgebraFormulas InternalProductExistence
open InternalProductProjections InternalProjectionLinearity InternalLinearMapFormulas

variable {M : Type*} (E : M → M → Prop)

def maskGraph {n : ℕ} (domain zero selected vectors projection : Fin n) : Formula n :=
  rename ![domain, zero, selected, vectors, projection] (.all (.all
    ((edge 4 5 6).iff ((Formula.mem 5 3).conj
      (rename ![0, 2, 1, 5, 6] projectionGraphValue)))) : Formula 5)

theorem realize_maskGraph {n : ℕ} (v : Fin n → M) (domain zero selected vectors projection : Fin n) :
    Realize E v (maskGraph domain zero selected vectors projection) ↔
      MaskSpec E (v domain) (v zero) (v selected) (v vectors) (v projection) := by
  simp [maskGraph, MaskSpec, projectionGraphValue, projectValue, Realize, realize_functionOn,
    realize_edge, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

  constructor
  · intro h f result
    constructor
    · intro edge
      obtain ⟨hf, graph, values⟩ := (h f result).1 edge
      exact ⟨hf, graph, fun x y => ⟨(values x y).1, fun ⟨hx, out⟩ => (values x y).2 hx out⟩⟩
    · rintro ⟨hf, graph, values⟩
      exact (h f result).2 hf graph.1 graph.2
        (fun x y => ⟨(values x y).mp, fun hx out => (values x y).mpr ⟨hx, out⟩⟩)
  · intro h f result
    constructor
    · intro edge
      obtain ⟨hf, graph, values⟩ := (h f result).mp edge
      exact ⟨hf, graph, fun x y => ⟨(values x y).mp, fun hx out => (values x y).mpr ⟨hx, out⟩⟩⟩
    · intro hf graph1 graph2 values
      exact (h f result).mpr ⟨hf, ⟨graph1, graph2⟩,
        fun x y => ⟨(values x y).1, fun ⟨hx, out⟩ => (values x y).2 hx out⟩⟩

def productProjectionExists : Formula 8 :=
  .ex (.ex (.ex (.ex (.ex (.ex (.ex
    ((vectorSpaceTable 2 4 5 6 7 8 9 10 11 12 13).conj
      ((functionProduct 0 2 8).conj ((maskGraph 0 6 1 8 14).conj (linearMap 2 8 10 13 14))))))))))

theorem realize_productProjectionExists (domain selected scalars scalarSquare add mul zero one : M) :
    Realize E ![domain, selected, scalars, scalarSquare, add, mul, zero, one] productProjectionExists ↔
      ∃ vectors square addOp z product action projection,
        VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
        (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
        MaskSpec E domain zero selected vectors projection ∧
        LinearMapSpec E scalars vectors addOp action projection := by
  simp [productProjectionExists, Realize, realize_vectorSpaceTable, realize_functionProduct,
    realize_maskGraph, realize_linearMap]

def productLinearProjectionsExist : Sentence :=
  .all (.all (.all (.all (.all (.all (.all (.all
    ((scalarLaws 2 3 4 5 6 7).imp productProjectionExists))))))))

theorem realize_productLinearProjectionsExist (model : Models E ZF) :
    Realize E Fin.elim0 productLinearProjectionsExist := by
  simp only [productLinearProjectionsExist, Realize]
  intro domain selected scalars square add mul zero one h
  let env : Fin 8 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 domain) selected) scalars) square) add) mul) zero) one
  have envEq : env = ![domain, selected, scalars, square, add, mul, zero, one] := by
    funext i
    fin_cases i <;> rfl
  change Realize E env (scalarLaws 2 3 4 5 6 7) at h
  change Realize E env productProjectionExists
  rw [envEq] at h ⊢
  have laws : ScalarLaws E scalars square add mul zero one :=
    (realize_scalarLaws E ![domain, selected, scalars, square, add, mul, zero, one] 2 3 4 5 6 7).mp h
  exact (realize_productProjectionExists E domain selected scalars square add mul zero one).mpr
    (exists_productLinearProjection E model (domain := domain) (selected := selected) laws)

/-- A finite first-order ZF derivation of linear coordinate-mask existence. -/
theorem derives_productLinearProjectionsExist :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 productLinearProjectionsExist) := by
  classical
  let sentence := productLinearProjectionsExist
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_productLinearProjectionsExist member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalProjectionExistence
