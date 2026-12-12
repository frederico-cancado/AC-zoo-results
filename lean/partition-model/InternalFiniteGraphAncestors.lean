import InternalFiniteGraphReachability
import InternalGraphOperations

/-! Uniform finite-ordinal codes for graph ancestor sets. -/

namespace OAI.PartitionConsistency.InternalFiniteGraphAncestors

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

private def ancestorIndex : Formula 4 :=
  .ex ((edge 0 3 4).conj (edge 1 4 2))

private theorem realize_ancestorIndex (enumeration reach vertex i : M) :
    Realize E (Fin.snoc ![enumeration, reach, vertex] i) ancestorIndex ↔
      ∃ x, EdgeSpec E enumeration i x ∧ EdgeSpec E reach x vertex := by
  simp [ancestorIndex, Realize, realize_edge]

private def ancestorValue : Formula 5 :=
  .all ((Formula.mem 5 4).iff ((Formula.mem 5 2).conj
    (rename ![0, 1, 3, 5] ancestorIndex)))

private theorem realize_ancestorValue (enumeration reach n vertex code : M) :
    Realize E (Fin.snoc (Fin.snoc ![enumeration, reach, n] vertex) code) ancestorValue ↔
      ∀ i, E i code ↔ E i n ∧ ∃ x, EdgeSpec E enumeration i x ∧ EdgeSpec E reach x vertex := by
  have env (i : M) : ![enumeration, reach, n, vertex, code, i] ∘ ![0, 1, 3, 5] =
      Fin.snoc ![enumeration, reach, vertex] i := by
    funext k; fin_cases k <;> rfl
  have atIndex (i : M) : Realize E ![enumeration, reach, vertex, i] ancestorIndex ↔
      ∃ x, EdgeSpec E enumeration i x ∧ EdgeSpec E reach x vertex := by
    simpa [Fin.snoc, Fin.castLT, Fin.castPred] using realize_ancestorIndex E enumeration reach vertex i
  simp [ancestorValue, Realize, realize_rename, env, atIndex, Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

/-- Replacement collects, for every vertex, the set of ordinal indices of
vertices that reach it. -/
theorem exists_ancestorCodeGraph (model : Models E ZF) (vertices n enumeration reach : M) :
    ∃ codes, Realize E ![codes, vertices] (functionOn 0 1) ∧
      ∀ vertex code, EdgeSpec E codes vertex code ↔ E vertex vertices ∧ ∀ i,
        E i code ↔ E i n ∧ ∃ x, EdgeSpec E enumeration i x ∧ EdgeSpec E reach x vertex := by
  have total (vertex : M) (_ : E vertex vertices) : ∃! code,
      Realize E (Fin.snoc (Fin.snoc ![enumeration, reach, n] vertex) code) ancestorValue := by
    obtain ⟨code, spec⟩ := (realize_separation E ancestorIndex).mp
      (model _ (IsZFAxiom.separation ancestorIndex)) ![enumeration, reach, vertex] n
    have codeSpec (i : M) : E i code ↔ E i n ∧ ∃ x, EdgeSpec E enumeration i x ∧ EdgeSpec E reach x vertex :=
      (spec i).trans (and_congr_right fun _ => realize_ancestorIndex E enumeration reach vertex i)
    refine ⟨code, (realize_ancestorValue E enumeration reach n vertex code).mpr codeSpec, ?_⟩
    intro other h
    have otherSpec := (realize_ancestorValue E enumeration reach n vertex other).mp h
    exact model_extensionality E model fun i => (otherSpec i).trans (codeSpec i).symm
  obtain ⟨codes, on, edges⟩ := exists_functionGraph E model ancestorValue ![enumeration, reach, n] vertices total
  exact ⟨codes, on, fun vertex code => (realize_edge E ![codes, vertex, code] 0 1 2).symm.trans
    ((edges vertex code).trans (and_congr_right fun _ => realize_ancestorValue E enumeration reach n vertex code))⟩

#print axioms exists_ancestorCodeGraph

end OAI.PartitionConsistency.InternalFiniteGraphAncestors
