import InternalOrdinalRecursion

/-! Uniform assembly of ordinal recursions with a varying internal parameter. -/

namespace OAI.PartitionConsistency.InternalUniformOrdinalRecursion

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalOrdinalRecursion InternalWordInduction InternalWordOperations

variable {M : Type*} (E : M → M → Prop)

/-- A graph is the run at the parameter assigned to an index by a fixed map. -/
def parameterRun {n : ℕ} (step : Formula (n + 4)) : Formula (n + 4) :=
  let parameterMap : Fin (n + 5) := (Fin.last n).castSucc.castSucc.castSucc.castSucc
  let bound : Fin (n + 5) := (Fin.last (n + 1)).castSucc.castSucc.castSucc
  let index : Fin (n + 5) := (Fin.last (n + 2)).castSucc.castSucc
  let graph : Fin (n + 5) := (Fin.last (n + 3)).castSucc
  let parameter : Fin (n + 5) := Fin.last (n + 4)
  let args : Fin (n + 3) → Fin (n + 5) :=
    Fin.snoc (Fin.snoc (Fin.snoc
      (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc.castSucc) parameter) bound) graph
  .ex ((edge parameterMap index parameter).conj (rename args (run step)))

theorem realize_parameterRun {n : ℕ} (step : Formula (n + 4)) (params : Fin n → M)
    (parameterMap bound index graph : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params parameterMap) bound) index) graph) (parameterRun step) ↔
      ∃ parameter, EdgeSpec E parameterMap index parameter ∧ Run E step (Fin.snoc params parameter) graph bound := by
  have env (parameter : M) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params parameterMap) bound) index) graph) parameter) ∘
        Fin.snoc (Fin.snoc (Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc.castSucc)
          (Fin.last (n + 4))) ((Fin.last (n + 1)).castSucc.castSucc.castSucc)) ((Fin.last (n + 3)).castSucc) =
      Fin.snoc (Fin.snoc (Fin.snoc params parameter) bound) graph := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [Function.comp_apply]
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [Function.comp_apply]
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simp [Function.comp_apply]
        · simp [Function.comp_apply]
  simp [parameterRun, Realize, realize_edge, realize_rename, env, realize_run]

/-- Runs of a uniquely valued step on the same ordinal are equal as graphs. -/
theorem run_unique {n : ℕ} (model : Models E ZF) (step : Formula (n + 3)) (params : Fin n → M)
    (total : ∀ i h, ∃! y, Realize E (Fin.snoc (Fin.snoc (Fin.snoc params i) h) y) step)
    {bound first second : M} (ordinalBound : Realize E ![bound] (ordinal 0))
    (firstRun : Run E step params first bound) (secondRun : Run E step params second bound) : first = second := by
  have secondValues := ((realize_functionOn E ![second, bound] 0 1).mp secondRun.1).2
  have firstValues := ((realize_functionOn E ![first, bound] 0 1).mp firstRun.1).2
  apply functionGraph_ext E model firstRun.1 secondRun.1
  intro i value
  constructor
  · intro edge
    have hi := edge_mem_domain E firstRun.1 edge
    obtain ⟨other, otherEdge, _⟩ := secondValues i hi
    have equal := runs_agree E model step params total ordinalBound ordinalBound firstRun secondRun i value other hi hi edge otherEdge
    exact equal.symm ▸ otherEdge
  · intro edge
    have hi := edge_mem_domain E secondRun.1 edge
    obtain ⟨other, otherEdge, _⟩ := firstValues i hi
    have equal := runs_agree E model step params total ordinalBound ordinalBound firstRun secondRun i other value hi hi otherEdge edge
    exact equal ▸ otherEdge

/-- Replacement assembles all uniquely determined runs into one internal
function, using an internal map to supply their varying parameters. -/
theorem exists_uniformOrdinalRecursions {n : ℕ} (model : Models E ZF)
    (step : Formula (n + 4)) (params : Fin n → M) {indices parameterMap bound : M}
    (parameterOn : Realize E ![parameterMap, indices] (functionOn 0 1))
    (ordinalBound : Realize E ![bound] (ordinal 0))
    (total : ∀ index parameter, E index indices → EdgeSpec E parameterMap index parameter →
      ∀ i h, ∃! y, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params parameter) i) h) y) step) :
    ∃ family, Realize E ![family, indices] (functionOn 0 1) ∧
      ∀ index graph, EdgeSpec E family index graph ↔ E index indices ∧
        ∃ parameter, EdgeSpec E parameterMap index parameter ∧ Run E step (Fin.snoc params parameter) graph bound := by
  let familyParams : Fin (n + 2) → M := Fin.snoc (Fin.snoc params parameterMap) bound
  have env (index graph : M) : (Fin.snoc (Fin.snoc familyParams index) graph : Fin (n + 4) → M) =
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params parameterMap) bound) index) graph : Fin (n + 4) → M) := by
    dsimp only [familyParams]
  have paramValues := ((realize_functionOn E ![parameterMap, indices] 0 1).mp parameterOn).2
  have existsOne (index : M) (hi : E index indices) :
      ∃! graph, Realize E (Fin.snoc (Fin.snoc familyParams index) graph) (parameterRun step) := by
    obtain ⟨parameter, parameterEdge, parameterUnique⟩ := paramValues index hi
    obtain ⟨graph, graphRun⟩ := exists_ordinalRecursion E model step (Fin.snoc params parameter)
      (total index parameter hi parameterEdge) ordinalBound
    refine ⟨graph, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc familyParams index) graph) (parameterRun step)
      rw [env]
      exact (realize_parameterRun E step params parameterMap bound index graph).mpr ⟨parameter, parameterEdge, graphRun⟩
    · intro other otherFormula
      change Realize E (Fin.snoc (Fin.snoc familyParams index) other) (parameterRun step) at otherFormula
      rw [env] at otherFormula
      obtain ⟨p, pEdge, otherRun⟩ := (realize_parameterRun E step params parameterMap bound index other).mp otherFormula
      have same := (parameterUnique p pEdge).trans (parameterUnique parameter parameterEdge).symm
      subst p
      exact run_unique E model step (Fin.snoc params parameter) (total index parameter hi parameterEdge)
        ordinalBound otherRun graphRun
  obtain ⟨family, on, edges⟩ := exists_functionGraph E model (parameterRun step) familyParams indices existsOne
  refine ⟨family, on, fun index graph => ?_⟩
  have h := (realize_edge E ![family, index, graph] 0 1 2).symm.trans (edges index graph)
  rw [env] at h
  exact h.trans (and_congr_right fun _ => realize_parameterRun E step params parameterMap bound index graph)

#print axioms exists_uniformOrdinalRecursions
#print axioms run_unique

end OAI.PartitionConsistency.InternalUniformOrdinalRecursion
