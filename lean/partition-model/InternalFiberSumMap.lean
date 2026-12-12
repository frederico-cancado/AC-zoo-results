import InternalFiberSumFinite

/-! Uniform construction of the map sending a vector to its fiber sums. -/

namespace OAI.PartitionConsistency.InternalFiberSumMap

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalPointwiseOperations
open InternalFiniteCoefficientSum InternalFiberSumGraph InternalFiberSumFinite

variable {M : Type*} (E : M → M → Prop)

private def fiberSumVector : Formula 9 :=
  (functionOn 8 1).conj (.all (.all ((edge 8 9 10).iff ((Formula.mem 9 1).conj
    (rename ![0, 2, 3, 7, 4, 5, 6, 9, 10] fiberSum)))))

private theorem realize_fiberSumVector (domain codomain projection zero w scalars add vector result : M) :
    Realize E ![domain, codomain, projection, zero, w, scalars, add, vector, result] fiberSumVector ↔
      Realize E ![result, codomain] (functionOn 0 1) ∧
      ∀ index value, EdgeSpec E result index value ↔ E index codomain ∧
        ∃ masked, FiberMaskSpec E domain projection zero vector index masked ∧
          CoefficientSum E w scalars add zero domain masked value := by
  let env : Fin 9 → M := ![domain, codomain, projection, zero, w, scalars, add, vector, result]
  have ren (index value : M) : Fin.snoc (Fin.snoc env index) value ∘
      ![0, 2, 3, 7, 4, 5, 6, 9, 10] = ![domain, projection, zero, vector, w, scalars, add, index, value] := by
    funext i; fin_cases i <;> rfl
  have graph : Realize E env (functionOn 8 1) ↔ Realize E ![result, codomain] (functionOn 0 1) := by
    simpa [env] using (realize_functionOn E env 8 1).trans (realize_functionOn E ![result, codomain] 0 1).symm
  change Realize E env fiberSumVector ↔ _
  simp only [fiberSumVector, Realize, realize_edge, realize_rename, ren, realize_fiberSum, graph]
  simp [env, Fin.snoc, Fin.castLT, Fin.castPred]
  intro _
  constructor
  · intro h x y
    exact ⟨(h x y).1, fun ⟨hx, masked, hm, hs⟩ => (h x y).2 hx masked hm hs⟩
  · intro h x y
    exact ⟨(h x y).mp, fun hx masked hm hs => (h x y).mpr ⟨hx, masked, hm, hs⟩⟩

/-- One internal map sends each finite-support coefficient vector to the
finite-support vector of sums over the fibers. -/
theorem exists_fiberSumMap (model : Models E ZF)
    {w domain codomain projection scalars square add zero source target : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E scalars square add zero)
    (comm : ∀ a b ab ba, E a scalars → E b scalars →
      StepValue E add a b ab → StepValue E add b a ba → ab = ba)
    (projectionOn : Realize E ![projection, domain] (functionOn 0 1))
    (sourceSpec : ∀ f, E f source ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (targetSpec : ∀ f, E f target ↔ Realize E ![f, codomain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E codomain zero f support) :
    ∃ pushforward, Realize E ![pushforward, source, target] (mapsTo 0 1 2) ∧
      ∀ vector result, EdgeSpec E pushforward vector result ↔ E vector source ∧
        Realize E ![result, codomain] (functionOn 0 1) ∧
        ∀ index value, EdgeSpec E result index value ↔ E index codomain ∧
          ∃ masked, FiberMaskSpec E domain projection zero vector index masked ∧
            CoefficientSum E w scalars add zero domain masked value := by
  let params : Fin 7 → M := ![domain, codomain, projection, zero, w, scalars, add]
  have meaning (vector result : M) :
      Realize E (Fin.snoc (Fin.snoc params vector) result) fiberSumVector ↔
        Realize E ![result, codomain] (functionOn 0 1) ∧
        ∀ index value, EdgeSpec E result index value ↔ E index codomain ∧
          ∃ masked, FiberMaskSpec E domain projection zero vector index masked ∧
            CoefficientSum E w scalars add zero domain masked value := by
    have env : Fin.snoc (Fin.snoc params vector) result =
        ![domain, codomain, projection, zero, w, scalars, add, vector, result] := by
      funext i; fin_cases i <;> rfl
    rw [env]
    exact realize_fiberSumVector E domain codomain projection zero w scalars add vector result
  have total (vector : M) (hv : E vector source) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc params vector) result) fiberSumVector := by
    obtain ⟨result, maps, edges, _, _, _⟩ :=
      exists_finiteFiberSumGraph E model omegaSpec group comm projectionOn sourceSpec hv
    have graph := ((realize_mapsTo E ![result, codomain, scalars] 0 1 2).mp maps).1
    refine ⟨result, (meaning vector result).mpr ⟨graph, edges⟩, ?_⟩
    intro other ho
    obtain ⟨otherGraph, otherEdges⟩ := (meaning vector other).mp ho
    exact graph_eq_of_edges E model otherGraph graph fun x y => (otherEdges x y).trans (edges x y).symm
  obtain ⟨pushforward, graph, edges⟩ := exists_functionGraph E model fiberSumVector params source total
  have spec (vector result : M) : EdgeSpec E pushforward vector result ↔ E vector source ∧
      Realize E ![result, codomain] (functionOn 0 1) ∧
      ∀ index value, EdgeSpec E result index value ↔ E index codomain ∧
        ∃ masked, FiberMaskSpec E domain projection zero vector index masked ∧
          CoefficientSum E w scalars add zero domain masked value :=
    (realize_edge E ![pushforward, vector, result] 0 1 2).symm.trans
      ((edges vector result).trans (and_congr_right fun _ => meaning vector result))
  refine ⟨pushforward, (realize_mapsTo E ![pushforward, source, target] 0 1 2).mpr ⟨graph, ?_⟩, spec⟩
  intro vector result hv edge
  obtain ⟨_, resultOn, resultEdges⟩ := (spec vector result).mp edge
  obtain ⟨canonical, cm, ce, support, fs, ss⟩ :=
    exists_finiteFiberSumGraph E model omegaSpec group comm projectionOn sourceSpec hv
  have eq := graph_eq_of_edges E model resultOn
    ((realize_mapsTo E ![canonical, codomain, scalars] 0 1 2).mp cm).1
    (fun x y => (resultEdges x y).trans (ce x y).symm)
  subst result
  exact (targetSpec canonical).mpr ⟨cm, support, fs, ss⟩

end OAI.PartitionConsistency.InternalFiberSumMap
