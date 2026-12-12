import InternalLinearSpan
import InternalBasisCoordinates
import InternalIndependentSubsets

/-! Coefficient graphs on the span of an independent internal set. -/

namespace OAI.PartitionConsistency.InternalIndependentSpanCoordinates

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalLinearBasis InternalFunctionVectorSpace InternalFunctionSpaces
open InternalCombinationCodeUnique InternalBasisCoordinateUniqueness InternalBasisCoordinates
open InternalLinearSpan InternalIndependentSubsets

variable {M : Type*} (E : M → M → Prop)

/-- Every vector in the span of an independent set has a unique
finite-support coefficient graph. -/
theorem existsUnique_spanCoefficientGraph (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval point : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (spanned : Spanned E w scalars vectors generating zero alphabet eval point) :
    ∃! graph, VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval point graph ∧
      Realize E ![graph, generating, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E generating scalarZero graph support := by
  obtain ⟨code, coefficients, combination, fold⟩ := spanned
  obtain ⟨graph, ⟨graphSpec, maps, finite⟩, _⟩ :=
    existsUnique_combinationGraph E model omegaSpec field.scalarLaws.addGroup.1 combination
  refine ⟨graph, ⟨⟨code, graphSpec, fold⟩, maps, finite⟩, ?_⟩
  rintro other ⟨⟨otherCode, otherGraph, otherFold⟩, _, _⟩
  exact basisCombinationGraph_unique_of_independent E model omegaSpec field space setup independent.1 independent.2
    otherGraph graphSpec otherFold fold

/-- Replacement gives one internal function assigning coefficient graphs
to all vectors in a supplied span. -/
theorem exists_spanCoefficientMap (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval span : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (spanSpec : ∀ x, E x span ↔ E x vectors ∧ Spanned E w scalars vectors generating zero alphabet eval x) :
    ∃ coefficientMap, Realize E ![coefficientMap, span] (functionOn 0 1) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector span ∧
        VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph →
        Realize E ![graph, generating, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E generating scalarZero graph support) := by
  let params : Fin 8 → M := ![w, scalars, vectors, generating, scalarZero, zero, alphabet, eval]
  have env (vector graph : M) : Fin.snoc (Fin.snoc params vector) graph =
      ![w, scalars, vectors, generating, scalarZero, zero, alphabet, eval, vector, graph] := by
    funext i; fin_cases i <;> rfl
  have total (vector : M) (hv : E vector span) : ∃! graph,
      Realize E (Fin.snoc (Fin.snoc params vector) graph) vectorCoefficientGraph := by
    obtain ⟨graph, ⟨spec, _, _⟩, _⟩ :=
      existsUnique_spanCoefficientGraph E model omegaSpec field space setup independent ((spanSpec vector).mp hv).2
    refine ⟨graph, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc params vector) graph) vectorCoefficientGraph
      rw [env]
      exact (realize_vectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph).mpr spec
    · intro other h
      rw [env] at h
      obtain ⟨code, graphOther, foldOther⟩ :=
        (realize_vectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector other).mp h
      obtain ⟨code', graph', fold'⟩ := spec
      exact basisCombinationGraph_unique_of_independent E model omegaSpec field space setup independent.1 independent.2
        graphOther graph' foldOther fold'
  obtain ⟨coefficientMap, on, edges⟩ := exists_functionGraph E model vectorCoefficientGraph params span total
  have spec (vector graph : M) : EdgeSpec E coefficientMap vector graph ↔ E vector span ∧
      VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph := by
    have edge := edges vector graph
    rw [env] at edge
    exact (realize_edge E ![coefficientMap, vector, graph] 0 1 2).symm.trans
      (edge.trans (and_congr_right fun _ => realize_vectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph))
  refine ⟨coefficientMap, on, spec, ?_⟩
  intro vector graph edge
  have ⟨hv, ⟨code, graphSpec, fold⟩⟩ := (spec vector graph).mp edge
  obtain ⟨canonical, ⟨⟨code', graphSpec', fold'⟩, maps, finite⟩, _⟩ :=
    existsUnique_spanCoefficientGraph E model omegaSpec field space setup independent ((spanSpec vector).mp hv).2
  have same := basisCombinationGraph_unique_of_independent E model omegaSpec field space setup independent.1 independent.2
    graphSpec graphSpec' fold fold'
  exact same.symm ▸ ⟨maps, finite⟩

#print axioms exists_spanCoefficientMap
#print axioms existsUnique_spanCoefficientGraph

end OAI.PartitionConsistency.InternalIndependentSpanCoordinates
