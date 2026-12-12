import InternalIndependentSpanCoordinates
import InternalFiniteCoefficientSum
import InternalSingletonCoefficientSum
import InternalGeneratorCombination

/-! The sum of coefficients as an internal function on an independent span. -/

namespace OAI.PartitionConsistency.InternalSpanCoefficientSum

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalIndependentSubsets InternalLinearSpan InternalBasisCoordinates InternalIndependentSpanCoordinates
open InternalFiniteCoefficientSum InternalSingletonCoefficientSum InternalGeneratorCombination

variable {M : Type*} (E : M → M → Prop)

private def spanSumValue : Formula 8 :=
  .ex ((edge 5 6 8).conj (rename ![0, 1, 2, 3, 4, 8, 7] coefficientSum))

private theorem realize_spanSumValue (w scalars add zero generating coefficientMap vector value : M) :
    Realize E (Fin.snoc (Fin.snoc ![w, scalars, add, zero, generating, coefficientMap] vector) value) spanSumValue ↔
      ∃ graph, EdgeSpec E coefficientMap vector graph ∧ CoefficientSum E w scalars add zero generating graph value := by
  have env (graph : M) : Fin.snoc (Fin.snoc (Fin.snoc ![w, scalars, add, zero, generating, coefficientMap] vector) value) graph ∘
      ![0, 1, 2, 3, 4, 8, 7] = ![w, scalars, add, zero, generating, graph, value] := by
    funext i; fin_cases i <;> rfl
  simp only [spanSumValue, Realize, realize_edge, realize_rename, env, realize_coefficientSum]
  rfl

/-- On the span of an independent set, the sum of its uniquely determined
coefficients is an internally defined scalar-valued function. -/
theorem exists_spanCoefficientSum (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval span : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (spanSpec : ∀ x, E x span ↔ E x vectors ∧ Spanned E w scalars vectors generating zero alphabet eval x) :
    ∃ coefficientMap sumMap,
      Realize E ![coefficientMap, span] (functionOn 0 1) ∧
      Realize E ![sumMap, span, scalars] (mapsTo 0 1 2) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector span ∧
        VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph) ∧
      (∀ vector value, EdgeSpec E sumMap vector value ↔ E vector span ∧
        ∃ graph, EdgeSpec E coefficientMap vector graph ∧ CoefficientSum E w scalars scalarAdd scalarZero generating graph value) := by
  obtain ⟨coefficientMap, coeffOn, coeffSpec, graphProperties⟩ :=
    exists_spanCoefficientMap E model omegaSpec field space setup independent spanSpec
  have group := field.scalarLaws.addGroup
  have total (vector : M) (hv : E vector span) : ∃! value,
      Realize E (Fin.snoc (Fin.snoc ![w, scalars, scalarAdd, scalarZero, generating, coefficientMap] vector) value) spanSumValue := by
    obtain ⟨graph, graphEdge, graphUnique⟩ := ((realize_functionOn E ![coefficientMap, span] 0 1).mp coeffOn).2 vector hv
    obtain ⟨graphMap, support, finite, supportSpec⟩ := graphProperties vector graph graphEdge
    obtain ⟨value, ⟨_, sum⟩, sumUnique⟩ :=
      existsUnique_coefficientSum E model omegaSpec group field.scalarLaws.addComm graphMap finite supportSpec
    refine ⟨value, (realize_spanSumValue E w scalars scalarAdd scalarZero generating coefficientMap vector value).mpr
      ⟨graph, graphEdge, sum⟩, ?_⟩
    intro other h
    obtain ⟨graph', graphEdge', sum'⟩ :=
      (realize_spanSumValue E w scalars scalarAdd scalarZero generating coefficientMap vector other).mp h
    have eq := graphUnique graph' graphEdge'
    subst graph'
    have otherIn : E other scalars := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, fold⟩ := sum'
      exact InternalZeroWordFold.wordFold_result_mem E fold
    exact sumUnique other ⟨otherIn, sum'⟩
  obtain ⟨sumMap, on, edges⟩ := exists_functionGraph E model spanSumValue
    ![w, scalars, scalarAdd, scalarZero, generating, coefficientMap] span total
  have spec (vector value : M) : EdgeSpec E sumMap vector value ↔ E vector span ∧
      ∃ graph, EdgeSpec E coefficientMap vector graph ∧ CoefficientSum E w scalars scalarAdd scalarZero generating graph value :=
    (realize_edge E ![sumMap, vector, value] 0 1 2).symm.trans
      ((edges vector value).trans (and_congr_right fun _ =>
        realize_spanSumValue E w scalars scalarAdd scalarZero generating coefficientMap vector value))
  have maps : Realize E ![sumMap, span, scalars] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![sumMap, span, scalars] 0 1 2).mpr ⟨on, ?_⟩
    intro vector value _ edge
    obtain ⟨_, graph, graphEdge, sum⟩ := (spec vector value).mp edge
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, fold⟩ := sum
    exact InternalZeroWordFold.wordFold_result_mem E fold
  exact ⟨coefficientMap, sumMap, coeffOn, maps, coeffSpec, spec⟩

/-- The coefficient-sum function sends every member of an independent
generating set to one. -/
theorem spanCoefficientSum_generator_one (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval span coefficientMap sumMap generator : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (spanSpec : ∀ x, E x span ↔ E x vectors ∧ Spanned E w scalars vectors generating zero alphabet eval x)
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector span ∧
      VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph)
    (sumSpec : ∀ vector value, EdgeSpec E sumMap vector value ↔ E vector span ∧
      ∃ graph, EdgeSpec E coefficientMap vector graph ∧ CoefficientSum E w scalars scalarAdd scalarZero generating graph value)
    (generatorIn : E generator generating) : EdgeSpec E sumMap generator one := by
  obtain ⟨graph, graphSpec, graphMap, graphValues, support, finite, supportSpec⟩ :=
    generator_has_oneHotCoefficients E model omegaSpec field space setup independent.1 generatorIn
  have generatorSpan : E generator span := by
    obtain ⟨code, ⟨coefficients, n, tags, word, hn, cm, ti, wm, pair, terms, assignment⟩, fold⟩ := graphSpec
    have combination : Combination E w scalars generating alphabet code coefficients :=
      ⟨n, tags, word, hn, cm, ti, wm, pair, terms⟩
    exact (spanSpec generator).mpr ⟨independent.1 generator generatorIn, code, coefficients, combination, fold⟩
  have graphEdge := (coeffSpec generator graph).mpr ⟨generatorSpan, graphSpec⟩
  have sumOne := oneHot_coefficientSum E model omegaSpec field generatorIn graphMap graphValues finite supportSpec
  exact (sumSpec generator one).mpr ⟨generatorSpan, graph, graphEdge, sumOne⟩

#print axioms spanCoefficientSum_generator_one

#print axioms exists_spanCoefficientSum

end OAI.PartitionConsistency.InternalSpanCoefficientSum
