import InternalSpanCoefficientSum
import InternalIndependentCoefficientLaws
import InternalCoefficientSumLinearity
import InternalAdditiveFunctional

/-! Linearity of the sum-of-coefficients function on an independent span. -/

namespace OAI.PartitionConsistency.InternalSpanSumLinearity

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalGroupTable InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalIndependentSubsets InternalLinearSpan InternalBasisCoordinates InternalIndependentSpanCoordinates
open InternalFiniteCoefficientSum InternalSpanCoefficientSum InternalIndependentCoefficientLaws
open InternalCoefficientSumLinearity InternalAdditiveFunctional

variable {M : Type*} (E : M → M → Prop)

/-- Coefficient graphs attached to independent-span vectors are scalar maps
with finite support. -/
theorem spanCoefficientGraph_properties (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval span vector graph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (spanSpec : ∀ x, E x span ↔ E x vectors ∧ Spanned E w scalars vectors generating zero alphabet eval x)
    (vectorIn : E vector span)
    (graphSpec : VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph) :
    Realize E ![graph, generating, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E generating scalarZero graph support := by
  obtain ⟨canonical, ⟨spec, maps, finite⟩, unique⟩ :=
    existsUnique_spanCoefficientGraph E model omegaSpec field space setup independent ((spanSpec vector).mp vectorIn).2
  obtain ⟨code, graphCode, fold⟩ := graphSpec
  obtain ⟨canonicalCode, canonicalGraph, canonicalFold⟩ := spec
  have same := InternalBasisCoordinateUniqueness.basisCombinationGraph_unique_of_independent E model omegaSpec field space setup
    independent.1 independent.2 graphCode canonicalGraph fold canonicalFold
  exact same.symm ▸ ⟨maps, finite⟩

/-- On the span of an independent set, the coefficient-sum function
preserves addition. -/
theorem spanCoefficientSum_add (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval span coefficientMap sumMap x y z a b c : M}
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
    (sum : StepValue E add x y z)
    (edgeA : EdgeSpec E sumMap x a) (edgeB : EdgeSpec E sumMap y b) (edgeC : EdgeSpec E sumMap z c) :
    StepValue E scalarAdd a b c := by
  obtain ⟨hx, gx, ex, sx⟩ := (sumSpec x a).mp edgeA
  obtain ⟨hy, gy, ey, sy⟩ := (sumSpec y b).mp edgeB
  obtain ⟨hz, gz, ez, sz⟩ := (sumSpec z c).mp edgeC
  have gxSpec := ((coeffSpec x gx).mp ex).2
  have gySpec := ((coeffSpec y gy).mp ey).2
  have gzSpec := ((coeffSpec z gz).mp ez).2
  have px := spanCoefficientGraph_properties E model omegaSpec field space setup independent spanSpec hx gxSpec
  have py := spanCoefficientGraph_properties E model omegaSpec field space setup independent spanSpec hy gySpec
  have pz := spanCoefficientGraph_properties E model omegaSpec field space setup independent spanSpec hz gzSpec
  apply coefficientSum_add E model omegaSpec field.scalarLaws.addGroup field.scalarLaws.addComm
    px.1 py.1 pz.1 ?_ sx sy sz px.2 py.2 pz.2
  intro i v1 v2 v3 hi e1 e2 e3
  exact independentCoefficientGraph_add E model omegaSpec field space setup independent.1 independent.2
    gxSpec gySpec gzSpec sum hi e1 e2 e3

/-- On the span of an independent set, the coefficient-sum function
preserves scalar multiplication. -/
theorem spanCoefficientSum_scale (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval span coefficientMap sumMap scalar x y a b : M}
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
    (scalarIn : E scalar scalars) (scale : StepValue E action scalar x y)
    (edgeA : EdgeSpec E sumMap x a) (edgeB : EdgeSpec E sumMap y b) :
    StepValue E scalarMul scalar a b := by
  obtain ⟨hx, gx, ex, sx⟩ := (sumSpec x a).mp edgeA
  obtain ⟨hy, gy, ey, sy⟩ := (sumSpec y b).mp edgeB
  have gxSpec := ((coeffSpec x gx).mp ex).2
  have gySpec := ((coeffSpec y gy).mp ey).2
  have px := spanCoefficientGraph_properties E model omegaSpec field space setup independent spanSpec hx gxSpec
  have py := spanCoefficientGraph_properties E model omegaSpec field space setup independent spanSpec hy gySpec
  apply coefficientSum_scale E model omegaSpec field.scalarLaws scalarIn px.1 py.1 ?_ sx sy px.2 py.2
  intro i v1 v2 hi e1 e2
  exact independentCoefficientGraph_scale E model omegaSpec field space setup independent.1 independent.2
    scalarIn hi gxSpec gySpec scale e1 e2

/-- Every independent set has a scalar linear functional on its span
that sends each generator to one. -/
theorem exists_spanSumFunctional (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval span : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (spanSpec : ∀ x, E x span ↔ E x vectors ∧ Spanned E w scalars vectors generating zero alphabet eval x) :
    ∃ hom, AdditiveFunctional E span scalars add scalarAdd hom ∧
      (∀ scalar x z value result, E scalar scalars → E x span → StepValue E action scalar x z →
        EdgeSpec E hom x value → EdgeSpec E hom z result → StepValue E scalarMul scalar value result) ∧
      ∀ generator, E generator generating → EdgeSpec E hom generator one := by
  obtain ⟨coeffMap, sumMap, _, sumMapSpec, coeffSpec, sumSpec⟩ :=
    exists_spanCoefficientSum E model omegaSpec field space setup independent spanSpec
  refine ⟨sumMap, ⟨sumMapSpec, ?_⟩, ?_, ?_⟩
  · intro x y z a b c total hx hy sum ex ey ez sumStep
    have sameStep := spanCoefficientSum_add E model omegaSpec field space setup independent spanSpec coeffSpec sumSpec sum ex ey ez
    have group := field.scalarLaws.addGroup
    obtain ⟨p, pp, ep⟩ := sameStep
    obtain ⟨q, qq, eq⟩ := sumStep
    have pq := orderedPair_unique E model qq pp
    subst q
    have opOn := ((realize_mapsTo E ![scalarAdd, scalarSquare, scalars] 0 1 2).mp group.2.2.1).1
    have hp := edge_mem_domain E opOn ep
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![scalarAdd, scalarSquare] 0 1).mp opOn).2 p hp
    exact (unique c ep).trans (unique total eq).symm
  · intro scalar x z value result scalarIn hx scale ex ez
    exact spanCoefficientSum_scale E model omegaSpec field space setup independent spanSpec coeffSpec sumSpec scalarIn scale ex ez
  · intro generator h
    exact spanCoefficientSum_generator_one E model omegaSpec field space setup independent spanSpec coeffSpec sumSpec h

#print axioms exists_spanSumFunctional
#print axioms spanCoefficientSum_scale
#print axioms spanCoefficientGraph_properties
#print axioms spanCoefficientSum_add

end OAI.PartitionConsistency.InternalSpanSumLinearity
