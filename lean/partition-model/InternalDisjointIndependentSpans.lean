import InternalIndependentPivotDisjoint
import InternalCanonicalSpanRows

/-! Disjoint parts of an independent family have disjoint spans. -/

namespace OAI.PartitionConsistency.InternalDisjointIndependentSpans

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalFunctionVectorSpace InternalLinearBasis InternalIndependentSubsets InternalLinearSpan
open InternalBasisCoordinates InternalIndependentSpanCoordinates InternalBasisSpanSupport InternalBasisNonzero
open InternalBasisCoefficientGraph InternalCombinationCodeUnique InternalBasisCoordinateUniqueness
open InternalFunctionSpaces InternalCanonicalSpanRows InternalCanonicalPivotCoordinates

variable {M : Type*} (E : M → M → Prop)

/-- If two subsets of an independent family are disjoint, a vector lying in
both of their internal finite spans is zero. No choice of bases is used. -/
theorem independent_disjoint_spans_intersect_zero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval left right vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (leftSub : ∀ v, E v left → E v generating)
    (rightSub : ∀ v, E v right → E v generating)
    (disjoint : ∀ v, E v left → E v right → False)
    (leftSpan : Spanned E w scalars vectors left zero alphabet eval vector)
    (rightSpan : Spanned E w scalars vectors right zero alphabet eval vector) : vector = zero := by
  classical
  obtain ⟨code, coefficients, combination, fold⟩ := leftSpan
  have combFull := combination_mono E leftSub combination
  obtain ⟨graph, ⟨graphSpec, _, _⟩, _⟩ :=
    existsUnique_spanCoefficientGraph E model omegaSpec field space setup independent
      ⟨code, coefficients, combFull, fold⟩
  have leftSupport := spanned_independent_supported E model omegaSpec field space setup independent leftSub graphSpec
    ⟨code, coefficients, combination, fold⟩
  have rightSupport := spanned_independent_supported E model omegaSpec field space setup independent rightSub graphSpec rightSpan
  have allZero (i a : M) (edge : EdgeSpec E coefficients i a) : a = scalarZero := by
    by_contra ne
    obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩ := combFull
    have coeffInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
    have tagInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
      ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
    have hi := edge_mem_domain E coeffInfo.1 edge
    obtain ⟨v, tag, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagInfo.1).2 i hi
    have vIn := tagInfo.2 i v hi tag
    obtain ⟨assigned, _, _, assignment⟩ :=
      exists_coefficientAssignment E model omegaSpec hn field.scalarLaws.addGroup.1 tagsInj coeffMap
    have assignedSpec : CombinationGraph E w scalars generating scalarZero alphabet code assigned :=
      ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩
    obtain ⟨graphCode, graphCombination, graphFold⟩ := graphSpec
    have same := basisCombinationGraph_unique_of_independent E model omegaSpec field space setup independent.1 independent.2
      graphCombination assignedSpec graphFold fold
    have graphEdge : EdgeSpec E graph v a := same.symm ▸ (assignment.2 v a).mpr ⟨vIn, .inl ⟨i, tag, edge⟩⟩
    exact disjoint v (leftSupport v a vIn graphEdge ne) (rightSupport v a vIn graphEdge ne)
  exact combination_allZero_value E model omegaSpec field space setup combination fold allZero

/-- Canonical rows associated with distinct exact-support fibers cannot
coincide: they are nonzero and lie in disjoint spans of the original
independent family. -/
theorem canonical_rows_distinct_supports_disjoint (model : Models E ZF)
    {w domain scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval relation leftSupport rightSupport leftGroup rightGroup leftRows rightRows row : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (zeroValues : ∀ x y, EdgeSpec E zero x y ↔ E x domain ∧ y = scalarZero)
    (leftGroupSpec : ∀ v, E v leftGroup ↔ E v generating ∧ SupportSpec E domain scalarZero v leftSupport)
    (rightGroupSpec : ∀ v, E v rightGroup ↔ E v generating ∧ SupportSpec E domain scalarZero v rightSupport)
    (different : leftSupport ≠ rightSupport)
    (leftCanonical : CanonicalSpanRows E w scalars vectors leftGroup scalarZero zero alphabet eval domain relation one leftRows)
    (rightCanonical : CanonicalSpanRows E w scalars vectors rightGroup scalarZero zero alphabet eval domain relation one rightRows)
    (leftIn : E row leftRows) (rightIn : E row rightRows) : False := by
  obtain ⟨leftSpan, leftPivots, leftSpanSpec, _, leftRowSpec⟩ := leftCanonical
  obtain ⟨rightSpan, rightPivots, rightSpanSpec, _, rightRowSpec⟩ := rightCanonical
  obtain ⟨p, hp, leftRow⟩ := (leftRowSpec row).mp leftIn
  obtain ⟨_, _, rightRow⟩ := (rightRowSpec row).mp rightIn
  have groupsDisjoint (v : M) (vl : E v leftGroup) (vr : E v rightGroup) : False := by
    have l := ((leftGroupSpec v).mp vl).2
    have r := ((rightGroupSpec v).mp vr).2
    apply different
    exact model_extensionality E model fun x => (l x).trans (r x).symm
  have rowZero := independent_disjoint_spans_intersect_zero E model omegaSpec field space setup independent
    (fun v hv => ((leftGroupSpec v).mp hv).1) (fun v hv => ((rightGroupSpec v).mp hv).1) groupsDisjoint
    ((leftSpanSpec row).mp leftRow.1).2 ((rightSpanSpec row).mp rightRow.1).2
  have edge : EdgeSpec E row p one := (leftRow.2 p one hp).mpr (.inl ⟨rfl, rfl⟩)
  have oneZero : one = scalarZero := ((zeroValues p one).mp (rowZero ▸ edge)).2
  exact field.distinct oneZero.symm

#print axioms canonical_rows_distinct_supports_disjoint

#print axioms independent_disjoint_spans_intersect_zero

end OAI.PartitionConsistency.InternalDisjointIndependentSpans
