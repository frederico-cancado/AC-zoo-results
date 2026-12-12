import InternalDisjointIndependentSpans
import InternalIndexedSpanReplacement

/-! Recovering the original support index of each canonical replacement row. -/

namespace OAI.PartitionConsistency.InternalCanonicalRowSupportMap

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalIndependentSubsets
open InternalCanonicalSpanRows InternalDisjointIndependentSpans

variable {M : Type*} (E : M → M → Prop)

private def rowSupport : Formula 3 := .ex ((edge 0 2 3).conj (Formula.mem 1 3))

private theorem realize_rowSupport (replacements row support : M) :
    Realize E ![replacements, row, support] rowSupport ↔
      ∃ rows, EdgeSpec E replacements support rows ∧ E row rows := by
  simp only [rowSupport, Realize, realize_edge]
  rfl

/-- Each row in the union of the canonical rows uniquely determines its
original support group. Replacement collects this assignment internally. -/
theorem exists_canonicalRowSupportMap (model : Models E ZF)
    {w domain scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval relation supports groups replacements unionRows : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (zeroValues : ∀ x y, EdgeSpec E zero x y ↔ E x domain ∧ y = scalarZero)
    (groupsOn : Realize E ![groups, supports] (functionOn 0 1))
    (replacementsOn : Realize E ![replacements, supports] (functionOn 0 1))
    (groupEdges : ∀ d group, EdgeSpec E groups d group → ∀ v,
      E v group ↔ E v generating ∧ SupportSpec E domain scalarZero v d)
    (canonical : ∀ d group rows, E d supports → EdgeSpec E groups d group → EdgeSpec E replacements d rows →
      CanonicalSpanRows E w scalars vectors group scalarZero zero alphabet eval domain relation one rows)
    (unionSpec : ∀ row, E row unionRows ↔ ∃ d rows, E d supports ∧ EdgeSpec E replacements d rows ∧ E row rows) :
    ∃ supportMap, Realize E ![supportMap, unionRows, supports] (mapsTo 0 1 2) ∧
      ∀ row d, EdgeSpec E supportMap row d ↔ E row unionRows ∧ E d supports ∧
        ∃ rows, EdgeSpec E replacements d rows ∧ E row rows := by
  have uniqueSupport (row d e leftRows rightRows : M)
      (hd : E d supports) (he : E e supports)
      (leftEdge : EdgeSpec E replacements d leftRows) (rightEdge : EdgeSpec E replacements e rightRows)
      (hl : E row leftRows) (hr : E row rightRows) : d = e := by
    classical
    by_contra different
    obtain ⟨leftGroup, leftGroupEdge, _⟩ := ((realize_functionOn E ![groups, supports] 0 1).mp groupsOn).2 d hd
    obtain ⟨rightGroup, rightGroupEdge, _⟩ := ((realize_functionOn E ![groups, supports] 0 1).mp groupsOn).2 e he
    exact canonical_rows_distinct_supports_disjoint E model omegaSpec field space setup independent zeroValues
      (groupEdges d leftGroup leftGroupEdge) (groupEdges e rightGroup rightGroupEdge) different
      (canonical d leftGroup leftRows hd leftGroupEdge leftEdge)
      (canonical e rightGroup rightRows he rightGroupEdge rightEdge) hl hr
  have env (row d : M) : Fin.snoc (Fin.snoc ![replacements] row) d = ![replacements, row, d] := by
    funext i; fin_cases i <;> rfl
  have total (row : M) (hrow : E row unionRows) :
      ∃! d, Realize E (Fin.snoc (Fin.snoc ![replacements] row) d) rowSupport := by
    obtain ⟨d, rows, hd, edge, hr⟩ := (unionSpec row).mp hrow
    refine ⟨d, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc ![replacements] row) d) rowSupport
      rw [env]
      exact (realize_rowSupport E replacements row d).mpr ⟨rows, edge, hr⟩
    · intro other otherSpec
      rw [env] at otherSpec
      obtain ⟨otherRows, otherEdge, otherIn⟩ := (realize_rowSupport E replacements row other).mp otherSpec
      have otherInDomain : E other supports := InternalWordInduction.edge_mem_domain E replacementsOn otherEdge
      exact uniqueSupport row other d otherRows rows otherInDomain hd otherEdge edge otherIn hr
  obtain ⟨supportMap, mapOn, raw⟩ := exists_functionGraph E model rowSupport ![replacements] unionRows total
  have edges (row d : M) : EdgeSpec E supportMap row d ↔ E row unionRows ∧
      ∃ rows, EdgeSpec E replacements d rows ∧ E row rows :=
    by
      have h := raw row d
      rw [env] at h
      exact (realize_edge E ![supportMap, row, d] 0 1 2).symm.trans
        (h.trans (and_congr_right fun _ => realize_rowSupport E replacements row d))
  have maps : Realize E ![supportMap, unionRows, supports] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![supportMap, unionRows, supports] 0 1 2).mpr ⟨mapOn, ?_⟩
    intro row d _ edge
    obtain ⟨_, rows, re, _⟩ := (edges row d).mp edge
    exact InternalWordInduction.edge_mem_domain E replacementsOn re
  refine ⟨supportMap, maps, fun row d => ?_⟩
  rw [edges row d]
  constructor
  · rintro ⟨hr, rows, re, hrow⟩
    exact ⟨hr, InternalWordInduction.edge_mem_domain E replacementsOn re, rows, re, hrow⟩
  · rintro ⟨hr, _, rows, re, hrow⟩
    exact ⟨hr, rows, re, hrow⟩

#print axioms exists_canonicalRowSupportMap

end OAI.PartitionConsistency.InternalCanonicalRowSupportMap
