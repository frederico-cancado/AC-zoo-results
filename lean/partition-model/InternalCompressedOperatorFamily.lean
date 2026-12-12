import InternalLinearMapComposition
import InternalPointwiseOperations

/-! A uniform family of operators compressed by one internal projection. -/

namespace OAI.PartitionConsistency.InternalCompressedOperatorFamily

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalProjectionLinearity InternalLinearMapComposition InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

private def composedFamilyValue : Formula 5 :=
  .ex ((edge 0 3 5).conj ((mapsTo 4 2 2).conj (.all (.all
    ((edge 4 6 7).iff ((Formula.mem 6 2).conj (.ex ((edge 5 6 8).conj (edge 1 8 7)))))))))

private theorem realize_composedFamilyValue (family projection vectors i result : M) :
    Realize E (Fin.snoc (Fin.snoc ![family, projection, vectors] i) result) composedFamilyValue ↔
      ∃ operator, EdgeSpec E family i operator ∧ Realize E ![result, vectors, vectors] (mapsTo 0 1 2) ∧
        ∀ x y, EdgeSpec E result x y ↔ E x vectors ∧ ∃ middle,
          EdgeSpec E operator x middle ∧ EdgeSpec E projection middle y := by
  simp [composedFamilyValue, Realize, realize_edge, realize_mapsTo, Fin.snoc, Fin.castLT, Fin.castPred, iff_def, and_imp]

/-- Replacement collects all compositions of a linear operator family with
a single linear projection into one internal function. -/
theorem exists_compressedOperatorFamily (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action indices family projection : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (operatorLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (projectionLinear : LinearMapSpec E scalars vectors add action projection) :
    ∃ compressedFamily, Realize E ![compressedFamily, indices] (functionOn 0 1) ∧
      ∀ i compressed, EdgeSpec E compressedFamily i compressed ↔ E i indices ∧
        ∃ operator, EdgeSpec E family i operator ∧ LinearMapSpec E scalars vectors add action compressed ∧
          ∀ x y, EdgeSpec E compressed x y ↔ E x vectors ∧ ∃ middle,
            EdgeSpec E operator x middle ∧ EdgeSpec E projection middle y := by
  have total (i : M) (hi : E i indices) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![family, projection, vectors] i) result) composedFamilyValue := by
    obtain ⟨op, opEdge, uniqueOp⟩ := ((realize_functionOn E ![family, indices] 0 1).mp familyOn).2 i hi
    obtain ⟨result, linear, edges⟩ := exists_composedLinearMap E model space (operatorLinear i op hi opEdge) projectionLinear
    refine ⟨result, (realize_composedFamilyValue E family projection vectors i result).mpr ⟨op, opEdge, linear.1, edges⟩, ?_⟩
    intro other h
    obtain ⟨op', opEdge', otherMap, otherEdges⟩ := (realize_composedFamilyValue E family projection vectors i other).mp h
    have sameOp := uniqueOp op' opEdge'
    subst op'
    apply graph_eq_of_edges E model ((realize_mapsTo E ![other, vectors, vectors] 0 1 2).mp otherMap).1
      ((realize_mapsTo E ![result, vectors, vectors] 0 1 2).mp linear.1).1
    intro x y
    exact (otherEdges x y).trans (edges x y).symm
  obtain ⟨compressedFamily, on, values⟩ := exists_functionGraph E model composedFamilyValue
    ![family, projection, vectors] indices total
  have raw (i result : M) : EdgeSpec E compressedFamily i result ↔ E i indices ∧
      ∃ op, EdgeSpec E family i op ∧ Realize E ![result, vectors, vectors] (mapsTo 0 1 2) ∧
        ∀ x y, EdgeSpec E result x y ↔ E x vectors ∧ ∃ middle,
          EdgeSpec E op x middle ∧ EdgeSpec E projection middle y :=
    (realize_edge E ![compressedFamily, i, result] 0 1 2).symm.trans
      ((values i result).trans (and_congr_right fun _ => realize_composedFamilyValue E family projection vectors i result))
  refine ⟨compressedFamily, on, ?_⟩
  intro i result
  constructor
  · intro edge
    obtain ⟨hi, op, opEdge, resultMap, resultEdges⟩ := (raw i result).mp edge
    obtain ⟨canonical, canonicalLinear, canonicalEdges⟩ :=
      exists_composedLinearMap E model space (operatorLinear i op hi opEdge) projectionLinear
    have same : result = canonical := graph_eq_of_edges E model
      ((realize_mapsTo E ![result, vectors, vectors] 0 1 2).mp resultMap).1
      ((realize_mapsTo E ![canonical, vectors, vectors] 0 1 2).mp canonicalLinear.1).1
      (fun x y => (resultEdges x y).trans (canonicalEdges x y).symm)
    exact ⟨hi, op, opEdge, same.symm ▸ canonicalLinear, resultEdges⟩
  · rintro ⟨hi, op, opEdge, resultLinear, resultEdges⟩
    exact (raw i result).mpr ⟨hi, op, opEdge, resultLinear.1, resultEdges⟩

#print axioms exists_compressedOperatorFamily

end OAI.PartitionConsistency.InternalCompressedOperatorFamily
