import InternalEnumerationReordering
import InternalFiniteUnions
import InternalFiniteOrdinalTypes
import InternalFiniteRanges

/-! Common finite enumerations for two injectively tagged lists. -/

namespace OAI.PartitionConsistency.InternalCommonTagEnumeration

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalEnumerationReordering InternalFiniteSets
open InternalFiniteUnions InternalFiniteRanges InternalFiniteOrdinalTypes InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

/-- An injection whose range is included in that of another injection has
an internally defined injective reindexing into the second domain. -/
theorem exists_matchingInjection (model : Models E ZF) {alphabet leftIndex rightIndex leftGraph rightGraph : M}
    (leftInj : Realize E ![leftGraph, leftIndex, alphabet] (injection 0 1 2))
    (rightInj : Realize E ![rightGraph, rightIndex, alphabet] (injection 0 1 2))
    (subRange : ∀ a, (∃ i, E i leftIndex ∧ EdgeSpec E leftGraph i a) →
      ∃ j, E j rightIndex ∧ EdgeSpec E rightGraph j a) :
    ∃ reindex, Realize E ![reindex, leftIndex, rightIndex] (injection 0 1 2) ∧
      ∀ i j, EdgeSpec E reindex i j ↔ E i leftIndex ∧
        ∃ a, EdgeSpec E leftGraph i a ∧ EdgeSpec E rightGraph j a := by
  have li := (realize_injection E ![leftGraph, leftIndex, alphabet] 0 1 2).mp leftInj
  have ri := (realize_injection E ![rightGraph, rightIndex, alphabet] 0 1 2).mp rightInj
  have lm := (realize_mapsTo E ![leftGraph, leftIndex, alphabet] 0 1 2).mp li.1
  have rm := (realize_mapsTo E ![rightGraph, rightIndex, alphabet] 0 1 2).mp ri.1
  have lt := ((realize_functionOn E ![leftGraph, leftIndex] 0 1).mp lm.1).2
  have rt := ((realize_functionOn E ![rightGraph, rightIndex] 0 1).mp rm.1).2
  have domR {j a : M} (h : EdgeSpec E rightGraph j a) : E j rightIndex := edge_mem_domain E rm.1 h
  have total (i : M) (hi : E i leftIndex) :
      ∃! j, Realize E (Fin.snoc (Fin.snoc ![leftGraph, rightGraph] i) j) matchingValue := by
    obtain ⟨a, ea, ua⟩ := lt i hi
    obtain ⟨j, hj, ej⟩ := subRange a ⟨i, hi, ea⟩
    refine ⟨j, (realize_matchingValue E leftGraph rightGraph i j).mpr ⟨a, ea, ej⟩, ?_⟩
    intro k hk
    obtain ⟨b, eb, ek⟩ := (realize_matchingValue E leftGraph rightGraph i k).mp hk
    have same := (ua b eb).trans (ua a ea).symm
    exact ri.2 k j a (domR ek) hj (same ▸ ek) ej
  obtain ⟨reindex, graph, hEdge⟩ := exists_functionGraph E model matchingValue ![leftGraph, rightGraph] leftIndex total
  have edge (i j : M) : EdgeSpec E reindex i j ↔ E i leftIndex ∧
      ∃ a, EdgeSpec E leftGraph i a ∧ EdgeSpec E rightGraph j a :=
    (realize_edge E ![reindex, i, j] 0 1 2).symm.trans
      ((hEdge i j).trans (and_congr_right fun _ => realize_matchingValue E leftGraph rightGraph i j))
  have maps : Realize E ![reindex, leftIndex, rightIndex] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![reindex, leftIndex, rightIndex] 0 1 2).mpr
      ⟨graph, fun i j _ h => by obtain ⟨_, a, _, ej⟩ := (edge i j).mp h; exact domR ej⟩
  refine ⟨reindex, (realize_injection E ![reindex, leftIndex, rightIndex] 0 1 2).mpr ⟨maps, ?_⟩, edge⟩
  intro i k j hi hk eij ekj
  obtain ⟨_, a, eia, eja⟩ := (edge i j).mp eij
  obtain ⟨_, b, ekb, ejb⟩ := (edge k j).mp ekj
  obtain ⟨v, _, unique⟩ := rt j (domR eja)
  have same := (unique a eja).trans (unique b ejb).symm
  exact li.2 i k a hi hk eia (same.symm ▸ ekb)

/-- Two finite injective tag lists admit one common finite enumeration and
internal injective reindexings preserving the tags. -/
theorem exists_commonTagEnumeration (model : Models E ZF)
    {w basis nA nB tagsA tagsB : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hnA : E nA w) (hnB : E nB w)
    (injA : Realize E ![tagsA, nA, basis] (injection 0 1 2))
    (injB : Realize E ![tagsB, nB, basis] (injection 0 1 2)) :
    ∃ cover n enumeration reindexA reindexB,
      Realize E ![cover] finiteFormula ∧ E n w ∧
      Realize E ![enumeration, n, cover] (injection 0 1 2) ∧
      Realize E ![enumeration, n, cover] (surjection 0 1 2) ∧
      (∀ vector, E vector cover ↔ (∃ i, E i nA ∧ EdgeSpec E tagsA i vector) ∨
        (∃ i, E i nB ∧ EdgeSpec E tagsB i vector)) ∧
      Realize E ![reindexA, nA, n] (injection 0 1 2) ∧
      Realize E ![reindexB, nB, n] (injection 0 1 2) ∧
      (∀ i j, EdgeSpec E reindexA i j ↔ E i nA ∧ ∃ v, EdgeSpec E tagsA i v ∧ EdgeSpec E enumeration j v) ∧
      (∀ i j, EdgeSpec E reindexB i j ↔ E i nB ∧ ∃ v, EdgeSpec E tagsB i v ∧ EdgeSpec E enumeration j v) := by
  have mapA := ((realize_injection E ![tagsA, nA, basis] 0 1 2).mp injA).1
  have mapB := ((realize_injection E ![tagsB, nB, basis] 0 1 2).mp injB).1
  have infoA := (realize_mapsTo E ![tagsA, nA, basis] 0 1 2).mp mapA
  have infoB := (realize_mapsTo E ![tagsB, nB, basis] 0 1 2).mp mapB
  obtain ⟨rangeA, specA⟩ := exists_image E model infoA.1 (fun _ h => h)
  obtain ⟨rangeB, specB⟩ := exists_image E model infoB.1 (fun _ h => h)
  have finiteA := finite_subrange E model omegaSpec hnA infoA.1 (fun v hv => (specA v).mp hv)
  have finiteB := finite_subrange E model omegaSpec hnB infoB.1 (fun v hv => (specB v).mp hv)
  obtain ⟨cover, union⟩ := exists_binaryUnion E model rangeA rangeB
  have finite := finite_union E model finiteA finiteB union
  have coverSpec (v : M) : E v cover ↔ (∃ i, E i nA ∧ EdgeSpec E tagsA i v) ∨
      (∃ i, E i nB ∧ EdgeSpec E tagsB i v) := (union v).trans (or_congr (specA v) (specB v))
  have coverSub (v : M) (hv : E v cover) : E v basis := by
    rcases (coverSpec v).mp hv with ⟨i, hi, edge⟩ | ⟨i, hi, edge⟩
    · exact infoA.2 i v hi edge
    · exact infoB.2 i v hi edge
  obtain ⟨w', omega', n, hn, enumeration, enInj, enSurj⟩ := (realize_finiteFormula E cover).mp finite
  have eqW := omega_unique E model omega' omegaSpec
  subst w'
  have enInfo := (realize_injection E ![enumeration, n, cover] 0 1 2).mp enInj
  have enMap := (realize_mapsTo E ![enumeration, n, cover] 0 1 2).mp enInfo.1
  have enBasis : Realize E ![enumeration, n, basis] (injection 0 1 2) :=
    (realize_injection E ![enumeration, n, basis] 0 1 2).mpr
      ⟨(realize_mapsTo E ![enumeration, n, basis] 0 1 2).mpr
        ⟨enMap.1, fun i v hi ev => coverSub v (enMap.2 i v hi ev)⟩, enInfo.2⟩
  have onto := (realize_surjection E ![enumeration, n, cover] 0 1 2).mp enSurj
  obtain ⟨reindexA, ra, raEdges⟩ := exists_matchingInjection E model injA enBasis (by
    intro v hv
    exact onto.2 v ((coverSpec v).mpr (.inl hv)))
  obtain ⟨reindexB, rb, rbEdges⟩ := exists_matchingInjection E model injB enBasis (by
    intro v hv
    exact onto.2 v ((coverSpec v).mpr (.inr hv)))
  exact ⟨cover, n, enumeration, reindexA, reindexB, finite, hn, enInj, enSurj, coverSpec, ra, rb, raEdges, rbEdges⟩

#print axioms exists_commonTagEnumeration

end OAI.PartitionConsistency.InternalCommonTagEnumeration
