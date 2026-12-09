import InternalCopiedPart
import InternalSliceInjections
import InternalWellorderedPart

/-!
# Partition of an internal ordinal-product image

An internal ordinal-product presentation and the generator hypotheses yield
two disjoint parts. The copied part is the generator times a subset of the
presentation ordinal. The other part injects into a product of two ordinals.
-/

namespace OAI.PartitionConsistency.InternalNormalFormParts

open Formula SetLanguage InternalGraphs InternalSlices InternalSliceCandidates
open InternalCopiedPart InternalSliceInjections InternalWellorderedPart

variable {M : Type*} (E : M → M → Prop)

theorem exists_normalFormParts (model : Models E ZF) {f A X eta C : M}
    (hChoice : Realize E Fin.elim0 ACwo) (hOrd : Realize E ![eta] (ordinal 0))
    (hImages : Realize E ![A] homogeneousImages)
    (hCart : Realize E ![C, A, eta] (cartesian 0 1 2))
    (hSurj : Realize E ![f, C, X] (surjection 0 1 2)) :
    ∃ J Y W P Q bound b g,
      (∀ i, E i J → E i eta) ∧ (∀ x, E x X ↔ E x Y ∨ E x W) ∧
      (∀ x, E x Y → ¬ E x W) ∧ Realize E ![P, A, J] (cartesian 0 1 2) ∧
      Realize E ![b, P, Y] (surjection 0 1 2) ∧ Realize E ![b, P, Y] (injection 0 1 2) ∧
      Realize E ![bound] (ordinal 0) ∧ Realize E ![Q, eta, bound] (cartesian 0 1 2) ∧
      Realize E ![g, W, Q] (injection 0 1 2) := by
  classical
  obtain ⟨family, hFamily, hFamilyEdge⟩ := exists_sliceFamily E model f A X eta
  have spec (i T : M) (hT : EdgeSpec E family i T) :
      ∀ x, E x T ↔ E x X ∧ FirstHit E f A i x := ((hFamilyEdge i T).mp hT).2
  obtain ⟨J, Y, P, b, indices, copied, product, surj, inj⟩ := exists_copiedPart E model
    hChoice hOrd hImages hCart hSurj hFamily spec
  obtain ⟨good, ordinals, bound, selection, goodSpec, hOrdinals, hBound, graph, contains, selects⟩ :=
    exists_boundedSliceInjectionGraph E model hChoice hOrd hFamily
      (fun i T hT x hx => ((spec i T hT x).mp hx).1)
  have subsetGood (i : M) (hi : E i good) : E i eta := ((goodSpec i).mp hi).1
  obtain ⟨W, Q, g, other, hQ, injOther, _⟩ := exists_wellorderedPartInjection E model
    hOrd hFamily spec subsetGood hOrdinals contains graph selects
  have lookup := ((realize_functionOn E ![family, eta] 0 1).mp hFamily).2
  refine ⟨J, Y, W, P, Q, bound, b, g, fun i hi => ((indices i).mp hi).1,
    fun x => ⟨?_, ?_⟩, ?_, product, surj, inj, hBound, hQ, injOther⟩
  · intro hx
    obtain ⟨i, ⟨hi, first⟩, _⟩ := existsUnique_firstHit E model hOrd hCart hSurj hx
    obtain ⟨T, edgeT, _⟩ := lookup i hi
    by_cases ho : Realize E ![T] (wellorderable 0)
    · exact .inr ((other x).mpr ⟨hx, i, (goodSpec i).mpr ⟨hi, T, edgeT, ho⟩, first⟩)
    · have isCopy : Copy E T := ⟨⟨x, (spec i T edgeT x).mpr ⟨hx, first⟩⟩, ho⟩
      exact .inl ((copied x).mpr ⟨hx, i, (indices i).mpr ⟨hi, T, edgeT, isCopy⟩, first⟩)
  · exact fun h => h.elim (fun hy => ((copied x).mp hy).1) (fun hw => ((other x).mp hw).1)
  · intro x hxY hxW
    obtain ⟨hx, i, hi, firstI⟩ := (copied x).mp hxY
    obtain ⟨_, j, hj, firstJ⟩ := (other x).mp hxW
    obtain ⟨hiEta, T, hT, notWO⟩ := (indices i).mp hi
    obtain ⟨hjEta, U, hU, isWO⟩ := (goodSpec j).mp hj
    obtain ⟨k, _, unique⟩ := existsUnique_firstHit E model hOrd hCart hSurj hx
    have same := (unique j ⟨hjEta, firstJ⟩).trans (unique i ⟨hiEta, firstI⟩).symm
    subst j
    obtain ⟨v, _, sameValue⟩ := lookup i hiEta
    have sameSlice := (sameValue U hU).trans (sameValue T hT).symm
    exact notWO.2 (sameSlice ▸ isWO)

end OAI.PartitionConsistency.InternalNormalFormParts
