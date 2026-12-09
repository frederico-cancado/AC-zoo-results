import InternalOrderTypes
import InternalCardinalNormalForm
import InternalFinitePreimages

/-!
# The ordinal normal form under the homogeneous-generator hypotheses

The copied indices have the order they inherit from the presentation ordinal.
The well-orderable remainder inherits the order of the lexicographic product
into which it injects. Internal order types provide the two ordinal parameters.
-/

namespace OAI.PartitionConsistency.InternalHomogeneousNormalForm

open Formula SetLanguage InternalSlices InternalNormalFormParts
open InternalOrderTypes InternalCardinalNormalForm InternalFinitePreimages

variable {M : Type*} (E : M → M → Prop)

theorem exists_cardinalForm (model : Models E ZF) {A l r : M}
    (hChoice : Realize E Fin.elim0 ACwo)
    (hProducts : Realize E ![A] ordinalProductImages)
    (hImages : Realize E ![A] homogeneousImages) (tags : l ≠ r) (X : M) :
    ∃ alpha beta, Realize E ![alpha] (ordinal 0) ∧ Realize E ![beta] (ordinal 0) ∧
      CardinalForm E A l r X alpha beta := by
  classical
  by_cases nonempty : ∃ x, E x X
  · obtain ⟨eta, hEta, C, hC, f, onto⟩ := (realize_ordinalProductImages E A).mp hProducts X nonempty
    obtain ⟨J, Y, W, P, Q, bound, first, second, sub, cover, disjoint, prod, hFirst, iFirst, hBound, hQ, inj⟩ :=
      exists_normalFormParts E model hChoice hEta hImages hC onto
    obtain ⟨alpha, g, hAlpha, iG, sG⟩ := exists_ordinalEnumeration_of_subset E model hEta sub
    obtain ⟨beta, h, hBeta, iH, sH⟩ := exists_ordinalEnumeration_of_productInjection E model hEta hBound hQ inj
    exact ⟨alpha, beta, hAlpha, hBeta,
      cardinalForm_of_parts E model tags cover disjoint prod iFirst hFirst iG sG iH sH⟩
  · have empty : InternalAntichains.EmptySpec E X := fun x hx => nonempty ⟨x, hx⟩
    have hX := empty_is_ordinal E model empty
    exact ⟨X, X, hX, hX, cardinalForm_empty E model empty⟩

end OAI.PartitionConsistency.InternalHomogeneousNormalForm
