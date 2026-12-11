import InternalFiberOrdinalRanks
import InternalOmegaBounds
import InternalFiniteRanges
import InternalFiniteOwnerSets

/-!
# Finite ordinal order types

The internal omega is not finite: a map into omega from a finite ordinal has
bounded range. Thus an internally finite ordinal belongs to omega, and the
order type of an internally finite well-order is an internal natural number.
This discharges the finite-order-type assumption in the fiber Hartogs lemma.
-/

namespace OAI.PartitionConsistency.InternalFiniteOrdinalTypes

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteRanges InternalOrdinalBounds InternalOrdinalOrder
open InternalOmegaBounds InternalWellOrderCodes InternalFiberOrdinalRanks InternalHartogs
open InternalFiniteOwnerSets

variable {M : Type*} (E : M → M → Prop)

/-- Any two internal sets satisfying the omega specification are equal. -/
theorem omega_unique (model : Models E ZF) {w w' : M}
    (hw : Realize E ![w] (omega 0)) (hw' : Realize E ![w'] (omega 0)) : w = w' := by
  have wSpec := (realize_omega E ![w] 0).mp hw
  have w'Spec := (realize_omega E ![w'] 0).mp hw'
  exact model_extensionality E model fun x =>
    ⟨fun hx => wSpec.2 w' w'Spec.1 x hx, fun hx => w'Spec.2 w wSpec.1 x hx⟩

/-- Omega is not internally finite, by the finite-range bound. -/
theorem omega_not_finite (model : Models E ZF) {w : M} (hw : Realize E ![w] (omega 0)) :
    ¬ Realize E ![w] finiteFormula := by
  intro finite
  obtain ⟨w', hw', n, hn, f, _, surj⟩ := (realize_finiteFormula E w).mp finite
  have same := omega_unique E model hw' hw
  subst w'
  have onto := (realize_surjection E ![f, n, w] 0 1 2).mp surj
  obtain ⟨bound, boundIn, bounds⟩ := exists_bound_for_omegaMap E model hw hn onto.1
  obtain ⟨i, hi, edge⟩ := onto.2 bound boundIn
  exact mem_irrefl E model bound (bounds i bound hi edge)

/-- Every internally finite ordinal belongs to the model's omega. -/
theorem finiteOrdinal_mem_omega (model : Models E ZF) {w o : M}
    (hw : Realize E ![w] (omega 0)) (ord : Realize E ![o] (ordinal 0))
    (finite : Realize E ![o] finiteFormula) : E o w := by
  have ordW := omega_is_ordinal E model hw
  rcases ordinal_trichotomy E model ord ordW with same | before | after
  · exact (omega_not_finite E model hw (same ▸ finite)).elim
  · exact before
  · have wFinite := finite_of_subset E model finite (fun x hx => ordinal_transitive E ord after hx)
    exact (omega_not_finite E model hw wFinite).elim

/-- The order type of an internally finite well-order belongs to omega. -/
theorem finiteOrderType_mem_omega (model : Models E ZF) {w domain relation o f : M}
    (hw : Realize E ![w] (omega 0)) (finite : Realize E ![domain] finiteFormula)
    (presentation : OrdinalPresentation E domain relation o f) : E o w := by
  have onto := (realize_surjection E ![f, domain, o] 0 1 2).mp presentation.surjection
  have maps := (realize_mapsTo E ![f, domain, o] 0 1 2).mp onto.1
  have range (x : M) : E x o ↔ RangeAt E f domain x := by
    exact ⟨onto.2 x, fun ⟨i, hi, edge⟩ => maps.2 i x hi edge⟩
  have finiteO := finite_image_of_finite_domain E model maps.1 finite range
  exact finiteOrdinal_mem_omega E model hw presentation.ordinal finiteO

/-- A Hartogs ordinal cannot map to labels with all fibers internally finite,
when its Hartogs target is the product of the label set and omega. -/
theorem no_finiteFiberMap_at_hartogs (model : Models E ZF)
    {theta labels labelSet w target : M}
    (hw : Realize E ![w] (omega 0))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (labelMap : Realize E ![labels, theta, labelSet] (mapsTo 0 1 2))
    (product : Realize E ![target, labelSet, w] (cartesian 0 1 2))
    (finiteFibers : ∀ a, E a labelSet → ∃ fiber, Realize E ![fiber] finiteFormula ∧
      ∀ j, E j fiber ↔ E j theta ∧ EdgeSpec E labels j a) : False := by
  apply no_finiteFiberMap_at_hartogs_of_finiteOrderTypes E model hartogs labelMap product finiteFibers
  intro initialSet relation rank g finite presentation
  exact finiteOrderType_mem_omega E model hw finite presentation

/-- Pairwise disjoint proposal blocks cannot yield nonempty owner-set labels
along a Hartogs ordinal when every owner has finite holdings. The owner and
label graphs and their stated specifications are supplied hypotheses. -/
theorem no_ownerSetLabels_at_hartogs (model : Models E ZF)
    {theta labels labelSet w target blocks owner characters : M}
    (hw : Realize E ![w] (omega 0))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (labelMap : Realize E ![labels, theta, labelSet] (mapsTo 0 1 2))
    (product : Realize E ![target, labelSet, w] (cartesian 0 1 2))
    (labelsNonempty : ∀ a, E a labelSet → ∃ b, E b a ∧ E b characters)
    (finiteHoldings : ∀ b, E b characters → ∃ holdings, Realize E ![holdings] finiteFormula ∧
      ∀ c, EdgeSpec E owner c b → E c holdings)
    (labelSpec : ∀ i a, E i theta → EdgeSpec E labels i a →
      ∃ block, EdgeSpec E blocks i block ∧
        ∀ b, E b a ↔ ∃ c, E c block ∧ EdgeSpec E owner c b)
    (disjoint : ∀ i j bi bj c, E i theta → E j theta →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j) : False := by
  apply no_finiteFiberMap_at_hartogs E model hw hartogs labelMap product
  intro a ha
  obtain ⟨b, inA, inCharacters⟩ := labelsNonempty a ha
  obtain ⟨holdings, finite, contains⟩ := finiteHoldings b inCharacters
  exact finite_repeated_ownerSet_indices E model inA finite contains
    (fun i hi edge => labelSpec i a hi edge) disjoint

end OAI.PartitionConsistency.InternalFiniteOrdinalTypes
