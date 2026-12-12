import InternalSortedFiniteSubsets
import InternalSubsetLexOrder
import InternalCodedSections

/-! Canonical increasing enumerations of finite supports in linear orders. -/

namespace OAI.PartitionConsistency.InternalFiniteLinearSortedSupports

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFiniteRanges InternalFiniteLinearOrder InternalWellOrderCodes
open InternalSortedFiniteSubsets InternalSubsetLexOrder InternalCodedSections

variable {M : Type*} (E : M → M → Prop)

/-- The restriction of a linear order to an internally finite set is an
internal well-order, even if the ambient linear order is not a well-order. -/
theorem finite_linear_restriction_wellOrder (model : Models E ZF) {carrier relation subset : M}
    (linear : LinearOn E relation carrier) (finite : Realize E ![subset] finiteFormula)
    (sub : ∀ x, E x subset → E x carrier) : WellOrderCode E subset relation := by
  refine ⟨fun x hx => linear.1 x (sub x hx),
    fun x y z hx hy hz => linear.2.1 x y z (sub x hx) (sub y hy) (sub z hz),
    fun x y hx hy => linear.2.2 x y (sub x hx) (sub y hy), ?_⟩
  intro selected selectedSub inhabited
  have selectedFinite := finite_of_subset E model finite selectedSub
  have selectedCarrier (x : M) (hx : E x selected) : E x carrier := sub x (selectedSub x hx)
  obtain ⟨least, leastSpec, _⟩ := finite_set_has_unique_least E model selectedFinite selectedCarrier linear inhabited
  refine ⟨least, leastSpec.1, fun y hy before => ?_⟩
  rcases leastSpec.2 y hy with equal | after
  · subst y
    exact linear.1 least (selectedCarrier least leastSpec.1) before
  · exact linear.1 least (selectedCarrier least leastSpec.1)
      (linear.2.1 least y least (selectedCarrier least leastSpec.1) (selectedCarrier y hy)
        (selectedCarrier least leastSpec.1) after before)

/-- Every finite subset of an internal linear order has one canonical
increasing finite enumeration. -/
theorem exists_unique_linearSortedCode (model : Models E ZF) {w carrier relation subset : M}
    (omegaSpec : Realize E ![w] (omega 0)) (linear : LinearOn E relation carrier)
    (finite : Realize E ![subset] finiteFormula) (sub : ∀ x, E x subset → E x carrier) :
    ∃! code, SortedCode E w relation subset code := by
  have restricted := finite_linear_restriction_wellOrder E model linear finite sub
  exact exists_unique_sortedCode E model omegaSpec restricted (fun _ h => h) finite

/-- Replacement constructs all the canonical sorted enumerations for an
internal family of finite subsets of a linearly ordered carrier. -/
theorem exists_linearSortedSupportCodes (model : Models E ZF) {w carrier relation family : M}
    (omegaSpec : Realize E ![w] (omega 0)) (linear : LinearOn E relation carrier)
    (familySpec : ∀ s, E s family → Realize E ![s] finiteFormula ∧ ∀ x, E x s → E x carrier) :
    ∃ codes, Realize E ![codes, family] (functionOn 0 1) ∧
      ∀ s code, EdgeSpec E codes s code ↔ E s family ∧ SortedCode E w relation s code := by
  have total (s : M) (hs : E s family) :
      ∃! code, Realize E (Fin.snoc (Fin.snoc ![w, relation] s) code) sortedCode := by
    obtain ⟨finite, sub⟩ := familySpec s hs
    obtain ⟨code, spec, unique⟩ := exists_unique_linearSortedCode E model omegaSpec linear finite sub
    exact ⟨code, (realize_sortedCode E w relation s code).mpr spec,
      fun other h => unique other ((realize_sortedCode E w relation s other).mp h)⟩
  obtain ⟨codes, on, edges⟩ := exists_functionGraph E model sortedCode ![w, relation] family total
  exact ⟨codes, on, fun s code =>
    (realize_edge E ![codes, s, code] 0 1 2).symm.trans
      ((edges s code).trans (and_congr_right fun _ => realize_sortedCode E w relation s code))⟩

/-- A carrier coded by an ordinal powerset admits a linear order and a
uniform sorted enumeration for every supplied finite support. -/
theorem codedDomain_has_sortedSupportCodes (model : Models E ZF) {w domain family : M}
    (omegaSpec : Realize E ![w] (omega 0)) (coded : CodedByOrdinalPowerset E domain)
    (familySpec : ∀ s, E s family → Realize E ![s] finiteFormula ∧ ∀ x, E x s → E x domain) :
    ∃ relation codes, LinearOn E relation domain ∧ Realize E ![codes, family] (functionOn 0 1) ∧
      ∀ s code, EdgeSpec E codes s code ↔ E s family ∧ SortedCode E w relation s code := by
  obtain ⟨ordinal, power, graph, ord, powerSpec, embedding⟩ := coded
  obtain ⟨relation, linear⟩ := exists_order_of_subsetEmbedding E model ord powerSpec embedding
  obtain ⟨codes, on, edges⟩ := exists_linearSortedSupportCodes E model omegaSpec linear familySpec
  exact ⟨relation, codes, linear, on, edges⟩

#print axioms finite_linear_restriction_wellOrder
#print axioms exists_unique_linearSortedCode
#print axioms exists_linearSortedSupportCodes
#print axioms codedDomain_has_sortedSupportCodes

end OAI.PartitionConsistency.InternalFiniteLinearSortedSupports
