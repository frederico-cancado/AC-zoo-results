import InternalFiniteOwnerSets
import InternalOwnerHartogs

/-! Uniform finite labels for supports meeting earlier disjoint blocks. -/

namespace OAI.PartitionConsistency.InternalSupportBlockLabels

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteOwnerSets InternalOwnerHartogs

variable {M : Type*} (E : M → M → Prop)

/-- A label consists exactly of the indices whose blocks meet a support. -/
def supportBlockLabelValue : Formula 5 :=
  .ex ((edge 2 3 5).conj (.all ((Formula.mem 6 4).iff ((Formula.mem 6 1).conj
    (.ex (.ex ((edge 0 6 7).conj ((Formula.mem 8 7).conj (Formula.mem 8 5)))))))))

theorem realize_supportBlockLabelValue (blocks previous supports item label : M) :
    Realize E (Fin.snoc (Fin.snoc ![blocks, previous, supports] item) label) supportBlockLabelValue ↔
      ∃ support, EdgeSpec E supports item support ∧ ∀ i, E i label ↔ E i previous ∧
        ∃ block c, EdgeSpec E blocks i block ∧ E c block ∧ E c support := by
  simp [supportBlockLabelValue, Realize, realize_edge, iff_def]

/-- Replacement assembles all finite support labels into one function. The
supports may be empty; pairwise disjointness makes each label finite. -/
theorem exists_supportBlockLabels (model : Models E ZF)
    {items previous supports blocks : M}
    (supportGraph : Realize E ![supports, items] (functionOn 0 1))
    (supportFinite : ∀ item support, EdgeSpec E supports item support → Realize E ![support] finiteFormula)
    (disjoint : ∀ i j bi bj c, E i previous → E j previous →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j) :
    ∃ finiteSets labels, (∀ label, E label finiteSets ↔
      (∀ i, E i label → E i previous) ∧ Realize E ![label] finiteFormula) ∧
      Realize E ![labels, items, finiteSets] (mapsTo 0 1 2) ∧
      ∀ item label, EdgeSpec E labels item label ↔ E item items ∧
        ∃ support, EdgeSpec E supports item support ∧ ∀ i, E i label ↔ E i previous ∧
          ∃ block c, EdgeSpec E blocks i block ∧ E c block ∧ E c support := by
  obtain ⟨finiteSets, finiteSpec⟩ := exists_finiteSubsetSet E model previous
  have supportValues := ((realize_functionOn E ![supports, items] 0 1).mp supportGraph).2
  have total (item : M) (hi : E item items) : ∃! label,
      Realize E (Fin.snoc (Fin.snoc ![blocks, previous, supports] item) label) supportBlockLabelValue := by
    obtain ⟨support, supportEdge, uniqueSupport⟩ := supportValues item hi
    obtain ⟨label, _, labelSpec⟩ := finite_indices_meeting_finite_set E model (supportFinite item support supportEdge) disjoint
    refine ⟨label, (realize_supportBlockLabelValue E blocks previous supports item label).mpr
      ⟨support, supportEdge, labelSpec⟩, ?_⟩
    intro other h
    obtain ⟨otherSupport, otherEdge, otherSpec⟩ :=
      (realize_supportBlockLabelValue E blocks previous supports item other).mp h
    have same := (uniqueSupport otherSupport otherEdge).trans (uniqueSupport support supportEdge).symm
    subst otherSupport
    exact model_extensionality E model fun i => (otherSpec i).trans (labelSpec i).symm
  obtain ⟨labels, on, edges⟩ := exists_functionGraph E model supportBlockLabelValue ![blocks, previous, supports] items total
  have spec (item label : M) : EdgeSpec E labels item label ↔ E item items ∧
      ∃ support, EdgeSpec E supports item support ∧ ∀ i, E i label ↔ E i previous ∧
        ∃ block c, EdgeSpec E blocks i block ∧ E c block ∧ E c support := by
    simpa using (realize_edge E ![labels, item, label] 0 1 2).symm.trans
      ((edges item label).trans (and_congr_right fun _ => realize_supportBlockLabelValue E blocks previous supports item label))
  refine ⟨finiteSets, labels, finiteSpec, (realize_mapsTo E ![labels, items, finiteSets] 0 1 2).mpr ⟨on, ?_⟩, spec⟩
  intro item label hi edge
  obtain ⟨_, support, supportEdge, labelSpec⟩ := (spec item label).mp edge
  obtain ⟨met, metFinite, metSpec⟩ := finite_indices_meeting_finite_set E model (supportFinite item support supportEdge) disjoint
  have equal : met = label := model_extensionality E model fun i => (metSpec i).trans (labelSpec i).symm
  refine (finiteSpec label).mpr ⟨fun i h => ((labelSpec i).mp h).1, ?_⟩
  exact equal ▸ metFinite

#print axioms exists_supportBlockLabels

end OAI.PartitionConsistency.InternalSupportBlockLabels
