import InternalSupportBlockLabels
import InternalFiniteOrdinalTypes

/-! Finite-fiber labels inject their ordinal domain into labels times omega. -/

namespace OAI.PartitionConsistency.InternalSupportLabelRanks

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalOrdinalOrder InternalOrdinalBounds InternalFiberPrefixes InternalFiberOrdinalRanks
open InternalFiniteFiberRanks InternalFiniteOrdinalTypes

variable {M : Type*} (E : M → M → Prop)

/-- Rank each ordinal index inside its finite label fiber. This works for an
arbitrary ordinal and does not assume it is a Hartogs ordinal. -/
theorem exists_finiteFiberInjection (model : Models E ZF)
    {theta labels labelSet w target : M}
    (hw : Realize E ![w] (omega 0))
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (labelMap : Realize E ![labels, theta, labelSet] (mapsTo 0 1 2))
    (product : Realize E ![target, labelSet, w] (cartesian 0 1 2))
    (finiteFibers : ∀ a, E a labelSet → ∃ fiber, Realize E ![fiber] finiteFormula ∧
      ∀ j, E j fiber ↔ E j theta ∧ EdgeSpec E labels j a) :
    ∃ f, Realize E ![f, theta, target] (injection 0 1 2) := by
  have map := (realize_mapsTo E ![labels, theta, labelSet] 0 1 2).mp labelMap
  obtain ⟨prefixes, relation, ranks, prefixGraph, rankGraph, prefixSpec, rel, rankSpec⟩ :=
    exists_fiberOrdinalRanks E model ordinalTheta
  have total (i : M) (hi : E i theta) :
      ∃! rank, Realize E (Fin.snoc (Fin.snoc ![prefixes, relation] i) rank) fiberOrderRank := by
    obtain ⟨rank, edge, unique⟩ := ((realize_functionOn E ![ranks, theta] 0 1).mp rankGraph).2 i hi
    refine ⟨rank, (realize_fiberOrderRank E prefixes relation i rank).mpr ((rankSpec i rank).mp edge).2, ?_⟩
    intro other ho
    exact unique other ((rankSpec i other).mpr ⟨hi, (realize_fiberOrderRank E prefixes relation i other).mp ho⟩)
  have bounded (i rank : M) (hi : E i theta)
      (hr : Realize E (Fin.snoc (Fin.snoc ![prefixes, relation] i) rank) fiberOrderRank) : E rank w := by
    obtain ⟨initialSet, g, edge, presentation⟩ := (realize_fiberOrderRank E prefixes relation i rank).mp hr
    obtain ⟨a, la, _⟩ := ((realize_functionOn E ![labels, theta] 0 1).mp map.1).2 i hi
    obtain ⟨fiber, finite, fiberSpec⟩ := finiteFibers a (map.2 i a hi la)
    have prefixFinite := prefix_finite_of_finiteFiber E model prefixSpec map.1 edge la finite fiberSpec ordinalTheta
    exact finiteOrderType_mem_omega E model hw prefixFinite presentation
  have strict (i j a ki kj : M) (hi : E i theta) (hj : E j theta) (before : E i j)
      (li : EdgeSpec E labels i a) (lj : EdgeSpec E labels j a)
      (kiRank : Realize E (Fin.snoc (Fin.snoc ![prefixes, relation] i) ki) fiberOrderRank)
      (kjRank : Realize E (Fin.snoc (Fin.snoc ![prefixes, relation] j) kj) fiberOrderRank) : E ki kj := by
    exact fiberOrdinalRank_strict E model ordinalTheta map.1 prefixSpec rel rankSpec before li lj
      ((rankSpec i ki).mpr ⟨hi, (realize_fiberOrderRank E prefixes relation i ki).mp kiRank⟩)
      ((rankSpec j kj).mpr ⟨hj, (realize_fiberOrderRank E prefixes relation j kj).mp kjRank⟩)
  obtain ⟨f, inj, _⟩ := exists_fiberRankInjection E model fiberOrderRank ![prefixes, relation]
    ordinalTheta labelMap product total bounded strict
  exact ⟨f, inj⟩


/-- If the ordinal cannot inject into the label-rank product, at least one
label fiber fails to be finite in the exact internal sense. -/
theorem no_finiteFibers_of_no_injection (model : Models E ZF)
    {theta labels labelSet w target : M}
    (hw : Realize E ![w] (omega 0))
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (labelMap : Realize E ![labels, theta, labelSet] (mapsTo 0 1 2))
    (product : Realize E ![target, labelSet, w] (cartesian 0 1 2))
    (obstruction : ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2)) :
    ¬ ∀ a, E a labelSet → ∃ fiber, Realize E ![fiber] finiteFormula ∧
      ∀ j, E j fiber ↔ E j theta ∧ EdgeSpec E labels j a := by
  intro finiteFibers
  exact obstruction (exists_finiteFiberInjection E model hw ordinalTheta labelMap product finiteFibers)

#print axioms exists_finiteFiberInjection
#print axioms no_finiteFibers_of_no_injection

end OAI.PartitionConsistency.InternalSupportLabelRanks
