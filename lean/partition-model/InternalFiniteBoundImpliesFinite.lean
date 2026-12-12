import InternalFiniteRanges

/-! Bounded finite injections force internal finiteness in ZF. -/

namespace OAI.PartitionConsistency.InternalFiniteBoundImpliesFinite

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteRanges InternalOmegaInduction

variable {M : Type*} (E : M → M → Prop)

private def injectionClaim : Formula 2 := .ex (injection 2 1 0)

private theorem realize_injectionClaim (set length : M) :
    Realize E (Fin.snoc ![set] length) injectionClaim ↔
      ∃ f, Realize E ![f, length, set] (injection 0 1 2) := by
  simp [injectionClaim, Realize, realize_injection, realize_mapsTo]

/-- Every internally infinite set admits an injection from each internal
finite ordinal. No infinite choice function is constructed or assumed. -/
theorem infinite_has_each_finite_injection (model : Models E ZF) {w set : M}
    (omegaSpec : Realize E ![w] (omega 0)) (infinite : ¬ Realize E ![set] finiteFormula) :
    ∀ n, E n w → ∃ f, Realize E ![f, n, set] (injection 0 1 2) := by
  have all := omega_induction E model omegaSpec injectionClaim ![set] (by
    intro empty _ emptySpec
    apply (realize_injectionClaim E set empty).mpr
    have on : Realize E ![empty, empty] (functionOn 0 1) :=
      (realize_functionOn E ![empty, empty] 0 1).mpr
        ⟨fun i hi => (emptySpec i hi).elim, fun i hi => (emptySpec i hi).elim⟩
    have maps : Realize E ![empty, empty, set] (mapsTo 0 1 2) :=
      (realize_mapsTo E ![empty, empty, set] 0 1 2).mpr
        ⟨on, fun i _ hi _ => (emptySpec i hi).elim⟩
    exact ⟨empty, (realize_injection E ![empty, empty, set] 0 1 2).mpr
      ⟨maps, fun i _ _ hi _ _ _ => (emptySpec i hi).elim⟩⟩) (by
    intro i j hi _ succ ih
    apply (realize_injectionClaim E set j).mpr
    obtain ⟨f, finj⟩ := (realize_injectionClaim E set i).mp ih
    have fInfo := (realize_injection E ![f, i, set] 0 1 2).mp finj
    have fMap := (realize_mapsTo E ![f, i, set] 0 1 2).mp fInfo.1
    obtain ⟨range, rangeSpec⟩ := exists_image E model fMap.1 (fun _ h => h)
    have finiteRange := finite_subrange E model omegaSpec hi fMap.1 (fun x hx => (rangeSpec x).mp hx)
    have fresh : ∃ x, E x set ∧ ¬ E x range := by
      classical
      by_contra absent
      apply infinite
      apply finite_of_subset E model finiteRange
      intro x hx
      by_contra notRange
      exact absent ⟨x, hx, notRange⟩
    obtain ⟨x, xIn, xFresh⟩ := fresh
    obtain ⟨g, gOn, gEdges⟩ := exists_extendedGraph E model fMap.1 (mem_irrefl E model i) succ
    have gMap : Realize E ![g, j, set] (mapsTo 0 1 2) := by
      refine (realize_mapsTo E ![g, j, set] 0 1 2).mpr ⟨gOn, ?_⟩
      intro k y hk edge
      rcases (gEdges k y).mp edge with ⟨_, rfl⟩ | ⟨old, oldEdge⟩
      · exact xIn
      · exact fMap.2 k y old oldEdge
    refine ⟨g, (realize_injection E ![g, j, set] 0 1 2).mpr ⟨gMap, ?_⟩⟩
    intro a b y ha hb ea eb
    rcases (gEdges a y).mp ea with ⟨ea, ey⟩ | ⟨aOld, aEdge⟩ <;>
      rcases (gEdges b y).mp eb with ⟨eb, ey'⟩ | ⟨bOld, bEdge⟩
    · exact ea.trans eb.symm
    · subst y
      exact (xFresh ((rangeSpec x).mpr ⟨b, bOld, bEdge⟩)).elim
    · subst y
      exact (xFresh ((rangeSpec x).mpr ⟨a, aOld, aEdge⟩)).elim
    · exact fInfo.2 a b y aOld bOld aEdge bEdge)
  intro n hn
  exact (realize_injectionClaim E set n).mp (all n hn)

/-- If one internal finite ordinal does not inject into a set, the set is
internally finite. -/
theorem finite_of_no_finite_injection (model : Models E ZF) {w n set : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (bound : ¬ ∃ f, Realize E ![f, n, set] (injection 0 1 2)) :
    Realize E ![set] finiteFormula := by
  classical
  by_contra infinite
  exact bound (infinite_has_each_finite_injection E model omegaSpec infinite n hn)

#print axioms infinite_has_each_finite_injection
#print axioms finite_of_no_finite_injection

end OAI.PartitionConsistency.InternalFiniteBoundImpliesFinite
