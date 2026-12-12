import InternalFiniteTranspositions

/-! Removing an arbitrary point from a finite successor enumeration. -/

namespace OAI.PartitionConsistency.InternalFiniteBijectionRemoval

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteTranspositions

variable {M : Type*} (E : M → M → Prop)

/-- If a set is bijective with a successor ordinal, removing any one of
its elements leaves a set bijective with the predecessor. -/
theorem successor_bijection_remove (model : Models E ZF)
    {n successor set selected reduced enumeration : M}
    (succ : SuccessorSpec E successor n)
    (enumerationInj : Realize E ![enumeration, successor, set] (injection 0 1 2))
    (enumerationSurj : Realize E ![enumeration, successor, set] (surjection 0 1 2))
    (selectedIn : E selected set)
    (reducedSpec : ∀ x, E x reduced ↔ E x set ∧ x ≠ selected) :
    ∃ smaller, Realize E ![smaller, n, reduced] (injection 0 1 2) ∧
      Realize E ![smaller, n, reduced] (surjection 0 1 2) := by
  have enumInj := (realize_injection E ![enumeration, successor, set] 0 1 2).mp enumerationInj
  have enumSurj := (realize_surjection E ![enumeration, successor, set] 0 1 2).mp enumerationSurj
  have enumInfo := (realize_mapsTo E ![enumeration, successor, set] 0 1 2).mp enumInj.1
  obtain ⟨index, indexIn, indexEdge⟩ := enumSurj.2 selected selectedIn
  have lastIn : E n successor := (succ n).mpr (.inr rfl)
  obtain ⟨swap, swapInj, swapSurj, swapEdges⟩ := exists_transposition E model indexIn lastIn
  have swapInfo := (realize_injection E ![swap, successor, successor] 0 1 2).mp swapInj
  have swapOnto := (realize_surjection E ![swap, successor, successor] 0 1 2).mp swapSurj
  obtain ⟨moved, movedMap, movedEdges⟩ := exists_composition E model swapInfo.1 enumInj.1
  have movedInfo := (realize_mapsTo E ![moved, successor, set] 0 1 2).mp movedMap
  have lastSwap : EdgeSpec E swap n index := (swapEdges n index).mpr
    ⟨lastIn, swapValue_symm (.inl ⟨rfl, rfl⟩)⟩
  have lastEdge : EdgeSpec E moved n selected := (movedEdges n selected).mpr ⟨lastIn, index, lastSwap, indexEdge⟩
  have movedInjective : ∀ a b y, E a successor → E b successor → EdgeSpec E moved a y → EdgeSpec E moved b y → a = b := by
    intro a b y ha hb ea eb
    obtain ⟨_, sa, swapA, enumA⟩ := (movedEdges a y).mp ea
    obtain ⟨_, sb, swapB, enumB⟩ := (movedEdges b y).mp eb
    have saIn := ((realize_mapsTo E ![swap, successor, successor] 0 1 2).mp swapInfo.1).2 a sa ha swapA
    have sbIn := ((realize_mapsTo E ![swap, successor, successor] 0 1 2).mp swapInfo.1).2 b sb hb swapB
    have same := enumInj.2 sa sb y saIn sbIn enumA enumB
    subst sb
    exact swapInfo.2 a b sa ha hb swapA swapB
  have movedSurjective (y : M) (hy : E y set) : ∃ x, E x successor ∧ EdgeSpec E moved x y := by
    obtain ⟨z, hz, ez⟩ := enumSurj.2 y hy
    obtain ⟨x, hx, sx⟩ := swapOnto.2 z hz
    exact ⟨x, hx, (movedEdges x y).mpr ⟨hx, z, sx, ez⟩⟩
  have sub (x : M) (hx : E x n) : E x successor := (succ x).mpr (.inl hx)
  obtain ⟨smaller, smallerOn, smallerEdges⟩ := exists_graphRestriction E model movedInfo.1 sub
  have maps : Realize E ![smaller, n, reduced] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![smaller, n, reduced] 0 1 2).mpr ⟨smallerOn, ?_⟩
    intro x y hx edge
    have movedEdge := ((smallerEdges x y).mp edge).2
    have yIn := movedInfo.2 x y (sub x hx) movedEdge
    have yNe : y ≠ selected := by
      intro eq
      subst y
      have same := movedInjective x n selected (sub x hx) lastIn movedEdge lastEdge
      exact (mem_irrefl E model n) (same ▸ hx)
    exact (reducedSpec y).mpr ⟨yIn, yNe⟩
  have inj : Realize E ![smaller, n, reduced] (injection 0 1 2) := by
    refine (realize_injection E ![smaller, n, reduced] 0 1 2).mpr ⟨maps, ?_⟩
    intro a b y ha hb ea eb
    exact movedInjective a b y (sub a ha) (sub b hb) ((smallerEdges a y).mp ea).2 ((smallerEdges b y).mp eb).2
  have onto : Realize E ![smaller, n, reduced] (surjection 0 1 2) := by
    refine (realize_surjection E ![smaller, n, reduced] 0 1 2).mpr ⟨maps, ?_⟩
    intro y hy
    obtain ⟨yIn, yNe⟩ := (reducedSpec y).mp hy
    obtain ⟨x, hx, edge⟩ := movedSurjective y yIn
    have xIn : E x n := by
      rcases (succ x).mp hx with old | eq
      · exact old
      · subst x
        obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![moved, successor] 0 1).mp movedInfo.1).2 n lastIn
        exact (yNe ((unique y edge).trans (unique selected lastEdge).symm)).elim
    exact ⟨x, xIn, (smallerEdges x y).mpr ⟨xIn, edge⟩⟩
  exact ⟨smaller, inj, onto⟩

#print axioms successor_bijection_remove

end OAI.PartitionConsistency.InternalFiniteBijectionRemoval
