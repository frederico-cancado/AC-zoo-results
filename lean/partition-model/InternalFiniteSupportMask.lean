import InternalProductProjections
import InternalVectorSupports
import InternalFiniteRanges

/-! Coordinate masks preserve internally finite support. -/

namespace OAI.PartitionConsistency.InternalFiniteSupportMask

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalFunctionSpaces InternalVectorSupports InternalFiniteRanges InternalProductProjections

variable {M : Type*} (E : M → M → Prop)

/-- Restricting coordinates defines an internal self-map of the finite-support
function space. -/
theorem exists_finiteSupportMask (model : Models E ZF)
    {domain scalars zero selected finiteSpace : M}
    (zeroIn : E zero scalars)
    (finiteSpec : ∀ f, E f finiteSpace ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) :
    ∃ mask, Realize E ![mask, finiteSpace, finiteSpace] (mapsTo 0 1 2) ∧
      ∀ f result, EdgeSpec E mask f result ↔ E f finiteSpace ∧
        Realize E ![result, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
          ((E x selected ∧ EdgeSpec E f x y) ∨ (¬ E x selected ∧ y = zero)) := by
  obtain ⟨fullSpace, fullSpec⟩ := exists_functionSpace E model domain scalars
  obtain ⟨fullMask, fullMaskMap, fullMaskEdges⟩ := exists_projectionGraph E model (selected := selected) zeroIn fullSpec
  have sub (f : M) (hf : E f finiteSpace) : E f fullSpace := (fullSpec f).mpr ((finiteSpec f).mp hf).1
  have fullMaskInfo := (realize_mapsTo E ![fullMask, fullSpace, fullSpace] 0 1 2).mp fullMaskMap
  obtain ⟨mask, maskOn, maskRestriction⟩ := exists_graphRestriction E model fullMaskInfo.1 sub
  have maskEdges (f result : M) : EdgeSpec E mask f result ↔ E f finiteSpace ∧
      Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ((E x selected ∧ EdgeSpec E f x y) ∨ (¬ E x selected ∧ y = zero)) := by
    rw [maskRestriction f result]
    change (E f finiteSpace ∧ EdgeSpec E fullMask f result) ↔ _
    rw [fullMaskEdges f result]
    constructor
    · rintro ⟨hf, _, resultOn, values⟩
      exact ⟨hf, resultOn, values⟩
    · rintro ⟨hf, resultOn, values⟩
      exact ⟨hf, sub f hf, resultOn, values⟩
  have maskMap : Realize E ![mask, finiteSpace, finiteSpace] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![mask, finiteSpace, finiteSpace] 0 1 2).mpr ⟨maskOn, ?_⟩
    intro f result hf edge
    obtain ⟨_, _, values⟩ := (maskEdges f result).mp edge
    have resultFull : E result fullSpace := fullMaskInfo.2 f result (sub f hf) ((maskRestriction f result).mp edge).2
    have resultMap := (fullSpec result).mp resultFull
    obtain ⟨support, supportFinite, supportSpec⟩ := ((finiteSpec f).mp hf).2
    obtain ⟨resultSupport, resultSupportSpec⟩ := exists_vectorSupport E model result zero domain
    have finiteResult := finite_of_subset E model supportFinite (by
      intro x hx
      obtain ⟨xIn, value, resultEdge, nonzero⟩ := (resultSupportSpec x).mp hx
      rcases ((values x value).mp resultEdge).2 with ⟨_, originalEdge⟩ | ⟨_, eq⟩
      · exact (supportSpec x).mpr ⟨xIn, value, originalEdge, nonzero⟩
      · exact (nonzero eq).elim)
    exact (finiteSpec result).mpr ⟨resultMap, resultSupport, finiteResult, resultSupportSpec⟩
  exact ⟨mask, maskMap, maskEdges⟩

#print axioms exists_finiteSupportMask

end OAI.PartitionConsistency.InternalFiniteSupportMask
