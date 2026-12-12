import InternalFiniteSupportMask
import InternalFiniteCoefficientSum

/-! Restrict a finite-support vector to a fiber and sum its coefficients. -/

namespace OAI.PartitionConsistency.InternalFiberCoefficientSum

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFiniteSupportMask InternalFiniteCoefficientSum

variable {M : Type*} (E : M → M → Prop)

private def fiberMember : Formula 3 := edge 0 2 1

private theorem realize_fiberMember (projection index x : M) :
    Realize E (Fin.snoc ![projection, index] x) fiberMember ↔ EdgeSpec E projection x index := by
  simp only [fiberMember, realize_edge]
  rfl

/-- Mask a finitely supported coefficient graph to one fiber of an internal
map, and form its uniquely defined finite sum. -/
theorem exists_fiberCoefficientSum (model : Models E ZF)
    {w domain projection scalars square add zero finiteSpace vector index : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E scalars square add zero)
    (comm : ∀ a b ab ba, E a scalars → E b scalars →
      StepValue E add a b ab → StepValue E add b a ba → ab = ba)
    (finiteSpec : ∀ f, E f finiteSpace ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (vectorIn : E vector finiteSpace) :
    ∃ masked result, E masked finiteSpace ∧ E result scalars ∧
      (∀ x y, EdgeSpec E masked x y ↔ E x domain ∧
        ((EdgeSpec E projection x index ∧ EdgeSpec E vector x y) ∨
          (¬ EdgeSpec E projection x index ∧ y = zero))) ∧
      CoefficientSum E w scalars add zero domain masked result := by
  obtain ⟨fiber, fiberSpec⟩ := (realize_separation E fiberMember).mp
    (model _ (IsZFAxiom.separation fiberMember)) ![projection, index] domain
  have fiberMeaning (x : M) : E x fiber ↔ E x domain ∧ EdgeSpec E projection x index :=
    (fiberSpec x).trans (and_congr_right fun _ => realize_fiberMember E projection index x)
  obtain ⟨mask, maskMap, maskEdges⟩ := exists_finiteSupportMask E model group.1 finiteSpec (selected := fiber)
  have maskInfo := (realize_mapsTo E ![mask, finiteSpace, finiteSpace] 0 1 2).mp maskMap
  obtain ⟨masked, edge, _⟩ := ((realize_functionOn E ![mask, finiteSpace] 0 1).mp maskInfo.1).2 vector vectorIn
  have maskedIn := maskInfo.2 vector masked vectorIn edge
  have maskedValues (x y : M) : EdgeSpec E masked x y ↔ E x domain ∧
      ((EdgeSpec E projection x index ∧ EdgeSpec E vector x y) ∨
        (¬ EdgeSpec E projection x index ∧ y = zero)) := by
    have raw := ((maskEdges vector masked).mp edge).2.2 x y
    constructor
    · intro h
      obtain ⟨hx, hv | hv⟩ := raw.mp h
      · exact ⟨hx, .inl ⟨((fiberMeaning x).mp hv.1).2, hv.2⟩⟩
      · exact ⟨hx, .inr ⟨fun hp => hv.1 ((fiberMeaning x).mpr ⟨hx, hp⟩), hv.2⟩⟩
    · rintro ⟨hx, hv | hv⟩
      · exact raw.mpr ⟨hx, .inl ⟨(fiberMeaning x).mpr ⟨hx, hv.1⟩, hv.2⟩⟩
      · exact raw.mpr ⟨hx, .inr ⟨fun hf => hv.1 ((fiberMeaning x).mp hf).2, hv.2⟩⟩
  obtain ⟨maps, support, finite, supportSpec⟩ := (finiteSpec masked).mp maskedIn
  obtain ⟨result, ⟨resultIn, sum⟩, _⟩ :=
    existsUnique_coefficientSum E model omegaSpec group comm maps finite supportSpec
  exact ⟨masked, result, maskedIn, resultIn, maskedValues, sum⟩

end OAI.PartitionConsistency.InternalFiberCoefficientSum
