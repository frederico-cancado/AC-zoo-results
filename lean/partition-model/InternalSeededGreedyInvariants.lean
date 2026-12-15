import InternalSeededGreedyRecursion

/-! Structural invariants for the seeded greedy recursion. -/

namespace OAI.PartitionConsistency.InternalSeededGreedyInvariants

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis InternalLinearSpan InternalOrdinalRecursion
open InternalSeededGreedyRecursion

variable {M : Type*} (E : M → M → Prop)

/-- The prior set of a seeded stage consists of seed vectors and vectors in
earlier stages. -/
theorem stage_spec {w scalars vectors zero alphabet eval enumeration seed bound graph index stage : M}
    (run : Run E seededGreedyStep ![w, scalars, vectors, zero, alphabet, eval, enumeration, seed] graph bound)
    (indexIn : E index bound) (stageEdge : EdgeSpec E graph index stage) :
    ∃ prior, (∀ x, E x prior ↔ E x vectors ∧ (E x seed ∨ ∃ j earlier,
      E j index ∧ EdgeSpec E graph j earlier ∧ E x earlier)) ∧
      ∀ x, E x stage ↔ E x prior ∨ (E x vectors ∧ EdgeSpec E enumeration index x ∧
        ¬ Spanned E w scalars vectors prior zero alphabet eval x) := by
  obtain ⟨history, historySpec, step⟩ := run.2 index stage indexIn stageEdge
  obtain ⟨prior, priorSpec, output⟩ :=
    (realize_seededGreedyStep E w scalars vectors zero alphabet eval enumeration seed index history stage).mp step
  refine ⟨prior, ?_, output⟩
  intro x
  rw [priorSpec x]
  apply and_congr_right
  intro _
  apply or_congr_right
  exact exists_congr fun j => exists_congr fun earlier => by
    constructor
    · rintro ⟨edge, member⟩
      obtain ⟨before, original⟩ := (historySpec.2 j earlier).mp edge
      exact ⟨before, original, member⟩
    · rintro ⟨before, edge, member⟩
      exact ⟨(historySpec.2 j earlier).mpr ⟨before, edge⟩, member⟩

/-- Every seeded stage is contained in the vector carrier. -/
theorem stage_subset {w scalars vectors zero alphabet eval enumeration seed bound graph index stage : M}
    (run : Run E seededGreedyStep ![w, scalars, vectors, zero, alphabet, eval, enumeration, seed] graph bound)
    (indexIn : E index bound) (stageEdge : EdgeSpec E graph index stage) :
    ∀ x, E x stage → E x vectors := by
  obtain ⟨prior, priorSpec, output⟩ := stage_spec E run indexIn stageEdge
  intro x hx
  rcases (output x).mp hx with old | added
  · exact ((priorSpec x).mp old).1
  · exact added.1

/-- Each stage contains every seed element in the vector carrier. -/
theorem seed_in_stage {w scalars vectors zero alphabet eval enumeration seed bound graph index stage : M}
    (run : Run E seededGreedyStep ![w, scalars, vectors, zero, alphabet, eval, enumeration, seed] graph bound)
    (indexIn : E index bound) (stageEdge : EdgeSpec E graph index stage) :
    ∀ x, E x seed → E x vectors → E x stage := by
  obtain ⟨prior, priorSpec, output⟩ := stage_spec E run indexIn stageEdge
  intro x hx hv
  exact (output x).mpr (.inl ((priorSpec x).mpr ⟨hv, .inl hx⟩))

/-- Seeded greedy stages increase with their ordinal indices. -/
theorem stages_increasing {w scalars vectors zero alphabet eval enumeration seed bound graph i j first second : M}
    (run : Run E seededGreedyStep ![w, scalars, vectors, zero, alphabet, eval, enumeration, seed] graph bound)
    (iIn : E i bound) (jIn : E j bound) (before : E i j)
    (firstEdge : EdgeSpec E graph i first) (secondEdge : EdgeSpec E graph j second) :
    ∀ x, E x first → E x second := by
  obtain ⟨prior, priorSpec, output⟩ := stage_spec E run jIn secondEdge
  intro x hx
  have vectorIn := stage_subset E run iIn firstEdge x hx
  exact (output x).mpr (.inl ((priorSpec x).mpr ⟨vectorIn, .inr ⟨i, first, before, firstEdge, hx⟩⟩))

end OAI.PartitionConsistency.InternalSeededGreedyInvariants
