import InternalGreedyBasisRecursion

/-! Structural invariants of the internal greedy recursion. -/

namespace OAI.PartitionConsistency.InternalGreedyStageInvariants

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis InternalLinearSpan InternalOrdinalRecursion
open InternalGreedyBasisRecursion

variable {M : Type*} (E : M → M → Prop)

/-- Every stage has a prior set consisting precisely of vector elements in
the values at earlier indices, and then applies the greedy rule. -/
theorem stage_spec {w scalars vectors zero alphabet eval enumeration bound graph index stage : M}
    (run : Run E greedyStep ![w, scalars, vectors, zero, alphabet, eval, enumeration] graph bound)
    (indexIn : E index bound) (stageEdge : EdgeSpec E graph index stage) :
    ∃ prior, (∀ x, E x prior ↔ E x vectors ∧ ∃ j earlier,
      E j index ∧ EdgeSpec E graph j earlier ∧ E x earlier) ∧
      ∀ x, E x stage ↔ E x prior ∨ (E x vectors ∧ EdgeSpec E enumeration index x ∧
        ¬ Spanned E w scalars vectors prior zero alphabet eval x) := by
  obtain ⟨history, historySpec, step⟩ := run.2 index stage indexIn stageEdge
  obtain ⟨prior, priorSpec, output⟩ :=
    (realize_greedyStep E w scalars vectors zero alphabet eval enumeration index history stage).mp step
  refine ⟨prior, ?_, output⟩
  intro x
  rw [priorSpec x]
  exact and_congr_right fun _ => exists_congr fun j => exists_congr fun earlier => by
    constructor
    · rintro ⟨edge, member⟩
      obtain ⟨before, original⟩ := (historySpec.2 j earlier).mp edge
      exact ⟨before, original, member⟩
    · rintro ⟨before, edge, member⟩
      exact ⟨(historySpec.2 j earlier).mpr ⟨before, edge⟩, member⟩

/-- Every value of a greedy stage lies in the vector carrier. -/
theorem stage_subset {w scalars vectors zero alphabet eval enumeration bound graph index stage : M}
    (run : Run E greedyStep ![w, scalars, vectors, zero, alphabet, eval, enumeration] graph bound)
    (indexIn : E index bound) (stageEdge : EdgeSpec E graph index stage) :
    ∀ x, E x stage → E x vectors := by
  obtain ⟨prior, priorSpec, output⟩ := stage_spec E run indexIn stageEdge
  intro x hx
  rcases (output x).mp hx with old | added
  · exact ((priorSpec x).mp old).1
  · exact added.1

/-- Values of earlier stages are contained in values of later stages. -/
theorem stages_increasing {w scalars vectors zero alphabet eval enumeration bound graph i j first second : M}
    (run : Run E greedyStep ![w, scalars, vectors, zero, alphabet, eval, enumeration] graph bound)
    (iIn : E i bound) (jIn : E j bound) (before : E i j)
    (firstEdge : EdgeSpec E graph i first) (secondEdge : EdgeSpec E graph j second) :
    ∀ x, E x first → E x second := by
  obtain ⟨prior, priorSpec, output⟩ := stage_spec E run jIn secondEdge
  intro x hx
  have vectorIn := stage_subset E run iIn firstEdge x hx
  exact (output x).mpr (.inl ((priorSpec x).mpr ⟨vectorIn, i, first, before, firstEdge, hx⟩))

end OAI.PartitionConsistency.InternalGreedyStageInvariants
