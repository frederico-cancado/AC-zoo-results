import InternalHartogs
import InternalEmbeddingOrdinals

/-!
# Terminating a Hartogs-length enumeration

For Section 4 of Frederico Cançado's fixed-field bases preprint, an internal
recursion enumerates a set until it encounters a stop marker. This module
checks the termination and extraction argument for a supplied internal run.
All graphs and ordinals belong to the model, including in ill-founded models.
-/

namespace OAI.PartitionConsistency.InternalHartogsTermination

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalAntichains InternalOrdinalBounds InternalOrdinalOrder InternalFiniteSets
open InternalHartogs InternalCardinalMinima

variable {M : Type*} (E : M → M → Prop)

/-- A run has fresh target values until it stops. At its first stop the
earlier values cover the target. -/
theorem exists_initialSegment_bijection_of_first_stop (model : Models E ZF)
    {target bound marker graph : M}
    (boundOrdinal : Realize E ![bound] (ordinal 0))
    (noEmbedding : ¬ Injects E bound target)
    (graphOn : Realize E ![graph, bound] (functionOn 0 1))
    (values : ∀ i y, E i bound → EdgeSpec E graph i y → E y target ∨ y = marker)
    (fresh : ∀ i j y, E i bound → E j bound → E i j → E y target →
      EdgeSpec E graph i y → ¬ EdgeSpec E graph j y)
    (exhausted : ∀ i, E i bound → EdgeSpec E graph i marker →
      (∀ j y, E j i → EdgeSpec E graph j y → E y target) →
      ∀ y, E y target → ∃ j, E j i ∧ EdgeSpec E graph j y) :
    ∃ cutoff restricted,
      E cutoff bound ∧ Realize E ![cutoff] (ordinal 0) ∧
      Realize E ![restricted, cutoff, target] (injection 0 1 2) ∧
      Realize E ![restricted, cutoff, target] (surjection 0 1 2) := by
  classical
  have graphValues := ((realize_functionOn E ![graph, bound] 0 1).mp graphOn).2
  have distinct (i j y : M) (hi : E i bound) (hj : E j bound) (hy : E y target)
      (ei : EdgeSpec E graph i y) (ej : EdgeSpec E graph j y) : i = j := by
    rcases ordinal_trichotomy E model (ordinal_of_mem E model boundOrdinal hi)
      (ordinal_of_mem E model boundOrdinal hj) with same | before | after
    · exact same
    · exact (fresh i j y hi hj before hy ei ej).elim
    · exact (fresh j i y hj hi after hy ej ei).elim
  have stopExists : ∃ i, E i bound ∧ EdgeSpec E graph i marker := by
    by_contra noStop
    apply noEmbedding
    refine ⟨graph, (realize_injection E ![graph, bound, target] 0 1 2).mpr ⟨?_, ?_⟩⟩
    · apply (realize_mapsTo E ![graph, bound, target] 0 1 2).mpr
      refine ⟨graphOn, fun i y hi edge => ?_⟩
      rcases values i y hi edge with good | same
      · exact good
      · exact (noStop ⟨i, hi, same ▸ edge⟩).elim
    · intro i j y hi hj ei ej
      have hy := (values i y hi ei).resolve_right (fun same => noStop ⟨i, hi, same ▸ ei⟩)
      exact distinct i j y hi hj hy ei ej
  let stopFormula : Formula 3 := edge 0 2 1
  obtain ⟨stops, stopSpec⟩ := (realize_separation E stopFormula).mp
    (model _ (IsZFAxiom.separation stopFormula)) ![graph, marker] bound
  have isStop (i : M) : E i stops ↔ E i bound ∧ EdgeSpec E graph i marker :=
    (stopSpec i).trans (and_congr_right fun _ => realize_edge E _ 0 2 1)
  obtain ⟨cutoff, inStops, minimal⟩ := foundation_minimal E model
    (by obtain ⟨i, hi, edge⟩ := stopExists; exact ⟨i, (isStop i).mpr ⟨hi, edge⟩⟩)
  obtain ⟨inBound, stop⟩ := (isStop cutoff).mp inStops
  have sub (i : M) (hi : E i cutoff) : E i bound := ordinal_transitive E boundOrdinal inBound hi
  obtain ⟨restricted, restrictedOn, edges⟩ := exists_graphRestriction E model graphOn sub
  have maps : Realize E ![restricted, cutoff, target] (mapsTo 0 1 2) := by
    apply (realize_mapsTo E ![restricted, cutoff, target] 0 1 2).mpr
    refine ⟨restrictedOn, fun i y hi edge => ?_⟩
    have old := ((edges i y).mp edge).2
    rcases values i y (sub i hi) old with good | same
    · exact good
    · exact (minimal i ((isStop i).mpr ⟨sub i hi, same ▸ old⟩) hi).elim
  refine ⟨cutoff, restricted, inBound, ordinal_of_mem E model boundOrdinal inBound, ?_, ?_⟩
  · apply (realize_injection E ![restricted, cutoff, target] 0 1 2).mpr
    refine ⟨maps, fun i j y hi hj ei ej => ?_⟩
    have hy := ((realize_mapsTo E ![restricted, cutoff, target] 0 1 2).mp maps).2 i y hi ei
    exact distinct i j y (sub i hi) (sub j hj) hy ((edges i y).mp ei).2 ((edges j y).mp ej).2
  · apply (realize_surjection E ![restricted, cutoff, target] 0 1 2).mpr
    refine ⟨maps, fun y hy => ?_⟩
    have previous (j v : M) (hj : E j cutoff) (edge : EdgeSpec E graph j v) : E v target :=
      ((realize_mapsTo E ![restricted, cutoff, target] 0 1 2).mp maps).2 j v hj
        ((edges j v).mpr ⟨hj, edge⟩)
    obtain ⟨i, hi, edge⟩ := exhausted cutoff inBound stop previous y hy
    exact ⟨i, hi, (edges i y).mpr ⟨hi, edge⟩⟩

/-- In particular, the extraction applies when every stop records exhaustion. -/
theorem exists_initialSegment_bijection_of_run (model : Models E ZF)
    {target bound marker graph : M}
    (boundOrdinal : Realize E ![bound] (ordinal 0))
    (noEmbedding : ¬ Injects E bound target)
    (graphOn : Realize E ![graph, bound] (functionOn 0 1))
    (values : ∀ i y, E i bound → EdgeSpec E graph i y → E y target ∨ y = marker)
    (fresh : ∀ i j y, E i bound → E j bound → E i j → E y target →
      EdgeSpec E graph i y → ¬ EdgeSpec E graph j y)
    (exhausted : ∀ i, E i bound → EdgeSpec E graph i marker →
      ∀ y, E y target → ∃ j, E j i ∧ EdgeSpec E graph j y) :
    ∃ cutoff restricted,
      E cutoff bound ∧ Realize E ![cutoff] (ordinal 0) ∧
      Realize E ![restricted, cutoff, target] (injection 0 1 2) ∧
      Realize E ![restricted, cutoff, target] (surjection 0 1 2) :=
  exists_initialSegment_bijection_of_first_stop E model boundOrdinal noEmbedding graphOn values fresh
    (fun i hi stop _ => exhausted i hi stop)

/-- The first-stop formulation allows later values to stay at the marker. -/
theorem wellorderable_of_hartogs_first_stop (model : Models E ZF) {target bound marker graph : M}
    (hartogs : Realize E ![bound] (ordinal 0) ∧
      ∀ o, E o bound ↔ Realize E ![o] (ordinal 0) ∧ Injects E o target)
    (graphOn : Realize E ![graph, bound] (functionOn 0 1))
    (values : ∀ i y, E i bound → EdgeSpec E graph i y → E y target ∨ y = marker)
    (fresh : ∀ i j y, E i bound → E j bound → E i j → E y target →
      EdgeSpec E graph i y → ¬ EdgeSpec E graph j y)
    (exhausted : ∀ i, E i bound → EdgeSpec E graph i marker →
      (∀ j y, E j i → EdgeSpec E graph j y → E y target) →
      ∀ y, E y target → ∃ j, E j i ∧ EdgeSpec E graph j y) :
    Realize E ![target] (wellorderable 0) := by
  have noEmbedding : ¬ Injects E bound target := fun h =>
    mem_irrefl E model bound ((hartogs.2 bound).mpr ⟨hartogs.1, h⟩)
  obtain ⟨cutoff, f, _, ord, inj, surj⟩ :=
    exists_initialSegment_bijection_of_first_stop E model hartogs.1 noEmbedding graphOn values fresh exhausted
  obtain ⟨g, gi, _, _⟩ := exists_inverse_bijection E model inj surj
  exact (InternalEmbeddingOrdinals.realize_wellorderable E ![target] 0).mpr ⟨cutoff, ord, g, gi⟩

/-- A Hartogs-indexed run with the stated freshness and exhaustion
properties yields a well-order of the target. -/
theorem wellorderable_of_hartogs_run (model : Models E ZF) {target bound marker graph : M}
    (hartogs : Realize E ![bound] (ordinal 0) ∧
      ∀ o, E o bound ↔ Realize E ![o] (ordinal 0) ∧ Injects E o target)
    (graphOn : Realize E ![graph, bound] (functionOn 0 1))
    (values : ∀ i y, E i bound → EdgeSpec E graph i y → E y target ∨ y = marker)
    (fresh : ∀ i j y, E i bound → E j bound → E i j → E y target →
      EdgeSpec E graph i y → ¬ EdgeSpec E graph j y)
    (exhausted : ∀ i, E i bound → EdgeSpec E graph i marker →
      ∀ y, E y target → ∃ j, E j i ∧ EdgeSpec E graph j y) :
    Realize E ![target] (wellorderable 0) := by
  have noEmbedding : ¬ Injects E bound target := fun h =>
    mem_irrefl E model bound ((hartogs.2 bound).mpr ⟨hartogs.1, h⟩)
  obtain ⟨cutoff, f, _, ord, inj, surj⟩ :=
    exists_initialSegment_bijection_of_run E model hartogs.1 noEmbedding graphOn values fresh exhausted
  obtain ⟨g, gi, _, _⟩ := exists_inverse_bijection E model inj surj
  exact (InternalEmbeddingOrdinals.realize_wellorderable E ![target] 0).mpr ⟨cutoff, ord, g, gi⟩

/-- A supplied history graph records the target values chosen before each
index. Freshness and coverage can then be verified using only the current
history and value, as in the recursion from a section. -/
theorem wellorderable_of_history_run (model : Models E ZF) {target bound marker graph history : M}
    (hartogs : Realize E ![bound] (ordinal 0) ∧
      ∀ o, E o bound ↔ Realize E ![o] (ordinal 0) ∧ Injects E o target)
    (graphOn : Realize E ![graph, bound] (functionOn 0 1))
    (historyOn : Realize E ![history, bound] (functionOn 0 1))
    (historySpec : ∀ i h, E i bound → EdgeSpec E history i h → ∀ y,
      E y h ↔ E y target ∧ ∃ j, E j i ∧ EdgeSpec E graph j y)
    (values : ∀ i y, E i bound → EdgeSpec E graph i y → E y target ∨ y = marker)
    (freshAt : ∀ i h y, E i bound → EdgeSpec E history i h → EdgeSpec E graph i y →
      E y target → ¬ E y h)
    (stopAt : ∀ i h, E i bound → EdgeSpec E history i h → EdgeSpec E graph i marker →
      ∀ y, E y target → E y h) :
    Realize E ![target] (wellorderable 0) := by
  have histories := ((realize_functionOn E ![history, bound] 0 1).mp historyOn).2
  apply wellorderable_of_hartogs_run E model hartogs graphOn values
  · intro i j y hi hj before hy first second
    obtain ⟨h, edge, _⟩ := histories j hj
    exact freshAt j h y hj edge second hy ((historySpec j h hj edge y).mpr ⟨hy, i, before, first⟩)
  · intro i hi stop y hy
    obtain ⟨h, edge, _⟩ := histories i hi
    exact ((historySpec i h hi edge y).mp (stopAt i h hi edge stop y hy)).2

end OAI.PartitionConsistency.InternalHartogsTermination
