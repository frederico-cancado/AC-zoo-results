import InternalWordFold

/-!
# Computation laws for internal word folds

The run on a word extended by one letter restricts to the run on the
original word. The last transition of the longer run is the fold step.
-/

namespace OAI.PartitionConsistency.InternalWordFoldLaws

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold

variable {M : Type*} (E : M → M → Prop)

theorem wordFold_empty_value {w alphabet op states initial code result n word : M}
    (hn : EmptySpec E n) (hPair : OrderedPairSpec E code n word)
    (hFold : WordFold E w alphabet op states initial code result) : result = initial := by
  obtain ⟨len, f, trace, run, pair, edgeResult⟩ := hFold
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair pair
  obtain ⟨len, f, k, _, pair, _, hRun⟩ := run
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair pair
  have hnK := (hRun.1 n).mpr (.inr rfl)
  have hMap := (realize_mapsTo E ![trace, k, states] 0 1 2).mp hRun.2.1
  obtain ⟨x, _, unique⟩ := ((realize_functionOn E ![trace, k] 0 1).mp hMap.1).2 n hnK
  exact (unique result edgeResult).trans (unique initial (hRun.2.2.1 n hn)).symm

/-- Appending a letter makes the fold advance by exactly one operation edge. -/
theorem wordFold_append_value (model : Models E ZF)
    {w alphabet product op states initial before letter after x y : M}
    (hOmega : Realize E ![w] (omega 0))
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![op, product, states] (mapsTo 0 1 2))
    (hInitial : E initial states)
    (hAppend : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (hBefore : WordFold E w alphabet op states initial before x)
    (hAfter : WordFold E w alphabet op states initial after y) :
    StepValue E op x letter y := by
  obtain ⟨n, f, k, g, pairBefore, next, pairAfter, _, wordEdges⟩ :=
    (realize_wordAppend E ![before, letter, after] 0 1 2).mp hAppend
  obtain ⟨n', f', trace, run, pair, hX⟩ := hBefore
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairBefore pair
  obtain ⟨n', f', d, hn, pair, hWord, hRun⟩ := run
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairBefore pair
  obtain rfl := successor_unique E model next hRun.1
  obtain ⟨k', g', later, future, pair, hY⟩ := hAfter
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairAfter pair
  obtain ⟨k', g', l, _, pair, _, hLater⟩ := future
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairAfter pair
  have sub (i : M) (hi : E i k) : E i l := (hLater.1 i).mpr (.inl hi)
  have largerMap := (realize_mapsTo E ![later, l, states] 0 1 2).mp hLater.2.1
  have priorMap := (realize_mapsTo E ![trace, k, states] 0 1 2).mp hRun.2.1
  obtain ⟨restricted, hPrefix, prefixEdges⟩ := exists_graphRestriction E model largerMap.1 sub
  have prefixMap : Realize E ![restricted, k, states] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![restricted, k, states] 0 1 2).mpr ⟨hPrefix, fun i a hi he =>
      largerMap.2 i a (sub i hi) ((prefixEdges i a).mp he).2⟩
  have prefixRun : RunOn E op states initial n f k restricted := by
    refine ⟨next, prefixMap, ?_, ?_⟩
    · intro zero hz
      have hzK := edge_mem_domain E priorMap.1 (hRun.2.2.1 zero hz)
      exact (prefixEdges zero initial).mpr ⟨hzK, hLater.2.2.1 zero hz⟩
    · intro i j a b c hi hj ha hb hc
      exact hLater.2.2.2 i j a b c ((next i).mpr (.inl hi)) hj ((prefixEdges i a).mp ha).2
        ((wordEdges i b).mpr (.inl ⟨hi, hb⟩)) ((prefixEdges j c).mp hc).2
  have hCode : Realize E ![w, alphabet, before] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, before] 0 1 2).mpr ⟨n, hn, f, hWord, pairBefore⟩
  obtain ⟨canonical, _, unique⟩ := existsUnique_wordRun E model hOmega cart maps hInitial hCode
  have eq : trace = restricted :=
    (unique trace ⟨n, f, k, hn, pairBefore, hWord, hRun⟩).trans
      (unique restricted ⟨n, f, k, hn, pairBefore, hWord, prefixRun⟩).symm
  have hXLater := ((prefixEdges n x).mp (eq ▸ hX)).2
  exact hLater.2.2.2 n k x letter y ((next n).mpr (.inr rfl)) next hXLater
    ((wordEdges n letter).mpr (.inr ⟨rfl, rfl⟩)) hY

#print axioms wordFold_append_value

end OAI.PartitionConsistency.InternalWordFoldLaws
