import InternalFiniteTranspositions
import InternalWordInduction

/-! Reorderings with aligned final positions restrict to their prefixes. -/

namespace OAI.PartitionConsistency.InternalAlignedReordering

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteTranspositions InternalEnumerationReordering
open InternalWordCodes InternalWordOperations InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

/-- A successor-indexed bijection that fixes the last positions restricts to
a bijection of the predecessor domains with its other edges unchanged. -/
theorem restrict_last_aligned_bijection (model : Models E ZF) {n ns m ms p : M}
    (succN : SuccessorSpec E ns n) (succM : SuccessorSpec E ms m)
    (inj : Realize E ![p, ns, ms] (injection 0 1 2))
    (surj : Realize E ![p, ns, ms] (surjection 0 1 2))
    (lastEdge : EdgeSpec E p n m) :
    ∃ q, Realize E ![q, n, m] (injection 0 1 2) ∧
      Realize E ![q, n, m] (surjection 0 1 2) ∧
      ∀ i j, EdgeSpec E q i j ↔ E i n ∧ EdgeSpec E p i j := by
  have pi := (realize_injection E ![p, ns, ms] 0 1 2).mp inj
  have ps := (realize_surjection E ![p, ns, ms] 0 1 2).mp surj
  have pm := (realize_mapsTo E ![p, ns, ms] 0 1 2).mp pi.1
  have nIn : E n ns := (succN n).mpr (.inr rfl)
  have sub (x : M) (hx : E x n) : E x ns := (succN x).mpr (.inl hx)
  obtain ⟨q, graph, edges⟩ := exists_graphRestriction E model pm.1 sub
  have maps : Realize E ![q, n, m] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![q, n, m] 0 1 2).mpr ⟨graph, ?_⟩
    intro x y hx h
    have py := ((edges x y).mp h).2
    rcases (succM y).mp (pm.2 x y (sub x hx) py) with old | eq
    · exact old
    · have eqX : x = n := pi.2 x n m (sub x hx) nIn (eq ▸ py) lastEdge
      exact (mem_irrefl E model n (eqX ▸ hx)).elim
  refine ⟨q, (realize_injection E ![q, n, m] 0 1 2).mpr ⟨maps, ?_⟩,
    (realize_surjection E ![q, n, m] 0 1 2).mpr ⟨maps, ?_⟩, edges⟩
  · intro x y z hx hy ex ey
    exact pi.2 x y z (sub x hx) (sub y hy) ((edges x z).mp ex).2 ((edges y z).mp ey).2
  · intro y hy
    obtain ⟨x, hx, pxy⟩ := ps.2 y ((succM y).mpr (.inl hy))
    rcases (succN x).mp hx with old | eq
    · exact ⟨x, old, (edges x y).mpr ⟨old, pxy⟩⟩
    · have pny : EdgeSpec E p n y := eq ▸ pxy
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![p, ns] 0 1).mp pm.1).2 n nIn
      have eqY := (unique y pny).trans (unique m lastEdge).symm
      exact (mem_irrefl E model m (eqY ▸ hy)).elim

/-- Appended words whose reindexing matches their last positions have equal
last letters and reordered prefixes. -/
theorem aligned_appends_cancel (model : Models E ZF)
    {w alphabet left right beforeLeft beforeRight a b n ns m ms f g leftGraph rightGraph p : M}
    (hn : E n w) (hm : E m w)
    (leftAppend : Realize E ![beforeLeft, a, left] (wordAppend 0 1 2))
    (rightAppend : Realize E ![beforeRight, b, right] (wordAppend 0 1 2))
    (leftBefore : OrderedPairSpec E beforeLeft n f) (rightBefore : OrderedPairSpec E beforeRight m g)
    (succN : SuccessorSpec E ns n) (succM : SuccessorSpec E ms m)
    (leftPair : OrderedPairSpec E left ns leftGraph) (rightPair : OrderedPairSpec E right ms rightGraph)
    (leftMap : Realize E ![f, n, alphabet] (mapsTo 0 1 2))
    (rightMap : Realize E ![g, m, alphabet] (mapsTo 0 1 2))
    (pinj : Realize E ![p, ns, ms] (injection 0 1 2))
    (psurj : Realize E ![p, ns, ms] (surjection 0 1 2))
    (lastEdge : EdgeSpec E p n m)
    (matching : ∀ i j value, EdgeSpec E p i j → EdgeSpec E leftGraph i value → EdgeSpec E rightGraph j value) :
    a = b ∧ WordReordering E w alphabet beforeLeft beforeRight := by
  obtain ⟨n', f', ns', leftGraph', beforeL, sn, pairL, _, edgesL⟩ :=
    (realize_wordAppend E ![beforeLeft, a, left] 0 1 2).mp leftAppend
  obtain ⟨m', g', ms', rightGraph', beforeR, sm, pairR, _, edgesR⟩ :=
    (realize_wordAppend E ![beforeRight, b, right] 0 1 2).mp rightAppend
  obtain ⟨eqN, eqF⟩ := orderedPair_injective E beforeL leftBefore
  obtain ⟨eqM, eqG⟩ := orderedPair_injective E beforeR rightBefore
  subst n'; subst f'; subst m'; subst g'
  obtain ⟨eqNS, eqLG⟩ := orderedPair_injective E pairL leftPair
  obtain ⟨eqMS, eqRG⟩ := orderedPair_injective E pairR rightPair
  subst ns'; subst leftGraph'; subst ms'; subst rightGraph'
  have leftLast := (edgesL n a).mpr (.inr ⟨rfl, rfl⟩)
  have rightMatch := matching n m a lastEdge leftLast
  have rightLast := (edgesR m a).mp rightMatch
  have same : a = b := rightLast.elim (fun h => (mem_irrefl E model m h.1).elim) And.right
  obtain ⟨q, qinj, qsurj, qEdges⟩ := restrict_last_aligned_bijection E model succN succM pinj psurj lastEdge
  refine ⟨same, n, m, f, g, q, hn, hm, leftBefore, rightBefore, leftMap, rightMap, qinj, qsurj, ?_⟩
  intro i j value eq ef
  have hi := ((qEdges i j).mp eq).1
  have pj := ((qEdges i j).mp eq).2
  have hj : E j m := ((realize_mapsTo E ![q, n, m] 0 1 2).mp
    ((realize_injection E ![q, n, m] 0 1 2).mp qinj).1).2 i j hi eq
  have leftValue := (edgesL i value).mpr (.inl ⟨hi, ef⟩)
  rcases (edgesR j value).mp (matching i j value pj leftValue) with old | last
  · exact old.2
  · exact (mem_irrefl E model m (last.1 ▸ hj)).elim

/-- Any finite-word reindexing can be adjusted so its last position is
fixed, by transposing two positions in the right-hand word. -/
theorem exists_last_aligned_reordering (model : Models E ZF)
    {w alphabet left right ns n f g p : M}
    (hn : E ns w) (succN : SuccessorSpec E ns n)
    (leftPair : OrderedPairSpec E left ns f) (rightPair : OrderedPairSpec E right ns g)
    (leftMap : Realize E ![f, ns, alphabet] (mapsTo 0 1 2))
    (rightMap : Realize E ![g, ns, alphabet] (mapsTo 0 1 2))
    (pinj : Realize E ![p, ns, ns] (injection 0 1 2))
    (psurj : Realize E ![p, ns, ns] (surjection 0 1 2))
    (matching : ∀ i j value, EdgeSpec E p i j → EdgeSpec E f i value → EdgeSpec E g j value) :
    ∃ right' g' q j, E j ns ∧ OrderedPairSpec E right' ns g' ∧
      Realize E ![g', ns, alphabet] (mapsTo 0 1 2) ∧
      Realize E ![q, ns, ns] (injection 0 1 2) ∧
      Realize E ![q, ns, ns] (surjection 0 1 2) ∧ EdgeSpec E q n n ∧
      (∀ i k value, EdgeSpec E q i k → EdgeSpec E f i value → EdgeSpec E g' k value) ∧
      WordReordering E w alphabet left right' ∧ WordReordering E w alphabet right right' ∧
      ∀ i value, EdgeSpec E g' i value ↔ E i ns ∧
        ∃ k, SwapValue j n i k ∧ EdgeSpec E g k value := by
  have pi := (realize_injection E ![p, ns, ns] 0 1 2).mp pinj
  have ps := (realize_surjection E ![p, ns, ns] 0 1 2).mp psurj
  have pm := (realize_mapsTo E ![p, ns, ns] 0 1 2).mp pi.1
  have lastIn : E n ns := (succN n).mpr (.inr rfl)
  obtain ⟨j, pLast, _⟩ := ((realize_functionOn E ![p, ns] 0 1).mp pm.1).2 n lastIn
  have jIn := pm.2 n j lastIn pLast
  obtain ⟨swap, swapInj, swapSurj, swapEdges⟩ := exists_transposition E model jIn lastIn
  have si := (realize_injection E ![swap, ns, ns] 0 1 2).mp swapInj
  have ss := (realize_surjection E ![swap, ns, ns] 0 1 2).mp swapSurj
  have sm := (realize_mapsTo E ![swap, ns, ns] 0 1 2).mp si.1
  obtain ⟨g', g'Map, g'Edges⟩ := exists_composition E model si.1 rightMap
  obtain ⟨q, qMap, qEdges⟩ := exists_composition E model pi.1 si.1
  have qInj : Realize E ![q, ns, ns] (injection 0 1 2) := by
    refine (realize_injection E ![q, ns, ns] 0 1 2).mpr ⟨qMap, ?_⟩
    intro x y z hx hy ex ey
    obtain ⟨_, a, pa, sa⟩ := (qEdges x z).mp ex
    obtain ⟨_, b, pb, sb⟩ := (qEdges y z).mp ey
    have same := si.2 a b z (pm.2 x a hx pa) (pm.2 y b hy pb) sa sb
    exact pi.2 x y a hx hy pa (same.symm ▸ pb)
  have qSurj : Realize E ![q, ns, ns] (surjection 0 1 2) := by
    refine (realize_surjection E ![q, ns, ns] 0 1 2).mpr ⟨qMap, ?_⟩
    intro y hy
    obtain ⟨z, hz, sz⟩ := ss.2 y hy
    obtain ⟨x, hx, px⟩ := ps.2 z hz
    exact ⟨x, hx, (qEdges x y).mpr ⟨hx, z, px, sz⟩⟩
  have qLast : EdgeSpec E q n n := (qEdges n n).mpr
    ⟨lastIn, j, pLast, (swapEdges j n).mpr ⟨jIn, .inl ⟨rfl, rfl⟩⟩⟩
  obtain ⟨right', rightPair'⟩ := orderedPair_exists E model ns g'
  have qMatching (i k value : M) (hq : EdgeSpec E q i k) (hf : EdgeSpec E f i value) : EdgeSpec E g' k value := by
    obtain ⟨_, x, px, sx⟩ := (qEdges i k).mp hq
    have hG := matching i x value px hf
    have xIn := (swapEdges x k).mp sx |>.1
    have kIn := sm.2 x k xIn sx
    have back : EdgeSpec E swap k x := (swapEdges k x).mpr
      ⟨kIn, swapValue_symm ((swapEdges x k).mp sx).2⟩
    exact (g'Edges k value).mpr ⟨kIn, x, back, hG⟩
  have reordering : WordReordering E w alphabet left right' :=
    ⟨ns, ns, f, g', q, hn, hn, leftPair, rightPair', leftMap, g'Map, qInj, qSurj, qMatching⟩
  have swapped : WordReordering E w alphabet right right' := by
    refine ⟨ns, ns, g, g', swap, hn, hn, rightPair, rightPair', rightMap, g'Map, swapInj, swapSurj, ?_⟩
    intro i k value hs hg
    have iIn := (swapEdges i k).mp hs |>.1
    have kIn := sm.2 i k iIn hs
    have back := (swapEdges k i).mpr ⟨kIn, swapValue_symm ((swapEdges i k).mp hs).2⟩
    exact (g'Edges k value).mpr ⟨kIn, i, back, hg⟩
  refine ⟨right', g', q, j, jIn, rightPair', g'Map, qInj, qSurj, qLast, qMatching, reordering, swapped, ?_⟩
  intro i value
  rw [g'Edges i value]
  constructor
  · rintro ⟨hi, k, swapEdge, edge⟩
    exact ⟨hi, k, ((swapEdges i k).mp swapEdge).2, edge⟩
  · rintro ⟨hi, k, swapValue, edge⟩
    exact ⟨hi, k, (swapEdges i k).mpr ⟨hi, swapValue⟩, edge⟩

#print axioms exists_last_aligned_reordering

#print axioms aligned_appends_cancel
#print axioms restrict_last_aligned_bijection

end OAI.PartitionConsistency.InternalAlignedReordering
