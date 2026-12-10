import InternalWordReduction
import InternalWordFoldLaws

/-!
# Reduced internal words

An internal word is reduced if successive positions never carry inverse
letters. The cancellation transition preserves this property and the
first-order word induction applies it to the entire reduction run.
-/

namespace OAI.PartitionConsistency.InternalReducedWords

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalGraphOperations
open InternalFiniteSets InternalOrdinalBounds InternalOrdinalOrder InternalOmegaBounds
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold
open InternalWordFoldLaws InternalWordReduction

variable {M : Type*} (E : M → M → Prop)

def AdjacentReduced (inverse len graph : M) : Prop :=
  ∀ i j a b, E i len → E j len → SuccessorSpec E j i →
    EdgeSpec E graph i a → EdgeSpec E graph j b → ¬ EdgeSpec E inverse a b

def adjacentReduced {n : ℕ} (inverse len graph : Fin n) : Formula n :=
  let bad : Formula 7 := (Formula.mem 3 1).conj ((Formula.mem 4 1).conj ((successor 4 3).conj
    ((edge 2 3 5).conj ((edge 2 4 6).conj (edge 0 5 6)))))
  rename ![inverse, len, graph] (.all (.all (.all (.all bad.neg))) : Formula 3)

theorem realize_adjacentReduced {n : ℕ} (v : Fin n → M) (inverse len graph : Fin n) :
    Realize E v (adjacentReduced inverse len graph) ↔ AdjacentReduced E (v inverse) (v len) (v graph) := by
  simp [adjacentReduced, AdjacentReduced, Realize, realize_successor, realize_edge,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def WordReduced (w alphabet inverse code : M) : Prop :=
  ∃ len graph, E len w ∧ OrderedPairSpec E code len graph ∧
    Realize E ![graph, len, alphabet] (mapsTo 0 1 2) ∧ AdjacentReduced E inverse len graph

def wordReduced {n : ℕ} (w alphabet inverse code : Fin n) : Formula n :=
  rename ![w, alphabet, inverse, code] (.ex (.ex ((Formula.mem 4 0).conj
    ((orderedPair 3 4 5).conj ((mapsTo 5 4 1).conj (adjacentReduced 2 4 5))))) : Formula 4)

theorem realize_wordReduced {n : ℕ} (v : Fin n → M) (w alphabet inverse code : Fin n) :
    Realize E v (wordReduced w alphabet inverse code) ↔ WordReduced E (v w) (v alphabet) (v inverse) (v code) := by
  simp [wordReduced, WordReduced, Realize, realize_orderedPair, realize_mapsTo, realize_adjacentReduced,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

theorem emptyWord_reduced {w alphabet inverse code : M} (h : EmptyWord E w alphabet code) :
    WordReduced E w alphabet inverse code := by
  obtain ⟨n, f, hn, empty, pair, maps⟩ := h
  exact ⟨n, f, hn, pair, maps, fun i _ _ _ hi => (empty i hi).elim⟩

theorem wordReduced_code {w alphabet inverse code : M} (h : WordReduced E w alphabet inverse code) :
    Realize E ![w, alphabet, code] (wordCode 0 1 2) := by
  obtain ⟨n, f, hn, pair, maps, _⟩ := h
  exact (realize_wordCode E ![w, alphabet, code] 0 1 2).mpr ⟨n, hn, f, maps, pair⟩

/-- Removing a last letter preserves reducedness. -/
theorem wordReduced_of_append {w alphabet inverse before letter after : M}
    (hBefore : Realize E ![w, alphabet, before] (wordCode 0 1 2))
    (hAppend : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (hAfter : WordReduced E w alphabet inverse after) : WordReduced E w alphabet inverse before := by
  obtain ⟨n, f, k, g, hPair, next, afterPair, _, edges⟩ :=
    (realize_wordAppend E ![before, letter, after] 0 1 2).mp hAppend
  obtain ⟨k', g', _, afterPair', _, reduced⟩ := hAfter
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E afterPair afterPair'
  obtain ⟨n', hn, f', maps, hPair'⟩ := (realize_wordCode E ![w, alphabet, before] 0 1 2).mp hBefore
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair hPair'
  exact ⟨n, f, hn, hPair, maps, fun i j a b hi hj hSucc ha hb =>
    reduced i j a b ((next i).mpr (.inl hi)) ((next j).mpr (.inl hj)) hSucc
      ((edges i a).mpr (.inl ⟨hi, ha⟩)) ((edges j b).mpr (.inl ⟨hj, hb⟩))⟩

/-- The only new adjacent pair made by append is the pair tested by the pop branch. -/
theorem wordReduced_append_of_no_cancel (model : Models E ZF) {w alphabet words inverse before letter after : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hBefore : WordReduced E w alphabet inverse before) (hAfter : E after words)
    (hAppend : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (hNone : ¬ ∃ earlier, CancelAt E words alphabet inverse before letter earlier) :
    WordReduced E w alphabet inverse after := by
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords
  obtain ⟨n, f, hn, beforePair, beforeMap, prevReduced⟩ := hBefore
  obtain ⟨k, hk, g, afterMap, afterPair⟩ := (realize_wordCode E ![w, alphabet, after] 0 1 2).mp ((codes after).mp hAfter)
  obtain ⟨n', f', k', g', beforePair', next, afterPair', _, edges⟩ :=
    (realize_wordAppend E ![before, letter, after] 0 1 2).mp hAppend
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E beforePair beforePair'
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E afterPair afterPair'
  have ordW := omega_is_ordinal E model hOmega
  have ordN := ordinal_of_mem E model ordW hn
  have oldEdge (i a : M) (hi : E i n) (he : EdgeSpec E g i a) : EdgeSpec E f i a :=
    ((edges i a).mp he).elim And.right (fun hb => (mem_irrefl E model n (hb.1 ▸ hi)).elim)
  refine ⟨k, g, hk, afterPair, afterMap, ?_⟩
  intro i j a b _ hj hSucc ha hb hInv
  rcases (next j).mp hj with hjN | eq
  · have hiN := ordinal_transitive E ordN hjN ((hSucc i).mpr (.inr rfl))
    exact prevReduced i j a b hiN hjN hSucc (oldEdge i a hiN ha) (oldEdge j b hjN hb) hInv
  · subst j
    have hiN := (hSucc i).mpr (.inr rfl)
    have hbEq : b = letter := ((edges n b).mp hb).elim
      (fun old => (mem_irrefl E model n old.1).elim) And.right
    obtain ⟨earlier, earlierGraph, last, earlierPair, earlierMap, hLast, earlierAppend⟩ :=
      decompose_successor_word E model hSucc beforePair beforeMap
    obtain ⟨u, uGraph, v, vGraph, hU, _, hV, _, earlierEdges⟩ :=
      (realize_wordAppend E ![earlier, last, before] 0 1 2).mp earlierAppend
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E earlierPair hU
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E beforePair hV
    have hLastEq : a = last := ((earlierEdges i a).mp (oldEdge i a hiN ha)).elim
      (fun old => (mem_irrefl E model i old.1).elim) And.right
    have hiW := ordinal_transitive E ordW hn hiN
    have hEarlier : E earlier words := (codes earlier).mpr
      ((realize_wordCode E ![w, alphabet, earlier] 0 1 2).mpr ⟨i, hiW, earlierGraph, earlierMap, earlierPair⟩)
    exact hNone ⟨earlier, hEarlier, last, hLast, earlierAppend, hLastEq ▸ hbEq ▸ hInv⟩

theorem cancellationStep_preserves_reduced (model : Models E ZF) {w alphabet words inverse before letter after : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hBefore : WordReduced E w alphabet inverse before)
    (hStep : CancellationStep E words alphabet inverse before letter after) : WordReduced E w alphabet inverse after := by
  obtain ⟨hAfter, step⟩ := hStep
  rcases step with ⟨_, last, _, hAppend, _⟩ | ⟨hNone, hAppend⟩
  · have hCode := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords after).mp hAfter
    exact wordReduced_of_append E hCode hAppend hBefore
  · exact wordReduced_append_of_no_cancel E model hOmega hWords hBefore hAfter hAppend hNone

/-- The reduction of an extended word is obtained by one cancellation step. -/
theorem wordReduction_append_step (model : Models E ZF)
    {w alphabet words inverse before letter after x y : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hAppend : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (hBefore : WordReduction E w alphabet words inverse before x)
    (hAfter : WordReduction E w alphabet words inverse after y) :
    CancellationStep E words alphabet inverse x letter y := by
  obtain ⟨zero, product, op, hZero, hGraph, hBeforeFold⟩ := hBefore
  obtain ⟨zero', product', op', hZero', hGraph', hAfterFold⟩ := hAfter
  obtain ⟨canonical, _, unique⟩ := existsUnique_emptyWord (alphabet := alphabet) E model hOmega
  have zeroEq : zero = zero' := (unique zero hZero).trans (unique zero' hZero').symm
  subst zero'
  obtain ⟨rfl, rfl⟩ := reductionGraph_unique E model hGraph hGraph'
  have hInitial := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords zero).mpr
    (emptyWord_is_wordCode E hZero)
  obtain ⟨pair, hPair, hEdge⟩ := wordFold_append_value E model hOmega hGraph.1 hGraph.2.1 hInitial
    hAppend hBeforeFold hAfterFold
  obtain ⟨old, a, hPair', step⟩ := ((hGraph.2.2 pair y).mp hEdge).2
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair hPair'
  exact step

private theorem append_mem (model : Models E ZF) {w alphabet words before letter after : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hBefore : E before words) (hLetter : E letter alphabet)
    (hAppend : Realize E ![before, letter, after] (wordAppend 0 1 2)) : E after words := by
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords
  have beforeCode := (codes before).mp hBefore
  obtain ⟨n, f, k, g, c, hSource, _, _, hk, _, hTarget, hMaps, hc, hEdges⟩ :=
    append_wordCode E model hOmega beforeCode hLetter
  have hCanonical : Realize E ![before, letter, c] (wordAppend 0 1 2) :=
    (realize_wordAppend E ![before, letter, c] 0 1 2).mpr
      ⟨n, f, k, g, hSource, hk, hTarget, ((realize_mapsTo E ![g, k, alphabet] 0 1 2).mp hMaps).1, hEdges⟩
  obtain ⟨v, _, unique⟩ := existsUnique_wordAppend E model hOmega beforeCode hLetter
  have eq : c = after := (unique c hCanonical).trans (unique after hAppend).symm
  exact eq ▸ (codes c).mpr hc

/-- Every result of the internal cancellation fold has no adjacent inverse letters. -/
theorem wordReduction_output_reduced (model : Models E ZF) {w alphabet words inverse code result : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hCode : E code words) (hReduction : WordReduction E w alphabet words inverse code result) :
    WordReduced E w alphabet inverse result := by
  let p : Formula 5 := (Formula.mem 4 2).conj (.all ((wordReduction 0 1 2 3 4 5).imp (wordReduced 0 1 3 5)))
  let params : Fin 4 → M := ![w, alphabet, words, inverse]
  have cal (c : M) : Realize E (Fin.snoc params c) p ↔
      E c words ∧ ∀ r, WordReduction E w alphabet words inverse c r → WordReduced E w alphabet inverse r := by
    simp [p, params, Realize, realize_wordReduction, realize_wordReduced, Fin.snoc, Fin.castPred, Fin.castLT]
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords
  have hAll := word_induction E model hOmega p params (by
    intro n c f hn hEmpty hPair hMap
    apply (cal c).mpr
    refine ⟨(codes c).mpr ((realize_wordCode E ![w, alphabet, c] 0 1 2).mpr ⟨n, hn, f, hMap, hPair⟩), ?_⟩
    rintro r ⟨zero, product, op, hz, hGraph, hFold⟩
    have eq : r = zero := wordFold_empty_value E hEmpty hPair hFold
    exact eq.symm ▸ emptyWord_reduced E hz) (by
    intro before letter after hLetter hAppend ih
    obtain ⟨hBefore, previousReduced⟩ := (cal before).mp ih
    apply (cal after).mpr
    refine ⟨append_mem E model hOmega hWords hBefore hLetter hAppend, ?_⟩
    intro r hAfter
    obtain ⟨previous, ⟨_, hPrev⟩, _⟩ := existsUnique_wordReduction (inverse := inverse) E model hOmega hWords hBefore
    have previousReduction :=
      (realize_wordReduction E ![w, alphabet, words, inverse, before, previous] 0 1 2 3 4 5).mp hPrev
    exact cancellationStep_preserves_reduced E model hOmega hWords (previousReduced previous previousReduction)
      (wordReduction_append_step E model hOmega hWords hAppend previousReduction hAfter))
  exact ((cal code).mp (hAll code ((codes code).mp hCode))).2 result hReduction

#print axioms wordReduction_append_step
#print axioms wordReduction_output_reduced

end OAI.PartitionConsistency.InternalReducedWords
