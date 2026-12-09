import InternalWordOperations
import InternalOmegaInduction

/-!
# Induction on internal finite words

Graph restriction removes the last position from a successor-length word.
The removed value and the restricted graph recover the original code under
the first-order append relation. Applying internal omega induction to the
formula that every word of a given length satisfies a property then gives
word induction in any membership structure satisfying ZF.
-/

namespace OAI.PartitionConsistency.InternalWordInduction

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalOmegaInduction

variable {M : Type*} (E : M → M → Prop)

/-- Every edge of a function graph starts in its internal domain. -/
theorem edge_mem_domain {f domain i a : M} (graph : Realize E ![f, domain] (functionOn 0 1))
    (h : EdgeSpec E f i a) : E i domain := by
  obtain ⟨pair, inGraph, asPair⟩ := h
  obtain ⟨input, hInput, output, asGraphPair⟩ :=
    ((realize_functionOn E ![f, domain] 0 1).mp graph).1 pair inGraph
  exact (orderedPair_injective E asPair asGraphPair).1.symm ▸ hInput

/-- A successor-length word is the append of its restriction and its last letter. -/
theorem decompose_successor_word (model : Models E ZF) {alphabet code len next graph : M}
    (nextLength : SuccessorSpec E next len) (hCode : OrderedPairSpec E code next graph)
    (hMaps : Realize E ![graph, next, alphabet] (mapsTo 0 1 2)) :
    ∃ before initialGraph letter, OrderedPairSpec E before len initialGraph ∧
      Realize E ![initialGraph, len, alphabet] (mapsTo 0 1 2) ∧ E letter alphabet ∧
      Realize E ![before, letter, code] (wordAppend 0 1 2) := by
  have function := (realize_mapsTo E ![graph, next, alphabet] 0 1 2).mp hMaps
  have total := ((realize_functionOn E ![graph, next] 0 1).mp function.1).2
  have lastPosition : E len next := (nextLength len).mpr (.inr rfl)
  obtain ⟨letter, lastEdge, lastUnique⟩ := total len lastPosition
  have letterInAlphabet := function.2 len letter lastPosition lastEdge
  have includes (i : M) (hi : E i len) : E i next := (nextLength i).mpr (.inl hi)
  obtain ⟨initialGraph, hPrefix, hPrefixEdges⟩ := exists_graphRestriction E model function.1 includes
  have prefixMaps : Realize E ![initialGraph, len, alphabet] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![initialGraph, len, alphabet] 0 1 2).mpr ⟨hPrefix, fun i a hi h => ?_⟩
    exact function.2 i a (includes i hi) ((hPrefixEdges i a).mp h).2
  obtain ⟨before, hBefore⟩ := orderedPair_exists E model len initialGraph
  refine ⟨before, initialGraph, letter, hBefore, prefixMaps, letterInAlphabet,
    (realize_wordAppend E ![before, letter, code] 0 1 2).mpr
      ⟨len, initialGraph, next, graph, hBefore, nextLength, hCode, function.1, ?_⟩⟩
  intro i a
  constructor
  · intro edge
    rcases (nextLength i).mp (edge_mem_domain E function.1 edge) with before | last
    · exact .inl ⟨before, (hPrefixEdges i a).mpr ⟨before, edge⟩⟩
    · exact .inr ⟨last, lastUnique a (last ▸ edge)⟩
  · rintro (⟨_, oldEdge⟩ | ⟨rfl, rfl⟩)
    · exact ((hPrefixEdges i a).mp oldEdge).2
    · exact lastEdge

/-- Over a specified alphabet, every code of the indicated length satisfies `p`. -/
def allWordsOfLength {n : ℕ} (p : Formula (n + 1)) : Formula (n + 2) :=
  let alphabet : Fin (n + 4) := (Fin.last n).castSucc.castSucc.castSucc
  let len : Fin (n + 4) := (Fin.last (n + 1)).castSucc.castSucc
  let code : Fin (n + 4) := (Fin.last (n + 2)).castSucc
  let graph : Fin (n + 4) := Fin.last (n + 3)
  let isCode : Formula (n + 3) := .ex ((orderedPair code len graph).conj (mapsTo graph len alphabet))
  let property : Formula (n + 3) := rename
    (Fin.lastCases (Fin.last (n + 2)) (fun i => i.castSucc.castSucc.castSucc)) p
  .all (isCode.imp property)

theorem realize_allWordsOfLength {n : ℕ} (p : Formula (n + 1)) (params : Fin n → M) (alphabet len : M) :
    Realize E (Fin.snoc (Fin.snoc params alphabet) len) (allWordsOfLength p) ↔
      ∀ w, (∃ f, OrderedPairSpec E w len f ∧ Realize E ![f, len, alphabet] (mapsTo 0 1 2)) →
        Realize E (Fin.snoc params w) p := by
  have env (w : M) : Fin.snoc (Fin.snoc (Fin.snoc params alphabet) len) w ∘
      Fin.lastCases (Fin.last (n + 2)) (fun i : Fin n => i.castSucc.castSucc.castSucc) =
      Fin.snoc params w := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  simp only [allWordsOfLength, Formula.Realize, realize_orderedPair, realize_mapsTo,
    Fin.snoc_last, Fin.snoc_castSucc, realize_rename, env]
  rfl

/-- A first-order property holds of every internal finite word if it holds of empty words
and is preserved by appending any alphabet letter. -/
theorem word_induction {n : ℕ} (model : Models E ZF) {w alphabet : M}
    (hOmega : Realize E ![w] (omega 0)) (p : Formula (n + 1)) (params : Fin n → M)
    (base : ∀ len code f, E len w → EmptySpec E len → OrderedPairSpec E code len f →
      Realize E ![f, len, alphabet] (mapsTo 0 1 2) → Realize E (Fin.snoc params code) p)
    (step : ∀ before letter code, E letter alphabet →
      Realize E ![before, letter, code] (wordAppend 0 1 2) →
      Realize E (Fin.snoc params before) p → Realize E (Fin.snoc params code) p) :
    ∀ code, Realize E ![w, alphabet, code] (wordCode 0 1 2) → Realize E (Fin.snoc params code) p := by
  have allLengths := omega_induction E model hOmega (allWordsOfLength p) (Fin.snoc params alphabet) (by
    intro len lenIn lenEmpty
    apply (realize_allWordsOfLength E p params alphabet len).mpr
    rintro code ⟨f, pair, maps⟩
    exact base len code f lenIn lenEmpty pair maps) (by
    intro len next _ _ hNext hOld
    apply (realize_allWordsOfLength E p params alphabet next).mpr
    rintro code ⟨f, pair, maps⟩
    obtain ⟨before, initialGraph, letter, hBefore, hPrefix, hLetter, hAppend⟩ :=
      decompose_successor_word E model hNext pair maps
    exact step before letter code hLetter hAppend
      ((realize_allWordsOfLength E p params alphabet len).mp hOld before ⟨initialGraph, hBefore, hPrefix⟩))
  intro code hCode
  obtain ⟨len, hLen, f, hMaps, hPair⟩ := (realize_wordCode E ![w, alphabet, code] 0 1 2).mp hCode
  exact (realize_allWordsOfLength E p params alphabet len).mp (allLengths len hLen) code ⟨f, hPair, hMaps⟩

end OAI.PartitionConsistency.InternalWordInduction
