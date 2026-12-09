import InternalWordCodes
import InternalFiniteSets

/-!
# Appending a letter in an arbitrary ZF model

An internal finite word is represented by a set graph on a member of the
model's omega. Appending a letter gives a graph on the internal successor.
The old positions are unchanged and the new last position holds the letter.
-/

namespace OAI.PartitionConsistency.InternalWordOperations

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalFiniteSets InternalWordCodes

variable {M : Type*} (E : M → M → Prop)

/-- Internal successors are determined uniquely by their membership prescription. -/
theorem successor_unique (model : Models E ZF) {n k l : M}
    (hk : SuccessorSpec E k n) (hl : SuccessorSpec E l n) : k = l :=
  model_extensionality E model fun z => (hk z).trans (hl z).symm

/-- An edge of the appended graph at an old position, or its new final position. -/
def appendEdge {n : ℕ} (old length letter i a : Fin n) : Formula n :=
  ((Formula.mem i length).conj (edge old i a)).disj
    ((Formula.equal i length).conj (Formula.equal a letter))

theorem realize_appendEdge {n : ℕ} (v : Fin n → M) (old length letter i a : Fin n) :
    Realize E v (appendEdge old length letter i a) ↔
      (E (v i) (v length) ∧ EdgeSpec E (v old) (v i) (v a)) ∨ (v i = v length ∧ v a = v letter) := by
  simp only [appendEdge, Realize, realize_edge]

/-- Exact matching of edges determines an internal function graph. -/
theorem functionGraph_ext (model : Models E ZF) {f g length : M}
    (hf : Realize E ![f, length] (functionOn 0 1))
    (hg : Realize E ![g, length] (functionOn 0 1))
    (same : ∀ i a, EdgeSpec E f i a ↔ EdgeSpec E g i a) : f = g := by
  have inclusion {x y : M} (xGraph : Realize E ![x, length] (functionOn 0 1))
      (edgeSub : ∀ i a, EdgeSpec E x i a → EdgeSpec E y i a) : ∀ p, E p x → E p y := by
    intro p hp
    obtain ⟨i, _, a, hPair⟩ := ((realize_functionOn E ![x, length] 0 1).mp xGraph).1 p hp
    obtain ⟨q, hq, qPair⟩ := edgeSub i a ⟨p, hp, hPair⟩
    exact (orderedPair_unique E model qPair hPair) ▸ hq
  exact model_extensionality E model fun p =>
    ⟨inclusion hf (fun i a => (same i a).mp) p, inclusion hg (fun i a => (same i a).mpr) p⟩

/-- The internal extension of a word graph by a letter exists and is unique. -/
theorem existsUnique_appendGraph (model : Models E ZF) {f n k alphabet letter : M}
    (hNext : SuccessorSpec E k n) (hOld : Realize E ![f, n, alphabet] (mapsTo 0 1 2))
    (hLetter : E letter alphabet) :
    ∃! g, Realize E ![g, k, alphabet] (mapsTo 0 1 2) ∧
      ∀ i a, EdgeSpec E g i a ↔ (E i n ∧ EdgeSpec E f i a) ∨ (i = n ∧ a = letter) := by
  have maps := (realize_mapsTo E ![f, n, alphabet] 0 1 2).mp hOld
  obtain ⟨g, hGraph, hEdges⟩ := exists_extendedGraph E model (b := letter) maps.1 (mem_irrefl E model n) hNext
  have hSpec (i a : M) : EdgeSpec E g i a ↔
      (E i n ∧ EdgeSpec E f i a) ∨ (i = n ∧ a = letter) :=
    (hEdges i a).trans or_comm
  have hMaps : Realize E ![g, k, alphabet] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![g, k, alphabet] 0 1 2).mpr ⟨hGraph, fun i a _ h => ?_⟩
    rcases (hSpec i a).mp h with ⟨hi, he⟩ | ⟨_, rfl⟩
    · exact maps.2 i a hi he
    · exact hLetter
  refine ⟨g, ⟨hMaps, hSpec⟩, ?_⟩
  rintro other ⟨hOther, hOtherSpec⟩
  exact functionGraph_ext E model ((realize_mapsTo E ![other, k, alphabet] 0 1 2).mp hOther).1
    hGraph (fun i a => (hOtherSpec i a).trans (hSpec i a).symm)

/-- Appending a letter to any word code gives a code at the next internal length. -/
theorem append_wordCode (model : Models E ZF) {w alphabet code letter : M}
    (hOmega : Realize E ![w] (omega 0)) (hCode : Realize E ![w, alphabet, code] (wordCode 0 1 2))
    (hLetter : E letter alphabet) :
    ∃ n f k g appended, OrderedPairSpec E code n f ∧ E n w ∧
      Realize E ![f, n, alphabet] (mapsTo 0 1 2) ∧ SuccessorSpec E k n ∧ E k w ∧
      OrderedPairSpec E appended k g ∧ Realize E ![g, k, alphabet] (mapsTo 0 1 2) ∧
      Realize E ![w, alphabet, appended] (wordCode 0 1 2) ∧
      ∀ i a, EdgeSpec E g i a ↔ (E i n ∧ EdgeSpec E f i a) ∨ (i = n ∧ a = letter) := by
  obtain ⟨n, hn, f, hMaps, hPair⟩ := (realize_wordCode E ![w, alphabet, code] 0 1 2).mp hCode
  have hInd := ((realize_omega E ![w] 0).mp hOmega).1
  obtain ⟨k, hk, hNext⟩ := hInd.2 n hn
  obtain ⟨g, ⟨hNew, hEdges⟩, _⟩ := existsUnique_appendGraph E model hNext hMaps hLetter
  obtain ⟨appended, hAppended⟩ := orderedPair_exists E model k g
  exact ⟨n, f, k, g, appended, hPair, hn, hMaps, hNext, hk, hAppended, hNew,
    (realize_wordCode E ![w, alphabet, appended] 0 1 2).mpr ⟨k, hk, g, hNew, hAppended⟩, hEdges⟩

/-- `appended` is obtained from `old` by appending `letter`. Its graph has exactly the specified edges. -/
def wordAppend {n : ℕ} (old letter appended : Fin n) : Formula n :=
  let edges : Formula 7 := .all (.all ((edge 6 7 8).iff (appendEdge 4 3 1 7 8)))
  let body : Formula 7 := (orderedPair 0 3 4).conj ((successor 5 3).conj
    ((orderedPair 2 5 6).conj ((functionOn 6 5).conj edges)))
  rename ![old, letter, appended] (.ex (.ex (.ex (.ex body))) : Formula 3)

theorem realize_wordAppend {n : ℕ} (v : Fin n → M) (old letter appended : Fin n) :
    Realize E v (wordAppend old letter appended) ↔
      ∃ len f next g, OrderedPairSpec E (v old) len f ∧ SuccessorSpec E next len ∧
        OrderedPairSpec E (v appended) next g ∧ Realize E ![g, next] (functionOn 0 1) ∧
        ∀ i a, EdgeSpec E g i a ↔ (E i len ∧ EdgeSpec E f i a) ∨ (i = len ∧ a = v letter) := by
  simp [wordAppend, Realize, realize_orderedPair, realize_successor, realize_functionOn,
    realize_edge, realize_appendEdge, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT, ← iff_def]

/-- Word append is a total single-valued first-order operation on internal word codes and letters. -/
theorem existsUnique_wordAppend (model : Models E ZF) {w alphabet code letter : M}
    (hOmega : Realize E ![w] (omega 0)) (hCode : Realize E ![w, alphabet, code] (wordCode 0 1 2))
    (hLetter : E letter alphabet) :
    ∃! appended, Realize E ![code, letter, appended] (wordAppend 0 1 2) := by
  obtain ⟨n, f, k, g, appended, hPair, _, _, hNext, _, hAppended, hNew, _, hEdges⟩ :=
    append_wordCode E model hOmega hCode hLetter
  have hGraph := ((realize_mapsTo E ![g, k, alphabet] 0 1 2).mp hNew).1
  refine ⟨appended, (realize_wordAppend E ![code, letter, appended] 0 1 2).mpr
    ⟨n, f, k, g, hPair, hNext, hAppended, hGraph, hEdges⟩, ?_⟩
  intro other hOther
  obtain ⟨n', f', k', g', hPair', hNext', hAppended', hGraph', hEdges'⟩ :=
    (realize_wordAppend E ![code, letter, other] 0 1 2).mp hOther
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair hPair'
  obtain rfl := successor_unique E model hNext hNext'
  obtain rfl := functionGraph_ext E model hGraph hGraph' (fun i a => (hEdges i a).trans (hEdges' i a).symm)
  exact orderedPair_unique E model hAppended' hAppended

end OAI.PartitionConsistency.InternalWordOperations
