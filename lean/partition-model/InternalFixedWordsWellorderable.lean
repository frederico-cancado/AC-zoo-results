import InternalFixedLengthWords
import InternalWellOrderedProducts
import InternalWellOrderFromEmbedding
import InternalOmegaInduction

/-! Finite fixed-length word spaces are well-orderable in internal ZF. -/

namespace OAI.PartitionConsistency.InternalFixedWordsWellorderable

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalWordCodes InternalFixedLengthWords InternalWellOrderCodes InternalWellOrderedProducts
open InternalWellOrderFromEmbedding InternalEmbeddingOrdinals InternalLeastCodes InternalSetOperations InternalOmegaInduction

variable {M : Type*} (E : M → M → Prop)

def lengthSlice {n : ℕ} (alphabet len slice : Fin n) : Formula n :=
  rename ![alphabet, len, slice] (.all ((Formula.mem 3 2).iff
    (.ex ((orderedPair 3 1 4).conj (mapsTo 4 1 0)))) : Formula 3)

theorem realize_lengthSlice {n : ℕ} (env : Fin n → M) (alphabet len slice : Fin n) :
    Realize E env (lengthSlice alphabet len slice) ↔ ∀ code, E code (env slice) ↔ ∃ graph,
      OrderedPairSpec E code (env len) graph ∧ Realize E ![graph, env len, env alphabet] (mapsTo 0 1 2) := by
  simp [lengthSlice, Realize, realize_orderedPair, realize_mapsTo, Function.comp_def,
    Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

def fixedWordsWellorderable : Formula 2 :=
  .ex ((lengthSlice 0 1 2).conj (wellorderable 2))

theorem realize_fixedWordsWellorderable (alphabet len : M) :
    Realize E (Fin.snoc ![alphabet] len) fixedWordsWellorderable ↔ ∃ slice,
      (∀ code, E code slice ↔ ∃ graph, OrderedPairSpec E code len graph ∧
        Realize E ![graph, len, alphabet] (mapsTo 0 1 2)) ∧ Realize E ![slice] (wellorderable 0) := by
  simp [fixedWordsWellorderable, Realize, realize_lengthSlice, realize_wellorderable]

/-- Every internal finite length has a well-orderable space of words over a
well-orderable alphabet, including nonstandard finite lengths. This does not
by itself choose the slice orders uniformly over all lengths. -/
theorem fixedLengthWords_wellorderable (model : Models E ZF)
    {w alphabet : M} (omegaSpec : Realize E ![w] (omega 0))
    (alphabetWO : Realize E ![alphabet] (wellorderable 0)) :
    ∀ len, E len w → ∃ slice,
      (∀ code, E code slice ↔ ∃ graph, OrderedPairSpec E code len graph ∧
        Realize E ![graph, len, alphabet] (mapsTo 0 1 2)) ∧ Realize E ![slice] (wellorderable 0) := by
  obtain ⟨words, wordMeaning⟩ := exists_wordCodes E model w alphabet
  have wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2) :=
    (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mpr wordMeaning
  have induction := omega_induction E model omegaSpec fixedWordsWellorderable ![alphabet] (by
    intro zero zeroIn emptyZero
    obtain ⟨slice, sliceSpec⟩ := exists_fixedLengthWords E model wordsSpec zeroIn
    obtain ⟨emptyRel, emptyRealize⟩ := model emptySet IsZFAxiom.emptySet
    have emptyRelSpec := (realize_empty E ![emptyRel] 0).mp emptyRealize
    have atMostOne (x y : M) (hx : E x slice) (hy : E y slice) : x = y := by
      obtain ⟨f, pairF, mapF⟩ := (sliceSpec x).mp hx
      obtain ⟨g, pairG, mapG⟩ := (sliceSpec y).mp hy
      have fOn := ((realize_mapsTo E ![f, zero, alphabet] 0 1 2).mp mapF).1
      have gOn := ((realize_mapsTo E ![g, zero, alphabet] 0 1 2).mp mapG).1
      have fEmpty (p : M) : ¬ E p f := by
        intro hp
        obtain ⟨i, hi, _, _⟩ := ((realize_functionOn E ![f, zero] 0 1).mp fOn).1 p hp
        exact emptyZero i hi
      have gEmpty (p : M) : ¬ E p g := by
        intro hp
        obtain ⟨i, hi, _, _⟩ := ((realize_functionOn E ![g, zero] 0 1).mp gOn).1 p hp
        exact emptyZero i hi
      have same := model_extensionality E model fun p => ⟨fun h => (fEmpty p h).elim, fun h => (gEmpty p h).elim⟩
      subst g
      exact orderedPair_unique E model pairF pairG
    have order : WellOrderCode E slice emptyRel := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x _ edge
        obtain ⟨p, hp, _⟩ := edge
        exact emptyRelSpec p hp
      · intro x y z hx hy hz edge _
        obtain ⟨p, hp, _⟩ := edge
        exact (emptyRelSpec p hp).elim
      · intro x y hx hy
        exact .inl (atMostOne x y hx hy)
      · intro set sub inhabited
        obtain ⟨x, hx⟩ := inhabited
        refine ⟨x, hx, ?_⟩
        intro y hy edge
        obtain ⟨p, hp, _⟩ := edge
        exact emptyRelSpec p hp
    obtain ⟨o, f, presentation⟩ := exists_ordinalPresentation E model order
    have sliceWO : Realize E ![slice] (wellorderable 0) :=
      (realize_wellorderable E ![slice] 0).mpr ⟨o, presentation.ordinal, f, presentation.injection⟩
    exact (realize_fixedWordsWellorderable E alphabet zero).mpr ⟨slice, sliceSpec, sliceWO⟩) (by
    intro n next hn hnext successor ih
    obtain ⟨oldSlice, oldSpec, oldWO⟩ := (realize_fixedWordsWellorderable E alphabet n).mp ih
    obtain ⟨nextSlice, nextSpec⟩ := exists_fixedLengthWords E model wordsSpec hnext
    obtain ⟨oldOrder, oldOrderSpec⟩ := exists_wellOrder_of_wellorderable E model oldWO
    obtain ⟨alphabetOrder, alphabetOrderSpec⟩ := exists_wellOrder_of_wellorderable E model alphabetWO
    obtain ⟨product, productSpec⟩ := exists_cartesian E model oldSlice alphabet
    obtain ⟨productOrder, productOrderSpec, _⟩ :=
      exists_lexProductWellOrder E model oldOrderSpec alphabetOrderSpec productSpec
    obtain ⟨o, f, presentation⟩ := exists_ordinalPresentation E model productOrderSpec
    have productWO : Realize E ![product] (wellorderable 0) :=
      (realize_wellorderable E ![product] 0).mpr ⟨o, presentation.ordinal, f, presentation.injection⟩
    obtain ⟨appendGraph, appendInj, appendSurj, _⟩ :=
      exists_appendSliceBijection E model omegaSpec hn successor oldSpec nextSpec productSpec
    obtain ⟨inverse, inverseInj, _, _⟩ := exists_inverse_bijection E model appendInj appendSurj
    have nextWO := wellorderable_of_injects E model ⟨inverse, inverseInj⟩ productWO
    exact (realize_fixedWordsWellorderable E alphabet next).mpr ⟨nextSlice, nextSpec, nextWO⟩)
  intro len lenIn
  exact (realize_fixedWordsWellorderable E alphabet len).mp (induction len lenIn)

#print axioms fixedLengthWords_wellorderable

end OAI.PartitionConsistency.InternalFixedWordsWellorderable
