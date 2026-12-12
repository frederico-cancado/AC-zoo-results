import InternalWordLexRelation
import InternalWellOrderTransport
import InternalWellOrderedProducts
import InternalFixedWordsWellorderable
import InternalOmegaBounds

/-! One first-difference relation well-orders every fixed finite word slice. -/

namespace OAI.PartitionConsistency.InternalFixedWordsLexOrder

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalWordCodes InternalWordOperations InternalFixedLengthWords
open InternalFixedWordsWellorderable InternalWordLexSuccessor InternalWordLexRelation InternalWellOrderCodes
open InternalWellOrderedProducts InternalWellOrderTransport InternalOmegaInduction InternalSetOperations InternalOrdinalBounds

variable {M : Type*} (E : M → M → Prop)

def fixedWordsLexOrder : Formula 3 :=
  .ex ((lengthSlice 0 2 3).conj (wellOrderCode 3 1))

theorem realize_fixedWordsLexOrder (alphabet rel len : M) :
    Realize E (Fin.snoc ![alphabet, rel] len) fixedWordsLexOrder ↔ ∃ slice,
      (∀ code, E code slice ↔ ∃ graph, OrderedPairSpec E code len graph ∧
        Realize E ![graph, len, alphabet] (mapsTo 0 1 2)) ∧ WellOrderCode E slice rel := by
  simp [fixedWordsLexOrder, Realize, realize_lengthSlice, realize_wellOrderCode]

/-- The same first-difference relation well-orders each internal finite-length
slice of the word space over an internal well-ordered alphabet. -/
theorem exists_uniformFixedWordsLexOrder (model : Models E ZF)
    {w alphabet words letterOrder : M}
    (omegaSpec : Realize E ![w] (omega 0)) (letterWO : WellOrderCode E alphabet letterOrder)
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2)) :
    ∃ rel, (∀ left right, E left words → E right words →
      (EdgeSpec E rel left right ↔ WordLex E letterOrder left right)) ∧
      ∀ len, E len w → ∃ slice,
        (∀ code, E code slice ↔ ∃ graph, OrderedPairSpec E code len graph ∧
          Realize E ![graph, len, alphabet] (mapsTo 0 1 2)) ∧ WellOrderCode E slice rel := by
  obtain ⟨rel, relSpec⟩ := exists_wordLexRelation E model letterOrder words
  have wordsMeaning := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have sliceWord (len slice code : M) (lenIn : E len w)
      (sliceSpec : ∀ c, E c slice ↔ ∃ graph, OrderedPairSpec E c len graph ∧
        Realize E ![graph, len, alphabet] (mapsTo 0 1 2)) (codeIn : E code slice) : E code words := by
    obtain ⟨graph, pair, maps⟩ := (sliceSpec code).mp codeIn
    exact (wordsMeaning code).mpr ((realize_wordCode E ![w, alphabet, code] 0 1 2).mpr ⟨len, lenIn, graph, maps, pair⟩)
  have induction := omega_induction E model omegaSpec fixedWordsLexOrder ![alphabet, rel] (by
    intro zero zeroIn emptyZero
    obtain ⟨slice, sliceSpec⟩ := exists_fixedLengthWords E model wordsSpec zeroIn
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
    have noLex (x y : M) (hx : E x slice) (hy : E y slice) : ¬ EdgeSpec E rel x y := by
      intro edge
      have compare := (relSpec x y (sliceWord zero slice x zeroIn sliceSpec hx)
        (sliceWord zero slice y zeroIn sliceSpec hy)).mp edge
      obtain ⟨n, f, g, pairF, pairG, i, a, b, hi, _⟩ := compare
      obtain ⟨realF, realPair, _⟩ := (sliceSpec x).mp hx
      have same := (orderedPair_injective E pairF realPair).1
      subst n
      exact emptyZero i hi
    have order : WellOrderCode E slice rel := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx before
        exact noLex x x hx hx before
      · intro x y z hx hy hz before _
        exact (noLex x y hx hy before).elim
      · intro x y hx hy
        exact .inl (atMostOne x y hx hy)
      · intro set sub inhabited
        obtain ⟨x, hx⟩ := inhabited
        exact ⟨x, hx, fun y hy edge => noLex y x (sub y hy) (sub x hx) edge⟩
    exact (realize_fixedWordsLexOrder E alphabet rel zero).mpr ⟨slice, sliceSpec, order⟩) (by
    intro n next hn hnext successor ih
    obtain ⟨oldSlice, oldSpec, oldOrder⟩ := (realize_fixedWordsLexOrder E alphabet rel n).mp ih
    obtain ⟨nextSlice, nextSpec⟩ := exists_fixedLengthWords E model wordsSpec hnext
    obtain ⟨product, productSpec⟩ := exists_cartesian E model oldSlice alphabet
    obtain ⟨productRel, productOrder, productLex⟩ := exists_lexProductWellOrder E model oldOrder letterWO productSpec
    obtain ⟨appendGraph, appendInj, appendSurj, appendEdges⟩ :=
      exists_appendSliceBijection E model omegaSpec hn successor oldSpec nextSpec productSpec
    have cart := (realize_cartesian E ![product, oldSlice, alphabet] 0 1 2).mp productSpec
    have ordinalN := ordinal_of_mem E model (InternalOmegaBounds.omega_is_ordinal E model omegaSpec) hn
    have preserves (p q u v : M) (hp : E p product) (hq : E q product)
        (pu : EdgeSpec E appendGraph p u) (qv : EdgeSpec E appendGraph q v) :
        EdgeSpec E rel u v ↔ EdgeSpec E productRel p q := by
      obtain ⟨_, left, a, pairP, appendU⟩ := (appendEdges p u).mp pu
      obtain ⟨_, right, b, pairQ, appendV⟩ := (appendEdges q v).mp qv
      obtain ⟨left', a', leftIn, aIn, pairP'⟩ := (cart p).mp hp
      obtain ⟨right', b', rightIn, bIn, pairQ'⟩ := (cart q).mp hq
      obtain ⟨sameL, sameA⟩ := orderedPair_injective E pairP' pairP
      obtain ⟨sameR, sameB⟩ := orderedPair_injective E pairQ' pairQ
      subst left'
      subst a'
      subst right'
      subst b'
      obtain ⟨f, pairF, mapF⟩ := (oldSpec left).mp leftIn
      obtain ⟨g, pairG, mapG⟩ := (oldSpec right).mp rightIn
      have appendMap := (realize_mapsTo E ![appendGraph, product, nextSlice] 0 1 2).mp
        ((realize_injection E ![appendGraph, product, nextSlice] 0 1 2).mp appendInj).1
      have uIn := appendMap.2 p u hp pu
      have vIn := appendMap.2 q v hq qv
      have oldCompare := relSpec left right (sliceWord n oldSlice left hn oldSpec leftIn)
        (sliceWord n oldSlice right hn oldSpec rightIn)
      rw [relSpec u v (sliceWord next nextSlice u hnext nextSpec uIn)
        (sliceWord next nextSlice v hnext nextSpec vIn),
        wordLex_append E model ordinalN successor pairF pairG mapF mapG appendU appendV,
        productLex p q hp hq]
      constructor
      · intro compare
        refine ⟨left, a, right, b, pairP, pairQ, ?_⟩
        exact compare.elim (fun h => .inl (oldCompare.mpr h)) .inr
      · rintro ⟨left', a', right', b', pp, pq, compare⟩
        obtain ⟨eqL, eqA⟩ := orderedPair_injective E pp pairP
        obtain ⟨eqR, eqB⟩ := orderedPair_injective E pq pairQ
        subst left'
        subst a'
        subst right'
        subst b'
        exact compare.elim (fun h => .inl (oldCompare.mp h)) .inr
    have nextOrder := wellOrder_of_bijection E model productOrder appendInj appendSurj preserves
    exact (realize_fixedWordsLexOrder E alphabet rel next).mpr ⟨nextSlice, nextSpec, nextOrder⟩)
  exact ⟨rel, relSpec, fun len lenIn => (realize_fixedWordsLexOrder E alphabet rel len).mp (induction len lenIn)⟩

#print axioms realize_fixedWordsLexOrder
#print axioms exists_uniformFixedWordsLexOrder

end OAI.PartitionConsistency.InternalFixedWordsLexOrder
