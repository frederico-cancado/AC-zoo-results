import InternalWordMonoid
import InternalReductionInvariance

/-!
# The internal product of reduced words

Separation gives the reduced-word set. Its operation is concatenation
followed by internal reduction, collected as a function graph by Replacement.
Reduced words are fixed by the reduction.
-/

namespace OAI.PartitionConsistency.InternalReducedProduct

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalSetOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFoldLaws
open InternalWordConcatenation InternalWordReduction InternalReducedWords InternalReductionInvariance
open InternalWordMonoid

variable {M : Type*} (E : M → M → Prop)

theorem wordReduction_fixes_reduced (model : Models E ZF) {w alphabet words inverse code result : M}
    (hW : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (reduced : WordReduced E w alphabet inverse code) (normalized : WordReduction E w alphabet words inverse code result) :
    result = code := by
  let p : Formula 5 := (Formula.mem 4 2).conj ((wordReduced 0 1 3 4).imp
    (.all ((wordReduction 0 1 2 3 4 5).imp (Formula.equal 5 4))))
  let env : Fin 4 → M := ![w, alphabet, words, inverse]
  have meaning (c : M) : Realize E (Fin.snoc env c) p ↔ E c words ∧
      (WordReduced E w alphabet inverse c → ∀ r, WordReduction E w alphabet words inverse c r → r = c) := by
    simp only [p, env, Realize, realize_wordReduced, realize_wordReduction]
    rfl
  have codeSet := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords
  have all := word_induction E model hW p env (by
    intro n c f hn empty pair maps
    apply (meaning c).mpr
    have hCode := (realize_wordCode E ![w, alphabet, c] 0 1 2).mpr ⟨n, hn, f, maps, pair⟩
    refine ⟨(codeSet c).mpr hCode, fun _ out normalization => ?_⟩
    obtain ⟨zero, _, _, hz, _, fold⟩ := normalization
    have rel := wordFold_empty_value E empty pair fold
    obtain ⟨expected, _, unique⟩ := existsUnique_emptyWord (alphabet := alphabet) E model hW
    have eq := (unique zero hz).trans (unique c ⟨n, f, hn, empty, pair, maps⟩).symm
    exact rel.trans eq) (by
    intro before letter after hLetter append ih
    obtain ⟨hBefore, fixed⟩ := (meaning before).mp ih
    have hAfter := append_mem_wordSet E model hW hWords hBefore hLetter append
    refine (meaning after).mpr ⟨hAfter, fun red out hOut => ?_⟩
    have beforeReduced := wordReduced_of_append E ((codeSet before).mp hBefore) append red
    obtain ⟨previous, ⟨_, hPrevious⟩, _⟩ := existsUnique_wordReduction (inverse := inverse) E model hW hWords hBefore
    have prev := (realize_wordReduction E ![w, alphabet, words, inverse, before, previous] 0 1 2 3 4 5).mp hPrevious
    have eq := fixed beforeReduced previous prev
    subst previous
    have cancels := wordReduction_append_step E model hW hWords append prev hOut
    obtain ⟨x, _, unique⟩ := existsUnique_cancellationStep (inverse := inverse) E model hW hWords hBefore hLetter
    have expected : CancellationStep E words alphabet inverse before letter after :=
      ⟨hAfter, .inr ⟨no_cancel_of_reduced_append E red append, append⟩⟩
    exact (unique out cancels).trans (unique after expected).symm)
  exact ((meaning code).mp (all code (wordReduced_code E reduced))).2 reduced result normalized

theorem exists_reducedWordSet (model : Models E ZF) {w alphabet words inverse : M}
    (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2)) :
    ∃ reduced, ∀ x, E x reduced ↔ WordReduced E w alphabet inverse x := by
  let φ : Formula 4 := wordReduced 0 1 2 3
  obtain ⟨R, hR⟩ := (realize_separation E φ).mp (model _ (IsZFAxiom.separation φ)) ![w, alphabet, inverse] words
  refine ⟨R, fun x => ?_⟩
  have meaning : Realize E (Fin.snoc ![w, alphabet, inverse] x) φ ↔ WordReduced E w alphabet inverse x :=
    realize_wordReduced E (Fin.snoc ![w, alphabet, inverse] x) 0 1 2 3
  have reducedInWords (hx : WordReduced E w alphabet inverse x) : E x words :=
    ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords x).mpr (wordReduced_code E hx)
  exact (hR x).trans ⟨fun h => meaning.mp h.2, fun h => ⟨reducedInWords h, meaning.mpr h⟩⟩

def ReducedProduct (w alphabet words inverse left right value : M) : Prop :=
  ∃ raw, WordConcatenation E w alphabet words left right raw ∧ WordReduction E w alphabet words inverse raw value

def reducedProduct {n : ℕ} (w alphabet words inverse left right value : Fin n) : Formula n :=
  rename ![w, alphabet, words, inverse, left, right, value]
    (.ex ((wordConcatenation 0 1 2 4 5 7).conj (wordReduction 0 1 2 3 7 6)) : Formula 7)

theorem realize_reducedProduct {n : ℕ} (v : Fin n → M) (w alphabet words inverse left right value : Fin n) :
    Realize E v (reducedProduct w alphabet words inverse left right value) ↔
      ReducedProduct E (v w) (v alphabet) (v words) (v inverse) (v left) (v right) (v value) := by
  simp [reducedProduct, ReducedProduct, Realize, realize_wordReduction, realize_wordConcatenation,
    Function.comp_def, Fin.snoc, Fin.castLT]

theorem existsUnique_reducedProduct (model : Models E ZF) {w alphabet words inverse left right : M}
    (hW : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hl : E left words) (hr : E right words) : ∃! y, WordReduced E w alphabet inverse y ∧
      ReducedProduct E w alphabet words inverse left right y := by
  obtain ⟨raw, concat, cUnique⟩ := existsUnique_concatenation E model hW hWords hl hr
  have rawIn := wordConcatenation_mem E concat
  obtain ⟨value, ⟨_, red⟩, rUnique⟩ := existsUnique_wordReduction (inverse := inverse) E model hW hWords rawIn
  have redAt (x : M) := realize_wordReduction E ![w, alphabet, words, inverse, raw, x] 0 1 2 3 4 5
  have hRed := (redAt value).mp red
  refine ⟨value, ⟨wordReduction_output_reduced E model hW hWords rawIn hRed, raw, concat, hRed⟩, ?_⟩
  rintro other ⟨hReduced, raw', conc', red'⟩
  have same := cUnique raw' conc'
  subst raw'
  exact rUnique other ⟨((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords other).mpr
    (wordReduced_code E hReduced), (redAt other).mpr red'⟩

def reducedProductAtPair {n : ℕ} (w alphabet words inverse pair result : Fin n) : Formula n :=
  rename ![w, alphabet, words, inverse, pair, result]
    (.ex (.ex ((orderedPair 4 6 7).conj (reducedProduct 0 1 2 3 6 7 5))) : Formula 6)

theorem realize_reducedProductAtPair {n : ℕ} (v : Fin n → M)
    (w alphabet words inverse pair result : Fin n) :
    Realize E v (reducedProductAtPair w alphabet words inverse pair result) ↔
      ∃ left right, OrderedPairSpec E (v pair) left right ∧
        ReducedProduct E (v w) (v alphabet) (v words) (v inverse) left right (v result) := by
  simp [reducedProductAtPair, Realize, realize_orderedPair, realize_reducedProduct,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- A multiplication graph on the actual model set of reduced words. -/
theorem exists_reducedProductGraph (model : Models E ZF) {w alphabet words inverse : M}
    (hW : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2)) :
    ∃ reduced product op,
      (∀ x, E x reduced ↔ WordReduced E w alphabet inverse x) ∧
      Realize E ![product, reduced, reduced] (cartesian 0 1 2) ∧
      Realize E ![op, product, reduced] (mapsTo 0 1 2) ∧
      ∀ pair left right result, OrderedPairSpec E pair left right →
        (EdgeSpec E op pair result ↔ E left reduced ∧ E right reduced ∧
          ReducedProduct E w alphabet words inverse left right result) := by
  obtain ⟨reduced, members⟩ := exists_reducedWordSet (inverse := inverse) E model hWords
  obtain ⟨product, hProduct⟩ := exists_cartesian E model reduced reduced
  have cart := (realize_cartesian E ![product, reduced, reduced] 0 1 2).mp hProduct
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords
  have inWords (x : M) (hx : E x reduced) : E x words :=
    (codes x).mpr (wordReduced_code E ((members x).mp hx))
  let p : Formula 6 := reducedProductAtPair 0 1 2 3 4 5
  let env : Fin 4 → M := ![w, alphabet, words, inverse]
  have meaning (pair result : M) : Realize E (Fin.snoc (Fin.snoc env pair) result) p ↔
      ∃ left right, OrderedPairSpec E pair left right ∧
        ReducedProduct E w alphabet words inverse left right result :=
    realize_reducedProductAtPair E (Fin.snoc (Fin.snoc env pair) result) 0 1 2 3 4 5
  have output (x y r : M) (h : ReducedProduct E w alphabet words inverse x y r) :
      WordReduced E w alphabet inverse r := by
    obtain ⟨raw, concat, normalize⟩ := h
    exact wordReduction_output_reduced E model hW hWords (wordConcatenation_mem E concat) normalize
  obtain ⟨op, func, graph⟩ := exists_functionGraph E model p env product (by
    intro pair hp
    obtain ⟨left, right, hl, hr, ordered⟩ := (cart pair).mp hp
    obtain ⟨r, ⟨_, hrp⟩, unique⟩ := existsUnique_reducedProduct (inverse := inverse) E model hW hWords
      (inWords left hl) (inWords right hr)
    refine ⟨r, (meaning pair r).mpr ⟨left, right, ordered, hrp⟩, ?_⟩
    intro other hOther
    obtain ⟨left', right', ordered', value⟩ := (meaning pair other).mp hOther
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered ordered'
    exact unique other ⟨output left right other value, value⟩)
  have edges (pair result : M) : EdgeSpec E op pair result ↔ E pair product ∧
      ∃ left right, OrderedPairSpec E pair left right ∧
        ReducedProduct E w alphabet words inverse left right result :=
    ((realize_edge E ![op, pair, result] 0 1 2).symm.trans (graph pair result)).trans
      (and_congr_right fun _ => meaning pair result)
  refine ⟨reduced, product, op, members, hProduct, ?_, ?_⟩
  · apply (realize_mapsTo E ![op, product, reduced] 0 1 2).mpr
    refine ⟨func, fun pair result hp edge => ?_⟩
    obtain ⟨left, right, _, _, ordered⟩ := (cart pair).mp hp
    obtain ⟨_, left', right', ordered', value⟩ := (edges pair result).mp edge
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered ordered'
    exact (members result).mpr (output left right result value)
  · intro pair left right result ordered
    constructor
    · rintro edge
      obtain ⟨hp, l, r, ordered', value⟩ := (edges pair result).mp edge
      obtain ⟨x, y, hx, hy, ordered''⟩ := (cart pair).mp hp
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered ordered'
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered ordered''
      exact ⟨hx, hy, value⟩
    · rintro ⟨hl, hr, value⟩
      exact (edges pair result).mpr ⟨(cart pair).mpr ⟨left, right, hl, hr, ordered⟩,
        left, right, ordered, value⟩

theorem reducedProduct_empty (model : Models E ZF) {w alphabet words inverse zero x : M}
    (hW : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hZero : EmptyWord E w alphabet zero) (hx : WordReduced E w alphabet inverse x) :
    ReducedProduct E w alphabet words inverse zero x x ∧
      ReducedProduct E w alphabet words inverse x zero x := by
  have hm := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords x).mpr (wordReduced_code E hx)
  obtain ⟨r, ⟨_, h⟩, _⟩ := existsUnique_wordReduction (inverse := inverse) E model hW hWords hm
  have hRed : WordReduction E w alphabet words inverse x r :=
    (realize_wordReduction E ![w, alphabet, words, inverse, x, r] 0 1 2 3 4 5).mp h
  have eq : r = x := wordReduction_fixes_reduced E model hW hWords hx hRed
  rw [eq] at hRed
  exact ⟨⟨x, wordConcatenation_empty_left E model hW hWords hZero hm, hRed⟩,
    x, wordConcatenation_empty_right E model hW hWords hm hZero, hRed⟩

end OAI.PartitionConsistency.InternalReducedProduct
