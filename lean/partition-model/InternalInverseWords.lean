import InternalWordMonoid

/-!
# Reversal of internal signed words

A fold starts at the empty word and prepends the inverse of each new letter.
Both the transition and the resulting reversal are internal function graphs.
-/

namespace OAI.PartitionConsistency.InternalInverseWords

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalSetOperations
open InternalWordCodes InternalWordOperations InternalWordFold InternalWordFoldLaws
open InternalWordConcatenation InternalWordReduction InternalWordMonoid

variable {M : Type*} (E : M → M → Prop)

def PrependInverse (w alphabet words inverse zero state letter output : M) : Prop :=
  ∃ opposite singleton, EdgeSpec E inverse letter opposite ∧
    Realize E ![zero, opposite, singleton] (wordAppend 0 1 2) ∧
    WordConcatenation E w alphabet words singleton state output

def prependInverseAtPair {n : ℕ} (w alphabet words inverse zero pair output : Fin n) : Formula n :=
  let body : Formula 11 := (orderedPair 5 7 8).conj ((edge 3 8 9).conj
    ((wordAppend 4 9 10).conj (wordConcatenation 0 1 2 10 7 6)))
  rename ![w, alphabet, words, inverse, zero, pair, output] (.ex (.ex (.ex (.ex body))) : Formula 7)

theorem realize_prependInverseAtPair {n : ℕ} (v : Fin n → M)
    (w alphabet words inverse zero pair output : Fin n) :
    Realize E v (prependInverseAtPair w alphabet words inverse zero pair output) ↔
      ∃ state letter, OrderedPairSpec E (v pair) state letter ∧
        PrependInverse E (v w) (v alphabet) (v words) (v inverse) (v zero) state letter (v output) := by
  simp [prependInverseAtPair, PrependInverse, Realize, realize_orderedPair, realize_edge,
    realize_wordAppend, realize_wordConcatenation, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

theorem existsUnique_prependInverse (model : Models E ZF) {w alphabet words inverse zero state letter : M}
    (hW : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInverse : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hZero : E zero words) (hState : E state words) (hLetter : E letter alphabet) :
    ∃! value, PrependInverse E w alphabet words inverse zero state letter value := by
  have into := (realize_mapsTo E ![inverse, alphabet, alphabet] 0 1 2).mp hInverse
  obtain ⟨b, hb, uniqueB⟩ := ((realize_functionOn E ![inverse, alphabet] 0 1).mp into.1).2 letter hLetter
  have hbMem := into.2 letter b hLetter hb
  obtain ⟨singleton, hs, append⟩ := exists_append_in_wordSet E model hW hWords hZero hbMem
  obtain ⟨value, concat, uniqueValue⟩ := existsUnique_concatenation E model hW hWords hs hState
  refine ⟨value, ⟨b, singleton, hb, append, concat⟩, ?_⟩
  rintro other ⟨b', singleton', hb', append', concat'⟩
  have eq := uniqueB b' hb'
  subst b'
  have hCode := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords zero).mp hZero
  obtain ⟨_, _, uniqueAppend⟩ := existsUnique_wordAppend E model hW hCode hbMem
  have same := (uniqueAppend singleton' append').trans (uniqueAppend singleton append).symm
  subst singleton'
  exact uniqueValue other concat'

def InvertingGraph (w alphabet words inverse zero product op : M) : Prop :=
  Realize E ![product, words, alphabet] (cartesian 0 1 2) ∧
    Realize E ![op, product, words] (mapsTo 0 1 2) ∧
    ∀ state letter result, StepValue E op state letter result ↔ E state words ∧ E letter alphabet ∧
      PrependInverse E w alphabet words inverse zero state letter result

theorem exists_invertingGraph (model : Models E ZF) {w alphabet words inverse zero : M}
    (hW : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInverse : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2)) (hZero : E zero words) :
    ∃ product op, InvertingGraph E w alphabet words inverse zero product op := by
  obtain ⟨product, hProduct⟩ := exists_cartesian E model words alphabet
  have cart := (realize_cartesian E ![product, words, alphabet] 0 1 2).mp hProduct
  let p : Formula 7 := prependInverseAtPair 0 1 2 3 4 5 6
  let env : Fin 5 → M := ![w, alphabet, words, inverse, zero]
  have meaning (pair result : M) : Realize E (Fin.snoc (Fin.snoc env pair) result) p ↔
      ∃ state letter, OrderedPairSpec E pair state letter ∧
        PrependInverse E w alphabet words inverse zero state letter result :=
    realize_prependInverseAtPair E (Fin.snoc (Fin.snoc env pair) result) 0 1 2 3 4 5 6
  obtain ⟨op, func, graph⟩ := exists_functionGraph E model p env product (by
    intro pair hp
    obtain ⟨state, letter, hState, hLetter, ordered⟩ := (cart pair).mp hp
    obtain ⟨r, hr, unique⟩ := existsUnique_prependInverse E model hW hWords hInverse hZero hState hLetter
    refine ⟨r, (meaning pair r).mpr ⟨state, letter, ordered, hr⟩, ?_⟩
    intro other hOther
    obtain ⟨state', letter', ordered', step⟩ := (meaning pair other).mp hOther
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered ordered'
    exact unique other step)
  have edges (pair result : M) : EdgeSpec E op pair result ↔ E pair product ∧
      ∃ state letter, OrderedPairSpec E pair state letter ∧
        PrependInverse E w alphabet words inverse zero state letter result :=
    ((realize_edge E ![op, pair, result] 0 1 2).symm.trans (graph pair result)).trans
      (and_congr_right fun _ => meaning pair result)
  refine ⟨product, op, hProduct, (realize_mapsTo E ![op, product, words] 0 1 2).mpr ⟨func, ?_⟩, ?_⟩
  · intro pair result _ edge
    obtain ⟨_, _, _, _, _, _, _, _, concat⟩ := (edges pair result).mp edge
    exact wordConcatenation_mem E concat
  · intro state letter result
    constructor
    · rintro ⟨pair, ordered, edge⟩
      obtain ⟨hp, s, a, ordered', step⟩ := (edges pair result).mp edge
      obtain ⟨x, y, hx, hy, ordered''⟩ := (cart pair).mp hp
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered ordered'
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered ordered''
      exact ⟨hx, hy, step⟩
    · rintro ⟨hs, ha, step⟩
      obtain ⟨pair, ordered⟩ := orderedPair_exists E model state letter
      exact ⟨pair, ordered, (edges pair result).mpr ⟨(cart pair).mpr ⟨state, letter, hs, ha, ordered⟩,
        state, letter, ordered, step⟩⟩

theorem exists_wordInverseGraph (model : Models E ZF) {w alphabet words inverse zero : M}
    (hW : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInverse : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hZero : EmptyWord E w alphabet zero) :
    ∃ product op graph, InvertingGraph E w alphabet words inverse zero product op ∧
      Realize E ![graph, words, words] (mapsTo 0 1 2) ∧
      ∀ code result, EdgeSpec E graph code result ↔ E code words ∧ E result words ∧
        WordFold E w alphabet op words zero code result := by
  have hz := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords zero).mpr
    (emptyWord_is_wordCode E hZero)
  obtain ⟨product, op, step⟩ := exists_invertingGraph E model hW hWords hInverse hz
  obtain ⟨graph, maps, edges⟩ := exists_wordFoldGraph E model hW step.1 step.2.1 hz hWords
  exact ⟨product, op, graph, step, maps, edges⟩

theorem wordInverse_append_value (model : Models E ZF)
    {w alphabet words inverse zero product op before a after x y : M}
    (hW : Realize E ![w] (omega 0)) (hZero : E zero words)
    (step : InvertingGraph E w alphabet words inverse zero product op)
    (append : Realize E ![before, a, after] (wordAppend 0 1 2))
    (prior : WordFold E w alphabet op words zero before x)
    (later : WordFold E w alphabet op words zero after y) :
    PrependInverse E w alphabet words inverse zero x a y :=
  ((step.2.2 x a y).mp (wordFold_append_value E model hW step.1 step.2.1 hZero append prior later)).2.2

end OAI.PartitionConsistency.InternalInverseWords
