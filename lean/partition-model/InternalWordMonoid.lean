import InternalWordConcatenation
import InternalWordFoldLaws
import InternalWordReduction

/-!
# The monoid laws of internal word concatenation

Concatenation follows the append recurrence of the internal fold. The two
identity laws and associativity hold for the model's own finite words, by
induction on internal word codes.
-/

namespace OAI.PartitionConsistency.InternalWordMonoid

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold
open InternalWordFoldLaws InternalWordConcatenation InternalWordReduction

variable {M : Type*} (E : M → M → Prop)

theorem wordFold_mem {w alphabet op states initial code result : M}
    (h : WordFold E w alphabet op states initial code result) : E result states := by
  obtain ⟨n, graph, trace, existsRun, pair, edge⟩ := h
  obtain ⟨m, letters, domain, _, otherPair, _, run⟩ := existsRun
  obtain ⟨sameLength, sameGraph⟩ := orderedPair_injective E otherPair pair
  subst m
  subst letters
  exact ((realize_mapsTo E ![trace, domain, states] 0 1 2).mp run.2.1).2 n result
    ((run.1 n).mpr (.inr rfl)) edge

theorem wordConcatenation_mem {w alphabet words left right result : M}
    (h : WordConcatenation E w alphabet words left right result) : E result words := by
  obtain ⟨_, _, _, fold⟩ := h
  exact wordFold_mem E fold

theorem existsUnique_concatenation (model : Models E ZF) {w alphabet words left right : M}
    (hW : Realize E ![w] (omega 0)) (codes : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hl : E left words) (hr : E right words) : ∃! result, WordConcatenation E w alphabet words left right result := by
  obtain ⟨result, ⟨_, spec⟩, unique⟩ := existsUnique_wordConcatenation E model hW codes hl hr
  have atResult (r : M) := realize_wordConcatenation E ![w, alphabet, words, left, right, r] 0 1 2 3 4 5
  exact ⟨result, (atResult result).mp spec, fun s h =>
    unique s ⟨wordConcatenation_mem E h, (atResult s).mpr h⟩⟩

theorem exists_append_in_wordSet (model : Models E ZF) {w alphabet words code letter : M}
    (hW : Realize E ![w] (omega 0)) (codes : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hc : E code words) (ha : E letter alphabet) : ∃ result, E result words ∧
      Realize E ![code, letter, result] (wordAppend 0 1 2) := by
  have inWords := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp codes
  obtain ⟨n, f, k, g, result, pair, _, _, next, _, pair', maps, member, edges⟩ :=
    append_wordCode E model hW ((inWords code).mp hc) ha
  exact ⟨result, (inWords result).mpr member, (realize_wordAppend E ![code, letter, result] 0 1 2).mpr
    ⟨n, f, k, g, pair, next, pair', ((realize_mapsTo E ![g, k, alphabet] 0 1 2).mp maps).1, edges⟩⟩

theorem append_mem_wordSet (model : Models E ZF) {w alphabet words code letter result : M}
    (hW : Realize E ![w] (omega 0)) (codes : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hc : E code words) (ha : E letter alphabet) (h : Realize E ![code, letter, result] (wordAppend 0 1 2)) :
    E result words := by
  obtain ⟨expected, he, hExpected⟩ := exists_append_in_wordSet E model hW codes hc ha
  have hCode := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp codes code).mp hc
  obtain ⟨_, _, unique⟩ := existsUnique_wordAppend E model hW hCode ha
  have same := (unique expected hExpected).trans (unique result h).symm
  exact same ▸ he

theorem wordConcatenation_append_step (model : Models E ZF) {w alphabet words left before letter after x y : M}
    (hW : Realize E ![w] (omega 0)) (hLeft : E left words)
    (hAppend : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (hBefore : WordConcatenation E w alphabet words left before x)
    (hAfter : WordConcatenation E w alphabet words left after y) :
    Realize E ![x, letter, y] (wordAppend 0 1 2) := by
  obtain ⟨p, op, graph, fold⟩ := hBefore
  obtain ⟨p', op', graph', fold'⟩ := hAfter
  obtain ⟨rfl, rfl⟩ := appendingGraph_unique E model graph graph'
  obtain ⟨pair, hPair, edge⟩ := wordFold_append_value E model hW graph.1 graph.2.1 hLeft hAppend fold fold'
  obtain ⟨u, a, pair', append⟩ := ((graph.2.2 pair y).mp edge).2
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair' hPair
  exact append

theorem wordConcatenation_append (model : Models E ZF) {w alphabet words left before letter after x y : M}
    (hW : Realize E ![w] (omega 0)) (codes : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hLeft : E left words) (hBefore : E before words) (hLetter : E letter alphabet)
    (hAppend : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (hConcat : WordConcatenation E w alphabet words left before x)
    (hExpected : Realize E ![x, letter, y] (wordAppend 0 1 2)) :
    WordConcatenation E w alphabet words left after y := by
  have hAfter := append_mem_wordSet E model hW codes hBefore hLetter hAppend
  obtain ⟨v, concat, _⟩ := existsUnique_concatenation E model hW codes hLeft hAfter
  have next := wordConcatenation_append_step E model hW hLeft hAppend hConcat concat
  have code := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp codes x).mp
    (wordConcatenation_mem E hConcat)
  obtain ⟨_, _, unique⟩ := existsUnique_wordAppend E model hW code hLetter
  exact ((unique v next).trans (unique y hExpected).symm) ▸ concat

theorem wordConcatenation_empty_right_value {w alphabet words left zero y : M}
    (hZero : EmptyWord E w alphabet zero) (h : WordConcatenation E w alphabet words left zero y) : y = left := by
  obtain ⟨n, f, _, hN, pair, _⟩ := hZero
  obtain ⟨_, _, _, fold⟩ := h
  exact wordFold_empty_value E hN pair fold

theorem wordConcatenation_empty_right (model : Models E ZF) {w alphabet words left zero : M}
    (hW : Realize E ![w] (omega 0)) (codes : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hLeft : E left words) (hZero : EmptyWord E w alphabet zero) :
    WordConcatenation E w alphabet words left zero left := by
  have hz := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp codes zero).mpr (emptyWord_is_wordCode E hZero)
  obtain ⟨v, concat, _⟩ := existsUnique_concatenation E model hW codes hLeft hz
  exact (wordConcatenation_empty_right_value E hZero concat) ▸ concat

theorem wordConcatenation_empty_left (model : Models E ZF) {w alphabet words zero right : M}
    (hW : Realize E ![w] (omega 0)) (codes : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hZero : EmptyWord E w alphabet zero) (hRight : E right words) :
    WordConcatenation E w alphabet words zero right right := by
  let p : Formula 5 := (Formula.mem 4 2).conj (wordConcatenation 0 1 2 3 4 4)
  let v : Fin 4 → M := ![w, alphabet, words, zero]
  have spec (t : M) : Realize E (Fin.snoc v t) p ↔
      E t words ∧ WordConcatenation E w alphabet words zero t t := by
    simp only [p, v, Realize, realize_wordConcatenation]
    rfl
  have members := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp codes
  have hz := (members zero).mpr (emptyWord_is_wordCode E hZero)
  have all := word_induction E model hW p v (by
    intro n code f hn empty pair maps
    apply (spec code).mpr
    obtain ⟨expected, uniqueWord, unique⟩ := existsUnique_emptyWord (alphabet := alphabet) E model hW
    have eq : code = zero := (unique code ⟨n, f, hn, empty, pair, maps⟩).trans (unique zero hZero).symm
    subst code
    exact ⟨hz, wordConcatenation_empty_right E model hW codes hz hZero⟩) (by
    intro before letter code ha append ih
    obtain ⟨hb, prev⟩ := (spec before).mp ih
    exact (spec code).mpr ⟨append_mem_wordSet E model hW codes hb ha append,
      wordConcatenation_append E model hW codes hz hb ha append prev append⟩)
  exact ((spec right).mp (all right ((members right).mp hRight))).2

/-- Internal concatenation is associative. Both bracketings are expressed by
actual word codes and the existing first-order concatenation relation. -/
theorem wordConcatenation_assoc (model : Models E ZF) {w alphabet words u v uv t x y z : M}
    (hW : Realize E ![w] (omega 0)) (codes : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hu : E u words) (hv : E v words) (ht : E t words)
    (first : WordConcatenation E w alphabet words u v uv)
    (left : WordConcatenation E w alphabet words uv t x)
    (right : WordConcatenation E w alphabet words v t y)
    (outer : WordConcatenation E w alphabet words u y z) : x = z := by
  let body : Formula 10 := (wordConcatenation 0 1 2 5 6 7).imp
    ((wordConcatenation 0 1 2 4 6 8).imp ((wordConcatenation 0 1 2 3 8 9).imp (Formula.equal 7 9)))
  let p : Formula 7 := (Formula.mem 6 2).conj (.all (.all (.all body)))
  let env : Fin 6 → M := ![w, alphabet, words, u, v, uv]
  have spec (r : M) : Realize E (Fin.snoc env r) p ↔ E r words ∧
      ∀ x y z, WordConcatenation E w alphabet words uv r x → WordConcatenation E w alphabet words v r y →
        WordConcatenation E w alphabet words u y z → x = z := by
    simp only [p, body, env, Realize, realize_wordConcatenation]
    rfl
  have inWords := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp codes
  have huv := wordConcatenation_mem E first
  have all := word_induction E model hW p env (by
    intro n code f hn empty pair maps
    apply (spec code).mpr
    have hEmpty : EmptyWord E w alphabet code := ⟨n, f, hn, empty, pair, maps⟩
    refine ⟨(inWords code).mpr (emptyWord_is_wordCode E hEmpty), ?_⟩
    intro x y z hLeft hRight hOuter
    have yEq := wordConcatenation_empty_right_value E hEmpty hRight
    subst y
    obtain ⟨r, _, unique⟩ := existsUnique_concatenation E model hW codes hu hv
    have zEq := (unique z hOuter).trans (unique uv first).symm
    exact (wordConcatenation_empty_right_value E hEmpty hLeft).trans zEq.symm) (by
    intro before letter after hLetter hAppend ih
    apply (spec after).mpr
    obtain ⟨hBefore, compare⟩ := (spec before).mp ih
    refine ⟨append_mem_wordSet E model hW codes hBefore hLetter hAppend, ?_⟩
    intro x y z hLeft hRight hOuter
    obtain ⟨x', priorLeft, _⟩ := existsUnique_concatenation E model hW codes huv hBefore
    obtain ⟨y', priorRight, _⟩ := existsUnique_concatenation E model hW codes hv hBefore
    have hy' := wordConcatenation_mem E priorRight
    obtain ⟨z', priorOuter, _⟩ := existsUnique_concatenation E model hW codes hu hy'
    have same := compare x' y' z' priorLeft priorRight priorOuter
    subst z'
    have xStep := wordConcatenation_append_step E model hW huv hAppend priorLeft hLeft
    have yStep := wordConcatenation_append_step E model hW hv hAppend priorRight hRight
    have zStep := wordConcatenation_append_step E model hW hu yStep priorOuter hOuter
    have code := (inWords x').mp (wordConcatenation_mem E priorLeft)
    obtain ⟨_, _, unique⟩ := existsUnique_wordAppend E model hW code hLetter
    exact (unique x xStep).trans (unique z zStep).symm)
  exact ((spec t).mp (all t ((inWords t).mp ht))).2 x y z left right outer

end OAI.PartitionConsistency.InternalWordMonoid
