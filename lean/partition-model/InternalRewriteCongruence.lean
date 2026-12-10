import InternalReductionInvariance
import InternalWordConcatenation

/-!
# The internal word rewrite congruence

Equality of reductions is the least first-order equivalence on words closed
under appending a common letter and deleting a terminal inverse pair. The
reverse inclusion follows by internal word induction: every word rewrites
to its reduction.
-/

namespace OAI.PartitionConsistency.InternalRewriteCongruence

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold
open InternalWordConcatenation InternalWordReduction InternalReducedWords InternalWordFoldLaws
open InternalReductionInvariance

variable {M : Type*} (E : M → M → Prop)

theorem wordAppend_mem (model : Models E ZF) {w alphabet words before letter after : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hBefore : E before words) (hLetter : E letter alphabet)
    (hAppend : Realize E ![before, letter, after] (wordAppend 0 1 2)) : E after words := by
  obtain ⟨product, op, hOp⟩ := appendingGraph_exists E model hOmega hWords
  obtain ⟨pair, hPair⟩ := orderedPair_exists E model before letter
  have hp := ((realize_cartesian E ![product, words, alphabet] 0 1 2).mp hOp.1 pair).mpr
    ⟨before, letter, hBefore, hLetter, hPair⟩
  have he := (hOp.2.2 pair after).mpr ⟨hp, before, letter, hPair, hAppend⟩
  exact ((realize_mapsTo E ![op, product, words] 0 1 2).mp hOp.2.1).2 pair after hp he

theorem exists_wordAppend (model : Models E ZF) {w alphabet words before letter : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hBefore : E before words) (hLetter : E letter alphabet) :
    ∃ after, E after words ∧ Realize E ![before, letter, after] (wordAppend 0 1 2) := by
  have hCode := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords before).mp hBefore
  obtain ⟨after, append, _⟩ := existsUnique_wordAppend E model hOmega hCode hLetter
  exact ⟨after, wordAppend_mem E model hOmega hWords hBefore hLetter append, append⟩

theorem wordReduction_result_mem {w alphabet words inverse code result : M}
    (h : WordReduction E w alphabet words inverse code result) : E result words := by
  obtain ⟨zero, product, op, hZero, hGraph, len, f, trace, run, hPair, he⟩ := h
  obtain ⟨n, graph, k, _, pair, _, hRun⟩ := run
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair pair
  have hIndex := (hRun.1 len).mpr (.inr rfl)
  exact ((realize_mapsTo E ![trace, k, words] 0 1 2).mp hRun.2.1).2 len result hIndex he

theorem exists_wordReduction (model : Models E ZF) {w alphabet words inverse code : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hCode : E code words) :
    ∃ result, E result words ∧ WordReduction E w alphabet words inverse code result := by
  obtain ⟨r, ⟨hr, h⟩, _⟩ := existsUnique_wordReduction (inverse := inverse) E model hOmega hWords hCode
  exact ⟨r, hr, (realize_wordReduction E ![w, alphabet, words, inverse, code, r] 0 1 2 3 4 5).mp h⟩

theorem wordReduction_functional (model : Models E ZF) {w alphabet words inverse code x y : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hCode : E code words)
    (hx : WordReduction E w alphabet words inverse code x)
    (hy : WordReduction E w alphabet words inverse code y) : x = y := by
  obtain ⟨r, _, unique⟩ := existsUnique_wordReduction (inverse := inverse) E model hOmega hWords hCode
  have eq (result : M) (hResult : WordReduction E w alphabet words inverse code result) : result = r :=
    unique result ⟨wordReduction_result_mem E hResult,
      (realize_wordReduction E ![w, alphabet, words, inverse, code, result] 0 1 2 3 4 5).mpr hResult⟩
  exact (eq x hx).trans (eq y hy).symm

def ReductionEqual (w alphabet words inverse x y : M) : Prop :=
  E x words ∧ E y words ∧ ∃ r, WordReduction E w alphabet words inverse x r ∧ WordReduction E w alphabet words inverse y r

def reductionEqual {n : ℕ} (w alphabet words inverse x y : Fin n) : Formula n :=
  rename ![w, alphabet, words, inverse, x, y] ((Formula.mem 4 2).conj ((Formula.mem 5 2).conj
    (.ex ((wordReduction 0 1 2 3 4 6).conj (wordReduction 0 1 2 3 5 6)))) : Formula 6)

theorem realize_reductionEqual {n : ℕ} (v : Fin n → M) (w alphabet words inverse x y : Fin n) :
    Realize E v (reductionEqual w alphabet words inverse x y) ↔
      ReductionEqual E (v w) (v alphabet) (v words) (v inverse) (v x) (v y) := by
  simp [reductionEqual, ReductionEqual, Realize, realize_wordReduction, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

theorem reductionEqual_refl (model : Models E ZF) {w alphabet words inverse x : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hx : E x words) : ReductionEqual E w alphabet words inverse x x := by
  obtain ⟨r, _, h⟩ := exists_wordReduction (inverse := inverse) E model hOmega hWords hx
  exact ⟨hx, hx, r, h, h⟩

theorem ReductionEqual.symm {w alphabet words inverse x y : M}
    (h : ReductionEqual E w alphabet words inverse x y) : ReductionEqual E w alphabet words inverse y x := by
  obtain ⟨hx, hy, r, hrx, hry⟩ := h
  exact ⟨hy, hx, r, hry, hrx⟩

theorem reductionEqual_trans (model : Models E ZF) {w alphabet words inverse x y z : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hxy : ReductionEqual E w alphabet words inverse x y) (hyz : ReductionEqual E w alphabet words inverse y z) :
    ReductionEqual E w alphabet words inverse x z := by
  obtain ⟨hx, hy, r, hxr, hyr⟩ := hxy
  obtain ⟨_, hz, s, hys, hzs⟩ := hyz
  have eq := wordReduction_functional E model hOmega hWords hy hyr hys
  exact ⟨hx, hz, r, hxr, eq.symm ▸ hzs⟩

theorem reductionEqual_append (model : Models E ZF) {w alphabet words inverse x y a u v : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (ha : E a alphabet) (hX : Realize E ![x, a, u] (wordAppend 0 1 2))
    (hY : Realize E ![y, a, v] (wordAppend 0 1 2))
    (h : ReductionEqual E w alphabet words inverse x y) : ReductionEqual E w alphabet words inverse u v := by
  obtain ⟨hx, hy, r, hrx, hry⟩ := h
  have hu := wordAppend_mem E model hOmega hWords hx ha hX
  have hv := wordAppend_mem E model hOmega hWords hy ha hY
  obtain ⟨s, _, hs⟩ := exists_wordReduction (inverse := inverse) E model hOmega hWords hu
  obtain ⟨t, _, ht⟩ := exists_wordReduction (inverse := inverse) E model hOmega hWords hv
  have stepX := wordReduction_append_step E model hOmega hWords hX hrx hs
  have stepY := wordReduction_append_step E model hOmega hWords hY hry ht
  obtain ⟨result, _, unique⟩ := existsUnique_cancellationStep (inverse := inverse)
    E model hOmega hWords (wordReduction_result_mem E hrx) ha
  have eq := (unique s stepX).trans (unique t stepY).symm
  exact ⟨hu, hv, s, hs, eq.symm ▸ ht⟩

theorem reductionEqual_inverse_pair (model : Models E ZF) {w alphabet words inverse x a b y z : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInv : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ l r, EdgeSpec E inverse l r → EdgeSpec E inverse r l)
    (hx : E x words) (ha : E a alphabet) (hb : E b alphabet) (hab : EdgeSpec E inverse a b)
    (hy : Realize E ![x, a, y] (wordAppend 0 1 2)) (hz : Realize E ![y, b, z] (wordAppend 0 1 2)) :
    ReductionEqual E w alphabet words inverse x z := by
  have hY := wordAppend_mem E model hOmega hWords hx ha hy
  have hZ := wordAppend_mem E model hOmega hWords hY hb hz
  obtain ⟨r, _, hr⟩ := exists_wordReduction (inverse := inverse) E model hOmega hWords hx
  obtain ⟨s, _, hs⟩ := exists_wordReduction (inverse := inverse) E model hOmega hWords hZ
  have eq := wordReduction_delete_terminal_inverse_pair E model hOmega hWords hInv hSymm ha hb hab hx hY hy hz hr hs
  exact ⟨hx, hZ, r, hr, eq ▸ hs⟩

/-- Equivalence on the word domain with the generators and right-append closure of cancellation. -/
structure RewriteClosed (words alphabet inverse : M) (rel : M → M → Prop) : Prop where
  refl : ∀ {x}, E x words → rel x x
  symm : ∀ {x y}, rel x y → rel y x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  append : ∀ {x y a u v}, E x words → E y words → E a alphabet →
    Realize E ![x, a, u] (wordAppend 0 1 2) → Realize E ![y, a, v] (wordAppend 0 1 2) →
    rel x y → rel u v
  inversePair : ∀ {x a b y z}, E x words → E a alphabet → E b alphabet → EdgeSpec E inverse a b →
    Realize E ![x, a, y] (wordAppend 0 1 2) → Realize E ![y, b, z] (wordAppend 0 1 2) → rel x z

theorem RewriteClosed.congr {words alphabet inverse : M} {r s : M → M → Prop}
    (closed : RewriteClosed E words alphabet inverse r) (atPair : ∀ x y, r x y ↔ s x y) :
    RewriteClosed E words alphabet inverse s where
  refl := fun hx => (atPair _ _).mp (closed.refl hx)
  symm := fun h => (atPair _ _).mp (closed.symm ((atPair _ _).mpr h))
  trans := fun hxy hyz => (atPair _ _).mp (closed.trans ((atPair _ _).mpr hxy) ((atPair _ _).mpr hyz))
  append := fun hx hy ha hX hY h => (atPair _ _).mp (closed.append hx hy ha hX hY ((atPair _ _).mpr h))
  inversePair := fun hx ha hb hab hY hZ => (atPair _ _).mp (closed.inversePair hx ha hb hab hY hZ)

theorem reductionEqual_rewriteClosed (model : Models E ZF) {w alphabet words inverse : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInv : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ l r, EdgeSpec E inverse l r → EdgeSpec E inverse r l) :
    RewriteClosed E words alphabet inverse (ReductionEqual E w alphabet words inverse) where
  refl := reductionEqual_refl E model hOmega hWords
  symm := ReductionEqual.symm E
  trans := reductionEqual_trans E model hOmega hWords
  append := fun _ _ => reductionEqual_append E model hOmega hWords
  inversePair := reductionEqual_inverse_pair E model hOmega hWords hInv hSymm

private def reductionRelated {n : ℕ} (relationFormula : Formula (n + 2)) : Formula (n + 5) :=
  let w : Fin (n + 6) := (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc
  let alphabet : Fin (n + 6) := (Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc
  let words : Fin (n + 5) := (Fin.last (n + 2)).castSucc.castSucc
  let inverse : Fin (n + 6) := (Fin.last (n + 3)).castSucc.castSucc
  let code : Fin (n + 6) := (Fin.last (n + 4)).castSucc
  let result : Fin (n + 6) := Fin.last (n + 5)
  (Formula.mem (Fin.last (n + 4)) words).conj
    (.all ((wordReduction w alphabet words.castSucc inverse code result).imp
      (relation relationFormula (fun i => i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) code result)))

private theorem realize_reductionRelated {n : ℕ} (relationFormula : Formula (n + 2)) (params : Fin n → M)
    (w alphabet words inverse code : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params w) alphabet) words) inverse) code)
      (reductionRelated relationFormula) ↔
      E code words ∧ ∀ result, WordReduction E w alphabet words inverse code result →
        Realize E (Fin.snoc (Fin.snoc params code) result) relationFormula := by
  have env (r : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params w) alphabet) words) inverse) code) r ∘
        (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) = params := by
    funext i
    simp
  simp only [reductionRelated, Realize, realize_wordReduction, realize_relation, Fin.snoc_last, Fin.snoc_castSucc, env]

/-- Every definable cancellation congruence relates each word to its own reduction. -/
theorem rewriteClosed_word_reduction {n : ℕ} (model : Models E ZF)
    {w alphabet words inverse code result : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (relationFormula : Formula (n + 2)) (params : Fin n → M)
    (closed : RewriteClosed E words alphabet inverse
      (fun x y => Realize E (Fin.snoc (Fin.snoc params x) y) relationFormula))
    (hCode : E code words) (hResult : WordReduction E w alphabet words inverse code result) :
    Realize E (Fin.snoc (Fin.snoc params code) result) relationFormula := by
  let env : Fin (n + 4) → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params w) alphabet) words) inverse
  have cal := realize_reductionRelated E relationFormula params w alphabet words inverse
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords
  have all := word_induction E model hOmega (reductionRelated relationFormula) env (by
    intro len c f hLen hEmpty hPair hMap
    have hC := (codes c).mpr ((realize_wordCode E ![w, alphabet, c] 0 1 2).mpr ⟨len, hLen, f, hMap, hPair⟩)
    apply (cal c).mpr
    refine ⟨hC, ?_⟩
    rintro r ⟨zero, product, op, hZero, hGraph, hFold⟩
    obtain ⟨canonical, _, unique⟩ := existsUnique_emptyWord (alphabet := alphabet) E model hOmega
    have same : zero = c := (unique zero hZero).trans (unique c ⟨len, f, hLen, hEmpty, hPair, hMap⟩).symm
    have eq := (wordFold_empty_value E hEmpty hPair hFold).trans same
    exact eq.symm ▸ closed.refl hC) (by
    intro before a c ha hAppend ih
    obtain ⟨hBefore, previous⟩ := (cal before).mp ih
    apply (cal c).mpr
    refine ⟨wordAppend_mem E model hOmega hWords hBefore ha hAppend, ?_⟩
    intro r hReduction
    obtain ⟨red, hRed, hReduces⟩ := exists_wordReduction (inverse := inverse) E model hOmega hWords hBefore
    obtain ⟨app, hApp, hAppends⟩ := exists_wordAppend E model hOmega hWords hRed ha
    have related := closed.append hBefore hRed ha hAppend hAppends (previous red hReduces)
    obtain ⟨hr, step⟩ := wordReduction_append_step E model hOmega hWords hAppend hReduces hReduction
    rcases step with ⟨_, last, hLast, hPop, hInv⟩ | ⟨_, hPush⟩
    · exact closed.trans related (closed.symm (closed.inversePair hr hLast ha hInv hPop hAppends))
    · obtain ⟨canonical, _, unique⟩ := existsUnique_wordAppend E model hOmega ((codes red).mp hRed) ha
      have eq : app = r := (unique app hAppends).trans (unique r hPush).symm
      exact eq ▸ related)
  exact ((cal code).mp (all code ((codes code).mp hCode))).2 result hResult

/-- Equality of reductions is contained in every definable cancellation congruence. -/
theorem rewriteClosed_contains_reductionEqual {n : ℕ} (model : Models E ZF)
    {w alphabet words inverse x y : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (relationFormula : Formula (n + 2)) (params : Fin n → M)
    (closed : RewriteClosed E words alphabet inverse
      (fun a b => Realize E (Fin.snoc (Fin.snoc params a) b) relationFormula))
    (h : ReductionEqual E w alphabet words inverse x y) :
    Realize E (Fin.snoc (Fin.snoc params x) y) relationFormula := by
  obtain ⟨hx, hy, r, hxr, hyr⟩ := h
  exact closed.trans (rewriteClosed_word_reduction E model hOmega hWords relationFormula params closed hx hxr)
    (closed.symm (rewriteClosed_word_reduction E model hOmega hWords relationFormula params closed hy hyr))

private theorem reductionEqual_cal (w alphabet words inverse x y : M) :
    Realize E (Fin.snoc (Fin.snoc (![w, alphabet, words, inverse] : Fin 4 → M) x) y)
      (reductionEqual 0 1 2 3 4 5) ↔ ReductionEqual E w alphabet words inverse x y := by
  simp [realize_reductionEqual]

/-- Normalizing one word preserves its cancellation class. -/
theorem reductionEqual_word_reduction (model : Models E ZF) {w alphabet words inverse code result : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInv : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ l r, EdgeSpec E inverse l r → EdgeSpec E inverse r l)
    (hCode : E code words) (hResult : WordReduction E w alphabet words inverse code result) :
    ReductionEqual E w alphabet words inverse code result := by
  have closed := reductionEqual_rewriteClosed E model hOmega hWords hInv hSymm
  have cal := reductionEqual_cal E w alphabet words inverse
  exact (cal code result).mp
    (rewriteClosed_word_reduction E model hOmega hWords (reductionEqual 0 1 2 3 4 5)
      ![w, alphabet, words, inverse] (closed.congr E fun x y => (cal x y).symm) hCode hResult)

/-- Two normalizing runs have equal values exactly when their inputs are cancellation equivalent. -/
theorem reductionEqual_iff_results_equal (model : Models E ZF) {w alphabet words inverse a b x y : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (ha : E a words) (hb : E b words)
    (hx : WordReduction E w alphabet words inverse a x) (hy : WordReduction E w alphabet words inverse b y) :
    ReductionEqual E w alphabet words inverse a b ↔ x = y := by
  constructor
  · rintro ⟨_, _, r, hrx, hry⟩
    exact (wordReduction_functional E model hOmega hWords ha hx hrx).trans
      (wordReduction_functional E model hOmega hWords hb hry hy)
  · intro eq
    exact ⟨ha, hb, x, hx, eq.symm ▸ hy⟩

/-- The least definable cancellation congruence agrees exactly with reduction equality. -/
theorem reductionEqual_iff_all_rewriteClosed (model : Models E ZF) {w alphabet words inverse x y : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInv : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ l r, EdgeSpec E inverse l r → EdgeSpec E inverse r l) :
    ReductionEqual E w alphabet words inverse x y ↔
      ∀ (n : ℕ) (relationFormula : Formula (n + 2)) (params : Fin n → M),
        RewriteClosed E words alphabet inverse
          (fun a b => Realize E (Fin.snoc (Fin.snoc params a) b) relationFormula) →
        Realize E (Fin.snoc (Fin.snoc params x) y) relationFormula := by
  refine ⟨fun h _ p params closed => rewriteClosed_contains_reductionEqual E model hOmega hWords p params closed h, ?_⟩
  intro h
  have cal := reductionEqual_cal E w alphabet words inverse
  have closed := reductionEqual_rewriteClosed E model hOmega hWords hInv hSymm
  exact (cal x y).mp (h 4 (reductionEqual 0 1 2 3 4 5) ![w, alphabet, words, inverse]
    (closed.congr E fun a b => (cal a b).symm))

#print axioms rewriteClosed_word_reduction
#print axioms reductionEqual_iff_all_rewriteClosed
#print axioms reductionEqual_word_reduction

end OAI.PartitionConsistency.InternalRewriteCongruence
