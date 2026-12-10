import InternalRewriteCongruence
import InternalWordMonoid

/-!
# Cancellation in concatenation contexts

Right contexts follow by word induction on the suffix. For a left context,
prepending the same word to both inputs defines a first-order rewrite
congruence, so it contains the least congruence.
-/

namespace OAI.PartitionConsistency.InternalReductionContexts

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordConcatenation
open InternalWordReduction InternalWordMonoid InternalRewriteCongruence

variable {M : Type*} (E : M → M → Prop)

/-- Concatenating one suffix preserves equality of reductions. -/
theorem reductionEqual_concat_right (model : Models E ZF)
    {w alphabet words inverse x y suffix u v : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (h : ReductionEqual E w alphabet words inverse x y) (hSuffix : E suffix words)
    (hU : WordConcatenation E w alphabet words x suffix u)
    (hV : WordConcatenation E w alphabet words y suffix v) :
    ReductionEqual E w alphabet words inverse u v := by
  let body : Formula 9 := (wordConcatenation 0 1 2 4 6 7).imp
    ((wordConcatenation 0 1 2 5 6 8).imp (reductionEqual 0 1 2 3 7 8))
  let p : Formula 7 := (Formula.mem 6 2).conj (.all (.all body))
  let params : Fin 6 → M := ![w, alphabet, words, inverse, x, y]
  have cal (s : M) : Realize E (Fin.snoc params s) p ↔
      E s words ∧ ∀ l r, WordConcatenation E w alphabet words x s l →
        WordConcatenation E w alphabet words y s r → ReductionEqual E w alphabet words inverse l r := by
    simp [p, body, params, Realize, realize_wordConcatenation, realize_reductionEqual]
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords
  have all := word_induction E model hOmega p params (by
    intro n c f hn hZero hPair hMap
    have hEmpty : EmptyWord E w alphabet c := ⟨n, f, hn, hZero, hPair, hMap⟩
    apply (cal c).mpr
    refine ⟨(codes c).mpr (emptyWord_is_wordCode E hEmpty), ?_⟩
    intro l r hl hr
    have leq := wordConcatenation_empty_right_value E hEmpty hl
    have req := wordConcatenation_empty_right_value E hEmpty hr
    exact leq.symm ▸ req.symm ▸ h) (by
    intro before a after ha hAppend ih
    obtain ⟨hb, previous⟩ := (cal before).mp ih
    apply (cal after).mpr
    refine ⟨append_mem_wordSet E model hOmega hWords hb ha hAppend, ?_⟩
    intro l r hl hr
    obtain ⟨l', hl', _⟩ := existsUnique_concatenation E model hOmega hWords h.1 hb
    obtain ⟨r', hr', _⟩ := existsUnique_concatenation E model hOmega hWords h.2.1 hb
    exact reductionEqual_append E model hOmega hWords ha
      (wordConcatenation_append_step E model hOmega h.1 hAppend hl' hl)
      (wordConcatenation_append_step E model hOmega h.2.1 hAppend hr' hr)
      (previous l' r' hl' hr'))
  exact ((cal suffix).mp (all suffix ((codes suffix).mp hSuffix))).2 u v hU hV

private def PrefixEqual (w alphabet words inverse left a b : M) : Prop :=
  E a words ∧ E b words ∧ ∃ x y, WordConcatenation E w alphabet words left a x ∧
    WordConcatenation E w alphabet words left b y ∧ ReductionEqual E w alphabet words inverse x y

private def prefixEqual : Formula 7 :=
  let body : Formula 9 := (wordConcatenation 0 1 2 4 5 7).conj
    ((wordConcatenation 0 1 2 4 6 8).conj (reductionEqual 0 1 2 3 7 8))
  (Formula.mem 5 2).conj ((Formula.mem 6 2).conj (.ex (.ex body)))

private theorem realize_prefixEqual (w alphabet words inverse left a b : M) :
    Realize E (Fin.snoc (Fin.snoc (![w, alphabet, words, inverse, left] : Fin 5 → M) a) b) prefixEqual ↔
      PrefixEqual E w alphabet words inverse left a b := by
  simp [prefixEqual, PrefixEqual, Realize, realize_wordConcatenation, realize_reductionEqual]

private theorem prefixEqual_rewriteClosed (model : Models E ZF)
    {w alphabet words inverse left : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInv : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ l r, EdgeSpec E inverse l r → EdgeSpec E inverse r l) (hLeft : E left words) :
    RewriteClosed E words alphabet inverse (PrefixEqual E w alphabet words inverse left) where
  refl := by
    intro a ha
    obtain ⟨x, leftA, _⟩ := existsUnique_concatenation E model hOmega hWords hLeft ha
    exact ⟨ha, ha, x, x, leftA, leftA,
      reductionEqual_refl E model hOmega hWords (wordConcatenation_mem E leftA)⟩
  symm := by
    rintro a b ⟨ha, hb, x, y, leftA, leftB, h⟩
    exact ⟨hb, ha, y, x, leftB, leftA, h.symm E⟩
  trans := by
    rintro a b c ⟨ha, hb, x, y, leftA, leftB, hXY⟩ ⟨_, hc, y', z, leftB', leftC, hYZ⟩
    obtain ⟨_, _, unique⟩ := existsUnique_concatenation E model hOmega hWords hLeft hb
    have same := (unique y leftB).trans (unique y' leftB').symm
    exact ⟨ha, hc, x, z, leftA, leftC, reductionEqual_trans E model hOmega hWords hXY (same.symm ▸ hYZ)⟩
  append := by
    rintro a b l a' b' ha hb hl hA hB ⟨_, _, x, y, leftA, leftB, hXY⟩
    obtain ⟨x', _, hX⟩ := exists_append_in_wordSet E model hOmega hWords hXY.1 hl
    obtain ⟨y', _, hY⟩ := exists_append_in_wordSet E model hOmega hWords hXY.2.1 hl
    exact ⟨append_mem_wordSet E model hOmega hWords ha hl hA,
      append_mem_wordSet E model hOmega hWords hb hl hB, x', y',
      wordConcatenation_append E model hOmega hWords hLeft ha hl hA leftA hX,
      wordConcatenation_append E model hOmega hWords hLeft hb hl hB leftB hY,
      reductionEqual_append E model hOmega hWords hl hX hY hXY⟩
  inversePair := by
    intro a l r b c ha hl hr hLR hAB hBC
    have hb := append_mem_wordSet E model hOmega hWords ha hl hAB
    obtain ⟨x, leftA, _⟩ := existsUnique_concatenation E model hOmega hWords hLeft ha
    have hx := wordConcatenation_mem E leftA
    obtain ⟨y, hy, hXY⟩ := exists_append_in_wordSet E model hOmega hWords hx hl
    obtain ⟨z, _, hYZ⟩ := exists_append_in_wordSet E model hOmega hWords hy hr
    have leftB := wordConcatenation_append E model hOmega hWords hLeft ha hl hAB leftA hXY
    exact ⟨ha, append_mem_wordSet E model hOmega hWords hb hr hBC, x, z, leftA,
      wordConcatenation_append E model hOmega hWords hLeft hb hr hBC leftB hYZ,
      reductionEqual_inverse_pair E model hOmega hWords hInv hSymm hx hl hr hLR hXY hYZ⟩

/-- Concatenating one prefix preserves equality of reductions. -/
theorem reductionEqual_concat_left (model : Models E ZF)
    {w alphabet words inverse left a b x y : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInv : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ l r, EdgeSpec E inverse l r → EdgeSpec E inverse r l) (hLeft : E left words)
    (h : ReductionEqual E w alphabet words inverse a b)
    (leftA : WordConcatenation E w alphabet words left a x)
    (leftB : WordConcatenation E w alphabet words left b y) : ReductionEqual E w alphabet words inverse x y := by
  let cal := realize_prefixEqual E w alphabet words inverse left
  have closed := prefixEqual_rewriteClosed E model hOmega hWords hInv hSymm hLeft
  obtain ⟨ha, hb, u, v, concatU, concatV, hUV⟩ := (cal a b).mp
    (rewriteClosed_contains_reductionEqual E model hOmega hWords prefixEqual
      ![w, alphabet, words, inverse, left] (closed.congr E fun a b => (cal a b).symm) h)
  obtain ⟨_, _, uniqueX⟩ := existsUnique_concatenation E model hOmega hWords hLeft ha
  obtain ⟨_, _, uniqueY⟩ := existsUnique_concatenation E model hOmega hWords hLeft hb
  have eqX := (uniqueX u concatU).trans (uniqueX x leftA).symm
  have eqY := (uniqueY v concatV).trans (uniqueY y leftB).symm
  exact eqX ▸ eqY ▸ hUV

/-- Equality of reductions is a two-sided congruence for internal concatenation. -/
theorem reductionEqual_concat (model : Models E ZF)
    {w alphabet words inverse a b c d x y : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInv : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ l r, EdgeSpec E inverse l r → EdgeSpec E inverse r l)
    (hab : ReductionEqual E w alphabet words inverse a b)
    (hcd : ReductionEqual E w alphabet words inverse c d)
    (ac : WordConcatenation E w alphabet words a c x) (bd : WordConcatenation E w alphabet words b d y) :
    ReductionEqual E w alphabet words inverse x y := by
  obtain ⟨middle, bc, _⟩ := existsUnique_concatenation E model hOmega hWords hab.2.1 hcd.1
  exact reductionEqual_trans E model hOmega hWords
    (reductionEqual_concat_right E model hOmega hWords hab hcd.1 ac bc)
    (reductionEqual_concat_left E model hOmega hWords hInv hSymm hab.2.1 hcd bc bd)

/-- Inserting or deleting two adjacent inverse letters preserves reduction in every suffix context. -/
theorem reductionEqual_inverse_pair_in_context (model : Models E ZF)
    {w alphabet words inverse before a b middle after suffix x y : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInv : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ l r, EdgeSpec E inverse l r → EdgeSpec E inverse r l)
    (hBefore : E before words) (ha : E a alphabet) (hb : E b alphabet) (hab : EdgeSpec E inverse a b)
    (first : Realize E ![before, a, middle] (wordAppend 0 1 2))
    (second : Realize E ![middle, b, after] (wordAppend 0 1 2))
    (hSuffix : E suffix words) (hX : WordConcatenation E w alphabet words before suffix x)
    (hY : WordConcatenation E w alphabet words after suffix y) :
    ReductionEqual E w alphabet words inverse x y :=
  reductionEqual_concat_right E model hOmega hWords
    (reductionEqual_inverse_pair E model hOmega hWords hInv hSymm hBefore ha hb hab first second) hSuffix hX hY

#print axioms reductionEqual_concat
#print axioms reductionEqual_inverse_pair_in_context

end OAI.PartitionConsistency.InternalReductionContexts
