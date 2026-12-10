import InternalReducedProduct
import InternalReductionContexts

/-!
# The monoid of reduced internal words

Reduction sends concatenation to reduced multiplication. The congruence and
the associativity of internal concatenation give the associativity of that
multiplication.
-/

namespace OAI.PartitionConsistency.InternalReducedAssociativity

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalWordCodes
open InternalWordConcatenation InternalWordReduction InternalReducedWords InternalWordMonoid
open InternalReducedProduct InternalRewriteCongruence InternalReductionContexts

variable {M : Type*} (E : M → M → Prop)

theorem reductionEqual_normalForm (model : Models E ZF) {w alphabet words inverse x r : M}
    (hW : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hx : E x words) (run : WordReduction E w alphabet words inverse x r) :
    ReductionEqual E w alphabet words inverse x r := by
  have hr := wordReduction_result_mem E run
  obtain ⟨s, _, next⟩ := exists_wordReduction (inverse := inverse) E model hW hWords hr
  have eq : s = r := wordReduction_fixes_reduced E model hW hWords
    (wordReduction_output_reduced E model hW hWords hx run) next
  exact ⟨hx, hr, r, run, eq ▸ next⟩

theorem wordReduction_concat_to_product (model : Models E ZF)
    {w alphabet words inverse x y xr yr xy value : M}
    (hW : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInv : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ l r, EdgeSpec E inverse l r → EdgeSpec E inverse r l)
    (hx : E x words) (hy : E y words)
    (rx : WordReduction E w alphabet words inverse x xr) (ry : WordReduction E w alphabet words inverse y yr)
    (concat : WordConcatenation E w alphabet words x y xy)
    (product : ReducedProduct E w alphabet words inverse xr yr value) :
    WordReduction E w alphabet words inverse xy value := by
  obtain ⟨raw, rp, run⟩ := product
  obtain ⟨_, hRaw, other, left, right⟩ := reductionEqual_concat E model hW hWords hInv hSymm
    (reductionEqual_normalForm E model hW hWords hx rx)
    (reductionEqual_normalForm E model hW hWords hy ry) concat rp
  have eq : other = value := wordReduction_functional E model hW hWords hRaw right run
  exact eq ▸ left

theorem reducedProduct_assoc (model : Models E ZF) {w alphabet words inverse a b c ab bc x y : M}
    (hW : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInv : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ l r, EdgeSpec E inverse l r → EdgeSpec E inverse r l)
    (ha : E a words) (hb : E b words) (hc : E c words)
    (first : ReducedProduct E w alphabet words inverse a b ab)
    (left : ReducedProduct E w alphabet words inverse ab c x)
    (second : ReducedProduct E w alphabet words inverse b c bc)
    (right : ReducedProduct E w alphabet words inverse a bc y) : x = y := by
  obtain ⟨rawAB, rawFirst, redAB⟩ := first
  obtain ⟨rawBC, rawSecond, redBC⟩ := second
  have hRawAB := wordConcatenation_mem E rawFirst
  have hRawBC := wordConcatenation_mem E rawSecond
  obtain ⟨p, pConcat, _⟩ := existsUnique_concatenation E model hW hWords hRawAB hc
  obtain ⟨q, qConcat, _⟩ := existsUnique_concatenation E model hW hWords ha hRawBC
  obtain ⟨rawLeft, concatLeft, redLeft⟩ := left
  obtain ⟨rawRight, concatRight, redRight⟩ := right
  have eLeft := reductionEqual_concat_right E model hW hWords
    (reductionEqual_normalForm E model hW hWords hRawAB redAB) hc pConcat concatLeft
  have eRight := reductionEqual_concat_left E model hW hWords hInv hSymm ha
    (reductionEqual_normalForm E model hW hWords hRawBC redBC) qConcat concatRight
  have eq : p = q := wordConcatenation_assoc E model hW hWords ha hb hc rawFirst pConcat rawSecond qConcat
  have equivalent := reductionEqual_trans E model hW hWords (ReductionEqual.symm E eLeft) (eq.symm ▸ eRight)
  exact (reductionEqual_iff_results_equal E model hW hWords equivalent.1 equivalent.2.1 redLeft redRight).mp equivalent

end OAI.PartitionConsistency.InternalReducedAssociativity
