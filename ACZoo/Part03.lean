module

public import ACZoo.Part01
public import ACZoo.Part02

@[expose] public section

/- InternalReductionContexts · Frederico Cançado, CC BY 4.0. -/
section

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

def PrefixEqual (w alphabet words inverse left a b : M) : Prop :=
  E a words ∧ E b words ∧ ∃ x y, WordConcatenation E w alphabet words left a x ∧
    WordConcatenation E w alphabet words left b y ∧ ReductionEqual E w alphabet words inverse x y

def prefixEqual : Formula 7 :=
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




end OAI.PartitionConsistency.InternalReductionContexts

end

/- InternalReducedAssociativity · Frederico Cançado, CC BY 4.0. -/
section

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

end

/- InternalGroupTable · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Group laws for internal operation tables

The first-order group predicate uses a carrier, its Cartesian square, a
multiplication graph and an identity. Each axiom concerns only elements of
the model. Reduced words give such a table as soon as raw-word inverses are
available up to the cancellation congruence.
-/

namespace OAI.PartitionConsistency.InternalGroupTable

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
open InternalWordCodes InternalWordFold InternalWordConcatenation InternalWordReduction
open InternalReducedWords InternalWordMonoid InternalRewriteCongruence InternalReducedProduct
open InternalReducedAssociativity

variable {M : Type*} (E : M → M → Prop)

def GroupTable (carrier square multiplication identity : M) : Prop :=
  E identity carrier ∧ Realize E ![square, carrier] (cartesian 0 1 1) ∧
    Realize E ![multiplication, square, carrier] (mapsTo 0 1 2) ∧
    (∀ a b c ab bc x y, E a carrier → E b carrier → E c carrier →
      StepValue E multiplication a b ab → StepValue E multiplication b c bc →
      StepValue E multiplication ab c x → StepValue E multiplication a bc y → x = y) ∧
    (∀ a, E a carrier → StepValue E multiplication identity a a ∧ StepValue E multiplication a identity a) ∧
    ∀ a, E a carrier → ∃ b, E b carrier ∧
      StepValue E multiplication a b identity ∧ StepValue E multiplication b a identity

def groupTable {n : ℕ} (carrier square multiplication identity : Fin n) : Formula n :=
  let assocBody : Formula 11 := (Formula.mem 4 0).imp ((Formula.mem 5 0).imp ((Formula.mem 6 0).imp
    ((stepValue 2 4 5 7).imp ((stepValue 2 5 6 8).imp
      ((stepValue 2 7 6 9).imp ((stepValue 2 4 8 10).imp (Formula.equal 9 10)))))))
  let assoc : Formula 4 := .all (.all (.all (.all (.all (.all (.all assocBody))))))
  let unit : Formula 4 := .all ((Formula.mem 4 0).imp ((stepValue 2 3 4 4).conj (stepValue 2 4 3 4)))
  let inverse : Formula 4 := .all ((Formula.mem 4 0).imp
    (.ex ((Formula.mem 5 0).conj ((stepValue 2 4 5 3).conj (stepValue 2 5 4 3)))))
  rename ![carrier, square, multiplication, identity] ((Formula.mem 3 0).conj
    ((cartesian 1 0 0).conj ((mapsTo 2 1 0).conj (assoc.conj (unit.conj inverse)))))

theorem realize_groupTable {n : ℕ} (v : Fin n → M) (carrier square multiplication identity : Fin n) :
    Realize E v (groupTable carrier square multiplication identity) ↔
      GroupTable E (v carrier) (v square) (v multiplication) (v identity) := by
  simp [groupTable, GroupTable, Realize, realize_cartesian, realize_mapsTo, realize_stepValue,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

theorem exists_groupTable_of_wordInverses (model : Models E ZF) {w alphabet words inverse zero : M}
    (hW : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInv : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ l r, EdgeSpec E inverse l r → EdgeSpec E inverse r l)
    (hZero : EmptyWord E w alphabet zero)
    (wordInverses : ∀ x, E x words → ∃ y, E y words ∧ ∀ xy yx,
      WordConcatenation E w alphabet words x y xy → WordConcatenation E w alphabet words y x yx →
      ReductionEqual E w alphabet words inverse xy zero ∧ ReductionEqual E w alphabet words inverse yx zero) :
    ∃ reduced square op, GroupTable E reduced square op zero ∧
      (∀ x, E x reduced ↔ WordReduced E w alphabet inverse x) ∧
      ∀ a b r, StepValue E op a b r ↔ E a reduced ∧ E b reduced ∧
        ReducedProduct E w alphabet words inverse a b r := by
  obtain ⟨reduced, square, op, members, hSquare, hOp, edges⟩ :=
    exists_reducedProductGraph (inverse := inverse) E model hW hWords
  have spec (a b r : M) : StepValue E op a b r ↔ E a reduced ∧ E b reduced ∧
      ReducedProduct E w alphabet words inverse a b r := by
    constructor
    · rintro ⟨pair, ordered, edge⟩
      exact (edges pair a b r ordered).mp edge
    · intro h
      obtain ⟨pair, ordered⟩ := orderedPair_exists E model a b
      exact ⟨pair, ordered, (edges pair a b r ordered).mpr h⟩
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords
  have inWords (x : M) (hx : E x reduced) : E x words :=
    (codes x).mpr (wordReduced_code E ((members x).mp hx))
  have hz := (members zero).mpr (emptyWord_reduced E hZero)
  have self (x : M) (hx : E x reduced) : WordReduction E w alphabet words inverse x x := by
    obtain ⟨r, _, run⟩ := exists_wordReduction (inverse := inverse) E model hW hWords (inWords x hx)
    have eq : r = x := wordReduction_fixes_reduced E model hW hWords ((members x).mp hx) run
    exact eq ▸ run
  have cart : Realize E ![square, reduced] (cartesian 0 1 1) :=
    (realize_cartesian E ![square, reduced] 0 1 1).mpr ((realize_cartesian E ![square, reduced, reduced] 0 1 2).mp hSquare)
  refine ⟨reduced, square, op, ⟨hz, cart, hOp, ?_, ?_, ?_⟩, members, spec⟩
  · intro a b c ab bc x y ha hb hc hab hbc hx hy
    exact reducedProduct_assoc E model hW hWords hInv hSymm (inWords a ha) (inWords b hb) (inWords c hc)
      ((spec a b ab).mp hab).2.2 ((spec ab c x).mp hx).2.2 ((spec b c bc).mp hbc).2.2 ((spec a bc y).mp hy).2.2
  · intro a ha
    obtain ⟨left, right⟩ := reducedProduct_empty E model hW hWords hZero ((members a).mp ha)
    exact ⟨(spec zero a a).mpr ⟨hz, ha, left⟩, (spec a zero a).mpr ⟨ha, hz, right⟩⟩
  · intro a ha
    have haWord := inWords a ha
    obtain ⟨rawInverse, hRaw, cancellation⟩ := wordInverses a haWord
    obtain ⟨b, hbWord, br⟩ := exists_wordReduction (inverse := inverse) E model hW hWords hRaw
    have hb := (members b).mpr (wordReduction_output_reduced E model hW hWords hRaw br)
    obtain ⟨xy, xyConcat, _⟩ := existsUnique_concatenation E model hW hWords haWord hRaw
    obtain ⟨yx, yxConcat, _⟩ := existsUnique_concatenation E model hW hWords hRaw haWord
    obtain ⟨cancelRight, cancelLeft⟩ := cancellation xy yx xyConcat yxConcat
    obtain ⟨right, ⟨_, rightProduct⟩, _⟩ := existsUnique_reducedProduct (inverse := inverse) E model hW hWords haWord hbWord
    obtain ⟨left, ⟨_, leftProduct⟩, _⟩ := existsUnique_reducedProduct (inverse := inverse) E model hW hWords hbWord haWord
    have xyRun := wordReduction_concat_to_product E model hW hWords hInv hSymm haWord hRaw
      (self a ha) br xyConcat rightProduct
    have yxRun := wordReduction_concat_to_product E model hW hWords hInv hSymm hRaw haWord
      br (self a ha) yxConcat leftProduct
    have rightEq : right = zero := (reductionEqual_iff_results_equal E model hW hWords
      cancelRight.1 (inWords zero hz) xyRun (self zero hz)).mp cancelRight
    have leftEq : left = zero := (reductionEqual_iff_results_equal E model hW hWords
      cancelLeft.1 (inWords zero hz) yxRun (self zero hz)).mp cancelLeft
    exact ⟨b, hb, (spec a b zero).mpr ⟨ha, hb, rightEq ▸ rightProduct⟩,
      (spec b a zero).mpr ⟨hb, ha, leftEq ▸ leftProduct⟩⟩

end OAI.PartitionConsistency.InternalGroupTable

end

/- InternalFiniteUnions · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Binary unions of internal finite sets

Induction over the model's own omega adds one range value at a time to a
fixed finite set. This applies also to externally nonstandard finite sets.
-/

namespace OAI.PartitionConsistency.InternalFiniteUnions

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFiniteRanges InternalOmegaInduction InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

def unionRangeSpec {n : ℕ} (a f d t : Fin n) : Formula n :=
  rename ![a, f, d, t] (.all ((Formula.mem 4 3).iff
    ((Formula.mem 4 0).disj (rangeAt 1 2 4))) : Formula 4)

theorem realize_unionRangeSpec {n : ℕ} (v : Fin n → M) (a f d t : Fin n) :
    Realize E v (unionRangeSpec a f d t) ↔
      ∀ x, E x (v t) ↔ E x (v a) ∨ RangeAt E (v f) (v d) x := by
  simp [unionRangeSpec, Realize, realize_rangeAt, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]
  constructor
  · intro h x
    exact ⟨(h x).1, (h x).2⟩
  · intro h x
    exact ⟨(h x).mp, (h x).mpr⟩

def finiteUnionRange : Formula 2 :=
  .all ((functionOn 2 1).imp (.all ((unionRangeSpec 0 2 1 3).imp (finiteSet 3))))

theorem realize_finiteUnionRange (a n : M) :
    Realize E (Fin.snoc ![a] n) finiteUnionRange ↔ ∀ f,
      Realize E ![f, n] (functionOn 0 1) → ∀ t,
      (∀ x, E x t ↔ E x a ∨ RangeAt E f n x) → Realize E ![t] finiteFormula := by
  simp [finiteUnionRange, Realize, realize_functionOn, realize_unionRangeSpec, realize_finiteSet]

/-- A union of two internally finite sets is internally finite. -/
theorem finite_union (model : Models E ZF) {a b u : M}
    (ha : Realize E ![a] finiteFormula) (hb : Realize E ![b] finiteFormula)
    (union : ∀ x, E x u ↔ E x a ∨ E x b) : Realize E ![u] finiteFormula := by
  classical
  obtain ⟨w, hw, n, hn, f, _, surj⟩ := (realize_finiteFormula E b).mp hb
  have onto := (realize_surjection E ![f, n, b] 0 1 2).mp surj
  have graph := ((realize_mapsTo E ![f, n, b] 0 1 2).mp onto.1).1
  have claim : ∀ k, E k w → Realize E (Fin.snoc ![a] k) finiteUnionRange :=
    omega_induction E model hw finiteUnionRange ![a] (by
    intro z _ empty
    apply (realize_finiteUnionRange E a z).mpr
    intro f' _ t spec
    have eq : t = a := model_extensionality E model fun x => (spec x).trans
      ⟨fun h => h.elim id (fun ⟨i, hi, _⟩ => (empty i hi).elim), Or.inl⟩
    exact eq.symm ▸ ha) (by
    intro i j _ _ succ ih
    apply (realize_finiteUnionRange E a j).mpr
    intro f' graph' t spec
    obtain ⟨g, v, graphG, added⟩ := exists_succRangeRestriction E model graph' succ
    obtain ⟨r, rangeR⟩ := exists_image E model graphG (fun _ h => h)
    obtain ⟨old, unionOld⟩ := exists_binaryUnion E model a r
    have oldSpec (x : M) : E x old ↔ E x a ∨ RangeAt E g i x :=
      (unionOld x).trans (or_congr Iff.rfl (rangeR x))
    have oldFinite := (realize_finiteUnionRange E a i).mp ih g graphG old oldSpec
    have specT (x : M) : E x t ↔ E x old ∨ x = v :=
      (spec x).trans ((or_congr Iff.rfl (added x)).trans
        (by rw [← or_assoc, ← oldSpec x]))
    by_cases hv : E v old
    · have eq : t = old := model_extensionality E model fun x => (specT x).trans
        ⟨fun h => h.elim id (fun e => e.symm ▸ hv), Or.inl⟩
      exact eq.symm ▸ oldFinite
    · exact adjoin_is_finite E model oldFinite hv specT)
  apply (realize_finiteUnionRange E a n).mp (claim n hn) f graph u
  intro x
  exact (union x).trans (or_congr Iff.rfl ⟨fun hx => onto.2 x hx,
    fun ⟨i, hi, value⟩ => ((realize_mapsTo E ![f, n, b] 0 1 2).mp onto.1).2 i x hi value⟩)

end OAI.PartitionConsistency.InternalFiniteUnions

end

/- InternalFiniteLinearOrder · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Minima of internal finite linearly ordered sets

The fixed-field section argument selects the least element of a finite
support intersection in the lexicographic order on subsets of an ordinal.
This module establishes finite minima for any supplied internal linear order.
Induction takes place in the model's own omega.
-/

namespace OAI.PartitionConsistency.InternalFiniteLinearOrder

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFiniteRanges InternalOmegaInduction

variable {M : Type*} (E : M → M → Prop)

def LinearOn (relation carrier : M) : Prop :=
  (∀ a, E a carrier → ¬ EdgeSpec E relation a a) ∧
  (∀ a b c, E a carrier → E b carrier → E c carrier →
    EdgeSpec E relation a b → EdgeSpec E relation b c → EdgeSpec E relation a c) ∧
  ∀ a b, E a carrier → E b carrier → a = b ∨ EdgeSpec E relation a b ∨ EdgeSpec E relation b a

def Least (relation s x : M) : Prop :=
  E x s ∧ ∀ y, E y s → y = x ∨ EdgeSpec E relation x y

def least {n : ℕ} (relation s x : Fin n) : Formula n :=
  rename ![relation, s, x] ((Formula.mem 2 1).conj
    (.all ((Formula.mem 3 1).imp ((Formula.equal 3 2).disj (edge 0 2 3)))) : Formula 3)

theorem realize_least {n : ℕ} (v : Fin n → M) (relation s x : Fin n) :
    Realize E v (least relation s x) ↔ Least E (v relation) (v s) (v x) := by
  simp [least, Least, Realize, realize_edge, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def rangeLeast {n : ℕ} (relation f d x : Fin n) : Formula n :=
  rename ![relation, f, d, x] ((rangeAt 1 2 3).conj
    (.all ((rangeAt 1 2 4).imp ((Formula.equal 4 3).disj (edge 0 3 4)))) : Formula 4)

theorem realize_rangeLeast {n : ℕ} (v : Fin n → M) (relation f d x : Fin n) :
    Realize E v (rangeLeast relation f d x) ↔
      RangeAt E (v f) (v d) (v x) ∧
        ∀ y, RangeAt E (v f) (v d) y → y = v x ∨ EdgeSpec E (v relation) (v x) y := by
  simp [rangeLeast, Realize, realize_rangeAt, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

def finiteRangeMinimum : Formula 3 :=
  .all ((mapsTo 3 2 1).imp ((nonempty 2).imp (.ex (rangeLeast 0 3 2 4))))

private theorem realize_finiteRangeMinimum (relation carrier d : M) :
    Realize E (Fin.snoc ![relation, carrier] d) finiteRangeMinimum ↔
      ∀ f, Realize E ![f, d, carrier] (mapsTo 0 1 2) →
        (∃ x, E x d) → ∃ x, RangeAt E f d x ∧
          ∀ y, RangeAt E f d y → y = x ∨ EdgeSpec E relation x y := by
  simp [finiteRangeMinimum, Realize, realize_mapsTo, realize_nonempty, realize_rangeLeast]

/-- Every nonempty finite range in an internally linearly ordered carrier
has a least element. -/
theorem finite_range_has_least (model : Models E ZF) {w d f carrier relation : M}
    (hOmega : Realize E ![w] (omega 0)) (hD : E d w)
    (order : LinearOn E relation carrier) (maps : Realize E ![f, d, carrier] (mapsTo 0 1 2))
    (nonempty : ∃ x, E x d) :
    ∃ x, RangeAt E f d x ∧ ∀ y, RangeAt E f d y → y = x ∨ EdgeSpec E relation x y := by
  classical
  have claim := omega_induction E model hOmega finiteRangeMinimum ![relation, carrier] (by
    intro z _ empty
    apply (realize_finiteRangeMinimum E relation carrier z).mpr
    intro _ _ nonempty
    obtain ⟨x, hx⟩ := nonempty
    exact (empty x hx).elim) (by
    intro i j _ _ next ih
    apply (realize_finiteRangeMinimum E relation carrier j).mpr
    intro f maps _
    have mapsF := (realize_mapsTo E ![f, j, carrier] 0 1 2).mp maps
    obtain ⟨g, last, graphG, split⟩ := exists_succRangeRestriction E model mapsF.1 next
    have lastIn : E last carrier := by
      have inRange := (split last).mpr (.inr rfl)
      obtain ⟨k, hk, edge⟩ := inRange
      exact mapsF.2 k last hk edge
    have gMaps : Realize E ![g, i, carrier] (mapsTo 0 1 2) := by
      refine (realize_mapsTo E ![g, i, carrier] 0 1 2).mpr ⟨graphG, fun k v hk edge => ?_⟩
      have inRange := (split v).mpr (.inl ⟨k, hk, edge⟩)
      obtain ⟨p, hp, fp⟩ := inRange
      exact mapsF.2 p v hp fp
    by_cases has : ∃ x, E x i
    · obtain ⟨m, hm, least⟩ := (realize_finiteRangeMinimum E relation carrier i).mp ih g gMaps has
      have mIn : E m carrier := by
        obtain ⟨k, hk, edge⟩ := hm
        exact ((realize_mapsTo E ![g, i, carrier] 0 1 2).mp gMaps).2 k m hk edge
      rcases order.2.2 m last mIn lastIn with same | before | after
      · refine ⟨m, (split m).mpr (.inl hm), fun v hv => ?_⟩
        rcases (split v).mp hv with old | equal
        · exact least v old
        · exact .inl (equal.trans same.symm)
      · refine ⟨m, (split m).mpr (.inl hm), fun v hv => ?_⟩
        rcases (split v).mp hv with old | equal
        · exact least v old
        · exact .inr (equal.symm ▸ before)
      · refine ⟨last, (split last).mpr (.inr rfl), fun v hv => ?_⟩
        rcases (split v).mp hv with old | equal
        · rcases least v old with eq | mv
          · exact .inr (eq.symm ▸ after)
          · have vIn : E v carrier := by
              obtain ⟨k, hk, edge⟩ := old
              exact ((realize_mapsTo E ![g, i, carrier] 0 1 2).mp gMaps).2 k v hk edge
            exact .inr (order.2.1 last m v lastIn mIn vIn after mv)
        · exact .inl equal
    · refine ⟨last, (split last).mpr (.inr rfl), fun v hv => ?_⟩
      rcases (split v).mp hv with ⟨k, hk, _⟩ | equal
      · exact (has ⟨k, hk⟩).elim
      · exact .inl equal)
  exact (realize_finiteRangeMinimum E relation carrier d).mp (claim d hD) f maps nonempty

/-- Every nonempty internally finite subset of a linearly ordered set has
a unique least member. -/
theorem finite_set_has_unique_least (model : Models E ZF) {s carrier relation : M}
    (finite : Realize E ![s] finiteFormula) (subset : ∀ x, E x s → E x carrier)
    (order : LinearOn E relation carrier) (inhabited : ∃ x, E x s) :
    ∃! x, Least E relation s x := by
  obtain ⟨w, hw, n, hn, f, _, onto⟩ := (realize_finiteFormula E s).mp finite
  have surj := (realize_surjection E ![f, n, s] 0 1 2).mp onto
  have mapS := (realize_mapsTo E ![f, n, s] 0 1 2).mp surj.1
  have mapCarrier : Realize E ![f, n, carrier] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![f, n, carrier] 0 1 2).mpr ⟨mapS.1, fun i x hi edge => subset x (mapS.2 i x hi edge)⟩
  have nonemptyN : ∃ i, E i n := by
    obtain ⟨x, hx⟩ := inhabited
    obtain ⟨i, hi, _⟩ := surj.2 x hx
    exact ⟨i, hi⟩
  have range (x : M) : RangeAt E f n x ↔ E x s :=
    ⟨fun ⟨i, hi, edge⟩ => mapS.2 i x hi edge, fun hx => surj.2 x hx⟩
  obtain ⟨m, hm, min⟩ := finite_range_has_least E model hw hn order mapCarrier nonemptyN
  have isLeast : Least E relation s m := ⟨(range m).mp hm, fun y hy => min y ((range y).mpr hy)⟩
  refine ⟨m, isLeast, fun y hy => ?_⟩
  rcases hy.2 m isLeast.1 with same | ym
  · exact same.symm
  · rcases isLeast.2 y hy.1 with same | my
    · exact same
    · exact (order.1 y (subset y hy.1) (order.2.1 y m y (subset y hy.1)
        (subset m isLeast.1) (subset y hy.1) ym my)).elim

end OAI.PartitionConsistency.InternalFiniteLinearOrder

end

/- InternalDisjointUnion · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Disjoint unions with internal tags

An internal Cartesian product bounds the disjoint union. Separation then keeps
the pairs with the designated tag for each summand.
-/

namespace OAI.PartitionConsistency.InternalDisjointUnion

open Formula SetLanguage InternalGraphs InternalSlices InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

def taggedMember {n : ℕ} (a b l r z : Fin n) : Formula n :=
  rename ![a, b, l, r, z] (.ex (((Formula.mem 5 0).conj (orderedPair 4 2 5)).disj
    ((Formula.mem 5 1).conj (orderedPair 4 3 5))) : Formula 5)

theorem realize_taggedMember {n : ℕ} (v : Fin n → M) (a b l r z : Fin n) :
    Realize E v (taggedMember a b l r z) ↔
      ∃ x, (E x (v a) ∧ OrderedPairSpec E (v z) (v l) x) ∨
        (E x (v b) ∧ OrderedPairSpec E (v z) (v r) x) := by
  simp [taggedMember, Realize, realize_orderedPair, Function.comp_def, Fin.snoc,
    Fin.castPred, Fin.castLT]

def disjointUnion {n : ℕ} (d a b l r : Fin n) : Formula n :=
  rename ![d, a, b, l, r] (.all ((Formula.mem 5 0).iff (taggedMember 1 2 3 4 5)) : Formula 5)

theorem realize_disjointUnion {n : ℕ} (v : Fin n → M) (d a b l r : Fin n) :
    Realize E v (disjointUnion d a b l r) ↔
      ∀ p, E p (v d) ↔ ∃ x,
        (E x (v a) ∧ OrderedPairSpec E p (v l) x) ∨
        (E x (v b) ∧ OrderedPairSpec E p (v r) x) := by
  simp only [disjointUnion, Realize, realize_rename, realize_taggedMember, Function.comp_def]
  exact forall_congr' fun _ => iff_def.symm

theorem exists_disjointUnion (model : Models E ZF) (a b l r : M) :
    ∃ d, Realize E ![d, a, b, l, r] (disjointUnion 0 1 2 3 4) := by
  obtain ⟨u, hu⟩ := exists_binaryUnion E model a b
  obtain ⟨tag, hTag⟩ := unorderedPair_exists E model l r
  obtain ⟨cart, hCart⟩ := exists_cartesian E model tag u
  have contents := (realize_cartesian E ![cart, tag, u] 0 1 2).mp hCart
  let φ : Formula 5 := taggedMember 0 1 2 3 4
  obtain ⟨d, hd⟩ := (SetLanguage.realize_separation E φ).mp
    (model _ (IsZFAxiom.separation φ)) ![a, b, l, r] cart
  refine ⟨d, (realize_disjointUnion E ![d, a, b, l, r] 0 1 2 3 4).mpr fun p => ?_⟩
  have meaning := realize_taggedMember E (Fin.snoc ![a, b, l, r] p) 0 1 2 3 4
  refine ⟨fun hp => meaning.mp ((hd p).mp hp).2, ?_⟩
  intro summand
  refine (hd p).mpr ⟨?_, meaning.mpr summand⟩
  obtain ⟨x, left | right⟩ := summand
  · exact (contents p).mpr ⟨l, x, (hTag l).mpr (.inl rfl), (hu x).mpr (.inl left.1), left.2⟩
  · exact (contents p).mpr ⟨r, x, (hTag r).mpr (.inr rfl), (hu x).mpr (.inr right.1), right.2⟩

end OAI.PartitionConsistency.InternalDisjointUnion

end

/- InternalCardinalOperations · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal bijections for cardinal normal forms

First-order formulas and Replacement transport a product along a bijection
of its second factor and assemble a bijection from two disjoint parts.
-/

namespace OAI.PartitionConsistency.InternalCardinalOperations

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalDisjointUnion InternalAntichains InternalFiniteSets

variable {M : Type*} (E : M → M → Prop)

def productValue : Formula 3 :=
  .ex (.ex (.ex ((orderedPair 1 3 4).conj ((orderedPair 2 3 5).conj (edge 0 4 5)))))

theorem realize_productValue (f p q : M) :
    Realize E (Fin.snoc (Fin.snoc ![f] p) q) productValue ↔
      ∃ a x y, OrderedPairSpec E p a x ∧ OrderedPairSpec E q a y ∧ EdgeSpec E f x y := by
  simp [productValue, Realize, realize_orderedPair, realize_edge]

theorem exists_productBijection_right (model : Models E ZF) {f A B C P Q : M}
    (inject : Realize E ![f, B, C] (injection 0 1 2))
    (surject : Realize E ![f, B, C] (surjection 0 1 2))
    (hP : Realize E ![P, A, B] (cartesian 0 1 2))
    (hQ : Realize E ![Q, A, C] (cartesian 0 1 2)) :
    ∃ g, Realize E ![g, P, Q] (injection 0 1 2) ∧ Realize E ![g, P, Q] (surjection 0 1 2) := by
  have left := (realize_cartesian E ![P, A, B] 0 1 2).mp hP
  have right := (realize_cartesian E ![Q, A, C] 0 1 2).mp hQ
  have inj := (realize_injection E ![f, B, C] 0 1 2).mp inject
  have onto := (realize_surjection E ![f, B, C] 0 1 2).mp surject
  have maps := (realize_mapsTo E ![f, B, C] 0 1 2).mp inj.1
  have applyF := ((realize_functionOn E ![f, B] 0 1).mp maps.1).2
  have coordinates (p a x : M) (hp : E p P) (pair : OrderedPairSpec E p a x) : E a A ∧ E x B := by
    obtain ⟨v, w, hv, hw, pair'⟩ := (left p).mp hp
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair' pair
    exact ⟨hv, hw⟩
  have total (p : M) (hp : E p P) : ∃! q, Realize E (Fin.snoc (Fin.snoc ![f] p) q) productValue := by
    obtain ⟨a, x, ha, hx, hPair⟩ := (left p).mp hp
    obtain ⟨y, hy, unique⟩ := applyF x hx
    obtain ⟨q, pairQ⟩ := orderedPair_exists E model a y
    refine ⟨q, (realize_productValue E f p q).mpr ⟨a, x, y, hPair, pairQ, hy⟩, fun q' h' => ?_⟩
    obtain ⟨a', x', y', pairP', pairQ', hy'⟩ := (realize_productValue E f p q').mp h'
    obtain ⟨ea, ex⟩ := orderedPair_injective E pairP' hPair
    subst a'
    subst x'
    exact orderedPair_unique E model ((unique y' hy') ▸ pairQ') pairQ
  obtain ⟨g, hg, hEdge⟩ := exists_functionGraph E model productValue ![f] P total
  have edgeG (p q : M) : EdgeSpec E g p q ↔ E p P ∧
      ∃ a x y, OrderedPairSpec E p a x ∧ OrderedPairSpec E q a y ∧ EdgeSpec E f x y :=
    (realize_edge E ![g, p, q] 0 1 2).symm.trans
      ((hEdge p q).trans (and_congr_right fun _ => realize_productValue E f p q))
  have into : Realize E ![g, P, Q] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![g, P, Q] 0 1 2).mpr ⟨hg, fun p q hp h => ?_⟩
    obtain ⟨_, a, x, y, pairP, pairQ, hxy⟩ := (edgeG p q).mp h
    obtain ⟨ha, hx⟩ := coordinates p a x hp pairP
    exact (right q).mpr ⟨a, y, ha, maps.2 x y hx hxy, pairQ⟩
  refine ⟨g, (realize_injection E ![g, P, Q] 0 1 2).mpr ⟨into, ?_⟩,
    (realize_surjection E ![g, P, Q] 0 1 2).mpr ⟨into, ?_⟩⟩
  · intro p p' q hp hp' h h'
    obtain ⟨_, a, x, y, pairP, pairQ, hxy⟩ := (edgeG p q).mp h
    obtain ⟨_, a', x', y', pairP', pairQ', hxy'⟩ := (edgeG p' q).mp h'
    obtain ⟨ea, ey⟩ := orderedPair_injective E pairQ' pairQ
    subst a'
    subst y'
    have ex := inj.2 x x' y (coordinates p a x hp pairP).2 (coordinates p' a x' hp' pairP').2 hxy hxy'
    exact orderedPair_unique E model (ex ▸ pairP) pairP'
  · intro q hq
    obtain ⟨a, y, ha, hy, pairQ⟩ := (right q).mp hq
    obtain ⟨x, hx, hxy⟩ := onto.2 y hy
    obtain ⟨p, pairP⟩ := orderedPair_exists E model a x
    have hp := (left p).mpr ⟨a, x, ha, hx, pairP⟩
    exact ⟨p, hp, (edgeG p q).mpr ⟨hp, a, x, y, pairP, pairQ, hxy⟩⟩

def sumValue : Formula 8 := .ex
  (((Formula.mem 8 2).conj ((orderedPair 6 4 8).conj (edge 0 8 7))).disj
    ((Formula.mem 8 3).conj ((orderedPair 6 5 8).conj (edge 1 8 7))))

theorem realize_sumValue (f g P Q l r p y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, g, P, Q, l, r] p) y) sumValue ↔
      ∃ x, (E x P ∧ OrderedPairSpec E p l x ∧ EdgeSpec E f x y) ∨
        (E x Q ∧ OrderedPairSpec E p r x ∧ EdgeSpec E g x y) := by
  simp [sumValue, Realize, realize_orderedPair, realize_edge]

theorem exists_bijection_of_disjointParts (model : Models E ZF) {f g P Q Y W X D l r : M}
    (distinct : l ≠ r) (hD : Realize E ![D, P, Q, l, r] (disjointUnion 0 1 2 3 4))
    (hY : Realize E ![f, P, Y] (injection 0 1 2))
    (ontoY : Realize E ![f, P, Y] (surjection 0 1 2))
    (hW : Realize E ![g, Q, W] (injection 0 1 2))
    (ontoW : Realize E ![g, Q, W] (surjection 0 1 2))
    (cover : ∀ x, E x X ↔ E x Y ∨ E x W) (disjoint : ∀ x, E x Y → ¬ E x W) :
    ∃ h, Realize E ![h, D, X] (injection 0 1 2) ∧ Realize E ![h, D, X] (surjection 0 1 2) := by
  have domain := (realize_disjointUnion E ![D, P, Q, l, r] 0 1 2 3 4).mp hD
  have injF := (realize_injection E ![f, P, Y] 0 1 2).mp hY
  have injG := (realize_injection E ![g, Q, W] 0 1 2).mp hW
  have mapF := (realize_mapsTo E ![f, P, Y] 0 1 2).mp injF.1
  have mapG := (realize_mapsTo E ![g, Q, W] 0 1 2).mp injG.1
  have singleF := ((realize_functionOn E ![f, P] 0 1).mp mapF.1).2
  have singleG := ((realize_functionOn E ![g, Q] 0 1).mp mapG.1).2
  have total (p : M) (hp : E p D) : ∃! y, Realize E (Fin.snoc (Fin.snoc ![f, g, P, Q, l, r] p) y) sumValue := by
    obtain ⟨x, left | right⟩ := (domain p).mp hp
    · obtain ⟨y, hy, unique⟩ := singleF x left.1
      refine ⟨y, (realize_sumValue E f g P Q l r p y).mpr ⟨x, .inl ⟨left.1, left.2, hy⟩⟩, fun z hz => ?_⟩
      obtain ⟨u, h | h⟩ := (realize_sumValue E f g P Q l r p z).mp hz
      · exact unique z ((orderedPair_injective E h.2.1 left.2).2 ▸ h.2.2)
      · exact (distinct (orderedPair_injective E left.2 h.2.1).1).elim
    · obtain ⟨y, hy, unique⟩ := singleG x right.1
      refine ⟨y, (realize_sumValue E f g P Q l r p y).mpr ⟨x, .inr ⟨right.1, right.2, hy⟩⟩, fun z hz => ?_⟩
      obtain ⟨u, h | h⟩ := (realize_sumValue E f g P Q l r p z).mp hz
      · exact (distinct (orderedPair_injective E h.2.1 right.2).1).elim
      · exact unique z ((orderedPair_injective E h.2.1 right.2).2 ▸ h.2.2)
  obtain ⟨h, hh, hEdges⟩ := exists_functionGraph E model sumValue ![f, g, P, Q, l, r] D total
  have edges (p y : M) : EdgeSpec E h p y ↔ E p D ∧
      ∃ x, (E x P ∧ OrderedPairSpec E p l x ∧ EdgeSpec E f x y) ∨
        (E x Q ∧ OrderedPairSpec E p r x ∧ EdgeSpec E g x y) :=
    (realize_edge E ![h, p, y] 0 1 2).symm.trans
      ((hEdges p y).trans (and_congr_right fun _ => realize_sumValue E f g P Q l r p y))
  have into : Realize E ![h, D, X] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![h, D, X] 0 1 2).mpr ⟨hh, fun p y _ hP => ?_⟩
    obtain ⟨_, x, left | right⟩ := (edges p y).mp hP
    · exact (cover y).mpr (.inl (mapF.2 x y left.1 left.2.2))
    · exact (cover y).mpr (.inr (mapG.2 x y right.1 right.2.2))
  refine ⟨h, (realize_injection E ![h, D, X] 0 1 2).mpr ⟨into, ?_⟩,
    (realize_surjection E ![h, D, X] 0 1 2).mpr ⟨into, ?_⟩⟩
  · intro p q y _ _ hp hq
    obtain ⟨_, x, hP | hP⟩ := (edges p y).mp hp <;> obtain ⟨_, z, hQ | hQ⟩ := (edges q y).mp hq
    · exact orderedPair_unique E model ((injF.2 x z y hP.1 hQ.1 hP.2.2 hQ.2.2) ▸ hP.2.1) hQ.2.1
    · exact (disjoint y (mapF.2 x y hP.1 hP.2.2) (mapG.2 z y hQ.1 hQ.2.2)).elim
    · exact (disjoint y (mapF.2 z y hQ.1 hQ.2.2) (mapG.2 x y hP.1 hP.2.2)).elim
    · exact orderedPair_unique E model ((injG.2 x z y hP.1 hQ.1 hP.2.2 hQ.2.2) ▸ hP.2.1) hQ.2.1
  · intro y hy
    rcases (cover y).mp hy with left | right
    · obtain ⟨x, hx, hxy⟩ := ((realize_surjection E ![f, P, Y] 0 1 2).mp ontoY).2 y left
      obtain ⟨p, pair⟩ := orderedPair_exists E model l x
      have hp := (domain p).mpr ⟨x, .inl ⟨hx, pair⟩⟩
      exact ⟨p, hp, (edges p y).mpr ⟨hp, x, .inl ⟨hx, pair, hxy⟩⟩⟩
    · obtain ⟨x, hx, hxy⟩ := ((realize_surjection E ![g, Q, W] 0 1 2).mp ontoW).2 y right
      obtain ⟨p, pair⟩ := orderedPair_exists E model r x
      have hp := (domain p).mpr ⟨x, .inr ⟨hx, pair⟩⟩
      exact ⟨p, hp, (edges p y).mpr ⟨hp, x, .inr ⟨hx, pair, hxy⟩⟩⟩

theorem exists_composition_bijection (model : Models E ZF) {f g a b c : M}
    (iF : Realize E ![f, a, b] (injection 0 1 2)) (sF : Realize E ![f, a, b] (surjection 0 1 2))
    (iG : Realize E ![g, b, c] (injection 0 1 2)) (sG : Realize E ![g, b, c] (surjection 0 1 2)) :
    ∃ h, Realize E ![h, a, c] (injection 0 1 2) ∧ Realize E ![h, a, c] (surjection 0 1 2) := by
  have injF := (realize_injection E ![f, a, b] 0 1 2).mp iF
  have injG := (realize_injection E ![g, b, c] 0 1 2).mp iG
  have mapF := (realize_mapsTo E ![f, a, b] 0 1 2).mp injF.1
  have surF := (realize_surjection E ![f, a, b] 0 1 2).mp sF
  have surG := (realize_surjection E ![g, b, c] 0 1 2).mp sG
  obtain ⟨h, hh, edges⟩ := exists_composition E model injF.1 injG.1
  refine ⟨h, (realize_injection E ![h, a, c] 0 1 2).mpr ⟨hh, ?_⟩,
    (realize_surjection E ![h, a, c] 0 1 2).mpr ⟨hh, ?_⟩⟩
  · intro x y z hx hy hxz hyz
    obtain ⟨_, u, hxu, huz⟩ := (edges x z).mp hxz
    obtain ⟨_, v, hyv, hvz⟩ := (edges y z).mp hyz
    have same := injG.2 u v z (mapF.2 x u hx hxu) (mapF.2 y v hy hyv) huz hvz
    exact injF.2 x y u hx hy hxu (same.symm ▸ hyv)
  · intro z hz
    obtain ⟨y, hy, hyz⟩ := surG.2 z hz
    obtain ⟨x, hx, hxy⟩ := surF.2 y hy
    exact ⟨x, hx, (edges x z).mpr ⟨hx, y, hxy, hyz⟩⟩

theorem exists_empty_bijection (model : Models E ZF) {a b : M}
    (ha : EmptySpec E a) (hb : EmptySpec E b) :
    ∃ f, Realize E ![f, a, b] (injection 0 1 2) ∧ Realize E ![f, a, b] (surjection 0 1 2) := by
  obtain ⟨f, hf⟩ := model emptySet IsZFAxiom.emptySet
  have empty := (realize_empty E _ 0).mp hf
  have graph : Realize E ![f, a] (functionOn 0 1) := (realize_functionOn E ![f, a] 0 1).mpr
      ⟨fun p hp => (empty p hp).elim, fun x hx => (ha x hx).elim⟩
  have into : Realize E ![f, a, b] (mapsTo 0 1 2) := (realize_mapsTo E ![f, a, b] 0 1 2).mpr
      ⟨graph, fun x _ hx _ => (ha x hx).elim⟩
  exact ⟨f, (realize_injection E ![f, a, b] 0 1 2).mpr ⟨into, fun x _ _ hx => (ha x hx).elim⟩,
    (realize_surjection E ![f, a, b] 0 1 2).mpr ⟨into, fun y hy => (hb y hy).elim⟩⟩

end OAI.PartitionConsistency.InternalCardinalOperations

end

/- InternalPowerSets · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Cantor growth of internal powersets

Images along an internal injection, the singleton graph, and diagonal
Separation give strict powerset growth by internal injection comparison.
-/

namespace OAI.PartitionConsistency.InternalPowerSets

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalAntichains InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

def PowerSetSpec (a p : M) : Prop := ∀ u, E u p ↔ ∀ x, E x u → E x a

def powerSetOf {n : ℕ} (a p : Fin n) : Formula n :=
  rename ![a, p] (.all ((Formula.mem 2 1).iff (subset 2 0)) : Formula 2)

theorem realize_powerSetOf {n : ℕ} (v : Fin n → M) (a p : Fin n) :
    Realize E v (powerSetOf a p) ↔ PowerSetSpec E (v a) (v p) := by
  simp only [powerSetOf, PowerSetSpec, Realize, realize_rename, realize_subset]
  constructor
  · intro h u
    exact ⟨(h u).1, (h u).2⟩
  · intro h u
    exact ⟨(h u).mp, (h u).mpr⟩

theorem powerSet_unique (model : Models E ZF) {a p q : M}
    (hp : PowerSetSpec E a p) (hq : PowerSetSpec E a q) : p = q :=
  model_extensionality E model fun u => (hp u).trans (hq u).symm

theorem exists_singletonInjection (model : Models E ZF) {a p : M} (spec : PowerSetSpec E a p) :
    ∃ f, Realize E ![f, a, p] (injection 0 1 2) := by
  let φ : Formula 2 := unorderedPair 1 0 0
  have singleton (x u : M) : Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) u) φ ↔ PairSpec E u x x :=
    realize_unorderedPair E (Fin.snoc (Fin.snoc Fin.elim0 x) u) 1 0 0
  have total (x : M) (_ : E x a) : ∃! u, Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) u) φ := by
    obtain ⟨u, hu⟩ := unorderedPair_exists E model x x
    refine ⟨u, (singleton x u).mpr hu, fun v hv => ?_⟩
    exact model_extensionality E model fun y => (((singleton x v).mp hv) y).trans (hu y).symm
  obtain ⟨f, graph, edges⟩ := exists_functionGraph E model φ Fin.elim0 a total
  have value (x u : M) (e : EdgeSpec E f x u) : PairSpec E u x x :=
    (singleton x u).mp ((edges x u).mp ((realize_edge E ![f, x, u] 0 1 2).mpr e)).2
  have maps : Realize E ![f, a, p] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![f, a, p] 0 1 2).mpr ⟨graph, fun x u hx edge => (spec u).mpr ?_⟩
    intro y hy
    exact ((value x u edge y).mp hy).elim (fun eq => eq.symm ▸ hx) (fun eq => eq.symm ▸ hx)
  exact ⟨f, (realize_injection E ![f, a, p] 0 1 2).mpr ⟨maps, fun x y u _ _ hx hy =>
    ((value y u hy x).mp ((value x u hx x).mpr (.inl rfl))).elim id id⟩⟩

def diagonalFormula : Formula 3 := .ex ((Formula.mem 3 1).conj
    ((edge 0 3 2).conj (Formula.mem 2 3).neg))

/-- Diagonal Separation rules out an internal injection of a powerset into
its base. -/
theorem cantor_no_injection (model : Models E ZF) {a p : M} (spec : PowerSetSpec E a p) :
    ¬ ∃ f, Realize E ![f, p, a] (injection 0 1 2) := by
  rintro ⟨f, hF⟩
  have inj := (realize_injection E ![f, p, a] 0 1 2).mp hF
  have into := (realize_mapsTo E ![f, p, a] 0 1 2).mp inj.1
  obtain ⟨d, hd⟩ := (realize_separation E diagonalFormula).mp
    (model _ (IsZFAxiom.separation diagonalFormula)) ![f, p] a
  have diag (x : M) : E x d ↔ E x a ∧ ∃ u, E u p ∧ EdgeSpec E f u x ∧ ¬ E x u := by
    have meaning : Realize E (Fin.snoc ![f, p] x) diagonalFormula ↔
        ∃ u, E u p ∧ EdgeSpec E f u x ∧ ¬ E x u := by
      simp [diagonalFormula, Realize, realize_edge]
    exact (hd x).trans (and_congr_right fun _ => meaning)
  have hp : E d p := (spec d).mpr fun x hx => ((diag x).mp hx).1
  obtain ⟨x, hx, _⟩ := ((realize_functionOn E ![f, p] 0 1).mp into.1).2 d hp
  have paradox (h : E x d) : False := by
    obtain ⟨_, u, hu, val, excluded⟩ := (diag x).mp h
    exact excluded (inj.2 d u x hp hu hx val ▸ h)
  exact paradox ((diag x).mpr ⟨into.2 d x hp hx, d, hp, hx, paradox⟩)

def subsetImage {n : ℕ} (f u v : Fin n) : Formula n := rename ![f, u, v]
  (.all ((Formula.mem 3 2).iff (.ex ((Formula.mem 4 1).conj (edge 0 4 3)))) : Formula 3)

theorem realize_subsetImage {n : ℕ} (env : Fin n → M) (f u v : Fin n) :
    Realize E env (subsetImage f u v) ↔
      ∀ y, E y (env v) ↔ ∃ x, E x (env u) ∧ EdgeSpec E (env f) x y := by
  simp [subsetImage, Realize, realize_edge, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]
  constructor
  · intro h y
    exact ⟨(h y).1, fun ⟨x, hx, value⟩ => (h y).2 x hx value⟩
  · intro h y
    exact ⟨(h y).mp, fun x hx value => (h y).mpr ⟨x, hx, value⟩⟩

/-- Taking the internal images of subsets along an injection gives an
internal injection of powersets. -/
theorem powerSet_imageInjection (model : Models E ZF) {a b p q f : M}
    (hp : PowerSetSpec E a p) (hq : PowerSetSpec E b q)
    (hf : Realize E ![f, a, b] (injection 0 1 2)) :
    ∃ g, Realize E ![g, p, q] (injection 0 1 2) ∧
      ∀ u v, EdgeSpec E g u v → ∀ y, E y v ↔ ∃ x, E x u ∧ EdgeSpec E f x y := by
  have inj := (realize_injection E ![f, a, b] 0 1 2).mp hf
  have maps := (realize_mapsTo E ![f, a, b] 0 1 2).mp inj.1
  have atX := ((realize_functionOn E ![f, a] 0 1).mp maps.1).2
  let φ : Formula 3 := subsetImage 0 1 2
  have spec (u v : M) : Realize E (Fin.snoc (Fin.snoc ![f] u) v) φ ↔
      ∀ y, E y v ↔ ∃ x, E x u ∧ EdgeSpec E f x y :=
    realize_subsetImage E (Fin.snoc (Fin.snoc ![f] u) v) 0 1 2
  have total (u : M) (hu : E u p) : ∃! v, Realize E (Fin.snoc (Fin.snoc ![f] u) v) φ := by
    obtain ⟨v, hv⟩ := exists_image E model maps.1 ((hp u).mp hu)
    exact ⟨v, (spec u v).mpr hv, fun w hw => model_extensionality E model
      fun y => ((spec u w).mp hw y).trans (hv y).symm⟩
  obtain ⟨g, hg, edges⟩ := exists_functionGraph E model φ ![f] p total
  have image (u v : M) (edge : EdgeSpec E g u v) : ∀ y, E y v ↔ ∃ x, E x u ∧ EdgeSpec E f x y :=
    (spec u v).mp ((edges u v).mp ((realize_edge E ![g, u, v] 0 1 2).mpr edge)).2
  have into : Realize E ![g, p, q] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![g, p, q] 0 1 2).mpr ⟨hg, fun u v hu edge => (hq v).mpr ?_⟩
    intro y hy
    obtain ⟨x, hx, edgeF⟩ := (image u v edge y).mp hy
    exact maps.2 x y ((hp u).mp hu x hx) edgeF
  have recovery (u v x y : M) (hu : E u p) (hx : E x a)
      (eg : EdgeSpec E g u v) (ef : EdgeSpec E f x y) : E x u ↔ E y v := by
    refine ⟨fun h => (image u v eg y).mpr ⟨x, h, ef⟩, fun h => ?_⟩
    obtain ⟨z, hz, ez⟩ := (image u v eg y).mp h
    have eq : z = x := inj.2 z x y ((hp u).mp hu z hz) hx ez ef
    exact eq ▸ hz
  refine ⟨g, (realize_injection E ![g, p, q] 0 1 2).mpr ⟨into, ?_⟩, image⟩
  intro u v w hu hv eu ev
  apply model_extensionality E model
  intro x
  constructor
  · intro hx
    have inA := (hp u).mp hu x hx
    obtain ⟨y, ey, _⟩ := atX x inA
    exact (recovery v w x y hv inA ev ey).mpr ((recovery u w x y hu inA eu ey).mp hx)
  · intro hx
    have inA := (hp v).mp hv x hx
    obtain ⟨y, ey, _⟩ := atX x inA
    exact (recovery u w x y hu inA eu ey).mpr ((recovery v w x y hv inA ev ey).mp hx)

theorem powerSet_mono (model : Models E ZF) {a b p q f : M}
    (hp : PowerSetSpec E a p) (hq : PowerSetSpec E b q)
    (hf : Realize E ![f, a, b] (injection 0 1 2)) :
    ∃ g, Realize E ![g, p, q] (injection 0 1 2) := by
  obtain ⟨g, hg, _⟩ := powerSet_imageInjection E model hp hq hf
  exact ⟨g, hg⟩

def inPreimage : Formula 3 := .ex ((Formula.mem 3 1).conj (edge 0 2 3))

theorem powerSet_bijection (model : Models E ZF) {a b p q f : M}
    (hp : PowerSetSpec E a p) (hq : PowerSetSpec E b q)
    (inject : Realize E ![f, a, b] (injection 0 1 2))
    (surject : Realize E ![f, a, b] (surjection 0 1 2)) :
    ∃ g, Realize E ![g, p, q] (injection 0 1 2) ∧ Realize E ![g, p, q] (surjection 0 1 2) := by
  obtain ⟨g, hG, image⟩ := powerSet_imageInjection E model hp hq inject
  have surj := (realize_surjection E ![f, a, b] 0 1 2).mp surject
  have maps := (realize_mapsTo E ![f, a, b] 0 1 2).mp surj.1
  have evalF := ((realize_functionOn E ![f, a] 0 1).mp maps.1).2
  have gMaps := ((realize_injection E ![g, p, q] 0 1 2).mp hG).1
  have evalG := ((realize_functionOn E ![g, p] 0 1).mp ((realize_mapsTo E ![g, p, q] 0 1 2).mp gMaps).1).2
  refine ⟨g, hG, (realize_surjection E ![g, p, q] 0 1 2).mpr ⟨gMaps, ?_⟩⟩
  intro v hv
  obtain ⟨u, hu⟩ := (realize_separation E inPreimage).mp
    (model _ (IsZFAxiom.separation inPreimage)) ![f, v] a
  have preimage (x : M) : E x u ↔ E x a ∧ ∃ y, E y v ∧ EdgeSpec E f x y := by
    have meaning : Realize E (Fin.snoc ![f, v] x) inPreimage ↔ ∃ y, E y v ∧ EdgeSpec E f x y := by
      simp [inPreimage, Realize, realize_edge]
    exact (hu x).trans (and_congr_right fun _ => meaning)
  have inP := (hp u).mpr fun x hx => ((preimage x).mp hx).1
  obtain ⟨w, hW, _⟩ := evalG u inP
  have same : w = v := model_extensionality E model fun y => by
    constructor
    · intro hy
      obtain ⟨x, hx, ex⟩ := (image u w hW y).mp hy
      obtain ⟨ha, z, hz, ez⟩ := (preimage x).mp hx
      obtain ⟨c, _, unique⟩ := evalF x ha
      have eq := (unique z ez).trans (unique y ex).symm
      exact eq ▸ hz
    · intro hy
      obtain ⟨x, hx, ex⟩ := surj.2 y ((hq v).mp hv y hy)
      exact (image u w hW y).mpr ⟨x, (preimage x).mpr ⟨hx, y, hy, ex⟩, ex⟩
  exact ⟨u, inP, same ▸ hW⟩

def Equinumerous (a b : M) : Prop := ∃ f, Realize E ![f, a, b] (injection 0 1 2) ∧
  Realize E ![f, a, b] (surjection 0 1 2)

def equinumerous {n : ℕ} (a b : Fin n) : Formula n := rename ![a, b]
  (.ex ((injection 2 0 1).conj (surjection 2 0 1)) : Formula 2)

theorem realize_equinumerous {n : ℕ} (v : Fin n → M) (a b : Fin n) :
    Realize E v (equinumerous a b) ↔ Equinumerous E (v a) (v b) := by
  simp only [equinumerous, Equinumerous, realize_rename, Realize]
  apply exists_congr
  intro f
  let env : Fin 3 → M := Fin.snoc (v ∘ ![a, b]) f
  exact and_congr (injection_normalize E env 2 0 1) (surjection_normalize E env 2 0 1)

theorem equinumerous_refl (model : Models E ZF) (a : M) : Equinumerous E a a := by
  let φ : Formula 2 := Formula.equal 0 1
  have meaning (x y : M) : Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) φ ↔ x = y := Iff.rfl
  obtain ⟨f, hf, raw⟩ := exists_functionGraph E model φ Fin.elim0 a (by
    intro x _
    exact ⟨x, (meaning x x).mpr rfl, fun y hy => ((meaning x y).mp hy).symm⟩)
  have edges (x y : M) : EdgeSpec E f x y ↔ E x a ∧ x = y :=
    (realize_edge E ![f, x, y] 0 1 2).symm.trans ((raw x y).trans (and_congr_right fun _ => meaning x y))
  have maps : Realize E ![f, a, a] (mapsTo 0 1 2) := (realize_mapsTo E ![f, a, a] 0 1 2).mpr
    ⟨hf, fun x y hx h => ((edges x y).mp h).2 ▸ hx⟩
  exact ⟨f, (realize_injection E ![f, a, a] 0 1 2).mpr ⟨maps, fun x y z _ _ hx hy =>
    ((edges x z).mp hx).2.trans ((edges y z).mp hy).2.symm⟩,
    (realize_surjection E ![f, a, a] 0 1 2).mpr ⟨maps, fun y hy => ⟨y, hy, (edges y y).mpr ⟨hy, rfl⟩⟩⟩⟩

theorem equinumerous_symm (model : Models E ZF) {a b : M} (h : Equinumerous E a b) : Equinumerous E b a := by
  obtain ⟨f, hi, hs⟩ := h
  obtain ⟨g, hi', hs', _⟩ := exists_inverse_bijection E model hi hs
  exact ⟨g, hi', hs'⟩

theorem equinumerous_trans (model : Models E ZF) {a b c : M}
    (h : Equinumerous E a b) (k : Equinumerous E b c) : Equinumerous E a c := by
  obtain ⟨f, hi, hs⟩ := h
  obtain ⟨g, ki, ks⟩ := k
  exact InternalCardinalOperations.exists_composition_bijection E model hi hs ki ks

theorem exists_equinumerous_subset (model : Models E ZF) {a b f : M}
    (hf : Realize E ![f, a, b] (injection 0 1 2)) :
    ∃ u, (∀ y, E y u → E y b) ∧ Equinumerous E a u := by
  have inject := (realize_injection E ![f, a, b] 0 1 2).mp hf
  have maps := (realize_mapsTo E ![f, a, b] 0 1 2).mp inject.1
  obtain ⟨u, image⟩ := exists_image E model maps.1 (fun _ hx => hx)
  have into : Realize E ![f, a, u] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![f, a, u] 0 1 2).mpr ⟨maps.1, fun x y hx h => (image y).mpr ⟨x, hx, h⟩⟩
  refine ⟨u, fun y hy => ?_, f, (realize_injection E ![f, a, u] 0 1 2).mpr ⟨into, inject.2⟩,
    (realize_surjection E ![f, a, u] 0 1 2).mpr ⟨into, fun y => (image y).mp⟩⟩
  obtain ⟨x, hx, h⟩ := (image y).mp hy
  exact maps.2 x y hx h

end OAI.PartitionConsistency.InternalPowerSets

end

/- InternalSubsetLexOrder · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Lexicographic order on an internal ordinal powerset

The fixed-field proof orders subsets of an ordinal lexicographically, then
takes minima only within finite subsets. This constructs that order inside
an arbitrary model of ZF using its own ordinal comparison and Separation.
-/

namespace OAI.PartitionConsistency.InternalSubsetLexOrder

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalOrdinalBounds InternalOrdinalOrder InternalFiniteSets InternalSetOperations InternalPowerSets
open InternalFiniteLinearOrder

variable {M : Type*} (E : M → M → Prop)

def SubsetLex (a b : M) : Prop :=
  ∃ i, E i b ∧ ¬ E i a ∧ ∀ j, E j i → (E j a ↔ E j b)

def subsetLex {n : ℕ} (a b : Fin n) : Formula n :=
  rename ![a, b] (.ex ((Formula.mem 2 1).conj ((Formula.mem 2 0).neg.conj
    (.all ((Formula.mem 3 2).imp ((Formula.mem 3 0).iff (Formula.mem 3 1)))))) : Formula 2)

theorem realize_subsetLex {n : ℕ} (env : Fin n → M) (a b : Fin n) :
    Realize E env (subsetLex a b) ↔ SubsetLex E (env a) (env b) := by
  simp [subsetLex, SubsetLex, Realize, Fin.snoc, Fin.castPred, Fin.castLT, ← iff_def]

def differs : Formula 3 :=
  ((Formula.mem 2 0).conj (Formula.mem 2 1).neg).disj
    ((Formula.mem 2 1).conj (Formula.mem 2 0).neg)

private theorem realize_differs (a b i : M) :
    Realize E (Fin.snoc ![a, b] i) differs ↔
      (E i a ∧ ¬ E i b) ∨ (E i b ∧ ¬ E i a) := by
  rfl

/-- Any two distinct subsets of an ordinal have a least disagreement. -/
theorem least_disagreement (model : Models E ZF) {kappa a b : M}
    (ord : Realize E ![kappa] (ordinal 0))
    (aSub : ∀ x, E x a → E x kappa) (bSub : ∀ x, E x b → E x kappa)
    (different : a ≠ b) :
    ∃ i, E i kappa ∧ ((E i a ∧ ¬ E i b) ∨ (E i b ∧ ¬ E i a)) ∧
      ∀ j, E j i → (E j a ↔ E j b) := by
  classical
  have someDiff : ∃ i, (E i a ∧ ¬ E i b) ∨ (E i b ∧ ¬ E i a) := by
    by_contra none
    apply different
    apply model_extensionality E model
    intro i
    constructor
    · intro ha
      by_contra hb
      exact none ⟨i, .inl ⟨ha, hb⟩⟩
    · intro hb
      by_contra ha
      exact none ⟨i, .inr ⟨hb, ha⟩⟩
  obtain ⟨w, witness⟩ := someDiff
  have wKappa := witness.elim (fun h => aSub w h.1) (fun h => bSub w h.1)
  obtain ⟨i, ⟨ordI, di, minimal⟩, _⟩ :=
    existsUnique_leastOrdinal E model differs ![a, b]
      ⟨w, ordinal_of_mem E model ord wKappa, (realize_differs E a b w).mpr witness⟩
  have difference := (realize_differs E a b i).mp di
  have iKappa : E i kappa := by
    rcases ordinal_trichotomy E model ordI (ordinal_of_mem E model ord wKappa) with eq | before | after
    · exact eq ▸ wKappa
    · exact ordinal_transitive E ord wKappa before
    · exact (minimal w (ordinal_of_mem E model ord wKappa) ((realize_differs E a b w).mpr witness) after).elim
  refine ⟨i, iKappa, difference, fun j before => ?_⟩
  by_contra fail
  have bad : (E j a ∧ ¬ E j b) ∨ (E j b ∧ ¬ E j a) := by
    by_cases ja : E j a <;> by_cases jb : E j b
    · exact (fail ⟨fun _ => jb, fun _ => ja⟩).elim
    · exact .inl ⟨ja, jb⟩
    · exact .inr ⟨jb, ja⟩
    · exact (fail ⟨fun h => (ja h).elim, fun h => (jb h).elim⟩).elim
  exact minimal j (ordinal_of_mem E model ordI before) ((realize_differs E a b j).mpr bad) before

theorem subsetLex_irrefl (a : M) : ¬ SubsetLex E a a := by
  rintro ⟨i, yes, no, _⟩
  exact no yes

theorem subsetLex_trans (model : Models E ZF) {kappa a b c : M}
    (ord : Realize E ![kappa] (ordinal 0))
    (_aSub : ∀ x, E x a → E x kappa) (bSub : ∀ x, E x b → E x kappa)
    (cSub : ∀ x, E x c → E x kappa) (ab : SubsetLex E a b) (bc : SubsetLex E b c) :
    SubsetLex E a c := by
  obtain ⟨i, ib, notIA, priorAB⟩ := ab
  obtain ⟨j, jc, notJB, priorBC⟩ := bc
  have iOrd := ordinal_of_mem E model ord (bSub i ib)
  have jOrd := ordinal_of_mem E model ord (cSub j jc)
  rcases ordinal_trichotomy E model iOrd jOrd with same | before | after
  · exact (notJB (same ▸ ib)).elim
  · refine ⟨i, (priorBC i before).mp ib, notIA, fun k hk => ?_⟩
    have kj := ordinal_transitive E jOrd before hk
    exact (priorAB k hk).trans (priorBC k kj)
  · refine ⟨j, jc, fun ja => notJB ((priorAB j after).mp ja), fun k hk => ?_⟩
    have ki := ordinal_transitive E iOrd after hk
    exact (priorAB k ki).trans (priorBC k hk)

def relationMember : Formula 1 :=
  .ex (.ex ((orderedPair 0 1 2).conj (subsetLex 1 2)))

private theorem realize_relationMember (p : M) :
    Realize E (Fin.snoc (Fin.elim0 : Fin 0 → M) p) relationMember ↔
      ∃ a b, OrderedPairSpec E p a b ∧ SubsetLex E a b := by
  simp only [relationMember, Realize, realize_orderedPair, realize_subsetLex]
  rfl

/-- The internal powerset has a definable strict linear order. -/
theorem exists_subsetLexOrder (model : Models E ZF) {kappa target : M}
    (ord : Realize E ![kappa] (ordinal 0)) (power : PowerSetSpec E kappa target) :
    ∃ relation, LinearOn E relation target ∧
      ∀ a b, E a target → E b target → (EdgeSpec E relation a b ↔ SubsetLex E a b) := by
  classical
  obtain ⟨square, hSquare⟩ := exists_cartesian E model target target
  obtain ⟨relation, hRel⟩ := (realize_separation E relationMember).mp
    (model _ (IsZFAxiom.separation relationMember)) Fin.elim0 square
  have edge (a b : M) (ha : E a target) (hb : E b target) :
      EdgeSpec E relation a b ↔ SubsetLex E a b := by
    constructor
    · rintro ⟨p, hp, pair⟩
      obtain ⟨a', b', another, lex⟩ := (realize_relationMember E p).mp ((hRel p).mp hp).2
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E another pair
      exact lex
    · intro lex
      obtain ⟨p, pair⟩ := orderedPair_exists E model a b
      have inSquare := ((realize_cartesian E ![square, target, target] 0 1 2).mp hSquare p).mpr
        ⟨a, b, ha, hb, pair⟩
      exact ⟨p, (hRel p).mpr ⟨inSquare, (realize_relationMember E p).mpr ⟨a, b, pair, lex⟩⟩, pair⟩
  refine ⟨relation, ⟨?_, ?_, ?_⟩, edge⟩
  · intro a ha
    exact fun h => subsetLex_irrefl E a ((edge a a ha ha).mp h)
  · intro a b c ha hb hc ab bc
    exact (edge a c ha hc).mpr (subsetLex_trans E model ord ((power a).mp ha) ((power b).mp hb)
      ((power c).mp hc) ((edge a b ha hb).mp ab) ((edge b c hb hc).mp bc))
  · intro a b ha hb
    by_cases equal : a = b
    · exact .inl equal
    · obtain ⟨i, _, diff, prior⟩ := least_disagreement E model ord ((power a).mp ha) ((power b).mp hb) equal
      rcases diff with first | second
      · exact .inr (.inr ((edge b a hb ha).mpr ⟨i, first.1, first.2, fun j hj => (prior j hj).symm⟩))
      · exact .inr (.inl ((edge a b ha hb).mpr ⟨i, second.1, second.2, prior⟩))

def inducedMember : Formula 2 :=
  .ex (.ex (.ex (.ex ((orderedPair 1 2 3).conj
    ((edge 0 2 4).conj ((edge 0 3 5).conj (subsetLex 4 5)))))))

private theorem realize_inducedMember (graph p : M) :
    Realize E (Fin.snoc ![graph] p) inducedMember ↔
      ∃ a b u v, OrderedPairSpec E p a b ∧ EdgeSpec E graph a u ∧ EdgeSpec E graph b v ∧ SubsetLex E u v := by
  simp only [inducedMember, Realize, realize_orderedPair, realize_edge, realize_subsetLex]
  rfl

/-- An internal injection into an ordinal powerset induces an internal linear
order on its domain. -/
theorem exists_order_of_subsetEmbedding (model : Models E ZF) {domain kappa target graph : M}
    (ord : Realize E ![kappa] (ordinal 0)) (power : PowerSetSpec E kappa target)
    (embedding : Realize E ![graph, domain, target] (injection 0 1 2)) :
    ∃ relation, LinearOn E relation domain := by
  obtain ⟨base, linear, baseEdge⟩ := exists_subsetLexOrder E model ord power
  have inj := (realize_injection E ![graph, domain, target] 0 1 2).mp embedding
  have maps := (realize_mapsTo E ![graph, domain, target] 0 1 2).mp inj.1
  have values := ((realize_functionOn E ![graph, domain] 0 1).mp maps.1).2
  obtain ⟨square, hSquare⟩ := exists_cartesian E model domain domain
  obtain ⟨relation, hRel⟩ := (realize_separation E inducedMember).mp
    (model _ (IsZFAxiom.separation inducedMember)) ![graph] square
  have edge (a b : M) (ha : E a domain) (hb : E b domain) :
      EdgeSpec E relation a b ↔
        ∃ u v, EdgeSpec E graph a u ∧ EdgeSpec E graph b v ∧ EdgeSpec E base u v := by
    constructor
    · rintro ⟨p, hp, pair⟩
      obtain ⟨a', b', u, v, pair', au, bv, lex⟩ :=
        (realize_inducedMember E graph p).mp ((hRel p).mp hp).2
      obtain ⟨eqA, eqB⟩ := orderedPair_injective E pair' pair
      subst a'
      subst b'
      exact ⟨u, v, au, bv, (baseEdge u v (maps.2 a u ha au) (maps.2 b v hb bv)).mpr lex⟩
    · rintro ⟨u, v, au, bv, less⟩
      obtain ⟨p, pair⟩ := orderedPair_exists E model a b
      have hp := ((realize_cartesian E ![square, domain, domain] 0 1 2).mp hSquare p).mpr
        ⟨a, b, ha, hb, pair⟩
      have lex := (baseEdge u v (maps.2 a u ha au) (maps.2 b v hb bv)).mp less
      exact ⟨p, (hRel p).mpr ⟨hp, (realize_inducedMember E graph p).mpr
        ⟨a, b, u, v, pair, au, bv, lex⟩⟩, pair⟩
  refine ⟨relation, ?_, ?_, ?_⟩
  · intro a ha h
    obtain ⟨u, v, au, av, less⟩ := (edge a a ha ha).mp h
    obtain ⟨_, _, only⟩ := values a ha
    have eq := (only u au).trans (only v av).symm
    exact linear.1 u (maps.2 a u ha au) (eq.symm ▸ less)
  · intro a b c ha hb hc hab hbc
    obtain ⟨u, v, au, bv, uv⟩ := (edge a b ha hb).mp hab
    obtain ⟨v', w, bv', cw, vw⟩ := (edge b c hb hc).mp hbc
    obtain ⟨_, _, only⟩ := values b hb
    have eq := (only v bv).trans (only v' bv').symm
    subst v'
    exact (edge a c ha hc).mpr ⟨u, w, au, cw,
      linear.2.1 u v w (maps.2 a u ha au) (maps.2 b v hb bv) (maps.2 c w hc cw) uv vw⟩
  · intro a b ha hb
    obtain ⟨u, au, _⟩ := values a ha
    obtain ⟨v, bv, _⟩ := values b hb
    rcases linear.2.2 u v (maps.2 a u ha au) (maps.2 b v hb bv) with same | less | greater
    · exact .inl (inj.2 a b u ha hb au (same.symm ▸ bv))
    · exact .inr (.inl ((edge a b ha hb).mpr ⟨u, v, au, bv, less⟩))
    · exact .inr (.inr ((edge b a hb ha).mpr ⟨v, u, bv, au, greater⟩))

end OAI.PartitionConsistency.InternalSubsetLexOrder

end

/- InternalLexicographicOrder · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Lexicographic order of two internal ordinals

The lexicographic comparison is first-order definable on the internal
Cartesian product. Every internally nonempty subset has a minimum, obtained
by separate minimization of its first and second coordinates.
-/

namespace OAI.PartitionConsistency.InternalLexicographicOrder

open Formula SetLanguage InternalGraphs InternalSlices InternalOrdinalBounds

variable {M : Type*} (E : M → M → Prop)

def Lex (p q : M) : Prop :=
  ∃ a b c d, OrderedPairSpec E p a b ∧ OrderedPairSpec E q c d ∧
    (E a c ∨ (a = c ∧ E b d))

def lex {n : ℕ} (p q : Fin n) : Formula n :=
  rename ![p, q] (.ex (.ex (.ex (.ex ((orderedPair 0 2 3).conj ((orderedPair 1 4 5).conj
    ((Formula.mem 2 4).disj ((Formula.equal 2 4).conj (Formula.mem 3 5)))))))) : Formula 2)

theorem realize_lex {n : ℕ} (v : Fin n → M) (p q : Fin n) :
    Realize E v (lex p q) ↔ Lex E (v p) (v q) := by
  simp [lex, Lex, Realize, realize_orderedPair, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def Appears (s a b : M) : Prop := ∃ p, E p s ∧ OrderedPairSpec E p a b

def appears {n : ℕ} (s a b : Fin n) : Formula n :=
  rename ![s, a, b] (.ex ((Formula.mem 3 0).conj (orderedPair 3 1 2)) : Formula 3)

theorem realize_appears {n : ℕ} (v : Fin n → M) (s a b : Fin n) :
    Realize E v (appears s a b) ↔ Appears E (v s) (v a) (v b) := by
  simp [appears, Appears, Realize, realize_orderedPair, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

/-- Every nonempty internal subset of the product has a lexicographic minimum. -/
theorem exists_lexMinimum (model : Models E ZF) {a b c s : M}
    (hA : Realize E ![a] (ordinal 0)) (hB : Realize E ![b] (ordinal 0))
    (hC : Realize E ![c, a, b] (cartesian 0 1 2))
    (hSub : ∀ w, E w s → E w c) (inhabited : ∃ w, E w s) :
    ∃ m, E m s ∧ ∀ w, E w s → ¬ Lex E w m := by
  let first : Formula 2 := .ex (appears 0 1 2)
  have firstMeaning (x : M) : Realize E (Fin.snoc ![s] x) first ↔ ∃ y, Appears E s x y := by
    simp [first, Realize, realize_appears]
  obtain ⟨project, hProject⟩ := (SetLanguage.realize_separation E first).mp
    (model _ (IsZFAxiom.separation first)) ![s] a
  have pr (x : M) : E x project ↔ E x a ∧ ∃ y, Appears E s x y :=
    (hProject x).trans (and_congr_right fun _ => firstMeaning x)
  have cart := (realize_cartesian E ![c, a, b] 0 1 2).mp hC
  have coords {p x y : M} (hp : E p s) (pair : OrderedPairSpec E p x y) : E x a ∧ E y b := by
    obtain ⟨u, v, hU, hV, pair'⟩ := (cart p).mp (hSub p hp)
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair' pair
    exact ⟨hU, hV⟩
  obtain ⟨w, hw⟩ := inhabited
  obtain ⟨x, y, hx, _, hPair⟩ := (cart w).mp (hSub w hw)
  obtain ⟨i, hi, minI⟩ := (realize_membershipWellFounded E ![a] 0).mp hA.2.2 project
    (fun u hu => ((pr u).mp hu).1) ⟨x, (pr x).mpr ⟨hx, y, w, hw, hPair⟩⟩
  let second : Formula 3 := appears 0 1 2
  obtain ⟨fiber, hFiber⟩ := (SetLanguage.realize_separation E second).mp
    (model _ (IsZFAxiom.separation second)) ![s, i] b
  have fb (j : M) : E j fiber ↔ E j b ∧ Appears E s i j :=
    (hFiber j).trans (and_congr_right fun _ => realize_appears E (Fin.snoc ![s, i] j) 0 1 2)
  obtain ⟨j, w', hw', p'⟩ := ((pr i).mp hi).2
  obtain ⟨k, hk, minK⟩ := (realize_membershipWellFounded E ![b] 0).mp hB.2.2 fiber
    (fun v hv => ((fb v).mp hv).1) ⟨j, (fb j).mpr ⟨(coords hw' p').2, w', hw', p'⟩⟩
  obtain ⟨m, hm, pair⟩ := ((fb k).mp hk).2
  refine ⟨m, hm, ?_⟩
  intro p hp before
  obtain ⟨u, v, i', k', pairP, pairM, order⟩ := before
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairM pair
  rcases order with lt | ⟨eq, lt⟩
  · exact minI u ((pr u).mpr ⟨(coords hp pairP).1, v, p, hp, pairP⟩) lt
  · subst u
    exact minK v ((fb v).mpr ⟨(coords hp pairP).2, p, hp, pairP⟩) lt

/-- The definable lexicographic comparison is a strict linear order on the
Cartesian product of two internal ordinals. -/
theorem lex_linear (model : Models E ZF) {a b c : M}
    (hA : Realize E ![a] (ordinal 0)) (hB : Realize E ![b] (ordinal 0))
    (hC : Realize E ![c, a, b] (cartesian 0 1 2)) :
    (∀ p, E p c → ¬ Lex E p p) ∧
    (∀ p q r, E p c → E q c → E r c → Lex E p q → Lex E q r → Lex E p r) ∧
    (∀ p q, E p c → E q c → p = q ∨ Lex E p q ∨ Lex E q p) := by
  have lA := (realize_membershipLinear E ![a] 0).mp hA.2.1
  have lB := (realize_membershipLinear E ![b] 0).mp hB.2.1
  have cart := (realize_cartesian E ![c, a, b] 0 1 2).mp hC
  have coords {p x y : M} (hp : E p c) (pair : OrderedPairSpec E p x y) : E x a ∧ E y b := by
    obtain ⟨u, v, hu, hv, pair'⟩ := (cart p).mp hp
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair' pair
    exact ⟨hu, hv⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp before
    obtain ⟨x, y, x', y', pair, pair', lt⟩ := before
    obtain ⟨eqX, eqY⟩ := orderedPair_injective E pair' pair
    subst x'
    subst y'
    obtain ⟨hx, hy⟩ := coords hp pair
    exact lt.elim (lA.1 x hx) (fun h => lB.1 y hy h.2)
  · intro p q r hp hq hr lpq lqr
    obtain ⟨x, y, u, v, pairP, pairQ, first⟩ := lpq
    obtain ⟨u', v', z, w, pairQ', pairR, second⟩ := lqr
    obtain ⟨eqU, eqV⟩ := orderedPair_injective E pairQ' pairQ
    subst u'
    subst v'
    obtain ⟨hx, hy⟩ := coords hp pairP
    obtain ⟨hu, hv⟩ := coords hq pairQ
    obtain ⟨hz, hw⟩ := coords hr pairR
    refine ⟨x, y, z, w, pairP, pairR, ?_⟩
    rcases first with hxu | ⟨exu, hyv⟩
    · rcases second with huz | ⟨euz, _⟩
      · exact .inl (lA.2.1 x u z hx hu hz hxu huz)
      · exact .inl (euz ▸ hxu)
    · rcases second with huz | ⟨euz, hvw⟩
      · exact .inl (exu.symm ▸ huz)
      · exact .inr ⟨exu.trans euz, lB.2.1 y v w hy hv hw hyv hvw⟩
  · intro p q hp hq
    obtain ⟨x, y, hx, hy, pairP⟩ := (cart p).mp hp
    obtain ⟨u, v, hu, hv, pairQ⟩ := (cart q).mp hq
    rcases lA.2.2 x u hx hu with eq | lt | gt
    · rcases lB.2.2 y v hy hv with eq' | lt | gt
      · subst u
        subst v
        exact .inl (orderedPair_unique E model pairP pairQ)
      · exact .inr (.inl ⟨x, y, u, v, pairP, pairQ, .inr ⟨eq, lt⟩⟩)
      · exact .inr (.inr ⟨u, v, x, y, pairQ, pairP, .inr ⟨eq.symm, gt⟩⟩)
    · exact .inr (.inl ⟨x, y, u, v, pairP, pairQ, .inl lt⟩)
    · exact .inr (.inr ⟨u, v, x, y, pairQ, pairP, .inl gt⟩)

/-- An internal well-order supports induction for each first-order formula
with parameters. Separation produces the set of counterexamples. -/
theorem internal_wellOrder_induction {n : ℕ} (model : Models E ZF) {domain : M}
    {before : M → M → Prop}
    (minimum : ∀ s, (∀ x, E x s → E x domain) → (∃ x, E x s) →
      ∃ m, E m s ∧ ∀ w, E w s → ¬ before w m)
    (p : Formula (n + 1)) (v : Fin n → M)
    (step : ∀ x, E x domain →
      (∀ y, E y domain → before y x → Realize E (Fin.snoc v y) p) → Realize E (Fin.snoc v x) p) :
    ∀ x, E x domain → Realize E (Fin.snoc v x) p := by
  classical
  obtain ⟨counterexamples, spec⟩ := (SetLanguage.realize_separation E p.neg).mp
    (model _ (IsZFAxiom.separation p.neg)) v domain
  have mem (x : M) : E x counterexamples ↔ E x domain ∧ ¬ Realize E (Fin.snoc v x) p := spec x
  intro x hx
  by_contra notP
  obtain ⟨m, hM, hLeast⟩ := minimum counterexamples (fun y hy => ((mem y).mp hy).1)
    ⟨x, (mem x).mpr ⟨hx, notP⟩⟩
  have mCounter := (mem m).mp hM
  apply mCounter.2 (step m mCounter.1 ?_)
  intro y hy hBefore
  by_contra hyP
  exact hLeast y ((mem y).mpr ⟨hy, hyP⟩) hBefore

end OAI.PartitionConsistency.InternalLexicographicOrder

end

/- InternalWellOrderRecursion · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Recursion on an internally well-ordered domain

The recursive value at an element is the set of values at its predecessors.
The induction principles below use Separation to form an internal set of
counterexamples. They require no externally well-founded relation.
-/

namespace OAI.PartitionConsistency.InternalWellOrderRecursion

open Formula SetLanguage InternalGraphs InternalGraphOperations InternalLexicographicOrder InternalFiniteSets

variable {M : Type*} (E : M → M → Prop)

/-- The recursive equation for a graph on one internal domain. -/
def RecOn (before : M → M → Prop) (f domain : M) : Prop :=
  Realize E ![f, domain] (functionOn 0 1) ∧
    ∀ x y, E x domain → EdgeSpec E f x y → ∀ z,
      E z y ↔ ∃ w, E w domain ∧ before w x ∧ EdgeSpec E f w z

/-- An internal initial segment of the ambient domain. -/
def Downward (before : M → M → Prop) (domain s : M) : Prop :=
  (∀ x, E x s → E x domain) ∧
    ∀ x w, E x s → E w domain → before w x → E w s

/-- Encode the recursive equation in the original first-order language. -/
def recursionOn {n m : ℕ} (r : Formula (n + 2)) (params : Fin n → Fin m)
    (f d : Fin m) : Formula m :=
  let x : Fin (m + 4) := (Fin.last m).castSucc.castSucc.castSucc
  let z : Fin (m + 4) := (Fin.last (m + 2)).castSucc
  let w : Fin (m + 4) := Fin.last (m + 3)
  let predecessor : Formula (m + 4) := relation r
    (fun i => (params i).castSucc.castSucc.castSucc.castSucc) w x
  let values : Formula (m + 3) := (Formula.mem (Fin.last (m + 2)) (Fin.last (m + 1)).castSucc).iff
    (.ex ((Formula.mem w d.castSucc.castSucc.castSucc.castSucc).conj
      (predecessor.conj (edge f.castSucc.castSucc.castSucc.castSucc w z))))
  (functionOn f d).conj (.all (.all
    (((Formula.mem (Fin.last m).castSucc d.castSucc.castSucc).conj
      (edge f.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m + 1)))).imp (.all values))))

theorem realize_recursionOn {n m : ℕ} (r : Formula (n + 2)) (params : Fin n → Fin m)
    (v : Fin m → M) (f d : Fin m) : Realize E v (recursionOn r params f d) ↔
      RecOn E (fun x y => Realize E (Fin.snoc (Fin.snoc (v ∘ params) x) y) r) (v f) (v d) := by
  have env (x y z w : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v x) y) z) w ∘
      (fun i => (params i).castSucc.castSucc.castSucc.castSucc) = v ∘ params := by
    funext i
    simp only [Function.comp_apply, Fin.snoc_castSucc]
  simp only [recursionOn, RecOn, Realize, realize_edge, realize_relation, env,
    Fin.snoc_last, Fin.snoc_castSucc, and_imp]
  refine and_congr ((realize_functionOn E v f d).trans
    (realize_functionOn E ![v f, v d] 0 1).symm) ?_
  exact forall_congr' (fun _ => forall_congr' (fun _ =>
    imp_congr_right (fun _ => imp_congr_right (fun _ => forall_congr' (fun _ => iff_def.symm)))))

/-- Encode the value of an agreement test at one argument. -/
def agreementAt : Formula 5 := .all (.all
  ((((Formula.mem 4 0).conj (Formula.mem 4 1)).conj
    ((edge 2 4 5).conj (edge 3 4 6))).imp (Formula.equal 5 6)))

private theorem realize_agreementAt (s t f g x : M) :
    Realize E (Fin.snoc ![s, t, f, g] x) agreementAt ↔
    ∀ y z, E x s → E x t → EdgeSpec E f x y → EdgeSpec E g x z → y = z := by
  simp [agreementAt, Realize, realize_edge, and_imp]

/-- Two internal recursive graphs on downward closed domains have the same
value at every shared argument. -/
theorem recOn_agrees (model : Models E ZF) {domain s t f g : M} {before : M → M → Prop}
    (minimum : ∀ a, (∀ x, E x a → E x domain) → (∃ x, E x a) →
      ∃ m, E m a ∧ ∀ w, E w a → ¬ before w m)
    (hs : Downward E before domain s) (ht : Downward E before domain t)
    (hf : RecOn E before f s) (hg : RecOn E before g t) :
    ∀ x y z, E x s → E x t → EdgeSpec E f x y → EdgeSpec E g x z → y = z := by
  have valuesF := ((realize_functionOn E ![f, s] 0 1).mp hf.1).2
  have valuesG := ((realize_functionOn E ![g, t] 0 1).mp hg.1).2
  have all := internal_wellOrder_induction E model minimum agreementAt ![s, t, f, g] (by
    intro x _ ih
    apply (realize_agreementAt E s t f g x).mpr
    intro y z hxS hxT hY hZ
    have agrees (w a b : M) (hwS : E w s) (hwT : E w t) (hBefore : before w x)
        (hF : EdgeSpec E f w a) (hG : EdgeSpec E g w b) : a = b :=
      (realize_agreementAt E s t f g w).mp (ih w (hs.1 w hwS) hBefore) a b hwS hwT hF hG
    refine model_extensionality E model fun a => ⟨?_, ?_⟩
    · intro ha
      obtain ⟨w, hwS, hBefore, hF⟩ := (hf.2 x y hxS hY a).mp ha
      have hwT := ht.2 x w hxT (hs.1 w hwS) hBefore
      obtain ⟨b, hG, _⟩ := valuesG w hwT
      have eq := agrees w a b hwS hwT hBefore hF hG
      exact (hg.2 x z hxT hZ a).mpr ⟨w, hwT, hBefore, eq.symm ▸ hG⟩
    · intro ha
      obtain ⟨w, hwT, hBefore, hG⟩ := (hg.2 x z hxT hZ a).mp ha
      have hwS := hs.2 x w hxS (ht.1 w hwT) hBefore
      obtain ⟨b, hF, _⟩ := valuesF w hwS
      have eq := agrees w b a hwS hwT hBefore hF hG
      exact (hf.2 x y hxS hY a).mpr ⟨w, hwS, hBefore, eq ▸ hF⟩)
  intro x y z hxS hxT hY hZ
  exact (realize_agreementAt E s t f g x).mp (all x (hs.1 x hxS)) y z hxS hxT hY hZ

/-- The initial segment through `x`, including `x` itself. -/
def Through (before : M → M → Prop) (domain x s : M) : Prop :=
  ∀ z, E z s ↔ E z domain ∧ (before z x ∨ z = x)

def throughSegment {n m : ℕ} (r : Formula (n + 2)) (params : Fin n → Fin m)
    (domain x s : Fin m) : Formula m :=
  let z : Fin (m + 1) := Fin.last m
  .all ((Formula.mem z s.castSucc).iff ((Formula.mem z domain.castSucc).conj
    ((relation r (fun i => (params i).castSucc) z x.castSucc).disj (Formula.equal z x.castSucc))))

private theorem realize_throughSegment {n m : ℕ} (r : Formula (n + 2)) (params : Fin n → Fin m)
    (v : Fin m → M) (domain x s : Fin m) : Realize E v (throughSegment r params domain x s) ↔
      Through E (fun x y => Realize E (Fin.snoc (Fin.snoc (v ∘ params) x) y) r)
        (v domain) (v x) (v s) := by
  have env (z : M) : Fin.snoc v z ∘ (fun i => (params i).castSucc) = v ∘ params := by
    funext i
    simp only [Function.comp_apply, Fin.snoc_castSucc]
  simp only [throughSegment, Through, Realize, realize_relation, env, Fin.snoc_last, Fin.snoc_castSucc]
  exact forall_congr' fun _ => iff_def.symm

/-- A local solution through `x` assigns `y` to `x`. -/
def LocalValue (before : M → M → Prop) (domain x y : M) : Prop :=
  ∃ s f, Through E before domain x s ∧ RecOn E before f s ∧ EdgeSpec E f x y

def localValue {n : ℕ} (r : Formula (n + 2)) : Formula (n + 3) :=
  let params (i : Fin n) : Fin (n + 5) := i.castSucc.castSucc.castSucc.castSucc.castSucc
  let domain : Fin (n + 5) := (Fin.last n).castSucc.castSucc.castSucc.castSucc
  let x : Fin (n + 5) := (Fin.last (n + 1)).castSucc.castSucc.castSucc
  let y : Fin (n + 5) := (Fin.last (n + 2)).castSucc.castSucc
  let s : Fin (n + 5) := (Fin.last (n + 3)).castSucc
  let f : Fin (n + 5) := Fin.last (n + 4)
  .ex (.ex ((throughSegment r params domain x s).conj ((recursionOn r params f s).conj (edge f x y))))

private theorem realize_localValue {n : ℕ} (r : Formula (n + 2)) (v : Fin n → M)
    {before : M → M → Prop} (meaning : ∀ x y, Realize E (Fin.snoc (Fin.snoc v x) y) r ↔ before x y)
    (domain x y : M) : Realize E (Fin.snoc (Fin.snoc (Fin.snoc v domain) x) y) (localValue r) ↔
      LocalValue E before domain x y := by
  have env (s f : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v domain) x) y) s) f ∘
      (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc.castSucc) = v := by
    funext i
    simp only [Function.comp_apply, Fin.snoc_castSucc]
  have orderEq : (fun a b => Realize E (Fin.snoc (Fin.snoc v a) b) r) = before := by
    funext a b
    exact propext (meaning a b)
  simp only [localValue, LocalValue, Realize, realize_throughSegment, realize_recursionOn,
    realize_edge, env, orderEq, Fin.snoc_last, Fin.snoc_castSucc]

private theorem exists_predecessorSegments {n : ℕ} (model : Models E ZF)
    (r : Formula (n + 2)) (v : Fin n → M) {before : M → M → Prop}
    (meaning : ∀ x y, Realize E (Fin.snoc (Fin.snoc v x) y) r ↔ before x y) (domain top : M) :
    ∃ d s, (∀ z, E z d ↔ E z domain ∧ before z top) ∧ Through E before domain top s := by
  let φ : Formula (n + 2) := relation r (fun i => i.castSucc.castSucc)
    (Fin.last (n + 1)) (Fin.last n).castSucc
  let ψ : Formula (n + 2) := φ.disj (Formula.equal (Fin.last (n + 1)) (Fin.last n).castSucc)
  have below (z : M) : Realize E (Fin.snoc (Fin.snoc v top) z) φ ↔ before z top := by
    have env : Fin.snoc (Fin.snoc v top) z ∘ (fun i : Fin n => i.castSucc.castSucc) = v := by
      funext i
      simp only [Function.comp_apply, Fin.snoc_castSucc]
    simp only [φ, realize_relation, env, Fin.snoc_last, Fin.snoc_castSucc, meaning]
  obtain ⟨d, hd⟩ := (realize_separation E φ).mp (model _ (IsZFAxiom.separation φ)) (Fin.snoc v top) domain
  obtain ⟨s, hs⟩ := (realize_separation E ψ).mp (model _ (IsZFAxiom.separation ψ)) (Fin.snoc v top) domain
  exact ⟨d, s, fun z => (hd z).trans (and_congr_right fun _ => below z), fun z =>
    (hs z).trans (and_congr_right fun _ => by
      simp only [ψ, Realize, below, Fin.snoc_last, Fin.snoc_castSucc])⟩

private theorem through_downward {before : M → M → Prop} {domain x s : M}
    (hx : E x domain)
    (trans : ∀ a b c, E a domain → E b domain → E c domain → before a b → before b c → before a c)
    (segment : Through E before domain x s) : Downward E before domain s := by
  refine ⟨fun y hy => ((segment y).mp hy).1, ?_⟩
  intro y w hy hw beforeWY
  obtain ⟨hyDomain, below | same⟩ := (segment y).mp hy
  · exact (segment w).mpr ⟨hw, .inl (trans w y x hw hyDomain hx beforeWY below)⟩
  · exact (segment w).mpr ⟨hw, .inl (same ▸ beforeWY)⟩

private theorem agrees_localValue (model : Models E ZF) {domain s f x y z : M} {before : M → M → Prop}
    (minimum : ∀ a, (∀ x, E x a → E x domain) → (∃ x, E x a) →
      ∃ m, E m a ∧ ∀ w, E w a → ¬ before w m)
    (trans : ∀ a b c, E a domain → E b domain → E c domain → before a b → before b c → before a c)
    (hs : Downward E before domain s) (hf : RecOn E before f s)
    (hx : E x s) (hy : EdgeSpec E f x y) (hz : LocalValue E before domain x z) : y = z := by
  obtain ⟨t, g, ht, hg, hZ⟩ := hz
  have hxDomain := hs.1 x hx
  exact recOn_agrees E model minimum hs (through_downward E hxDomain trans ht) hf hg x y z hx
    ((ht x).mpr ⟨hxDomain, .inr rfl⟩) hy hZ

/-- Collect compatible local values over a downward closed set by Replacement. -/
private theorem assemble_recursive (model : Models E ZF) {n : ℕ} (r : Formula (n + 2)) (v : Fin n → M)
    {before : M → M → Prop} {domain s : M}
    (meaning : ∀ x y, Realize E (Fin.snoc (Fin.snoc v x) y) r ↔ before x y)
    (minimum : ∀ a, (∀ x, E x a → E x domain) → (∃ x, E x a) →
      ∃ m, E m a ∧ ∀ w, E w a → ¬ before w m)
    (trans : ∀ a b c, E a domain → E b domain → E c domain → before a b → before b c → before a c)
    (hs : Downward E before domain s)
    (has : ∀ x, E x s → ∃ y, LocalValue E before domain x y) : ∃ f, RecOn E before f s := by
  have spec (x y : M) := realize_localValue E r v meaning domain x y
  have total (x : M) (hx : E x s) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc (Fin.snoc v domain) x) y) (localValue r) := by
    obtain ⟨y, hy⟩ := has x hx
    refine ⟨y, (spec x y).mpr hy, fun z hz => ?_⟩
    obtain ⟨d, g, hd, hg, hY⟩ := hy
    have hxD := hs.1 x hx
    have hxd := (hd x).mpr ⟨hxD, .inr rfl⟩
    exact (agrees_localValue E model minimum trans (through_downward E hxD trans hd) hg hxd hY
      ((spec x z).mp hz)).symm
  obtain ⟨f, hf, hEdges⟩ := exists_functionGraph E model (localValue r) (Fin.snoc v domain) s total
  have edges (x y : M) : EdgeSpec E f x y ↔ E x s ∧ LocalValue E before domain x y :=
    (realize_edge E ![f, x, y] 0 1 2).symm.trans ((hEdges x y).trans (and_congr_right fun _ => spec x y))
  refine ⟨f, hf, ?_⟩
  intro x y hx hY z
  obtain ⟨d, g, hd, hg, hGY⟩ := ((edges x y).mp hY).2
  have hxD := hs.1 x hx
  have hxd := (hd x).mpr ⟨hxD, .inr rfl⟩
  have downD := through_downward E hxD trans hd
  have valuesF := ((realize_functionOn E ![f, s] 0 1).mp hf).2
  have valuesG := ((realize_functionOn E ![g, d] 0 1).mp hg.1).2
  constructor
  · intro hz
    obtain ⟨w, hwd, hBefore, hG⟩ := (hg.2 x y hxd hGY z).mp hz
    have hws := hs.2 x w hx (downD.1 w hwd) hBefore
    obtain ⟨b, hF, _⟩ := valuesF w hws
    have same := agrees_localValue E model minimum trans downD hg hwd hG ((edges w b).mp hF).2
    exact ⟨w, hws, hBefore, same.symm ▸ hF⟩
  · rintro ⟨w, hws, hBefore, hF⟩
    have hwd := downD.2 x w hxd (hs.1 w hws) hBefore
    obtain ⟨b, hG, _⟩ := valuesG w hwd
    have same := agrees_localValue E model minimum trans downD hg hwd hG ((edges w z).mp hF).2
    exact (hg.2 x y hxd hGY z).mpr ⟨w, hwd, hBefore, same ▸ hG⟩

/-- Adjoin the set of all predecessor values as the value at the next point. -/
private theorem extend_recursive (model : Models E ZF) {domain x d s g : M} {before : M → M → Prop}
    (hx : E x domain)
    (irrefl : ∀ a, E a domain → ¬ before a a)
    (trans : ∀ a b c, E a domain → E b domain → E c domain → before a b → before b c → before a c)
    (hd : ∀ z, E z d ↔ E z domain ∧ before z x)
    (hs : Through E before domain x s) (hg : RecOn E before g d) :
    ∃ y, LocalValue E before domain x y := by
  have noTop : ¬ E x d := fun h => irrefl x hx ((hd x).mp h).2
  have addDomain (w : M) : E w s ↔ E w d ∨ w = x := by
    constructor
    · intro hw
      obtain ⟨hwD, earlier | equal⟩ := (hs w).mp hw
      · exact .inl ((hd w).mpr ⟨hwD, earlier⟩)
      · exact .inr equal
    · rintro (hw | same)
      · obtain ⟨hwD, earlier⟩ := (hd w).mp hw
        exact (hs w).mpr ⟨hwD, .inl earlier⟩
      · subst w
        exact (hs x).mpr ⟨hx, .inr rfl⟩
  obtain ⟨y, range⟩ := exists_image E model hg.1 (fun _ h => h)
  obtain ⟨f, hf, addEdges⟩ := exists_extendedGraph E model hg.1 noTop addDomain (b := y)
  have old (w b : M) (hw : E w d) : EdgeSpec E f w b ↔ EdgeSpec E g w b := by
    constructor
    · intro hwB
      rcases (addEdges w b).mp hwB with ⟨equal, _⟩ | ⟨_, edge⟩
      · exact (noTop (equal ▸ hw)).elim
      · exact edge
    · exact fun edge => (addEdges w b).mpr (.inr ⟨hw, edge⟩)
  refine ⟨y, s, f, hs, ⟨hf, ?_⟩, (addEdges x y).mpr (.inl ⟨rfl, rfl⟩)⟩
  intro t b ht htB z
  rcases (addDomain t).mp ht with htOld | same
  · have htD := (hd t).mp htOld
    have htG := (old t b htOld).mp htB
    refine ((hg.2 t b htOld htG z)).trans ⟨?_, ?_⟩
    · rintro ⟨w, hw, hBefore, edge⟩
      exact ⟨w, (addDomain w).mpr (.inl hw), hBefore, (old w z hw).mpr edge⟩
    · rintro ⟨w, hw, hBefore, edge⟩
      have hwD := ((hs w).mp hw).1
      have hwd := (hd w).mpr ⟨hwD, trans w t x hwD htD.1 hx hBefore htD.2⟩
      exact ⟨w, hwd, hBefore, (old w z hwd).mp edge⟩
  · subst t
    have eq : b = y := ((addEdges x b).mp htB).elim And.right (fun h => (noTop h.1).elim)
    subst b
    refine (range z).trans ⟨?_, ?_⟩
    · rintro ⟨w, hw, hEdge⟩
      exact ⟨w, (addDomain w).mpr (.inl hw), ((hd w).mp hw).2, (old w z hw).mpr hEdge⟩
    · rintro ⟨w, hw, earlier, hEdge⟩
      have hwd := (hd w).mpr ⟨((hs w).mp hw).1, earlier⟩
      exact ⟨w, hwd, (old w z hwd).mp hEdge⟩

/-- Internal well-founded recursion, using Separation for induction and
Replacement for the predecessor graphs and for the final graph. -/
theorem exists_recursiveGraph {n : ℕ} (model : Models E ZF) {domain : M}
    {before : M → M → Prop} (r : Formula (n + 2)) (v : Fin n → M)
    (meaning : ∀ x y, Realize E (Fin.snoc (Fin.snoc v x) y) r ↔ before x y)
    (irrefl : ∀ a, E a domain → ¬ before a a)
    (trans : ∀ a b c, E a domain → E b domain → E c domain → before a b → before b c → before a c)
    (minimum : ∀ a, (∀ x, E x a → E x domain) → (∃ x, E x a) →
      ∃ m, E m a ∧ ∀ w, E w a → ¬ before w m) :
    ∃ f, Realize E ![f, domain] (functionOn 0 1) ∧
      ∀ x y, E x domain → EdgeSpec E f x y → ∀ z,
        E z y ↔ ∃ w, E w domain ∧ before w x ∧ EdgeSpec E f w z := by
  let good : Formula (n + 2) := .ex (localValue r)
  have spec (x : M) : Realize E (Fin.snoc (Fin.snoc v domain) x) good ↔
      ∃ y, LocalValue E before domain x y :=
    exists_congr fun y => realize_localValue E r v meaning domain x y
  have all := internal_wellOrder_induction E model minimum good (Fin.snoc v domain) (by
    intro x hx ih
    obtain ⟨d, s, hd, hs⟩ := exists_predecessorSegments E model r v meaning domain x
    have downward : Downward E before domain d := by
      refine ⟨fun w hw => ((hd w).mp hw).1, ?_⟩
      intro y w hy hw hBefore
      obtain ⟨hyD, hyx⟩ := (hd y).mp hy
      exact (hd w).mpr ⟨hw, trans w y x hw hyD hx hBefore hyx⟩
    obtain ⟨g, hg⟩ := assemble_recursive E model r v meaning minimum trans downward (fun w hw => by
      obtain ⟨hwD, hwx⟩ := (hd w).mp hw
      exact (spec w).mp (ih w hwD hwx))
    exact (spec x).mpr (extend_recursive E model hx irrefl trans hd hs hg))
  exact assemble_recursive E model r v meaning minimum trans ⟨fun _ h => h, fun _ _ _ h _ => h⟩
    (fun x hx => (spec x).mp (all x hx))

end OAI.PartitionConsistency.InternalWellOrderRecursion

end

/- InternalOrdinalRecursion · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Definable recursion on internal ordinals

The successor and limit stages are handled uniformly by applying a definable
step to the graph of preceding values. All objects are internal to the model,
which may be externally ill-founded. This infrastructure supports the
enumeration in Section 4 of Frederico Cançado's fixed-field bases preprint.
-/

namespace OAI.PartitionConsistency.InternalOrdinalRecursion

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalOrdinalBounds InternalOrdinalOrder InternalFiniteSets InternalWordOperations
open InternalLexicographicOrder InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

/-- An internal graph restricted to a given domain. -/
def History (graph domain history : M) : Prop :=
  Realize E ![history, domain] (functionOn 0 1) ∧
    ∀ x y, EdgeSpec E history x y ↔ E x domain ∧ EdgeSpec E graph x y

def historyOf {n : ℕ} (graph domain history : Fin n) : Formula n :=
  rename ![graph, domain, history] ((functionOn 2 1).conj
    (.all (.all ((edge 2 3 4).iff ((Formula.mem 3 1).conj (edge 0 3 4))))) : Formula 3)

theorem realize_historyOf {n : ℕ} (env : Fin n → M) (graph domain history : Fin n) :
    Realize E env (historyOf graph domain history) ↔ History E (env graph) (env domain) (env history) := by
  simp only [historyOf, History, realize_rename, Realize, realize_edge]
  refine and_congr ((realize_functionOn E (env ∘ ![graph, domain, history]) 2 1).trans
    (realize_functionOn E ![env history, env domain] 0 1).symm) ?_
  exact forall_congr' fun _ => forall_congr' fun _ => iff_def.symm

theorem history_unique (model : Models E ZF) {graph domain h k : M}
    (first : History E graph domain h) (second : History E graph domain k) : h = k :=
  functionGraph_ext E model first.1 second.1 fun x y => (first.2 x y).trans (second.2 x y).symm

theorem exists_history (model : Models E ZF) {graph domain segment : M}
    (graphOn : Realize E ![graph, domain] (functionOn 0 1))
    (subset : ∀ x, E x segment → E x domain) :
    ∃! history, History E graph segment history := by
  obtain ⟨h, on, edges⟩ := exists_graphRestriction E model graphOn subset
  exact ⟨h, ⟨on, edges⟩, fun k hk => history_unique E model hk ⟨on, edges⟩⟩

/-- A recursive run applies the first-order step to the complete graph of
values at indices below the current ordinal. -/
def Run {n : ℕ} (step : Formula (n + 3)) (params : Fin n → M) (graph domain : M) : Prop :=
  Realize E ![graph, domain] (functionOn 0 1) ∧
    ∀ i y, E i domain → EdgeSpec E graph i y →
      ∃ h, History E graph i h ∧ Realize E (Fin.snoc (Fin.snoc (Fin.snoc params i) h) y) step

def run {n : ℕ} (step : Formula (n + 3)) : Formula (n + 2) :=
  let graph : Fin (n + 5) := (Fin.last (n + 1)).castSucc.castSucc.castSucc
  let index : Fin (n + 5) := (Fin.last (n + 2)).castSucc.castSucc
  let value : Fin (n + 5) := (Fin.last (n + 3)).castSucc
  let prior : Fin (n + 5) := Fin.last (n + 4)
  let stepParams : Fin (n + 3) → Fin (n + 5) :=
    Fin.snoc (Fin.snoc (Fin.snoc
      (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc.castSucc) index) prior) value
  let premise : Formula (n + 4) :=
    (Formula.mem (Fin.last (n + 2)).castSucc (Fin.last n).castSucc.castSucc.castSucc).conj
      (edge (Fin.last (n + 1)).castSucc.castSucc (Fin.last (n + 2)).castSucc (Fin.last (n + 3)))
  let body : Formula (n + 5) := (historyOf graph index prior).conj (rename stepParams step)
  (functionOn (Fin.last (n + 1)) (Fin.last n).castSucc).conj
    (.all (.all (premise.imp (.ex body))))

theorem realize_run {n : ℕ} (step : Formula (n + 3)) (params : Fin n → M) (domain graph : M) :
    Realize E (Fin.snoc (Fin.snoc params domain) graph) (run step) ↔ Run E step params graph domain := by
  have stepEnv (i y h : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params domain) graph) i) y) h ∘
        Fin.snoc (Fin.snoc (Fin.snoc
          (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc.castSucc)
          ((Fin.last (n + 2)).castSucc.castSucc)) (Fin.last (n + 4)))
          ((Fin.last (n + 3)).castSucc) = Fin.snoc (Fin.snoc (Fin.snoc params i) h) y := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc]
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc]
        · simp only [Function.comp_apply, Fin.snoc_castSucc]
  simp only [run, Run, Realize, realize_historyOf, realize_edge, realize_rename, stepEnv,
    Fin.snoc_last, Fin.snoc_castSucc]
  have graphEq : Realize E (Fin.snoc (Fin.snoc params domain) graph)
      (functionOn (Fin.last (n + 1)) (Fin.last n).castSucc) ↔
      Realize E ![graph, domain] (functionOn 0 1) := by
    rw [realize_functionOn, realize_functionOn]
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    rfl
  refine and_congr graphEq ?_
  exact forall_congr' fun _ => forall_congr' fun _ => ⟨fun h hi he => h ⟨hi, he⟩, fun h pair => h pair.1 pair.2⟩

def agreementAt : Formula 5 := .all (.all
  ((((Formula.mem 4 0).conj (Formula.mem 4 1)).conj
    ((edge 2 4 5).conj (edge 3 4 6))).imp (Formula.equal 5 6)))

private theorem realize_agreementAt (s t f g x : M) :
    Realize E (Fin.snoc ![s, t, f, g] x) agreementAt ↔
      ∀ y z, E x s → E x t → EdgeSpec E f x y → EdgeSpec E g x z → y = z := by
  simp [agreementAt, Realize, realize_edge, and_imp]

/-- Two runs of a single-valued step agree throughout their common ordinal
initial segment. The induction uses only the model's own well-ordering. -/
theorem runs_agree {n : ℕ} (model : Models E ZF) (step : Formula (n + 3)) (params : Fin n → M)
    (unique : ∀ i h, ∃! y, Realize E (Fin.snoc (Fin.snoc (Fin.snoc params i) h) y) step)
    {s t f g : M} (ordS : Realize E ![s] (ordinal 0)) (ordT : Realize E ![t] (ordinal 0))
    (runF : Run E step params f s) (runG : Run E step params g t) :
    ∀ i y z, E i s → E i t → EdgeSpec E f i y → EdgeSpec E g i z → y = z := by
  have minimum := (realize_membershipWellFounded E ![s] 0).mp ordS.2.2
  have fValues := ((realize_functionOn E ![f, s] 0 1).mp runF.1).2
  have gValues := ((realize_functionOn E ![g, t] 0 1).mp runG.1).2
  have all := internal_wellOrder_induction E model minimum agreementAt ![s, t, f, g] (by
    intro i hiS earlier
    apply (realize_agreementAt E s t f g i).mpr
    intro y z _ hiT edgeY edgeZ
    obtain ⟨hf, hfSpec, stepY⟩ := runF.2 i y hiS edgeY
    obtain ⟨hg, hgSpec, stepZ⟩ := runG.2 i z hiT edgeZ
    have sameHistory : hf = hg := by
      apply functionGraph_ext E model hfSpec.1 hgSpec.1
      intro j v
      rw [hfSpec.2 j v, hgSpec.2 j v]
      refine and_congr_right fun before => ⟨?_, ?_⟩
      · intro fj
        have jS := ordinal_transitive E ordS hiS before
        have jT := ordinal_transitive E ordT hiT before
        obtain ⟨w, gw, _⟩ := gValues j jT
        have eq := (realize_agreementAt E s t f g j).mp (earlier j jS before)
          v w jS jT fj gw
        exact eq.symm ▸ gw
      · intro gj
        have jS := ordinal_transitive E ordS hiS before
        have jT := ordinal_transitive E ordT hiT before
        obtain ⟨w, fw, _⟩ := fValues j jS
        have eq := (realize_agreementAt E s t f g j).mp (earlier j jS before)
          w v jS jT fw gj
        exact eq ▸ fw
    subst hg
    obtain ⟨_, _, only⟩ := unique i hf
    exact (only y stepY).trans (only z stepZ).symm)
  intro i y z hiS hiT edgeY edgeZ
  exact (realize_agreementAt E s t f g i).mp (all i hiS) y z hiS hiT edgeY edgeZ

/-- A value is realized by a recursive run through its index. -/
def LocalValue {n : ℕ} (step : Formula (n + 3)) (params : Fin n → M) (index value : M) : Prop :=
  ∃ domain graph, SuccessorSpec E domain index ∧ Run E step params graph domain ∧
    EdgeSpec E graph index value

def localValue {n : ℕ} (step : Formula (n + 3)) : Formula (n + 2) :=
  let index : Fin (n + 4) := (Fin.last n).castSucc.castSucc.castSucc
  let value : Fin (n + 4) := (Fin.last (n + 1)).castSucc.castSucc
  let domain : Fin (n + 4) := (Fin.last (n + 2)).castSucc
  let graph : Fin (n + 4) := Fin.last (n + 3)
  let runParams : Fin (n + 2) → Fin (n + 4) :=
    Fin.snoc (Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc) domain) graph
  .ex (.ex ((successor domain index).conj ((rename runParams (run step)).conj (edge graph index value))))

theorem realize_localValue {n : ℕ} (step : Formula (n + 3)) (params : Fin n → M) (index value : M) :
    Realize E (Fin.snoc (Fin.snoc params index) value) (localValue step) ↔
      LocalValue E step params index value := by
  have env (domain graph : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params index) value) domain) graph ∘
        Fin.snoc (Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc)
          (Fin.last (n + 2)).castSucc) (Fin.last (n + 3)) =
        Fin.snoc (Fin.snoc params domain) graph := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Function.comp_apply, Fin.snoc_last]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc]
      · simp only [Function.comp_apply, Fin.snoc_castSucc]
  simp only [localValue, LocalValue, Realize, realize_successor, realize_rename, env,
    realize_run, realize_edge, Fin.snoc_last, Fin.snoc_castSucc]

/-- The value produced at an ordinal is independent of the local run. -/
theorem localValue_unique {n : ℕ} (model : Models E ZF) (step : Formula (n + 3)) (params : Fin n → M)
    (unique : ∀ i h, ∃! y, Realize E (Fin.snoc (Fin.snoc (Fin.snoc params i) h) y) step)
    {i y z : M} (ordI : Realize E ![i] (ordinal 0))
    (first : LocalValue E step params i y) (second : LocalValue E step params i z) : y = z := by
  obtain ⟨d, f, nextD, runF, edgeF⟩ := first
  obtain ⟨e, g, nextE, runG, edgeG⟩ := second
  exact runs_agree E model step params unique (ordinal_successor E model ordI nextD)
    (ordinal_successor E model ordI nextE) runF runG i y z
    ((nextD i).mpr (.inr rfl)) ((nextE i).mpr (.inr rfl)) edgeF edgeG

/-- Replacement assembles all local recursive values into a graph on an
ordinal. Agreement of local runs verifies its recursive equation. -/
theorem assemble_run {n : ℕ} (model : Models E ZF) (step : Formula (n + 3)) (params : Fin n → M)
    (unique : ∀ i h, ∃! y, Realize E (Fin.snoc (Fin.snoc (Fin.snoc params i) h) y) step)
    {domain : M} (ord : Realize E ![domain] (ordinal 0))
    (has : ∀ i, E i domain → ∃ y, LocalValue E step params i y) :
    ∃ graph, Run E step params graph domain := by
  have total (i : M) (hi : E i domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc params i) y) (localValue step) := by
    obtain ⟨y, hy⟩ := has i hi
    refine ⟨y, (realize_localValue E step params i y).mpr hy, fun z hz => ?_⟩
    exact localValue_unique E model step params unique (ordinal_of_mem E model ord hi)
      ((realize_localValue E step params i z).mp hz) hy
  obtain ⟨f, fOn, fEdges⟩ := exists_functionGraph E model (localValue step) params domain total
  have edgeSpec (i y : M) : EdgeSpec E f i y ↔ E i domain ∧ LocalValue E step params i y :=
    ((realize_edge E ![f, i, y] 0 1 2).symm.trans (fEdges i y)).trans
      (and_congr_right fun _ => realize_localValue E step params i y)
  have fValues := ((realize_functionOn E ![f, domain] 0 1).mp fOn).2
  refine ⟨f, fOn, ?_⟩
  intro i y hi edgeY
  obtain ⟨d, g, nextD, runG, edgeG⟩ := ((edgeSpec i y).mp edgeY).2
  have ordI := ordinal_of_mem E model ord hi
  have ordD := ordinal_successor E model ordI nextD
  have iD := (nextD i).mpr (.inr rfl)
  obtain ⟨h, hSpec, value⟩ := runG.2 i y iD edgeG
  refine ⟨h, ⟨hSpec.1, ?_⟩, value⟩
  intro j v
  rw [hSpec.2 j v]
  refine and_congr_right fun before => ⟨?_, ?_⟩
  · intro gEdge
    have jDomain := ordinal_transitive E ord hi before
    obtain ⟨w, fEdge, _⟩ := fValues j jDomain
    obtain ⟨e, k, nextE, runK, kEdge⟩ := ((edgeSpec j w).mp fEdge).2
    have jD := (nextD j).mpr (.inl before)
    have jE := (nextE j).mpr (.inr rfl)
    have same := runs_agree E model step params unique ordD
      (ordinal_successor E model (ordinal_of_mem E model ordI before) nextE)
      runG runK j v w jD jE gEdge kEdge
    exact same.symm ▸ fEdge
  · intro fEdge
    obtain ⟨e, k, nextE, runK, kEdge⟩ := ((edgeSpec j v).mp fEdge).2
    have jD := (nextD j).mpr (.inl before)
    obtain ⟨w, gEdge, _⟩ := ((realize_functionOn E ![g, d] 0 1).mp runG.1).2 j jD
    have same := runs_agree E model step params unique ordD
      (ordinal_successor E model (ordinal_of_mem E model ordI before) nextE)
      runG runK j w v jD ((nextE j).mpr (.inr rfl)) gEdge kEdge
    exact same ▸ gEdge

/-- Extend a run by one index using its entire preceding graph as input. -/
theorem extend_run {n : ℕ} (model : Models E ZF) (step : Formula (n + 3)) (params : Fin n → M)
    (total : ∀ i h, ∃ y, Realize E (Fin.snoc (Fin.snoc (Fin.snoc params i) h) y) step)
    {i g : M} (ordI : Realize E ![i] (ordinal 0)) (old : Run E step params g i) :
    ∃ y, LocalValue E step params i y := by
  obtain ⟨d, next⟩ := InternalFiniteSets.exists_adjoin E model i i
  obtain ⟨y, chosen⟩ := total i g
  obtain ⟨f, fOn, edges⟩ := exists_extendedGraph E model old.1 (mem_irrefl E model i) next (b := y)
  have oldEdge (j v : M) (hj : E j i) : EdgeSpec E f j v ↔ EdgeSpec E g j v := by
    constructor
    · intro h
      exact ((edges j v).mp h).elim
        (fun same => (mem_irrefl E model i (same.1 ▸ hj)).elim) And.right
    · intro h
      exact (edges j v).mpr (.inr ⟨hj, h⟩)
  have prior : History E f i g := by
    refine ⟨old.1, fun j v => ⟨?_, ?_⟩⟩
    · intro edge
      have hj := edge_mem_domain E old.1 edge
      exact ⟨hj, (oldEdge j v hj).mpr edge⟩
    · rintro ⟨hj, edge⟩
      exact (oldEdge j v hj).mp edge
  refine ⟨y, d, f, next, ⟨fOn, ?_⟩, (edges i y).mpr (.inl ⟨rfl, rfl⟩)⟩
  intro j v hj edge
  rcases (next j).mp hj with previous | same
  · have oldV := (oldEdge j v previous).mp edge
    obtain ⟨history, historySpec, selected⟩ := old.2 j v previous oldV
    refine ⟨history, ⟨historySpec.1, ?_⟩, selected⟩
    intro k u
    rw [historySpec.2 k u]
    exact and_congr_right fun earlier =>
      (oldEdge k u (ordinal_transitive E ordI previous earlier)).symm
  · subst j
    have vEq : v = y := ((edges i v).mp edge).elim And.right
      (fun h => (mem_irrefl E model i h.1).elim)
    subst v
    exact ⟨g, prior, chosen⟩

/-- Arbitrary definable, single-valued recursion on an internal ordinal.
Separation supplies ordinal induction, and Replacement assembles the values
at limit stages. -/
theorem exists_ordinalRecursion {n : ℕ} (model : Models E ZF) (step : Formula (n + 3))
    (params : Fin n → M)
    (total : ∀ i h, ∃! y, Realize E (Fin.snoc (Fin.snoc (Fin.snoc params i) h) y) step)
    {bound : M} (ord : Realize E ![bound] (ordinal 0)) :
    ∃ graph, Run E step params graph bound := by
  let φ : Formula (n + 1) := .ex (localValue step)
  have meaning (i : M) : Realize E (Fin.snoc params i) φ ↔
      ∃ y, LocalValue E step params i y :=
    exists_congr fun y => realize_localValue E step params i y
  have minimum := (realize_membershipWellFounded E ![bound] 0).mp ord.2.2
  have all := internal_wellOrder_induction E model minimum φ params (by
    intro i hi induction
    have ordI := ordinal_of_mem E model ord hi
    obtain ⟨g, runG⟩ := assemble_run E model step params total ordI (by
      intro j hj
      exact (meaning j).mp (induction j (ordinal_transitive E ord hi hj) hj))
    exact (meaning i).mpr (extend_run E model step params (fun i h => (total i h).exists) ordI runG))
  exact assemble_run E model step params total ord (fun i hi => (meaning i).mp (all i hi))

end OAI.PartitionConsistency.InternalOrdinalRecursion

end

/- InternalOrdinalCollapse · Frederico Cançado, CC BY 4.0. -/
section

/-!
# The ordinal range of an internal collapse graph

The recursion equation puts the images of all predecessors in the value at
each point. Linearity and Foundation make the graph injective. Replacement
collects its transitive, membership-linearly-ordered range as an ordinal.
-/

namespace OAI.PartitionConsistency.InternalOrdinalCollapse

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalOrdinalBounds InternalFiniteSets

variable {M : Type*} (E : M → M → Prop)

theorem ordinal_range_of_recursiveGraph (model : Models E ZF) {d f : M}
    {before : M → M → Prop}
    (transitive : ∀ x y z, E x d → E y d → E z d → before x y → before y z → before x z)
    (linear : ∀ x y, E x d → E y d → x = y ∨ before x y ∨ before y x)
    (graph : Realize E ![f, d] (functionOn 0 1))
    (equation : ∀ x y, E x d → EdgeSpec E f x y → ∀ z,
      E z y ↔ ∃ w, E w d ∧ before w x ∧ EdgeSpec E f w z) :
    ∃ o, Realize E ![o] (ordinal 0) ∧
      Realize E ![f, d, o] (injection 0 1 2) ∧ Realize E ![f, d, o] (surjection 0 1 2) ∧
      ∀ x y u v, E x d → E y d → EdgeSpec E f x u → EdgeSpec E f y v →
        (before x y ↔ E u v) := by
  have forward (x y u v : M) (hx : E x d) (hy : E y d)
      (hu : EdgeSpec E f x u) (hv : EdgeSpec E f y v) (ord : before x y) : E u v :=
    (equation y v hy hv u).mpr ⟨x, hx, ord, hu⟩
  have injective (x y v : M) (hx : E x d) (hy : E y d)
      (hX : EdgeSpec E f x v) (hY : EdgeSpec E f y v) : x = y := by
    rcases linear x y hx hy with eq | lt | gt
    · exact eq
    · exact (mem_irrefl E model v (forward x y v v hx hy hX hY lt)).elim
    · exact (mem_irrefl E model v (forward y x v v hy hx hY hX gt)).elim
  have reflect (x y u v : M) (hx : E x d) (hy : E y d) (hu : EdgeSpec E f x u)
      (hv : EdgeSpec E f y v) : before x y ↔ E u v := by
    refine ⟨forward x y u v hx hy hu hv, fun hs => ?_⟩
    obtain ⟨w, hw, hwy, hwU⟩ := (equation y v hy hv u).mp hs
    exact (injective w x u hw hx hwU hu) ▸ hwy
  obtain ⟨o, range⟩ := exists_image E model graph (fun _ h => h)
  have transO : Realize E ![o] (transitiveSet 0) := by
    refine (realize_transitiveSet E ![o] 0).mpr fun u v hu hv => ?_
    obtain ⟨x, hx, hxu⟩ := (range u).mp hu
    obtain ⟨y, hy, _, hyv⟩ := (equation x u hx hxu v).mp hv
    exact (range v).mpr ⟨y, hy, hyv⟩
  have single := ((realize_functionOn E ![f, d] 0 1).mp graph).2
  have linearO : Realize E ![o] (membershipLinear 0) := by
    refine (realize_membershipLinear E ![o] 0).mpr ⟨fun u _ => mem_irrefl E model u, ?_, ?_⟩
    · intro u v w hu hv hw huv hvw
      obtain ⟨x, hx, hXu⟩ := (range u).mp hu
      obtain ⟨y, hy, hYv⟩ := (range v).mp hv
      obtain ⟨z, hz, hZw⟩ := (range w).mp hw
      exact forward x z u w hx hz hXu hZw (transitive x y z hx hy hz
        ((reflect x y u v hx hy hXu hYv).mpr huv) ((reflect y z v w hy hz hYv hZw).mpr hvw))
    · intro u v hu hv
      obtain ⟨x, hx, hXu⟩ := (range u).mp hu
      obtain ⟨y, hy, hYv⟩ := (range v).mp hv
      rcases linear x y hx hy with eq | lt | gt
      · subst y
        obtain ⟨w, _, unique⟩ := single x hx
        exact .inl ((unique u hXu).trans (unique v hYv).symm)
      · exact .inr (.inl (forward x y u v hx hy hXu hYv lt))
      · exact .inr (.inr (forward y x v u hy hx hYv hXu gt))
  have maps : Realize E ![f, d, o] (mapsTo 0 1 2) := (realize_mapsTo E ![f, d, o] 0 1 2).mpr
    ⟨graph, fun x y hx hxy => (range y).mpr ⟨x, hx, hxy⟩⟩
  exact ⟨o, ordinal_of_transitive_linear E model transO linearO,
    (realize_injection E ![f, d, o] 0 1 2).mpr ⟨maps, injective⟩,
    (realize_surjection E ![f, d, o] 0 1 2).mpr ⟨maps, fun y => (range y).mp⟩, reflect⟩

end OAI.PartitionConsistency.InternalOrdinalCollapse

end

/- InternalOrderTypes · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Order types of definable internal well-orders

First-order internal recursion and Replacement give an actual order
isomorphism with an internal ordinal. This also gives ordinal enumerations
of subsets of an ordinal and of sets injecting into a lexicographic product.
-/

namespace OAI.PartitionConsistency.InternalOrderTypes

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalOrdinalBounds InternalLexicographicOrder InternalOrdinalCollapse
open InternalWellOrderRecursion InternalCardinalOperations

variable {M : Type*} (E : M → M → Prop)

theorem exists_orderType {n : ℕ} (model : Models E ZF) {d : M} {before : M → M → Prop}
    (r : Formula (n + 2)) (v : Fin n → M)
    (meaning : ∀ x y, Realize E (Fin.snoc (Fin.snoc v x) y) r ↔ before x y)
    (irrefl : ∀ a, E a d → ¬ before a a)
    (trans : ∀ a b c, E a d → E b d → E c d → before a b → before b c → before a c)
    (linear : ∀ x y, E x d → E y d → x = y ∨ before x y ∨ before y x)
    (minimum : ∀ a, (∀ x, E x a → E x d) → (∃ x, E x a) →
      ∃ m, E m a ∧ ∀ w, E w a → ¬ before w m) :
    ∃ o f, Realize E ![o] (ordinal 0) ∧ Realize E ![f, d, o] (injection 0 1 2) ∧
      Realize E ![f, d, o] (surjection 0 1 2) ∧
      ∀ x y u v, E x d → E y d → EdgeSpec E f x u → EdgeSpec E f y v → (before x y ↔ E u v) := by
  obtain ⟨g, graph, rec⟩ := exists_recursiveGraph E model r v meaning irrefl trans minimum
  obtain ⟨o, hO, inj, surj, preserves⟩ := ordinal_range_of_recursiveGraph E model trans linear graph rec
  exact ⟨o, g, hO, inj, surj, preserves⟩

theorem exists_ordinalEnumeration_of_subset (model : Models E ZF) {eta J : M}
    (hEta : Realize E ![eta] (ordinal 0)) (sub : ∀ x, E x J → E x eta) :
    ∃ alpha f, Realize E ![alpha] (ordinal 0) ∧
      Realize E ![f, alpha, J] (injection 0 1 2) ∧ Realize E ![f, alpha, J] (surjection 0 1 2) := by
  have order := (realize_membershipLinear E ![eta] 0).mp hEta.2.1
  have min := (realize_membershipWellFounded E ![eta] 0).mp hEta.2.2
  have meaning (x y : M) : Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) (Formula.mem 0 1) ↔ E x y := by rfl
  obtain ⟨alpha, g, hAlpha, inj, surj, _⟩ := exists_orderType E model (d := J) (Formula.mem 0 1)
    Fin.elim0 meaning (fun x hx => order.1 x (sub x hx))
    (fun x y z hx hy hz => order.2.1 x y z (sub x hx) (sub y hy) (sub z hz))
    (fun x y hx hy => order.2.2 x y (sub x hx) (sub y hy))
    (fun a ha has => min a (fun x hx => sub x (ha x hx)) has)
  obtain ⟨f, fInj, fSurj, _⟩ := exists_inverse_bijection E model inj surj
  exact ⟨alpha, f, hAlpha, fInj, fSurj⟩

theorem exists_ordinalEnumeration_of_productInjection (model : Models E ZF) {eta bound P W h : M}
    (hEta : Realize E ![eta] (ordinal 0)) (hBound : Realize E ![bound] (ordinal 0))
    (hP : Realize E ![P, eta, bound] (cartesian 0 1 2))
    (inject : Realize E ![h, W, P] (injection 0 1 2)) :
    ∃ beta f, Realize E ![beta] (ordinal 0) ∧
      Realize E ![f, beta, W] (injection 0 1 2) ∧ Realize E ![f, beta, W] (surjection 0 1 2) := by
  have injH := (realize_injection E ![h, W, P] 0 1 2).mp inject
  have mapH := (realize_mapsTo E ![h, W, P] 0 1 2).mp injH.1
  obtain ⟨R, range⟩ := exists_image E model mapH.1 (fun _ h => h)
  have subset (x : M) (hx : E x R) : E x P := by
    obtain ⟨y, hy, val⟩ := (range x).mp hx
    exact mapH.2 y x hy val
  have relationSpec (x y : M) : Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) (lex 0 1) ↔ Lex E x y :=
    realize_lex E _ 0 1
  obtain ⟨irr, trans, linear⟩ := lex_linear E model hEta hBound hP
  obtain ⟨beta, g, hBeta, injG, surjG, _⟩ := exists_orderType E model (d := R) (lex 0 1) Fin.elim0
    relationSpec (fun x hx => irr x (subset x hx))
    (fun x y z hx hy hz => trans x y z (subset x hx) (subset y hy) (subset z hz))
    (fun x y hx hy => linear x y (subset x hx) (subset y hy))
    (fun a ha has => exists_lexMinimum E model hEta hBound hP (fun x hx => subset x (ha x hx)) has)
  have ontoRange : Realize E ![h, W, R] (mapsTo 0 1 2) := (realize_mapsTo E ![h, W, R] 0 1 2).mpr
    ⟨mapH.1, fun x y hx hy => (range y).mpr ⟨x, hx, hy⟩⟩
  have iH := (realize_injection E ![h, W, R] 0 1 2).mpr ⟨ontoRange, injH.2⟩
  have sH := (realize_surjection E ![h, W, R] 0 1 2).mpr ⟨ontoRange, fun y => (range y).mp⟩
  obtain ⟨mid, iMid, sMid⟩ := exists_composition_bijection E model iH sH injG surjG
  obtain ⟨f, iF, sF, _⟩ := exists_inverse_bijection E model iMid sMid
  exact ⟨beta, f, hBeta, iF, sF⟩

end OAI.PartitionConsistency.InternalOrderTypes

end

/- InternalPointedCollapse · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Uniqueness of pointed membership codes in ZF

The last paragraph of Frederico Cançado's *Bases over one fixed field and
the axiom of choice* uses uniqueness of transitive collapse to separate
codes for distinct points. The argument uses internal Foundation and
Extensionality, so the external membership relation need not be
well-founded.
-/

namespace OAI.PartitionConsistency.InternalPointedCollapse

open Formula SetLanguage InternalGraphs InternalSlices InternalOrdinalBounds

variable {M : Type*} (E : M → M → Prop)

/-- A point belongs to the image of a disagreement between two graphs. -/
def disagreement : Formula 4 :=
  .ex ((Formula.mem 4 0).conj ((edge 1 4 3).conj (edge 2 4 3).neg))

private theorem realize_disagreement (domain f g x : M) :
    Realize E (Fin.snoc ![domain, f, g] x) disagreement ↔
      ∃ a, E a domain ∧ EdgeSpec E f a x ∧ ¬ EdgeSpec E g a x := by
  simp [disagreement, Realize, realize_edge, Fin.snoc, Fin.castLT]

/-- Two internal function graphs realizing the same predecessor relation as
membership agree at every code vertex. Surjectivity onto the entire supplied
bounds is unnecessary. -/
theorem collapses_agree (model : Models E ZF) {domain f g fBound gBound : M}
    (fMap : Realize E ![f, domain, fBound] (mapsTo 0 1 2))
    (gMap : Realize E ![g, domain, gBound] (mapsTo 0 1 2))
    (r : M → M → Prop)
    (fCollapse : ∀ a x, E a domain → EdgeSpec E f a x → ∀ z,
      E z x ↔ ∃ b, E b domain ∧ r b a ∧ EdgeSpec E f b z)
    (gCollapse : ∀ a x, E a domain → EdgeSpec E g a x → ∀ z,
      E z x ↔ ∃ b, E b domain ∧ r b a ∧ EdgeSpec E g b z) :
    ∀ a x y, E a domain → EdgeSpec E f a x → EdgeSpec E g a y → x = y := by
  let fValues := (realize_mapsTo E ![f, domain, fBound] 0 1 2).mp fMap
  let gValues := (realize_mapsTo E ![g, domain, gBound] 0 1 2).mp gMap
  have fOn := (realize_functionOn E ![f, domain] 0 1).mp fValues.1
  have gOn := (realize_functionOn E ![g, domain] 0 1).mp gValues.1
  obtain ⟨bad, spec⟩ := (realize_separation E disagreement).mp
    (model _ (IsZFAxiom.separation disagreement)) ![domain, f, g] fBound
  have member (x : M) : E x bad ↔
      E x fBound ∧ ∃ a, E a domain ∧ EdgeSpec E f a x ∧ ¬ EdgeSpec E g a x :=
    (spec x).trans (and_congr_right fun _ => realize_disagreement E domain f g x)
  have noFailures : ¬ ∃ x, E x bad := by
    intro anyFailure
    obtain ⟨x, hx, minimal⟩ := foundation_minimal E model anyFailure
    obtain ⟨_, a, ha, fa, notGa⟩ := (member x).mp hx
    obtain ⟨y, ga, _⟩ := gOn.2 a ha
    have lowerAgrees {b z : M} (hb : E b domain) (inside : E z x) (fb : EdgeSpec E f b z) :
        EdgeSpec E g b z := by
      by_contra disagree
      exact minimal z ((member z).mpr ⟨fValues.2 b z hb fb, b, hb, fb, disagree⟩) inside
    have same : x = y := model_extensionality E model fun z => by
      constructor
      · intro hz
        obtain ⟨b, hb, predecessor, fb⟩ := (fCollapse a x ha fa z).mp hz
        exact (gCollapse a y ha ga z).mpr ⟨b, hb, predecessor, lowerAgrees hb hz fb⟩
      · intro hz
        obtain ⟨b, hb, predecessor, gb⟩ := (gCollapse a y ha ga z).mp hz
        obtain ⟨w, fw, _⟩ := fOn.2 b hb
        have inside := (fCollapse a x ha fa w).mpr ⟨b, hb, predecessor, fw⟩
        obtain ⟨_, _, uniq⟩ := gOn.2 b hb
        have eq := (uniq z gb).trans (uniq w (lowerAgrees hb inside fw)).symm
        exact eq.symm ▸ inside
    exact notGa (same.symm ▸ ga)
  intro a x y ha fx gy
  obtain ⟨_, _, unique⟩ := gOn.2 a ha
  have gx : EdgeSpec E g a x := by
    by_contra absent
    exact noFailures ⟨x, (member x).mpr ⟨fValues.2 a x ha fx, a, ha, fx, absent⟩⟩
  exact (unique x gx).trans (unique y gy).symm

end OAI.PartitionConsistency.InternalPointedCollapse

end

/- InternalWellOrderCodes · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal well-order codes and their unique ordinal types

A binary relation is an internal set of ordered pairs. Its well-order
condition quantifies over internal subsets. The order isomorphism to an
ordinal is an internal graph, and its ordinal target is unique.
-/

namespace OAI.PartitionConsistency.InternalWellOrderCodes

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalOrdinalBounds InternalOrderTypes InternalPointedCollapse InternalOrdinalOrder InternalFiniteSets

variable {M : Type*} (E : M → M → Prop)

structure WellOrderCode (domain rel : M) : Prop where
  irrefl : ∀ x, E x domain → ¬ EdgeSpec E rel x x
  trans : ∀ x y z, E x domain → E y domain → E z domain →
    EdgeSpec E rel x y → EdgeSpec E rel y z → EdgeSpec E rel x z
  total : ∀ x y, E x domain → E y domain → x = y ∨ EdgeSpec E rel x y ∨ EdgeSpec E rel y x
  minimum : ∀ s, (∀ x, E x s → E x domain) → (∃ x, E x s) →
    ∃ m, E m s ∧ ∀ w, E w s → ¬ EdgeSpec E rel w m

def wellOrderCode {n : ℕ} (domain rel : Fin n) : Formula n :=
  let irr : Formula 2 := .all ((Formula.mem 2 0).imp (edge 1 2 2).neg)
  let trans : Formula 2 := .all (.all (.all ((Formula.mem 2 0).imp ((Formula.mem 3 0).imp
    ((Formula.mem 4 0).imp ((edge 1 2 3).imp ((edge 1 3 4).imp (edge 1 2 4))))))))
  let total : Formula 2 := .all (.all ((Formula.mem 2 0).imp ((Formula.mem 3 0).imp
    ((Formula.equal 2 3).disj ((edge 1 2 3).disj (edge 1 3 2))))))
  let minimum : Formula 2 := .all ((subset 2 0).imp ((nonempty 2).imp
    (.ex ((Formula.mem 3 2).conj (.all ((Formula.mem 4 2).imp (edge 1 4 3).neg))))))
  rename ![domain, rel] (irr.conj (trans.conj (total.conj minimum)))

theorem realize_wellOrderCode {n : ℕ} (v : Fin n → M) (domain rel : Fin n) :
    Realize E v (wellOrderCode domain rel) ↔ WellOrderCode E (v domain) (v rel) := by
  simp only [wellOrderCode, Realize, realize_rename, realize_edge, realize_subset, realize_nonempty]
  constructor
  · rintro ⟨irr, trans, total, minimum⟩
    exact ⟨irr, trans, total, minimum⟩
  · intro h
    exact ⟨h.irrefl, h.trans, h.total, h.minimum⟩

/-- An isomorphism between the coded order and membership on the ordinal. -/
structure OrdinalPresentation (domain rel o f : M) : Prop where
  ordinal : Realize E ![o] (SetLanguage.ordinal 0)
  injection : Realize E ![f, domain, o] (SetLanguage.injection 0 1 2)
  surjection : Realize E ![f, domain, o] (SetLanguage.surjection 0 1 2)
  order : ∀ x y u v, E x domain → E y domain → EdgeSpec E f x u → EdgeSpec E f y v →
    (EdgeSpec E rel x y ↔ E u v)

def ordinalOrderPreserved : Formula 4 :=
  .all (.all (.all (.all ((Formula.mem 4 0).imp
    ((Formula.mem 5 0).imp ((edge 3 4 6).imp ((edge 3 5 7).imp
      ((edge 1 4 5).iff (Formula.mem 6 7)))))))))

private theorem realize_ordinalOrderPreserved (v : Fin 4 → M) :
    Realize E v ordinalOrderPreserved ↔
      ∀ x y u t, E x (v 0) → E y (v 0) → EdgeSpec E (v 3) x u → EdgeSpec E (v 3) y t →
        (EdgeSpec E (v 1) x y ↔ E u t) := by
  simp only [ordinalOrderPreserved, Realize, realize_edge, ← iff_def]
  rfl

def ordinalPresentation {n : ℕ} (domain rel o f : Fin n) : Formula n :=
  rename ![domain, rel, o, f]
    ((ordinal 2).conj ((injection 3 0 2).conj ((surjection 3 0 2).conj ordinalOrderPreserved)))

theorem realize_ordinalPresentation {n : ℕ} (v : Fin n → M) (domain rel o f : Fin n) :
    Realize E v (ordinalPresentation domain rel o f) ↔
      OrdinalPresentation E (v domain) (v rel) (v o) (v f) := by
  let ctx := v ∘ ![domain, rel, o, f]
  have ordinalEq : Realize E ctx (ordinal 2) ↔ Realize E ![v o] (ordinal 0) := by
    have same : ctx ∘ ![(2 : Fin 4)] = ![v o] ∘ ![(0 : Fin 1)] := by
      funext i
      fin_cases i
      rfl
    simp only [ordinal, transitiveSet, membershipLinear, membershipWellFounded, Realize, realize_rename, same]
  have injEq : Realize E ctx (injection 3 0 2) ↔ Realize E ![v f, v domain, v o] (injection 0 1 2) :=
    (realize_injection E ctx 3 0 2).trans (realize_injection E ![v f, v domain, v o] 0 1 2).symm
  have surjEq : Realize E ctx (surjection 3 0 2) ↔ Realize E ![v f, v domain, v o] (surjection 0 1 2) :=
    (realize_surjection E ctx 3 0 2).trans (realize_surjection E ![v f, v domain, v o] 0 1 2).symm
  rw [ordinalPresentation, realize_rename]
  change (Realize E ctx (ordinal 2) ∧ Realize E ctx (injection 3 0 2) ∧
    Realize E ctx (surjection 3 0 2) ∧ Realize E ctx ordinalOrderPreserved) ↔ _
  rw [ordinalEq, injEq, surjEq, realize_ordinalOrderPreserved]
  exact ⟨fun ⟨ord, inj, surj, order⟩ => ⟨ord, inj, surj, order⟩,
    fun h => ⟨h.ordinal, h.injection, h.surjection, h.order⟩⟩

theorem exists_ordinalPresentation (model : Models E ZF) {domain rel : M}
    (h : WellOrderCode E domain rel) : ∃ o f, OrdinalPresentation E domain rel o f := by
  have meaning (x y : M) : Realize E (Fin.snoc (Fin.snoc ![rel] x) y) (edge 0 1 2) ↔ EdgeSpec E rel x y :=
    realize_edge E _ 0 1 2
  obtain ⟨o, f, ordinalO, injective, surjective, order⟩ := exists_orderType E model (d := domain)
    (edge 0 1 2) ![rel] meaning h.irrefl h.trans h.total h.minimum
  exact ⟨o, f, ordinalO, injective, surjective, order⟩

theorem wellOrder_of_ordinalPresentation (model : Models E ZF) {domain rel o f : M}
    (h : OrdinalPresentation E domain rel o f) : WellOrderCode E domain rel := by
  have inj := (realize_injection E ![f, domain, o] 0 1 2).mp h.injection
  have map := (realize_mapsTo E ![f, domain, o] 0 1 2).mp inj.1
  have values := (realize_functionOn E ![f, domain] 0 1).mp map.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx before
    obtain ⟨u, hu, _⟩ := values.2 x hx
    exact mem_irrefl E model u ((h.order x x u u hx hx hu hu).mp before)
  · intro x y z hx hy hz xy yz
    obtain ⟨u, hu, _⟩ := values.2 x hx
    obtain ⟨v, hv, _⟩ := values.2 y hy
    obtain ⟨w, hw, _⟩ := values.2 z hz
    have uv := (h.order x y u v hx hy hu hv).mp xy
    have vw := (h.order y z v w hy hz hv hw).mp yz
    have ordW := ordinal_of_mem E model h.ordinal (map.2 z w hz hw)
    exact (h.order x z u w hx hz hu hw).mpr (ordinal_transitive E ordW vw uv)
  · intro x y hx hy
    obtain ⟨u, hu, _⟩ := values.2 x hx
    obtain ⟨v, hv, _⟩ := values.2 y hy
    have ordU := ordinal_of_mem E model h.ordinal (map.2 x u hx hu)
    have ordV := ordinal_of_mem E model h.ordinal (map.2 y v hy hv)
    rcases ordinal_trichotomy E model ordU ordV with equal | before | after
    · exact .inl (inj.2 x y v hx hy (equal ▸ hu) hv)
    · exact .inr (.inl ((h.order x y u v hx hy hu hv).mpr before))
    · exact .inr (.inr ((h.order y x v u hy hx hv hu).mpr after))
  · intro s sub inhabited
    obtain ⟨range, rangeSpec⟩ := exists_image E model map.1 sub
    obtain ⟨x, hx⟩ := inhabited
    obtain ⟨u, hu, _⟩ := values.2 x (sub x hx)
    obtain ⟨m, hm, least⟩ := foundation_minimal E model
      ⟨u, (rangeSpec u).mpr ⟨x, hx, hu⟩⟩
    obtain ⟨a, ha, hValue⟩ := (rangeSpec m).mp hm
    refine ⟨a, ha, fun w hw smaller => ?_⟩
    obtain ⟨b, hB, _⟩ := values.2 w (sub w hw)
    exact least b ((rangeSpec b).mpr ⟨w, hw, hB⟩)
      ((h.order w a b m (sub w hw) (sub a ha) hB hValue).mp smaller)

theorem ordinalPresentation_unique (model : Models E ZF) {domain rel a b f g : M}
    (p : OrdinalPresentation E domain rel a f) (q : OrdinalPresentation E domain rel b g) : a = b := by
  have onto₁ := (realize_surjection E ![f, domain, a] 0 1 2).mp p.surjection
  have onto₂ := (realize_surjection E ![g, domain, b] 0 1 2).mp q.surjection
  have collapse {o h : M} (p : OrdinalPresentation E domain rel o h) (x u : M)
      (hx : E x domain) (hu : EdgeSpec E h x u) (z : M) :
      E z u ↔ ∃ y, E y domain ∧ EdgeSpec E rel y x ∧ EdgeSpec E h y z := by
    have onto := (realize_surjection E ![h, domain, o] 0 1 2).mp p.surjection
    constructor
    · intro hzu
      have inO := ordinal_transitive E p.ordinal ((realize_mapsTo E ![h, domain, o] 0 1 2).mp onto.1 |>.2 x u hx hu) hzu
      obtain ⟨y, hy, hz⟩ := onto.2 z inO
      exact ⟨y, hy, (p.order y x z u hy hx hz hu).mpr hzu, hz⟩
    · rintro ⟨y, hy, before, hz⟩
      exact (p.order y x z u hy hx hz hu).mp before
  have agrees := collapses_agree E model onto₁.1 onto₂.1 (EdgeSpec E rel) (collapse p) (collapse q)
  have fMap := (realize_mapsTo E ![f, domain, a] 0 1 2).mp onto₁.1
  have gMap := (realize_mapsTo E ![g, domain, b] 0 1 2).mp onto₂.1
  have fOn := (realize_functionOn E ![f, domain] 0 1).mp fMap.1
  have gOn := (realize_functionOn E ![g, domain] 0 1).mp gMap.1
  apply model_extensionality E model
  intro z
  constructor
  · intro hz
    obtain ⟨x, hx, hf⟩ := onto₁.2 z hz
    obtain ⟨w, hg, _⟩ := gOn.2 x hx
    exact (agrees x z w hx hf hg).symm ▸ gMap.2 x w hx hg
  · intro hz
    obtain ⟨x, hx, hg⟩ := onto₂.2 z hz
    obtain ⟨w, hf, _⟩ := fOn.2 x hx
    exact agrees x w z hx hf hg ▸ fMap.2 x w hx hf

end OAI.PartitionConsistency.InternalWellOrderCodes

end

/- InternalCardinalMinima · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Minimal cardinalities below the members of a family

A finite internal enumeration has coinitial minimal values for the injection
preorder. The model's omega induction supplies this fact. With a finite
coinitial basis in a family, Separation retains the members that are minimal
in the whole family.
-/

namespace OAI.PartitionConsistency.InternalCardinalMinima

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices
open InternalGraphOperations InternalFiniteSets InternalFiniteRanges InternalOmegaInduction

variable {M : Type*} (E : M → M → Prop)

def Injects (x y : M) : Prop := ∃ f, Realize E ![f, x, y] (injection 0 1 2)

theorem injects_refl (model : Models E ZF) (x : M) : Injects E x x :=
  exists_inclusion_injection E model (fun _ hx => hx)

theorem injects_trans (model : Models E ZF) {x y z : M}
    (xy : Injects E x y) (yz : Injects E y z) : Injects E x z := by
  obtain ⟨_, f⟩ := xy
  obtain ⟨_, g⟩ := yz
  exact exists_composition_injection E model f g

def Minimal (members : M → Prop) (x : M) : Prop :=
  members x ∧ ∀ y, members y → Injects E y x → Injects E x y

theorem minimal_iff_no_strictly_smaller {members : M → Prop} {x : M} :
    Minimal E members x ↔ members x ∧ ¬ ∃ y, members y ∧ Injects E y x ∧ ¬ Injects E x y := by
  classical
  constructor
  · rintro ⟨hx, min⟩
    exact ⟨hx, fun ⟨y, hy, yx, notXY⟩ => notXY (min y hy yx)⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun y hy yx => by_contra fun notXY => h ⟨y, hy, yx, notXY⟩⟩

private theorem minimal_of_add_one (model : Models E ZF) {old : M → Prop} (a : M)
    (hOld : ∀ x, old x → ∃ m, Minimal E old m ∧ Injects E m x) :
    ∀ x, old x ∨ x = a → ∃ m, Minimal E (fun y => old y ∨ y = a) m ∧ Injects E m x := by
  classical
  rintro x (hx | eq)
  · obtain ⟨m, ⟨hm, min⟩, mx⟩ := hOld x hx
    by_cases am : Injects E a m
    · refine ⟨a, ⟨.inr rfl, ?_⟩, injects_trans E model am mx⟩
      rintro y (hy | eq) ya
      · exact injects_trans E model am (min y hy (injects_trans E model ya am))
      · subst y
        exact injects_refl E model a
    · refine ⟨m, ⟨.inl hm, ?_⟩, mx⟩
      rintro y (hy | eq) ym
      · exact min y hy ym
      · subst y
        exact (am ym).elim
  · subst x
    by_cases candidate : ∃ y, old y ∧ Injects E y a
    · obtain ⟨x, hx, xa⟩ := candidate
      obtain ⟨m, ⟨hm, min⟩, mx⟩ := hOld x hx
      have ma : Injects E m a := injects_trans E model mx xa
      refine ⟨m, ⟨.inl hm, ?_⟩, ma⟩
      rintro y (hy | eq) ym
      · exact min y hy ym
      · subst y
        exact ma
    · refine ⟨a, ⟨.inr rfl, ?_⟩, injects_refl E model a⟩
      rintro y (hy | eq) ya
      · exact (candidate ⟨y, hy, ya⟩).elim
      · subst y
        exact injects_refl E model a

def minimalInRange {n : ℕ} (f d x : Fin n) : Formula n :=
  rename ![f, d, x] (((rangeAt 0 1 2).conj
    (.all (((rangeAt 0 1 3).conj (embeds 3 2)).imp (embeds 2 3)))) : Formula 3)

theorem realize_minimalInRange {n : ℕ} (v : Fin n → M) (f d x : Fin n) :
    Realize E v (minimalInRange f d x) ↔ Minimal E (RangeAt E (v f) (v d)) (v x) := by
  simp only [minimalInRange, Minimal, Injects, Realize, realize_rename, realize_rangeAt,
    realize_embeds, and_imp]
  rfl

def coinitialRangeMinima : Formula 1 := .all ((functionOn 1 0).imp
  (.all ((rangeAt 1 0 2).imp (.ex ((minimalInRange 1 0 3).conj (embeds 3 2))))))

theorem realize_coinitialRangeMinima (d : M) : Realize E (Fin.snoc Fin.elim0 d) coinitialRangeMinima ↔
    ∀ f, Realize E ![f, d] (functionOn 0 1) → ∀ x, RangeAt E f d x →
      ∃ m, Minimal E (RangeAt E f d) m ∧ Injects E m x := by
  simp only [coinitialRangeMinima, Realize, realize_rangeAt, realize_minimalInRange,
    realize_embeds, realize_functionOn, Injects]
  rfl

theorem minima_coinitial_in_finiteRange (model : Models E ZF) {w d f : M}
    (hW : Realize E ![w] (omega 0)) (hD : E d w)
    (graph : Realize E ![f, d] (functionOn 0 1)) (x : M) (hx : RangeAt E f d x) :
    ∃ m, Minimal E (RangeAt E f d) m ∧ Injects E m x := by
  have claim := omega_induction E model hW coinitialRangeMinima Fin.elim0 (by
    intro z _ empty
    apply (realize_coinitialRangeMinima E z).mpr
    rintro g hGraph y ⟨i, hi, _⟩
    exact (empty i hi).elim) (by
    intro i j _ _ succ ih
    apply (realize_coinitialRangeMinima E j).mpr
    intro f' graphF y hy
    obtain ⟨g, a, graphG, added⟩ := exists_succRangeRestriction E model graphF succ
    obtain ⟨m, ⟨hm, min⟩, my⟩ := minimal_of_add_one E model a
      ((realize_coinitialRangeMinima E i).mp ih g graphG) y ((added y).mp hy)
    exact ⟨m, ⟨(added m).mpr hm, fun t ht => min t ((added t).mp ht)⟩, my⟩)
  exact (realize_coinitialRangeMinima E d).mp (claim d hD) f graph x hx

theorem minima_coinitial_in_finiteSet (model : Models E ZF) {s : M}
    (finite : Realize E ![s] finiteFormula) (x : M) (hx : E x s) :
    ∃ m, Minimal E (fun y => E y s) m ∧ Injects E m x := by
  obtain ⟨w, hw, n, hn, f, _, surj⟩ := (realize_finiteFormula E s).mp finite
  have onto := (realize_surjection E ![f, n, s] 0 1 2).mp surj
  have into := (realize_mapsTo E ![f, n, s] 0 1 2).mp onto.1
  have mem (y : M) : RangeAt E f n y → E y s := fun ⟨i, hi, val⟩ => into.2 i y hi val
  obtain ⟨m, ⟨hm, min⟩, mx⟩ := minima_coinitial_in_finiteRange E model hw hn into.1 x (onto.2 x hx)
  exact ⟨m, ⟨mem m hm, fun t ht => min t (onto.2 t ht)⟩, mx⟩

def minimalIn {n : ℕ} (family x : Fin n) : Formula n :=
  rename ![family, x] (((Formula.mem 1 0).conj
    (.all (((Formula.mem 2 0).conj (embeds 2 1)).imp (embeds 1 2)))) : Formula 2)

theorem realize_minimalIn {n : ℕ} (v : Fin n → M) (family x : Fin n) :
    Realize E v (minimalIn family x) ↔ Minimal E (fun y => E y (v family)) (v x) := by
  simp only [minimalIn, Minimal, Injects, Realize, realize_rename, realize_embeds, and_imp]
  rfl

/-- Every nonempty family has an internal finite coinitial set of its globally minimal members. -/
theorem finite_coinitial_minima (model : Models E ZF) (basis : Realize E Fin.elim0 finiteBasis)
    {family : M} (nonempty : ∃ x, E x family) :
    ∃ sample, Realize E ![sample] finiteFormula ∧
      (∀ m, E m sample → Minimal E (fun y => E y family) m) ∧
      ∀ x, E x family → ∃ m, E m sample ∧ Injects E m x := by
  have has : Realize E (Fin.snoc Fin.elim0 family) (SetLanguage.nonempty 0) :=
    (realize_nonempty E _ 0).mpr nonempty
  obtain ⟨small, subSmall, smallFinite, smallCoinitial⟩ := basis family has
  let v : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 family) small
  have sub : ∀ x, E x small → E x family := (realize_subset E v 1 0).mp subSmall
  have finite : Realize E ![small] finiteFormula := (realize_finiteSet E v 1).mp smallFinite
  have lower : ∀ x, E x family → ∃ y, E y small ∧ Injects E y x := (realize_coinitial E v 1 0).mp smallCoinitial
  let p : Formula 2 := minimalIn 0 1
  obtain ⟨sample, spec⟩ := (realize_separation E p).mp (model _ (IsZFAxiom.separation p)) ![family] small
  have belongs (m : M) : E m sample ↔ E m small ∧ Minimal E (fun y => E y family) m :=
    (spec m).trans (and_congr_right fun _ => realize_minimalIn E (Fin.snoc ![family] m) 0 1)
  refine ⟨sample, finite_of_subset E model finite (fun m hm => ((belongs m).mp hm).1),
    fun m hm => ((belongs m).mp hm).2, ?_⟩
  intro x hx
  obtain ⟨y, hy, yx⟩ := lower x hx
  obtain ⟨m, ⟨hm, min⟩, my⟩ := minima_coinitial_in_finiteSet E model finite y hy
  have global : Minimal E (fun t => E t family) m := by
    refine ⟨sub m hm, fun t ht tm => ?_⟩
    obtain ⟨u, hu, ut⟩ := lower t ht
    exact injects_trans E model (min u hu (injects_trans E model ut tm)) ut
  exact ⟨m, (belongs m).mpr ⟨hm, global⟩, injects_trans E model my yx⟩

def coinitialMinima : Sentence := .all (.all ((Formula.mem 1 0).imp
  (.ex ((minimalIn 0 2).conj (embeds 2 1)))))

theorem coinitialMinima_of_finiteBasis (model : Models E ZF)
    (basis : Realize E Fin.elim0 finiteBasis) : Realize E Fin.elim0 coinitialMinima := by
  intro family x hx
  obtain ⟨_, _, min, lower⟩ := finite_coinitial_minima E model basis ⟨x, hx⟩
  obtain ⟨m, hm, mx⟩ := lower x hx
  let v : Fin 3 → M := Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 family) x) m
  exact ⟨m, (realize_minimalIn E v 0 2).mpr (min m hm), (realize_embeds E v 2 1).mpr mx⟩

end OAI.PartitionConsistency.InternalCardinalMinima

end
