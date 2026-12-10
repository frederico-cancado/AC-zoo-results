import InternalReducedAssociativity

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
