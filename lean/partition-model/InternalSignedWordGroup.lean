import InternalGroupTable
import InternalInverseCancellation
import InternalSignedWordReduction

/-!
# The internal group of reduced signed words

Each generator set in a model of ZF has a group of reduced signed words,
with an internal carrier and multiplication graph satisfying a first-order
group predicate. Normal forms represent cancellation equivalence classes.
-/

namespace OAI.PartitionConsistency.InternalSignedWordGroup

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalWordCodes
open InternalWordFold InternalWordConcatenation InternalWordReduction InternalReducedWords
open InternalReducedProduct InternalSignedWordReduction InternalGroupTable InternalRewriteCongruence
open InternalInverseWords InternalInverseCancellation

variable {M : Type*} (E : M → M → Prop)

theorem exists_signedWordGroup (model : Models E ZF) (generators : M) :
    ∃ alphabet inverse w words reduced square op zero,
      SignedAlphabet E alphabet inverse generators ∧ Realize E ![w] (omega 0) ∧
      Realize E ![words, w, alphabet] (wordCodesSet 0 1 2) ∧ EmptyWord E w alphabet zero ∧
      (∀ x, E x reduced ↔ WordReduced E w alphabet inverse x) ∧
      Realize E ![reduced, square, op, zero] (groupTable 0 1 2 3) ∧
      ∀ a b r, StepValue E op a b r ↔ E a reduced ∧ E b reduced ∧
        ReducedProduct E w alphabet words inverse a b r := by
  obtain ⟨alphabet, inverse, w, words, _, signed, hW, hWords, _, _⟩ :=
    exists_signedWordReduction E model generators
  have hInv : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2) := by
    obtain ⟨_, _, _, _, _, _, into, _⟩ := signed
    exact into
  have symm (a b : M) (h : EdgeSpec E inverse a b) : EdgeSpec E inverse b a :=
    (signedInverse_involutive E signed h).1
  obtain ⟨zero, hZero, _⟩ := existsUnique_emptyWord (alphabet := alphabet) E model hW
  obtain ⟨product, step, reversal, graph, reversalMap, edges⟩ := exists_wordInverseGraph E model hW hWords hInv hZero
  have reverseOn := (realize_mapsTo E ![reversal, words, words] 0 1 2).mp reversalMap
  have inverses (x : M) (hx : E x words) : ∃ y, E y words ∧ ∀ xy yx,
      WordConcatenation E w alphabet words x y xy → WordConcatenation E w alphabet words y x yx →
      ReductionEqual E w alphabet words inverse xy zero ∧ ReductionEqual E w alphabet words inverse yx zero := by
    obtain ⟨y, edge, _⟩ := ((realize_functionOn E ![reversal, words] 0 1).mp reverseOn.1).2 x hx
    obtain ⟨_, hy, fold⟩ := (edges x y).mp edge
    exact ⟨y, hy, fun _ _ right left => wordInverse_cancels E model hW hWords hInv symm hZero graph hx fold right left⟩
  obtain ⟨reduced, square, op, group, reducedMembers, products⟩ :=
    exists_groupTable_of_wordInverses E model hW hWords hInv symm hZero inverses
  exact ⟨alphabet, inverse, w, words, reduced, square, op, zero, signed, hW, hWords, hZero,
    reducedMembers, (realize_groupTable E ![reduced, square, op, zero] 0 1 2 3).mpr group, products⟩

end OAI.PartitionConsistency.InternalSignedWordGroup
