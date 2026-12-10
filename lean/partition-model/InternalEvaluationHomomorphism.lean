import InternalGroupEvaluationProduct
import InternalReducedProduct

/-!
# The internal evaluation homomorphism on reduced words

The word fold into an internal group respects concatenation and
cancellation. Restricting its graph to reduced words therefore gives a
first-order group homomorphism for any supplied inverse-compatible
assignment of letter values.
-/

namespace OAI.PartitionConsistency.InternalEvaluationHomomorphism

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalReducedWords InternalWordReduction InternalWordFold InternalWordFoldLaws
open InternalWordMonoid InternalReducedProduct InternalRewriteCongruence InternalWordEvaluationLaws
open InternalGroupTable InternalGroupWordEvaluation InternalGroupEvaluationProduct

variable {M : Type*} (E : M → M → Prop)

def GroupHomomorphism (source target sourceOp targetOp zero unit graph : M) : Prop :=
  Realize E ![graph, source, target] (mapsTo 0 1 2) ∧ EdgeSpec E graph zero unit ∧
    ∀ x y z a b c, StepValue E sourceOp x y z → EdgeSpec E graph x a →
      EdgeSpec E graph y b → EdgeSpec E graph z c → StepValue E targetOp a b c

def groupHomomorphism {n : ℕ} (source target sourceOp targetOp zero unit graph : Fin n) : Formula n :=
  let respects : Formula 13 := (stepValue 2 7 8 9).imp ((edge 6 7 10).imp
    ((edge 6 8 11).imp ((edge 6 9 12).imp (stepValue 3 10 11 12))))
  rename ![source, target, sourceOp, targetOp, zero, unit, graph]
    ((mapsTo 6 0 1).conj ((edge 6 4 5).conj
      (.all (.all (.all (.all (.all (.all respects))))))) : Formula 7)

theorem realize_groupHomomorphism {n : ℕ} (v : Fin n → M)
    (source target sourceOp targetOp zero unit graph : Fin n) :
    Realize E v (groupHomomorphism source target sourceOp targetOp zero unit graph) ↔
      GroupHomomorphism E (v source) (v target) (v sourceOp) (v targetOp) (v zero) (v unit) (v graph) := by
  simp only [groupHomomorphism, GroupHomomorphism, Realize, realize_rename, realize_mapsTo,
    realize_edge, realize_stepValue]
  rfl

theorem exists_evaluationHomomorphism (model : Models E ZF)
    {w alphabet words inverse values reduced sourceOp zero carrier square op unit : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (inverseMap : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (symmetric : ∀ a b, EdgeSpec E inverse a b → EdgeSpec E inverse b a)
    (sourceZero : EmptyWord E w alphabet zero)
    (reducedMembers : ∀ x, E x reduced ↔ WordReduced E w alphabet inverse x)
    (sourceProduct : ∀ a b c, StepValue E sourceOp a b c →
      ReducedProduct E w alphabet words inverse a b c)
    (target : GroupTable E carrier square op unit)
    (assigned : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (oppositeValues : ∀ a b x y, EdgeSpec E inverse a b → EdgeSpec E values a x →
      EdgeSpec E values b y → StepValue E op x y unit) :
    ∃ graph, Realize E ![reduced, carrier, sourceOp, op, zero, unit, graph] (groupHomomorphism 0 1 2 3 4 5 6) ∧
      ∀ a x y, E x reduced → Realize E ![zero, a, x] (wordAppend 0 1 2) →
        EdgeSpec E values a y → EdgeSpec E graph x y := by
  obtain ⟨product, action, cart, maps, step⟩ := exists_groupLetterAction E model target assigned
  obtain ⟨eval, evalMaps, evalEdges⟩ := exists_wordFoldGraph E model omegaSpec cart maps target.1 wordsSpec
  have evalMap := (realize_mapsTo E ![eval, words, carrier] 0 1 2).mp evalMaps
  have evalOn := (realize_functionOn E ![eval, words] 0 1).mp evalMap.1
  have code := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have sub (x : M) (hx : E x reduced) : E x words :=
    (code x).mpr (wordReduced_code E ((reducedMembers x).mp hx))
  obtain ⟨graph, onReduced, edges⟩ := exists_graphRestriction E model evalMap.1 sub
  have zeroMem := (reducedMembers zero).mpr (emptyWord_reduced E sourceZero)
  have zeroEval : EdgeSpec E eval zero unit := by
    obtain ⟨y, hy, _⟩ := evalOn.2 zero (sub zero zeroMem)
    have fold := ((evalEdges zero y).mp hy).2.2
    obtain ⟨n, f, _, noLetters, pair, _⟩ := sourceZero
    have equal := wordFold_empty_value E noLetters pair fold
    exact equal ▸ hy
  refine ⟨graph, (realize_groupHomomorphism E _ 0 1 2 3 4 5 6).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (realize_mapsTo E ![graph, reduced, carrier] 0 1 2).mpr
      ⟨onReduced, fun x y hx he => evalMap.2 x y (sub x hx) ((edges x y).mp he).2⟩
  · exact (edges zero unit).mpr ⟨zeroMem, zeroEval⟩
  · intro x y z a b c mul fxa fyb fzc
    obtain ⟨xMem, edgeX⟩ := (edges x a).mp fxa
    obtain ⟨yMem, edgeY⟩ := (edges y b).mp fyb
    obtain ⟨zMem, edgeZ⟩ := (edges z c).mp fzc
    obtain ⟨raw, concat, reduction⟩ := sourceProduct x y z mul
    have rawMem := wordConcatenation_mem E concat
    have related := reductionEqual_word_reduction E model omegaSpec wordsSpec inverseMap symmetric rawMem reduction
    obtain ⟨c', foldRaw, foldReduced⟩ := wordFold_respects_reductionEqual E model omegaSpec wordsSpec
      cart maps target.1 (groupLetterAction_undo E target assigned oppositeValues step) related
    have evalReduced := (evalEdges z c').mpr ⟨sub z zMem, wordFold_mem E foldReduced, foldReduced⟩
    obtain ⟨_, _, unique⟩ := evalOn.2 z (sub z zMem)
    have eq := (unique c' evalReduced).trans (unique c edgeZ).symm
    exact eq ▸ wordFold_group_concat E model omegaSpec wordsSpec target assigned cart maps step
      (sub x xMem) (sub y yMem) ((evalEdges x a).mp edgeX).2.2 concat ((evalEdges y b).mp edgeY).2.2 foldRaw

  · intro letter code value hCode append assignedValue
    obtain ⟨y, hy, _⟩ := evalOn.2 code (sub code hCode)
    have hFold := ((evalEdges code y).mp hy).2.2
    have fromZero := wordFold_append_value E model omegaSpec cart maps target.1 append
      ((evalEdges zero unit).mp zeroEval).2.2 hFold
    obtain ⟨_, letterMem, v, hv, unitMul⟩ := (step _ _ _).mp fromZero
    have assignedMap := (realize_mapsTo E ![values, alphabet, carrier] 0 1 2).mp assigned
    obtain ⟨_, _, valueUnique⟩ := ((realize_functionOn E ![values, alphabet] 0 1).mp assignedMap.1).2 letter letterMem
    have valueEq := (valueUnique v hv).trans (valueUnique value assignedValue).symm
    subst v
    have valueMem := assignedMap.2 letter value letterMem assignedValue
    have targetSquare : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
      (realize_cartesian E _ 0 1 2).mpr ((realize_cartesian E ![square, carrier] 0 1 1).mp target.2.1)
    obtain ⟨_, _, productUnique⟩ := existsUnique_stepValue E model targetSquare target.2.2.1 target.1 valueMem
    have eq := (productUnique y ⟨wordFold_mem E hFold, unitMul⟩).trans
      (productUnique value ⟨valueMem, (target.2.2.2.2.1 value valueMem).1⟩).symm
    exact (edges code value).mpr ⟨hCode, eq ▸ hy⟩

end OAI.PartitionConsistency.InternalEvaluationHomomorphism
