import InternalZeroWordFold
import InternalGroupEvaluationProduct

/-!
# Local commutation of finite folds

In an internal commutative group, swapping two consecutive final letters
does not change the fold. Equal fold values remain equal after appending the
same letter. Full permutation invariance is a separate obligation.
-/

namespace OAI.PartitionConsistency.InternalCommutativeFold

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordFold InternalWordFoldLaws
open InternalGroupTable InternalZeroWordFold
open InternalWordConcatenation InternalWordMonoid InternalGroupEvaluationProduct InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

/-- Appending the same letter to two words with equal fold values preserves
equality of their folds. -/
theorem wordFold_append_congr (model : Models E ZF)
    {w carrier square op zero before before' letter after after' value left right : M}
    (hOmega : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (letterIn : E letter carrier)
    (append : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (append' : Realize E ![before', letter, after'] (wordAppend 0 1 2))
    (beforeFold : WordFold E w carrier op carrier zero before value)
    (beforeFold' : WordFold E w carrier op carrier zero before' value)
    (afterFold : WordFold E w carrier op carrier zero after left)
    (afterFold' : WordFold E w carrier op carrier zero after' right) : left = right := by
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have leftStep := wordFold_append_value E model hOmega cart group.2.2.1 group.1 append beforeFold afterFold
  have rightStep := wordFold_append_value E model hOmega cart group.2.2.1 group.1 append' beforeFold' afterFold'
  obtain ⟨out, _, unique⟩ := existsUnique_stepValue E model cart group.2.2.1 (wordFold_result_mem E beforeFold) letterIn
  exact (unique left ⟨wordFold_result_mem E afterFold, leftStep⟩).trans
    (unique right ⟨wordFold_result_mem E afterFold', rightStep⟩).symm

/-- Swapping two adjacent final letters preserves the fold in a commutative
internal group. -/
theorem wordFold_swap_lastTwo (model : Models E ZF)
    {w carrier square op zero before a b afterA afterB wordAB wordBA start vA vB resultAB resultBA : M}
    (hOmega : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ x y xy yx, E x carrier → E y carrier →
      StepValue E op x y xy → StepValue E op y x yx → xy = yx)
    (ha : E a carrier) (hb : E b carrier)
    (appA : Realize E ![before, a, afterA] (wordAppend 0 1 2))
    (appB : Realize E ![before, b, afterB] (wordAppend 0 1 2))
    (appAB : Realize E ![afterA, b, wordAB] (wordAppend 0 1 2))
    (appBA : Realize E ![afterB, a, wordBA] (wordAppend 0 1 2))
    (foldBefore : WordFold E w carrier op carrier zero before start)
    (foldA : WordFold E w carrier op carrier zero afterA vA)
    (foldB : WordFold E w carrier op carrier zero afterB vB)
    (foldAB : WordFold E w carrier op carrier zero wordAB resultAB)
    (foldBA : WordFold E w carrier op carrier zero wordBA resultBA) : resultAB = resultBA := by
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have startIn := wordFold_result_mem E foldBefore
  have aStep := wordFold_append_value E model hOmega cart group.2.2.1 group.1 appA foldBefore foldA
  have bStep := wordFold_append_value E model hOmega cart group.2.2.1 group.1 appB foldBefore foldB
  have abStep := wordFold_append_value E model hOmega cart group.2.2.1 group.1 appAB foldA foldAB
  have baStep := wordFold_append_value E model hOmega cart group.2.2.1 group.1 appBA foldB foldBA
  obtain ⟨ab, ⟨abIn, hab⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 ha hb
  obtain ⟨ba, ⟨_, hba⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 hb ha
  have same := comm a b ab ba ha hb hab hba
  subst ba
  obtain ⟨combined, ⟨_, hCombined⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 startIn abIn
  have leftEq := group.2.2.2.1 start a b vA ab resultAB combined startIn ha hb aStep hab abStep hCombined
  have rightEq := group.2.2.2.1 start b a vB ab resultBA combined startIn hb ha bStep hba baStep hCombined
  exact leftEq.trans rightEq.symm

/-- Equal group-fold values remain equal after concatenating the same internal
suffix. This works for noncommutative groups as well. -/
theorem wordFold_concat_right_congr (model : Models E ZF)
    {w carrier words square op zero left left' suffix result result' value suffixValue out out' : M}
    (hOmega : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, carrier] (wordCodesSet 0 1 2))
    (group : GroupTable E carrier square op zero)
    (leftIn : E left words) (left'In : E left' words) (suffixIn : E suffix words)
    (leftFold : WordFold E w carrier op carrier zero left value)
    (leftFold' : WordFold E w carrier op carrier zero left' value)
    (suffixFold : WordFold E w carrier op carrier zero suffix suffixValue)
    (concat : WordConcatenation E w carrier words left suffix result)
    (concat' : WordConcatenation E w carrier words left' suffix result')
    (resultFold : WordFold E w carrier op carrier zero result out)
    (resultFold' : WordFold E w carrier op carrier zero result' out') : out = out' := by
  let identity : Formula 2 := Formula.equal 0 1
  obtain ⟨idGraph, idFunction, idEdges⟩ := exists_functionGraph E model identity Fin.elim0 carrier (by
    intro x _
    exact ⟨x, rfl, fun y h => h.symm⟩)
  have idSpec (x y : M) : EdgeSpec E idGraph x y ↔ E x carrier ∧ x = y := by
    have meaning : Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) identity ↔ x = y := by rfl
    exact (realize_edge E ![idGraph, x, y] 0 1 2).symm.trans
      ((idEdges x y).trans (and_congr_right fun _ => meaning))
  have idMap : Realize E ![idGraph, carrier, carrier] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![idGraph, carrier, carrier] 0 1 2).mpr
      ⟨idFunction, fun x y hx edge => ((idSpec x y).mp edge).2 ▸ hx⟩
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have action (state letter result : M) : StepValue E op state letter result ↔
      E state carrier ∧ E letter carrier ∧ ∃ v, EdgeSpec E idGraph letter v ∧ StepValue E op state v result := by
    constructor
    · intro step
      obtain ⟨pair, pairSpec, pairEdge⟩ := step
      have map := (realize_mapsTo E ![op, square, carrier] 0 1 2).mp group.2.2.1
      have pairIn := edge_mem_domain E map.1 pairEdge
      obtain ⟨x, y, hx, hy, pair'⟩ := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp cart pair).mp pairIn
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairSpec pair'
      exact ⟨hx, hy, letter, (idSpec letter letter).mpr ⟨hy, rfl⟩, pair, pairSpec, pairEdge⟩
    · rintro ⟨_, _, v, edge, step⟩
      have eq := ((idSpec letter v).mp edge).2
      exact eq ▸ step
  have leftStep := wordFold_group_concat E model hOmega wordsSpec group idMap cart group.2.2.1 action
    leftIn suffixIn leftFold concat suffixFold resultFold
  have rightStep := wordFold_group_concat E model hOmega wordsSpec group idMap cart group.2.2.1 action
    left'In suffixIn leftFold' concat' suffixFold resultFold'
  obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart group.2.2.1
    (wordFold_result_mem E leftFold) (wordFold_result_mem E suffixFold)
  exact (unique out ⟨wordFold_result_mem E resultFold, leftStep⟩).trans
    (unique out' ⟨wordFold_result_mem E resultFold', rightStep⟩).symm

/-- In a commutative internal group, exchanging two entire finite word blocks
preserves the fold. This does not assume an adjacent-swap chain. -/
theorem wordFold_concat_comm (model : Models E ZF)
    {w carrier words square op zero left right lr rl leftValue rightValue out out' : M}
    (hOmega : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, carrier] (wordCodesSet 0 1 2))
    (group : GroupTable E carrier square op zero)
    (comm : ∀ x y xy yx, E x carrier → E y carrier →
      StepValue E op x y xy → StepValue E op y x yx → xy = yx)
    (leftIn : E left words) (rightIn : E right words)
    (leftFold : WordFold E w carrier op carrier zero left leftValue)
    (rightFold : WordFold E w carrier op carrier zero right rightValue)
    (concatLR : WordConcatenation E w carrier words left right lr)
    (concatRL : WordConcatenation E w carrier words right left rl)
    (foldLR : WordFold E w carrier op carrier zero lr out)
    (foldRL : WordFold E w carrier op carrier zero rl out') : out = out' := by
  let identity : Formula 2 := Formula.equal 0 1
  obtain ⟨idGraph, idFunction, idEdges⟩ := exists_functionGraph E model identity Fin.elim0 carrier (by
    intro x _
    exact ⟨x, rfl, fun y h => h.symm⟩)
  have idSpec (x y : M) : EdgeSpec E idGraph x y ↔ E x carrier ∧ x = y := by
    have meaning : Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) identity ↔ x = y := by rfl
    exact (realize_edge E ![idGraph, x, y] 0 1 2).symm.trans
      ((idEdges x y).trans (and_congr_right fun _ => meaning))
  have idMap : Realize E ![idGraph, carrier, carrier] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![idGraph, carrier, carrier] 0 1 2).mpr
      ⟨idFunction, fun x y hx edge => ((idSpec x y).mp edge).2 ▸ hx⟩
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have action (state letter result : M) : StepValue E op state letter result ↔
      E state carrier ∧ E letter carrier ∧ ∃ v, EdgeSpec E idGraph letter v ∧ StepValue E op state v result := by
    constructor
    · intro step
      obtain ⟨pair, pairSpec, pairEdge⟩ := step
      have map := (realize_mapsTo E ![op, square, carrier] 0 1 2).mp group.2.2.1
      have pairIn := edge_mem_domain E map.1 pairEdge
      obtain ⟨x, y, hx, hy, pair'⟩ := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp cart pair).mp pairIn
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairSpec pair'
      exact ⟨hx, hy, letter, (idSpec letter letter).mpr ⟨hy, rfl⟩, pair, pairSpec, pairEdge⟩
    · rintro ⟨_, _, v, edge, step⟩
      have eq := ((idSpec letter v).mp edge).2
      exact eq ▸ step
  have lrStep := wordFold_group_concat E model hOmega wordsSpec group idMap cart group.2.2.1 action
    leftIn rightIn leftFold concatLR rightFold foldLR
  have rlStep := wordFold_group_concat E model hOmega wordsSpec group idMap cart group.2.2.1 action
    rightIn leftIn rightFold concatRL leftFold foldRL
  exact comm leftValue rightValue out out' (wordFold_result_mem E leftFold)
    (wordFold_result_mem E rightFold) lrStep rlStep

/-- Swapping adjacent letters inside a word, with an arbitrary common suffix,
preserves its fold in a commutative internal group. -/
theorem wordFold_swap_with_suffix (model : Models E ZF)
    {w carrier words square op zero before a b afterA afterB wordAB wordBA suffix
      totalAB totalBA start vA vB resultAB resultBA suffixValue out out' : M}
    (hOmega : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, carrier] (wordCodesSet 0 1 2))
    (group : GroupTable E carrier square op zero)
    (comm : ∀ x y xy yx, E x carrier → E y carrier →
      StepValue E op x y xy → StepValue E op y x yx → xy = yx)
    (ha : E a carrier) (hb : E b carrier)
    (appA : Realize E ![before, a, afterA] (wordAppend 0 1 2))
    (appB : Realize E ![before, b, afterB] (wordAppend 0 1 2))
    (appAB : Realize E ![afterA, b, wordAB] (wordAppend 0 1 2))
    (appBA : Realize E ![afterB, a, wordBA] (wordAppend 0 1 2))
    (foldBefore : WordFold E w carrier op carrier zero before start)
    (foldA : WordFold E w carrier op carrier zero afterA vA)
    (foldB : WordFold E w carrier op carrier zero afterB vB)
    (foldAB : WordFold E w carrier op carrier zero wordAB resultAB)
    (foldBA : WordFold E w carrier op carrier zero wordBA resultBA)
    (wordABIn : E wordAB words) (wordBAIn : E wordBA words) (suffixIn : E suffix words)
    (concatAB : WordConcatenation E w carrier words wordAB suffix totalAB)
    (concatBA : WordConcatenation E w carrier words wordBA suffix totalBA)
    (suffixFold : WordFold E w carrier op carrier zero suffix suffixValue)
    (totalABFold : WordFold E w carrier op carrier zero totalAB out)
    (totalBAFold : WordFold E w carrier op carrier zero totalBA out') : out = out' := by
  have same := wordFold_swap_lastTwo E model hOmega group comm ha hb appA appB appAB appBA
    foldBefore foldA foldB foldAB foldBA
  subst resultBA
  exact wordFold_concat_right_congr E model hOmega wordsSpec group wordABIn wordBAIn suffixIn
    foldAB foldBA suffixFold concatAB concatBA totalABFold totalBAFold

#print axioms wordFold_concat_comm

end OAI.PartitionConsistency.InternalCommutativeFold
