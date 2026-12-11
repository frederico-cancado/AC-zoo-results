import InternalAlignedWordFolds
import InternalBasisNonzero
import InternalTranspositionInduction

/-! Convert linear-combination letters to scaled vector letters. -/

namespace OAI.PartitionConsistency.InternalCombinationReordering

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalZeroWordFold
open InternalGroupTable InternalLinearBasis InternalFunctionVectorSpace InternalAlignedWordFolds
open InternalEnumerationReordering InternalTranspositionInduction

variable {M : Type*} (E : M → M → Prop)

private def scaledLetter : Formula 3 :=
  .ex (.ex ((orderedPair 1 3 4).conj (stepValue 0 3 4 2)))

private theorem realize_scaledLetter (action letter value : M) :
    Realize E (Fin.snoc (Fin.snoc ![action] letter) value) scaledLetter ↔
      ∃ scalar vector, OrderedPairSpec E letter scalar vector ∧ StepValue E action scalar vector value := by
  simp [scaledLetter, Realize, realize_orderedPair, realize_stepValue]

/-- The scalar action determines an internal map from encoded scalar-vector
letters to their scaled vector values. -/
theorem exists_scaledLetterMap (model : Models E ZF)
    {scalars vectors product action alphabet : M}
    (alphabetCart : Realize E ![alphabet, scalars, vectors] (cartesian 0 1 2))
    (actionCart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2)) :
    ∃ letterMap, Realize E ![letterMap, alphabet, vectors] (mapsTo 0 1 2) ∧
      ∀ letter value, EdgeSpec E letterMap letter value ↔ E letter alphabet ∧
        ∃ scalar vector, OrderedPairSpec E letter scalar vector ∧ StepValue E action scalar vector value := by
  have actionInfo := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp actionMap
  have total (letter : M) (hl : E letter alphabet) : ∃! value,
      Realize E (Fin.snoc (Fin.snoc ![action] letter) value) scaledLetter := by
    obtain ⟨a, v, ha, hv, pair⟩ := ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp alphabetCart letter).mp hl
    obtain ⟨p, pp⟩ := orderedPair_exists E model a v
    have hp := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp actionCart p).mpr ⟨a, v, ha, hv, pp⟩
    obtain ⟨value, valueEdge, unique⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionInfo.1).2 p hp
    refine ⟨value, (realize_scaledLetter E action letter value).mpr ⟨a, v, pair, p, pp, valueEdge⟩, ?_⟩
    intro other h
    obtain ⟨a', v', pair', p', pp', edge'⟩ := (realize_scaledLetter E action letter other).mp h
    obtain ⟨ea, ev⟩ := orderedPair_injective E pair' pair
    subst a'
    subst v'
    have ep := orderedPair_unique E model pp' pp
    subst p'
    exact unique other edge'

  obtain ⟨letterMap, on, edges⟩ := exists_functionGraph E model scaledLetter ![action] alphabet total
  have spec (letter value : M) : EdgeSpec E letterMap letter value ↔ E letter alphabet ∧
      ∃ scalar vector, OrderedPairSpec E letter scalar vector ∧ StepValue E action scalar vector value :=
    (realize_edge E ![letterMap, letter, value] 0 1 2).symm.trans
      ((edges letter value).trans (and_congr_right fun _ => realize_scaledLetter E action letter value))
  have maps : Realize E ![letterMap, alphabet, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![letterMap, alphabet, vectors] 0 1 2).mpr ⟨on, ?_⟩
    intro letter value hl edge
    obtain ⟨_, a, v, pair, p, pp, he⟩ := (spec letter value).mp edge
    obtain ⟨a', v', ha, hv, pair'⟩ := ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp alphabetCart letter).mp hl
    obtain ⟨ea, ev⟩ := orderedPair_injective E pair pair'
    subst a
    subst v
    have hp := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp actionCart p).mpr ⟨a', v', ha, hv, pp⟩
    exact actionInfo.2 p value hp he
  exact ⟨letterMap, maps, spec⟩

private theorem step_deterministic (model : Models E ZF) {op domain a b x y : M}
    (on : Realize E ![op, domain] (functionOn 0 1))
    (left : StepValue E op a b x) (right : StepValue E op a b y) : x = y := by
  obtain ⟨p, pair, ex⟩ := left
  obtain ⟨q, pair', ey⟩ := right
  have pq := orderedPair_unique E model pair' pair
  subst q
  have hp := edge_mem_domain E on ex
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![op, domain] 0 1).mp on).2 p hp
  exact (unique x ex).trans (unique y ey).symm

/-- An aligned vector-addition fold of the scaled letters has the same
value as the original combination fold. -/
theorem combinationFold_eq_scaledFold (model : Models E ZF)
    {w scalars vectors square add zero product action alphabet evalProduct eval letterMap
      n letters scaled code scaledCode x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E vectors square add zero)
    (actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (letterSpec : ∀ letter value, EdgeSpec E letterMap letter value ↔ E letter alphabet ∧
      ∃ a v, OrderedPairSpec E letter a v ∧ StepValue E action a v value)
    (pair : OrderedPairSpec E code n letters) (scaledPair : OrderedPairSpec E scaledCode n scaled)
    (aligned : ∀ i letter value, E i n → EdgeSpec E letters i letter → EdgeSpec E scaled i value →
      EdgeSpec E letterMap letter value)
    (fold : WordFold E w alphabet eval vectors zero code x)
    (scaledFold : WordFold E w vectors add vectors zero scaledCode y) : x = y := by
  let identity : Formula 2 := Formula.equal 0 1
  obtain ⟨idGraph, _, idEdges⟩ := exists_functionGraph E model identity Fin.elim0 vectors (by
    intro x _
    exact ⟨x, rfl, fun y h => h.symm⟩)
  have idSpec (a b : M) : EdgeSpec E idGraph a b ↔ E a vectors ∧ a = b := by
    have meaning : Realize E (Fin.snoc (Fin.snoc Fin.elim0 a) b) identity ↔ a = b := by rfl
    exact (realize_edge E ![idGraph, a, b] 0 1 2).symm.trans
      ((idEdges a b).trans (and_congr_right fun _ => meaning))
  have related := wordFold_simulate_aligned E model omegaSpec pair scaledPair fold scaledFold
    (EdgeSpec E letterMap) aligned ((idSpec zero zero).mpr ⟨group.1, rfl⟩) (by
      intro a b letter value a' b' ha hb hl hv image hab stepA stepB
      have eq := ((idSpec a b).mp hab).2
      subst b
      obtain ⟨_, s, v, pairL, actionL⟩ := (letterSpec letter value).mp image
      obtain ⟨_, _, s', v', scaled', pairL', actionL', addition⟩ := (setup.2.2.2 a letter a').mp stepA
      obtain ⟨es, ev⟩ := orderedPair_injective E pairL' pairL
      subst s'
      subst v'
      have sameScaled := step_deterministic E model ((realize_mapsTo E ![action, product, vectors] 0 1 2).mp actionMap).1 actionL' actionL
      subst scaled'
      have sameResult := step_deterministic E model ((realize_mapsTo E ![add, square, vectors] 0 1 2).mp group.2.2.1).1 addition stepB
      have resultIn : E a' vectors := by
        obtain ⟨p, ordered, edge⟩ := addition
        have hp := edge_mem_domain E ((realize_mapsTo E ![add, square, vectors] 0 1 2).mp group.2.2.1).1 edge
        exact ((realize_mapsTo E ![add, square, vectors] 0 1 2).mp group.2.2.1).2 p a' hp edge
      exact (idSpec a' b').mpr ⟨resultIn, sameResult⟩)
  exact ((idSpec x y).mp related).2

/-- Reordering encoded scalar-vector letters preserves the value of their
linear-combination fold. -/
theorem combinationFold_reordering_invariant (model : Models E ZF)
    {w scalars vectors square add zero product action alphabet evalProduct eval left right x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E vectors square add zero)
    (comm : ∀ a b ab ba, E a vectors → E b vectors → StepValue E add a b ab → StepValue E add b a ba → ab = ba)
    (actionCart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (reorder : WordReordering E w alphabet left right)
    (leftFold : WordFold E w alphabet eval vectors zero left x)
    (rightFold : WordFold E w alphabet eval vectors zero right y) : x = y := by
  obtain ⟨n, m, f, g, reindex, hn, hm, pairL, pairR, fMap, gMap, reInj, reSurj, matchTags⟩ := reorder
  obtain ⟨letterMap, letterMapSpec, letterSpec⟩ := exists_scaledLetterMap E model setup.1 actionCart actionMap
  obtain ⟨fScaled, fScaledMap, fEdges⟩ := exists_composition E model fMap letterMapSpec
  obtain ⟨gScaled, gScaledMap, gEdges⟩ := exists_composition E model gMap letterMapSpec
  obtain ⟨leftScaled, leftScaledPair⟩ := orderedPair_exists E model n fScaled
  obtain ⟨rightScaled, rightScaledPair⟩ := orderedPair_exists E model m gScaled
  have leftCode : Realize E ![w, vectors, leftScaled] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, vectors, leftScaled] 0 1 2).mpr ⟨n, hn, fScaled, fScaledMap, leftScaledPair⟩
  have rightCode : Realize E ![w, vectors, rightScaled] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, vectors, rightScaled] 0 1 2).mpr ⟨m, hm, gScaled, gScaledMap, rightScaledPair⟩
  have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp group.2.1)
  obtain ⟨a, ⟨_, fa⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 leftCode
  obtain ⟨b, ⟨_, gb⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 rightCode
  have fa' := (realize_wordFold E ![w, vectors, add, vectors, zero, leftScaled, a] 0 1 2 3 4 5 6).mp fa
  have gb' := (realize_wordFold E ![w, vectors, add, vectors, zero, rightScaled, b] 0 1 2 3 4 5 6).mp gb
  have alignedL (i letter value : M) (hi : E i n) (fl : EdgeSpec E f i letter)
      (fv : EdgeSpec E fScaled i value) : EdgeSpec E letterMap letter value := by
    obtain ⟨_, letter', fl', lv⟩ := (fEdges i value).mp fv
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![f, n] 0 1).mp
      ((realize_mapsTo E ![f, n, alphabet] 0 1 2).mp fMap).1).2 i hi
    have eq := (unique letter' fl').trans (unique letter fl).symm
    exact eq ▸ lv
  have alignedR (i letter value : M) (hi : E i m) (gl : EdgeSpec E g i letter)
      (gv : EdgeSpec E gScaled i value) : EdgeSpec E letterMap letter value := by
    obtain ⟨_, letter', gl', lv⟩ := (gEdges i value).mp gv
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![g, m] 0 1).mp
      ((realize_mapsTo E ![g, m, alphabet] 0 1 2).mp gMap).1).2 i hi
    have eq := (unique letter' gl').trans (unique letter gl).symm
    exact eq ▸ lv
  have xEq := combinationFold_eq_scaledFold E model omegaSpec group actionMap setup letterSpec
    pairL leftScaledPair alignedL leftFold fa'
  have yEq := combinationFold_eq_scaledFold E model omegaSpec group actionMap setup letterSpec
    pairR rightScaledPair alignedR rightFold gb'
  have reMap := (realize_mapsTo E ![reindex, n, m] 0 1 2).mp
    ((realize_injection E ![reindex, n, m] 0 1 2).mp reInj).1
  have scaledReorder : WordReordering E w vectors leftScaled rightScaled := by
    refine ⟨n, m, fScaled, gScaled, reindex, hn, hm, leftScaledPair, rightScaledPair,
      fScaledMap, gScaledMap, reInj, reSurj, ?_⟩
    intro i j value re fv
    have hi := edge_mem_domain E reMap.1 re
    have hj := reMap.2 i j hi re
    obtain ⟨_, letter, fl, lv⟩ := (fEdges i value).mp fv
    exact (gEdges j value).mpr ⟨hj, letter, matchTags i j letter re fl, lv⟩
  exact xEq.trans ((wordFold_reordering_invariant E model omegaSpec group comm
    leftScaled rightScaled a b scaledReorder fa' gb').trans yEq.symm)

#print axioms combinationFold_reordering_invariant

#print axioms combinationFold_eq_scaledFold

#print axioms exists_scaledLetterMap

end OAI.PartitionConsistency.InternalCombinationReordering
