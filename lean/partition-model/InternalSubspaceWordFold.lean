import InternalWordFoldInvariant
import InternalSubspaceVectorSpace
import InternalLinearBasis

/-! Transporting finite word folds to and from an internal subspace. -/

namespace OAI.PartitionConsistency.InternalSubspaceWordFold

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordCodes InternalWordFold InternalWordFoldInvariant InternalSubspaceCosets
open InternalLinearBasis InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

/-- An ambient fold whose letters preserve a definable subspace can be
reused verbatim as a fold for the inherited transition. -/
theorem wordFold_restrict_states (model : Models E ZF)
    {w alphabet smallAlphabet op smallOp states small initial code result : M}
    (omegaSpec : Realize E ![w] (omega 0)) (initialIn : E initial small)
    (closure : ∀ state letter next, E state small → E letter smallAlphabet →
      StepValue E op state letter next → E next small)
    (back : ∀ state letter next, E state small → E letter smallAlphabet →
      StepValue E op state letter next → StepValue E smallOp state letter next)
    (wordSmall : ∃ n word, OrderedPairSpec E code n word ∧ Realize E ![word, n, smallAlphabet] (mapsTo 0 1 2))
    (fold : WordFold E w alphabet op states initial code result) :
    WordFold E w smallAlphabet smallOp small initial code result := by
  obtain ⟨wantedN, wantedWord, wantedPair, smallWordMap⟩ := wordSmall
  obtain ⟨n, word, trace, run, codePair, final⟩ := fold
  obtain ⟨sameN, sameWord⟩ := orderedPair_injective E codePair wantedPair
  subst n; subst word
  obtain ⟨n, word, k, hn, runPair, wordMap, runOn⟩ := run
  obtain ⟨sameN, sameWord⟩ := orderedPair_injective E runPair wantedPair
  subst n; subst word
  have smallWordInfo := (realize_mapsTo E ![wantedWord, wantedN, smallAlphabet] 0 1 2).mp smallWordMap
  let invariant : Formula 2 := Formula.mem 1 0
  have onSmall : ∀ i, E i k → ∀ state, EdgeSpec E trace i state → E state small := by
    intro i hi state edge
    exact wordRun_preserves_formula E model invariant ![small] omegaSpec hn wordMap runOn initialIn (by
      intro j state letter next hj _ wordEdge stateIn step
      have letterIn := smallWordInfo.2 j letter hj wordEdge
      exact closure state letter next stateIn letterIn step) i hi state edge
  have traceInfo := (realize_mapsTo E ![trace, k, states] 0 1 2).mp runOn.2.1
  have traceSmall : Realize E ![trace, k, small] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![trace, k, small] 0 1 2).mpr
      ⟨traceInfo.1, fun i state hi edge => onSmall i hi state edge⟩
  have smallRun : RunOn E smallOp small initial wantedN wantedWord k trace := by
    refine ⟨runOn.1, traceSmall, runOn.2.2.1, ?_⟩
    intro i j state letter next hi hj stateEdge wordEdge nextEdge
    have stateIn := onSmall i ((runOn.1 i).mpr (.inl hi)) state stateEdge
    exact back state letter next stateIn (smallWordInfo.2 i letter hi wordEdge)
      (runOn.2.2.2 i j state letter next hi hj stateEdge wordEdge nextEdge)
  exact ⟨wantedN, wantedWord, trace, ⟨wantedN, wantedWord, k, hn, wantedPair, smallWordMap, smallRun⟩,
    wantedPair, final⟩

/-- A fold in a subspace is an ambient fold when its letters and transitions
are valid in the ambient space. -/
theorem wordFold_extend_states
    {w alphabet smallAlphabet op smallOp states small initial code result : M}
    (smallSub : ∀ x, E x small → E x states)
    (letterSub : ∀ a, E a smallAlphabet → E a alphabet)
    (forward : ∀ state letter next, StepValue E smallOp state letter next → StepValue E op state letter next)
    (fold : WordFold E w smallAlphabet smallOp small initial code result) :
    WordFold E w alphabet op states initial code result := by
  obtain ⟨n, word, trace, ⟨n', word', k, hn, p, wm, run⟩, pair, final⟩ := fold
  obtain ⟨eqN, eqW⟩ := orderedPair_injective E p pair
  subst n'; subst word'
  have wordInfo := (realize_mapsTo E ![word, n, smallAlphabet] 0 1 2).mp wm
  have wordLarge : Realize E ![word, n, alphabet] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![word, n, alphabet] 0 1 2).mpr
      ⟨wordInfo.1, fun i letter hi edge => letterSub letter (wordInfo.2 i letter hi edge)⟩
  have traceInfo := (realize_mapsTo E ![trace, k, small] 0 1 2).mp run.2.1
  have traceLarge : Realize E ![trace, k, states] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![trace, k, states] 0 1 2).mpr
      ⟨traceInfo.1, fun i state hi edge => smallSub state (traceInfo.2 i state hi edge)⟩
  have largeRun : RunOn E op states initial n word k trace := by
    refine ⟨run.1, traceLarge, run.2.2.1, ?_⟩
    intro i j state letter next hi hj hs hl he
    exact forward state letter next (run.2.2.2 i j state letter next hi hj hs hl he)
  exact ⟨n, word, trace, ⟨n, word, k, hn, pair, wordLarge, largeRun⟩, pair, final⟩

/-- A combination of basis elements contained in a smaller vector carrier
uses letters from its scalar-vector alphabet, with the same code. -/
theorem combination_change_alphabet (_model : Models E ZF)
    {w scalars basis alphabet newAlphabet newVectors code coefficients : M}
    (newCart : Realize E ![newAlphabet, scalars, newVectors] (cartesian 0 1 2))
    (basisSub : ∀ v, E v basis → E v newVectors)
    (combination : Combination E w scalars basis alphabet code coefficients) :
    Combination E w scalars basis newAlphabet code coefficients := by
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩ := combination
  have coeffInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have tagInfo := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp
    ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have wordInfo := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap
  have newWord : Realize E ![word, n, newAlphabet] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![word, n, newAlphabet] 0 1 2).mpr ⟨wordInfo.1, ?_⟩
    intro i letter hi edge
    obtain ⟨a, v, other, ca, tv, oe, op⟩ := terms i hi
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![word, n] 0 1).mp wordInfo.1).2 i hi
    have same := (unique other oe).trans (unique letter edge).symm
    subst other
    exact ((realize_cartesian E ![newAlphabet, scalars, newVectors] 0 1 2).mp newCart letter).mpr
      ⟨a, v, coeffInfo.2 i a hi ca, basisSub v (tagInfo.2 i v hi tv), op⟩
  exact ⟨n, tags, word, hn, coeffMap, tagsInj, newWord, pair, terms⟩

/-- An inherited combination step is also an ambient step. -/
theorem inheritedCombinationStep_forward
    {scalars vectors add zero action small smallAdd smallAction alphabet smallAlphabet evalProduct eval smallEvalProduct smallEval
      state letter next : M}
    (sub : SubspaceClosure E scalars vectors add zero action small)
    (ambientSetup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (smallSetup : CombinationSetup E scalars small smallAdd smallAction smallAlphabet smallEvalProduct smallEval)
    (addForward : ∀ x y z, StepValue E smallAdd x y z → StepValue E add x y z)
    (actionForward : ∀ a x y, StepValue E smallAction a x y → StepValue E action a x y)
    (step : StepValue E smallEval state letter next) : StepValue E eval state letter next := by
  obtain ⟨stateIn, letterIn, a, v, scaled, pair, scale, sum⟩ := (smallSetup.2.2.2 state letter next).mp step
  obtain ⟨a', v', ha, hv, letterPair⟩ :=
    ((realize_cartesian E ![smallAlphabet, scalars, small] 0 1 2).mp smallSetup.1 letter).mp letterIn
  obtain ⟨sameA, sameV⟩ := orderedPair_injective E letterPair pair
  subst a'; subst v'
  have letterAmbient := ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp ambientSetup.1 letter).mpr
    ⟨a, v, ha, sub.subset v hv, pair⟩
  exact (ambientSetup.2.2.2 state letter next).mpr
    ⟨sub.subset state stateIn, letterAmbient, a, v, scaled, pair, actionForward a v scaled scale,
      addForward state scaled next sum⟩

/-- An ambient combination step with a subspace state and subspace letter
stays in the subspace and is an inherited step. -/
theorem inheritedCombinationStep_back
    {scalars vectors add zero action small smallAdd smallAction alphabet smallAlphabet evalProduct eval smallEvalProduct smallEval
      state letter next : M}
    (sub : SubspaceClosure E scalars vectors add zero action small)
    (ambientSetup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (smallSetup : CombinationSetup E scalars small smallAdd smallAction smallAlphabet smallEvalProduct smallEval)
    (addBack : ∀ x y z, E x small → E y small → StepValue E add x y z → StepValue E smallAdd x y z)
    (actionBack : ∀ a x y, E a scalars → E x small → StepValue E action a x y → StepValue E smallAction a x y)
    (stateIn : E state small) (letterIn : E letter smallAlphabet)
    (step : StepValue E eval state letter next) : E next small ∧ StepValue E smallEval state letter next := by
  obtain ⟨_, _, a, v, scaled, pair, scale, sum⟩ := (ambientSetup.2.2.2 state letter next).mp step
  obtain ⟨a', v', ha, hv, letterPair⟩ :=
    ((realize_cartesian E ![smallAlphabet, scalars, small] 0 1 2).mp smallSetup.1 letter).mp letterIn
  obtain ⟨sameA, sameV⟩ := orderedPair_injective E letterPair pair
  subst a'; subst v'
  have scaledIn := sub.scaleClosed a v scaled ha hv scale
  exact ⟨sub.addClosed state scaled next stateIn scaledIn sum,
    (smallSetup.2.2.2 state letter next).mpr
      ⟨stateIn, letterIn, a, v, scaled, pair, actionBack a v scaled ha hv scale,
        addBack state scaled next stateIn scaledIn sum⟩⟩

/-- A finite linear combination of subspace vectors has the same code,
coefficients, and value with ambient and inherited operations. -/
theorem combinationFold_ambient_iff_inherited (model : Models E ZF)
    {w scalars vectors add zero action small smallAdd smallAction alphabet smallAlphabet evalProduct eval smallEvalProduct smallEval
      basis code coefficients result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (sub : SubspaceClosure E scalars vectors add zero action small)
    (ambientSetup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (smallSetup : CombinationSetup E scalars small smallAdd smallAction smallAlphabet smallEvalProduct smallEval)
    (addForward : ∀ x y z, StepValue E smallAdd x y z → StepValue E add x y z)
    (addBack : ∀ x y z, E x small → E y small → StepValue E add x y z → StepValue E smallAdd x y z)
    (actionForward : ∀ a x y, StepValue E smallAction a x y → StepValue E action a x y)
    (actionBack : ∀ a x y, E a scalars → E x small → StepValue E action a x y → StepValue E smallAction a x y)
    (basisSub : ∀ v, E v basis → E v small) :
    (Combination E w scalars basis alphabet code coefficients ∧ WordFold E w alphabet eval vectors zero code result) ↔
      (Combination E w scalars basis smallAlphabet code coefficients ∧ WordFold E w smallAlphabet smallEval small zero code result) := by
  have letterSub (letter : M) (h : E letter smallAlphabet) : E letter alphabet := by
    obtain ⟨a, v, ha, hv, pair⟩ :=
      ((realize_cartesian E ![smallAlphabet, scalars, small] 0 1 2).mp smallSetup.1 letter).mp h
    exact ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp ambientSetup.1 letter).mpr
      ⟨a, v, ha, sub.subset v hv, pair⟩
  constructor
  · rintro ⟨comb, fold⟩
    have smallComb := combination_change_alphabet E model smallSetup.1 basisSub comb
    obtain ⟨n, tags, word, hn, cm, ti, wm, pair, terms⟩ := smallComb
    have rebuilt : Combination E w scalars basis smallAlphabet code coefficients :=
      ⟨n, tags, word, hn, cm, ti, wm, pair, terms⟩
    have smallFold := wordFold_restrict_states E model omegaSpec sub.zeroIn
      (fun state letter next hs hl step =>
        (inheritedCombinationStep_back E sub ambientSetup smallSetup addBack actionBack hs hl step).1)
      (fun state letter next hs hl step =>
        (inheritedCombinationStep_back E sub ambientSetup smallSetup addBack actionBack hs hl step).2)
      ⟨n, word, pair, wm⟩ fold
    exact ⟨rebuilt, smallFold⟩
  · rintro ⟨comb, fold⟩
    have ambientComb := combination_change_alphabet E model ambientSetup.1
      (fun v hv => sub.subset v (basisSub v hv)) comb
    have ambientFold := wordFold_extend_states E sub.subset letterSub
      (fun state letter next step => inheritedCombinationStep_forward E sub ambientSetup smallSetup addForward actionForward step) fold
    exact ⟨ambientComb, ambientFold⟩

#print axioms combinationFold_ambient_iff_inherited

#print axioms inheritedCombinationStep_forward
#print axioms inheritedCombinationStep_back

#print axioms combination_change_alphabet

#print axioms wordFold_restrict_states
#print axioms wordFold_extend_states

end OAI.PartitionConsistency.InternalSubspaceWordFold
