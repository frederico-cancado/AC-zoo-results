import InternalWordFold

/-!
# Simulation of internal finite folds

An internal relation between two state spaces that relates the initial
states and is preserved by corresponding letter steps relates every pair of
states in the two runs. The induction is over the model's own omega.
-/

namespace OAI.PartitionConsistency.InternalWordFoldSimulation

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalGraphOperations
open InternalFiniteSets InternalOmegaInduction InternalOmegaBounds InternalOrdinalOrder InternalOrdinalBounds
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold

variable {M : Type*} (E : M → M → Prop)

/-- Corresponding positions in two finite runs remain related under a
step-preserving internal relation. -/
theorem wordRuns_simulate (model : Models E ZF)
    {w alphabet opA opB statesA statesB initialA initialB n word k traceA traceB relationGraph : M}
    (hOmega : Realize E ![w] (omega 0)) (hn : E n w)
    (hWord : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (hA : RunOn E opA statesA initialA n word k traceA)
    (hB : RunOn E opB statesB initialB n word k traceB)
    (base : EdgeSpec E relationGraph initialA initialB)
    (step : ∀ a b letter a' b', E a statesA → E b statesB → E letter alphabet →
      EdgeSpec E relationGraph a b → StepValue E opA a letter a' → StepValue E opB b letter b' →
      EdgeSpec E relationGraph a' b') :
    ∀ i, E i k → ∀ a b, EdgeSpec E traceA i a → EdgeSpec E traceB i b → EdgeSpec E relationGraph a b := by
  obtain ⟨j, hj, hSucc⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 n hn
  have hk : E k w := (successor_unique E model hA.1 hSucc).symm ▸ hj
  have ordW := omega_is_ordinal E model hOmega
  have ordK := ordinal_of_mem E model ordW hk
  have wordMap := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp hWord
  have wordTotal := ((realize_functionOn E ![word, n] 0 1).mp wordMap.1).2
  have aMap := (realize_mapsTo E ![traceA, k, statesA] 0 1 2).mp hA.2.1
  have bMap := (realize_mapsTo E ![traceB, k, statesB] 0 1 2).mp hB.2.1
  have aTotal := ((realize_functionOn E ![traceA, k] 0 1).mp aMap.1).2
  have bTotal := ((realize_functionOn E ![traceB, k] 0 1).mp bMap.1).2
  let invariant : Formula 5 := .all (.all ((Formula.mem 4 0).imp
    ((edge 1 4 5).imp ((edge 2 4 6).imp (edge 3 5 6)))))
  have calibrated (i : M) : Realize E (Fin.snoc (![k, traceA, traceB, relationGraph] : Fin 4 → M) i) invariant ↔
      ∀ a b, E i k → EdgeSpec E traceA i a → EdgeSpec E traceB i b → EdgeSpec E relationGraph a b := by
    simp [invariant, Realize, realize_edge, Fin.snoc, Fin.castPred, Fin.castLT]
  have all := omega_induction E model hOmega invariant ![k, traceA, traceB, relationGraph] (by
    intro i _ hi
    apply (calibrated i).mpr
    intro a b hiK ha hb
    obtain ⟨u, _, uniqueA⟩ := aTotal i hiK
    obtain ⟨v, _, uniqueB⟩ := bTotal i hiK
    have ea : a = initialA := (uniqueA a ha).trans (uniqueA initialA (hA.2.2.1 i hi)).symm
    have eb : b = initialB := (uniqueB b hb).trans (uniqueB initialB (hB.2.2.1 i hi)).symm
    exact ea.symm ▸ eb.symm ▸ base) (by
    intro i j _ _ hNext ih
    apply (calibrated j).mpr
    intro a' b' hjK ha' hb'
    have hiK := ordinal_transitive E ordK hjK ((hNext i).mpr (.inr rfl))
    have hiN : E i n := ((hA.1 i).mp hiK).elim id (fun eq => by
      subst n
      have eq := successor_unique E model hNext hA.1
      exact (mem_irrefl E model k (eq ▸ hjK)).elim)
    obtain ⟨a, ha, _⟩ := aTotal i hiK
    obtain ⟨b, hb, _⟩ := bTotal i hiK
    obtain ⟨letter, hl, _⟩ := wordTotal i hiN
    have related := (calibrated i).mp ih a b hiK ha hb
    exact step a b letter a' b' (aMap.2 i a hiK ha) (bMap.2 i b hiK hb)
      (wordMap.2 i letter hiN hl) related
      (hA.2.2.2 i j a letter a' hiN hNext ha hl ha')
      (hB.2.2.2 i j b letter b' hiN hNext hb hl hb'))
  intro i hi a b ha hb
  exact (calibrated i).mp (all i (ordinal_transitive E ordW hk hi)) a b hi ha hb

/-- The final values of two folds are related when their steps simulate. -/
theorem wordFold_simulate (model : Models E ZF)
    {w alphabet opA opB statesA statesB initialA initialB code resultA resultB relationGraph : M}
    (hOmega : Realize E ![w] (omega 0))
    (foldA : WordFold E w alphabet opA statesA initialA code resultA)
    (foldB : WordFold E w alphabet opB statesB initialB code resultB)
    (base : EdgeSpec E relationGraph initialA initialB)
    (step : ∀ a b letter a' b', E a statesA → E b statesB → E letter alphabet →
      EdgeSpec E relationGraph a b → StepValue E opA a letter a' → StepValue E opB b letter b' →
      EdgeSpec E relationGraph a' b') : EdgeSpec E relationGraph resultA resultB := by
  obtain ⟨n, word, traceA, runA, pairA, resultEdgeA⟩ := foldA
  obtain ⟨n', word', traceB, runB, pairB, resultEdgeB⟩ := foldB
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairA pairB
  obtain ⟨na, wa, k, hn, pair, wordMap, runA⟩ := runA
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairA pair
  obtain ⟨nb, wb, k', _, pair, _, runB⟩ := runB
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairA pair
  have eqK := successor_unique E model runB.1 runA.1
  subst k'
  have inK : E n k := (runA.1 n).mpr (.inr rfl)
  exact wordRuns_simulate E model hOmega hn wordMap runA runB base step n inK resultA resultB resultEdgeA resultEdgeB

end OAI.PartitionConsistency.InternalWordFoldSimulation
