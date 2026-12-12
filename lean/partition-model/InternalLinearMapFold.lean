import InternalLinearMapZero
import InternalAlignedWordFolds

/-! Internal linear maps preserve finite linear-combination folds. -/

namespace OAI.PartitionConsistency.InternalLinearMapFold

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFields InternalLinearBasis InternalProjectionLinearity
open InternalLinearMapZero InternalAlignedWordFolds

variable {M : Type*} (E : M → M → Prop)

/-- Aligned finite linear combinations with the same coefficients and
corresponding mapped vectors have corresponding values. -/
theorem linearMap_preserves_alignedFold (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval operator n wordA wordB codeA codeB resultA resultB : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (pairA : OrderedPairSpec E codeA n wordA) (pairB : OrderedPairSpec E codeB n wordB)
    (foldA : WordFold E w alphabet eval vectors zero codeA resultA)
    (foldB : WordFold E w alphabet eval vectors zero codeB resultB)
    (aligned : ∀ i la lb, E i n → EdgeSpec E wordA i la → EdgeSpec E wordB i lb →
      ∃ scalar v u, OrderedPairSpec E la scalar v ∧ OrderedPairSpec E lb scalar u ∧ EdgeSpec E operator v u) :
    EdgeSpec E operator resultA resultB := by
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  have actionInfo := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  have evalInfo := (realize_mapsTo E ![eval, evalProduct, vectors] 0 1 2).mp setup.2.2.1
  have actionOut (scalar v r : M) (hs : E scalar scalars) (hv : E v vectors)
      (step : StepValue E action scalar v r) : E r vectors := by
    obtain ⟨pair, ordered, edge⟩ := step
    have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
      ⟨scalar, v, hs, hv, ordered⟩
    exact actionInfo.2 pair r pairIn edge
  have evalOut (state letter r : M) (hs : E state vectors) (hl : E letter alphabet)
      (step : StepValue E eval state letter r) : E r vectors := by
    obtain ⟨pair, ordered, edge⟩ := step
    have pairIn := ((realize_cartesian E ![evalProduct, vectors, alphabet] 0 1 2).mp setup.2.1 pair).mpr
      ⟨state, letter, hs, hl, ordered⟩
    exact evalInfo.2 pair r pairIn edge
  apply wordFold_simulate_aligned E model omegaSpec pairA pairB foldA foldB
    (fun la lb => ∃ scalar v u, OrderedPairSpec E la scalar v ∧ OrderedPairSpec E lb scalar u ∧ EdgeSpec E operator v u)
    aligned (linearMap_zero E model field space linear)
  intro a b la lb a' b' aIn bIn laIn lbIn relation ab stepA stepB
  obtain ⟨scalar, v, u, pairLa, pairLb, vu⟩ := relation
  obtain ⟨_, _, scalarA, vA, scaledA, pairLa', scaleA, addA⟩ := (setup.2.2.2 a la a').mp stepA
  obtain ⟨_, _, scalarB, vB, scaledB, pairLb', scaleB, addB⟩ := (setup.2.2.2 b lb b').mp stepB
  obtain ⟨ea, ev⟩ := orderedPair_injective E pairLa' pairLa
  obtain ⟨eb, eu⟩ := orderedPair_injective E pairLb' pairLb
  subst scalarA
  subst vA
  subst scalarB
  subst vB
  obtain ⟨s, t, sIn, tIn, letterPair⟩ := ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp setup.1 la).mp laIn
  obtain ⟨es, et⟩ := orderedPair_injective E letterPair pairLa
  subst s
  subst t
  have scaledAIn := actionOut scalar v scaledA sIn tIn scaleA
  obtain ⟨mappedScaled, mappedEdge, _⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 scaledA scaledAIn
  have eqScale := linear.2.2 scalar v scaledA u mappedScaled scaledB sIn tIn scaleA vu mappedEdge scaleB
  subst mappedScaled
  have a'In := evalOut a la a' aIn laIn stepA
  obtain ⟨mappedResult, resultEdge, _⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 a' a'In
  have eqResult := linear.2.1 a scaledA a' b scaledB mappedResult b' aIn scaledAIn addA ab mappedEdge resultEdge addB
  exact eqResult ▸ resultEdge

#print axioms linearMap_preserves_alignedFold

end OAI.PartitionConsistency.InternalLinearMapFold
