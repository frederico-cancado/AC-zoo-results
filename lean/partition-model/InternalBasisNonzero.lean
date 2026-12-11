import InternalLinearBasis
import InternalFields
import InternalFiniteChainInvariant
import InternalFunctionVectorSpace

/-! Nonzero vectors have a nonzero coefficient in any basis expansion. -/

namespace OAI.PartitionConsistency.InternalBasisNonzero

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordFold InternalWordInduction InternalWordOperations InternalLinearBasis InternalFields
open InternalGroupTable InternalFunctionVectorSpace InternalFiniteChainInvariant
open InternalOrdinalBounds InternalOrdinalOrder InternalOmegaBounds

variable {M : Type*} (E : M → M → Prop)

/-- Multiplication of a vector by scalar zero gives vector zero. -/
theorem zeroScalar_action (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action vector result : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (vectorIn : E vector vectors) (step : StepValue E action scalarZero vector result) : result = zero := by
  have actionInfo := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  have stepCopy := step
  obtain ⟨pair, ordered, edge⟩ := stepCopy
  have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
    ⟨scalarZero, vector, field.scalarLaws.addGroup.1, vectorIn, ordered⟩
  have resultIn := actionInfo.2 pair result pairIn edge
  have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨sum, ⟨_, sumStep⟩, _⟩ := existsUnique_stepValue E model cart space.additiveGroup.2.2.1 resultIn resultIn
  have scalarZeroSum := (field.scalarLaws.addGroup.2.2.2.2.1 scalarZero field.scalarLaws.addGroup.1).1
  have idem := space.scalarDistrib scalarZero scalarZero scalarZero vector result result result sum
    field.scalarLaws.addGroup.1 field.scalarLaws.addGroup.1 field.scalarLaws.addGroup.1 vectorIn
    scalarZeroSum step step step sumStep
  subst sum
  obtain ⟨inverse, inverseIn, inverseStep, _⟩ := space.additiveGroup.2.2.2.2.2 result resultIn
  exact (space.additiveGroup.2.2.2.1 result result inverse result zero zero result
    resultIn resultIn inverseIn sumStep inverseStep inverseStep (space.additiveGroup.2.2.2.2.1 result resultIn).2).symm

/-- An internal finite linear combination all of whose coefficients vanish
has vector-zero value. -/
theorem combination_allZero_value (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval code coefficients result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (combination : Combination E w scalars basis alphabet code coefficients)
    (fold : WordFold E w alphabet eval vectors zero code result)
    (allZero : ∀ i a, EdgeSpec E coefficients i a → a = scalarZero) : result = zero := by
  obtain ⟨n, basisWord, word, hn, coefMap, basisInj, wordMap, pair, terms⟩ := combination
  obtain ⟨len, f, trace, run, pair', resultEdge⟩ := fold
  obtain ⟨eqN, eqWord⟩ := orderedPair_injective E pair' pair
  subst len; subst f
  obtain ⟨len, word', traceDomain, _, pair', _, runOn⟩ := run
  obtain ⟨eqN, eqWord⟩ := orderedPair_injective E pair' pair
  subst len; subst word'
  obtain ⟨next, nextIn, successor⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 n hn
  have sameDomain := successor_unique E model runOn.1 successor
  subst next
  obtain ⟨empty, _, emptySpec⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.1
  have traceInfo := (realize_mapsTo E ![trace, traceDomain, vectors] 0 1 2).mp runOn.2.1
  have wordInfo := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap
  let p : Formula 2 := Formula.equal 1 0
  let params : Fin 1 → M := ![zero]
  have atState (state : M) : Realize E (Fin.snoc params state) p ↔ state = zero := by rfl
  have preserved := finiteChain_invariant E model omegaSpec emptySpec nextIn traceInfo.1
    (fun _ => runOn.2.2.1 empty emptySpec) p params ((atState zero).mpr rfl) (by
      intro i j old new hi hj next oldEdge newEdge oldProp
      have iInN : E i n := by
        have iInJ := (next i).mpr (.inr rfl)
        rcases (runOn.1 j).mp hj with old | eq
        · exact ordinal_transitive E (ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) hn) old iInJ
        · exact eq ▸ iInJ
      obtain ⟨scalar, vector, letter, coefEdge, _, wordEdge, letterPair⟩ := terms i iInN
      have scalarEq := allZero i scalar coefEdge
      subst scalar
      have traceOld : old = zero := (atState old).mp oldProp
      subst old
      have evalStep := runOn.2.2.2 i j zero letter new iInN next oldEdge wordEdge newEdge
      obtain ⟨_, _, scalar', vector', scaled, letterPair', scaleStep, sumStep⟩ := (setup.2.2.2 zero letter new).mp evalStep
      obtain ⟨eqScalar, eqVector⟩ := orderedPair_injective E letterPair' letterPair
      subst scalar'; subst vector'
      have letterIn := wordInfo.2 i letter iInN wordEdge
      obtain ⟨_, _, _, vectorIn, ordered⟩ := ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp setup.1 letter).mp letterIn
      have eqVector := (orderedPair_injective E ordered letterPair).2
      subst vector
      have scaledZero := zeroScalar_action E model field space vectorIn scaleStep
      subst scaled
      have newIn := traceInfo.2 j new hj newEdge
      have zeroSum := (space.additiveGroup.2.2.2.2.1 zero space.additiveGroup.1).1
      have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
        (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
          ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
      obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart space.additiveGroup.2.2.1
        space.additiveGroup.1 space.additiveGroup.1
      have eq := (unique new ⟨newIn, sumStep⟩).trans (unique zero ⟨space.additiveGroup.1, zeroSum⟩).symm
      exact (atState new).mpr eq)
  have nIn : E n traceDomain := (runOn.1 n).mpr (.inr rfl)
  exact (atState result).mp (preserved n nIn result resultEdge)

/-- Any nonzero vector spanned by the encoded basis has an internally
presented finite expansion with at least one nonzero coefficient. -/
theorem basis_nonzero_has_nonzero_coefficient (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval point : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (pointIn : E point vectors) (nonzero : point ≠ zero) :
    ∃ code coefficients i coefficient, Combination E w scalars basis alphabet code coefficients ∧
      WordFold E w alphabet eval vectors zero code point ∧ EdgeSpec E coefficients i coefficient ∧
      coefficient ≠ scalarZero := by
  classical
  obtain ⟨code, coefficients, combination, fold⟩ := basisSpec.2.1 point pointIn
  have existsNonzero : ∃ i coefficient, EdgeSpec E coefficients i coefficient ∧ coefficient ≠ scalarZero := by
    by_contra none
    have allZero (i coefficient : M) (edge : EdgeSpec E coefficients i coefficient) : coefficient = scalarZero := by
      by_contra ne
      exact none ⟨i, coefficient, edge, ne⟩
    exact nonzero (combination_allZero_value E model omegaSpec field space setup combination fold allZero)
  obtain ⟨i, coefficient, edge, ne⟩ := existsNonzero
  exact ⟨code, coefficients, i, coefficient, combination, fold, edge, ne⟩

/-- A nonzero vector has a basis vector with a nonzero, invertible
coefficient in an internal finite expansion. -/
theorem basis_nonzero_has_invertible_term (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval point : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (pointIn : E point vectors) (nonzero : point ≠ zero) :
    ∃ code coefficients n basisWord word i coefficient basisVector inverse,
      Combination E w scalars basis alphabet code coefficients ∧ WordFold E w alphabet eval vectors zero code point ∧
      E n w ∧ OrderedPairSpec E code n word ∧ E i n ∧ EdgeSpec E coefficients i coefficient ∧
      EdgeSpec E basisWord i basisVector ∧ E basisVector basis ∧ E inverse scalars ∧
      StepValue E scalarMul coefficient inverse one := by
  obtain ⟨code, coefficients, i, coefficient, combination, fold, coefficientEdge, ne⟩ :=
    basis_nonzero_has_nonzero_coefficient E model omegaSpec field space setup basisSpec pointIn nonzero
  have copy := combination
  obtain ⟨n, basisWord, word, hn, coefMap, basisInj, _, pair, terms⟩ := copy
  have coefInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coefMap
  have iIn := edge_mem_domain E coefInfo.1 coefficientEdge
  obtain ⟨coefficient', basisVector, _, coefficientEdge', vectorEdge, _, _⟩ := terms i iIn
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp coefInfo.1).2 i iIn
  have same := (unique coefficient' coefficientEdge').trans (unique coefficient coefficientEdge).symm
  subst coefficient'
  have basisInfo := (realize_mapsTo E ![basisWord, n, basis] 0 1 2).mp
    ((realize_injection E ![basisWord, n, basis] 0 1 2).mp basisInj).1
  have basisIn := basisInfo.2 i basisVector iIn vectorEdge
  have coefficientIn := coefInfo.2 i coefficient iIn coefficientEdge
  obtain ⟨inverse, inverseIn, inverseStep⟩ := field.inverse coefficient coefficientIn ne
  exact ⟨code, coefficients, n, basisWord, word, i, coefficient, basisVector, inverse,
    combination, fold, hn, pair, iIn, coefficientEdge, vectorEdge, basisIn, inverseIn, inverseStep⟩

#print axioms basis_nonzero_has_invertible_term

#print axioms basis_nonzero_has_nonzero_coefficient
#print axioms combination_allZero_value
#print axioms zeroScalar_action

end OAI.PartitionConsistency.InternalBasisNonzero
