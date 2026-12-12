import InternalFiniteRankFormula
import InternalIndependentSpanReduction
import InternalFiniteBijectionRemoval
import InternalEmptySpan
import InternalCardinalOperations

/-! Internal finite-dimensional rank bound by pivot elimination. -/

namespace OAI.PartitionConsistency.InternalFiniteRank

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalIndependentSubsets InternalLinearSpan InternalOmegaInduction
open InternalFiniteRankFormula InternalIndependentSpanReduction InternalFiniteBijectionRemoval InternalEmptySpan
open InternalCardinalOperations

variable {M : Type*} (E : M → M → Prop)

set_option maxHeartbeats 800000

/-- In any model of ZF, an independent family in the span of an internally
m-element subset of a basis cannot have successor(m) elements. -/
theorem finite_rank_no_successor_family (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g) :
    ∀ m, E m w → ∀ d generating coordEnum familyEnum successorSize,
      SuccessorSpec E successorSize m →
      Realize E ![coordEnum, m, d] (injection 0 1 2) →
      Realize E ![coordEnum, m, d] (surjection 0 1 2) →
      Realize E ![familyEnum, successorSize, generating] (injection 0 1 2) →
      Realize E ![familyEnum, successorSize, generating] (surjection 0 1 2) →
      (∀ b, E b d → E b basis) → Independent E w scalars vectors generating scalarZero zero alphabet eval →
      (∀ v, E v generating → Spanned E w scalars vectors d zero alphabet eval v) → False := by
  let params := ![w, scalars, vectors, scalarZero, zero, alphabet, eval, basis]
  have atClaim (m : M) : Realize E (Fin.snoc params m) rankClaim ↔
      ¬ ∃ d generating coordEnum familyEnum successorSize,
        SuccessorSpec E successorSize m ∧
        Realize E ![coordEnum, m, d] (injection 0 1 2) ∧
        Realize E ![coordEnum, m, d] (surjection 0 1 2) ∧
        Realize E ![familyEnum, successorSize, generating] (injection 0 1 2) ∧
        Realize E ![familyEnum, successorSize, generating] (surjection 0 1 2) ∧
        (∀ b, E b d → E b basis) ∧ Independent E w scalars vectors generating scalarZero zero alphabet eval ∧
        ∀ v, E v generating → Spanned E w scalars vectors d zero alphabet eval v := by
    have env : Fin.snoc params m = ![w, scalars, vectors, scalarZero, zero, alphabet, eval, basis, m] := by
      funext i; fin_cases i <;> rfl
    rw [env]
    change (¬ Realize E ![w, scalars, vectors, scalarZero, zero, alphabet, eval, basis, m] rankCounterexample) ↔ _
    exact not_congr (realize_rankCounterexample E w scalars vectors scalarZero zero alphabet eval basis m)
  have all := omega_induction E model omegaSpec rankClaim params (by
    intro empty _ emptySpec
    apply (atClaim empty).mpr
    rintro ⟨d, generating, coordEnum, familyEnum, successorSize, succ, coordInj, coordSurj,
      familyInj, familySurj, selectedSub, independent, familySpan⟩
    have coordOnto := (realize_surjection E ![coordEnum, empty, d] 0 1 2).mp coordSurj
    have dEmpty : EmptySpec E d := by
      intro b hb
      obtain ⟨i, hi, _⟩ := coordOnto.2 b hb
      exact emptySpec i hi
    have familyEmpty := independent_in_empty_span_empty E model omegaSpec field space setup independent dEmpty familySpan
    have firstIn : E empty successorSize := (succ empty).mpr (.inr rfl)
    have familyMap := (realize_mapsTo E ![familyEnum, successorSize, generating] 0 1 2).mp
      ((realize_injection E ![familyEnum, successorSize, generating] 0 1 2).mp familyInj).1
    obtain ⟨v, edge, _⟩ := ((realize_functionOn E ![familyEnum, successorSize] 0 1).mp familyMap.1).2 empty firstIn
    exact familyEmpty v (familyMap.2 empty v firstIn edge)) (by
    intro i j _ _ succ ih
    apply (atClaim j).mpr
    rintro ⟨d, generating, coordEnum, familyEnum, successorSize, familySucc, coordInj, coordSurj,
      familyInj, familySurj, selectedSub, independent, familySpan⟩
    have lastIn : E j successorSize := (familySucc j).mpr (.inr rfl)
    have familyMap := (realize_mapsTo E ![familyEnum, successorSize, generating] 0 1 2).mp
      ((realize_injection E ![familyEnum, successorSize, generating] 0 1 2).mp familyInj).1
    obtain ⟨pivot, pivotEdge, _⟩ := ((realize_functionOn E ![familyEnum, successorSize] 0 1).mp familyMap.1).2 j lastIn
    have pivotIn := familyMap.2 j pivot lastIn pivotEdge
    obtain ⟨b, reduced, other, elimination, image, restricted, bIn, reducedSpec, otherSpec,
      elimLinear, kills, imageSpec, restrictedInj, restrictedSurj, imageIndependent, imageSpan⟩ :=
      independent_span_reduce_one E model omegaSpec field space setup basisSpec selectedSub finiteSpec coeffMap coeffSpec
        independent familySpan pivotIn
    obtain ⟨reducedEnum, reducedInj, reducedSurj⟩ :=
      successor_bijection_remove E model succ coordInj coordSurj bIn reducedSpec
    obtain ⟨otherEnum, otherInj, otherSurj⟩ :=
      successor_bijection_remove E model familySucc familyInj familySurj pivotIn otherSpec
    obtain ⟨imageEnum, imageInj, imageSurj⟩ :=
      exists_composition_bijection E model otherInj otherSurj restrictedInj restrictedSurj
    have reducedSub (u : M) (hu : E u reduced) : E u basis := selectedSub u ((reducedSpec u).mp hu).1
    exact (atClaim i).mp ih ⟨reduced, image, reducedEnum, imageEnum, j, succ, reducedInj, reducedSurj,
      imageInj, imageSurj, reducedSub, imageIndependent, imageSpan⟩)
  intro m hm d generating coordEnum familyEnum successorSize succ coordInj coordSurj familyInj familySurj selectedSub independent familySpan
  exact (atClaim m).mp (all m hm) ⟨d, generating, coordEnum, familyEnum, successorSize, succ,
    coordInj, coordSurj, familyInj, familySurj, selectedSub, independent, familySpan⟩

#print axioms finite_rank_no_successor_family

end OAI.PartitionConsistency.InternalFiniteRank
