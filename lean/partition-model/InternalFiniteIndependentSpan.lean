import InternalFiniteRank
import InternalFiniteOrdinalTypes
import InternalFiniteBoundImpliesFinite
import InternalCoordinateTags

/-! Independent subsets of finite-dimensional basis spans are finite. -/

namespace OAI.PartitionConsistency.InternalFiniteIndependentSpan

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalIndependentSubsets InternalLinearSpan InternalFiniteRank InternalFiniteOrdinalTypes
open InternalFiniteBoundImpliesFinite InternalSetOperations InternalFiniteSets InternalCoordinateTags InternalFiniteRanges

variable {M : Type*} (E : M → M → Prop)

/-- In an arbitrary ZF model, an independent set in the span of a finite
subset of a basis is finite. -/
theorem independent_in_finite_basisSpan_finite (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap d generating : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (dFinite : Realize E ![d] finiteFormula) (dSub : ∀ b, E b d → E b basis)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (span : ∀ v, E v generating → Spanned E w scalars vectors d zero alphabet eval v) :
    Realize E ![generating] finiteFormula := by
  obtain ⟨w', hw', m, hm, coordEnum, coordInj, coordSurj⟩ := (realize_finiteFormula E d).mp dFinite
  have omegaEq := omega_unique E model hw' omegaSpec
  subst w'
  obtain ⟨n, hn, succ⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 m hm
  apply finite_of_no_finite_injection E model omegaSpec hn
  rintro ⟨enumeration, enumerationInj⟩
  have injInfo := (realize_injection E ![enumeration, n, generating] 0 1 2).mp enumerationInj
  have enumMap := (realize_mapsTo E ![enumeration, n, generating] 0 1 2).mp injInfo.1
  obtain ⟨image, imageSpec⟩ := exists_image E model enumMap.1 (fun _ h => h)
  have imageSub (v : M) (hv : E v image) : E v generating := by
    obtain ⟨i, hi, edge⟩ := (imageSpec v).mp hv
    exact enumMap.2 i v hi edge
  have imageMap : Realize E ![enumeration, n, image] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![enumeration, n, image] 0 1 2).mpr
      ⟨enumMap.1, fun i v hi edge => (imageSpec v).mpr ⟨i, hi, edge⟩⟩
  have imageInj : Realize E ![enumeration, n, image] (injection 0 1 2) :=
    (realize_injection E ![enumeration, n, image] 0 1 2).mpr ⟨imageMap, injInfo.2⟩
  have imageSurj : Realize E ![enumeration, n, image] (surjection 0 1 2) :=
    (realize_surjection E ![enumeration, n, image] 0 1 2).mpr ⟨imageMap, fun v hv => (imageSpec v).mp hv⟩
  exact finite_rank_no_successor_family E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
    m hm d image coordEnum enumeration n succ coordInj coordSurj imageInj imageSurj dSub
    (independent_subset E independent imageSub) (fun v hv => span v (imageSub v hv))

/-- An internal injection into an internally finite set has finite domain. -/
theorem finite_domain_of_injection (model : Models E ZF) {domain target f : M}
    (inj : Realize E ![f, domain, target] (injection 0 1 2))
    (targetFinite : Realize E ![target] finiteFormula) : Realize E ![domain] finiteFormula := by
  obtain ⟨image, inverse, imageSpec, inverseInj, inverseSpec⟩ := exists_injectionImageInverse E model inj
  have finj := (realize_injection E ![f, domain, target] 0 1 2).mp inj
  have fmap := (realize_mapsTo E ![f, domain, target] 0 1 2).mp finj.1
  have imageFinite : Realize E ![image] finiteFormula := finite_of_subset E model targetFinite (by
    intro v hv
    obtain ⟨i, hi, edge⟩ := (imageSpec v).mp hv
    exact fmap.2 i v hi edge)
  have inverseMap := ((realize_injection E ![inverse, image, domain] 0 1 2).mp inverseInj).1
  have inverseOn := ((realize_mapsTo E ![inverse, image, domain] 0 1 2).mp inverseMap).1
  apply finite_image_of_finite_domain E model inverseOn imageFinite
  intro i
  constructor
  · intro hi
    obtain ⟨v, edge, _⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fmap.1).2 i hi
    have vi := (imageSpec v).mpr ⟨i, hi, edge⟩
    exact ⟨v, vi, (inverseSpec v i).mpr ⟨vi, hi, edge⟩⟩
  · rintro ⟨v, hv, edge⟩
    exact ((inverseSpec v i).mp edge).2.1

theorem indexed_independent_in_finite_basisSpan_finite (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap d generating indices indexed : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (dFinite : Realize E ![d] finiteFormula) (dSub : ∀ b, E b d → E b basis)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (span : ∀ v, E v generating → Spanned E w scalars vectors d zero alphabet eval v)
    (indexedInj : Realize E ![indexed, indices, generating] (injection 0 1 2)) :
    Realize E ![indices] finiteFormula := by
  apply finite_domain_of_injection E model indexedInj
  exact independent_in_finite_basisSpan_finite E model omegaSpec field space setup basisSpec finiteSpec
    coeffMap coeffSpec dFinite dSub independent span

#print axioms indexed_independent_in_finite_basisSpan_finite
#print axioms independent_in_finite_basisSpan_finite
#print axioms finite_domain_of_injection

end OAI.PartitionConsistency.InternalFiniteIndependentSpan
