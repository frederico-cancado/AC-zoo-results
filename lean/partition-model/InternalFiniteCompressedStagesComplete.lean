import InternalCompressedCharacterStages
import InternalCompressedCharacterFinite
import InternalBasisLinearProjection
import InternalPointwiseOperations

/-! Finite compressed-character stages without a separate rank assumption. -/

namespace OAI.PartitionConsistency.InternalFiniteCompressedStagesComplete

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalProjectionLinearity InternalBasisLinearProjection InternalPointwiseOperations InternalFiniteSets
open InternalOwnerHartogs InternalPowerSets InternalPointReachabilitySystem InternalCompressedCharacters
open InternalCompressedCharacterStages InternalCompressedCharacterFinite

variable {M : Type*} (E : M → M → Prop)

/-- A basis and linear operator family yield finite compressed-character
stages for every point-reachability system, with no assumed character bound. -/
theorem exists_finiteCompressedCharacterStages_of_basis (model : Models E ZF)
    {w labels scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap characters transitions : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (coeffOn : Realize E ![coefficientMap, vectors] (functionOn 0 1))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (charactersSub : ∀ character, E character characters → ∀ i, E i character → E i indices)
    (system : PointReachabilitySystem E w labels basis transitions) :
    ∃ subsets characterGraph powers stages,
      (∀ d, E d subsets ↔ (∀ b, E b d → E b basis) ∧ Realize E ![d] finiteFormula) ∧
      Realize E ![characterGraph, subsets] (functionOn 0 1) ∧
      (∀ d result, EdgeSpec E characterGraph d result ↔ E d subsets ∧ ∀ character,
        E character result ↔ E character characters ∧
          CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character) ∧
      Realize E ![powers, system.pointInputs] (functionOn 0 1) ∧
      (∀ pair p, EdgeSpec E powers pair p ↔ E pair system.pointInputs ∧ ∃ reached,
        EdgeSpec E system.pointReach pair reached ∧ PowerSetSpec E reached p) ∧
      Realize E ![stages, system.pointInputs] (functionOn 0 1) ∧
      (∀ pair stage, EdgeSpec E stages pair stage ↔ E pair system.pointInputs ∧ ∃ p,
        EdgeSpec E powers pair p ∧ ∀ character, E character stage ↔
          ∃ d values, E d p ∧ EdgeSpec E characterGraph d values ∧ E character values) ∧
      ∀ pair stage, EdgeSpec E stages pair stage → Realize E ![stage] finiteFormula := by
  apply exists_finiteCompressedCharacterStages E model system
  intro d dSub dFinite result resultSpec
  obtain ⟨finiteSpace, canonical, projection, finiteSpec, canonicalInj, canonicalSpec, projectionLinear, projectionLaw, _⟩ :=
    exists_basisLinearProjection E model omegaSpec field space setup basisSpec (selected := d)
  have canonicalMap := ((realize_injection E ![canonical, vectors, finiteSpace] 0 1 2).mp canonicalInj).1
  have canonicalOn := ((realize_mapsTo E ![canonical, vectors, finiteSpace] 0 1 2).mp canonicalMap).1
  have same : canonical = coefficientMap := graph_eq_of_edges E model canonicalOn coeffOn (by
    intro v g
    exact (canonicalSpec v g).trans (coeffSpec v g).symm)
  subst canonical
  apply compressedCharacters_finite E model omegaSpec field space setup basisSpec finiteSpec canonicalMap coeffSpec
    projectionLinear projectionLaw familyOn familyLinear dFinite dSub
  · intro character h
    exact ((resultSpec character).mp h).2
  · intro character h i hi
    exact charactersSub character ((resultSpec character).mp h).1 i hi

#print axioms exists_finiteCompressedCharacterStages_of_basis

end OAI.PartitionConsistency.InternalFiniteCompressedStagesComplete
