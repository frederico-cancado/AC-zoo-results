import InternalSeededGreedyIndependence
import InternalGeneratorCombination
import InternalSetOperations

/-! A basis from an ordinal enumeration of an internal vector space. -/

namespace OAI.PartitionConsistency.InternalSeededGreedyBasis

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis InternalLinearSpan InternalOrdinalRecursion InternalOrdinalOrder
open InternalIndependentSubsets InternalIndependentOrdinalStages InternalSeededGreedyRecursion
open InternalSeededGreedyInvariants InternalSeededGreedyIndependence InternalGeneratorCombination InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

/-- An internally ordinal-enumerated vector space has a basis extending any
given internal independent family. -/
theorem basis_extending_seed_of_ordinal_surjection (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval enumeration seed bound : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : InternalFunctionVectorSpace.VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (seedIndependent : Independent E w scalars vectors seed scalarZero zero alphabet eval)
    (boundOrd : Realize E ![bound] (ordinal 0))
    (enumSurj : Realize E ![enumeration, bound, vectors] (surjection 0 1 2)) :
    ∃ basis, BasisSpec E w scalars vectors basis scalarZero zero alphabet eval ∧
      ∀ x, E x seed → E x basis := by
  classical
  have enumInfo := (realize_surjection E ![enumeration, bound, vectors] 0 1 2).mp enumSurj
  obtain ⟨graph, run⟩ := exists_seeded_greedy_recursion E model boundOrd
    (w := w) (scalars := scalars) (vectors := vectors) (zero := zero)
    (alphabet := alphabet) (eval := eval) (enumeration := enumeration) (seed := seed)
  have stagesIndependent := all_seeded_stages_independent E model omegaSpec field space setup seedIndependent boundOrd enumInfo.1 run
  obtain ⟨range, rangeSpec⟩ := exists_image E model run.1 (fun _ h => h)
  obtain ⟨basis, unionSpec⟩ := exists_union E model range
  have basisSpec (x : M) : E x basis ↔ ∃ i stage, E i bound ∧ EdgeSpec E graph i stage ∧ E x stage := by
    rw [unionSpec x]
    constructor
    · rintro ⟨stage, stageIn, xIn⟩
      obtain ⟨i, hi, edge⟩ := (rangeSpec stage).mp stageIn
      exact ⟨i, stage, hi, edge, xIn⟩
    · rintro ⟨i, stage, hi, edge, xIn⟩
      exact ⟨stage, (rangeSpec stage).mpr ⟨i, hi, edge⟩, xIn⟩
  have basisSub (x : M) (hx : E x basis) : E x vectors := by
    obtain ⟨i, stage, hi, edge, xIn⟩ := (basisSpec x).mp hx
    exact stage_subset E run hi edge x xIn
  have seedSub (x : M) (hx : E x seed) : E x basis := by
    have xVector := seedIndependent.1 x hx
    obtain ⟨i, hi, _⟩ := enumInfo.2 x xVector
    obtain ⟨stage, edge, _⟩ := ((realize_functionOn E ![graph, bound] 0 1).mp run.1).2 i hi
    exact (basisSpec x).mpr ⟨i, stage, hi, edge, seed_in_stage E run hi edge x hx xVector⟩
  have basisIndependent : Independent E w scalars vectors basis scalarZero zero alphabet eval := by
    apply independent_of_ordinal_stages E model omegaSpec boundOrd basisSub run.1 stagesIndependent
    · intro x hx
      exact (basisSpec x).mp hx
    · intro first second firstStage secondStage firstIn secondIn before firstEdge secondEdge
      exact stages_increasing E run firstIn secondIn before firstEdge secondEdge
  have spans : ∀ x, E x vectors → ∃ code coefficients,
      Combination E w scalars basis alphabet code coefficients ∧
        WordFold E w alphabet eval vectors zero code x := by
    intro x xIn
    obtain ⟨i, hi, enumEdge⟩ := enumInfo.2 x xIn
    obtain ⟨stage, stageEdge, _⟩ := ((realize_functionOn E ![graph, bound] 0 1).mp run.1).2 i hi
    obtain ⟨prior, priorSpec, output⟩ := stage_spec E run hi stageEdge
    have priorSub (y : M) (hy : E y prior) : E y basis := by
      obtain ⟨_, seedIn | ⟨j, earlier, hj, edge, yIn⟩⟩ := (priorSpec y).mp hy
      · exact seedSub y seedIn
      · exact (basisSpec y).mpr ⟨j, earlier, ordinal_transitive E boundOrd hi hj, edge, yIn⟩
    by_cases oldSpan : Spanned E w scalars vectors prior zero alphabet eval x
    · obtain ⟨code, coefficients, combination, fold⟩ := oldSpan
      exact ⟨code, coefficients, combination_mono E priorSub combination, fold⟩
    · have inStage := (output x).mpr (.inr ⟨xIn, enumEdge, oldSpan⟩)
      have inBasis := (basisSpec x).mpr ⟨i, stage, hi, stageEdge, inStage⟩
      obtain ⟨_, ⟨code, graphSpec, fold⟩, _, _, _⟩ :=
        generator_has_oneHotCoefficients E model omegaSpec field space setup basisSub inBasis
      obtain ⟨coefficients, length, tags, word, lengthIn, coeffMap, tagInj, wordMap, codePair, terms, _⟩ := graphSpec
      exact ⟨code, coefficients, ⟨length, tags, word, lengthIn, coeffMap, tagInj, wordMap, codePair, terms⟩, fold⟩
  exact ⟨basis, ⟨basisIndependent.1, spans, basisIndependent.2⟩, seedSub⟩

end OAI.PartitionConsistency.InternalSeededGreedyBasis
