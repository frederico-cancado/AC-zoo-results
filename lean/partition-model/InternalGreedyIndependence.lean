import InternalGreedyStageInvariants
import InternalIndependentFormula
import InternalLexicographicOrder

/-! Independence of every stage in the internal greedy recursion. -/

namespace OAI.PartitionConsistency.InternalGreedyIndependence

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis InternalLinearSpan InternalOrdinalRecursion InternalOrdinalBounds
open InternalOrdinalOrder InternalLexicographicOrder InternalIndependentSubsets InternalIndependentFormula
open InternalIndependentAdjoin InternalIndependentOrdinalStages InternalGreedyBasisRecursion
open InternalGreedyStageInvariants

variable {M : Type*} (E : M → M → Prop)

/-- If earlier greedy stages are independent, the current stage is
independent as well. -/
theorem stage_independent_of_earlier (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval enumeration bound graph index stage : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : InternalFunctionVectorSpace.VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (boundOrd : Realize E ![bound] (ordinal 0))
    (enumMap : Realize E ![enumeration, bound, vectors] (mapsTo 0 1 2))
    (run : Run E greedyStep ![w, scalars, vectors, zero, alphabet, eval, enumeration] graph bound)
    (indexIn : E index bound) (stageEdge : EdgeSpec E graph index stage)
    (earlierIndependent : ∀ j earlier, E j index → EdgeSpec E graph j earlier →
      Independent E w scalars vectors earlier scalarZero zero alphabet eval) :
    Independent E w scalars vectors stage scalarZero zero alphabet eval := by
  classical
  obtain ⟨prior, priorSpec, output⟩ := stage_spec E run indexIn stageEdge
  have indexOrd := ordinal_of_mem E model boundOrd indexIn
  have indexSub (j : M) (hj : E j index) : E j bound := ordinal_transitive E boundOrd indexIn hj
  obtain ⟨history, historySpec, _⟩ := exists_history E model run.1 indexSub
  have priorSub (x : M) (hx : E x prior) : E x vectors := ((priorSpec x).mp hx).1
  have priorIndependent : Independent E w scalars vectors prior scalarZero zero alphabet eval := by
    apply independent_of_ordinal_stages E model omegaSpec indexOrd priorSub historySpec.1
    · intro j earlier hj edge
      exact earlierIndependent j earlier hj ((historySpec.2 j earlier).mp edge).2
    · intro x hx
      obtain ⟨_, j, earlier, hj, edge, member⟩ := (priorSpec x).mp hx
      exact ⟨j, earlier, hj, (historySpec.2 j earlier).mpr ⟨hj, edge⟩, member⟩
    · intro first second firstStage secondStage firstIn secondIn before firstEdge secondEdge
      exact stages_increasing E run (indexSub first firstIn) (indexSub second secondIn) before
        ((historySpec.2 first firstStage).mp firstEdge).2 ((historySpec.2 second secondStage).mp secondEdge).2
  have enumInfo := (realize_mapsTo E ![enumeration, bound, vectors] 0 1 2).mp enumMap
  obtain ⟨candidate, candidateEdge, candidateUnique⟩ :=
    ((realize_functionOn E ![enumeration, bound] 0 1).mp enumInfo.1).2 index indexIn
  have candidateIn := enumInfo.2 index candidate indexIn candidateEdge
  by_cases inSpan : Spanned E w scalars vectors prior zero alphabet eval candidate
  · apply independent_subset E priorIndependent
    intro x hx
    rcases (output x).mp hx with old | ⟨_, edge, outside⟩
    · exact old
    · have equal := (candidateUnique x edge).trans (candidateUnique candidate candidateEdge).symm
      exact (outside (equal.symm ▸ inSpan)).elim
  · have enlargedSpec (x : M) : E x stage ↔ E x prior ∨ x = candidate := by
      rw [output x]
      constructor
      · rintro (old | ⟨_, edge, _⟩)
        · exact .inl old
        · exact .inr ((candidateUnique x edge).trans (candidateUnique candidate candidateEdge).symm)
      · rintro (old | rfl)
        · exact .inl old
        · exact .inr ⟨candidateIn, candidateEdge, inSpan⟩
    exact independent_adjoin_outside_span E model omegaSpec field space setup priorIndependent candidateIn inSpan enlargedSpec

private def stageIndependentFormula : Formula 9 :=
  .all ((edge 7 8 9).imp (independentFormula 0 1 2 9 3 4 5 6))

private theorem realize_stageIndependentFormula
    (w scalars vectors scalarZero zero alphabet eval graph index : M) :
    Realize E (Fin.snoc ![w, scalars, vectors, scalarZero, zero, alphabet, eval, graph] index)
      stageIndependentFormula ↔
      ∀ stage, EdgeSpec E graph index stage →
        Independent E w scalars vectors stage scalarZero zero alphabet eval := by
  simp [stageIndependentFormula, Realize, realize_edge, realize_independentFormula]

/-- Every stage of the greedy recursion is internally independent. -/
theorem all_greedy_stages_independent (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval enumeration bound graph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : InternalFunctionVectorSpace.VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (boundOrd : Realize E ![bound] (ordinal 0))
    (enumMap : Realize E ![enumeration, bound, vectors] (mapsTo 0 1 2))
    (run : Run E greedyStep ![w, scalars, vectors, zero, alphabet, eval, enumeration] graph bound) :
    ∀ index stage, E index bound → EdgeSpec E graph index stage →
      Independent E w scalars vectors stage scalarZero zero alphabet eval := by
  let params : Fin 8 → M := ![w, scalars, vectors, scalarZero, zero, alphabet, eval, graph]
  have minimum := (realize_membershipWellFounded E ![bound] 0).mp boundOrd.2.2
  have all := internal_wellOrder_induction E model minimum stageIndependentFormula params (by
    intro index indexIn earlier
    apply (realize_stageIndependentFormula E w scalars vectors scalarZero zero alphabet eval graph index).mpr
    intro stage edge
    apply stage_independent_of_earlier E model omegaSpec field space setup boundOrd enumMap run indexIn edge
    intro j earlierStage hj earlierEdge
    exact (realize_stageIndependentFormula E w scalars vectors scalarZero zero alphabet eval graph j).mp
      (earlier j (ordinal_transitive E boundOrd indexIn hj) hj) earlierStage earlierEdge)
  intro index stage indexIn edge
  exact (realize_stageIndependentFormula E w scalars vectors scalarZero zero alphabet eval graph index).mp
    (all index indexIn) stage edge

end OAI.PartitionConsistency.InternalGreedyIndependence
