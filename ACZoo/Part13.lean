module

public import ACZoo.Part01
public import ACZoo.Part03
public import ACZoo.Part04
public import ACZoo.Part06
public import ACZoo.Part07
public import ACZoo.Part08
public import ACZoo.Part09
public import ACZoo.Part10
public import ACZoo.Part11
public import ACZoo.Part12

@[expose] public section

/- InternalGreedyStageInvariants · Frederico Cançado, CC BY 4.0. -/
section

/-! Structural invariants of the internal greedy recursion. -/

namespace OAI.PartitionConsistency.InternalGreedyStageInvariants

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis InternalLinearSpan InternalOrdinalRecursion
open InternalGreedyBasisRecursion

variable {M : Type*} (E : M → M → Prop)

/-- Every stage has a prior set consisting precisely of vector elements in
the values at earlier indices, and then applies the greedy rule. -/
theorem stage_spec {w scalars vectors zero alphabet eval enumeration bound graph index stage : M}
    (run : Run E greedyStep ![w, scalars, vectors, zero, alphabet, eval, enumeration] graph bound)
    (indexIn : E index bound) (stageEdge : EdgeSpec E graph index stage) :
    ∃ prior, (∀ x, E x prior ↔ E x vectors ∧ ∃ j earlier,
      E j index ∧ EdgeSpec E graph j earlier ∧ E x earlier) ∧
      ∀ x, E x stage ↔ E x prior ∨ (E x vectors ∧ EdgeSpec E enumeration index x ∧
        ¬ Spanned E w scalars vectors prior zero alphabet eval x) := by
  obtain ⟨history, historySpec, step⟩ := run.2 index stage indexIn stageEdge
  obtain ⟨prior, priorSpec, output⟩ :=
    (realize_greedyStep E w scalars vectors zero alphabet eval enumeration index history stage).mp step
  refine ⟨prior, ?_, output⟩
  intro x
  rw [priorSpec x]
  exact and_congr_right fun _ => exists_congr fun j => exists_congr fun earlier => by
    constructor
    · rintro ⟨edge, member⟩
      obtain ⟨before, original⟩ := (historySpec.2 j earlier).mp edge
      exact ⟨before, original, member⟩
    · rintro ⟨before, edge, member⟩
      exact ⟨(historySpec.2 j earlier).mpr ⟨before, edge⟩, member⟩

/-- Every value of a greedy stage lies in the vector carrier. -/
theorem stage_subset {w scalars vectors zero alphabet eval enumeration bound graph index stage : M}
    (run : Run E greedyStep ![w, scalars, vectors, zero, alphabet, eval, enumeration] graph bound)
    (indexIn : E index bound) (stageEdge : EdgeSpec E graph index stage) :
    ∀ x, E x stage → E x vectors := by
  obtain ⟨prior, priorSpec, output⟩ := stage_spec E run indexIn stageEdge
  intro x hx
  rcases (output x).mp hx with old | added
  · exact ((priorSpec x).mp old).1
  · exact added.1

/-- Values of earlier stages are contained in values of later stages. -/
theorem stages_increasing {w scalars vectors zero alphabet eval enumeration bound graph i j first second : M}
    (run : Run E greedyStep ![w, scalars, vectors, zero, alphabet, eval, enumeration] graph bound)
    (iIn : E i bound) (jIn : E j bound) (before : E i j)
    (firstEdge : EdgeSpec E graph i first) (secondEdge : EdgeSpec E graph j second) :
    ∀ x, E x first → E x second := by
  obtain ⟨prior, priorSpec, output⟩ := stage_spec E run jIn secondEdge
  intro x hx
  have vectorIn := stage_subset E run iIn firstEdge x hx
  exact (output x).mpr (.inl ((priorSpec x).mpr ⟨vectorIn, i, first, before, firstEdge, hx⟩))

end OAI.PartitionConsistency.InternalGreedyStageInvariants

end

/- InternalIndependentFormula · Frederico Cançado, CC BY 4.0. -/
section

/-! First-order formula for internal linear independence. -/

namespace OAI.PartitionConsistency.InternalIndependentFormula

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalLinearBasis InternalIndependentSubsets

variable {M : Type*} (E : M → M → Prop)

def independentFormula {n : ℕ} (w scalars vectors generating scalarZero zero alphabet eval : Fin n) : Formula n :=
  let independent : Formula 8 := .all (.all ((combination 0 1 3 6 8 9).imp
    ((wordFold 0 6 7 2 5 8 5).imp (.all (.all ((edge 9 10 11).imp (Formula.equal 11 4)))))))
  rename ![w, scalars, vectors, generating, scalarZero, zero, alphabet, eval]
    ((subset 3 2).conj independent : Formula 8)

theorem realize_independentFormula {n : ℕ} (v : Fin n → M)
    (w scalars vectors generating scalarZero zero alphabet eval : Fin n) :
    Realize E v (independentFormula w scalars vectors generating scalarZero zero alphabet eval) ↔
      Independent E (v w) (v scalars) (v vectors) (v generating) (v scalarZero) (v zero) (v alphabet) (v eval) := by
  simp [independentFormula, Independent, Realize, realize_subset, realize_combination, realize_wordFold,
    realize_edge, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]



end OAI.PartitionConsistency.InternalIndependentFormula

end

/- InternalGreedyIndependence · Frederico Cançado, CC BY 4.0. -/
section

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

def stageIndependentFormula : Formula 9 :=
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

end

/- InternalGreedyBasis · Frederico Cançado, CC BY 4.0. -/
section

/-! A basis from an ordinal enumeration of an internal vector space. -/

namespace OAI.PartitionConsistency.InternalGreedyBasis

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis InternalLinearSpan InternalOrdinalRecursion InternalOrdinalOrder
open InternalIndependentSubsets InternalIndependentOrdinalStages InternalGreedyBasisRecursion
open InternalGreedyStageInvariants InternalGreedyIndependence InternalGeneratorCombination InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

/-- An internally ordinal-enumerated vector space has an internal basis.
The proof forms the union of greedy stages and verifies both independence
and spanning in an arbitrary model of ZF. -/
theorem basis_of_ordinal_surjection (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval enumeration bound : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : InternalFunctionVectorSpace.VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (boundOrd : Realize E ![bound] (ordinal 0))
    (enumSurj : Realize E ![enumeration, bound, vectors] (surjection 0 1 2)) :
    ∃ basis, BasisSpec E w scalars vectors basis scalarZero zero alphabet eval := by
  classical
  have enumInfo := (realize_surjection E ![enumeration, bound, vectors] 0 1 2).mp enumSurj
  obtain ⟨graph, run⟩ := exists_greedy_recursion E model boundOrd
    (w := w) (scalars := scalars) (vectors := vectors) (zero := zero)
    (alphabet := alphabet) (eval := eval) (enumeration := enumeration)
  have stagesIndependent := all_greedy_stages_independent E model omegaSpec field space setup boundOrd enumInfo.1 run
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
      obtain ⟨_, j, earlier, hj, edge, yIn⟩ := (priorSpec y).mp hy
      exact (basisSpec y).mpr ⟨j, earlier, ordinal_transitive E boundOrd hi hj, edge, yIn⟩
    by_cases oldSpan : Spanned E w scalars vectors prior zero alphabet eval x
    · obtain ⟨code, coefficients, combination, fold⟩ := oldSpan
      exact ⟨code, coefficients, combination_mono E priorSub combination, fold⟩
    · have inStage := (output x).mpr (.inr ⟨xIn, enumEdge, oldSpan⟩)
      have inBasis := (basisSpec x).mpr ⟨i, stage, hi, stageEdge, inStage⟩
      obtain ⟨_, ⟨code, graphSpec, fold⟩, _, _, _⟩ :=
        generator_has_oneHotCoefficients E model omegaSpec field space setup basisSub inBasis
      obtain ⟨coefficients, length, tags, word, lengthIn, coeffMap, tagInj, wordMap, codePair, terms, _⟩ := graphSpec
      exact ⟨code, coefficients, ⟨length, tags, word, lengthIn, coeffMap, tagInj, wordMap, codePair, terms⟩, fold⟩
  exact ⟨basis, basisIndependent.1, spans, basisIndependent.2⟩

end OAI.PartitionConsistency.InternalGreedyBasis

end

/- InternalFullChoiceGraphs · Frederico Cançado, CC BY 4.0. -/
section

/-! Choice graphs for definable families in arbitrary models of ZF. -/

namespace OAI.PartitionConsistency.InternalFullChoiceGraphs

open Formula SetLanguage InternalGraphs InternalGraphOperations InternalOrdinalChoice InternalAntichains
open InternalSlices InternalPartialEnumeration
open InternalPowersetWellOrdering

variable {M : Type*} (E : M → M → Prop)

theorem realize_choiceOn_model {n : ℕ} (v : Fin n → M) (c a : Fin n) :
    Realize E v (choiceOn c a) ↔ Realize E v (functionOn c a) ∧
      ∀ x, E x (v a) → ∃ y, EdgeSpec E (v c) x y ∧ E y x := by
  simp [choiceOn, Realize, realize_functionOn, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

theorem realize_AC_model : Realize E Fin.elim0 AC ↔
    ∀ family, (∀ a, E a family → ∃ y, E y a) →
      ∃ c, IsGraphOn E c family ∧
        ∀ a, E a family → ∃ y, EdgeSpec E c a y ∧ E y a := by
  change (∀ family : M,
    (∀ a : M, E a family → Realize E (Fin.snoc (Fin.snoc Fin.elim0 family) a) (nonempty 1)) →
    ∃ c : M, Realize E (Fin.snoc (Fin.snoc Fin.elim0 family) c) (choiceOn 1 0)) ↔ _
  simp only [realize_nonempty, realize_choiceOn_model, realize_graphOn]
  rfl

/-- Full internal Choice selects from each set in a definable family on an
arbitrary internal domain. The resulting graph itself belongs to the model. -/
theorem exists_definable_choiceGraph {n : ℕ} (model : Models E ZF)
    (choice : Realize E Fin.elim0 AC) (domain : M) (p : Formula (n + 2)) (v : Fin n → M)
    (sets : ∀ i, E i domain → ∃! set, Realize E (Fin.snoc (Fin.snoc v i) set) p)
    (nonemptySets : ∀ i, E i domain → ∀ set, Realize E (Fin.snoc (Fin.snoc v i) set) p →
      ∃ y, E y set) :
    ∃ selected, IsGraphOn E selected domain ∧
      ∀ i, E i domain → ∀ y, EdgeSpec E selected i y →
        ∀ set, Realize E (Fin.snoc (Fin.snoc v i) set) p → E y set := by
  obtain ⟨familyGraph, graph, edges⟩ := exists_functionGraph E model p v domain sets
  obtain ⟨family, familySpec⟩ := exists_image E model graph (fun _ h => h)
  have familyNonempty (set : M) (h : E set family) : ∃ y, E y set := by
    obtain ⟨i, hi, edge⟩ := (familySpec set).mp h
    exact nonemptySets i hi set ((edges i set).mp ((realize_edge E ![familyGraph, i, set] 0 1 2).mpr edge)).2
  obtain ⟨c, cGraph, cSelect⟩ := (realize_AC_model E).mp choice family familyNonempty
  let selectFormula : Formula 4 := .ex ((edge 0 2 4).conj (edge 1 4 3))
  have meaning (i y : M) : Realize E (Fin.snoc (Fin.snoc ![familyGraph, c] i) y) selectFormula ↔
      ∃ set, EdgeSpec E familyGraph i set ∧ EdgeSpec E c set y := by
    simp only [selectFormula, Realize, realize_edge]
    rfl
  have total (i : M) (hi : E i domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![familyGraph, c] i) y) selectFormula := by
    obtain ⟨set, edge, uniqueSet⟩ := ((realize_functionOn E ![familyGraph, domain] 0 1).mp graph).2 i hi
    have setIn := (familySpec set).mpr ⟨i, hi, edge⟩
    obtain ⟨y, hy, uniqueY⟩ := cGraph.2 set setIn
    refine ⟨y, (meaning i y).mpr ⟨set, edge, hy⟩, ?_⟩
    intro z hz
    obtain ⟨other, hOther, hZ⟩ := (meaning i z).mp hz
    have eq := (uniqueSet other hOther).trans (uniqueSet set edge).symm
    subst other
    exact (uniqueY z hZ).trans (uniqueY y hy).symm
  obtain ⟨selected, selectedGraph, selectedEdges⟩ :=
    exists_functionGraph E model selectFormula ![familyGraph, c] domain total
  refine ⟨selected, (realize_graphOn E ![selected, domain] 0 1).mp selectedGraph, ?_⟩
  intro i hi y hy set hSet
  obtain ⟨other, edge, chosen⟩ := (meaning i y).mp
    ((selectedEdges i y).mp ((realize_edge E ![selected, i, y] 0 1 2).mpr hy)).2
  have edgeSet : EdgeSpec E familyGraph i set :=
    (realize_edge E ![familyGraph, i, set] 0 1 2).mp ((edges i set).mpr ⟨hi, hSet⟩)
  obtain ⟨_, _, uniqueSet⟩ := ((realize_functionOn E ![familyGraph, domain] 0 1).mp graph).2 i hi
  have same := (uniqueSet other edge).trans (uniqueSet set edgeSet).symm
  subst other
  have setIn := (familySpec set).mpr ⟨i, hi, edgeSet⟩
  obtain ⟨z, hz, member⟩ := cSelect set setIn
  obtain ⟨_, _, uniqueY⟩ := cGraph.2 set setIn
  have equal := (uniqueY z hz).trans (uniqueY y chosen).symm
  exact equal ▸ member

def fiberAt : Formula 4 :=
  .all ((Formula.mem 4 3).iff ((Formula.mem 4 1).conj (edge 0 4 2)))

private theorem realize_fiberAt (f x i u : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, x] i) u) fiberAt ↔
      ∀ a, E a u ↔ E a x ∧ EdgeSpec E f a i := by
  simp only [fiberAt, Realize, realize_edge]
  exact forall_congr' fun _ => iff_def.symm

/-- In an arbitrary model of ZF satisfying Choice, every internal surjection
has an internal right inverse. -/
theorem surjection_has_section (model : Models E ZF) (choice : Realize E Fin.elim0 AC)
    {projection domain codomain : M}
    (onto : Realize E ![projection, domain, codomain] (surjection 0 1 2)) :
    ∃ sectionGraph, Realize E ![sectionGraph, codomain, domain] (mapsTo 0 1 2) ∧
      ∀ y x, E y codomain → EdgeSpec E sectionGraph y x → EdgeSpec E projection x y := by
  have surj := (realize_surjection E ![projection, domain, codomain] 0 1 2).mp onto
  let predicate : Formula 3 := edge 0 2 1
  have unique (i : M) (_ : E i codomain) :
      ∃! u, Realize E (Fin.snoc (Fin.snoc ![projection, domain] i) u) fiberAt := by
    obtain ⟨u, spec⟩ := (realize_separation E predicate).mp
      (model _ (IsZFAxiom.separation predicate)) ![projection, i] domain
    have members (a : M) : E a u ↔ E a domain ∧ EdgeSpec E projection a i :=
      (spec a).trans (and_congr_right fun _ => realize_edge E _ 0 2 1)
    refine ⟨u, (realize_fiberAt E projection domain i u).mpr members, fun u' hu' => ?_⟩
    exact model_extensionality E model fun a =>
      ((realize_fiberAt E projection domain i u').mp hu' a).trans (members a).symm
  obtain ⟨sectionGraph, graph, selected⟩ := exists_definable_choiceGraph E model choice codomain
    fiberAt ![projection, domain] unique (by
      intro i hi set hSet
      obtain ⟨x, hx, he⟩ := surj.2 i hi
      exact ⟨x, ((realize_fiberAt E projection domain i set).mp hSet x).mpr ⟨hx, he⟩⟩)
  have value (i x : M) (hi : E i codomain) (hx : EdgeSpec E sectionGraph i x) :
      E x domain ∧ EdgeSpec E projection x i := by
    obtain ⟨set, hSet, _⟩ := unique i hi
    exact ((realize_fiberAt E projection domain i set).mp hSet x).mp (selected i hi x hx set hSet)
  exact ⟨sectionGraph, (realize_mapsTo E ![sectionGraph, codomain, domain] 0 1 2).mpr
    ⟨(realize_functionOn E ![sectionGraph, codomain] 0 1).mpr graph,
      fun i x hi hx => (value i x hi hx).1⟩,
    fun i x hi hx => (value i x hi hx).2⟩

/-- The encoded Axiom of Choice well-orders every internal set, including in
externally ill-founded models of ZF. -/
theorem all_sets_wellorderable_of_AC (model : Models E ZF) (choice : Realize E Fin.elim0 AC)
    (target : M) : Realize E ![target] (wellorderable 0) := by
  apply wellorderable_of_forgetSection E model target
  intro bound histories pairs projection _ _ _ onto _
  exact surjection_has_section E model choice onto

/-- Full Choice supplies the choice functions required by ordinal-indexed
Choice, for any internal ordinal-indexed family. -/
theorem ACwo_of_AC (model : Models E ZF) (choice : Realize E Fin.elim0 AC) :
    Realize E Fin.elim0 ACwo := by
  apply (realize_ACwo E).mpr
  intro domain _ family nonemptyFamily
  let p : Formula 3 := edge 0 1 2
  have interpretation (i set : M) : Realize E (Fin.snoc (Fin.snoc ![family] i) set) p ↔
      EdgeSpec E family i set := realize_edge E _ 0 1 2
  have total (i : M) (hi : E i domain) :
      ∃! set, Realize E (Fin.snoc (Fin.snoc ![family] i) set) p := by
    obtain ⟨set, edge, only⟩ := nonemptyFamily.1.2 i hi
    exact ⟨set, (interpretation i set).mpr edge, fun other h => only other ((interpretation i other).mp h)⟩
  obtain ⟨selected, graph, selects⟩ := exists_definable_choiceGraph E model choice domain p ![family]
    total (fun i hi set hSet => nonemptyFamily.2 i hi set ((interpretation i set).mp hSet))
  refine ⟨selected, graph, ?_⟩
  intro i hi set hSet
  obtain ⟨y, edge, _⟩ := graph.2 i hi
  exact ⟨y, edge, selects i hi y edge set ((interpretation i set).mpr hSet)⟩

/-- The implication from Choice to ordinal-indexed Choice holds in every
model of the full first-order ZF theory. -/
theorem realize_AC_implies_ACwo (model : Models E ZF) :
    Realize E Fin.elim0 (AC.imp ACwo) := fun choice => ACwo_of_AC E model choice

/-- First-order completeness turns the model-theoretic result into a finite
formal derivation from ZF. -/
theorem derives_AC_implies_ACwo :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 (AC.imp ACwo)) := by
  classical
  let sentence := AC.imp ACwo
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_AC_implies_ACwo member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

/-- The first-order sentence saying that every set admits an injection into
an ordinal. -/
def allSetsWellorderable : Sentence := .all (wellorderable 0)

theorem realize_allSetsWellorderable : Realize E Fin.elim0 allSetsWellorderable ↔
    ∀ target, Realize E ![target] (wellorderable 0) := by
  have env (target : M) : Fin.snoc (Fin.elim0 : Fin 0 → M) target = ![target] := by
    funext i
    fin_cases i
    rfl
  simp [allSetsWellorderable, Realize, env]

/-- Full Choice and the internal well-orderability of all sets are equivalent
in every model of ZF. -/
theorem realize_AC_iff_allSetsWellorderable (model : Models E ZF) :
    Realize E Fin.elim0 (AC.iff allSetsWellorderable) := by
  change (Realize E Fin.elim0 AC → Realize E Fin.elim0 allSetsWellorderable) ∧
    (Realize E Fin.elim0 allSetsWellorderable → Realize E Fin.elim0 AC)
  exact ⟨fun choice => (realize_allSetsWellorderable E).mpr (all_sets_wellorderable_of_AC E model choice),
    fun order => realize_AC_of_all_sets_wellorderable E model ((realize_allSetsWellorderable E).mp order)⟩

/-- A finite first-order ZF derivation of Choice's well-ordering equivalent. -/
theorem derives_AC_iff_allSetsWellorderable :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 (AC.iff allSetsWellorderable)) := by
  classical
  let sentence := AC.iff allSetsWellorderable
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_AC_iff_allSetsWellorderable member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalFullChoiceGraphs

end

/- InternalSubspaceVectorSpace · Frederico Cançado, CC BY 4.0. -/
section

/-! Restrict the operation tables of an internal vector space to a subspace. -/

namespace OAI.PartitionConsistency.InternalSubspaceVectorSpace

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordFold InternalGroupTable InternalFunctionVectorSpace InternalSubspaceCosets

variable {M : Type*} (E : M → M → Prop)

/-- Restrict an internal binary operation to smaller input carriers when its
outputs lie in the specified smaller output carrier. -/
theorem exists_restrictedBinaryOperation (model : Models E ZF)
    {left right output leftSmall rightSmall outputSmall product operation : M}
    (cart : Realize E ![product, left, right] (cartesian 0 1 2))
    (maps : Realize E ![operation, product, output] (mapsTo 0 1 2))
    (leftSub : ∀ x, E x leftSmall → E x left)
    (rightSub : ∀ x, E x rightSmall → E x right)
    (closed : ∀ x y z, E x leftSmall → E y rightSmall → StepValue E operation x y z → E z outputSmall) :
    ∃ smallProduct smallOperation,
      Realize E ![smallProduct, leftSmall, rightSmall] (cartesian 0 1 2) ∧
      Realize E ![smallOperation, smallProduct, outputSmall] (mapsTo 0 1 2) ∧
      (∀ x y z, StepValue E smallOperation x y z → StepValue E operation x y z) ∧
      ∀ x y z, E x leftSmall → E y rightSmall → StepValue E operation x y z → StepValue E smallOperation x y z := by
  obtain ⟨smallProduct, smallCart⟩ := exists_cartesian E model leftSmall rightSmall
  have subset (pair : M) (hp : E pair smallProduct) : E pair product := by
    obtain ⟨x, y, hx, hy, ordered⟩ :=
      ((realize_cartesian E ![smallProduct, leftSmall, rightSmall] 0 1 2).mp smallCart pair).mp hp
    exact ((realize_cartesian E ![product, left, right] 0 1 2).mp cart pair).mpr
      ⟨x, y, leftSub x hx, rightSub y hy, ordered⟩
  have operationInfo := (realize_mapsTo E ![operation, product, output] 0 1 2).mp maps
  obtain ⟨smallOperation, graph, edges⟩ := exists_graphRestriction E model operationInfo.1 subset
  have smallMap : Realize E ![smallOperation, smallProduct, outputSmall] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![smallOperation, smallProduct, outputSmall] 0 1 2).mpr ⟨graph, ?_⟩
    intro pair result hp edge
    obtain ⟨x, y, hx, hy, ordered⟩ :=
      ((realize_cartesian E ![smallProduct, leftSmall, rightSmall] 0 1 2).mp smallCart pair).mp hp
    exact closed x y result hx hy ⟨pair, ordered, ((edges pair result).mp edge).2⟩
  refine ⟨smallProduct, smallOperation, smallCart, smallMap, ?_, ?_⟩
  · intro x y z step
    obtain ⟨pair, ordered, edge⟩ := step
    exact ⟨pair, ordered, ((edges pair z).mp edge).2⟩
  · intro x y z hx hy step
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![smallProduct, leftSmall, rightSmall] 0 1 2).mp smallCart pair).mpr
      ⟨x, y, hx, hy, ordered⟩
    exact ⟨pair, ordered, (edges pair z).mpr ⟨hp, edge⟩⟩

/-- A closed internal subspace carries the inherited vector-space operations,
with exact comparison of the restricted and ambient operation graphs. -/
theorem exists_subspaceVectorSpace (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action subspace : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (sub : SubspaceClosure E scalars vectors add zero action subspace) :
    ∃ subSquare subAdd subProduct subAction,
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
        subspace subSquare subAdd zero subProduct subAction ∧
      (∀ x y z, StepValue E subAdd x y z → StepValue E add x y z) ∧
      (∀ x y z, E x subspace → E y subspace → StepValue E add x y z → StepValue E subAdd x y z) ∧
      (∀ scalar x y, StepValue E subAction scalar x y → StepValue E action scalar x y) ∧
      ∀ scalar x y, E scalar scalars → E x subspace → StepValue E action scalar x y → StepValue E subAction scalar x y := by
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨subSquare, subAdd, subCart, subMaps, addForward, addBack⟩ :=
    exists_restrictedBinaryOperation E model addCart space.additiveGroup.2.2.1 sub.subset sub.subset sub.addClosed
  obtain ⟨subProduct, subAction, actionCart, actionMaps, actionForward, actionBack⟩ :=
    exists_restrictedBinaryOperation E model space.productCart space.actionMap
      (fun _ h => h) sub.subset sub.scaleClosed
  have group : GroupTable E subspace subSquare subAdd zero := by
    refine ⟨sub.zeroIn, (realize_cartesian E ![subSquare, subspace] 0 1 1).mpr
      ((realize_cartesian E ![subSquare, subspace, subspace] 0 1 2).mp subCart), subMaps, ?_, ?_, ?_⟩
    · intro a b c ab bc x y ha hb hc hab hbc hx hy
      exact space.additiveGroup.2.2.2.1 a b c ab bc x y (sub.subset a ha) (sub.subset b hb) (sub.subset c hc)
        (addForward a b ab hab) (addForward b c bc hbc) (addForward ab c x hx) (addForward a bc y hy)
    · intro a ha
      have unit := space.additiveGroup.2.2.2.2.1 a (sub.subset a ha)
      exact ⟨addBack zero a a sub.zeroIn ha unit.1, addBack a zero a ha sub.zeroIn unit.2⟩
    · intro a ha
      obtain ⟨b, hb, ab, ba⟩ := sub.inverseClosed a ha
      exact ⟨b, hb, addBack a b zero ha hb ab, addBack b a zero hb ha ba⟩
  refine ⟨subSquare, subAdd, subProduct, subAction, ?_, addForward, addBack, actionForward, actionBack⟩
  refine ⟨group, ?_, actionCart, actionMaps, ?_, ?_, ?_, ?_⟩
  · intro f g l r hf hg hl hr
    exact space.addComm f g l r (sub.subset f hf) (sub.subset g hg) (addForward f g l hl) (addForward g f r hr)
  · intro a b ab f bf l r ha hb hab hf hs hbf hl hr
    exact space.actionAssoc a b ab f bf l r ha hb hab (sub.subset f hf) hs
      (actionForward b f bf hbf) (actionForward a bf l hl) (actionForward ab f r hr)
  · intro f r hf hr
    exact space.actionUnit f r (sub.subset f hf) (actionForward one f r hr)
  · intro a f g fg af ag l r ha hf hg hfg haf hag hl hr
    exact space.vectorDistrib a f g fg af ag l r ha (sub.subset f hf) (sub.subset g hg)
      (addForward f g fg hfg) (actionForward a f af haf) (actionForward a g ag hag)
      (actionForward a fg l hl) (addForward af ag r hr)
  · intro a b ab f af bf l r ha hb hab hf hs haf hbf hl hr
    exact space.scalarDistrib a b ab f af bf l r ha hb hab (sub.subset f hf) hs
      (actionForward a f af haf) (actionForward b f bf hbf)
      (actionForward ab f l hl) (addForward af bf r hr)

end OAI.PartitionConsistency.InternalSubspaceVectorSpace

end

/- InternalSubspaceWordFold · Frederico Cançado, CC BY 4.0. -/
section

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











end OAI.PartitionConsistency.InternalSubspaceWordFold

end

/- InternalLinearSortedSupportInjection · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite subsets of a linearly ordered set inject into its finite words. -/

namespace OAI.PartitionConsistency.InternalLinearSortedSupportInjection

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFiniteLinearOrder InternalFiniteLinearSortedSupports InternalSortedFiniteSubsets
open InternalWordCodes

variable {M : Type*} (E : M → M → Prop)

/-- Uniformly encode a family of finite subsets of a linearly ordered set
by their increasing finite words. The ambient order need not be a well-order. -/
theorem exists_linearSortedSupportInjection (model : Models E ZF)
    {w carrier relation family : M}
    (omegaSpec : Realize E ![w] (omega 0)) (linear : LinearOn E relation carrier)
    (familySpec : ∀ s, E s family → Realize E ![s] finiteFormula ∧ ∀ x, E x s → E x carrier) :
    ∃ words codes, (∀ code, E code words ↔ Realize E ![w, carrier, code] (wordCode 0 1 2)) ∧
      Realize E ![codes, family, words] (injection 0 1 2) ∧
      ∀ s code, EdgeSpec E codes s code ↔ E s family ∧ SortedCode E w relation s code := by
  obtain ⟨words, wordsSpec⟩ := exists_wordCodes E model w carrier
  obtain ⟨codes, on, edges⟩ := exists_linearSortedSupportCodes E model omegaSpec linear familySpec
  have maps : Realize E ![codes, family, words] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![codes, family, words] 0 1 2).mpr ⟨on, ?_⟩
    intro s code hs edge
    obtain ⟨_, n, forward, inverse, hn, pres, invInj, _, _, codePair⟩ := (edges s code).mp edge
    have invMap := (realize_mapsTo E ![inverse, n, s] 0 1 2).mp
      ((realize_injection E ![inverse, n, s] 0 1 2).mp invInj).1
    have carrierMap : Realize E ![inverse, n, carrier] (mapsTo 0 1 2) :=
      (realize_mapsTo E ![inverse, n, carrier] 0 1 2).mpr
        ⟨invMap.1, fun i x hi e => (familySpec s hs).2 x (invMap.2 i x hi e)⟩
    exact (wordsSpec code).mpr ((realize_wordCode E ![w, carrier, code] 0 1 2).mpr
      ⟨n, hn, inverse, carrierMap, codePair⟩)
  have inj : Realize E ![codes, family, words] (injection 0 1 2) := by
    refine (realize_injection E ![codes, family, words] 0 1 2).mpr ⟨maps, ?_⟩
    intro s t code hs ht es et
    obtain ⟨_, n, f, g, hn, hp, gi, gs, gedges, sp⟩ := (edges s code).mp es
    obtain ⟨_, n', f', g', hn', hp', gi', gs', gedges', tp⟩ := (edges t code).mp et
    obtain ⟨sameN, sameG⟩ := orderedPair_injective E sp tp
    subst n'; subst g'
    have surS := (realize_surjection E ![g, n, s] 0 1 2).mp gs
    have surT := (realize_surjection E ![g, n, t] 0 1 2).mp gs'
    have mapS := (realize_mapsTo E ![g, n, s] 0 1 2).mp surS.1
    have mapT := (realize_mapsTo E ![g, n, t] 0 1 2).mp surT.1
    apply model_extensionality E model
    intro x
    constructor
    · intro hx
      obtain ⟨i, hi, edge⟩ := surS.2 x hx
      exact mapT.2 i x hi edge
    · intro hx
      obtain ⟨i, hi, edge⟩ := surT.2 x hx
      exact mapS.2 i x hi edge
  exact ⟨words, codes, wordsSpec, inj, edges⟩



end OAI.PartitionConsistency.InternalLinearSortedSupportInjection

end

/- InternalFiniteHistoryCoding · Frederico Cançado, CC BY 4.0. -/
section

/-! Ordinal-powerset codes for injective finite histories and arbitrary values. -/

namespace OAI.PartitionConsistency.InternalFiniteHistoryCoding

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalSetOperations InternalFiniteSets InternalOrdinalBounds InternalOrdinalOrder InternalPowerSets
open InternalLeastCodes InternalEnumerationCoding InternalPartialEnumeration

variable {M : Type*} (E : M → M → Prop)

def codeElement : Formula 6 :=
  .ex (.ex ((orderedPair 5 6 7).conj
    (((Formula.mem 6 2).conj (Formula.equal 7 4)).disj
      ((Formula.ex ((edge 0 6 8).conj (Formula.mem 7 8))).disj
        ((Formula.equal 6 3).conj (Formula.mem 7 1))))))

private theorem realize_codeElement (history value index bound kappa element : M) :
    Realize E (Fin.snoc ![history, value, index, bound, kappa] element) codeElement ↔
      ∃ j z, OrderedPairSpec E element j z ∧
        ((E j index ∧ z = kappa) ∨ (∃ v, EdgeSpec E history j v ∧ E z v) ∨
          (j = bound ∧ E z value)) := by
  simp only [codeElement, Realize, realize_orderedPair, realize_edge]
  rfl


def codeFor : Formula 7 :=
  .all ((Formula.mem 7 6).iff ((Formula.mem 7 5).conj (rename ![0, 1, 2, 3, 4, 7] codeElement)))

private theorem realize_codeFor (history value index bound kappa columns code : M) :
    Realize E ![history, value, index, bound, kappa, columns, code] codeFor ↔
      CodeSpec E history value index bound kappa columns code := by
  have env (element : M) :
      Fin.snoc ![history, value, index, bound, kappa, columns, code] element ∘
        ![0, 1, 2, 3, 4, 7] = Fin.snoc ![history, value, index, bound, kappa] element := by
    funext j
    fin_cases j <;> rfl
  simp only [codeFor, CodeSpec, Realize, realize_rename, env, realize_codeElement]
  exact forall_congr' fun _ => iff_def.symm


def historyValueCode : Formula 6 :=
  .ex (.ex (.ex ((orderedPair 4 6 7).conj ((Formula.mem 8 1).conj
    ((injection 6 8 0).conj ((Formula.mem 7 0).conj
      (rename ![6, 7, 8, 1, 2, 3, 5] codeFor)))))))

private theorem realize_historyValueCode (target bound kappa columns pair code : M) :
    Realize E (Fin.snoc (Fin.snoc ![target, bound, kappa, columns] pair) code) historyValueCode ↔
      ∃ history value index, OrderedPairSpec E pair history value ∧ E index bound ∧
        Realize E ![history, index, target] (injection 0 1 2) ∧ E value target ∧
        CodeSpec E history value index bound kappa columns code := by
  have codeEnv (history value index : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        ![target, bound, kappa, columns] pair) code) history) value) index ∘
          ![6, 7, 8, 1, 2, 3, 5] = ![history, value, index, bound, kappa, columns, code] := by
    funext j; fin_cases j <;> rfl
  simp only [historyValueCode, Realize, realize_orderedPair, realize_injection, realize_rename, codeEnv, realize_codeFor]
  rfl

/-- Any internal family of pairs consisting of an injective ordinal-length
history of subsets of an ordinal and an arbitrary subset of that ordinal
embeds in an ordinal powerset. The value may occur in the history. -/
theorem injectiveHistories_with_values_coded (model : Models E ZF)
    {target bound kappa pairs : M}
    (ordBound : Realize E ![bound] (ordinal 0)) (ordKappa : Realize E ![kappa] (ordinal 0))
    (powerTarget : PowerSetSpec E kappa target)
    (pairsData : ∀ pair, E pair pairs → ∃ history value index,
      OrderedPairSpec E pair history value ∧ E index bound ∧
        Realize E ![history, index, target] (injection 0 1 2) ∧ E value target) :
    ∃ o power graph, Realize E ![o] (ordinal 0) ∧ PowerSetSpec E o power ∧
      Realize E ![graph, pairs, power] (injection 0 1 2) := by
  obtain ⟨boundNext, nextBound⟩ := exists_adjoin E model bound bound
  obtain ⟨kappaNext, nextKappa⟩ := exists_adjoin E model kappa kappa
  obtain ⟨columns, cart⟩ := exists_cartesian E model boundNext kappaNext
  obtain ⟨codes, codesPower⟩ := exists_powerSet E model columns
  have unique (pair : M) (inPairs : E pair pairs) :
      ∃! code, Realize E (Fin.snoc (Fin.snoc ![target, bound, kappa, columns] pair) code) historyValueCode := by
    obtain ⟨history, value, index, pairSpec, hi, inj, inTarget⟩ := pairsData pair inPairs
    obtain ⟨code, codeSpec, _⟩ := existsUnique_code E model history value index bound kappa columns
    refine ⟨code, (realize_historyValueCode E target bound kappa columns pair code).mpr
      ⟨history, value, index, pairSpec, hi, inj, inTarget, codeSpec⟩, ?_⟩
    intro other h
    obtain ⟨otherHistory, otherValue, otherIndex, otherPair, _, otherInj, _, otherCode⟩ :=
      (realize_historyValueCode E target bound kappa columns pair other).mp h
    obtain ⟨histEq, valueEq⟩ := orderedPair_injective E otherPair pairSpec
    subst otherHistory; subst otherValue
    have onFirst := ((realize_mapsTo E ![history, index, target] 0 1 2).mp
      ((realize_injection E ![history, index, target] 0 1 2).mp inj).1).1
    have onOther := ((realize_mapsTo E ![history, otherIndex, target] 0 1 2).mp
      ((realize_injection E ![history, otherIndex, target] 0 1 2).mp otherInj).1).1
    have indexEq := graph_domain_unique E model onOther onFirst
    change otherIndex = index at indexEq
    subst otherIndex
    exact model_extensionality E model fun p => (otherCode p).trans (codeSpec p).symm
  obtain ⟨coded, graphOn, graphEdges⟩ :=
    exists_functionGraph E model historyValueCode ![target, bound, kappa, columns] pairs unique
  have edges (pair code : M) : EdgeSpec E coded pair code ↔ E pair pairs ∧
      ∃ history value index, OrderedPairSpec E pair history value ∧ E index bound ∧
        Realize E ![history, index, target] (injection 0 1 2) ∧ E value target ∧
        CodeSpec E history value index bound kappa columns code :=
    ((realize_edge E ![coded, pair, code] 0 1 2).symm.trans (graphEdges pair code)).trans
      (and_congr_right fun _ => realize_historyValueCode E target bound kappa columns pair code)
  have injectsCodes : Realize E ![coded, pairs, codes] (injection 0 1 2) := by
    refine (realize_injection E ![coded, pairs, codes] 0 1 2).mpr ⟨?_, ?_⟩
    · refine (realize_mapsTo E ![coded, pairs, codes] 0 1 2).mpr ⟨graphOn, fun pair code _ edge => ?_⟩
      obtain ⟨_, history, value, index, _, _, _, _, spec⟩ := (edges pair code).mp edge
      exact (codesPower code).mpr fun element member => ((spec element).mp member).1
    · intro firstPair secondPair code _ _ firstEdge secondEdge
      obtain ⟨_, f, x, i, firstPairSpec, hi, firstInj, hx, firstCode⟩ := (edges firstPair code).mp firstEdge
      obtain ⟨_, g, y, j, secondPairSpec, hj, secondInj, hy, secondCode⟩ := (edges secondPair code).mp secondEdge
      obtain ⟨_, sameGraph, sameValue⟩ := code_separates E model ordBound hi hj nextBound nextKappa
        cart powerTarget firstInj secondInj hx hy firstCode secondCode
      subst g; subst y
      exact orderedPair_unique E model firstPairSpec secondPairSpec
  have columnWO := wellorderable_ordinalProduct E model
    (ordinal_successor E model ordBound nextBound) (ordinal_successor E model ordKappa nextKappa) cart
  obtain ⟨ordinal, fromColumns, ord, fromInj, _⟩ := exists_ordinalBijection_of_wellorderable E model columnWO
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model ordinal
  obtain ⟨lift, liftInj, _⟩ := powerSet_imageInjection E model codesPower powerSpec fromInj
  obtain ⟨graph, graphInj⟩ := exists_composition_injection E model injectsCodes liftInj
  exact ⟨ordinal, power, graph, ord, powerSpec, graphInj⟩



end OAI.PartitionConsistency.InternalFiniteHistoryCoding

end

/- InternalEncodedSortedHistories · Frederico Cançado, CC BY 4.0. -/
section

/-! Encoding sorted finite supports as histories of ordinal subsets. -/

namespace OAI.PartitionConsistency.InternalEncodedSortedHistories

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFiniteLinearOrder InternalFiniteLinearSortedSupports InternalSortedFiniteSubsets
open InternalWordInduction InternalPointwiseOperations InternalPartialEnumeration

variable {M : Type*} (E : M → M → Prop)

/-- A history is the increasing enumeration of a finite support, followed
pointwise by an injection of its carrier into the target. -/
def EncodedSortedHistory (w relation embedding target support history : M) : Prop :=
  ∃ code n inverse, SortedCode E w relation support code ∧ OrderedPairSpec E code n inverse ∧
    Realize E ![history, n, target] (mapsTo 0 1 2) ∧
    ∀ i value, EdgeSpec E history i value ↔ ∃ x, EdgeSpec E inverse i x ∧ EdgeSpec E embedding x value

def historyFor : Formula 6 :=
  .ex (.ex (.ex ((rename ![0, 1, 4, 6] sortedCode).conj ((orderedPair 6 7 8).conj
    ((mapsTo 5 7 3).conj (.all (.all ((edge 5 9 10).iff (.ex ((edge 8 9 11).conj (edge 2 11 10)))))))))))

private theorem realize_historyFor (w relation embedding target support history : M) :
    Realize E ![w, relation, embedding, target, support, history] historyFor ↔
      EncodedSortedHistory E w relation embedding target support history := by
  have env (code n inverse : M) :
      Fin.snoc (Fin.snoc (Fin.snoc ![w, relation, embedding, target, support, history] code) n) inverse ∘
        ![0, 1, 4, 6] = Fin.snoc (Fin.snoc ![w, relation] support) code := by
    funext i; fin_cases i <;> rfl
  simp only [historyFor, EncodedSortedHistory, Realize, realize_rename, env, realize_sortedCode,
    realize_orderedPair, realize_mapsTo, realize_edge]
  simp [Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

/-- Each finite support has one encoded sorted history. The history is itself
an injection of an internally finite ordinal into the target. -/
theorem existsUnique_encodedSortedHistory (model : Models E ZF)
    {w carrier relation target embedding support : M}
    (omegaSpec : Realize E ![w] (omega 0)) (linear : LinearOn E relation carrier)
    (finite : Realize E ![support] finiteFormula) (sub : ∀ x, E x support → E x carrier)
    (embeddingInj : Realize E ![embedding, carrier, target] (injection 0 1 2)) :
    ∃ history, EncodedSortedHistory E w relation embedding target support history ∧
      (∃ n, E n w ∧ Realize E ![history, n, target] (injection 0 1 2)) ∧
      ∀ other, EncodedSortedHistory E w relation embedding target support other → other = history := by
  obtain ⟨code, codeSpec, codeUnique⟩ := exists_unique_linearSortedCode E model omegaSpec linear finite sub
  have sortedCopy := codeSpec
  obtain ⟨n, forward, inverse, hn, presentation, inverseInj, _, _, pair⟩ := codeSpec
  have invInfo := (realize_injection E ![inverse, n, support] 0 1 2).mp inverseInj
  have invMap := (realize_mapsTo E ![inverse, n, support] 0 1 2).mp invInfo.1
  have invCarrier : Realize E ![inverse, n, carrier] (injection 0 1 2) :=
    (realize_injection E ![inverse, n, carrier] 0 1 2).mpr
      ⟨(realize_mapsTo E ![inverse, n, carrier] 0 1 2).mpr
        ⟨invMap.1, fun i x hi edge => sub x (invMap.2 i x hi edge)⟩, invInfo.2⟩
  have embInfo := (realize_injection E ![embedding, carrier, target] 0 1 2).mp embeddingInj
  obtain ⟨history, historyMap, historyEdges⟩ := exists_composition E model
    ((realize_injection E ![inverse, n, carrier] 0 1 2).mp invCarrier).1 embInfo.1
  have injective : Realize E ![history, n, target] (injection 0 1 2) := by
    refine (realize_injection E ![history, n, target] 0 1 2).mpr ⟨historyMap, ?_⟩
    intro i j value hi hj ei ej
    obtain ⟨_, x, ix, xv⟩ := (historyEdges i value).mp ei
    obtain ⟨_, y, jy, yv⟩ := (historyEdges j value).mp ej
    have xin := sub x (invMap.2 i x hi ix)
    have yin := sub y (invMap.2 j y hj jy)
    have eq := embInfo.2 x y value xin yin xv yv
    subst y
    exact invInfo.2 i j x hi hj ix jy
  have actualSpec : EncodedSortedHistory E w relation embedding target support history :=
    ⟨code, n, inverse, sortedCopy, pair,
      historyMap, fun i value => by
        rw [historyEdges]
        constructor
        · rintro ⟨_, x, ix, xv⟩; exact ⟨x, ix, xv⟩
        · rintro ⟨x, ix, xv⟩; exact ⟨edge_mem_domain E invMap.1 ix, x, ix, xv⟩⟩
  refine ⟨history, actualSpec, ⟨n, hn, injective⟩, ?_⟩
  intro other ⟨otherCode, otherN, otherInverse, otherSorted, otherPair, otherMap, otherEdges⟩
  have sameCode := codeUnique otherCode otherSorted
  subst otherCode
  obtain ⟨sameN, sameInverse⟩ := orderedPair_injective E otherPair pair
  subst otherN; subst otherInverse
  apply graph_eq_of_edges E model ((realize_mapsTo E ![other, n, target] 0 1 2).mp otherMap).1
    ((realize_mapsTo E ![history, n, target] 0 1 2).mp historyMap).1
  intro i value
  change EdgeSpec E other i value ↔ EdgeSpec E history i value
  rw [otherEdges i value, historyEdges i value]
  constructor
  · rintro ⟨x, ix, xv⟩
    exact ⟨edge_mem_domain E invMap.1 ix, x, ix, xv⟩
  · rintro ⟨_, x, ix, xv⟩
    exact ⟨x, ix, xv⟩

/-- Replacement collects the encoded histories for a whole internal family
of finite supports, without choosing separate enumerations. -/
theorem exists_encodedSortedHistoryMap (model : Models E ZF)
    {w carrier relation target embedding supports : M}
    (omegaSpec : Realize E ![w] (omega 0)) (linear : LinearOn E relation carrier)
    (familySpec : ∀ s, E s supports → Realize E ![s] finiteFormula ∧ ∀ x, E x s → E x carrier)
    (embeddingInj : Realize E ![embedding, carrier, target] (injection 0 1 2)) :
    ∃ histories, Realize E ![histories, supports] (functionOn 0 1) ∧
      (∀ s history, EdgeSpec E histories s history ↔ E s supports ∧
        EncodedSortedHistory E w relation embedding target s history) ∧
      ∀ s history, EdgeSpec E histories s history → ∃ n, E n w ∧
        Realize E ![history, n, target] (injection 0 1 2) := by
  have env (s history : M) : Fin.snoc (Fin.snoc ![w, relation, embedding, target] s) history =
      ![w, relation, embedding, target, s, history] := by funext i; fin_cases i <;> rfl
  have total (s : M) (hs : E s supports) :
      ∃! history, Realize E (Fin.snoc (Fin.snoc ![w, relation, embedding, target] s) history) historyFor := by
    obtain ⟨history, spec, _, unique⟩ := existsUnique_encodedSortedHistory E model omegaSpec linear
      (familySpec s hs).1 (familySpec s hs).2 embeddingInj
    refine ⟨history, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc ![w, relation, embedding, target] s) history) historyFor
      rw [env]
      exact (realize_historyFor E w relation embedding target s history).mpr spec
    · intro other h
      rw [env] at h
      exact unique other ((realize_historyFor E w relation embedding target s other).mp h)
  obtain ⟨histories, on, raw⟩ := exists_functionGraph E model historyFor ![w, relation, embedding, target] supports total
  have edges (s history : M) : EdgeSpec E histories s history ↔ E s supports ∧
      EncodedSortedHistory E w relation embedding target s history := by
    have h := raw s history
    rw [env] at h
    exact (realize_edge E ![histories, s, history] 0 1 2).symm.trans
      (h.trans (and_congr_right fun _ => realize_historyFor E w relation embedding target s history))
  refine ⟨histories, on, edges, ?_⟩
  intro s history edge
  obtain ⟨hs, spec⟩ := (edges s history).mp edge
  obtain ⟨canonical, _, canonicalInj, unique⟩ := existsUnique_encodedSortedHistory E model omegaSpec linear
    (familySpec s hs).1 (familySpec s hs).2 embeddingInj
  have same := unique history spec
  exact same.symm ▸ canonicalInj

/-- Equal encoded sorted histories have equal support sets. -/
theorem encodedSortedHistory_support_unique (model : Models E ZF)
    {w carrier relation target embedding left right history : M}
    (embeddingInj : Realize E ![embedding, carrier, target] (injection 0 1 2))
    (leftSub : ∀ x, E x left → E x carrier) (rightSub : ∀ x, E x right → E x carrier)
    (leftSpec : EncodedSortedHistory E w relation embedding target left history)
    (rightSpec : EncodedSortedHistory E w relation embedding target right history) : left = right := by
  obtain ⟨lc, ln, li, leftSorted, leftPair, leftMap, leftEdges⟩ := leftSpec
  obtain ⟨rc, rn, ri, rightSorted, rightPair, rightMap, rightEdges⟩ := rightSpec
  obtain ⟨ln', lf, li', _, _, _, leftSurj, _, lp⟩ := leftSorted
  obtain ⟨rn', rf, ri', _, _, _, rightSurj, _, rp⟩ := rightSorted
  obtain ⟨lnEq, liEq⟩ := orderedPair_injective E leftPair lp
  obtain ⟨rnEq, riEq⟩ := orderedPair_injective E rightPair rp
  subst ln'; subst li'; subst rn'; subst ri'
  have leftOn := ((realize_mapsTo E ![history, ln, target] 0 1 2).mp leftMap).1
  have rightOn := ((realize_mapsTo E ![history, rn, target] 0 1 2).mp rightMap).1
  have nEq : ln = rn := graph_domain_unique E model leftOn rightOn
  subst rn
  have lsur := (realize_surjection E ![li, ln, left] 0 1 2).mp leftSurj
  have rsur := (realize_surjection E ![ri, ln, right] 0 1 2).mp rightSurj
  have lm := (realize_mapsTo E ![li, ln, left] 0 1 2).mp lsur.1
  have rm := (realize_mapsTo E ![ri, ln, right] 0 1 2).mp rsur.1
  have emb := (realize_injection E ![embedding, carrier, target] 0 1 2).mp embeddingInj
  have em := (realize_mapsTo E ![embedding, carrier, target] 0 1 2).mp emb.1
  apply model_extensionality E model
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi, ix⟩ := lsur.2 x hx
    obtain ⟨v, xv, _⟩ := ((realize_functionOn E ![embedding, carrier] 0 1).mp em.1).2 x (leftSub x hx)
    have hist := (leftEdges i v).mpr ⟨x, ix, xv⟩
    obtain ⟨y, iy, yv⟩ := (rightEdges i v).mp hist
    have hy := rm.2 i y hi iy
    have eq := emb.2 x y v (leftSub x hx) (rightSub y hy) xv yv
    exact eq.symm ▸ hy
  · intro hx
    obtain ⟨i, hi, ix⟩ := rsur.2 x hx
    obtain ⟨v, xv, _⟩ := ((realize_functionOn E ![embedding, carrier] 0 1).mp em.1).2 x (rightSub x hx)
    have hist := (rightEdges i v).mpr ⟨x, ix, xv⟩
    obtain ⟨y, iy, yv⟩ := (leftEdges i v).mp hist
    have hy := lm.2 i y hi iy
    have eq := emb.2 x y v (rightSub x hx) (leftSub y hy) xv yv
    exact eq.symm ▸ hy

/-- The uniformly collected encoded histories inject the family of finite
supports into their range, and every history has finite injective length. -/
theorem exists_encodedSortedHistoryInjection (model : Models E ZF)
    {w carrier relation target embedding supports : M}
    (omegaSpec : Realize E ![w] (omega 0)) (linear : LinearOn E relation carrier)
    (familySpec : ∀ s, E s supports → Realize E ![s] finiteFormula ∧ ∀ x, E x s → E x carrier)
    (embeddingInj : Realize E ![embedding, carrier, target] (injection 0 1 2)) :
    ∃ histories historyRange, Realize E ![histories, supports, historyRange] (injection 0 1 2) ∧
      (∀ s history, EdgeSpec E histories s history ↔ E s supports ∧
        EncodedSortedHistory E w relation embedding target s history) ∧
      ∀ history, E history historyRange → ∃ n, E n w ∧
        Realize E ![history, n, target] (injection 0 1 2) := by
  obtain ⟨histories, on, edges, finiteLength⟩ :=
    exists_encodedSortedHistoryMap E model omegaSpec linear familySpec embeddingInj
  obtain ⟨historyRange, rangeSpec⟩ := exists_image E model on (fun _ h => h)
  have maps : Realize E ![histories, supports, historyRange] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![histories, supports, historyRange] 0 1 2).mpr
      ⟨on, fun s history hs edge => (rangeSpec history).mpr ⟨s, hs, edge⟩⟩
  have inj : Realize E ![histories, supports, historyRange] (injection 0 1 2) := by
    refine (realize_injection E ![histories, supports, historyRange] 0 1 2).mpr ⟨maps, ?_⟩
    intro s t history hs ht sh th
    exact encodedSortedHistory_support_unique E model embeddingInj (familySpec s hs).2 (familySpec t ht).2
      ((edges s history).mp sh).2 ((edges t history).mp th).2
  refine ⟨histories, historyRange, inj, edges, ?_⟩
  intro history h
  obtain ⟨s, _, edge⟩ := (rangeSpec history).mp h
  exact finiteLength s history edge









end OAI.PartitionConsistency.InternalEncodedSortedHistories

end

/- InternalCanonicalRowSupportMap · Frederico Cançado, CC BY 4.0. -/
section

/-! Recovering the original support index of each canonical replacement row. -/

namespace OAI.PartitionConsistency.InternalCanonicalRowSupportMap

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalIndependentSubsets
open InternalCanonicalSpanRows InternalDisjointIndependentSpans

variable {M : Type*} (E : M → M → Prop)

def rowSupport : Formula 3 := .ex ((edge 0 2 3).conj (Formula.mem 1 3))

private theorem realize_rowSupport (replacements row support : M) :
    Realize E ![replacements, row, support] rowSupport ↔
      ∃ rows, EdgeSpec E replacements support rows ∧ E row rows := by
  simp only [rowSupport, Realize, realize_edge]
  rfl

/-- Each row in the union of the canonical rows uniquely determines its
original support group. Replacement collects this assignment internally. -/
theorem exists_canonicalRowSupportMap (model : Models E ZF)
    {w domain scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval relation supports groups replacements unionRows : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (zeroValues : ∀ x y, EdgeSpec E zero x y ↔ E x domain ∧ y = scalarZero)
    (groupsOn : Realize E ![groups, supports] (functionOn 0 1))
    (replacementsOn : Realize E ![replacements, supports] (functionOn 0 1))
    (groupEdges : ∀ d group, EdgeSpec E groups d group → ∀ v,
      E v group ↔ E v generating ∧ SupportSpec E domain scalarZero v d)
    (canonical : ∀ d group rows, E d supports → EdgeSpec E groups d group → EdgeSpec E replacements d rows →
      CanonicalSpanRows E w scalars vectors group scalarZero zero alphabet eval domain relation one rows)
    (unionSpec : ∀ row, E row unionRows ↔ ∃ d rows, E d supports ∧ EdgeSpec E replacements d rows ∧ E row rows) :
    ∃ supportMap, Realize E ![supportMap, unionRows, supports] (mapsTo 0 1 2) ∧
      ∀ row d, EdgeSpec E supportMap row d ↔ E row unionRows ∧ E d supports ∧
        ∃ rows, EdgeSpec E replacements d rows ∧ E row rows := by
  have uniqueSupport (row d e leftRows rightRows : M)
      (hd : E d supports) (he : E e supports)
      (leftEdge : EdgeSpec E replacements d leftRows) (rightEdge : EdgeSpec E replacements e rightRows)
      (hl : E row leftRows) (hr : E row rightRows) : d = e := by
    classical
    by_contra different
    obtain ⟨leftGroup, leftGroupEdge, _⟩ := ((realize_functionOn E ![groups, supports] 0 1).mp groupsOn).2 d hd
    obtain ⟨rightGroup, rightGroupEdge, _⟩ := ((realize_functionOn E ![groups, supports] 0 1).mp groupsOn).2 e he
    exact canonical_rows_distinct_supports_disjoint E model omegaSpec field space setup independent zeroValues
      (groupEdges d leftGroup leftGroupEdge) (groupEdges e rightGroup rightGroupEdge) different
      (canonical d leftGroup leftRows hd leftGroupEdge leftEdge)
      (canonical e rightGroup rightRows he rightGroupEdge rightEdge) hl hr
  have env (row d : M) : Fin.snoc (Fin.snoc ![replacements] row) d = ![replacements, row, d] := by
    funext i; fin_cases i <;> rfl
  have total (row : M) (hrow : E row unionRows) :
      ∃! d, Realize E (Fin.snoc (Fin.snoc ![replacements] row) d) rowSupport := by
    obtain ⟨d, rows, hd, edge, hr⟩ := (unionSpec row).mp hrow
    refine ⟨d, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc ![replacements] row) d) rowSupport
      rw [env]
      exact (realize_rowSupport E replacements row d).mpr ⟨rows, edge, hr⟩
    · intro other otherSpec
      rw [env] at otherSpec
      obtain ⟨otherRows, otherEdge, otherIn⟩ := (realize_rowSupport E replacements row other).mp otherSpec
      have otherInDomain : E other supports := InternalWordInduction.edge_mem_domain E replacementsOn otherEdge
      exact uniqueSupport row other d otherRows rows otherInDomain hd otherEdge edge otherIn hr
  obtain ⟨supportMap, mapOn, raw⟩ := exists_functionGraph E model rowSupport ![replacements] unionRows total
  have edges (row d : M) : EdgeSpec E supportMap row d ↔ E row unionRows ∧
      ∃ rows, EdgeSpec E replacements d rows ∧ E row rows :=
    by
      have h := raw row d
      rw [env] at h
      exact (realize_edge E ![supportMap, row, d] 0 1 2).symm.trans
        (h.trans (and_congr_right fun _ => realize_rowSupport E replacements row d))
  have maps : Realize E ![supportMap, unionRows, supports] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![supportMap, unionRows, supports] 0 1 2).mpr ⟨mapOn, ?_⟩
    intro row d _ edge
    obtain ⟨_, rows, re, _⟩ := (edges row d).mp edge
    exact InternalWordInduction.edge_mem_domain E replacementsOn re
  refine ⟨supportMap, maps, fun row d => ?_⟩
  rw [edges row d]
  constructor
  · rintro ⟨hr, rows, re, hrow⟩
    exact ⟨hr, InternalWordInduction.edge_mem_domain E replacementsOn re, rows, re, hrow⟩
  · rintro ⟨hr, _, rows, re, hrow⟩
    exact ⟨hr, rows, re, hrow⟩



end OAI.PartitionConsistency.InternalCanonicalRowSupportMap

end

/- InternalLeadingCoordinateMap · Frederico Cançado, CC BY 4.0. -/
section

/-! Internal leading-coordinate maps for nonzero finitely supported functions. -/

namespace OAI.PartitionConsistency.InternalLeadingCoordinateMap

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis InternalFunctionVectorSpace InternalFunctionSpaces InternalFiniteLinearOrder
open InternalCanonicalPivotCoordinates InternalWordInduction InternalCanonicalSpanRows
open InternalFields InternalScalarActionLaws InternalPointwiseLaws InternalSubspaceCosets InternalLinearSpan

variable {M : Type*} (E : M → M → Prop)

/-- The leading coordinate of a nonzero finitely supported function. -/
def LeadingCoordinate (domain zero relation vector coordinate : M) : Prop :=
  E coordinate domain ∧ ∃ value, EdgeSpec E vector coordinate value ∧ value ≠ zero ∧
    ∀ earlier, E earlier domain → EdgeSpec E relation earlier coordinate → EdgeSpec E vector earlier zero

def leadingCoordinate : Formula 5 :=
  (Formula.mem 4 0).conj (.ex ((edge 3 4 5).conj (((Formula.equal 5 1).neg).conj
    (.all (((Formula.mem 6 0).conj (edge 2 6 4)).imp (edge 3 6 1))))))

private theorem realize_leadingCoordinate (domain zero relation vector coordinate : M) :
    Realize E ![domain, zero, relation, vector, coordinate] leadingCoordinate ↔
      LeadingCoordinate E domain zero relation vector coordinate := by
  simp [leadingCoordinate, LeadingCoordinate, Realize, realize_edge, Fin.snoc, Fin.castLT, Fin.castPred, and_imp]

/-- A function has at most one leading coordinate in a linear order. -/
theorem leadingCoordinate_unique {domain scalars zero relation vector left right : M}
    (linear : LinearOn E relation domain)
    (maps : Realize E ![vector, domain, scalars] (mapsTo 0 1 2))
    (leftSpec : LeadingCoordinate E domain zero relation vector left)
    (rightSpec : LeadingCoordinate E domain zero relation vector right) : left = right := by
  obtain ⟨leftIn, a, ea, aNe, leftEarlier⟩ := leftSpec
  obtain ⟨rightIn, b, eb, bNe, rightEarlier⟩ := rightSpec
  have on := ((realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp maps).1
  rcases linear.2.2 left right leftIn rightIn with equal | before | after
  · exact equal
  · obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp on).2 left leftIn
    exact (aNe ((unique a ea).trans (unique zero (rightEarlier left leftIn before)).symm)).elim
  · obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp on).2 right rightIn
    exact (bNe ((unique b eb).trans (unique zero (leftEarlier right rightIn after)).symm)).elim

/-- ZF Replacement collects leading coordinates uniformly for an internal
family of nonzero finitely supported functions. -/
theorem exists_leadingCoordinateMap (model : Models E ZF)
    {domain scalars zero vectors zeroVector relation family : M}
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (zeroIn : E zeroVector vectors)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (linear : LinearOn E relation domain)
    (familySub : ∀ v, E v family → E v vectors)
    (familyNonzero : ∀ v, E v family → v ≠ zeroVector) :
    ∃ leading, Realize E ![leading, family, domain] (mapsTo 0 1 2) ∧
      ∀ v p, EdgeSpec E leading v p ↔ E v family ∧ LeadingCoordinate E domain zero relation v p := by
  have env (v p : M) : Fin.snoc (Fin.snoc ![domain, zero, relation] v) p =
      ![domain, zero, relation, v, p] := by funext i; fin_cases i <;> rfl
  have total (v : M) (hv : E v family) :
      ∃! p, Realize E (Fin.snoc (Fin.snoc ![domain, zero, relation] v) p) leadingCoordinate := by
    obtain ⟨p, a, hp, edge, ne, earlier⟩ :=
      nonzero_has_leastCoordinate E model finite zeroIn zeroValues linear (familySub v hv) (familyNonzero v hv)
    have spec : LeadingCoordinate E domain zero relation v p := ⟨hp, a, edge, ne, earlier⟩
    refine ⟨p, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc ![domain, zero, relation] v) p) leadingCoordinate
      rw [env]
      exact (realize_leadingCoordinate E domain zero relation v p).mpr spec
    · intro other h
      rw [env] at h
      exact leadingCoordinate_unique E linear ((finite v).mp (familySub v hv)).1
        ((realize_leadingCoordinate E domain zero relation v other).mp h) spec
  obtain ⟨leading, on, raw⟩ := exists_functionGraph E model leadingCoordinate ![domain, zero, relation] family total
  have edges (v p : M) : EdgeSpec E leading v p ↔ E v family ∧ LeadingCoordinate E domain zero relation v p := by
    have h := raw v p
    rw [env] at h
    exact (realize_edge E ![leading, v, p] 0 1 2).symm.trans
      (h.trans (and_congr_right fun _ => realize_leadingCoordinate E domain zero relation v p))
  have maps : Realize E ![leading, family, domain] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![leading, family, domain] 0 1 2).mpr ⟨on, ?_⟩
    intro v p _ edge
    exact ((edges v p).mp edge).2.1
  exact ⟨leading, maps, edges⟩

/-- In a canonical normalized row set, the leading coordinate determines
the row. Thus the support group and leading coordinate together distinguish
rows from the full replacement family. -/
theorem canonical_rows_eq_of_same_leading (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval generating bound relation rows x y pivot : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ a b, EdgeSpec E zeroVector a b ↔ E a domain ∧ b = zero)
    (linear : LinearOn E relation domain)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (boundFinite : Realize E ![bound] finiteFormula)
    (boundSpec : ∀ v q a, E v generating → EdgeSpec E v q a → a ≠ zero → E q bound)
    (canonical : CanonicalSpanRows E w scalars vectors generating zero zeroVector alphabet eval domain relation one rows)
    (xIn : E x rows) (yIn : E y rows)
    (xLeading : LeadingCoordinate E domain zero relation x pivot)
    (yLeading : LeadingCoordinate E domain zero relation y pivot) : x = y := by
  obtain ⟨span, pivots, spanSpec, pivotSpec, rowsSpec⟩ := canonical
  obtain ⟨actualSpan, actualSub, actualSpec, _, _, _⟩ :=
    canonicalSpanRows_basis_properties E model omegaSpec field space finite actionSpec pointwise setup zeroValues
      linear generatingSub boundFinite boundSpec ⟨span, pivots, spanSpec, pivotSpec, rowsSpec⟩
  have eqSpan : actualSpan = span := model_extensionality E model fun v => (actualSpec v).trans (spanSpec v).symm
  have spanSub : SubspaceClosure E scalars vectors vectorAdd zeroVector action span := eqSpan ▸ actualSub
  have pivotsSub (p : M) (hp : E p pivots) : E p domain := ((pivotSpec p).mp hp).1
  have coverage (v : M) (hv : E v span) (ne : v ≠ zeroVector) :
      ∃ p a, E p pivots ∧ EdgeSpec E v p a ∧ a ≠ zero := by
    obtain ⟨p, a, hp, edge, ane, earlier⟩ :=
      nonzero_has_leastCoordinate E model finite space.additiveGroup.1 zeroValues linear (spanSub.subset v hv) ne
    exact ⟨p, a, (pivotSpec p).mpr ⟨hp, v, a, hv, edge, ane, earlier⟩, edge, ane⟩
  have atLeading (row : M) (hr : E row rows) (leading : LeadingCoordinate E domain zero relation row pivot) :
      NormalizedPivotRow E span pivots zero one pivot row := by
    obtain ⟨q, hq, rowSpec⟩ := (rowsSpec row).mp hr
    obtain ⟨hp, a, edge, ane, earlier⟩ := leading
    have pPivot : E pivot pivots := (pivotSpec pivot).mpr ⟨hp, row, a, rowSpec.1, edge, ane, earlier⟩
    rcases (rowSpec.2 pivot a pPivot).mp edge with ⟨equal, _⟩ | ⟨_, equal⟩
    · exact equal.symm ▸ rowSpec
    · exact (ane equal).elim
  exact normalizedPivotRow_unique E model field space finite pointwise zeroValues spanSub pivotsSub coverage
    (atLeading x xIn xLeading) (atLeading y yIn yLeading)

/-- The support-group index and leading coordinate jointly distinguish all
canonical replacement rows. -/
theorem canonical_rows_separated_by_support_and_leading (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval supports groups relation replacements unionRows supportMap x y d pivot : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ a b, EdgeSpec E zeroVector a b ↔ E a domain ∧ b = zero)
    (linear : LinearOn E relation domain)
    (groupsOn : Realize E ![groups, supports] (functionOn 0 1))
    (replacementsOn : Realize E ![replacements, supports] (functionOn 0 1))
    (groupSub : ∀ d group, E d supports → EdgeSpec E groups d group → ∀ v, E v group → E v vectors)
    (supportFinite : ∀ d, E d supports → Realize E ![d] finiteFormula)
    (groupBound : ∀ d group, E d supports → EdgeSpec E groups d group →
      ∀ v q a, E v group → EdgeSpec E v q a → a ≠ zero → E q d)
    (rowsCanonical : ∀ d group rows, E d supports → EdgeSpec E groups d group → EdgeSpec E replacements d rows →
      CanonicalSpanRows E w scalars vectors group zero zeroVector alphabet eval domain relation one rows)
    (supportEdges : ∀ row d, EdgeSpec E supportMap row d ↔ E row unionRows ∧ E d supports ∧
      ∃ rows, EdgeSpec E replacements d rows ∧ E row rows)
    (xSupport : EdgeSpec E supportMap x d) (ySupport : EdgeSpec E supportMap y d)
    (xLeading : LeadingCoordinate E domain zero relation x pivot)
    (yLeading : LeadingCoordinate E domain zero relation y pivot) : x = y := by
  obtain ⟨_, hd, xRows, ex, hx⟩ := (supportEdges x d).mp xSupport
  obtain ⟨_, _, yRows, ey, hy⟩ := (supportEdges y d).mp ySupport
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![replacements, supports] 0 1).mp replacementsOn).2 d hd
  have same : yRows = xRows := (unique yRows ey).trans (unique xRows ex).symm
  subst yRows
  obtain ⟨group, eg, _⟩ := ((realize_functionOn E ![groups, supports] 0 1).mp groupsOn).2 d hd
  exact canonical_rows_eq_of_same_leading E model omegaSpec field space finite actionSpec pointwise setup zeroValues linear
    (groupSub d group hd eg) (supportFinite d hd) (groupBound d group hd eg)
    (rowsCanonical d group xRows hd eg ex) hx hy xLeading yLeading








end OAI.PartitionConsistency.InternalLeadingCoordinateMap

end

/- InternalJointMapInjection · Frederico Cançado, CC BY 4.0. -/
section

/-! Jointly injective internal functions give an injection into a product. -/

namespace OAI.PartitionConsistency.InternalJointMapInjection

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains InternalSetOperations
open InternalWordFold InternalLinearBasis InternalFunctionVectorSpace InternalFunctionSpaces InternalFiniteLinearOrder
open InternalFields InternalScalarActionLaws InternalPointwiseLaws InternalCanonicalSpanRows InternalLeadingCoordinateMap

variable {M : Type*} (E : M → M → Prop)

def pairValues : Formula 4 :=
  .ex (.ex ((edge 0 2 4).conj ((edge 1 2 5).conj (orderedPair 3 4 5))))

private theorem realize_pairValues (f g x pair : M) :
    Realize E ![f, g, x, pair] pairValues ↔
      ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ OrderedPairSpec E pair a b := by
  simp [pairValues, Realize, realize_edge, realize_orderedPair]

/-- Two internal maps with jointly injective values define an internal
injection into the Cartesian product of their targets. -/
theorem exists_jointMapInjection (model : Models E ZF)
    {source left right f g : M}
    (fMap : Realize E ![f, source, left] (mapsTo 0 1 2))
    (gMap : Realize E ![g, source, right] (mapsTo 0 1 2))
    (separates : ∀ x y a b, E x source → E y source →
      EdgeSpec E f x a → EdgeSpec E f y a → EdgeSpec E g x b → EdgeSpec E g y b → x = y) :
    ∃ product pairMap, Realize E ![product, left, right] (cartesian 0 1 2) ∧
      Realize E ![pairMap, source, product] (injection 0 1 2) ∧
      ∀ x pair, EdgeSpec E pairMap x pair ↔ E x source ∧
        ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ OrderedPairSpec E pair a b := by
  obtain ⟨product, cart⟩ := exists_cartesian E model left right
  have fm := (realize_mapsTo E ![f, source, left] 0 1 2).mp fMap
  have gm := (realize_mapsTo E ![g, source, right] 0 1 2).mp gMap
  have env (x pair : M) : Fin.snoc (Fin.snoc ![f, g] x) pair = ![f, g, x, pair] := by
    funext i; fin_cases i <;> rfl
  have total (x : M) (hx : E x source) :
      ∃! pair, Realize E (Fin.snoc (Fin.snoc ![f, g] x) pair) pairValues := by
    obtain ⟨a, fa, ua⟩ := ((realize_functionOn E ![f, source] 0 1).mp fm.1).2 x hx
    obtain ⟨b, gb, ub⟩ := ((realize_functionOn E ![g, source] 0 1).mp gm.1).2 x hx
    obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model a b
    refine ⟨pair, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc ![f, g] x) pair) pairValues
      rw [env]
      exact (realize_pairValues E f g x pair).mpr ⟨a, b, fa, gb, pairSpec⟩
    · intro other otherSpec
      rw [env] at otherSpec
      obtain ⟨a', b', fa', gb', otherPair⟩ := (realize_pairValues E f g x other).mp otherSpec
      have aa := (ua a' fa').trans (ua a fa).symm
      have bb := (ub b' gb').trans (ub b gb).symm
      subst a'; subst b'
      exact orderedPair_unique E model otherPair pairSpec
  obtain ⟨pairMap, on, raw⟩ := exists_functionGraph E model pairValues ![f, g] source total
  have edges (x pair : M) : EdgeSpec E pairMap x pair ↔ E x source ∧
      ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ OrderedPairSpec E pair a b := by
    have h := raw x pair
    rw [env] at h
    exact (realize_edge E ![pairMap, x, pair] 0 1 2).symm.trans
      (h.trans (and_congr_right fun _ => realize_pairValues E f g x pair))
  have pairMaps : Realize E ![pairMap, source, product] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![pairMap, source, product] 0 1 2).mpr ⟨on, ?_⟩
    intro x pair hx edge
    obtain ⟨_, a, b, fa, gb, pairSpec⟩ := (edges x pair).mp edge
    exact ((realize_cartesian E ![product, left, right] 0 1 2).mp cart pair).mpr
      ⟨a, b, fm.2 x a hx fa, gm.2 x b hx gb, pairSpec⟩
  have inj : Realize E ![pairMap, source, product] (injection 0 1 2) := by
    refine (realize_injection E ![pairMap, source, product] 0 1 2).mpr ⟨pairMaps, ?_⟩
    intro x y pair hx hy ex ey
    obtain ⟨_, a, b, fxa, gxb, pairX⟩ := (edges x pair).mp ex
    obtain ⟨_, c, d, fyc, gyd, pairY⟩ := (edges y pair).mp ey
    obtain ⟨ac, bd⟩ := orderedPair_injective E pairY pairX
    subst c; subst d
    exact separates x y a b hx hy fxa fyc gxb gyd
  exact ⟨product, pairMap, cart, inj, edges⟩

/-- The support and leading-coordinate maps jointly inject canonical rows
into the product of support indices and coordinates. -/
theorem canonical_rows_inject_into_supports_times_domain (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval supports groups relation replacements unionRows supportMap leading : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ a b, EdgeSpec E zeroVector a b ↔ E a domain ∧ b = zero)
    (linear : LinearOn E relation domain)
    (groupsOn : Realize E ![groups, supports] (functionOn 0 1))
    (replacementsOn : Realize E ![replacements, supports] (functionOn 0 1))
    (groupSub : ∀ d group, E d supports → EdgeSpec E groups d group → ∀ v, E v group → E v vectors)
    (supportFinite : ∀ d, E d supports → Realize E ![d] finiteFormula)
    (groupBound : ∀ d group, E d supports → EdgeSpec E groups d group →
      ∀ v q a, E v group → EdgeSpec E v q a → a ≠ zero → E q d)
    (rowsCanonical : ∀ d group rows, E d supports → EdgeSpec E groups d group → EdgeSpec E replacements d rows →
      CanonicalSpanRows E w scalars vectors group zero zeroVector alphabet eval domain relation one rows)
    (supportMaps : Realize E ![supportMap, unionRows, supports] (mapsTo 0 1 2))
    (supportEdges : ∀ row d, EdgeSpec E supportMap row d ↔ E row unionRows ∧ E d supports ∧
      ∃ rows, EdgeSpec E replacements d rows ∧ E row rows)
    (leadingMaps : Realize E ![leading, unionRows, domain] (mapsTo 0 1 2))
    (leadingEdges : ∀ row p, EdgeSpec E leading row p ↔ E row unionRows ∧ LeadingCoordinate E domain zero relation row p) :
    ∃ product pairMap, Realize E ![product, supports, domain] (cartesian 0 1 2) ∧
      Realize E ![pairMap, unionRows, product] (injection 0 1 2) ∧
      ∀ row pair, EdgeSpec E pairMap row pair ↔ E row unionRows ∧ ∃ d p,
        EdgeSpec E supportMap row d ∧ EdgeSpec E leading row p ∧ OrderedPairSpec E pair d p := by
  apply exists_jointMapInjection E model supportMaps leadingMaps
  intro x y d p _ _ xs ys xp yp
  exact canonical_rows_separated_by_support_and_leading E model omegaSpec field space finite actionSpec pointwise setup
    zeroValues linear groupsOn replacementsOn groupSub supportFinite groupBound rowsCanonical supportEdges xs ys
    ((leadingEdges x p).mp xp).2 ((leadingEdges y p).mp yp).2





end OAI.PartitionConsistency.InternalJointMapInjection

end

/- InternalProductOfInjections · Frederico Cançado, CC BY 4.0. -/
section

/-! Products of injections in an arbitrary ZF model. -/

namespace OAI.PartitionConsistency.InternalProductOfInjections

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains InternalSetOperations
open InternalFiniteSets InternalEncodedSortedHistories InternalFiniteHistoryCoding InternalCodedSections
open InternalSubsetLexOrder InternalOmegaBounds InternalJointMapInjection
open InternalWordFold InternalLinearBasis InternalFunctionVectorSpace InternalFunctionSpaces InternalFiniteLinearOrder
open InternalFields InternalScalarActionLaws InternalPointwiseLaws InternalCanonicalSpanRows InternalLeadingCoordinateMap

variable {M : Type*} (E : M → M → Prop)

def productValues : Formula 4 := .ex (.ex (.ex (.ex
  ((orderedPair 2 4 5).conj ((edge 0 4 6).conj ((edge 1 5 7).conj (orderedPair 3 6 7)))))))

private theorem realize_productValues (f g input output : M) :
    Realize E ![f, g, input, output] productValues ↔ ∃ a b c d,
      OrderedPairSpec E input a b ∧ EdgeSpec E f a c ∧ EdgeSpec E g b d ∧ OrderedPairSpec E output c d := by
  simp [productValues, Realize, realize_orderedPair, realize_edge]

/-- The componentwise product of two internal injections is an injection. -/
theorem exists_productOfInjections (model : Models E ZF)
    {left right leftTarget rightTarget source f g : M}
    (sourceCart : Realize E ![source, left, right] (cartesian 0 1 2))
    (fInj : Realize E ![f, left, leftTarget] (injection 0 1 2))
    (gInj : Realize E ![g, right, rightTarget] (injection 0 1 2)) :
    ∃ target h, Realize E ![target, leftTarget, rightTarget] (cartesian 0 1 2) ∧
      Realize E ![h, source, target] (injection 0 1 2) ∧
      ∀ input output, EdgeSpec E h input output ↔ E input source ∧ ∃ a b c d,
        OrderedPairSpec E input a b ∧ EdgeSpec E f a c ∧ EdgeSpec E g b d ∧ OrderedPairSpec E output c d := by
  obtain ⟨target, targetCart⟩ := exists_cartesian E model leftTarget rightTarget
  have fi := (realize_injection E ![f, left, leftTarget] 0 1 2).mp fInj
  have gi := (realize_injection E ![g, right, rightTarget] 0 1 2).mp gInj
  have fm := (realize_mapsTo E ![f, left, leftTarget] 0 1 2).mp fi.1
  have gm := (realize_mapsTo E ![g, right, rightTarget] 0 1 2).mp gi.1
  have env (input output : M) : Fin.snoc (Fin.snoc ![f, g] input) output = ![f, g, input, output] := by
    funext i; fin_cases i <;> rfl
  have total (input : M) (hin : E input source) :
      ∃! output, Realize E (Fin.snoc (Fin.snoc ![f, g] input) output) productValues := by
    obtain ⟨a, b, ha, hb, pair⟩ := ((realize_cartesian E ![source, left, right] 0 1 2).mp sourceCart input).mp hin
    obtain ⟨c, fc, uc⟩ := ((realize_functionOn E ![f, left] 0 1).mp fm.1).2 a ha
    obtain ⟨d, gd, ud⟩ := ((realize_functionOn E ![g, right] 0 1).mp gm.1).2 b hb
    obtain ⟨output, outPair⟩ := orderedPair_exists E model c d
    refine ⟨output, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc ![f, g] input) output) productValues
      rw [env]
      exact (realize_productValues E f g input output).mpr ⟨a, b, c, d, pair, fc, gd, outPair⟩
    · intro other h
      rw [env] at h
      obtain ⟨a', b', c', d', pair', fc', gd', otherPair⟩ := (realize_productValues E f g input other).mp h
      obtain ⟨aa, bb⟩ := orderedPair_injective E pair' pair
      subst a'; subst b'
      have cc := (uc c' fc').trans (uc c fc).symm
      have dd := (ud d' gd').trans (ud d gd).symm
      subst c'; subst d'
      exact orderedPair_unique E model otherPair outPair
  obtain ⟨h, on, raw⟩ := exists_functionGraph E model productValues ![f, g] source total
  have edges (input output : M) : EdgeSpec E h input output ↔ E input source ∧ ∃ a b c d,
      OrderedPairSpec E input a b ∧ EdgeSpec E f a c ∧ EdgeSpec E g b d ∧ OrderedPairSpec E output c d := by
    have hraw := raw input output
    rw [env] at hraw
    exact (realize_edge E ![h, input, output] 0 1 2).symm.trans
      (hraw.trans (and_congr_right fun _ => realize_productValues E f g input output))
  have maps : Realize E ![h, source, target] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![h, source, target] 0 1 2).mpr ⟨on, ?_⟩
    intro input output hin edge
    obtain ⟨_, a, b, c, d, pair, fc, gd, outPair⟩ := (edges input output).mp edge
    obtain ⟨a', b', ha, hb, pair'⟩ := ((realize_cartesian E ![source, left, right] 0 1 2).mp sourceCart input).mp hin
    obtain ⟨aa, bb⟩ := orderedPair_injective E pair' pair
    subst a'; subst b'
    exact ((realize_cartesian E ![target, leftTarget, rightTarget] 0 1 2).mp targetCart output).mpr
      ⟨c, d, fm.2 a c ha fc, gm.2 b d hb gd, outPair⟩
  have inj : Realize E ![h, source, target] (injection 0 1 2) := by
    refine (realize_injection E ![h, source, target] 0 1 2).mpr ⟨maps, ?_⟩
    intro first second output hf hs ef es
    obtain ⟨_, a, b, c, d, firstPair, fc, gd, outFirst⟩ := (edges first output).mp ef
    obtain ⟨_, a', b', c', d', secondPair, fc', gd', outSecond⟩ := (edges second output).mp es
    obtain ⟨cc, dd⟩ := orderedPair_injective E outSecond outFirst
    subst c'; subst d'
    obtain ⟨x, y, hx, hy, p⟩ := ((realize_cartesian E ![source, left, right] 0 1 2).mp sourceCart first).mp hf
    obtain ⟨xx, yy⟩ := orderedPair_injective E p firstPair
    subst x; subst y
    obtain ⟨x', y', hx', hy', p'⟩ := ((realize_cartesian E ![source, left, right] 0 1 2).mp sourceCart second).mp hs
    obtain ⟨xx', yy'⟩ := orderedPair_injective E p' secondPair
    subst x'; subst y'
    have aa := fi.2 a a' c hx hx' fc fc'
    have bb := gi.2 b b' d hy hy' gd gd'
    subst a'; subst b'
    exact orderedPair_unique E model firstPair secondPair
  exact ⟨target, h, targetCart, inj, edges⟩

/-- If a carrier embeds in an ordinal powerset, then the product of any
internal family of its finite subsets with the carrier also embeds in an
ordinal powerset, without assuming Choice. -/
theorem finiteSupports_product_coded (model : Models E ZF)
    {w carrier supports product : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (coded : CodedByOrdinalPowerset E carrier)
    (familySpec : ∀ s, E s supports → Realize E ![s] finiteFormula ∧ ∀ x, E x s → E x carrier)
    (productCart : Realize E ![product, supports, carrier] (cartesian 0 1 2)) :
    CodedByOrdinalPowerset E product := by
  obtain ⟨kappa, target, embedding, ordKappa, targetPower, embeddingInj⟩ := coded
  obtain ⟨relation, linear⟩ := exists_order_of_subsetEmbedding E model ordKappa targetPower embeddingInj
  obtain ⟨histories, historyRange, historyInj, _, historyFinite⟩ :=
    exists_encodedSortedHistoryInjection E model omegaSpec linear familySpec embeddingInj
  obtain ⟨historyPairs, productMap, historyCart, productInj, _⟩ :=
    exists_productOfInjections E model productCart historyInj embeddingInj
  have pairData (pair : M) (hpair : E pair historyPairs) : ∃ history value index,
      OrderedPairSpec E pair history value ∧ E index w ∧
        Realize E ![history, index, target] (injection 0 1 2) ∧ E value target := by
    obtain ⟨history, value, hh, hv, pairSpec⟩ :=
      ((realize_cartesian E ![historyPairs, historyRange, target] 0 1 2).mp historyCart pair).mp hpair
    obtain ⟨n, hn, historyInj⟩ := historyFinite history hh
    exact ⟨history, value, n, pairSpec, hn, historyInj, hv⟩
  obtain ⟨ordinal, power, codes, ord, powerSpec, codeInj⟩ :=
    injectiveHistories_with_values_coded E model (omega_is_ordinal E model omegaSpec) ordKappa targetPower pairData
  obtain ⟨composed, composedInj⟩ := exists_composition_injection E model productInj codeInj
  exact ⟨ordinal, power, composed, ord, powerSpec, composedInj⟩

/-- Any set injected into such a finite-support product is itself coded by
an ordinal powerset. -/
theorem embeds_finiteSupports_product_coded (model : Models E ZF)
    {w carrier supports product rows rowMap : M}
    (omegaSpec : Realize E ![w] (omega 0)) (coded : CodedByOrdinalPowerset E carrier)
    (familySpec : ∀ s, E s supports → Realize E ![s] finiteFormula ∧ ∀ x, E x s → E x carrier)
    (productCart : Realize E ![product, supports, carrier] (cartesian 0 1 2))
    (rowInj : Realize E ![rowMap, rows, product] (injection 0 1 2)) : CodedByOrdinalPowerset E rows := by
  obtain ⟨ordinal, power, map, ord, powerSpec, inj⟩ :=
    finiteSupports_product_coded E model omegaSpec coded familySpec productCart
  obtain ⟨composed, composedInj⟩ := exists_composition_injection E model rowInj inj
  exact ⟨ordinal, power, composed, ord, powerSpec, composedInj⟩

/-- The canonical replacement-row family is ordinal-powerset coded when
the coordinate domain is, under the stated support and leading-map hypotheses. -/
theorem canonicalRows_coded (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval supports groups relation replacements unionRows supportMap leading : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ a b, EdgeSpec E zeroVector a b ↔ E a domain ∧ b = zero)
    (linear : LinearOn E relation domain) (coded : CodedByOrdinalPowerset E domain)
    (groupsOn : Realize E ![groups, supports] (functionOn 0 1))
    (replacementsOn : Realize E ![replacements, supports] (functionOn 0 1))
    (groupSub : ∀ d group, E d supports → EdgeSpec E groups d group → ∀ v, E v group → E v vectors)
    (supportSpec : ∀ d, E d supports → Realize E ![d] finiteFormula ∧ ∀ x, E x d → E x domain)
    (groupBound : ∀ d group, E d supports → EdgeSpec E groups d group →
      ∀ v q a, E v group → EdgeSpec E v q a → a ≠ zero → E q d)
    (rowsCanonical : ∀ d group rows, E d supports → EdgeSpec E groups d group → EdgeSpec E replacements d rows →
      CanonicalSpanRows E w scalars vectors group zero zeroVector alphabet eval domain relation one rows)
    (supportMaps : Realize E ![supportMap, unionRows, supports] (mapsTo 0 1 2))
    (supportEdges : ∀ row d, EdgeSpec E supportMap row d ↔ E row unionRows ∧ E d supports ∧
      ∃ rows, EdgeSpec E replacements d rows ∧ E row rows)
    (leadingMaps : Realize E ![leading, unionRows, domain] (mapsTo 0 1 2))
    (leadingEdges : ∀ row p, EdgeSpec E leading row p ↔ E row unionRows ∧ LeadingCoordinate E domain zero relation row p) :
    CodedByOrdinalPowerset E unionRows := by
  obtain ⟨product, pairMap, cart, inj, _⟩ := canonical_rows_inject_into_supports_times_domain E model omegaSpec
    field space finite actionSpec pointwise setup zeroValues linear groupsOn replacementsOn groupSub
    (fun d hd => (supportSpec d hd).1) groupBound rowsCanonical supportMaps supportEdges leadingMaps leadingEdges
  exact embeds_finiteSupports_product_coded E model omegaSpec coded supportSpec cart inj








end OAI.PartitionConsistency.InternalProductOfInjections

end

/- InternalFiniteCoordinateIndependence · Frederico Cançado, CC BY 4.0. -/
section

/-! Coordinate units form an independent family in the finite-support space. -/

namespace OAI.PartitionConsistency.InternalFiniteCoordinateIndependence

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis InternalFields InternalFunctionSpaces InternalFunctionVectorSpace
open InternalPointwiseLaws InternalPointwiseOperations InternalScalarActionLaws InternalCoordinateFamily InternalCoordinateVectors
open InternalCoordinateIndependence InternalIndependentSubsets

variable {M : Type*} (E : M → M → Prop)

/-- The coordinate units of a finite-support function space form one
internal, injectively indexed independent family. -/
theorem exists_independent_finiteCoordinateUnits (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorAdd action actionProduct
      alphabet vectorProduct vectorEval zeroVector : M}
    (hOmega : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (zeroIn : E zeroVector vectors)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero) :
    ∃ units unitImage, Realize E ![units, domain, vectors] (injection 0 1 2) ∧
      (∀ coordinate unit, EdgeSpec E units coordinate unit → ∀ x y,
        EdgeSpec E unit x y ↔ E x domain ∧
          ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero))) ∧
      (∀ unit, E unit unitImage ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit) ∧
      Independent E w scalars vectors unitImage zero zeroVector alphabet vectorEval := by
  obtain ⟨fullSpace, full⟩ := exists_functionSpace E model domain scalars
  obtain ⟨units, fullInj, unitValues⟩ := exists_coordinateUnitFamily E model
    field.scalarLaws.addGroup.1 field.scalarLaws.oneIn field.distinct.symm full
  have fullInfo := (realize_injection E ![units, domain, fullSpace] 0 1 2).mp fullInj
  have fullMap := (realize_mapsTo E ![units, domain, fullSpace] 0 1 2).mp fullInfo.1
  have finiteMap : Realize E ![units, domain, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![units, domain, vectors] 0 1 2).mpr ⟨fullMap.1, ?_⟩
    intro coordinate unit hc edge
    obtain ⟨canonical, maps, values, support, supportFinite, supportSpec⟩ :=
      exists_coordinateVector E model field.scalarLaws.addGroup.1 field.scalarLaws.oneIn field.distinct.symm hc
    have unitGraph := ((unitValues coordinate unit).mp edge).2.1
    have canonicalGraph := ((realize_mapsTo E ![canonical, domain, scalars] 0 1 2).mp maps).1
    have equal : unit = canonical := graph_eq_of_edges E model unitGraph canonicalGraph
      (fun x y => (((unitValues coordinate unit).mp edge).2.2 x y).trans (values x y).symm)
    subst unit
    exact (finite canonical).mpr ⟨maps, support, supportFinite, supportSpec⟩
  have unitInj : Realize E ![units, domain, vectors] (injection 0 1 2) :=
    (realize_injection E ![units, domain, vectors] 0 1 2).mpr ⟨finiteMap, fullInfo.2⟩
  obtain ⟨unitImage, imageSpec⟩ := exists_image E model fullMap.1 (fun _ h => h)
  have values (coordinate unit : M) (edge : EdgeSpec E units coordinate unit) (x y : M) :
      EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)) :=
    ((unitValues coordinate unit).mp edge).2.2 x y
  refine ⟨units, unitImage, unitInj, values, imageSpec, ?_, ?_⟩
  · intro unit hu
    obtain ⟨coordinate, hc, edge⟩ := (imageSpec unit).mp hu
    exact ((realize_mapsTo E ![units, domain, vectors] 0 1 2).mp finiteMap).2 coordinate unit hc edge
  · intro code coefficients combination zeroFold
    exact coordinate_units_independent E model hOmega field (fun f hf => ((finite f).mp hf).1)
      actionCart actionMap addSpec actionSpec setup zeroIn zeroValues unitInj values imageSpec combination zeroFold



end OAI.PartitionConsistency.InternalFiniteCoordinateIndependence

end

/- InternalFiniteCoordinateSpanning · Frederico Cançado, CC BY 4.0. -/
section

/-! Reconstruction of finitely supported vectors from their coordinate units. -/

namespace OAI.PartitionConsistency.InternalFiniteCoordinateSpanning

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordCodes InternalWordFold InternalWordInduction InternalLinearBasis InternalFunctionSpaces
open InternalFunctionVectorSpace InternalFields InternalPointwiseLaws InternalPointwiseOperations
open InternalScalarActionLaws InternalCoordinateIndependence InternalIndependentSubsets
open InternalIndexedCombination InternalCoordinateEvaluation InternalCoordinateTrackerFold InternalPrefixTracker
open InternalFiniteSets InternalFiniteOrdinalTypes

variable {M : Type*} (E : M → M → Prop)

/-- Every finitely supported function is a finite linear combination of the
corresponding coordinate units. -/
theorem finiteCoordinateUnits_span (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorAdd action actionProduct
      alphabet vectorProduct vectorEval zeroVector units unitImage : M}
    (hOmega : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (zeroIn : E zeroVector vectors)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit → ∀ x y,
      EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (imageSpec : ∀ unit, E unit unitImage ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit) :
    ∀ vector, E vector vectors → ∃ code coefficients,
      Combination E w scalars unitImage alphabet code coefficients ∧
        WordFold E w alphabet vectorEval vectors zeroVector code vector := by
  classical
  intro vector vectorIn
  obtain ⟨vectorMaps, support, supportFinite, supportSpec⟩ := (finite vector).mp vectorIn
  obtain ⟨w', hw', n, hn, tags, tagsInjSupport, tagsSurj⟩ := (realize_finiteFormula E support).mp supportFinite
  have omegaEq := omega_unique E model hw' hOmega
  subst w'
  have supportSub (x : M) (hx : E x support) : E x domain := ((supportSpec x).mp hx).1
  have tagsInj : Realize E ![tags, n, domain] (injection 0 1 2) :=
    injection_of_codomain_subset E tagsInjSupport supportSub
  have tagsInfo := (realize_injection E ![tags, n, domain] 0 1 2).mp tagsInj
  have tagsMap := (realize_mapsTo E ![tags, n, domain] 0 1 2).mp tagsInfo.1
  have originalTags := (realize_injection E ![tags, n, support] 0 1 2).mp tagsInjSupport
  have originalMap := (realize_mapsTo E ![tags, n, support] 0 1 2).mp originalTags.1
  have unitsInfo := (realize_injection E ![units, domain, vectors] 0 1 2).mp unitInj
  have unitsMap := (realize_mapsTo E ![units, domain, vectors] 0 1 2).mp unitsInfo.1
  have unitsImageMap : Realize E ![units, domain, unitImage] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![units, domain, unitImage] 0 1 2).mpr
      ⟨unitsMap.1, fun coordinate unit hc edge => (imageSpec unit).mpr ⟨coordinate, hc, edge⟩⟩
  obtain ⟨unitTags, unitTagsMap, unitTagsEdges⟩ := exists_composition E model tagsInfo.1 unitsImageMap
  have unitTagsInj : Realize E ![unitTags, n, unitImage] (injection 0 1 2) := by
    refine (realize_injection E ![unitTags, n, unitImage] 0 1 2).mpr ⟨unitTagsMap, ?_⟩
    intro i j unit hi hj ei ej
    obtain ⟨_, ci, ti, ui⟩ := (unitTagsEdges i unit).mp ei
    obtain ⟨_, cj, tj, uj⟩ := (unitTagsEdges j unit).mp ej
    have same := unitsInfo.2 ci cj unit (tagsMap.2 i ci hi ti) (tagsMap.2 j cj hj tj) ui uj
    exact tagsInfo.2 i j ci hi hj ti (same.symm ▸ tj)
  obtain ⟨coefficients, coeffMap, coeffEdges⟩ := exists_composition E model tagsInfo.1 vectorMaps
  have imageSub (unit : M) (h : E unit unitImage) : E unit vectors := by
    obtain ⟨coordinate, hc, edge⟩ := (imageSpec unit).mp h
    exact unitsMap.2 coordinate unit hc edge
  obtain ⟨code, word, combination, codePair, wordMap, wordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 imageSub unitTagsInj coeffMap
  have codeSpec := (realize_wordCode E ![w, alphabet, code] 0 1 2).mpr ⟨n, hn, word, wordMap, codePair⟩
  obtain ⟨result, ⟨resultIn, resultFold⟩, _⟩ :=
    existsUnique_wordFold E model hOmega setup.2.1 setup.2.2.1 zeroIn codeSpec
  have fold := (realize_wordFold E ![w, alphabet, vectorEval, vectors, zeroVector, code, result] 0 1 2 3 4 5 6).mp resultFold
  have wordTerms (i : M) (hi : E i n) : ∃ coefficient coordinate unit letter,
      EdgeSpec E coefficients i coefficient ∧ EdgeSpec E tags i coordinate ∧
      EdgeSpec E units coordinate unit ∧ EdgeSpec E word i letter ∧
      OrderedPairSpec E letter coefficient unit := by
    have wordInfo := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap
    obtain ⟨letter, letterEdge, _⟩ := ((realize_functionOn E ![word, n] 0 1).mp wordInfo.1).2 i hi
    obtain ⟨_, coefficient, unit, ce, ue, pair⟩ := (wordEdges i letter).mp letterEdge
    obtain ⟨_, coordinate, te, uedge⟩ := (unitTagsEdges i unit).mp ue
    exact ⟨coefficient, coordinate, unit, letter, ce, te, uedge, letterEdge, pair⟩
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have vectorInfo := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp vectorMaps
  have resultMaps := ((finite result).mp resultIn).1
  have resultInfo := (realize_mapsTo E ![result, domain, scalars] 0 1 2).mp resultMaps
  have sameCoordinates (target value : M) (edge : EdgeSpec E vector target value) :
      EdgeSpec E result target value := by
    have targetIn := edge_mem_domain E vectorInfo.1 edge
    obtain ⟨evaluation, _, evalValues⟩ := exists_coordinateEvaluation E model targetIn (fun f hf => ((finite f).mp hf).1)
    obtain ⟨scalarProduct, scalarEval, scalarProductCart, scalarEvalMap, scalarValues⟩ :=
      exists_scalarCombinationStep E model targetIn (fun f hf => ((finite f).mp hf).1)
        scalarCart field.scalarLaws.addGroup.2.2.1 field.scalarLaws.mulMap setup.1
    obtain ⟨k, _, succK⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 n hn
    have targetCase : (∃ i, E i n ∧ EdgeSpec E tags i target ∧ EdgeSpec E coefficients i value) ∨
        (¬ HasTag E tags target n ∧ value = zero) := by
      by_cases inSupport : E target support
      · obtain ⟨i, hi, tag⟩ := ((realize_surjection E ![tags, n, support] 0 1 2).mp tagsSurj).2 target inSupport
        exact .inl ⟨i, hi, tag, (coeffEdges i value).mpr ⟨hi, target, tag, edge⟩⟩
      · have noTag : ¬ HasTag E tags target n := by
          rintro ⟨i, hi, tag⟩
          exact inSupport (originalMap.2 i target hi tag)
        have valueZero : value = zero := by
          by_contra nonzero
          exact inSupport ((supportSpec target).mpr ⟨targetIn, value, edge, nonzero⟩)
        exact .inr ⟨noTag, valueZero⟩
    have scalarFold := tracker_computes_coordinateFold E model hOmega hn succK field scalarCart scalarValues
      wordMap codePair tagsInj coeffMap targetIn (fun c u e => unitValues c u e target) wordTerms targetCase
    exact coordinate_wordFold_simulation E model hOmega targetIn (fun f hf => ((finite f).mp hf).1) scalarCart
      field.scalarLaws.addGroup.2.2.1 field.scalarLaws.mulMap actionCart actionMap addSpec actionSpec setup
      scalarProductCart scalarEvalMap scalarValues evalValues zeroIn zeroValues fold scalarFold
  have equal : result = vector := graph_eq_of_edges E model resultInfo.1 vectorInfo.1 (fun target value => by
    constructor
    · intro resultEdge
      have targetIn := edge_mem_domain E resultInfo.1 resultEdge
      obtain ⟨v, vectorEdge, _⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp vectorInfo.1).2 target targetIn
      have resultEdge' := sameCoordinates target v vectorEdge
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![result, domain] 0 1).mp resultInfo.1).2 target targetIn
      exact ((unique value resultEdge).trans (unique v resultEdge').symm).symm ▸ vectorEdge
    · exact sameCoordinates target value)
  exact ⟨code, coefficients, combination, equal ▸ fold⟩

/-- In an arbitrary model of ZF, the coordinate units form a basis of the
finitely supported function vector space. -/
theorem exists_finiteCoordinateBasis (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd action actionProduct zeroVector : M}
    (hOmega : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero) :
    ∃ alphabet vectorProduct vectorEval units unitImage,
      CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval ∧
      Realize E ![units, domain, vectors] (injection 0 1 2) ∧
      (∀ coordinate unit, EdgeSpec E units coordinate unit → ∀ x y,
        EdgeSpec E unit x y ↔ E x domain ∧
          ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero))) ∧
      (∀ unit, E unit unitImage ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit) ∧
      BasisSpec E w scalars vectors unitImage zero zeroVector alphabet vectorEval := by
  have addCart : Realize E ![vectorSquare, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![vectorSquare, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![vectorSquare, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨alphabet, vectorProduct, vectorEval, setup⟩ :=
    exists_combinationSetup E model space.productCart space.actionMap addCart space.additiveGroup.2.2.1
  obtain ⟨units, unitImage, unitInj, unitValues, imageSpec, independent⟩ :=
    InternalFiniteCoordinateIndependence.exists_independent_finiteCoordinateUnits E model hOmega field finite
      space.productCart space.actionMap addSpec actionSpec setup space.additiveGroup.1 zeroValues
  have spans := finiteCoordinateUnits_span E model hOmega field finite space.productCart space.actionMap
    addSpec actionSpec setup space.additiveGroup.1 zeroValues unitInj unitValues imageSpec
  exact ⟨alphabet, vectorProduct, vectorEval, units, unitImage, setup, unitInj, unitValues, imageSpec,
    independent.1, spans, independent.2⟩




end OAI.PartitionConsistency.InternalFiniteCoordinateSpanning

end

/- InternalFiniteRankFormula · Frederico Cançado, CC BY 4.0. -/
section

/-! First-order finite rank counterexample predicate. -/

namespace OAI.PartitionConsistency.InternalFiniteRankFormula

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalLinearBasis InternalIndependentSubsets InternalIndependentFormula InternalLinearSpan

variable {M : Type*} (E : M → M → Prop)

def spannedFormula {n : ℕ} (w scalars vectors generating zero alphabet eval point : Fin n) : Formula n :=
  rename ![w, scalars, vectors, generating, zero, alphabet, eval, point] spanned

theorem realize_spannedFormula {n : ℕ} (v : Fin n → M)
    (w scalars vectors generating zero alphabet eval point : Fin n) :
    Realize E v (spannedFormula w scalars vectors generating zero alphabet eval point) ↔
      Spanned E (v w) (v scalars) (v vectors) (v generating) (v zero) (v alphabet) (v eval) (v point) := by
  have env : v ∘ ![w, scalars, vectors, generating, zero, alphabet, eval, point] =
      ![v w, v scalars, v vectors, v generating, v zero, v alphabet, v eval, v point] := by
    funext i; fin_cases i <;> rfl
  simp only [spannedFormula, realize_rename, env]
  have env2 : Fin.snoc ![v w, v scalars, v vectors, v generating, v zero, v alphabet, v eval] (v point) =
      ![v w, v scalars, v vectors, v generating, v zero, v alphabet, v eval, v point] := by
    funext i; fin_cases i <;> rfl
  rw [← env2]
  exact realize_spanned E (v w) (v scalars) (v vectors) (v generating) (v zero) (v alphabet) (v eval) (v point)

/-- A counterexample consists of an m-element basis subset and an
independent family of successor(m) elements contained in its span. -/
def rankCounterexample : Formula 9 :=
  let conditions : Formula 14 :=
    (successor 13 8).conj <| (injection 11 8 9).conj <| (surjection 11 8 9).conj <|
    (injection 12 13 10).conj <| (surjection 12 13 10).conj <| (subset 9 7).conj <|
    (independentFormula 0 1 2 10 3 4 5 6).conj <|
      .all ((Formula.mem 14 10).imp (spannedFormula 0 1 2 9 4 5 6 14))
  .ex <| .ex <| .ex <| .ex <| .ex conditions

def rankClaim : Formula 9 := rankCounterexample.neg

theorem realize_rankCounterexample (w scalars vectors scalarZero zero alphabet eval basis m : M) :
    Realize E ![w, scalars, vectors, scalarZero, zero, alphabet, eval, basis, m] rankCounterexample ↔
      ∃ d generating coordEnum familyEnum successorSize,
        SuccessorSpec E successorSize m ∧
        Realize E ![coordEnum, m, d] (injection 0 1 2) ∧
        Realize E ![coordEnum, m, d] (surjection 0 1 2) ∧
        Realize E ![familyEnum, successorSize, generating] (injection 0 1 2) ∧
        Realize E ![familyEnum, successorSize, generating] (surjection 0 1 2) ∧
        (∀ b, E b d → E b basis) ∧
        Independent E w scalars vectors generating scalarZero zero alphabet eval ∧
        ∀ v, E v generating → Spanned E w scalars vectors d zero alphabet eval v := by
  simp [rankCounterexample, Realize, realize_successor, realize_injection, realize_surjection,
    realize_subset, realize_independentFormula, realize_spannedFormula,
    Fin.snoc, Fin.castLT, Fin.castPred]



end OAI.PartitionConsistency.InternalFiniteRankFormula

end

/- InternalLinearMapZero · Frederico Cançado, CC BY 4.0. -/
section

/-! An internal linear map preserves the vector zero. -/

namespace OAI.PartitionConsistency.InternalLinearMapZero

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFields InternalBasisNonzero InternalProjectionLinearity

variable {M : Type*} (E : M → M → Prop)

/-- Every internal linear endomorphism maps the zero vector to itself. -/
theorem linearMap_zero (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action operator : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (linear : LinearMapSpec E scalars vectors add action operator) : EdgeSpec E operator zero zero := by
  have zeroIn := space.additiveGroup.1
  have info := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  obtain ⟨image, imageEdge, _⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp info.1).2 zero zeroIn
  have imageIn := info.2 zero image zeroIn imageEdge
  have actionValue (v : M) (hv : E v vectors) : ∃ result, E result vectors ∧ StepValue E action scalarZero v result := by
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model scalarZero v
    have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
      ⟨scalarZero, v, field.scalarLaws.addGroup.1, hv, ordered⟩
    have actionInfo := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
    obtain ⟨result, edge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionInfo.1).2 pair pairIn
    exact ⟨result, actionInfo.2 pair result pairIn edge, pair, ordered, edge⟩
  obtain ⟨a, _, first⟩ := actionValue zero zeroIn
  obtain ⟨b, _, second⟩ := actionValue image imageIn
  have ea := zeroScalar_action E model field space zeroIn first
  have eb := zeroScalar_action E model field space imageIn second
  subst a
  subst b
  have same := linear.2.2 scalarZero zero zero image image zero field.scalarLaws.addGroup.1 zeroIn first imageEdge imageEdge second
  exact same ▸ imageEdge



end OAI.PartitionConsistency.InternalLinearMapZero

end

/- InternalLinearComplement · Frederico Cançado, CC BY 4.0. -/
section

/-! The complementary endomorphism of an internal linear map. -/

namespace OAI.PartitionConsistency.InternalLinearComplement

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionVectorSpace InternalFields
open InternalProjectionLinearity InternalCoefficientDifference InternalCommutativeMedial

variable {M : Type*} (E : M → M → Prop)

private theorem add_left_cancel (model : Models E ZF) {carrier square add zero a b c result : M}
    (group : GroupTable E carrier square add zero)
    (ha : E a carrier) (hb : E b carrier) (hc : E c carrier)
    (ab : StepValue E add a b result) (ac : StepValue E add a c result) : b = c := by
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  obtain ⟨inv, invIn, _, invA⟩ := group.2.2.2.2.2 a ha
  have resultIn : E result carrier := by
    obtain ⟨p, ordered, edge⟩ := ab
    have pIn := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp cart p).mpr ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![add, square, carrier] 0 1 2).mp group.2.2.1).2 p result pIn edge
  obtain ⟨out, ⟨_, invResult⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 invIn resultIn
  have first := group.2.2.2.1 inv a b zero result b out invIn ha hb invA ab
    (group.2.2.2.2.1 b hb).1 invResult
  have second := group.2.2.2.1 inv a c zero result c out invIn ha hc invA ac
    (group.2.2.2.2.1 c hc).1 invResult
  exact first.trans second.symm

/-- Given a linear endomorphism `T`, construct the linear map `I - T`;
the pointwise equation characterizes it without choosing inverses. -/
theorem exists_linearComplement (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action operator : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (linear : LinearMapSpec E scalars vectors add action operator) :
    ∃ complement, LinearMapSpec E scalars vectors add action complement ∧
      ∀ x tx cx, E x vectors → EdgeSpec E operator x tx → EdgeSpec E complement x cx → StepValue E add tx cx x := by
  let identity : Formula 2 := Formula.equal 0 1
  obtain ⟨idGraph, idOn, idEdges⟩ := exists_functionGraph E model identity Fin.elim0 vectors (by
    intro x _; exact ⟨x, rfl, fun y h => h.symm⟩)
  have idSpec (a b : M) : EdgeSpec E idGraph a b ↔ E a vectors ∧ a = b := by
    have meaning : Realize E (Fin.snoc (Fin.snoc Fin.elim0 a) b) identity ↔ a = b := by rfl
    exact (realize_edge E ![idGraph, a, b] 0 1 2).symm.trans
      ((idEdges a b).trans (and_congr_right fun _ => meaning))
  have idMap : Realize E ![idGraph, vectors, vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![idGraph, vectors, vectors] 0 1 2).mpr
      ⟨idOn, fun x y _ edge => by obtain ⟨hx, eq⟩ := (idSpec x y).mp edge; exact eq ▸ hx⟩
  obtain ⟨complement, complementMap, equation⟩ :=
    exists_coefficientDifference E model space.additiveGroup space.addComm linear.1 idMap
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  have coInfo := (realize_mapsTo E ![complement, vectors, vectors] 0 1 2).mp complementMap
  have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  have output (f : M) (fIn : E f vectors) : ∃ a c, E a vectors ∧ E c vectors ∧
      EdgeSpec E operator f a ∧ EdgeSpec E complement f c ∧ StepValue E add a c f := by
    obtain ⟨a, ea, _⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 f fIn
    obtain ⟨c, ec, _⟩ := ((realize_functionOn E ![complement, vectors] 0 1).mp coInfo.1).2 f fIn
    exact ⟨a, c, opInfo.2 f a fIn ea, coInfo.2 f c fIn ec, ea, ec,
      equation f a f c fIn ea ((idSpec f f).mpr ⟨fIn, rfl⟩) ec⟩
  have opOut (x y : M) (hx : E x vectors) (edge : EdgeSpec E operator x y) : E y vectors := opInfo.2 x y hx edge
  have coOut (x y : M) (hx : E x vectors) (edge : EdgeSpec E complement x y) : E y vectors := coInfo.2 x y hx edge
  have actionOut (a x y : M) (ha : E a scalars) (hx : E x vectors) (step : StepValue E action a x y) : E y vectors := by
    obtain ⟨p, pp, edge⟩ := step
    have pIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart p).mpr ⟨a, x, ha, hx, pp⟩
    exact ((realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap).2 p y pIn edge
  have addOut (x y z : M) (hx : E x vectors) (hy : E y vectors) (step : StepValue E add x y z) : E z vectors := by
    obtain ⟨p, pp, edge⟩ := step
    have pIn := ((realize_cartesian E ![square, vectors, vectors] 0 1 2).mp cart p).mpr ⟨x, y, hx, hy, pp⟩
    exact ((realize_mapsTo E ![add, square, vectors] 0 1 2).mp space.additiveGroup.2.2.1).2 p z pIn edge
  have actionValue (a x : M) (ha : E a scalars) (hx : E x vectors) : ∃ y, E y vectors ∧ StepValue E action a x y := by
    obtain ⟨p, pp⟩ := orderedPair_exists E model a x
    have pIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart p).mpr ⟨a, x, ha, hx, pp⟩
    have info := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
    obtain ⟨y, edge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp info.1).2 p pIn
    exact ⟨y, info.2 p y pIn edge, p, pp, edge⟩
  refine ⟨complement, ⟨complementMap, ?_, ?_⟩, ?_⟩
  · intro x y z cx cy cz sum hx hy xy ecx ecy ecz csum
    have hz := addOut x y z hx hy xy
    have hcx := coOut x cx hx ecx
    have hcy := coOut y cy hy ecy
    have hcz := coOut z cz hz ecz
    have hsum := addOut cx cy sum hcx hcy csum
    obtain ⟨tx, tX, txIn, tXIn, etx, etX, eqX⟩ := output x hx
    obtain ⟨ty, tY, tyIn, tYIn, ety, etY, eqY⟩ := output y hy
    obtain ⟨tz, tZ, tzIn, tZIn, etz, etZ, eqZ⟩ := output z hz
    obtain ⟨_, _, ux⟩ := ((realize_functionOn E ![complement, vectors] 0 1).mp coInfo.1).2 x hx
    obtain ⟨_, _, uy⟩ := ((realize_functionOn E ![complement, vectors] 0 1).mp coInfo.1).2 y hy
    obtain ⟨_, _, uz⟩ := ((realize_functionOn E ![complement, vectors] 0 1).mp coInfo.1).2 z hz
    have ex := (ux tX etX).trans (ux cx ecx).symm
    have ey := (uy tY etY).trans (uy cy ecy).symm
    have ez := (uz tZ etZ).trans (uz cz ecz).symm
    subst tX; subst tY; subst tZ
    obtain ⟨ts, ⟨tsIn, tSum⟩, _⟩ := existsUnique_stepValue E model cart space.additiveGroup.2.2.1 txIn tyIn
    have sameOp := linear.2.1 x y z tx ty tz ts hx hy xy etx ety etz tSum
    subst ts
    obtain ⟨both, ⟨_, bothStep⟩, _⟩ := existsUnique_stepValue E model cart space.additiveGroup.2.2.1 tzIn hsum
    have medial := commutative_medial E model space.additiveGroup space.addComm txIn hcx tyIn hcy
      eqX eqY tSum csum xy bothStep
    subst both
    exact add_left_cancel E model space.additiveGroup tzIn hcz hsum eqZ bothStep
  · intro scalar x z cx cz scaled hs hx scale ecx ecz projectedScale
    have hz := actionOut scalar x z hs hx scale
    have hcx := coOut x cx hx ecx
    have hcz := coOut z cz hz ecz
    have hscaled := actionOut scalar cx scaled hs hcx projectedScale
    obtain ⟨tx, _, txIn, _, txEdge, _, _⟩ := output x hx
    obtain ⟨tz, _, tzIn, _, tzEdge, _, _⟩ := output z hz
    have eqX := equation x tx x cx hx txEdge ((idSpec x x).mpr ⟨hx, rfl⟩) ecx
    have eqZ := equation z tz z cz hz tzEdge ((idSpec z z).mpr ⟨hz, rfl⟩) ecz
    obtain ⟨scaledT, scaledTIn, scaleT⟩ := actionValue scalar tx hs txIn
    have same := linear.2.2 scalar x z tx tz scaledT hs hx scale txEdge tzEdge scaleT
    subst scaledT
    obtain ⟨sum, ⟨sumIn, sumStep⟩, _⟩ := existsUnique_stepValue E model cart space.additiveGroup.2.2.1 tzIn hscaled
    have distrib := space.vectorDistrib scalar tx cx x tz scaled z sum hs txIn hcx eqX scaleT projectedScale scale sumStep
    subst sum
    exact add_left_cancel E model space.additiveGroup tzIn hcz hscaled eqZ sumStep
  · intro x tx cx hx et ec
    exact equation x tx x cx hx et ((idSpec x x).mpr ⟨hx, rfl⟩) ec

/-- The complement kills each fixed vector and fixes each killed vector. -/
theorem complement_swaps_zero_and_fixed (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action operator complement x cx : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (complementMap : Realize E ![complement, vectors, vectors] (mapsTo 0 1 2))
    (equation : ∀ x tx cx, E x vectors → EdgeSpec E operator x tx → EdgeSpec E complement x cx → StepValue E add tx cx x)
    (xIn : E x vectors) (complementEdge : EdgeSpec E complement x cx) :
    (EdgeSpec E operator x x → cx = zero) ∧ (EdgeSpec E operator x zero → cx = x) := by
  have cxIn := ((realize_mapsTo E ![complement, vectors, vectors] 0 1 2).mp complementMap).2 x cx xIn complementEdge
  constructor
  · intro fixed
    exact add_left_cancel E model space.additiveGroup xIn cxIn space.additiveGroup.1
      (equation x x cx xIn fixed complementEdge) (space.additiveGroup.2.2.2.2.1 x xIn).2
  · intro killed
    exact add_left_cancel E model space.additiveGroup space.additiveGroup.1 cxIn xIn
      (equation x zero cx xIn killed complementEdge) (space.additiveGroup.2.2.2.2.1 x xIn).1




end OAI.PartitionConsistency.InternalLinearComplement

end

/- InternalRankOneLinearMap · Frederico Cançado, CC BY 4.0. -/
section

/-! Rank-one maps from scalar functionals and fixed vectors. -/

namespace OAI.PartitionConsistency.InternalRankOneLinearMap

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalGroupTable InternalFunctionVectorSpace
open InternalAdditiveFunctional InternalProjectionLinearity InternalBasisNonzero InternalFields InternalLinearComplement InternalSubspaceCosets

variable {M : Type*} (E : M → M → Prop)

/-- A scalar linear functional and a fixed vector determine the internal
linear endomorphism `x ↦ functional(x) • vector`. -/
theorem exists_rankOneLinearMap (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action functional pivot : M}
    (scalarGroup : GroupTable E scalars scalarSquare scalarAdd scalarZero)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (functionalSpec : AdditiveFunctional E vectors scalars add scalarAdd functional)
    (functionalScale : ∀ scalar x y a b, E scalar scalars → E x vectors → StepValue E action scalar x y →
      EdgeSpec E functional x a → EdgeSpec E functional y b → StepValue E scalarMul scalar a b)
    (pivotIn : E pivot vectors) :
    ∃ rankOne, LinearMapSpec E scalars vectors add action rankOne ∧
      ∀ x result, EdgeSpec E rankOne x result ↔ E x vectors ∧ ∃ coefficient,
        EdgeSpec E functional x coefficient ∧ StepValue E action coefficient pivot result := by
  let p : Formula 4 := stepValue 0 2 1 3
  have meaning (a result : M) : Realize E (Fin.snoc (Fin.snoc ![action, pivot] a) result) p ↔
      StepValue E action a pivot result := realize_stepValue E _ 0 2 1 3
  have actionInfo := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  have total (a : M) (ha : E a scalars) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![action, pivot] a) result) p := by
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model a pivot
    have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
      ⟨a, pivot, ha, pivotIn, ordered⟩
    obtain ⟨result, edge, unique⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionInfo.1).2 pair pairIn
    refine ⟨result, (meaning a result).mpr ⟨pair, ordered, edge⟩, ?_⟩
    intro other otherSpec
    obtain ⟨otherPair, otherOrdered, otherEdge⟩ := (meaning a other).mp otherSpec
    have same := orderedPair_unique E model otherOrdered ordered
    subst otherPair
    exact unique other otherEdge
  obtain ⟨scalarAction, scalarOn, scalarEdges⟩ := exists_functionGraph E model p ![action, pivot] scalars total
  have scalarSpec (a result : M) : EdgeSpec E scalarAction a result ↔ E a scalars ∧ StepValue E action a pivot result :=
    (realize_edge E ![scalarAction, a, result] 0 1 2).symm.trans
      ((scalarEdges a result).trans (and_congr_right fun _ => meaning a result))
  have scalarMap : Realize E ![scalarAction, scalars, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![scalarAction, scalars, vectors] 0 1 2).mpr ⟨scalarOn, ?_⟩
    intro a result ha edge
    obtain ⟨_, pair, ordered, resultEdge⟩ := (scalarSpec a result).mp edge
    have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
      ⟨a, pivot, ha, pivotIn, ordered⟩
    exact actionInfo.2 pair result pairIn resultEdge
  obtain ⟨rankOne, rankMap, rankEdges⟩ := exists_composition E model functionalSpec.1 scalarMap
  have fInfo := (realize_mapsTo E ![functional, vectors, scalars] 0 1 2).mp functionalSpec.1
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have spec (x result : M) : EdgeSpec E rankOne x result ↔ E x vectors ∧ ∃ coefficient,
      EdgeSpec E functional x coefficient ∧ StepValue E action coefficient pivot result := by
    rw [rankEdges x result]
    constructor
    · rintro ⟨hx, a, fa, edge⟩
      exact ⟨hx, a, fa, ((scalarSpec a result).mp edge).2⟩
    · rintro ⟨hx, a, fa, scale⟩
      exact ⟨hx, a, fa, (scalarSpec a result).mpr ⟨fInfo.2 x a hx fa, scale⟩⟩
  refine ⟨rankOne, ⟨rankMap, ?_, ?_⟩, spec⟩
  · intro x y z px py pz sum hx hy addXY ex ey ez sumStep
    obtain ⟨_, a, fa, scaleA⟩ := (spec x px).mp ex
    obtain ⟨_, b, fb, scaleB⟩ := (spec y py).mp ey
    obtain ⟨hz, c, fc, scaleC⟩ := (spec z pz).mp ez
    have aIn := fInfo.2 x a hx fa
    have bIn := fInfo.2 y b hy fb
    obtain ⟨ab, ⟨_, scalarSum⟩, _⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 aIn bIn
    have same := functionalSpec.2 x y z a b c ab hx hy addXY fa fb fc scalarSum
    subst c
    exact space.scalarDistrib a b ab pivot px py pz sum aIn bIn (fInfo.2 z ab hz fc) pivotIn
      scalarSum scaleA scaleB scaleC sumStep
  · intro scalar x z px pz scaled scalarIn xIn vectorScale ex ez scaledStep
    obtain ⟨_, a, fa, scaleA⟩ := (spec x px).mp ex
    obtain ⟨hz, b, fb, scaleB⟩ := (spec z pz).mp ez
    have aIn := fInfo.2 x a xIn fa
    have bIn := fInfo.2 z b hz fb
    have productStep := functionalScale scalar x z a b scalarIn xIn vectorScale fa fb
    exact space.actionAssoc scalar a b pivot px scaled pz scalarIn aIn bIn pivotIn
      productStep scaleA scaledStep scaleB |>.symm

/-- A rank-one map with a functional normalized at its pivot fixes the pivot. -/
theorem rankOne_fixes_normalized_pivot
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action functional pivot rankOne : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (functionalMap : Realize E ![functional, vectors, scalars] (mapsTo 0 1 2))
    (rankMap : Realize E ![rankOne, vectors, vectors] (mapsTo 0 1 2))
    (rankSpec : ∀ x result, EdgeSpec E rankOne x result ↔ E x vectors ∧ ∃ coefficient,
      EdgeSpec E functional x coefficient ∧ StepValue E action coefficient pivot result)
    (pivotIn : E pivot vectors) (normalized : EdgeSpec E functional pivot one) : EdgeSpec E rankOne pivot pivot := by
  obtain ⟨result, resultEdge, _⟩ := ((realize_functionOn E ![rankOne, vectors] 0 1).mp
    ((realize_mapsTo E ![rankOne, vectors, vectors] 0 1 2).mp rankMap).1).2 pivot pivotIn
  obtain ⟨_, coefficient, coeffEdge, step⟩ := (rankSpec pivot result).mp resultEdge
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![functional, vectors] 0 1).mp
    ((realize_mapsTo E ![functional, vectors, scalars] 0 1 2).mp functionalMap).1).2 pivot pivotIn
  have same := (unique coefficient coeffEdge).trans (unique one normalized).symm
  subst coefficient
  have resultEq := space.actionUnit pivot result pivotIn step
  exact resultEq ▸ resultEdge

/-- A rank-one map kills every vector in the functional's kernel. -/
theorem rankOne_kills_kernel (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action functional pivot rankOne x : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (functionalMap : Realize E ![functional, vectors, scalars] (mapsTo 0 1 2))
    (rankMap : Realize E ![rankOne, vectors, vectors] (mapsTo 0 1 2))
    (rankSpec : ∀ x result, EdgeSpec E rankOne x result ↔ E x vectors ∧ ∃ coefficient,
      EdgeSpec E functional x coefficient ∧ StepValue E action coefficient pivot result)
    (pivotIn : E pivot vectors) (xIn : E x vectors) (kernel : EdgeSpec E functional x scalarZero) :
    EdgeSpec E rankOne x zero := by
  obtain ⟨result, resultEdge, _⟩ := ((realize_functionOn E ![rankOne, vectors] 0 1).mp
    ((realize_mapsTo E ![rankOne, vectors, vectors] 0 1 2).mp rankMap).1).2 x xIn
  obtain ⟨_, coefficient, coeffEdge, step⟩ := (rankSpec x result).mp resultEdge
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![functional, vectors] 0 1).mp
    ((realize_mapsTo E ![functional, vectors, scalars] 0 1 2).mp functionalMap).1).2 x xIn
  have same := (unique coefficient coeffEdge).trans (unique scalarZero kernel).symm
  subst coefficient
  exact (zeroScalar_action E model field space pivotIn step) ▸ resultEdge

/-- A normalized functional yields a linear elimination map that kills the
pivot and fixes the entire kernel of the functional. -/
theorem exists_pivotElimination (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action functional pivot : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (functionalSpec : AdditiveFunctional E vectors scalars add scalarAdd functional)
    (functionalScale : ∀ scalar x y a b, E scalar scalars → E x vectors → StepValue E action scalar x y →
      EdgeSpec E functional x a → EdgeSpec E functional y b → StepValue E scalarMul scalar a b)
    (pivotIn : E pivot vectors) (normalized : EdgeSpec E functional pivot one) :
    ∃ elimination, LinearMapSpec E scalars vectors add action elimination ∧
      EdgeSpec E elimination pivot zero ∧
      (∀ x, E x vectors → EdgeSpec E functional x scalarZero → EdgeSpec E elimination x x) ∧
      (∀ x y, E x vectors → EdgeSpec E elimination x y → EdgeSpec E functional y scalarZero) ∧
      (∀ subspace, SubspaceClosure E scalars vectors add zero action subspace → E pivot subspace →
        ∀ x y, E x subspace → EdgeSpec E elimination x y → E y subspace) ∧
      ∀ x, E x vectors → EdgeSpec E elimination x zero → ∃ coefficient, E coefficient scalars ∧
        StepValue E action coefficient pivot x := by
  obtain ⟨rankOne, rankLinear, rankSpec⟩ :=
    exists_rankOneLinearMap E model field.scalarLaws.addGroup space functionalSpec functionalScale pivotIn
  obtain ⟨elimination, eliminationLinear, equation⟩ := exists_linearComplement E model space rankLinear
  have elimInfo := (realize_mapsTo E ![elimination, vectors, vectors] 0 1 2).mp eliminationLinear.1
  obtain ⟨pivotImage, pivotEdge, _⟩ := ((realize_functionOn E ![elimination, vectors] 0 1).mp elimInfo.1).2 pivot pivotIn
  have rankFixed := rankOne_fixes_normalized_pivot E space functionalSpec.1 rankLinear.1 rankSpec pivotIn normalized
  have pivotZero := (complement_swaps_zero_and_fixed E model space eliminationLinear.1 equation pivotIn pivotEdge).1 rankFixed
  refine ⟨elimination, eliminationLinear, pivotZero ▸ pivotEdge, ?_, ?_, ?_, ?_⟩
  · intro x xIn kernel
    obtain ⟨image, imageEdge, _⟩ := ((realize_functionOn E ![elimination, vectors] 0 1).mp elimInfo.1).2 x xIn
    have rankZero := rankOne_kills_kernel E model field space functionalSpec.1 rankLinear.1 rankSpec pivotIn xIn kernel
    have imageEq := (complement_swaps_zero_and_fixed E model space eliminationLinear.1 equation xIn imageEdge).2 rankZero
    exact imageEq ▸ imageEdge
  · intro x y xIn imageEdge
    have yIn := elimInfo.2 x y xIn imageEdge
    have rankInfo := (realize_mapsTo E ![rankOne, vectors, vectors] 0 1 2).mp rankLinear.1
    have fInfo := (realize_mapsTo E ![functional, vectors, scalars] 0 1 2).mp functionalSpec.1
    obtain ⟨rx, rankEdge, _⟩ := ((realize_functionOn E ![rankOne, vectors] 0 1).mp rankInfo.1).2 x xIn
    have rxIn := rankInfo.2 x rx xIn rankEdge
    obtain ⟨a, aEdge, _⟩ := ((realize_functionOn E ![functional, vectors] 0 1).mp fInfo.1).2 x xIn
    obtain ⟨b, bEdge, _⟩ := ((realize_functionOn E ![functional, vectors] 0 1).mp fInfo.1).2 rx rxIn
    obtain ⟨c, cEdge, _⟩ := ((realize_functionOn E ![functional, vectors] 0 1).mp fInfo.1).2 y yIn
    have aIn := fInfo.2 x a xIn aEdge
    have bIn := fInfo.2 rx b rxIn bEdge
    have cIn := fInfo.2 y c yIn cEdge
    obtain ⟨_, coefficient, coeffEdge, scale⟩ := (rankSpec x rx).mp rankEdge
    obtain ⟨_, _, fUnique⟩ := ((realize_functionOn E ![functional, vectors] 0 1).mp fInfo.1).2 x xIn
    have coeffEq := (fUnique coefficient coeffEdge).trans (fUnique a aEdge).symm
    subst coefficient
    have scalarStep := functionalScale a pivot rx one b aIn pivotIn scale normalized bEdge
    have eqB := field.mulComm a one b a aIn field.scalarLaws.oneIn scalarStep
      (field.scalarLaws.mulUnit a aIn)
    subst b
    have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
      (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
        ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
    obtain ⟨sum, ⟨_, sumStep⟩, _⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.addGroup.2.2.1 aIn cIn
    have eqSum := functionalSpec.2 rx y x a c a sum rxIn yIn (equation x rx y xIn rankEdge imageEdge)
      bEdge cEdge aEdge sumStep
    subst sum
    obtain ⟨inv, invIn, _, invA⟩ := field.scalarLaws.addGroup.2.2.2.2.2 a aIn
    have cZero := field.scalarLaws.addGroup.2.2.2.1 inv a c scalarZero a c scalarZero
      invIn aIn cIn invA sumStep (field.scalarLaws.addGroup.2.2.2.2.1 c cIn).1 invA
    exact cZero ▸ cEdge
  · intro subspace sub pivotSub x y xSub imageEdge
    have xIn := sub.subset x xSub
    have yIn := elimInfo.2 x y xIn imageEdge
    have rankInfo := (realize_mapsTo E ![rankOne, vectors, vectors] 0 1 2).mp rankLinear.1
    have fInfo := (realize_mapsTo E ![functional, vectors, scalars] 0 1 2).mp functionalSpec.1
    obtain ⟨rx, rankEdge, _⟩ := ((realize_functionOn E ![rankOne, vectors] 0 1).mp rankInfo.1).2 x xIn
    have rxIn := rankInfo.2 x rx xIn rankEdge
    obtain ⟨_, coefficient, coeffEdge, scale⟩ := (rankSpec x rx).mp rankEdge
    have coeffIn := fInfo.2 x coefficient xIn coeffEdge
    have rxSub := sub.scaleClosed coefficient pivot rx coeffIn pivotSub scale
    obtain ⟨inv, invSub, _, invRx⟩ := sub.inverseClosed rx rxSub
    have invIn := sub.subset inv invSub
    have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
      (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
        ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
    obtain ⟨out, ⟨_, outStep⟩, _⟩ := existsUnique_stepValue E model cart space.additiveGroup.2.2.1 invIn xIn
    have same := space.additiveGroup.2.2.2.1 inv rx y zero x y out invIn rxIn yIn invRx
      (equation x rx y xIn rankEdge imageEdge) (space.additiveGroup.2.2.2.2.1 y yIn).1 outStep
    exact same.symm ▸ sub.addClosed inv x out invSub xSub outStep
  · intro x xIn kernelEdge
    have rankInfo := (realize_mapsTo E ![rankOne, vectors, vectors] 0 1 2).mp rankLinear.1
    have fInfo := (realize_mapsTo E ![functional, vectors, scalars] 0 1 2).mp functionalSpec.1
    obtain ⟨rx, rankEdge, _⟩ := ((realize_functionOn E ![rankOne, vectors] 0 1).mp rankInfo.1).2 x xIn
    have rxIn := rankInfo.2 x rx xIn rankEdge
    obtain ⟨_, coefficient, coeffEdge, scale⟩ := (rankSpec x rx).mp rankEdge
    have coefficientIn := fInfo.2 x coefficient xIn coeffEdge
    have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
      (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
        ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart space.additiveGroup.2.2.1 rxIn space.additiveGroup.1
    have same := (unique rx ⟨rxIn, (space.additiveGroup.2.2.2.2.1 rx rxIn).2⟩).trans
      (unique x ⟨xIn, equation x rx zero xIn rankEdge kernelEdge⟩).symm
    exact ⟨coefficient, coefficientIn, same ▸ scale⟩






end OAI.PartitionConsistency.InternalRankOneLinearMap

end
