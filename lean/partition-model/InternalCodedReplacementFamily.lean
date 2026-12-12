import InternalProductOfInjections
import InternalIndependentSupportedCombination
import InternalUniformCoordinateSupportGroups
import InternalFiniteCoordinateSpanning

/-! Coded independent replacements for finite-support vector families. -/

namespace OAI.PartitionConsistency.InternalCodedReplacementFamily

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalLinearSpan
open InternalFields InternalScalarActionLaws InternalPointwiseLaws InternalIndependentSubsets InternalCodedSections
open InternalSubsetLexOrder InternalUniformCoordinateSupportGroups InternalCanonicalSpanRows
open InternalIndexedSpanReplacement InternalIndependentSupportedCombination InternalCanonicalRowSupportMap
open InternalLeadingCoordinateMap InternalProductOfInjections InternalIndependentPivotDisjoint
open InternalFiniteCoordinateIndependence InternalFiniteCoordinateSpanning InternalSubspaceCosets InternalNormalizedPivotRows

variable {M : Type*} (E : M → M → Prop)

/-- Every independent family of finitely supported vectors admits an
ordinal-powerset-coded independent replacement with the same ambient span,
under the stated finite-support space and coordinate-basis specifications. -/
theorem exists_coded_independent_sameSpan (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval units unitImage generating : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit → ∀ x y,
      EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (imageSpec : ∀ unit, E unit unitImage ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit)
    (unitBasis : BasisSpec E w scalars vectors unitImage zero zeroVector alphabet eval)
    (codedDomain : CodedByOrdinalPowerset E domain)
    (independent : Independent E w scalars vectors generating zero zeroVector alphabet eval) :
    ∃ rows, Independent E w scalars vectors rows zero zeroVector alphabet eval ∧ CodedByOrdinalPowerset E rows ∧
      ∀ v, Spanned E w scalars vectors generating zeroVector alphabet eval v ↔
        Spanned E w scalars vectors rows zeroVector alphabet eval v := by
  obtain ⟨kappa, target, embedding, ord, power, emb⟩ := codedDomain
  obtain ⟨relation, linear⟩ := exists_order_of_subsetEmbedding E model ord power emb
  obtain ⟨supportMap, supports, groups, supportOn, supportEdges, supportRange, supportFinite,
    groupsOn, groupEdges, _⟩ := exists_uniform_coordinateSupportGroups E model omegaSpec field space finite pointwise
      actionSpec setup zeroValues unitInj unitValues imageSpec unitBasis independent
  have groupMeaning (d group : M) (ge : EdgeSpec E groups d group) : ∀ v,
      E v group ↔ E v generating ∧ SupportSpec E domain zero v d := ((groupEdges d group).mp ge).2
  have groupSub (d group : M) (_ : E d supports) (ge : EdgeSpec E groups d group) (v : M) (hv : E v group) :
      E v generating := ((groupMeaning d group ge v).mp hv).1
  have groupVectors (d group : M) (hd : E d supports) (ge : EdgeSpec E groups d group) (v : M) (hv : E v group) :
      E v vectors := independent.1 v (groupSub d group hd ge v hv)
  have bound (d group : M) (_ : E d supports) (ge : EdgeSpec E groups d group) (v x a : M)
      (hv : E v group) (edge : EdgeSpec E v x a) (ne : a ≠ zero) : E x d := by
    have vsupport := ((groupMeaning d group ge v).mp hv).2
    have maps := ((finite v).mp (independent.1 v ((groupMeaning d group ge v).mp hv).1)).1
    have on := ((realize_mapsTo E ![v, domain, scalars] 0 1 2).mp maps).1
    have xIn := InternalWordInduction.edge_mem_domain E on edge
    exact (vsupport x).mpr ⟨xIn, a, edge, ne⟩
  have cover (v : M) (hv : E v generating) : ∃ d group, E d supports ∧ EdgeSpec E groups d group ∧ E v group := by
    obtain ⟨d, se, _⟩ := ((realize_functionOn E ![supportMap, generating] 0 1).mp supportOn).2 v hv
    have hd := (supportRange d).mpr ⟨v, hv, se⟩
    obtain ⟨group, ge, _⟩ := ((realize_functionOn E ![groups, supports] 0 1).mp groupsOn).2 d hd
    exact ⟨d, group, hd, ge, (groupMeaning d group ge v).mpr ⟨hv, ((supportEdges v d).mp se).2⟩⟩
  obtain ⟨replacements, replacementsOn, replacementsEdges⟩ := exists_uniform_canonicalSpanRows E model omegaSpec field
    space finite actionSpec pointwise setup zeroValues linear groupsOn (fun d hd => (supportFinite d hd).1) groupVectors bound
  have canonical (d group localRows : M) (hd : E d supports) (ge : EdgeSpec E groups d group)
      (re : EdgeSpec E replacements d localRows) :
      CanonicalSpanRows E w scalars vectors group zero zeroVector alphabet eval domain relation one localRows := by
    obtain ⟨_, found, foundEdge, spec⟩ := (replacementsEdges d localRows).mp re
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![groups, supports] 0 1).mp groupsOn).2 d hd
    have same := (unique found foundEdge).trans (unique group ge).symm
    exact same ▸ spec
  obtain ⟨rows, rowsSpec, _, spans⟩ := canonical_group_rows_same_span E model omegaSpec field space finite actionSpec
    pointwise setup zeroValues linear independent.1 groupsOn replacementsOn groupSub cover
    (fun d hd => (supportFinite d hd).1) bound canonical
  have rowIndependent := canonicalRows_independent E model omegaSpec field space finite actionSpec pointwise setup zeroValues
    linear independent groupsOn replacementsOn (fun d hd => (supportFinite d hd).1) groupMeaning bound canonical rowsSpec
  obtain ⟨rowSupport, rowSupportMap, rowSupportEdges⟩ := exists_canonicalRowSupportMap E model omegaSpec field space setup
    independent zeroValues groupsOn replacementsOn groupMeaning canonical rowsSpec
  have nonzero (row : M) (hr : E row rows) : row ≠ zeroVector :=
    independent_generator_ne_zero E model omegaSpec field space setup rowIndependent hr
  obtain ⟨leading, leadingMap, leadingEdges⟩ := exists_leadingCoordinateMap E model finite space.additiveGroup.1
    zeroValues linear rowIndependent.1 nonzero
  have rowsCoded := canonicalRows_coded E model omegaSpec field space finite actionSpec pointwise setup zeroValues linear
    ⟨kappa, target, embedding, ord, power, emb⟩ groupsOn replacementsOn groupVectors supportFinite bound canonical
    rowSupportMap rowSupportEdges leadingMap leadingEdges
  exact ⟨rows, rowIndependent, rowsCoded, spans⟩

/-- The coordinate basis used by the construction exists under the finite
support and pointwise-operation hypotheses, so it need not be supplied. -/
theorem finiteSpace_has_coded_independent_replacement (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval generating : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (codedDomain : CodedByOrdinalPowerset E domain)
    (independent : Independent E w scalars vectors generating zero zeroVector alphabet eval) :
    ∃ rows, Independent E w scalars vectors rows zero zeroVector alphabet eval ∧ CodedByOrdinalPowerset E rows ∧
      ∀ v, Spanned E w scalars vectors generating zeroVector alphabet eval v ↔
        Spanned E w scalars vectors rows zeroVector alphabet eval v := by
  obtain ⟨units, unitImage, unitInj, unitValues, imageSpec, unitIndependent⟩ :=
    exists_independent_finiteCoordinateUnits E model omegaSpec field finite space.productCart space.actionMap
      pointwise actionSpec setup space.additiveGroup.1 zeroValues
  have unitsSpan := finiteCoordinateUnits_span E model omegaSpec field finite space.productCart space.actionMap
    pointwise actionSpec setup space.additiveGroup.1 zeroValues unitInj unitValues imageSpec
  have unitBasis : BasisSpec E w scalars vectors unitImage zero zeroVector alphabet eval :=
    ⟨unitIndependent.1, unitsSpan, unitIndependent.2⟩
  exact exists_coded_independent_sameSpan E model omegaSpec field space finite actionSpec pointwise setup zeroValues
    unitInj unitValues imageSpec unitBasis codedDomain independent

/-- If the original independent family spans a closed subspace, its coded
replacement is contained in the subspace and spans it with ambient operations. -/
theorem finiteSubspace_has_coded_ambientBasis (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval subspace generating : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (codedDomain : CodedByOrdinalPowerset E domain)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (independent : Independent E w scalars vectors generating zero zeroVector alphabet eval)
    (generatingSub : ∀ v, E v generating → E v subspace)
    (generatingSpans : ∀ v, E v subspace → Spanned E w scalars vectors generating zeroVector alphabet eval v) :
    ∃ rows, CodedByOrdinalPowerset E rows ∧ Independent E w scalars vectors rows zero zeroVector alphabet eval ∧
      (∀ v, E v rows → E v subspace) ∧
      ∀ v, E v subspace → Spanned E w scalars vectors rows zeroVector alphabet eval v := by
  obtain ⟨rows, rowsInd, rowsCoded, spans⟩ := finiteSpace_has_coded_independent_replacement E model omegaSpec field space
    finite actionSpec pointwise setup zeroValues codedDomain independent
  have rowsSub (v : M) (hv : E v rows) : E v subspace := by
    obtain ⟨_, ⟨code, graph, fold⟩, _, _, _⟩ := InternalGeneratorCombination.generator_has_oneHotCoefficients E model
      omegaSpec field space setup rowsInd.1 hv
    obtain ⟨coefficients, n, tags, word, hn, cm, ti, wm, pair, terms, _⟩ := graph
    have rowSpan : Spanned E w scalars vectors rows zeroVector alphabet eval v :=
      ⟨code, coefficients, ⟨n, tags, word, hn, cm, ti, wm, pair, terms⟩, fold⟩
    obtain ⟨originalCode, originalCoefficients, comb, originalFold⟩ := (spans v).mpr rowSpan
    exact combinationFold_in_subspace E model omegaSpec setup sub generatingSub comb originalFold
  exact ⟨rows, rowsCoded, rowsInd, rowsSub, fun v hv => (spans v).mp (generatingSpans v hv)⟩

#print axioms finiteSpace_has_coded_independent_replacement
#print axioms finiteSubspace_has_coded_ambientBasis

#print axioms exists_coded_independent_sameSpan

end OAI.PartitionConsistency.InternalCodedReplacementFamily
