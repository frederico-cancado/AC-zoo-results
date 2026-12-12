import InternalNormalizedPivotRows
import InternalLinearSpan
import InternalFinitePivotWitnesses

/-! Finite spans preserve a common coordinate-support bound. -/

namespace OAI.PartitionConsistency.InternalSpanSupportBound

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalWordInduction InternalWordFoldInvariant InternalLinearBasis InternalFunctionSpaces
open InternalFunctionVectorSpace InternalFields InternalScalarActionLaws InternalPointwiseLaws InternalSubspaceCosets
open InternalBasisCoordinateScaling InternalLinearSpan InternalFiniteLinearOrder InternalFinitePivotWitnesses
open InternalCanonicalPivotCoordinates InternalNormalizedPivotRows

variable {M : Type*} (E : M → M → Prop)

private def zeroAt : Formula 3 := edge 2 0 1

private theorem realize_zeroAt (coordinate zero vector : M) :
    Realize E (Fin.snoc ![coordinate, zero] vector) zeroAt ↔ EdgeSpec E vector coordinate zero := by
  simp only [zeroAt, realize_edge]
  rfl

/-- A finite combination remains zero at a coordinate where all generators
are zero. -/
theorem combinationFold_preserves_zeroCoordinate (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorAdd zeroVector action actionProduct
      alphabet evalProduct eval generating coordinate code coefficients result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (coordinateIn : E coordinate domain)
    (generatorsZero : ∀ v, E v generating → EdgeSpec E v coordinate zero)
    (combination : Combination E w scalars generating alphabet code coefficients)
    (fold : WordFold E w alphabet eval vectors zeroVector code result) :
    EdgeSpec E result coordinate zero := by
  obtain ⟨n, tags, word, _, coeffMap, tagsInj, _, codePair, _, wordEdges⟩ :=
    combination_wordEdges E model combination
  have coeffInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have tagsInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
    ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  apply (realize_zeroAt E coordinate zero result).mp
  apply wordFold_preserves_formula E model zeroAt ![coordinate, zero] omegaSpec codePair fold
    ((realize_zeroAt E coordinate zero zeroVector).mpr ((zeroValues coordinate zero).mpr ⟨coordinateIn, rfl⟩))
  intro i state letter next hi stateIn wordEdge invariant step
  have stateZero := (realize_zeroAt E coordinate zero state).mp invariant
  obtain ⟨_, a, vector, ca, tag, letterPair⟩ := (wordEdges i letter).mp wordEdge
  obtain ⟨_, _, a', vector', scaled, otherPair, scale, sum⟩ := (setup.2.2.2 state letter next).mp step
  obtain ⟨sameA, sameVector⟩ := orderedPair_injective E otherPair letterPair
  subst a'
  subst vector'
  have aIn := coeffInfo.2 i a hi ca
  have vectorGenerating := tagsInfo.2 i vector hi tag
  have vectorIn := generatingSub vector vectorGenerating
  have scaledSub : E scaled vectors := by
    obtain ⟨pair, pairSpec, edge⟩ := scale
    have pairIn := ((realize_cartesian E ![actionProduct, scalars, vectors] 0 1 2).mp actionCart pair).mpr
      ⟨a, vector, aIn, vectorIn, pairSpec⟩
    exact ((realize_mapsTo E ![action, actionProduct, vectors] 0 1 2).mp actionMap).2 pair scaled pairIn edge
  have scaledZero := (((actionSpec.2 a vector scaled aIn vectorIn).mp scale).2 coordinate zero).mpr
    ⟨coordinateIn, zero, generatorsZero vector vectorGenerating, field.scalarLaws.zeroAbsorbs a aIn⟩
  have zeroZero := (field.scalarLaws.addGroup.2.2.2.2.1 zero field.scalarLaws.addGroup.1).1
  have nextZero := (((pointwise.2 state scaled next stateIn scaledSub).mp sum).2 coordinate zero).mpr
    ⟨coordinateIn, zero, zero, stateZero, scaledZero, zeroZero⟩
  exact (realize_zeroAt E coordinate zero next).mpr nextZero

/-- The finite span of a family supported on a given set has the same
coordinate-support bound. -/
theorem spanned_supportBound (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorAdd zeroVector action actionProduct
      alphabet evalProduct eval generating bound vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (boundSpec : ∀ v x a, E v generating → EdgeSpec E v x a → a ≠ zero → E x bound)
    (span : Spanned E w scalars vectors generating zeroVector alphabet eval vector) :
    ∀ x a, EdgeSpec E vector x a → a ≠ zero → E x bound := by
  classical
  obtain ⟨code, coefficients, combination, fold⟩ := span
  intro x a edge nonzero
  by_contra outside
  have vectorIn := InternalZeroWordFold.wordFold_result_mem E fold
  have vectorMap := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp (actionSpec.1 vector vectorIn)
  have xIn := edge_mem_domain E vectorMap.1 edge
  have generatorsZero (v : M) (hv : E v generating) : EdgeSpec E v x zero := by
    have vMap := (realize_mapsTo E ![v, domain, scalars] 0 1 2).mp (actionSpec.1 v (generatingSub v hv))
    obtain ⟨b, vb, _⟩ := ((realize_functionOn E ![v, domain] 0 1).mp vMap.1).2 x xIn
    have bZero : b = zero := by
      by_contra bNe
      exact outside (boundSpec v x b hv vb bNe)
    exact bZero ▸ vb
  have vectorZero := combinationFold_preserves_zeroCoordinate E model omegaSpec field actionCart actionMap
    actionSpec pointwise setup zeroValues generatingSub xIn generatorsZero combination fold
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp vectorMap.1).2 x xIn
  exact nonzero ((unique a edge).trans (unique zero vectorZero).symm)

/-- A family with a common finite support has a canonically normalized
independent spanning family for its span. The combination operations are
those of the ambient function space. -/
theorem finiteSupportSpan_has_normalizedRows (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval generating bound relation : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (linear : LinearOn E relation domain)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (boundFinite : Realize E ![bound] finiteFormula)
    (boundSpec : ∀ v x a, E v generating → EdgeSpec E v x a → a ≠ zero → E x bound) :
    ∃ span pivots rows rowImage,
      SubspaceClosure E scalars vectors vectorAdd zeroVector action span ∧
      (∀ v, E v span ↔ E v vectors ∧ Spanned E w scalars vectors generating zeroVector alphabet eval v) ∧
      (∀ p, E p pivots ↔ PivotCoordinate E span domain zero relation p) ∧
      Realize E ![pivots] finiteFormula ∧
      Realize E ![rows, pivots, span] (injection 0 1 2) ∧
      (∀ pivot row, EdgeSpec E rows pivot row ↔ E pivot pivots ∧
        NormalizedPivotRow E span pivots zero one pivot row) ∧
      (∀ row, E row rowImage ↔ ∃ pivot, E pivot pivots ∧ EdgeSpec E rows pivot row) ∧
      InternalIndependentSubsets.Independent E w scalars vectors rowImage zero zeroVector alphabet eval ∧
      ∀ vector, E vector span → ∃ code coefficients,
        Combination E w scalars rowImage alphabet code coefficients ∧
          WordFold E w alphabet eval vectors zeroVector code vector := by
  obtain ⟨span, spanSubspace, spanSpec⟩ :=
    exists_linearSpanSubspace E model omegaSpec field space setup generatingSub
  obtain ⟨pivots, pivotSpec, _⟩ := exists_pivotCoordinateSet E model finite space.additiveGroup.1
    zeroValues linear spanSubspace.subset
  have spanBound (v x a : M) (hv : E v span) (edge : EdgeSpec E v x a) (ne : a ≠ zero) : E x bound :=
    spanned_supportBound E model omegaSpec field space.productCart space.actionMap actionSpec pointwise setup
      zeroValues generatingSub boundSpec ((spanSpec v).mp hv).2 x a edge ne
  have pivotsFinite := pivots_finite_of_finiteSupportBound E model boundFinite spanBound pivotSpec
  obtain ⟨rows, rowImage, rowsInj, rowsSpec, imageSpec, independent, spanning⟩ :=
    exists_normalizedRowBasis E model omegaSpec field space finite actionSpec pointwise setup zeroValues
      spanSubspace linear pivotsFinite pivotSpec
  exact ⟨span, pivots, rows, rowImage, spanSubspace, spanSpec, pivotSpec, pivotsFinite,
    rowsInj, rowsSpec, imageSpec, independent, spanning⟩

#print axioms combinationFold_preserves_zeroCoordinate
#print axioms spanned_supportBound
#print axioms finiteSupportSpan_has_normalizedRows

end OAI.PartitionConsistency.InternalSpanSupportBound
