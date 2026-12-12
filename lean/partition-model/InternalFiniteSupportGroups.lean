import InternalFiniteIndependentSpan
import InternalBasisSpanSupport
import InternalVectorSupports

/-! Independent vectors with a fixed finite basis-coordinate support form a finite set. -/

namespace OAI.PartitionConsistency.InternalFiniteSupportGroups

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalIndependentSubsets InternalLinearSpan InternalFiniteIndependentSpan InternalBasisSpanSupport
open InternalVectorSupports

variable {M : Type*} (E : M → M → Prop)

private def fiberMember : Formula 3 := edge 0 2 1

private theorem realize_fiberMember (f d x : M) :
    Realize E (Fin.snoc ![f, d] x) fiberMember ↔ EdgeSpec E f x d := by
  simp only [fiberMember, realize_edge]
  rfl

/-- For each finite subset of a basis, the vectors of an independent family
with precisely that coefficient support form an internally finite set. -/
theorem exists_finite_exactSupport_group (model : Models E ZF)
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
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval) :
    ∃ group, Realize E ![group] finiteFormula ∧ ∀ v, E v group ↔ E v generating ∧
      ∃ g, EdgeSpec E coefficientMap v g ∧ SupportSpec E basis scalarZero g d := by
  have coeffOn := ((realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap).1
  obtain ⟨supports, _, supportEdges⟩ := exists_vectorSupportGraph E model coeffOn
  obtain ⟨group, groupSpec⟩ := (realize_separation E fiberMember).mp
    (model _ (IsZFAxiom.separation fiberMember)) ![supports, d] generating
  have groupMeaning (v : M) : E v group ↔ E v generating ∧
      ∃ g, EdgeSpec E coefficientMap v g ∧ SupportSpec E basis scalarZero g d := by
    rw [groupSpec v]
    rw [realize_fiberMember E supports d v, supportEdges v d]
    constructor
    · rintro ⟨hv, _, g, edge, support⟩
      exact ⟨hv, g, edge, support⟩
    · rintro ⟨hv, g, edge, support⟩
      exact ⟨hv, independent.1 v hv, g, edge, support⟩
  refine ⟨group, ?_, groupMeaning⟩
  apply independent_in_finite_basisSpan_finite E model omegaSpec field space setup basisSpec finiteSpec
    coeffMap coeffSpec dFinite dSub (independent_subset E independent (fun v hv => (groupMeaning v).mp hv |>.1))
  intro v hv
  obtain ⟨_, g, edge, support⟩ := (groupMeaning v).mp hv
  have gIn := ((realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap).2
    v g (independent.1 v ((groupMeaning v).mp hv).1) edge
  have graphMap := ((finiteSpec g).mp gIn).1
  exact basisSupported_spanned E model omegaSpec field space setup basisSpec.1
    ((coeffSpec v g).mp edge).2 graphMap dFinite support (fun _ hb => hb)

#print axioms exists_finite_exactSupport_group

end OAI.PartitionConsistency.InternalFiniteSupportGroups
