import InternalBasisCoordinateFaithfulness
import InternalFiniteCoefficientRealization

/-!
# Basis and coordinate-space correspondence in arbitrary ZF models

An encoded basis is equivalent to an internal bijective coordinate map onto
all finitely supported scalar graphs, with the map's graph tied to the
combination predicate. This is an internal-model statement; internal
finiteness need not coincide with external finiteness in an ill-founded model.
-/

namespace OAI.PartitionConsistency.InternalBasisBijectionFaithfulness

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
  InternalWordFold InternalLinearBasis InternalFunctionVectorSpace InternalFields
  InternalBasisCoordinates InternalBasisCoordinateFaithfulness InternalFunctionSpaces
  InternalFiniteCoefficientRealization

variable {M : Type*} (E : M → M → Prop)

/-- An internal subset is a basis exactly when its coordinate relation is
an internal bijection onto the space of all finitely supported scalar graphs. -/
theorem basisSpec_iff_coordinateBijection (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval) :
    BasisSpec E w scalars vectors basis scalarZero zero alphabet eval ↔
      (∀ x, E x basis → E x vectors) ∧
      ∃ finiteSpace coordinate,
        (∀ graph, E graph finiteSpace ↔ Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
          ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support) ∧
        Realize E ![coordinate, vectors, finiteSpace] (injection 0 1 2) ∧
        Realize E ![coordinate, vectors, finiteSpace] (surjection 0 1 2) ∧
        ∀ vector graph, EdgeSpec E coordinate vector graph ↔ E vector vectors ∧
          VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph := by
  constructor
  · intro basisSpec
    exact ⟨basisSpec.1, exists_basisCoefficientBijection E model omegaSpec field space setup basisSpec⟩
  · rintro ⟨basisSub, finiteSpace, coordinate, _, _, surject, coordSpec⟩
    apply (basisSpec_iff_uniqueCoordinates E model omegaSpec field space setup).mpr
    refine ⟨basisSub, ?_⟩
    intro vector hv
    have maps := ((realize_surjection E ![coordinate, vectors, finiteSpace] 0 1 2).mp surject).1
    have on := ((realize_mapsTo E ![coordinate, vectors, finiteSpace] 0 1 2).mp maps).1
    obtain ⟨graph, edge, unique⟩ := ((realize_functionOn E ![coordinate, vectors] 0 1).mp on).2 vector hv
    refine ⟨graph, ((coordSpec vector graph).mp edge).2, ?_⟩
    intro other h
    exact unique other ((coordSpec vector other).mpr ⟨hv, h⟩)

end OAI.PartitionConsistency.InternalBasisBijectionFaithfulness
