import InternalBasisMaskIdempotent
import InternalBasisCoordinateScaling

/-! Coordinate comparison lemmas for basis-mask linearity. -/

namespace OAI.PartitionConsistency.InternalBasisMaskLinearHelpers

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalPointwiseOperations InternalCoefficientGraphInjective

variable {M : Type*} (E : M → M → Prop)

/-- Matching values at every basis coordinate make two represented vectors equal. -/
theorem vectors_eq_of_coordinate_values (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval x y gx gy : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSub : ∀ b, E b basis → E b vectors)
    (specX : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval x gx)
    (specY : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval y gy)
    (mapX : Realize E ![gx, basis, scalars] (mapsTo 0 1 2))
    (mapY : Realize E ![gy, basis, scalars] (mapsTo 0 1 2))
    (same : ∀ b a c, E b basis → EdgeSpec E gx b a → EdgeSpec E gy b c → a = c) : x = y := by
  have infoX := (realize_mapsTo E ![gx, basis, scalars] 0 1 2).mp mapX
  have infoY := (realize_mapsTo E ![gy, basis, scalars] 0 1 2).mp mapY
  have eq : gx = gy := graph_eq_of_edges E model infoX.1 infoY.1 (by
    intro b a
    constructor
    · intro ea
      have hb := edge_mem_domain E infoX.1 ea
      obtain ⟨c, ec, _⟩ := ((realize_functionOn E ![gy, basis] 0 1).mp infoY.1).2 b hb
      exact (same b a c hb ea ec).symm ▸ ec
    · intro ea
      have hb := edge_mem_domain E infoY.1 ea
      obtain ⟨c, ec, _⟩ := ((realize_functionOn E ![gx, basis] 0 1).mp infoX.1).2 b hb
      exact same b c a hb ec ea ▸ ec)
  exact vectorCoefficientGraph_same_implies_equal E model omegaSpec field space setup basisSub specX (eq.symm ▸ specY)

/-- A masked coefficient agrees with the original on selected coordinates
and vanishes on the others. -/
theorem mask_coordinate_value {basis scalars zero selected original masked b a c : M}
    (originalMap : Realize E ![original, basis, scalars] (mapsTo 0 1 2))
    (law : ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
      ((E b selected ∧ EdgeSpec E original b a) ∨ (¬ E b selected ∧ a = zero)))
    (bIn : E b basis) (originalEdge : EdgeSpec E original b a) (maskedEdge : EdgeSpec E masked b c) :
    (E b selected → c = a) ∧ (¬ E b selected → c = zero) := by
  have originalOn := ((realize_mapsTo E ![original, basis, scalars] 0 1 2).mp originalMap).1
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![original, basis] 0 1).mp originalOn).2 b bIn
  constructor
  · intro selectedB
    rcases ((law b c).mp maskedEdge).2 with ⟨_, edge⟩ | ⟨notSelected, _⟩
    · exact (unique c edge).trans (unique a originalEdge).symm
    · exact (notSelected selectedB).elim
  · intro notSelected
    rcases ((law b c).mp maskedEdge).2 with ⟨selectedB, _⟩ | ⟨_, eq⟩
    · exact (notSelected selectedB).elim
    · exact eq

#print axioms vectors_eq_of_coordinate_values
#print axioms mask_coordinate_value

end OAI.PartitionConsistency.InternalBasisMaskLinearHelpers
