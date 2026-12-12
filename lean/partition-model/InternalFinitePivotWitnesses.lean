import InternalPivotRowNormalization
import InternalFiniteChoice
import InternalFiniteOrdinalTypes

/-! Finite choice assembles leading-normalized witnesses for all pivots. -/

namespace OAI.PartitionConsistency.InternalFinitePivotWitnesses

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalFields InternalScalarActionLaws
open InternalSubspaceCosets InternalCanonicalPivotCoordinates InternalPivotRowNormalization
open InternalFiniteChoice InternalFiniteOrdinalTypes InternalFiniteSets InternalFiniteRanges

variable {M : Type*} (E : M → M → Prop)

/-- A family whose members are supported in a finite coordinate set has
only finitely many possible pivot coordinates. -/
theorem pivots_finite_of_finiteSupportBound (model : Models E ZF)
    {family domain zero relation pivots support : M}
    (supportFinite : Realize E ![support] finiteFormula)
    (bounded : ∀ vector coordinate value, E vector family → EdgeSpec E vector coordinate value →
      value ≠ zero → E coordinate support)
    (pivotSpec : ∀ p, E p pivots ↔ PivotCoordinate E family domain zero relation p) :
    Realize E ![pivots] finiteFormula := by
  apply finite_of_subset E model supportFinite
  intro p hp
  obtain ⟨_, vector, value, hv, edge, ne, _⟩ := (pivotSpec p).mp hp
  exact bounded vector p value hv edge ne

private def indexedLeadingRow : Formula 7 :=
  .ex ((edge 4 5 7).conj ((edge 6 7 2).conj
    (.all (((Formula.mem 8 0).conj (edge 3 8 7)).imp (edge 6 8 1)))))

private theorem realize_indexedLeadingRow (domain zero one relation enumeration i row : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain, zero, one, relation, enumeration] i) row) indexedLeadingRow ↔
      ∃ pivot, EdgeSpec E enumeration i pivot ∧ EdgeSpec E row pivot one ∧
        ∀ earlier, E earlier domain → EdgeSpec E relation earlier pivot → EdgeSpec E row earlier zero := by
  simp [indexedLeadingRow, Realize, realize_edge, Fin.snoc, Fin.castLT]

/-- A finite pivot set admits one internal family of leading-normalized
witnesses. The selection uses finite choice proved in ZF. -/
theorem exists_finite_leadingWitnessFamily (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      subspace relation pivots : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (pivotsFinite : Realize E ![pivots] finiteFormula)
    (pivotSpec : ∀ p, E p pivots ↔ PivotCoordinate E subspace domain zero relation p) :
    ∃ rows, Realize E ![rows, pivots, subspace] (mapsTo 0 1 2) ∧
      ∀ pivot row, E pivot pivots → EdgeSpec E rows pivot row →
        EdgeSpec E row pivot one ∧ ∀ earlier, E earlier domain →
          EdgeSpec E relation earlier pivot → EdgeSpec E row earlier zero := by
  obtain ⟨w', hw', n, hn, enumeration, enumInj, enumSurj⟩ := (realize_finiteFormula E pivots).mp pivotsFinite
  have omegaEq := omega_unique E model hw' omegaSpec
  subst w'
  have enumInfo := (realize_injection E ![enumeration, n, pivots] 0 1 2).mp enumInj
  have enumMap := (realize_mapsTo E ![enumeration, n, pivots] 0 1 2).mp enumInfo.1
  let params : Fin 5 → M := ![domain, zero, one, relation, enumeration]
  have candidates (i : M) (hi : E i n) : ∃ row, E row subspace ∧
      Realize E (Fin.snoc (Fin.snoc params i) row) indexedLeadingRow := by
    obtain ⟨pivot, edge, _⟩ := ((realize_functionOn E ![enumeration, n] 0 1).mp enumMap.1).2 i hi
    have pivotIn := enumMap.2 i pivot hi edge
    obtain ⟨row, rowIn, rowOne, earlier⟩ :=
      pivot_has_normalized_leadingWitness E model field space actionSpec sub ((pivotSpec pivot).mp pivotIn)
    exact ⟨row, rowIn, (realize_indexedLeadingRow E domain zero one relation enumeration i row).mpr
      ⟨pivot, edge, rowOne, earlier⟩⟩
  obtain ⟨selected, selectedOn, selectedSpec⟩ :=
    exists_bounded_finiteChoiceGraph E model omegaSpec hn indexedLeadingRow params candidates
  have selectedMap : Realize E ![selected, n, subspace] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![selected, n, subspace] 0 1 2).mpr
      ⟨selectedOn, fun i row hi edge => (selectedSpec i row hi edge).1⟩
  obtain ⟨inverse, inverseInj, _, inverseEdges⟩ := exists_inverse_bijection E model enumInj enumSurj
  have inverseMap := ((realize_injection E ![inverse, pivots, n] 0 1 2).mp inverseInj).1
  have inverseInfo := (realize_mapsTo E ![inverse, pivots, n] 0 1 2).mp inverseMap
  obtain ⟨rows, rowsMap, rowsEdges⟩ := exists_composition E model inverseMap selectedMap
  refine ⟨rows, rowsMap, ?_⟩
  intro pivot row pivotIn edge
  obtain ⟨_, i, inverseEdge, selectedEdge⟩ := (rowsEdges pivot row).mp edge
  have hi := inverseInfo.2 pivot i pivotIn inverseEdge
  obtain ⟨other, enumOther, rowOne, earlier⟩ :=
    (realize_indexedLeadingRow E domain zero one relation enumeration i row).mp
      (selectedSpec i row hi selectedEdge).2
  have enumPivot := ((inverseEdges pivot i).mp inverseEdge).2.2
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![enumeration, n] 0 1).mp enumMap.1).2 i hi
  have equal := (unique other enumOther).trans (unique pivot enumPivot).symm
  subst other
  exact ⟨rowOne, earlier⟩

#print axioms exists_finite_leadingWitnessFamily
#print axioms pivots_finite_of_finiteSupportBound

end OAI.PartitionConsistency.InternalFinitePivotWitnesses
