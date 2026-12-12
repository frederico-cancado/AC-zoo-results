import InternalBasisMaskLinearHelpers
import InternalBasisCoordinateAddition

/-! Additivity of the transported basis-coordinate mask. -/

namespace OAI.PartitionConsistency.InternalBasisMaskAdditivity

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalBasisCoordinateAddition InternalBasisMaskLinearHelpers

variable {M : Type*} (E : M → M → Prop)

/-- A self-map with the basis-mask coordinate law preserves vector addition. -/
theorem basisMask_preserves_add (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval selected finiteSpace coefficientMap projection x y z px py pz sum : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ graph, E graph finiteSpace ↔ Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (projectionMap : Realize E ![projection, vectors, vectors] (mapsTo 0 1 2))
    (coordinateLaw : ∀ vector result original masked, EdgeSpec E projection vector result →
      EdgeSpec E coefficientMap vector original → EdgeSpec E coefficientMap result masked →
      ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
        ((E b selected ∧ EdgeSpec E original b a) ∨ (¬ E b selected ∧ a = scalarZero)))
    (xIn : E x vectors) (yIn : E y vectors) (sumStep : StepValue E add x y z)
    (pxEdge : EdgeSpec E projection x px) (pyEdge : EdgeSpec E projection y py)
    (pzEdge : EdgeSpec E projection z pz) (projectedSum : StepValue E add px py sum) : pz = sum := by
  classical
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have projectionInfo := (realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mp projectionMap
  have zIn := edge_mem_domain E projectionInfo.1 pzEdge
  have pxIn := projectionInfo.2 x px xIn pxEdge
  have pyIn := projectionInfo.2 y py yIn pyEdge
  have pzIn := projectionInfo.2 z pz zIn pzEdge
  have vectorCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  have sumIn : E sum vectors := by
    obtain ⟨pair, ordered, edge⟩ := projectedSum
    have pairIn := ((realize_cartesian E ![square, vectors, vectors] 0 1 2).mp vectorCart pair).mpr
      ⟨px, py, pxIn, pyIn, ordered⟩
    exact ((realize_mapsTo E ![add, square, vectors] 0 1 2).mp space.additiveGroup.2.2.1).2 pair sum pairIn edge
  have graphData (v : M) (hv : E v vectors) : ∃ graph, EdgeSpec E coefficientMap v graph ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v graph ∧
      Realize E ![graph, basis, scalars] (mapsTo 0 1 2) := by
    obtain ⟨graph, edge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2 v hv
    exact ⟨graph, edge, ((coeffSpec v graph).mp edge).2, ((finiteSpec graph).mp (coeffInfo.2 v graph hv edge)).1⟩
  obtain ⟨gx, gxEdge, gxSpec, gxMap⟩ := graphData x xIn
  obtain ⟨gy, gyEdge, gySpec, gyMap⟩ := graphData y yIn
  obtain ⟨gz, gzEdge, gzSpec, gzMap⟩ := graphData z zIn
  obtain ⟨gpx, gpxEdge, gpxSpec, gpxMap⟩ := graphData px pxIn
  obtain ⟨gpy, gpyEdge, gpySpec, gpyMap⟩ := graphData py pyIn
  obtain ⟨gpz, gpzEdge, gpzSpec, gpzMap⟩ := graphData pz pzIn
  obtain ⟨gs, gsEdge, gsSpec, gsMap⟩ := graphData sum sumIn
  have lawX := coordinateLaw x px gx gpx pxEdge gxEdge gpxEdge
  have lawY := coordinateLaw y py gy gpy pyEdge gyEdge gpyEdge
  have lawZ := coordinateLaw z pz gz gpz pzEdge gzEdge gpzEdge
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  apply vectors_eq_of_coordinate_values E model omegaSpec field space setup basisSpec.1 gpzSpec gsSpec gpzMap gsMap
  intro b pzValue sumValue hb epz es
  have get (graph : M) (map : Realize E ![graph, basis, scalars] (mapsTo 0 1 2)) :
      ∃ value, E value scalars ∧ EdgeSpec E graph b value := by
    have info := (realize_mapsTo E ![graph, basis, scalars] 0 1 2).mp map
    obtain ⟨value, edge, _⟩ := ((realize_functionOn E ![graph, basis] 0 1).mp info.1).2 b hb
    exact ⟨value, info.2 b value hb edge, edge⟩
  obtain ⟨a, aIn, ea⟩ := get gx gxMap
  obtain ⟨c, cIn, ec⟩ := get gy gyMap
  obtain ⟨d, dIn, ed⟩ := get gz gzMap
  obtain ⟨pa, paIn, epa⟩ := get gpx gpxMap
  obtain ⟨pc, pcIn, epc⟩ := get gpy gpyMap
  have pzInScalar := ((realize_mapsTo E ![gpz, basis, scalars] 0 1 2).mp gpzMap).2 b pzValue hb epz
  have sumInScalar := ((realize_mapsTo E ![gs, basis, scalars] 0 1 2).mp gsMap).2 b sumValue hb es
  have originalAdd := basisCoefficientGraph_add E model omegaSpec field space setup basisSpec gxSpec gySpec gzSpec sumStep hb ea ec ed
  have maskedAdd := basisCoefficientGraph_add E model omegaSpec field space setup basisSpec gpxSpec gpySpec gsSpec projectedSum hb epa epc es
  have mx := mask_coordinate_value E gxMap lawX hb ea epa
  have my := mask_coordinate_value E gyMap lawY hb ec epc
  have mz := mask_coordinate_value E gzMap lawZ hb ed epz
  by_cases selectedB : E b selected
  · have epa' := mx.1 selectedB
    have epc' := my.1 selectedB
    have epz' := mz.1 selectedB
    subst pa
    subst pc
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.addGroup.2.2.1 aIn cIn
    have ds := (unique d ⟨dIn, originalAdd⟩).trans (unique sumValue ⟨sumInScalar, maskedAdd⟩).symm
    exact epz'.trans ds
  · have epa' := mx.2 selectedB
    have epc' := my.2 selectedB
    have epz' := mz.2 selectedB
    subst pa
    subst pc
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.addGroup.2.2.1
      field.scalarLaws.addGroup.1 field.scalarLaws.addGroup.1
    have sumZero := (unique sumValue ⟨sumInScalar, maskedAdd⟩).trans
      (unique scalarZero ⟨field.scalarLaws.addGroup.1, (field.scalarLaws.addGroup.2.2.2.2.1 scalarZero field.scalarLaws.addGroup.1).1⟩).symm
    exact epz'.trans sumZero.symm

#print axioms basisMask_preserves_add

end OAI.PartitionConsistency.InternalBasisMaskAdditivity
