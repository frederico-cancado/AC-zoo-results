import InternalIndependentSubsets
import InternalCoordinateFamily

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

#print axioms exists_independent_finiteCoordinateUnits

end OAI.PartitionConsistency.InternalFiniteCoordinateIndependence
