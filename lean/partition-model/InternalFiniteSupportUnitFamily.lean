import InternalUniformCoordinateVectors
import InternalPointwiseOperations

/-! Coordinate unit functions collected inside a finite-support group. -/

namespace OAI.PartitionConsistency.InternalFiniteSupportUnitFamily

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
  InternalUniformCoordinateVectors InternalPointwiseOperations InternalFunctionSpaces InternalWordFold

variable {M : Type*} (E : M → M → Prop)

private def coordinateGraphValue : Formula 5 :=
  (functionOn 4 0).conj (.all (.all ((edge 4 5 6).iff
    ((Formula.mem 5 0).conj (((Formula.equal 5 3).conj (Formula.equal 6 2)).disj
      (((Formula.equal 5 3).neg).conj (Formula.equal 6 1)))))))

private theorem realize_coordinateGraphValue (domain zero one coordinate unit : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain, zero, one] coordinate) unit) coordinateGraphValue ↔
      Realize E ![unit, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)) := by
  simp [coordinateGraphValue, Realize, realize_functionOn, realize_edge, Fin.snoc, Fin.castLT, Fin.castPred]
  intro _ _
  constructor
  · intro h x y
    exact ⟨(h x y).1, fun ⟨hx, out⟩ => (h x y).2 hx out⟩
  · intro h x y
    exact ⟨(h x y).mp, fun hx out => (h x y).mpr ⟨hx, out⟩⟩

/-- The coordinate-unit family is a single internal injection into the finite-support
group, with every member given by its coordinate formula. -/
theorem exists_finiteSupportUnitFamily (model : Models E ZF)
    {domain scalars zero one vectors : M}
    (zeroIn : E zero scalars) (oneIn : E one scalars) (distinct : one ≠ zero)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) :
    ∃ units, Realize E ![units, domain, vectors] (injection 0 1 2) ∧
      ∀ coordinate unit, EdgeSpec E units coordinate unit ↔ E coordinate domain ∧
        Realize E ![unit, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
          ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)) := by
  have total (coordinate : M) (hc : E coordinate domain) :
      ∃! unit, Realize E (Fin.snoc (Fin.snoc ![domain, zero, one] coordinate) unit) coordinateGraphValue := by
    obtain ⟨unit, maps, values, _, _, _⟩ := exists_singleCoordinate E model zeroIn oneIn hc
    have graph := ((realize_mapsTo E ![unit, domain, scalars] 0 1 2).mp maps).1
    refine ⟨unit, (realize_coordinateGraphValue E domain zero one coordinate unit).mpr ⟨graph, values⟩, ?_⟩
    intro other h
    obtain ⟨otherGraph, otherValues⟩ := (realize_coordinateGraphValue E domain zero one coordinate other).mp h
    exact graph_eq_of_edges E model otherGraph graph fun x y => (otherValues x y).trans (values x y).symm
  obtain ⟨units, graph, edges⟩ :=
    exists_functionGraph E model coordinateGraphValue ![domain, zero, one] domain total
  have spec (coordinate unit : M) : EdgeSpec E units coordinate unit ↔ E coordinate domain ∧
      Realize E ![unit, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)) :=
    (realize_edge E ![units, coordinate, unit] 0 1 2).symm.trans
      ((edges coordinate unit).trans (and_congr_right fun _ =>
        realize_coordinateGraphValue E domain zero one coordinate unit))
  have maps : Realize E ![units, domain, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![units, domain, vectors] 0 1 2).mpr ⟨graph, ?_⟩
    intro coordinate unit hc edge
    obtain ⟨_, unitGraph, unitValues⟩ := (spec coordinate unit).mp edge
    obtain ⟨canonical, canonicalMap, canonicalValues, support, supportFinite, supportSpec⟩ := exists_singleCoordinate E model zeroIn oneIn hc
    have eq := graph_eq_of_edges E model unitGraph
      ((realize_mapsTo E ![canonical, domain, scalars] 0 1 2).mp canonicalMap).1
      (fun x y => (unitValues x y).trans (canonicalValues x y).symm)
    exact eq.symm ▸ (finite canonical).mpr ⟨canonicalMap, support, supportFinite, supportSpec⟩
  have inj : Realize E ![units, domain, vectors] (injection 0 1 2) := by
    refine (realize_injection E ![units, domain, vectors] 0 1 2).mpr ⟨maps, ?_⟩
    intro a b unit ha hb au bu
    by_contra ne
    have av := ((spec a unit).mp au).2.2
    have bv := ((spec b unit).mp bu).2.2
    have aOne : EdgeSpec E unit a one := (av a one).mpr ⟨ha, .inl ⟨rfl,rfl⟩⟩
    have aZero : EdgeSpec E unit a zero := (bv a zero).mpr ⟨ha, .inr ⟨ne,rfl⟩⟩
    have graphU := ((spec a unit).mp au).2.1
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![unit, domain] 0 1).mp graphU).2 a ha
    exact distinct ((unique one aOne).trans (unique zero aZero).symm)
  exact ⟨units, inj, spec⟩


end OAI.PartitionConsistency.InternalFiniteSupportUnitFamily
