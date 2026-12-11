import InternalCharacterProduct
import InternalCoordinateVectors

/-!
# Internal families of coordinate unit vectors

Replacement collects the uniquely defined coordinate unit functions into an
internal injection from the coordinate set to the full product.
-/

namespace OAI.PartitionConsistency.InternalCoordinateFamily

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalCoordinateVectors InternalPointwiseOperations InternalCharacterProduct
open InternalWordFold InternalFunctionSpaces InternalPointwiseLaws InternalPointwiseInverses InternalScalarActionLaws
open InternalFunctionVectorSpace InternalFields InternalLinearBasis InternalFixedFieldBasis InternalProjectionLinearity
open InternalCharacterMasks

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

/-- The coordinate-unit family is a single internal injection into the full
product, with every member given by its coordinate formula. -/
theorem exists_coordinateUnitFamily (model : Models E ZF)
    {domain scalars zero one vectors : M}
    (zeroIn : E zero scalars) (oneIn : E one scalars) (distinct : one ≠ zero)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) :
    ∃ units, Realize E ![units, domain, vectors] (injection 0 1 2) ∧
      ∀ coordinate unit, EdgeSpec E units coordinate unit ↔ E coordinate domain ∧
        Realize E ![unit, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
          ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)) := by
  have total (coordinate : M) (hc : E coordinate domain) :
      ∃! unit, Realize E (Fin.snoc (Fin.snoc ![domain, zero, one] coordinate) unit) coordinateGraphValue := by
    obtain ⟨unit, maps, values, _⟩ := exists_coordinateVector E model zeroIn oneIn distinct hc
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
    obtain ⟨canonical, canonicalMap, canonicalValues, _⟩ := exists_coordinateVector E model zeroIn oneIn distinct hc
    have eq := graph_eq_of_edges E model unitGraph
      ((realize_mapsTo E ![canonical, domain, scalars] 0 1 2).mp canonicalMap).1
      (fun x y => (unitValues x y).trans (canonicalValues x y).symm)
    exact (full unit).mpr (eq.symm ▸ canonicalMap)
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

/-- Construct a product basis, linear character masks, and an injective
coordinate-unit family on the same internal vector space. -/
theorem exists_characterProductWithUnits (model : Models E ZF)
    {domain indices scalars scalarSquare add mul zero one : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (bases : BasesForField E scalars scalarSquare add mul zero one) :
    ∃ vectors square addOp z product action alphabet foldProduct foldOp w basis subsets family zeroVector units,
      VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
      PointwiseSpec E domain scalars vectors add addOp ∧ ActionSpec E domain scalars vectors mul action ∧
      Realize E ![w] (omega 0) ∧
      CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp ∧
      BasisSpec E w scalars vectors basis zero z alphabet foldOp ∧
      Realize E ![family, indices] (functionOn 0 1) ∧
      (∀ index selected, EdgeSpec E subsets index selected ↔ E index indices ∧
        ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
          ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character) ∧
      (∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
        ∃ selected, EdgeSpec E subsets index selected ∧
          Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
          MaskSpec E domain zero selected vectors projection) ∧
      (∀ index projection, EdgeSpec E family index projection →
        LinearMapSpec E scalars vectors addOp action projection) ∧
      E zeroVector vectors ∧ zeroVector = z ∧
      (∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero) ∧
      Realize E ![units, domain, vectors] (injection 0 1 2) ∧
      ∀ coordinate unit, EdgeSpec E units coordinate unit ↔ E coordinate domain ∧
        Realize E ![unit, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
          ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)) := by
  obtain ⟨vectors, square, addOp, z, product, action, alphabet, foldProduct, foldOp, w, basis, subsets, family,
    space, full, addSpec, actionSpec, omegaW, setup, hb, _, familyGraph, subsetValues, familyValues, linear⟩ :=
    exists_characterProductSetup E model (domain := domain) (indices := indices) field bases
  obtain ⟨finiteVectors, finite⟩ := exists_finitelySupportedSpace E model domain scalars zero
  obtain ⟨zeroVector, hzFinite, zeroValues⟩ := exists_zeroVector E model field.scalarLaws.addGroup.1 finite
  have hz : E zeroVector vectors := (full zeroVector).mpr ((finite zeroVector).mp hzFinite).1
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  have zeroUnit := pointwise_unit E model field.scalarLaws.addGroup addSpec hz zeroValues z space.additiveGroup.1
  obtain ⟨r, _, unique⟩ := existsUnique_stepValue E model addCart space.additiveGroup.2.2.1 hz space.additiveGroup.1
  have sameZero : zeroVector = z :=
    (unique zeroVector ⟨hz, (space.additiveGroup.2.2.2.2.1 zeroVector hz).2⟩).trans
      (unique z ⟨space.additiveGroup.1, zeroUnit.1⟩).symm
  obtain ⟨units, unitInj, unitValues⟩ := exists_coordinateUnitFamily E model
    field.scalarLaws.addGroup.1 field.scalarLaws.oneIn field.distinct.symm full
  exact ⟨vectors, square, addOp, z, product, action, alphabet, foldProduct, foldOp, w, basis, subsets, family,
    zeroVector, units, space, full, addSpec, actionSpec, omegaW, setup, hb, familyGraph, subsetValues,
    familyValues, linear, hz, sameZero, zeroValues, unitInj, unitValues⟩

/-- Each unit in the internal coordinate family is a nonzero eigenvector of
each bit projection, with eigenvalue determined by its character. -/
theorem coordinateFamily_eigenvector (model : Models E ZF)
    {domain indices scalars scalarSquare add mul zero one vectors product action subsets family zeroVector units
      index projection character slot coordinate unit : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (actionCart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (zeroIn : E zeroVector vectors)
    (zeroGraph : Realize E ![zeroVector, domain] (functionOn 0 1))
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit ↔ E coordinate domain ∧
      Realize E ![unit, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (subsetValues : ∀ index selected, EdgeSpec E subsets index selected ↔ E index indices ∧
      ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
        ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character)
    (familyValues : ∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
      ∃ selected, EdgeSpec E subsets index selected ∧
        Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
        MaskSpec E domain zero selected vectors projection)
    (projectionEdge : EdgeSpec E family index projection)
    (coordPair : OrderedPairSpec E coordinate character slot) (unitEdge : EdgeSpec E units coordinate unit) :
    ∃ result oneResult zeroResult, EdgeSpec E projection unit result ∧
      StepValue E action one unit oneResult ∧ StepValue E action zero unit zeroResult ∧
      unit ≠ zeroVector ∧ (E index character → result = oneResult) ∧
      (¬ E index character → result = zeroResult) := by
  have uv := (unitValues coordinate unit).mp unitEdge
  have unitMap := ((realize_injection E ![units, domain, vectors] 0 1 2).mp unitInj).1
  have unitIn := ((realize_mapsTo E ![units, domain, vectors] 0 1 2).mp unitMap).2 coordinate unit uv.1 unitEdge
  obtain ⟨_, selected, _, projectionMap, _⟩ := (familyValues index projection).mp projectionEdge
  have projectionGraph := ((realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mp projectionMap).1
  obtain ⟨result, resultEdge, _⟩ := ((realize_functionOn E ![projection, vectors] 0 1).mp projectionGraph).2 unit unitIn
  have actionValues (scalar : M) (hs : E scalar scalars) : ∃ result, StepValue E action scalar unit result := by
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model scalar unit
    have hp := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp actionCart pair).mpr
      ⟨scalar, unit, hs, unitIn, ordered⟩
    have graph := ((realize_mapsTo E ![action, product, vectors] 0 1 2).mp actionMap).1
    obtain ⟨result, edge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp graph).2 pair hp
    exact ⟨result, pair, ordered, edge⟩
  obtain ⟨oneResult, oneStep⟩ := actionValues one field.scalarLaws.oneIn
  obtain ⟨zeroResult, zeroStep⟩ := actionValues zero field.scalarLaws.addGroup.1
  have eigen := character_projection_eigenvector E model field actionCart actionMap actionSpec unitIn zeroIn
    subsetValues familyValues projectionEdge uv.1 coordPair uv.2.1 zeroGraph uv.2.2 zeroValues resultEdge oneStep zeroStep
  exact ⟨result, oneResult, zeroResult, resultEdge, oneStep, zeroStep, eigen⟩

end OAI.PartitionConsistency.InternalCoordinateFamily
