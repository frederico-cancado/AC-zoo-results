import InternalProjectionFamily
import InternalCoordinateVectors

/-!
# Character masks for product coordinates

For a set of coordinates coded as pairs `(a, ν)`, the mask at `α` selects
exactly those pairs with `α ∈ a`. The masks form one internal family.
-/

namespace OAI.PartitionConsistency.InternalCharacterMasks

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalPointwiseOperations InternalProjectionLinearity InternalProjectionFamily
open InternalFields InternalFunctionVectorSpace InternalScalarActionLaws

variable {M : Type*} (E : M → M → Prop)

private def selectsCoordinate : Formula 2 :=
  .ex (.ex ((orderedPair 1 2 3).conj (Formula.mem 0 2)))

private theorem realize_selectsCoordinate (index coordinate : M) :
    Realize E (Fin.snoc ![index] coordinate) selectsCoordinate ↔
      ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character := by
  simp only [selectsCoordinate, Realize, realize_orderedPair]
  rfl

private def selectedSet : Formula 3 := .all ((Formula.mem 3 2).iff
  ((Formula.mem 3 0).conj (rename ![1, 3] selectsCoordinate)))

private theorem realize_selectedSet (domain index selected : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain] index) selected) selectedSet ↔
      ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
        ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character := by
  simp [selectedSet, selectsCoordinate, Realize, realize_orderedPair, Fin.snoc, Fin.castLT, Fin.castPred,
    Function.comp_def]
  constructor
  · intro h x
    refine ⟨(h x).1, ?_⟩
    rintro ⟨hx, a, ⟨b, pair⟩, ha⟩
    exact (h x).2 hx a b pair ha
  · intro h x
    refine ⟨(h x).mp, ?_⟩
    exact fun hx a b pair ha => (h x).mpr ⟨hx, a, ⟨b, pair⟩, ha⟩

/-- For each bit index, Separation constructs the coordinates where that bit
is present; Replacement collects all those sets in one graph. -/
theorem exists_characterMaskSets (model : Models E ZF) (domain indices : M) :
    ∃ subsets, Realize E ![subsets, indices] (functionOn 0 1) ∧
      ∀ index selected, EdgeSpec E subsets index selected ↔ E index indices ∧
        ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
          ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character := by
  have total (index : M) (_ : E index indices) :
      ∃! selected, Realize E (Fin.snoc (Fin.snoc ![domain] index) selected) selectedSet := by
    obtain ⟨selected, spec⟩ := (realize_separation E selectsCoordinate).mp
      (model _ (IsZFAxiom.separation selectsCoordinate)) ![index] domain
    have meaning (x : M) : E x selected ↔ E x domain ∧
        ∃ a b, OrderedPairSpec E x a b ∧ E index a :=
      (spec x).trans (and_congr_right fun _ => realize_selectsCoordinate E index x)
    refine ⟨selected, (realize_selectedSet E domain index selected).mpr meaning, ?_⟩
    intro other h
    have otherSpec := (realize_selectedSet E domain index other).mp h
    exact model_extensionality E model fun x => (otherSpec x).trans (meaning x).symm
  obtain ⟨subsets, graph, edges⟩ := exists_functionGraph E model selectedSet ![domain] indices total
  exact ⟨subsets, graph, fun index selected =>
    (realize_edge E ![subsets, index, selected] 0 1 2).symm.trans
      ((edges index selected).trans (and_congr_right fun _ => realize_selectedSet E domain index selected))⟩

/-- The bit-indexed character masks determine a single internal family of
product projections. -/
theorem exists_characterProjectionFamily (model : Models E ZF)
    {domain indices scalars zero vectors : M}
    (zeroIn : E zero scalars)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) :
    ∃ subsets family,
      Realize E ![subsets, indices] (functionOn 0 1) ∧
      Realize E ![family, indices] (functionOn 0 1) ∧
      (∀ index selected, EdgeSpec E subsets index selected ↔ E index indices ∧
        ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
          ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character) ∧
      ∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
        ∃ selected, EdgeSpec E subsets index selected ∧
          Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
          MaskSpec E domain zero selected vectors projection := by
  obtain ⟨subsets, subsetGraph, subsetValues⟩ := exists_characterMaskSets E model domain indices
  obtain ⟨family, familyGraph, familyValues⟩ := exists_projectionFamily E model zeroIn full subsetGraph
  exact ⟨subsets, family, subsetGraph, familyGraph, subsetValues, familyValues⟩

/-- A mask sends a coordinate unit function to itself when that coordinate
is selected, and to the zero function otherwise. -/
theorem mask_on_coordinate (model : Models E ZF)
    {domain zero one selected vectors projection coordinate unit zeroVector result : M}
    (mask : MaskSpec E domain zero selected vectors projection)
    (unitGraph : Realize E ![unit, domain] (functionOn 0 1))
    (zeroGraph : Realize E ![zeroVector, domain] (functionOn 0 1))
    (unitValues : ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
      ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (edge : EdgeSpec E projection unit result) :
    (E coordinate selected → result = unit) ∧ (¬ E coordinate selected → result = zeroVector) := by
  classical
  have resultSpec := (mask unit result).mp edge
  constructor
  · intro selectedCoordinate
    apply graph_eq_of_edges E model resultSpec.2.1 unitGraph
    intro x y
    rw [resultSpec.2.2 x y]
    by_cases xs : E x selected
    · simp [xs, unitValues x y]
    · have ne : x ≠ coordinate := fun eq => xs (eq.symm ▸ selectedCoordinate)
      simp [xs, unitValues x y, ne]
  · intro notSelectedCoordinate
    apply graph_eq_of_edges E model resultSpec.2.1 zeroGraph
    intro x y
    rw [resultSpec.2.2 x y, zeroValues x y]
    by_cases xs : E x selected
    · have ne : x ≠ coordinate := fun eq => notSelectedCoordinate (eq ▸ xs)
      simp [xs, unitValues x y, ne]
    · simp [xs]

/-- For a coordinate `(character, slot)`, the corresponding character mask
returns its unit vector exactly when the index belongs to the character. -/
theorem character_projection_coordinate (model : Models E ZF)
    {domain indices zero one vectors subsets family index projection character slot coordinate
      unit zeroVector result : M}
    (subsetValues : ∀ index selected, EdgeSpec E subsets index selected ↔ E index indices ∧
      ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
        ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character)
    (familyValues : ∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
      ∃ selected, EdgeSpec E subsets index selected ∧
        Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
        MaskSpec E domain zero selected vectors projection)
    (projectionEdge : EdgeSpec E family index projection)
    (coordIn : E coordinate domain) (coordPair : OrderedPairSpec E coordinate character slot)
    (unitGraph : Realize E ![unit, domain] (functionOn 0 1))
    (zeroGraph : Realize E ![zeroVector, domain] (functionOn 0 1))
    (unitValues : ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
      ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (resultEdge : EdgeSpec E projection unit result) :
    (E index character → result = unit) ∧ (¬ E index character → result = zeroVector) := by
  obtain ⟨_, selected, selectedEdge, _, mask⟩ := (familyValues index projection).mp projectionEdge
  have selectedSpec := ((subsetValues index selected).mp selectedEdge).2
  have criterion : E coordinate selected ↔ E index character := by
    constructor
    · intro h
      obtain ⟨_, character', slot', pair, bit⟩ := (selectedSpec coordinate).mp h
      obtain ⟨eq, _⟩ := orderedPair_injective E pair coordPair
      exact eq ▸ bit
    · intro bit
      exact (selectedSpec coordinate).mpr ⟨coordIn, character, slot, coordPair, bit⟩
  have result := mask_on_coordinate E model mask unitGraph zeroGraph unitValues zeroValues resultEdge
  exact ⟨fun bit => result.1 (criterion.mpr bit), fun noBit => result.2 (fun h => noBit (criterion.mp h))⟩

/-- A coordinate unit is nonzero when the field's one differs from zero. -/
theorem coordinate_unit_ne_zero {domain zero one coordinate unit zeroVector : M}
    (distinct : zero ≠ one) (coordIn : E coordinate domain)
    (unitValues : ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
      ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero) :
    unit ≠ zeroVector := by
  intro eq
  have edge : EdgeSpec E unit coordinate one := (unitValues coordinate one).mpr ⟨coordIn, .inl ⟨rfl,rfl⟩⟩
  have oneZero := ((zeroValues coordinate one).mp (eq ▸ edge)).2
  exact distinct oneZero.symm

/-- Multiplication by zero sends any product function to the zero function. -/
theorem zero_smul_product (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one vectors action product f result zeroVector : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (actionCart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (hf : E f vectors) (hz : E zeroVector vectors)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (step : StepValue E action zero f result) : result = zeroVector := by
  have zeroIn := field.scalarLaws.addGroup.1
  obtain ⟨pair, pairSpec, edge⟩ := step
  have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp actionCart pair).mpr
    ⟨zero, f, zeroIn, hf, pairSpec⟩
  have resultIn := ((realize_mapsTo E ![action, product, vectors] 0 1 2).mp actionMap).2 pair result pairIn edge
  have resultMap := (realize_mapsTo E ![result, domain, scalars] 0 1 2).mp (actionSpec.1 result resultIn)
  have zeroMap := (realize_mapsTo E ![zeroVector, domain, scalars] 0 1 2).mp (actionSpec.1 zeroVector hz)
  have fMap := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp (actionSpec.1 f hf)
  have actionValues := ((actionSpec.2 zero f result zeroIn hf).mp ⟨pair, pairSpec, edge⟩).2
  apply graph_eq_of_edges E model resultMap.1 zeroMap.1
  intro x y
  constructor
  · intro value
    obtain ⟨hx, scalar, fa, productValue⟩ := (actionValues x y).mp value
    have scalarIn := fMap.2 x scalar hx fa
    have zeroProduct := field.scalarLaws.zeroAbsorbs scalar scalarIn
    have eq := field.mulComm zero scalar y zero zeroIn scalarIn productValue zeroProduct
    exact (zeroValues x y).mpr ⟨hx, eq⟩
  · intro value
    obtain ⟨hx, eq⟩ := (zeroValues x y).mp value
    subst y
    obtain ⟨scalar, fa, _⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fMap.1).2 x hx
    have scalarIn := fMap.2 x scalar hx fa
    have cart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
      (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
        ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
    obtain ⟨productValue, ⟨_, step⟩, _⟩ :=
      existsUnique_stepValue E model cart field.scalarLaws.mulMap zeroIn scalarIn
    have eq := field.mulComm zero scalar productValue zero zeroIn scalarIn step
      (field.scalarLaws.zeroAbsorbs scalar scalarIn)
    exact (actionValues x zero).mpr ⟨hx, scalar, fa, eq ▸ step⟩

/-- Coordinate units are common eigenvectors of the character projections:
the eigenvalue is one or zero according to the character's bit. -/
theorem character_projection_eigenvector (model : Models E ZF)
    {domain indices scalars scalarSquare add mul zero one vectors subsets family index projection
      character slot coordinate unit zeroVector result action product oneResult zeroResult : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (actionCart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (unitIn : E unit vectors) (zeroIn : E zeroVector vectors)
    (subsetValues : ∀ index selected, EdgeSpec E subsets index selected ↔ E index indices ∧
      ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
        ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character)
    (familyValues : ∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
      ∃ selected, EdgeSpec E subsets index selected ∧
        Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
        MaskSpec E domain zero selected vectors projection)
    (projectionEdge : EdgeSpec E family index projection)
    (coordIn : E coordinate domain) (coordPair : OrderedPairSpec E coordinate character slot)
    (unitGraph : Realize E ![unit, domain] (functionOn 0 1))
    (zeroGraph : Realize E ![zeroVector, domain] (functionOn 0 1))
    (unitValues : ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
      ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (resultEdge : EdgeSpec E projection unit result)
    (oneStep : StepValue E action one unit oneResult)
    (zeroStep : StepValue E action zero unit zeroResult) :
    unit ≠ zeroVector ∧
      (E index character → result = oneResult) ∧ (¬ E index character → result = zeroResult) := by
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have oneEq : oneResult = unit := action_identity E model scalarCart field.scalarLaws.mulMap
    actionCart actionMap actionSpec field.scalarLaws.oneIn field.scalarLaws.mulUnit unitIn oneStep
  have zeroEq : zeroResult = zeroVector := zero_smul_product E model field actionCart actionMap
    actionSpec unitIn zeroIn zeroValues zeroStep
  have bit := character_projection_coordinate E model subsetValues familyValues projectionEdge
    coordIn coordPair unitGraph zeroGraph unitValues zeroValues resultEdge
  exact ⟨coordinate_unit_ne_zero E field.distinct coordIn unitValues zeroValues,
    fun h => (bit.1 h).trans oneEq.symm, fun h => (bit.2 h).trans zeroEq.symm⟩

end OAI.PartitionConsistency.InternalCharacterMasks
