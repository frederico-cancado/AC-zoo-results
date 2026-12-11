import InternalProjectionExistence

/-!
# Internal indexed families of product projections

Replacement collects the uniquely determined coordinate-mask operators for
an internal family of coordinate sets. Every resulting operator is linear on
the same product-space tables.
-/

namespace OAI.PartitionConsistency.InternalProjectionFamily

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionVectorSpace InternalWordFold InternalGroupTable InternalPointwiseLaws
open InternalScalarActionLaws InternalPointwiseOperations InternalProductProjections
open InternalProjectionLinearity InternalProjectionExistence

variable {M : Type*} (E : M → M → Prop)

private def familyValue : Formula 6 := .ex ((edge 3 4 6).conj
  ((mapsTo 5 2 2).conj (maskGraph 0 1 6 2 5)))

private theorem realize_familyValue (domain zero vectors subsets index projection : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain, zero, vectors, subsets] index) projection) familyValue ↔
      ∃ selected, EdgeSpec E subsets index selected ∧
        Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
        MaskSpec E domain zero selected vectors projection := by
  simp [familyValue, Realize, realize_edge, realize_mapsTo, realize_maskGraph]

/-- A selected-coordinate mask determines its output graph uniquely. -/
theorem mask_output_unique (model : Models E ZF)
    {domain zero selected vectors p q f x y : M}
    (pMask : MaskSpec E domain zero selected vectors p)
    (qMask : MaskSpec E domain zero selected vectors q)
    (px : EdgeSpec E p f x) (qy : EdgeSpec E q f y) : x = y := by
  have xp := (pMask f x).mp px
  have yq := (qMask f y).mp qy
  exact graph_eq_of_edges E model xp.2.1 yq.2.1
    (fun i c => (xp.2.2 i c).trans (yq.2.2 i c).symm)

/-- Two internal function graphs satisfying the same mask specification agree. -/
theorem mask_graph_unique (model : Models E ZF)
    {domain zero selected vectors p q : M}
    (pMap : Realize E ![p, vectors, vectors] (mapsTo 0 1 2))
    (qMap : Realize E ![q, vectors, vectors] (mapsTo 0 1 2))
    (pMask : MaskSpec E domain zero selected vectors p)
    (qMask : MaskSpec E domain zero selected vectors q) : p = q := by
  have pm := (realize_mapsTo E ![p, vectors, vectors] 0 1 2).mp pMap
  have qm := (realize_mapsTo E ![q, vectors, vectors] 0 1 2).mp qMap
  have pv := ((realize_functionOn E ![p, vectors] 0 1).mp pm.1).2
  have qv := ((realize_functionOn E ![q, vectors] 0 1).mp qm.1).2
  apply graph_eq_of_edges E model pm.1 qm.1
  intro f result
  constructor
  · intro edge
    have hf := ((pMask f result).mp edge).1
    obtain ⟨other, qedge, _⟩ := qv f hf
    have eq := mask_output_unique E model pMask qMask edge qedge
    exact eq.symm ▸ qedge
  · intro edge
    have hf := ((qMask f result).mp edge).1
    obtain ⟨other, pedge, _⟩ := pv f hf
    have eq := mask_output_unique E model pMask qMask pedge edge
    exact eq ▸ pedge

/-- An internal function assigning coordinate sets determines an internal
function assigning their mask projections. -/
theorem exists_projectionFamily (model : Models E ZF)
    {domain scalars zero vectors indices subsets : M}
    (zeroIn : E zero scalars)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (subsetsGraph : Realize E ![subsets, indices] (functionOn 0 1)) :
    ∃ family, Realize E ![family, indices] (functionOn 0 1) ∧
      ∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
        ∃ selected, EdgeSpec E subsets index selected ∧
          Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
          MaskSpec E domain zero selected vectors projection := by
  have values := ((realize_functionOn E ![subsets, indices] 0 1).mp subsetsGraph).2
  have total (index : M) (hi : E index indices) :
      ∃! projection, Realize E (Fin.snoc (Fin.snoc ![domain, zero, vectors, subsets] index) projection) familyValue := by
    obtain ⟨selected, selectedEdge, selectedUnique⟩ := values index hi
    obtain ⟨projection, projectionMap, mask⟩ := exists_projectionGraph E model (selected := selected) zeroIn full
    refine ⟨projection, (realize_familyValue E domain zero vectors subsets index projection).mpr
      ⟨selected, selectedEdge, projectionMap, mask⟩, ?_⟩
    intro other h
    obtain ⟨selected', selectedEdge', otherMap, otherMask⟩ :=
      (realize_familyValue E domain zero vectors subsets index other).mp h
    have eq := selectedUnique selected' selectedEdge'
    subst selected'
    exact mask_graph_unique E model otherMap projectionMap otherMask mask
  obtain ⟨family, graph, edges⟩ :=
    exists_functionGraph E model familyValue ![domain, zero, vectors, subsets] indices total
  exact ⟨family, graph, fun index projection =>
    (realize_edge E ![family, index, projection] 0 1 2).symm.trans
      ((edges index projection).trans (and_congr_right fun _ =>
        realize_familyValue E domain zero vectors subsets index projection))⟩

/-- All projections in the internal family are linear on the same tables. -/
theorem projectionFamily_linear (model : Models E ZF)
    {domain scalars scalarSquare scalarAdd scalarMul zero vectors addSquare addOp actionProduct action
      indices subsets family : M}
    (scalarGroup : GroupTable E scalars scalarSquare scalarAdd zero)
    (mulMap : Realize E ![scalarMul, scalarSquare, scalars] (mapsTo 0 1 2))
    (absorbs : ∀ a, E a scalars → StepValue E scalarMul a zero zero)
    (addCart : Realize E ![addSquare, vectors, vectors] (cartesian 0 1 2))
    (addMap : Realize E ![addOp, addSquare, vectors] (mapsTo 0 1 2))
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors scalarAdd addOp)
    (actionSpec : ActionSpec E domain scalars vectors scalarMul action)
    (familySpec : ∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
      ∃ selected, EdgeSpec E subsets index selected ∧
        Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
        MaskSpec E domain zero selected vectors projection) :
    ∀ index projection, EdgeSpec E family index projection →
      LinearMapSpec E scalars vectors addOp action projection := by
  intro index projection edge
  obtain ⟨_, selected, _, maps, mask⟩ := (familySpec index projection).mp edge
  exact projection_is_linear E model scalarGroup mulMap absorbs addCart addMap actionCart actionMap
    addSpec actionSpec maps mask

end OAI.PartitionConsistency.InternalProjectionFamily
