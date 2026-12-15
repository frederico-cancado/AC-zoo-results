import InternalFiniteSupportUnitFamily
import InternalUniformFiberMarkerClasses

/-! The family of marker conjugacy classes indexed by individual blocks. -/

namespace OAI.PartitionConsistency.InternalBlockMarkerClassFamily

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalFunctionSpaces InternalGroupConjugation
  InternalFiniteSupportUnitFamily

variable {M : Type*} (E : M → M → Prop)

/-- Unit coordinate profiles pull the uniform marker-orbit family back to
an internal family indexed by the blocks. No member of a block is selected. -/
theorem exists_blockMarkerClassFamily (model : Models E ZF)
    {blocks values zero weight finiteSpace source sourceOp sourceOne kernel profiles conjugates markerHom
      orbitFamily : M}
    (zeroIn : E zero values) (weightIn : E weight values) (distinct : weight ≠ zero)
    (finite : ∀ f, E f finiteSpace ↔ Realize E ![f, blocks, values] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E blocks zero f support)
    (orbitOn : Realize E ![orbitFamily, finiteSpace] (functionOn 0 1))
    (orbitSpec : ∀ profile markerClass, EdgeSpec E orbitFamily profile markerClass ↔ E profile finiteSpace ∧
      ∀ q, E q markerClass ↔ E q kernel ∧
        ∃ g, E g source ∧ EdgeSpec E profiles g profile ∧ EdgeSpec E conjugates g q)
    (orbitProperty : ∀ profile markerClass, EdgeSpec E orbitFamily profile markerClass → ∃ representative,
      E representative markerClass ∧ ∀ q, E q markerClass ↔ E q kernel ∧
        ∃ k, E k kernel ∧ Conjugates E source sourceOp sourceOne representative k q)
    (weightProperty : ∀ profile markerClass q, EdgeSpec E orbitFamily profile markerClass → E q markerClass →
      EdgeSpec E markerHom q weight) :
    ∃ units blockClasses,
      Realize E ![units, blocks, finiteSpace] (injection 0 1 2) ∧
      (∀ block unit, EdgeSpec E units block unit ↔ E block blocks ∧
        Realize E ![unit, blocks] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E unit x y ↔ E x blocks ∧
          ((x = block ∧ y = weight) ∨ (x ≠ block ∧ y = zero))) ∧
      Realize E ![blockClasses, blocks] (functionOn 0 1) ∧
      (∀ block markerClass, EdgeSpec E blockClasses block markerClass ↔ E block blocks ∧
        ∃ unit, EdgeSpec E units block unit ∧ EdgeSpec E orbitFamily unit markerClass) ∧
      ∀ block markerClass, EdgeSpec E blockClasses block markerClass → ∃ unit representative,
        EdgeSpec E units block unit ∧ E representative markerClass ∧
        (∀ q, E q markerClass ↔ E q kernel ∧
          ∃ g, E g source ∧ EdgeSpec E profiles g unit ∧ EdgeSpec E conjugates g q) ∧
        (∀ q, E q markerClass ↔ E q kernel ∧
          ∃ k, E k kernel ∧ Conjugates E source sourceOp sourceOne representative k q) ∧
        ∀ q, E q markerClass → EdgeSpec E markerHom q weight := by
  obtain ⟨units, unitsInj, unitSpec⟩ := exists_finiteSupportUnitFamily E model zeroIn weightIn distinct finite
  obtain ⟨orbitImage, imageSpec⟩ := exists_image E model orbitOn (fun _ hx => hx)
  have orbitMap : Realize E ![orbitFamily, finiteSpace, orbitImage] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![orbitFamily, finiteSpace, orbitImage] 0 1 2).mpr
      ⟨orbitOn, fun profile markerClass profileIn edge => (imageSpec markerClass).mpr ⟨profile, profileIn, edge⟩⟩
  have unitsMap := ((realize_injection E ![units, blocks, finiteSpace] 0 1 2).mp unitsInj).1
  obtain ⟨blockClasses, blockMap, blockSpec⟩ := exists_composition E model unitsMap orbitMap
  have blockOn := ((realize_mapsTo E ![blockClasses, blocks, orbitImage] 0 1 2).mp blockMap).1
  refine ⟨units, blockClasses, unitsInj, unitSpec, blockOn, blockSpec, ?_⟩
  intro block markerClass edge
  obtain ⟨_, unit, unitEdge, orbitEdge⟩ := (blockSpec block markerClass).mp edge
  obtain ⟨representative, repIn, orbit⟩ := orbitProperty unit markerClass orbitEdge
  exact ⟨unit, representative, unitEdge, repIn, ((orbitSpec unit markerClass).mp orbitEdge).2, orbit,
    fun q qIn => weightProperty unit markerClass q orbitEdge qIn⟩

end OAI.PartitionConsistency.InternalBlockMarkerClassFamily
