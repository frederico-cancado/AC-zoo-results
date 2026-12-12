import InternalCharacterSlice

/-! A uniform graph of character-indexed coordinate-unit slices. -/

namespace OAI.PartitionConsistency.InternalUniformCharacterSlices

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalCharacterSlice InternalWordOperations

variable {M : Type*} (E : M → M → Prop)

/-- The graph assigning to each slot the unit at a fixed character. -/
def characterSliceValue : Formula 4 := (functionOn 3 1).conj (.all (.all
  ((edge 3 4 5).iff ((Formula.mem 4 1).conj (.ex ((orderedPair 6 2 4).conj (edge 0 6 5)))))))

theorem realize_characterSliceValue (units slots character slice : M) :
    Realize E ![units, slots, character, slice] characterSliceValue ↔
      Realize E ![slice, slots] (functionOn 0 1) ∧
      ∀ slot unit, EdgeSpec E slice slot unit ↔ E slot slots ∧
        ∃ coordinate, OrderedPairSpec E coordinate character slot ∧ EdgeSpec E units coordinate unit := by
  simp [characterSliceValue, Realize, realize_functionOn, realize_edge, realize_orderedPair, iff_def]

/-- One internal function supplies all the character slices; no choice of a
slice for each character is assumed. -/
theorem exists_uniformCharacterSlices (model : Models E ZF)
    {characters slots domain vectors units : M}
    (product : Realize E ![domain, characters, slots] (cartesian 0 1 2))
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2)) :
    ∃ slices, Realize E ![slices, characters] (functionOn 0 1) ∧
      ∀ character slice, EdgeSpec E slices character slice ↔ E character characters ∧
        Realize E ![units, slots, character, slice] characterSliceValue := by
  have env (character slice : M) : Fin.snoc (Fin.snoc ![units, slots] character) slice =
      ![units, slots, character, slice] := by
    funext i; fin_cases i <;> rfl
  have total (character : M) (characterIn : E character characters) : ∃! slice,
      Realize E (Fin.snoc (Fin.snoc ![units, slots] character) slice) characterSliceValue := by
    obtain ⟨slice, image, sliceInj, sliceSpec, _⟩ := exists_characterSlice E model product unitInj characterIn
    have sliceOn := ((realize_mapsTo E ![slice, slots, vectors] 0 1 2).mp
      ((realize_injection E ![slice, slots, vectors] 0 1 2).mp sliceInj).1).1
    refine ⟨slice, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc ![units, slots] character) slice) characterSliceValue
      rw [env]
      exact (realize_characterSliceValue E units slots character slice).mpr ⟨sliceOn, sliceSpec⟩
    · intro other h
      change Realize E (Fin.snoc (Fin.snoc ![units, slots] character) other) characterSliceValue at h
      rw [env] at h
      obtain ⟨otherOn, otherSpec⟩ := (realize_characterSliceValue E units slots character other).mp h
      exact functionGraph_ext E model otherOn sliceOn fun slot unit => (otherSpec slot unit).trans (sliceSpec slot unit).symm
  obtain ⟨slices, on, edges⟩ := exists_functionGraph E model characterSliceValue ![units, slots] characters total
  exact ⟨slices, on, fun character slice => (realize_edge E ![slices, character, slice] 0 1 2).symm.trans
    ((edges character slice).trans (and_congr_right fun _ => (env character slice) ▸ Iff.rfl))⟩

#print axioms exists_uniformCharacterSlices

end OAI.PartitionConsistency.InternalUniformCharacterSlices
