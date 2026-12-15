import InternalFiberMarkerClass

/-! Uniform internal family of marker-conjugacy classes over all fibers. -/

namespace OAI.PartitionConsistency.InternalUniformFiberMarkerClasses

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalFiberMarkerClass

variable {M : Type*} (E : M → M → Prop)

private def fiberClassRelation : Formula 6 :=
  .all ((Formula.mem 6 5).iff ((Formula.mem 6 3).conj
    (.ex ((Formula.mem 7 0).conj ((edge 1 7 4).conj (edge 2 7 6))))))

private theorem realize_fiberClassRelation (source profiles conjugates kernel profile markerClass : M) :
    Realize E (Fin.snoc (Fin.snoc ![source, profiles, conjugates, kernel] profile) markerClass) fiberClassRelation ↔
      ∀ q, E q markerClass ↔ E q kernel ∧
        ∃ g, E g source ∧ EdgeSpec E profiles g profile ∧ EdgeSpec E conjugates g q := by
  simp [fiberClassRelation, Realize, realize_edge, Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

/-- There is one internal function assigning the marker-conjugacy set to
every profile; when the profile map is onto, every assigned set is nonempty. -/
theorem exists_uniformFiberMarkerClasses (model : Models E ZF)
    {source profiles target conjugates kernel : M}
    (surjective : ∀ p, E p target → ∃ g, E g source ∧ EdgeSpec E profiles g p)
    (conjugatesMap : Realize E ![conjugates, source, kernel] (mapsTo 0 1 2)) :
    ∃ family, Realize E ![family, target] (functionOn 0 1) ∧
      (∀ profile markerClass, EdgeSpec E family profile markerClass ↔ E profile target ∧
        ∀ q, E q markerClass ↔ E q kernel ∧
          ∃ g, E g source ∧ EdgeSpec E profiles g profile ∧ EdgeSpec E conjugates g q) ∧
      ∀ profile markerClass, EdgeSpec E family profile markerClass → ∃ q, E q markerClass := by
  have total (profile : M) (profileIn : E profile target) : ∃! markerClass,
      Realize E (Fin.snoc (Fin.snoc ![source, profiles, conjugates, kernel] profile) markerClass) fiberClassRelation := by
    obtain ⟨markerClass, spec, _⟩ := exists_nonempty_fiberMarkerClass E model surjective conjugatesMap profileIn
    refine ⟨markerClass, (realize_fiberClassRelation E source profiles conjugates kernel profile markerClass).mpr spec, ?_⟩
    intro other otherSpec
    apply model_extensionality E model
    intro q
    exact ((realize_fiberClassRelation E source profiles conjugates kernel profile other).mp otherSpec q).trans (spec q).symm
  obtain ⟨family, familyOn, familyEdges⟩ :=
    exists_functionGraph E model fiberClassRelation ![source, profiles, conjugates, kernel] target total
  have spec (profile markerClass : M) : EdgeSpec E family profile markerClass ↔ E profile target ∧
      ∀ q, E q markerClass ↔ E q kernel ∧
        ∃ g, E g source ∧ EdgeSpec E profiles g profile ∧ EdgeSpec E conjugates g q :=
    (realize_edge E ![family, profile, markerClass] 0 1 2).symm.trans
      ((familyEdges profile markerClass).trans (and_congr_right fun _ =>
        realize_fiberClassRelation E source profiles conjugates kernel profile markerClass))
  refine ⟨family, familyOn, spec, ?_⟩
  intro profile markerClass edge
  obtain ⟨profileIn, markerSpec⟩ := (spec profile markerClass).mp edge
  obtain ⟨_, candidateSpec, q, qIn⟩ := exists_nonempty_fiberMarkerClass E model surjective conjugatesMap profileIn
  exact ⟨q, (markerSpec q).mpr ((candidateSpec q).mp qIn)⟩

end OAI.PartitionConsistency.InternalUniformFiberMarkerClasses
