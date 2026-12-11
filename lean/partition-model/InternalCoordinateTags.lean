import InternalPrefixTracker

/-!
# Recovering coordinates from a finite list of unit vectors

The internal injection of coordinate units is inverted on its image, then
composed with the injective vector list of a finite combination.
-/

namespace OAI.PartitionConsistency.InternalCoordinateTags

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteRanges InternalLinearBasis

variable {M : Type*} (E : M → M → Prop)

/-- An internal injection is a bijection onto its internal image, and its
inverse identifies the unique source of each image point. -/
theorem exists_injectionImageInverse (model : Models E ZF)
    {domain codomain units : M} (inj : Realize E ![units, domain, codomain] (injection 0 1 2)) :
    ∃ image inverse,
      (∀ unit, E unit image ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit) ∧
      Realize E ![inverse, image, domain] (injection 0 1 2) ∧
      ∀ unit coordinate, EdgeSpec E inverse unit coordinate ↔
        E unit image ∧ E coordinate domain ∧ EdgeSpec E units coordinate unit := by
  have injs := (realize_injection E ![units, domain, codomain] 0 1 2).mp inj
  have um := (realize_mapsTo E ![units, domain, codomain] 0 1 2).mp injs.1
  obtain ⟨image, imageSpec⟩ := exists_image E model um.1 (fun _ h => h)
  have into : Realize E ![units, domain, image] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![units, domain, image] 0 1 2).mpr
      ⟨um.1, fun a b ha edge => (imageSpec b).mpr ⟨a, ha, edge⟩⟩
  have imageInj : Realize E ![units, domain, image] (injection 0 1 2) :=
    (realize_injection E ![units, domain, image] 0 1 2).mpr ⟨into, injs.2⟩
  have imageSurj : Realize E ![units, domain, image] (surjection 0 1 2) :=
    (realize_surjection E ![units, domain, image] 0 1 2).mpr ⟨into, fun _ h => (imageSpec _).mp h⟩
  obtain ⟨inverse, inverseInj, _, inverseEdges⟩ := exists_inverse_bijection E model imageInj imageSurj
  exact ⟨image, inverse, imageSpec, inverseInj, inverseEdges⟩

/-- A finite injective list of unit vectors has an injective internal list of
the corresponding coordinates, with the same positions. -/
theorem exists_coordinateTags (model : Models E ZF)
    {domain codomain units n vectorList : M}
    (unitInj : Realize E ![units, domain, codomain] (injection 0 1 2)) :
    ∃ image,
      (∀ unit, E unit image ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit) ∧
      (Realize E ![vectorList, n, image] (injection 0 1 2) →
        ∃ tags, Realize E ![tags, n, domain] (injection 0 1 2) ∧
          ∀ i coordinate, EdgeSpec E tags i coordinate ↔ E i n ∧
            ∃ unit, EdgeSpec E vectorList i unit ∧ EdgeSpec E units coordinate unit) := by
  obtain ⟨image, inverse, imageSpec, inverseInj, inverseEdges⟩ := exists_injectionImageInverse E model unitInj
  refine ⟨image, imageSpec, ?_⟩
  intro listInj
  have list := (realize_injection E ![vectorList, n, image] 0 1 2).mp listInj
  have inverse := (realize_injection E ![inverse, image, domain] 0 1 2).mp inverseInj
  obtain ⟨tags, tagsMap, tagsEdges⟩ := exists_composition E model list.1 inverse.1
  have tagsInj : Realize E ![tags, n, domain] (injection 0 1 2) := by
    refine (realize_injection E ![tags, n, domain] 0 1 2).mpr ⟨tagsMap, ?_⟩
    intro a b c ha hb ac bc
    obtain ⟨_, ua, aUa, uaC⟩ := (tagsEdges a c).mp ac
    obtain ⟨_, ub, bUb, ubC⟩ := (tagsEdges b c).mp bc
    have lmap := (realize_mapsTo E ![vectorList, n, image] 0 1 2).mp list.1
    have eq := inverse.2 ua ub c (lmap.2 a ua ha aUa) (lmap.2 b ub hb bUb) uaC ubC
    exact list.2 a b ua ha hb aUa (eq.symm ▸ bUb)
  refine ⟨tags, tagsInj, fun i coordinate => ?_⟩
  rw [tagsEdges]
  constructor
  · rintro ⟨hi, unit, listEdge, invEdge⟩
    exact ⟨hi, unit, listEdge, ((inverseEdges unit coordinate).mp invEdge).2.2⟩
  · rintro ⟨hi, unit, listEdge, unitEdge⟩
    have lmap := (realize_mapsTo E ![vectorList, n, image] 0 1 2).mp list.1
    have unitImage := lmap.2 i unit hi listEdge
    have umap := (realize_mapsTo E ![units, domain, codomain] 0 1 2).mp
      ((realize_injection E ![units, domain, codomain] 0 1 2).mp unitInj).1
    have coordIn := InternalWordInduction.edge_mem_domain E umap.1 unitEdge
    exact ⟨hi, unit, listEdge, (inverseEdges unit coordinate).mpr ⟨unitImage, coordIn, unitEdge⟩⟩

end OAI.PartitionConsistency.InternalCoordinateTags
