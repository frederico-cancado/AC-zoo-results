import InternalNSTreeUniqueness

/-!
# The Schreier generating map is a basis once assignments extend

For injectivity, assign each label its formal generator in the internal
free group on the label set. Equality of the two Schreier generators would
force equality of the formal generators and consequently of the labels.
-/

namespace OAI.PartitionConsistency.InternalNSTree

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalGroupTable InternalNSPrinciples InternalNSGeneration
open InternalEvaluationHomomorphism InternalFreeUniversalProperty

variable {M : Type*} (E : M → M → Prop)

/-- Existence of extensions, together with the internal transversal, gives
the full universal property and injectivity for the subgroup basis. -/
theorem free_on_of_extensions (model : Models E ZF)
    {G sq m e H hs n B genMap reps s L u : M}
    (grp : GroupTable E G sq m e) (grpH : GroupTable E H hs n e) (sub : Subgroup E G m H n)
    (free : FreeOn E B G m e genMap) (data : SchreierData E G m e H B genMap reps s L u)
    (extend : ∀ D ds t d input, GroupTable E D ds t d →
      Realize E ![input, L, D] (mapsTo 0 1 2) →
      ∃ f, GroupHomomorphism E H D n t e d f ∧ ExtendsGeneratorMap E u input f) :
    FreeOn E L H n e u := by
  constructor
  · obtain ⟨D, ds, t, d, input, target, basis⟩ := exists_free E model L
    obtain ⟨f, hom, ext⟩ := extend D ds t d input target (basis.maps E)
    apply (realize_injection E ![u, L, H] 0 1 2).mpr
    refine ⟨data.genMaps, fun i j h hi hj ih jh => ?_⟩
    obtain ⟨a, ia⟩ := val E (basis.maps E) hi
    obtain ⟨b, jb⟩ := val E (basis.maps E) hj
    obtain rfl := single E hom.1 (ext i h a ih ia) (ext j h b jh jb)
    exact ((realize_injection E ![input, L, D] 0 1 2).mp basis.1).2 i j _ hi hj ia jb
  · intro D ds t d input target inputMap
    obtain ⟨f, hom, ext⟩ := extend D ds t d input target inputMap
    refine ⟨f, ⟨hom, ext⟩, fun q hq => ?_⟩
    exact extension_unique E model grp grpH sub free data target inputMap hq.1 hom hq.2 ext

end OAI.PartitionConsistency.InternalNSTree
