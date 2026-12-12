import InternalProjectionLinearity

/-! The identity endomorphism of an internal vector space. -/

namespace OAI.PartitionConsistency.InternalIdentityLinear

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalFunctionVectorSpace InternalProjectionLinearity

variable {M : Type*} (E : M → M → Prop)

private theorem step_deterministic (model : Models E ZF) {op domain a b x y : M}
    (on : Realize E ![op, domain] (functionOn 0 1))
    (left : StepValue E op a b x) (right : StepValue E op a b y) : x = y := by
  obtain ⟨p, pair, ex⟩ := left
  obtain ⟨q, pair', ey⟩ := right
  have pq := orderedPair_unique E model pair' pair
  subst q
  have hp := edge_mem_domain E on ex
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![op, domain] 0 1).mp on).2 p hp
  exact (unique x ex).trans (unique y ey).symm

/-- Every internal vector space has a linear identity endomorphism. -/
theorem exists_identityLinearMap (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action) :
    ∃ identity, LinearMapSpec E scalars vectors add action identity ∧
      ∀ x y, EdgeSpec E identity x y ↔ E x vectors ∧ x = y := by
  let identityFormula : Formula 2 := Formula.equal 0 1
  obtain ⟨identity, on, edges⟩ := exists_functionGraph E model identityFormula Fin.elim0 vectors (by
    intro x _; exact ⟨x, rfl, fun y h => h.symm⟩)
  have spec (x y : M) : EdgeSpec E identity x y ↔ E x vectors ∧ x = y := by
    have meaning : Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) identityFormula ↔ x = y := by rfl
    exact (realize_edge E ![identity, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => meaning))
  have maps : Realize E ![identity, vectors, vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![identity, vectors, vectors] 0 1 2).mpr
      ⟨on, fun x y _ edge => by obtain ⟨hx, eq⟩ := (spec x y).mp edge; exact eq ▸ hx⟩
  refine ⟨identity, ⟨maps, ?_, ?_⟩, spec⟩
  · intro x y z px py pz sum hx hy xy ex ey ez psum
    have ex' := ((spec x px).mp ex).2
    have ey' := ((spec y py).mp ey).2
    have ez' := ((spec z pz).mp ez).2
    subst px; subst py; subst pz
    exact step_deterministic E model ((realize_mapsTo E ![add, square, vectors] 0 1 2).mp space.additiveGroup.2.2.1).1 xy psum
  · intro a x z px pz scaled ha hx scale ex ez pscale
    have ex' := ((spec x px).mp ex).2
    have ez' := ((spec z pz).mp ez).2
    subst px; subst pz
    exact step_deterministic E model ((realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap).1 scale pscale

#print axioms exists_identityLinearMap

end OAI.PartitionConsistency.InternalIdentityLinear
