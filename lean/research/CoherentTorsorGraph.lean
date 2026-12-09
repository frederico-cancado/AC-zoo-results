import BottomProjection
import EquivariantGraphBonds

/-!
# Reading a coherent point from component-swapping automorphisms

The final step of `P ⇒ T` in §5 of the algebraic-closures supplement evaluates
each lifted automorphism at the identity of the regular group orbit. This
formulates that step with a functional graph for the torsor values.
-/

namespace ACZoo.FiniteTorsors.TorsorSystem

universe u v

variable {I : Type u} {ord : DirectedOrder I} (X : TorsorSystem.{u, v} ord)

/-- Projection lifting for graph-finite groups, with lifts encoded as functional graphs. -/
def GraphFiniteProjection : Prop :=
  ∀ (J : Type u) (order : DirectedOrder J) (groups : GroupSystem.{u, v} order FinitelyGraphEncoded)
    (j : J) (g : groups.carrier j), ∃ r, groups.IsLiftGraph (a := g) r

def HasPointGraph : Prop :=
  ∃ point : (i : I) → X.points i → Prop,
    (∀ i, ∃ x, point i x ∧ ∀ y, point i y → y = x) ∧
    (∀ ⦃i j⦄ (h : ord.le i j) x, point j x → point i (X.restrict h x))

/-- The projection principle for graph-finite groups yields a functional graph
of compatible torsor points. The new least index carries the two-element group,
and the lifted nonidentity makes each stage swap the two components. -/
theorem pointGraph_of_projection (projection : GraphFiniteProjection.{u, v}) : X.HasPointGraph := by
  let groups := SignedPerm.groupSystem X
  have commute : ∀ ⦃i j : I⦄ (h : ord.le i j) (p : groups.carrier j),
      (SignedPerm.flipHom X i).map ((groups.bond h).map p) = (SignedPerm.flipHom X j).map p := by
    intro i j h p
    exact SignedPerm.flip_commutes X h p
  let augmented := groups.withBottom boolGroup (SignedPerm.flipHom X) boolGroup_finite
    (SignedPerm.flip_surjective X) commute
  have lifted := projection (Option I) ord.withBottom augmented none ⟨true⟩
  obtain ⟨lift, total, unique, compatible, flips⟩ := groups.lift_graph_from_bottom
    boolGroup (SignedPerm.flipHom X)
    boolGroup_finite (SignedPerm.flip_surjective X) commute ⟨true⟩ lifted
  let point (i : I) (x : X.points i) :=
    ∃ p : X.SignedPerm i, lift i p ∧ p.perm.relates (.inl (X.group i).one) (.inr x)
  refine ⟨point, ?_, ?_⟩
  · intro i
    obtain ⟨p, hp⟩ := total i
    have flipped : p.flip = true := congrArg ULift.down (flips i p hp)
    obtain ⟨y, hy⟩ := p.perm.spec.leftTotal (.inl (X.group i).one)
    cases y with
    | inl g =>
        have impossible : false = (p.flip ^^ false) := p.sign hy
        rw [flipped] at impossible
        contradiction
    | inr x =>
        refine ⟨x, ⟨p, hp, hy⟩, ?_⟩
        rintro z ⟨q, hq, hz⟩
        cases unique i p q hp hq
        exact Sum.inr.inj (p.perm.spec.leftUnique hz hy)
  · rintro i j h x ⟨p, hp, hx⟩
    refine ⟨(groups.bond h).map p, compatible i j h p hp, ?_⟩
    exact ⟨.inl (X.group j).one, .inr x, hx, congrArg Sum.inl (X.bond h).map_one, rfl⟩

end ACZoo.FiniteTorsors.TorsorSystem
