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

variable {I : Type u} {ord : DirectedOrder I} {finiteType : Type v → Prop}
    (X : TorsorSystem.{u, v} ord finiteType)

/-- Projection lifting for graph-finite groups, with lifts encoded as functional graphs. -/
def GraphFiniteProjection : Prop :=
  ∀ (J : Type u) (order : DirectedOrder J) (groups : GroupSystem.{u, v} order FinitelyGraphEncoded)
    (j : J) (g : groups.carrier j), ∃ r, groups.IsLiftGraph (a := g) r

def HasPointGraph : Prop :=
  ∃ point : (i : I) → X.points i → Prop,
    (∀ i, ∃ x, point i x ∧ ∀ y, point i y → y = x) ∧
    (∀ ⦃i j⦄ (h : ord.le i j) x, point j x → point i (X.restrict h x))

/-- Torsor compactness with the same graph encodings for finiteness and limits. -/
def GraphTorsorCompactness : Prop :=
  ∀ (J : Type u) (order : DirectedOrder J)
    (torsors : TorsorSystem.{u, v} order FinitelyGraphEncoded), torsors.HasPointGraph

/-- The projection principle for graph-finite groups yields a functional graph
of compatible torsor points. The new least index carries the two-element group,
and the lifted nonidentity makes each stage swap the two components. -/
theorem pointGraph_of_projectionWith (asGraph : ∀ {A : Type v}, finiteType A → FinitelyGraphEncoded A)
    (projection : GraphFiniteProjection.{u, v}) : X.HasPointGraph := by
  let groups := SignedPerm.groupSystemWith X asGraph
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

theorem pointGraph_of_projection (X : TorsorSystem.{u, v} ord)
    (projection : GraphFiniteProjection.{u, v}) : X.HasPointGraph :=
  X.pointGraph_of_projectionWith FinitelyEncoded.toGraph projection

/-- Lift a prescribed coordinate by applying graph torsor compactness to the
fiber torsors on the cofinal tail. Upper bounds are used only as local witnesses. -/
theorem graphProjection_of_graphCompactness
    (compact : GraphTorsorCompactness.{u, v}) : GraphFiniteProjection.{u, v} := by
  intro J order groups i₀ a
  let fibers := groups.fiberSystemWith a FinitelyGraphEncoded.subtype
  obtain ⟨point, hasPoint, coherent⟩ := compact (order.Tail i₀) (order.tailOrder i₀) fibers
  have unique {j : order.Tail i₀} {x y : fibers.points j} (hx : point j x)
      (hy : point j y) : x = y := by
    obtain ⟨z, _, hz⟩ := hasPoint j
    exact (hz x hx).trans (hz y hy).symm
  let lift (i : J) (x : groups.carrier i) :=
    ∃ (j : order.Tail i₀) (h : order.le i j.val) (p : fibers.points j),
      point j p ∧ (groups.bond h).map p.val = x
  refine ⟨lift, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨j, hj, hij⟩ := order.upper i₀ i
    obtain ⟨p, hp, _⟩ := hasPoint ⟨j, hj⟩
    exact ⟨(groups.bond hij).map p.val, ⟨j, hj⟩, hij, p, hp, rfl⟩
  · rintro i x y ⟨j, hij, p, hp, hx⟩ ⟨k, hik, q, hq, hy⟩
    obtain ⟨l, hjl, hkl⟩ := (order.tailOrder i₀).upper j k
    obtain ⟨t, ht, _⟩ := hasPoint l
    have hp' : (groups.bond hjl).map t.val = p.val :=
      congrArg Subtype.val (unique (coherent hjl t ht) hp)
    have hq' : (groups.bond hkl).map t.val = q.val :=
      congrArg Subtype.val (unique (coherent hkl t ht) hq)
    calc
      x = (groups.bond hij).map p.val := hx.symm
      _ = (groups.bond hij).map ((groups.bond hjl).map t.val) :=
        congrArg (groups.bond hij).map hp'.symm
      _ = (groups.bond (order.trans hij hjl)).map t.val := groups.bond_trans hij hjl t.val
      _ = (groups.bond (order.trans hik hkl)).map t.val := rfl
      _ = (groups.bond hik).map ((groups.bond hkl).map t.val) :=
        (groups.bond_trans hik hkl t.val).symm
      _ = (groups.bond hik).map q.val := congrArg (groups.bond hik).map hq'
      _ = y := hy
  · rintro i j hij x ⟨k, hjk, p, hp, hx⟩
    exact ⟨k, order.trans hij hjk, p, hp,
      (groups.bond_trans hij hjk p.val).symm.trans (congrArg (groups.bond hij).map hx)⟩
  · let base : order.Tail i₀ := ⟨i₀, order.refl i₀⟩
    obtain ⟨p, hp, _⟩ := hasPoint base
    exact ⟨base, order.refl i₀, p, hp, p.property⟩

/-- Both implications for the same finite encodings and coherent functional graphs. -/
theorem graphProjection_iff_graphCompactness :
    GraphFiniteProjection.{u, v} ↔ GraphTorsorCompactness.{u, v} :=
  ⟨fun projection _ _ torsors => torsors.pointGraph_of_projectionWith (fun h => h) projection,
    graphProjection_of_graphCompactness⟩

/-- Use graph encodings for the finiteness proofs, retaining the given torsor data. -/
def graphEncoded (X : TorsorSystem.{u, v} ord) : TorsorSystem.{u, v} ord FinitelyGraphEncoded where
  carrier := X.carrier
  group := X.group
  finite i := (X.finite i).toGraph
  bond := X.bond
  bond_refl := X.bond_refl
  bond_trans := X.bond_trans
  surjective := X.surjective
  points := X.points
  finitePoints i := (X.finitePoints i).toGraph
  inhabitedPoints := X.inhabitedPoints
  action := X.action
  restrict := X.restrict
  restrict_refl := X.restrict_refl
  restrict_trans := X.restrict_trans
  restrict_surjective := X.restrict_surjective
  equivariant := X.equivariant

end ACZoo.FiniteTorsors.TorsorSystem

namespace ACZoo.FiniteTorsors.FiniteChoice

universe u

variable {I : Type u} [DecidableEq I] (A : I → Type u) (n : I → Nat)

/-- The graph version of finite choice for families with specified positive sizes. -/
theorem finite_choiceGraph_of_graphCompactness (positive : ∀ i, 0 < n i)
    (available : ∀ i, Nonempty (Enums A n i))
    (compact : TorsorSystem.GraphTorsorCompactness.{u, u}) :
    ∃ select : (i : I) → A i → Prop, ∀ i, ∃ x, select i x ∧ ∀ y, select i y → y = x := by
  let system := (enumerationSystem A n available).graphEncoded
  obtain ⟨point, total, _⟩ := compact (List I) (listOrder I) system
  let read (i : I) (e : system.points [i]) : A i := (e i List.mem_cons_self).map ⟨0, positive i⟩
  refine ⟨fun i x => ∃ e, point [i] e ∧ read i e = x, ?_⟩
  intro i
  obtain ⟨e, he, unique⟩ := total [i]
  refine ⟨read i e, ⟨e, he, rfl⟩, ?_⟩
  rintro y ⟨f, hf, hy⟩
  exact hy.symm.trans (congrArg (read i) (unique f hf))

theorem finite_choiceGraph_of_graphProjection (positive : ∀ i, 0 < n i)
    (available : ∀ i, Nonempty (Enums A n i))
    (projection : TorsorSystem.GraphFiniteProjection.{u, u}) :
    ∃ select : (i : I) → A i → Prop, ∀ i, ∃ x, select i x ∧ ∀ y, select i y → y = x :=
  finite_choiceGraph_of_graphCompactness A n positive available
    (TorsorSystem.graphProjection_iff_graphCompactness.mp projection)

end ACZoo.FiniteTorsors.FiniteChoice

#print axioms ACZoo.FiniteTorsors.TorsorSystem.graphProjection_of_graphCompactness
#print axioms ACZoo.FiniteTorsors.TorsorSystem.graphProjection_iff_graphCompactness
#print axioms ACZoo.FiniteTorsors.FiniteChoice.finite_choiceGraph_of_graphCompactness
#print axioms ACZoo.FiniteTorsors.FiniteChoice.finite_choiceGraph_of_graphProjection
