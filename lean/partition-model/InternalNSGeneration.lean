import InternalNSPrinciples
import InternalSubspaceVectorSpace

/-!
# Generation from the internal universal property

For any internal subgroup containing the generators, the map into the
subgroup induced by the basis must be the identity after inclusion.
The right-translation form of generation follows by taking the subgroup
of translations preserving an internal set.
-/

namespace OAI.PartitionConsistency.InternalNSGeneration

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalGroupBridge InternalEvaluationHomomorphism
  InternalFreeUniversalProperty InternalFreeRankOneCentral InternalNSPrinciples
  InternalSubspaceVectorSpace

variable {M : Type*} (E : M → M → Prop)

theorem dom {f A B x y : M} (h : Realize E ![f, A, B] (mapsTo 0 1 2))
    (edge : EdgeSpec E f x y) : E x A :=
  InternalWordInduction.edge_mem_domain E ((realize_mapsTo E ![f, A, B] 0 1 2).mp h).1 edge

theorem ran {f A B x y : M} (h : Realize E ![f, A, B] (mapsTo 0 1 2))
    (edge : EdgeSpec E f x y) : E y B :=
  ((realize_mapsTo E ![f, A, B] 0 1 2).mp h).2 x y (dom E h edge) edge

theorem val {f A B x : M} (h : Realize E ![f, A, B] (mapsTo 0 1 2)) (hx : E x A) :
    ∃ y, EdgeSpec E f x y := by
  obtain ⟨y, hy, _⟩ := ((realize_functionOn E ![f, A] 0 1).mp
    ((realize_mapsTo E ![f, A, B] 0 1 2).mp h).1).2 x hx
  exact ⟨y, hy⟩

theorem single {f A B x y z : M} (h : Realize E ![f, A, B] (mapsTo 0 1 2))
    (hy : EdgeSpec E f x y) (hz : EdgeSpec E f x z) : y = z := by
  obtain ⟨_, _, u⟩ := ((realize_functionOn E ![f, A] 0 1).mp
    ((realize_mapsTo E ![f, A, B] 0 1 2).mp h).1).2 x (dom E h hy)
  exact (u y hy).trans (u z hz).symm

theorem resize {f A B D : M} (h : Realize E ![f, A, B] (mapsTo 0 1 2))
    (inD : ∀ x y, EdgeSpec E f x y → E y D) : Realize E ![f, A, D] (mapsTo 0 1 2) :=
  (realize_mapsTo E ![f, A, D] 0 1 2).mpr
    ⟨((realize_mapsTo E ![f, A, B] 0 1 2).mp h).1, fun x y _ => inD x y⟩

theorem prod_mem {G gs m e x y z : M} (grp : GroupTable E G gs m e)
    (step : StepValue E m x y z) : E x G ∧ E y G ∧ E z G := by
  obtain ⟨p, hp, edge⟩ := step
  obtain ⟨a, b, ha, hb, pair⟩ :=
    ((realize_cartesian E ![gs, G] 0 1 1).mp grp.2.1 p).mp (dom E grp.2.2.1 edge)
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hp pair
  exact ⟨ha, hb, ran E grp.2.2.1 edge⟩

theorem prod_eq (model : Models E ZF) {G gs m e x y z t : M} (grp : GroupTable E G gs m e)
    (hz : StepValue E m x y z) (ht : StepValue E m x y t) : z = t := by
  obtain ⟨p, hp, edge⟩ := hz
  obtain ⟨q, hq, edge'⟩ := ht
  obtain rfl := orderedPair_unique E model hp hq
  exact single E grp.2.2.1 edge edge'

theorem prod_exists (model : Models E ZF) {G gs m e x y : M} (grp : GroupTable E G gs m e)
    (hx : E x G) (hy : E y G) : ∃ z, E z G ∧ StepValue E m x y z :=
  (existsUnique_stepValue E model (cart E grp) grp.2.2.1 hx hy).exists

theorem hom_ext (model : Models E ZF) {B G m e gen D ds n d f g : M}
    (free : FreeOn E B G m e gen) (target : GroupTable E D ds n d)
    (first : GroupHomomorphism E G D m n e d f) (second : GroupHomomorphism E G D m n e d g)
    (agree : ∀ a x y, EdgeSpec E gen a x → EdgeSpec E f x y → EdgeSpec E g x y) :
    f = g := by
  obtain ⟨input, maps, spec⟩ := exists_composition E model (free.maps E) first.1
  have ext : ExtendsGeneratorMap E gen input f := by
    intro a x y hx hy
    obtain ⟨_, z, hz, h⟩ := (spec a y).mp hy
    exact single E (free.maps E) hz hx ▸ h
  exact (free.2 D ds n d input target maps).unique ⟨first, ext⟩
    ⟨second, fun a x y hx hy => agree a x y hx (ext a x y hx hy)⟩

theorem generated (model : Models E ZF) {B G gs m e gen J : M}
    (grp : GroupTable E G gs m e) (free : FreeOn E B G m e gen)
    (sub : ∀ x, E x J → E x G) (unit : E e J)
    (closed : ∀ x y z, E x J → E y J → StepValue E m x y z → E z J)
    (inv : ∀ x y, E x J → E y G → StepValue E m x y e → StepValue E m y x e → E y J)
    (letters : ∀ a x, EdgeSpec E gen a x → E x J) : ∀ x, E x G → E x J := by
  obtain ⟨js, n, sq, maps, up, down⟩ :=
    exists_restrictedBinaryOperation E model (cart E grp) grp.2.2.1 sub sub closed
  have group : GroupTable E J js n e := by
    refine ⟨unit, (realize_cartesian E ![js, J] 0 1 1).mpr
      ((realize_cartesian E ![js, J, J] 0 1 2).mp sq), maps, ?_, ?_, ?_⟩
    · intro a b c ab bc x y ha hb hc hab hbc hx hy
      exact grp.2.2.2.1 a b c ab bc x y (sub a ha) (sub b hb) (sub c hc)
        (up a b ab hab) (up b c bc hbc) (up ab c x hx) (up a bc y hy)
    · intro a ha
      have h := grp.2.2.2.2.1 a (sub a ha)
      exact ⟨down e a a unit ha h.1, down a e a ha unit h.2⟩
    · intro a ha
      obtain ⟨b, hb, ab, ba⟩ := grp.2.2.2.2.2 a (sub a ha)
      have inJ := inv a b ha hb ab ba
      exact ⟨b, inJ, down a b e ha inJ ab, down b a e inJ ha ba⟩
  obtain ⟨f, ⟨hom, ext⟩, _⟩ := free.2 J js n e gen group (resize E (free.maps E) letters)
  have self : GroupHomomorphism E G G m m e e f :=
    ⟨resize E hom.1 (fun _ y h => sub y (ran E hom.1 h)), hom.2.1,
      fun a b c x y z h ha hb hc => up x y z (hom.2.2 a b c x y z h ha hb hc)⟩
  obtain ⟨ident, idHom, spec⟩ := exists_identityHom E model grp
  have idExt : ExtendsGeneratorMap E gen gen ident := by
    intro a x y hx hy
    exact (spec x y).mpr ⟨ran E (free.maps E) hx, single E (free.maps E) hy hx⟩
  have eq := (free.2 G gs m e gen grp (free.maps E)).unique ⟨self, ext⟩ ⟨idHom, idExt⟩
  subst f
  exact fun x hx => ran E hom.1 ((spec x x).mpr ⟨hx, rfl⟩)

private def Preserves (G m J g : M) : Prop :=
  ∀ x y, E x G → E y G → StepValue E m x g y → (E x J ↔ E y J)

private def preserves : Formula 4 :=
  .all (.all ((Formula.mem 4 0).imp ((Formula.mem 5 0).imp
    ((stepValue 1 4 3 5).imp ((Formula.mem 4 2).iff (Formula.mem 5 2))))))

private theorem realize_preserves (G m J g : M) :
    Realize E (Fin.snoc ![G, m, J] g) preserves ↔ Preserves E G m J g := by
  simp only [preserves, Preserves, Realize, realize_stepValue]
  exact forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
    imp_congr_right fun _ => imp_congr_right fun _ => iff_def.symm

/-- An internal set containing the identity and invariant under generator
edges in both directions contains the whole group. -/
theorem generated_right (model : Models E ZF) {B G gs m e gen : M}
    (grp : GroupTable E G gs m e) (free : FreeOn E B G m e gen) (J : M) (unit : E e J)
    (closed : ∀ a g x y, EdgeSpec E gen a g → E x G → E y G →
      StepValue E m x g y → (E x J ↔ E y J)) : ∀ x, E x G → E x J := by
  obtain ⟨K, raw⟩ := (realize_separation E preserves).mp
    (model _ (IsZFAxiom.separation preserves)) ![G, m, J] G
  have spec (a : M) : E a K ↔ E a G ∧ Preserves E G m J a :=
    (raw a).trans (and_congr Iff.rfl (realize_preserves E G m J a))
  have hunit : E e K := by
    refine (spec e).mpr ⟨grp.1, ?_⟩
    intro a b ha _ step
    rw [prod_eq E model grp step (grp.2.2.2.2.1 a ha).2]
  have mul (a b c : M) (ha : E a K) (hb : E b K) (ab : StepValue E m a b c) : E c K := by
    obtain ⟨aG, pa⟩ := (spec a).mp ha
    obtain ⟨bG, pb⟩ := (spec b).mp hb
    refine (spec c).mpr ⟨(prod_mem E grp ab).2.2, ?_⟩
    intro x y hx hy xy
    obtain ⟨u, hu, xu⟩ := prod_exists E model grp hx aG
    obtain ⟨v, hv, uv⟩ := prod_exists E model grp hu bG
    obtain rfl := grp.2.2.2.1 x a b u c v y hx aG bG xu ab uv xy
    exact (pa x u hx hu xu).trans (pb u v hu hv uv)
  have inv (a b : M) (ha : E a K) (hb : E b G) (_ : StepValue E m a b e)
      (ba : StepValue E m b a e) : E b K := by
    obtain ⟨aG, pa⟩ := (spec a).mp ha
    refine (spec b).mpr ⟨hb, ?_⟩
    intro x y hx hy xy
    obtain ⟨z, _, yz⟩ := prod_exists E model grp hy aG
    have eq := grp.2.2.2.1 x b a y e z x hx hb aG xy ba yz (grp.2.2.2.2.1 x hx).2
    subst z
    exact (pa y x hy hx yz).symm
  have full := generated E model grp free (fun x h => ((spec x).mp h).1) hunit mul inv
    (fun a g h => (spec g).mpr ⟨ran E (free.maps E) h, fun x y => closed a g x y h⟩)
  intro x hx
  exact (((spec x).mp (full x hx)).2 e x grp.1 hx (grp.2.2.2.2.1 x hx).1).mp unit

theorem cancel_right (model : Models E ZF) {D ds n d a b c t : M}
    (grp : GroupTable E D ds n d) (ac : StepValue E n a c t) (bc : StepValue E n b c t) :
    a = b := by
  obtain ⟨ha, hc, ht⟩ := prod_mem E grp ac
  have hb := (prod_mem E grp bc).1
  obtain ⟨i, hi, ci, _⟩ := grp.2.2.2.2.2 c hc
  obtain ⟨s, _, ts⟩ := prod_exists E model grp ht hi
  have sa := grp.2.2.2.1 a c i t d s a ha hc hi ac ci ts (grp.2.2.2.2.1 a ha).2
  have sb := grp.2.2.2.1 b c i t d s b hb hc hi bc ci ts (grp.2.2.2.2.1 b hb).2
  exact sa.symm.trans sb

end OAI.PartitionConsistency.InternalNSGeneration
