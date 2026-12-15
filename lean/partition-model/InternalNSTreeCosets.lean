import InternalNSTree
import InternalNSPrinciples

/-!
# Right cosets and connected representatives

The equivalence graph and the undirected generator graph are subsets of the
internal Cartesian square. Left translations preserve generator edges, so
the union of the represented right cosets is closed under generator steps
in both directions.
-/

namespace OAI.PartitionConsistency.InternalNSTree

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
open InternalWordFold InternalWordInduction InternalGroupTable InternalNSPrinciples

variable {M : Type*} (E : M → M → Prop)

/-- Equality of right cosets, written as a left translation by a subgroup element. -/
def InCoset (m H x y : M) : Prop := ∃ h, E h H ∧ StepValue E m h y x

/-- Adjacency in the undirected Cayley graph. -/
def Adjacent (m genMap x y : M) : Prop :=
  ∃ a g, EdgeSpec E genMap a g ∧ (StepValue E m x g y ∨ StepValue E m y g x)

private theorem exists_relation (model : Models E ZF) {G sq : M}
    (cart : Realize E ![sq, G, G] (cartesian 0 1 2))
    (a b : M) (p : Formula 4) (P : M → M → Prop)
    (meaning : ∀ x y, Realize E ![a, b, x, y] p ↔ P x y) :
    ∃ rel, ∀ x y, E x G → E y G → (EdgeSpec E rel x y ↔ P x y) := by
  let q : Formula 3 := .ex (.ex ((orderedPair 2 3 4).conj (rename ![0, 1, 3, 4] p)))
  have interp (pair : M) : Realize E (Fin.snoc ![a, b] pair) q ↔
      ∃ x y, OrderedPairSpec E pair x y ∧ P x y := by
    simp only [q, Realize, realize_orderedPair, realize_rename]
    refine exists_congr fun x => exists_congr fun y => and_congr Iff.rfl ?_
    have same : (Fin.snoc (Fin.snoc (Fin.snoc ![a, b] pair) x) y ∘ ![0, 1, 3, 4]) =
        ![a, b, x, y] := by
      funext k
      fin_cases k <;> rfl
    rw [same, meaning]
  obtain ⟨rel, spec⟩ := (realize_separation E q).mp
    (model _ (IsZFAxiom.separation q)) ![a, b] sq
  refine ⟨rel, fun x y hx hy => ⟨?_, ?_⟩⟩
  · rintro ⟨pair, inRel, ordered⟩
    obtain ⟨u, v, other, property⟩ := (interp pair).mp ((spec pair).mp inRel).2
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E other ordered
    exact property
  · intro property
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model x y
    have inside := ((realize_cartesian E ![sq, G, G] 0 1 2).mp cart pair).mpr ⟨x, y, hx, hy, ordered⟩
    exact ⟨pair, (spec pair).mpr ⟨inside, (interp pair).mpr ⟨x, y, ordered, property⟩⟩, ordered⟩

variable {G sq m e H hs n B genMap : M}

theorem coset_refl (grp : GroupTable E G sq m e) (grpH : GroupTable E H hs n e)
    {x : M} (hx : E x G) : InCoset E m H x x :=
  ⟨e, grpH.1, (grp.2.2.2.2.1 x hx).1⟩

theorem coset_symm (model : Models E ZF)
    (grp : GroupTable E G sq m e) (grpH : GroupTable E H hs n e) (sub : Subgroup E G m H n)
    {x y : M} (hx : E x G) (hy : E y G) (same : InCoset E m H x y) : InCoset E m H y x := by
  obtain ⟨h, hh, prod⟩ := same
  obtain ⟨k, hk, _, inv⟩ := grpH.2.2.2.2.2 h hh
  obtain ⟨z, ⟨_, hz⟩, _⟩ := existsUnique_stepValue E model (InternalGroupBridge.cart E grp)
    grp.2.2.1 (sub.1 k hk) hx
  have eq := grp.2.2.2.1 k h y e x y z (sub.1 k hk) (sub.1 h hh) hy
    (sub.2 k h e inv) prod (grp.2.2.2.2.1 y hy).1 hz
  exact ⟨k, hk, eq.symm ▸ hz⟩

theorem coset_trans (model : Models E ZF)
    (grp : GroupTable E G sq m e) (grpH : GroupTable E H hs n e) (sub : Subgroup E G m H n)
    {x y z : M} (_hx : E x G) (_hy : E y G) (hz : E z G)
    (hxy : InCoset E m H x y) (hyz : InCoset E m H y z) : InCoset E m H x z := by
  obtain ⟨a, ha, ax⟩ := hxy
  obtain ⟨b, hb, byz⟩ := hyz
  obtain ⟨h, ⟨hh, hab⟩, _⟩ := existsUnique_stepValue E model (InternalGroupBridge.cart E grpH)
    grpH.2.2.1 ha hb
  obtain ⟨v, ⟨_, hv⟩, _⟩ := existsUnique_stepValue E model (InternalGroupBridge.cart E grp)
    grp.2.2.1 (sub.1 h hh) hz
  have eq := grp.2.2.2.1 a b z h y v x (sub.1 a ha) (sub.1 b hb) hz
    (sub.2 a b h hab) byz hv ax
  exact ⟨h, hh, eq ▸ hv⟩

theorem coset_mul (model : Models E ZF)
    (grp : GroupTable E G sq m e) (sub : Subgroup E G m H n)
    {x y g u v : M} (_hx : E x G) (hy : E y G) (hg : E g G) (_hu : E u G) (hv : E v G)
    (hxy : InCoset E m H x y) (xg : StepValue E m x g u) (yg : StepValue E m y g v) :
    InCoset E m H u v := by
  obtain ⟨h, hh, hhx⟩ := hxy
  obtain ⟨z, ⟨_, hz⟩, _⟩ := existsUnique_stepValue E model (InternalGroupBridge.cart E grp)
    grp.2.2.1 (sub.1 h hh) hv
  have eq := grp.2.2.2.1 h y g x v u z (sub.1 h hh) hy hg hhx yg xg hz
  exact ⟨h, hh, eq.symm ▸ hz⟩

private theorem translated_step (model : Models E ZF) (grp : GroupTable E G sq m e)
    {h x y g r t : M} (hh : E h G) (hx : E x G) (hg : E g G) (hr : E r G)
    (xr : StepValue E m h x r) (yt : StepValue E m h y t) (xy : StepValue E m x g y) :
    StepValue E m r g t := by
  obtain ⟨z, ⟨_, hz⟩, _⟩ := existsUnique_stepValue E model (InternalGroupBridge.cart E grp)
    grp.2.2.1 hr hg
  have eq := grp.2.2.2.1 h x g r y z t hh hx hg xr xy hz yt
  exact eq ▸ hz

/-- The internal set of represented elements is closed under all generator edges. -/
theorem exists_partial_transversal (model : Models E ZF) (choice : Realize E Fin.elim0 AC)
    (grp : GroupTable E G sq m e) (grpH : GroupTable E H hs n e) (sub : Subgroup E G m H n)
    (free : FreeOn E B G m e genMap) :
    ∃ reps J, (∀ x, E x reps → E x G) ∧ E e reps ∧
      (∀ x y, E x reps → E y reps → InCoset E m H x y → x = y) ∧
      (∀ S, E e S →
        (∀ a g x y, EdgeSpec E genMap a g → E x reps → E y reps →
          StepValue E m x g y → (E x S ↔ E y S)) →
        ∀ x, E x reps → E x S) ∧
      (∀ x, E x J ↔ E x G ∧ ∃ r, E r reps ∧ InCoset E m H x r) ∧ E e J ∧
      (∀ a g x y, EdgeSpec E genMap a g → E x G → E y G → StepValue E m x g y →
        (E x J ↔ E y J)) := by
  have cart := InternalGroupBridge.cart E grp
  let p : Formula 4 := .ex ((Formula.mem 4 1).conj (stepValue 0 4 3 2))
  obtain ⟨rel, relSpec⟩ := exists_relation E model cart m H p (InCoset E m H) (by
    intro x y
    simp only [p, Realize, InCoset, realize_stepValue]
    rfl)
  let q : Formula 4 := .ex (.ex ((edge 1 4 5).conj
    ((stepValue 0 2 5 3).disj (stepValue 0 3 5 2))))
  obtain ⟨adj, adjSpec⟩ := exists_relation E model cart m genMap q (Adjacent E m genMap) (by
    intro x y
    simp only [q, Realize, Adjacent, realize_edge, realize_stepValue]
    rfl)
  obtain ⟨reps, incl, unit, unique, neighbors, connected⟩ := exists_tree E model choice G e rel adj
    grp.1 (fun x hx => (relSpec x x hx hx).mpr (coset_refl E grp grpH hx))
    (fun x y hx hy h => (relSpec y x hy hx).mpr
      (coset_symm E model grp grpH sub hx hy ((relSpec x y hx hy).mp h)))
  let covered : Formula 3 := .ex ((Formula.mem 3 0).conj (edge 1 2 3))
  obtain ⟨J, raw⟩ := (realize_separation E covered).mp
    (model _ (IsZFAxiom.separation covered)) ![reps, rel] G
  have member (x : M) : E x J ↔ E x G ∧ ∃ r, E r reps ∧ InCoset E m H x r := by
    have meaning : Realize E (Fin.snoc ![reps, rel] x) covered ↔
        ∃ r, E r reps ∧ EdgeSpec E rel x r := by
      simp only [covered, Realize, realize_edge]
      rfl
    rw [raw x, meaning]
    exact and_congr_right fun hx => exists_congr fun r =>
      and_congr_right fun hr => relSpec x r hx (incl r hr)
  have genSpec := (realize_mapsTo E ![genMap, B, G] 0 1 2).mp (FreeOn.maps E free)
  have closed (x y : M) (hx : E x G) (hy : E y G) (adjacent : Adjacent E m genMap x y)
      (hxJ : E x J) : E y J := by
    obtain ⟨a, g, edgeG, stepXY⟩ := adjacent
    have hg := genSpec.2 a g (edge_mem_domain E genSpec.1 edgeG) edgeG
    obtain ⟨r, hr, xr⟩ := ((member x).mp hxJ).2
    have hrG := incl r hr
    obtain ⟨h, hh, hxToR⟩ := coset_symm E model grp grpH sub hx hrG xr
    obtain ⟨t, ⟨ht, hyToT⟩, _⟩ := existsUnique_stepValue E model cart grp.2.2.1 (sub.1 h hh) hy
    have rt : EdgeSpec E adj r t := by
      apply (adjSpec r t hrG ht).mpr
      refine ⟨a, g, edgeG, ?_⟩
      exact stepXY.imp
        (translated_step E model grp (sub.1 h hh) hx hg hrG hxToR hyToT)
        (translated_step E model grp (sub.1 h hh) hy hg ht hyToT hxToR)
    obtain ⟨s, hs, ts⟩ := neighbors r t hr ht rt
    have hsG := incl s hs
    exact (member y).mpr ⟨hy, s, hs, coset_trans E model grp grpH sub hy ht hsG
      (coset_symm E model grp grpH sub ht hy ⟨h, hh, hyToT⟩) ((relSpec t s ht hsG).mp ts)⟩
  refine ⟨reps, J, incl, unit, ?_, ?_, member,
    (member e).mpr ⟨grp.1, e, unit, coset_refl E grp grpH grp.1⟩, ?_⟩
  · exact fun x y hx hy same =>
      unique x y hx hy ((relSpec x y (incl x hx) (incl y hy)).mpr same)
  · intro S he steps
    apply connected S he
    intro x y hx hy hxs adjacent
    obtain ⟨a, g, edgeG, xy⟩ := (adjSpec x y (incl x hx) (incl y hy)).mp adjacent
    exact xy.elim (fun h => (steps a g x y edgeG hx hy h).mp hxs)
      (fun h => (steps a g y x edgeG hy hx h).mpr hxs)
  · intro a g x y edgeG hx hy xy
    exact ⟨closed x y hx hy ⟨a, g, edgeG, .inl xy⟩, closed y x hy hx ⟨a, g, edgeG, .inr xy⟩⟩

end OAI.PartitionConsistency.InternalNSTree
