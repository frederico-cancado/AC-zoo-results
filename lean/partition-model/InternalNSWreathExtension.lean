import InternalNSTreeTransversal
import InternalNSWreathCocycle

/-!
# Extending an assignment on the internal Schreier generators

Label the edge indexed by `a` at a point `x` by the assigned value at
`(s(x), a)` if this pair indexes a Schreier generator, and by the identity
otherwise. The cocycle on these labels is constant on right cosets in its
first argument. Its evaluation at the identity restricts to a homomorphism
on the subgroup, and connectedness makes it trivial on the transversal.
-/

namespace OAI.PartitionConsistency.InternalNSWreathExtension

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalSetOperations
open InternalWordFold InternalGroupTable InternalNSPrinciples InternalNSGeneration
open InternalEvaluationHomomorphism InternalFreeUniversalProperty InternalNSTree InternalNSWreathCocycle

variable {M : Type*} (E : M → M → Prop)

private def Assigned (L input d p y : M) : Prop :=
  (E p L ∧ EdgeSpec E input p y) ∨ (¬ E p L ∧ y = d)

private def labelFormula : Formula 6 :=
  let out : Formula 10 := ((Formula.mem 9 1).conj (edge 2 9 5)).disj
    ((Formula.mem 9 1).neg.conj (Formula.equal 5 3))
  .ex (.ex (.ex (.ex ((orderedPair 4 6 7).conj ((edge 0 6 8).conj
    ((orderedPair 9 8 7).conj out))))))

private theorem realize_labelFormula (s L input d row y : M) :
    Realize E (Fin.snoc (Fin.snoc ![s, L, input, d] row) y) labelFormula ↔
      ∃ x a r p, OrderedPairSpec E row x a ∧ EdgeSpec E s x r ∧ OrderedPairSpec E p r a ∧
        Assigned E L input d p y := by
  simp only [labelFormula, Assigned, Realize, realize_orderedPair, realize_edge]
  rfl

private theorem assigned_eq {L input d p y z D : M}
    (maps : Realize E ![input, L, D] (mapsTo 0 1 2))
    (hy : Assigned E L input d p y) (hz : Assigned E L input d p z) : y = z := by
  rcases hy with ⟨hp, hy⟩ | ⟨hp, hy⟩
  · exact single E maps hy ((hz.resolve_right (fun h => h.1 hp)).2)
  · exact hy.trans (hz.resolve_left (fun h => hp h.1)).2.symm

private theorem exists_labels (model : Models E ZF) {G B reps s L input D d P : M}
    (repMap : Realize E ![s, G, reps] (mapsTo 0 1 2))
    (hd : E d D) (maps : Realize E ![input, L, D] (mapsTo 0 1 2))
    (cart : Realize E ![P, G, B] (cartesian 0 1 2)) :
    ∃ labels, Realize E ![labels, P, D] (mapsTo 0 1 2) ∧
      ∀ x a r p y, E a B → EdgeSpec E s x r → OrderedPairSpec E p r a →
        (StepValue E labels x a y ↔ Assigned E L input d p y) := by
  have pairSpec := (realize_cartesian E ![P, G, B] 0 1 2).mp cart
  have total (row : M) (hr : E row P) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![s, L, input, d] row) y) labelFormula := by
    obtain ⟨x, a, hx, _, xa⟩ := (pairSpec row).mp hr
    obtain ⟨r, xr⟩ := val E repMap hx
    obtain ⟨p, pa⟩ := orderedPair_exists E model r a
    have out : ∃ y, Assigned E L input d p y := by
      by_cases hp : E p L
      · obtain ⟨y, py⟩ := val E maps hp
        exact ⟨y, .inl ⟨hp, py⟩⟩
      · exact ⟨d, .inr ⟨hp, rfl⟩⟩
    obtain ⟨y, hy⟩ := out
    refine ⟨y, (realize_labelFormula E _ _ _ _ _ _).mpr ⟨x, a, r, p, xa, xr, pa, hy⟩, ?_⟩
    intro z hz
    obtain ⟨x', a', r', p', xa', xr', pa', hz'⟩ := (realize_labelFormula E _ _ _ _ _ _).mp hz
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E xa' xa
    obtain rfl := single E repMap xr' xr
    obtain rfl := orderedPair_unique E model pa' pa
    exact assigned_eq E maps hz' hy
  obtain ⟨labels, on, edges⟩ := exists_functionGraph E model labelFormula ![s, L, input, d] P total
  have spec (row y : M) : EdgeSpec E labels row y ↔ E row P ∧
      ∃ x a r p, OrderedPairSpec E row x a ∧ EdgeSpec E s x r ∧ OrderedPairSpec E p r a ∧
        Assigned E L input d p y :=
    (realize_edge E ![labels, row, y] 0 1 2).symm.trans
      ((edges row y).trans (and_congr_right fun _ => realize_labelFormula E _ _ _ _ _ _))
  refine ⟨labels, (realize_mapsTo E ![labels, P, D] 0 1 2).mpr ⟨on, ?_⟩, ?_⟩
  · intro row y _ h
    obtain ⟨_, _, _, _, _, _, _, _, out⟩ := (spec row y).mp h
    rcases out with ⟨_, py⟩ | ⟨_, rfl⟩
    · exact ran E maps py
    · exact hd
  · intro x a r p y ha xr pa
    constructor
    · rintro ⟨row, xa, h⟩
      obtain ⟨_, x', a', r', p', xa', xr', pa', out⟩ := (spec row y).mp h
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E xa' xa
      obtain rfl := single E repMap xr' xr
      obtain rfl := orderedPair_unique E model pa' pa
      exact out
    · intro out
      obtain ⟨row, xa⟩ := orderedPair_exists E model x a
      exact ⟨row, xa, (spec row y).mpr ⟨(pairSpec row).mpr ⟨x, a, dom E repMap xr, ha, xa⟩,
        x, a, r, p, xa, xr, pa, out⟩⟩

variable {G gs m e H hs n B genMap reps s L u D ds t d input C labels : M}

private theorem exists_invariant_labels (model : Models E ZF)
    (grp : GroupTable E G gs m e) (grpH : GroupTable E H hs n e) (sub : Subgroup E G m H n)
    (free : FreeOn E B G m e genMap) (data : SchreierData E G m e H B genMap reps s L u)
    (target : GroupTable E D ds t d) (maps : Realize E ![input, L, D] (mapsTo 0 1 2)) :
    ∃ labels C, Cocycle E G gs m e genMap D t d labels C (InCoset E m H) ∧
      ∀ r a p y, E r reps → E a B → OrderedPairSpec E p r a →
        (StepValue E labels r a y ↔ Assigned E L input d p y) := by
  obtain ⟨P, cart⟩ := exists_cartesian E model G B
  obtain ⟨lab, labMap, law⟩ := exists_labels E model data.maps target.1 maps cart
  have compat (x y g xg yg : M) (rel : InCoset E m H x y)
      (mx : StepValue E m x g xg) (my : StepValue E m y g yg) : InCoset E m H xg yg := by
    obtain ⟨hx, hg, hxg⟩ := prod_mem E grp mx
    obtain ⟨hy, _, hyg⟩ := prod_mem E grp my
    exact coset_mul E model grp sub hx hy hg hxg hyg rel mx my
  have same (x y a p q : M) (rel : InCoset E m H x y)
      (xp : StepValue E lab x a p) (yq : StepValue E lab y a q) : p = q := by
    obtain ⟨hx, ha, _⟩ := pair_mem E cart labMap xp
    have hy := (pair_mem E cart labMap yq).1
    obtain ⟨r, yr⟩ := val E data.maps hy
    obtain ⟨_, hr, rel'⟩ := (data.rep y r).mp yr
    have xr := (data.rep x r).mpr ⟨hx, hr,
      coset_trans E model grp grpH sub hx hy (data.incl r hr) rel rel'⟩
    obtain ⟨z, za⟩ := orderedPair_exists E model r a
    exact assigned_eq E maps ((law _ _ _ _ _ ha xr za).mp xp) ((law _ _ _ _ _ ha yr za).mp yq)
  obtain ⟨c, hc⟩ := exists_cocycle E model grp free target cart labMap (InCoset E m H) compat same
  refine ⟨lab, c, hc, ?_⟩
  intro r a p y hr ha pa
  have hrG := data.incl r hr
  exact law _ _ _ _ _ ha ((data.rep r r).mpr ⟨hrG, hr, coset_refl E grp grpH hrG⟩) pa


private theorem trivial_on_reps (model : Models E ZF) (grp : GroupTable E G gs m e)
    (data : SchreierData E G m e H B genMap reps s L u)
    (target : GroupTable E D ds t d)
    (cocycle : Cocycle E G gs m e genMap D t d labels C (InCoset E m H))
    (law : ∀ r a p y, E r reps → E a B → OrderedPairSpec E p r a →
      (StepValue E labels r a y ↔ Assigned E L input d p y)) :
    ∀ r, E r reps → StepValue E C e r d := by
  let φ : Formula 4 := stepValue 0 1 3 2
  obtain ⟨J, raw⟩ := (realize_separation E φ).mp (model _ (IsZFAxiom.separation φ)) ![C, e, d] reps
  have spec (r : M) : E r J ↔ E r reps ∧ StepValue E C e r d :=
    (raw r).trans (and_congr_right fun _ => realize_stepValue E _ 0 1 3 2)
  have init := (spec e).mpr ⟨data.unit, cocycle.unit e grp.1⟩
  have every : ∀ r, E r reps → E r J := by
    apply data.connected J init
    intro a g x y ag hx hy xy
    obtain ⟨p, pa⟩ := orderedPair_exists E model x a
    have missing : ¬ E p L := by
      intro hp
      obtain ⟨x', a', g', y', pa', _, ag', xy', hn⟩ := (data.mem p).mp hp
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E pa' pa
      obtain rfl := single E data.basisMaps ag' ag
      exact hn (prod_eq E model grp xy xy' ▸ hy)
    have xG := data.incl x hx
    have yG := data.incl y hy
    have label := (law x a p d hx (dom E data.basisMaps ag) pa).mpr (.inr ⟨missing, rfl⟩)
    have xd := cocycle.letter x a g d xG ag label
    have sq := InternalGroupBridge.cart E grp
    obtain ⟨i, ci⟩ := pair_val E model sq cocycle.maps grp.1 xG
    obtain ⟨j, cj⟩ := pair_val E model sq cocycle.maps grp.1 yG
    have mul := cocycle.mul e x g x y i d j grp.1 (grp.2.2.2.2.1 x xG).1 xy ci xd cj
    have eq := prod_eq E model target mul (target.2.2.2.2.1 i (prod_mem E target mul).1).2
    subst j
    constructor
    · intro h
      have same := pair_single E model cocycle.maps ci ((spec x).mp h).2
      exact (spec y).mpr ⟨hy, same ▸ cj⟩
    · intro h
      have same := pair_single E model cocycle.maps cj ((spec y).mp h).2
      exact (spec x).mpr ⟨hx, same ▸ ci⟩
  exact fun r hr => ((spec r).mp (every r hr)).2

/-- The subgroup acts trivially on the identity coset, so the cocycle at
the identity has the same value at every starting point in the subgroup. -/
private theorem subgroup_value (model : Models E ZF) (grp : GroupTable E G gs m e)
    (sub : Subgroup E G m H n)
    (cocycle : Cocycle E G gs m e genMap D t d labels C (InCoset E m H))
    {x y z : M} (hx : E x H) (hy : E y G) (ez : StepValue E C e y z) :
    StepValue E C x y z := by
  have xG := sub.1 x hx
  obtain ⟨p, xp⟩ := pair_val E model (InternalGroupBridge.cart E grp) cocycle.maps xG hy
  have rel : InCoset E m H x e := ⟨x, hx, (grp.2.2.2.2.1 x xG).2⟩
  exact cocycle.invariant x e y p z xG grp.1 rel xp ez ▸ xp

private theorem exists_restriction (model : Models E ZF) (grp : GroupTable E G gs m e)
    (grpH : GroupTable E H hs n e) (sub : Subgroup E G m H n)
    (cocycle : Cocycle E G gs m e genMap D t d labels C (InCoset E m H)) :
    ∃ f, GroupHomomorphism E H D n t e d f ∧
      ∀ x y, EdgeSpec E f x y ↔ E x H ∧ StepValue E C e x y := by
  let φ : Formula 4 := stepValue 0 1 2 3
  have sq := InternalGroupBridge.cart E grp
  have total (x : M) (hx : E x H) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![C, e] x) y) φ := by
    obtain ⟨y, hy⟩ := pair_val E model sq cocycle.maps grp.1 (sub.1 x hx)
    refine ⟨y, (realize_stepValue E _ 0 1 2 3).mpr hy, ?_⟩
    intro z hz
    exact pair_single E model cocycle.maps ((realize_stepValue E _ 0 1 2 3).mp hz) hy
  obtain ⟨f, on, edges⟩ := exists_functionGraph E model φ ![C, e] H total
  have spec (x y : M) : EdgeSpec E f x y ↔ E x H ∧ StepValue E C e x y :=
    (realize_edge E ![f, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_stepValue E _ 0 1 2 3))
  refine ⟨f, ⟨(realize_mapsTo E ![f, H, D] 0 1 2).mpr ⟨on, ?_⟩,
    (spec e d).mpr ⟨grpH.1, cocycle.unit e grp.1⟩, ?_⟩, spec⟩
  · intro x y _ h
    exact (pair_mem E sq cocycle.maps ((spec x y).mp h).2).2.2
  · intro x y z a b c xy xa yb zc
    obtain ⟨hx, ca⟩ := (spec x a).mp xa
    obtain ⟨hy, cb⟩ := (spec y b).mp yb
    have xb := subgroup_value E model grp sub cocycle hx (sub.1 y hy) cb
    exact cocycle.mul e x y x z a b c grp.1 (grp.2.2.2.2.1 x (sub.1 x hx)).1
      (sub.2 _ _ _ xy) ca xb ((spec z c).mp zc).2

/-- Every assignment on the Schreier indices extends to an internal
homomorphism from the subgroup. The only transversal hypothesis used here is
the data already built in the model. -/
theorem exists_extension (model : Models E ZF) (grp : GroupTable E G gs m e)
    (grpH : GroupTable E H hs n e) (sub : Subgroup E G m H n)
    (free : FreeOn E B G m e genMap) (data : SchreierData E G m e H B genMap reps s L u)
    (target : GroupTable E D ds t d) (inputMap : Realize E ![input, L, D] (mapsTo 0 1 2)) :
    ∃ f, GroupHomomorphism E H D n t e d f ∧ ExtendsGeneratorMap E u input f := by
  obtain ⟨lab, c, cocycle, law⟩ := exists_invariant_labels E model grp grpH sub free data target inputMap
  have trivial := trivial_on_reps E model grp data target cocycle law
  obtain ⟨f, hom, spec⟩ := exists_restriction E model grp grpH sub cocycle
  refine ⟨f, hom, ?_⟩
  intro p h z ph pz
  obtain ⟨hp, hh, r, a, g, y, v, pa, ag, ry, yv, hvy⟩ := (data.gen p h).mp ph
  have hr : E r reps := by
    obtain ⟨r', a', _, _, pa', hr', _⟩ := (data.mem p).mp hp
    exact (orderedPair_injective E pa' pa).1 ▸ hr'
  have hv := ran E data.maps yv
  have rG := data.incl r hr
  have vG := data.incl v hv
  have hG := sub.1 h hh
  have edge := (law r a p z hr (dom E data.basisMaps ag) pa).mpr (.inl ⟨hp, pz⟩)
  have rg := cocycle.letter r a g z rG ag edge
  have sq := InternalGroupBridge.cart E grp
  obtain ⟨w, yw⟩ := pair_val E model sq cocycle.maps grp.1 (dom E data.maps yv)
  have left := cocycle.mul e r g r y d z w grp.1 (grp.2.2.2.2.1 r rG).1 ry (trivial r hr) rg yw
  have wz := prod_eq E model target left (target.2.2.2.2.1 z (ran E inputMap pz)).1
  subst w
  have hvd := subgroup_value E model grp sub cocycle hh vG (trivial v hv)
  obtain ⟨j, hj⟩ := pair_val E model sq cocycle.maps grp.1 hG
  have right := cocycle.mul e h v h y j d z grp.1 (grp.2.2.2.2.1 h hG).1 hvy hj hvd yw
  have zj := prod_eq E model target right (target.2.2.2.2.1 j (prod_mem E target right).1).2
  exact (spec h z).mpr ⟨hh, zj.symm ▸ hj⟩

end OAI.PartitionConsistency.InternalNSWreathExtension
