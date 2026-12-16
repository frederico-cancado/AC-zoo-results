module

public import ACZoo.Part05
public import ACZoo.Part24
public import ACZoo.Part25

@[expose] public section

/- InternalNSTreeBasis · Frederico Cançado, CC BY 4.0. -/
section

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

end

/- InternalNSWreath · Frederico Cançado, CC BY 4.0. -/
section

/-!
# The unrestricted wreath product in an arbitrary model of ZF

Use the model's set of function graphs from `G` to `D`. Right translation
of the argument gives the multiplication
`(f, a) (g, b) = (x ↦ f(x) g(x a), a b)`. Both the table and the projection
are graphs in the model, including when the model is externally ill-founded.
-/

namespace OAI.PartitionConsistency.InternalNSWreath

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalGroupTable InternalEvaluationHomomorphism InternalWordInduction
open InternalPointwiseOperations InternalPointwiseInverses InternalGroupHomComposition

variable {M : Type*} (E : M → M → Prop)

/-- The internal wreath product with its projection onto the acting group. -/
structure Wreath (G m e D n d W Ws op unit proj : M) : Prop where
  group : GroupTable E W Ws op unit
  mem : ∀ u, E u W ↔ ∃ f a, OrderedPairSpec E u f a ∧
    Realize E ![f, G, D] (mapsTo 0 1 2) ∧ E a G
  hom : GroupHomomorphism E W G op m unit e proj
  projection : ∀ u f a, E u W → OrderedPairSpec E u f a → EdgeSpec E proj u a
  identity : ∃ f, OrderedPairSpec E unit f e ∧ ∀ x, E x G → EdgeSpec E f x d
  mul : ∀ u v r f a g b h c, StepValue E op u v r →
    OrderedPairSpec E u f a → OrderedPairSpec E v g b → OrderedPairSpec E r h c →
    StepValue E m a b c ∧ ∀ x xa p q t, E x G → StepValue E m x a xa →
      EdgeSpec E f x p → EdgeSpec E g xa q → EdgeSpec E h x t → StepValue E n p q t

abbrev Map (G D f : M) := Realize E ![f, G, D] (mapsTo 0 1 2)

private theorem value {G D f x : M} (hf : Map E G D f) (hx : E x G) :
    ∃ y, E y D ∧ EdgeSpec E f x y := by
  have maps := (realize_mapsTo E ![f, G, D] 0 1 2).mp hf
  obtain ⟨y, hy, _⟩ := ((realize_functionOn E ![f, G] 0 1).mp maps.1).2 x hx
  exact ⟨y, maps.2 _ _ hx hy, hy⟩

private theorem val_eq {G D f x a b : M} (hf : Map E G D f)
    (ha : EdgeSpec E f x a) (hb : EdgeSpec E f x b) : a = b := by
  have on := ((realize_mapsTo E ![f, G, D] 0 1 2).mp hf).1
  obtain ⟨_, _, uniq⟩ := ((realize_functionOn E ![f, G] 0 1).mp on).2 x (edge_mem_domain E on ha)
  exact (uniq _ ha).trans (uniq _ hb).symm

private theorem ext (model : Models E ZF) {G D f g : M} (hf : Map E G D f) (hg : Map E G D g)
    (same : ∀ x a b, E x G → EdgeSpec E f x a → EdgeSpec E g x b → a = b) : f = g := by
  have fOn := ((realize_mapsTo E ![f, G, D] 0 1 2).mp hf).1
  have gOn := ((realize_mapsTo E ![g, G, D] 0 1 2).mp hg).1
  apply graph_eq_of_edges E model fOn gOn
  intro x a
  constructor
  · intro fa
    have hx := edge_mem_domain E fOn fa
    obtain ⟨b, _, gb⟩ := value E hg hx
    exact (same _ _ _ hx fa gb).symm ▸ gb
  · intro ga
    have hx := edge_mem_domain E gOn ga
    obtain ⟨b, _, fb⟩ := value E hf hx
    exact same _ _ _ hx fb ga ▸ fb

private theorem step (model : Models E ZF) {G S m e a b : M}
    (grp : GroupTable E G S m e) (ha : E a G) (hb : E b G) :
    ∃ c, E c G ∧ StepValue E m a b c :=
  (existsUnique_stepValue E model (InternalGroupBridge.cart E grp) grp.2.2.1 ha hb).exists

private theorem step_eq (model : Models E ZF) {G S m e a b p q : M}
    (grp : GroupTable E G S m e) (hp : StepValue E m a b p) (hq : StepValue E m a b q) :
    p = q := by
  obtain ⟨u, uab, up⟩ := hp
  obtain ⟨v, vab, vq⟩ := hq
  have eq := orderedPair_unique E model vab uab
  subst v
  exact val_eq E (G := S) (D := G) (f := m) grp.2.2.1 up vq

private theorem exists_shift (model : Models E ZF) {G S m e D f a : M}
    (grp : GroupTable E G S m e) (ha : E a G) (hf : Map E G D f) :
    ∃ g, Map E G D g ∧ ∀ x xa y, E x G → StepValue E m x a xa →
      (EdgeSpec E g x y ↔ EdgeSpec E f xa y) := by
  let φ : Formula 4 := stepValue 0 2 1 3
  have total (x : M) (hx : E x G) : ∃! y, Realize E (Fin.snoc (Fin.snoc ![m, a] x) y) φ := by
    obtain ⟨y, _, hy⟩ := step E model grp hx ha
    refine ⟨y, (realize_stepValue E _ 0 2 1 3).mpr hy, ?_⟩
    intro z hz
    exact step_eq E model grp ((realize_stepValue E _ 0 2 1 3).mp hz) hy
  obtain ⟨shift, on, edges⟩ := exists_functionGraph E model φ ![m, a] G total
  have spec (x y : M) : EdgeSpec E shift x y ↔ E x G ∧ StepValue E m x a y :=
    (realize_edge E ![shift, x, y] 0 1 2).symm.trans ((edges x y).trans
      (and_congr_right fun _ => realize_stepValue E _ 0 2 1 3))
  have maps : Realize E ![shift, G, G] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![shift, G, G] 0 1 2).mpr ⟨on, ?_⟩
    intro x y hx hy
    obtain ⟨z, hz, xaz⟩ := step E model grp hx ha
    exact step_eq E model grp xaz ((spec x y).mp hy).2 ▸ hz
  obtain ⟨g, hg, eg⟩ := exists_composition E model maps hf
  refine ⟨g, hg, ?_⟩
  intro x xa y hx hxa
  rw [eg]
  constructor
  · rintro ⟨_, z, hz, fz⟩
    exact step_eq E model grp ((spec x z).mp hz).2 hxa ▸ fz
  · intro fy
    exact ⟨hx, xa, (spec x xa).mpr ⟨hx, hxa⟩, fy⟩


/-- The translated pointwise multiplication relation, used inside Replacement. -/
def Component (G D m n f a g h : M) : Prop :=
  Map E G D h ∧ ∀ x xa p q t, E x G → StepValue E m x a xa →
    EdgeSpec E f x p → EdgeSpec E g xa q → EdgeSpec E h x t → StepValue E n p q t

def component {k : ℕ} (G D m n f a g h : Fin k) : Formula k :=
  let law : Formula 13 := (Formula.mem 8 0).imp ((stepValue 2 8 5 9).imp
    ((edge 4 8 10).imp ((edge 6 9 11).imp ((edge 7 8 12).imp (stepValue 3 10 11 12)))))
  rename ![G, D, m, n, f, a, g, h]
    ((mapsTo 7 0 1).conj (.all (.all (.all (.all (.all law))))) : Formula 8)

private theorem realize_component {k : ℕ} (v : Fin k → M) (G D m n f a g h : Fin k) :
    Realize E v (component G D m n f a g h) ↔
      Component E (v G) (v D) (v m) (v n) (v f) (v a) (v g) (v h) := by
  simp only [component, Component, Map, Realize, realize_rename, realize_mapsTo, realize_edge,
    realize_stepValue]
  rfl

private theorem exists_component (model : Models E ZF) {G S m e D T n d f a g : M}
    (hG : GroupTable E G S m e) (hD : GroupTable E D T n d)
    (hf : Map E G D f) (ha : E a G) (hg : Map E G D g) :
    ∃! h, Component E G D m n f a g h := by
  obtain ⟨g', hg', e'⟩ := exists_shift E model hG ha hg
  obtain ⟨h, hm, he⟩ := exists_pointwiseFunction E model (InternalGroupBridge.cart E hD)
    hD.2.2.1 hf hg'
  have spec : Component E G D m n f a g h := by
    refine ⟨hm, ?_⟩
    intro x xa p q t hx hxa fp gq ht
    obtain ⟨_, p', q', fp', gq', s⟩ := (he x t).mp ht
    have hp := val_eq E hf fp' fp
    have hq := val_eq E hg' gq' ((e' _ _ _ hx hxa).mpr gq)
    exact hp ▸ hq ▸ s
  refine ⟨h, spec, ?_⟩
  intro k hk
  apply ext E model hk.1 spec.1
  intro x s t hx ks ht
  obtain ⟨xa, hxa, xmul⟩ := step E model hG hx ha
  obtain ⟨p, _, fp⟩ := value E hf hx
  obtain ⟨q, _, gq⟩ := value E hg hxa
  exact step_eq E model hD (hk.2 x xa p q s hx xmul fp gq ks) (spec.2 x xa p q t hx xmul fp gq ht)

def Product (G D m n u v r : M) : Prop :=
  ∃ f a g b h c, OrderedPairSpec E u f a ∧ OrderedPairSpec E v g b ∧
    OrderedPairSpec E r h c ∧ StepValue E m a b c ∧ Component E G D m n f a g h

def productFormula : Formula 6 :=
  let body : Formula 14 := (orderedPair 4 6 7).conj ((orderedPair 6 8 9).conj
    ((orderedPair 7 10 11).conj ((orderedPair 5 12 13).conj
      ((stepValue 2 9 11 13).conj (component 0 1 2 3 8 9 10 12)))))
  .ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex body)))))))

private theorem realize_productFormula (G D m n pair r : M) :
    Realize E (Fin.snoc (Fin.snoc ![G, D, m, n] pair) r) productFormula ↔
      ∃ u v, OrderedPairSpec E pair u v ∧ Product E G D m n u v r := by
  simp only [productFormula, Product, Realize, realize_orderedPair, realize_stepValue, realize_component]
  simp only [← exists_and_left]
  rfl

private theorem product_components {G D m n u v r f a g b h c : M}
    (mul : Product E G D m n u v r)
    (hu : OrderedPairSpec E u f a) (hv : OrderedPairSpec E v g b) (hr : OrderedPairSpec E r h c) :
    StepValue E m a b c ∧ Component E G D m n f a g h := by
  obtain ⟨f', a', g', b', h', c', hu', hv', hr', rest⟩ := mul
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hu' hu
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hv' hv
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hr' hr
  exact rest

def Members (G D W : M) : Prop :=
  ∀ u, E u W ↔ ∃ f a, OrderedPairSpec E u f a ∧ Map E G D f ∧ E a G

private theorem exists_product (model : Models E ZF) {G S m e D T n d W u v : M}
    (hG : GroupTable E G S m e) (hD : GroupTable E D T n d)
    (mem : Members E G D W) (hu : E u W) (hv : E v W) :
    ∃ r, E r W ∧ Product E G D m n u v r ∧ ∀ s, Product E G D m n u v s → s = r := by
  obtain ⟨f, a, uf, hf, ha⟩ := (mem u).mp hu
  obtain ⟨g, b, vg, hg, hb⟩ := (mem v).mp hv
  obtain ⟨h, hh, uniq⟩ := exists_component E model hG hD hf ha hg
  obtain ⟨c, hc, mul⟩ := step E model hG ha hb
  obtain ⟨r, rh⟩ := orderedPair_exists E model h c
  refine ⟨r, (mem r).mpr ⟨h, c, rh, hh.1, hc⟩, ⟨f, a, g, b, h, c, uf, vg, rh, mul, hh⟩, ?_⟩
  intro s hs
  obtain ⟨_, _, _, _, k, z, _, _, sk, _⟩ := id hs
  obtain ⟨mul', hk⟩ := product_components E hs uf vg sk
  have hEq := uniq k hk
  have cEq := step_eq E model hG mul' mul
  subst k z
  exact orderedPair_unique E model sk rh

private theorem exists_operation (model : Models E ZF) {G S m e D T n d W : M}
    (hG : GroupTable E G S m e) (hD : GroupTable E D T n d) (mem : Members E G D W) :
    ∃ Ws op, Realize E ![Ws, W] (cartesian 0 1 1) ∧ Map E Ws W op ∧
      ∀ u v r, StepValue E op u v r ↔ E u W ∧ E v W ∧ Product E G D m n u v r := by
  obtain ⟨Ws, cart⟩ := InternalSetOperations.exists_cartesian E model W W
  have square := (realize_cartesian E ![Ws, W, W] 0 1 2).mp cart
  have total (pair : M) (hp : E pair Ws) :
      ∃! r, Realize E (Fin.snoc (Fin.snoc ![G, D, m, n] pair) r) productFormula := by
    obtain ⟨u, v, hu, hv, uv⟩ := (square pair).mp hp
    obtain ⟨r, _, hr, uniq⟩ := exists_product E model hG hD mem hu hv
    refine ⟨r, (realize_productFormula E _ _ _ _ _ _).mpr ⟨u, v, uv, hr⟩, ?_⟩
    intro s hs
    obtain ⟨u', v', uv', hs'⟩ := (realize_productFormula E _ _ _ _ _ _).mp hs
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E uv' uv
    exact uniq s hs'
  obtain ⟨op, on, edges⟩ := exists_functionGraph E model productFormula ![G, D, m, n] Ws total
  have spec (pair r : M) : EdgeSpec E op pair r ↔
      E pair Ws ∧ ∃ u v, OrderedPairSpec E pair u v ∧ Product E G D m n u v r :=
    (realize_edge E ![op, pair, r] 0 1 2).symm.trans ((edges pair r).trans
      (and_congr_right fun _ => realize_productFormula E _ _ _ _ _ _))
  have inputs {pair u v : M} (hp : E pair Ws) (uv : OrderedPairSpec E pair u v) : E u W ∧ E v W := by
    obtain ⟨u', v', hu, hv, uv'⟩ := (square pair).mp hp
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E uv' uv
    exact ⟨hu, hv⟩
  refine ⟨Ws, op, (realize_cartesian E ![Ws, W] 0 1 1).mpr square,
    (realize_mapsTo E ![op, Ws, W] 0 1 2).mpr ⟨on, ?_⟩, ?_⟩
  · intro pair r hp hr
    obtain ⟨_, u, v, uv, mul⟩ := (spec pair r).mp hr
    obtain ⟨hu, hv⟩ := inputs hp uv
    obtain ⟨s, hs, _, uniq⟩ := exists_product E model hG hD mem hu hv
    exact (uniq r mul).symm ▸ hs
  · intro u v r
    constructor
    · rintro ⟨pair, uv, edge⟩
      obtain ⟨hp, u', v', uv', mul⟩ := (spec pair r).mp edge
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E uv' uv
      exact ⟨(inputs hp uv).1, (inputs hp uv).2, mul⟩
    · rintro ⟨hu, hv, mul⟩
      obtain ⟨pair, uv⟩ := orderedPair_exists E model u v
      exact ⟨pair, uv, (spec pair r).mpr ⟨(square pair).mpr ⟨u, v, hu, hv, uv⟩, u, v, uv, mul⟩⟩


private theorem assoc_step (model : Models E ZF) {G S m e a b c ab bc r : M}
    (grp : GroupTable E G S m e)
    (ha : E a G) (hb : E b G) (hc : E c G)
    (hab : StepValue E m a b ab) (hbc : StepValue E m b c bc)
    (hr : StepValue E m ab c r) : StepValue E m a bc r := by
  obtain ⟨z, hz, hz'⟩ := step E model grp hb hc
  have same := step_eq E model grp hz' hbc
  subst z
  obtain ⟨s, _, hs⟩ := step E model grp ha hz
  exact (grp.2.2.2.1 a b c ab bc r s ha hb hc hab hbc hr hs).symm ▸ hs

private theorem product_assoc (model : Models E ZF) {G S m e D T n d W u v w uv vw l r : M}
    (hG : GroupTable E G S m e) (hD : GroupTable E D T n d) (mem : Members E G D W)
    (hu : E u W) (hv : E v W) (hw : E w W)
    (p : Product E G D m n u v uv) (q : Product E G D m n v w vw)
    (left : Product E G D m n uv w l) (right : Product E G D m n u vw r) : l = r := by
  obtain ⟨f, a, uo, hf, ha⟩ := (mem u).mp hu
  obtain ⟨g, b, vo, hg, hb⟩ := (mem v).mp hv
  obtain ⟨h, c, wo, hh, hc⟩ := (mem w).mp hw
  obtain ⟨_, _, _, _, fg, ab, _, _, po, _⟩ := id p
  obtain ⟨_, _, _, _, gh, bc, _, _, qo, _⟩ := id q
  obtain ⟨_, _, _, _, fl, al, _, _, lo, _⟩ := id left
  obtain ⟨_, _, _, _, fr, ar, _, _, ro, _⟩ := id right
  obtain ⟨mab, fgm, fgval⟩ := product_components E p uo vo po
  obtain ⟨mbc, ghm, ghval⟩ := product_components E q vo wo qo
  obtain ⟨ml, flm, lval⟩ := product_components E left po wo lo
  obtain ⟨mr, frm, rval⟩ := product_components E right uo qo ro
  have second := hG.2.2.2.1 a b c ab bc al ar ha hb hc mab mbc ml mr
  have first : fl = fr := by
    apply ext E model flm frm
    intro x s t hx fls frt
    obtain ⟨xa, hxa, mxa⟩ := step E model hG hx ha
    obtain ⟨xab, hxab, mxab⟩ := step E model hG hxa hb
    have mxab' := assoc_step E model hG hx ha hb mxa mab mxab
    obtain ⟨i, hi, fi⟩ := value E hf hx
    obtain ⟨j, hj, gj⟩ := value E hg hxa
    obtain ⟨k, hk, hk'⟩ := value E hh hxab
    obtain ⟨ij, _, edgeIJ⟩ := value E fgm hx
    obtain ⟨jk, _, edgeJK⟩ := value E ghm hxa
    exact hD.2.2.2.1 i j k ij jk s t hi hj hk
      (fgval x xa i j ij hx mxa fi gj edgeIJ)
      (ghval xa xab j k jk hxa mxab gj hk' edgeJK)
      (lval x xab ij k s hx mxab' edgeIJ hk' fls)
      (rval x xa i jk t hx mxa fi edgeJK frt)
  subst fl al
  exact orderedPair_unique E model lo ro

private theorem product_unit (model : Models E ZF) {G S m e D T n d W unit z u : M}
    (hG : GroupTable E G S m e) (hD : GroupTable E D T n d) (mem : Members E G D W)
    (uz : OrderedPairSpec E unit z e) (hz : ∀ x y, EdgeSpec E z x y ↔ E x G ∧ y = d)
    (hu : E u W) : Product E G D m n unit u u ∧ Product E G D m n u unit u := by
  obtain ⟨f, a, uo, hf, ha⟩ := (mem u).mp hu
  have fm := (realize_mapsTo E ![f, G, D] 0 1 2).mp hf
  constructor
  · refine ⟨z, e, f, a, f, a, uz, uo, uo, (hG.2.2.2.2.1 a ha).1, hf, ?_⟩
    intro x xe p q t hx hxe zp fq ft
    have xeEq := step_eq E model hG hxe (hG.2.2.2.2.1 x hx).2
    have pEq := ((hz _ _).mp zp).2
    subst xe p
    have qEq := val_eq E hf fq ft
    subst q
    exact (hD.2.2.2.2.1 t (fm.2 x t hx ft)).1
  · refine ⟨f, a, z, e, f, a, uo, uz, uo, (hG.2.2.2.2.1 a ha).2, hf, ?_⟩
    intro x xa p q t hx _ fp zq ft
    have pEq := val_eq E hf fp ft
    have qEq := ((hz _ _).mp zq).2
    subst p q
    exact (hD.2.2.2.2.1 t (fm.2 x t hx ft)).2

private theorem product_inverse (model : Models E ZF) {G S m e D T n d W unit z u : M}
    (hG : GroupTable E G S m e) (hD : GroupTable E D T n d) (mem : Members E G D W)
    (uz : OrderedPairSpec E unit z e) (zm : Map E G D z)
    (hz : ∀ x y, EdgeSpec E z x y ↔ E x G ∧ y = d)
    (hu : E u W) : ∃ v, E v W ∧ Product E G D m n u v unit ∧ Product E G D m n v u unit := by
  obtain ⟨f, a, uo, hf, ha⟩ := (mem u).mp hu
  obtain ⟨b, hb, mab, mba⟩ := hG.2.2.2.2.2 a ha
  obtain ⟨inv, invm, isInv⟩ := exists_productInverse E model hD hf
  obtain ⟨g, hg, shift⟩ := exists_shift E model hG hb invm
  obtain ⟨v, vo⟩ := orderedPair_exists E model g b
  refine ⟨v, (mem v).mpr ⟨g, b, vo, hg, hb⟩,
    ⟨f, a, g, b, z, e, uo, vo, uz, mab, zm, ?_⟩,
    ⟨g, b, f, a, z, e, vo, uo, uz, mba, zm, ?_⟩⟩
  · intro x xa p q t hx mxa fp gq zt
    have tEq := ((hz x t).mp zt).2
    subst t
    obtain ⟨y, hy, my⟩ := step E model hG hx ha
    have yEq := step_eq E model hG my mxa
    subst y
    obtain ⟨s, _, ms⟩ := step E model hG hy hb
    have sEq := hG.2.2.2.1 x a b xa e s x hx ha hb mxa mab ms (hG.2.2.2.2.1 x hx).2
    subst s
    obtain ⟨_, _, p', fp', invEq, _⟩ := (isInv x q).mp ((shift xa x q hy ms).mp gq)
    exact val_eq E hf fp' fp ▸ invEq
  · intro x xb p q t hx mxb gp fq zt
    have tEq := ((hz x t).mp zt).2
    subst t
    obtain ⟨_, _, q', fq', _, invEq⟩ := (isInv xb p).mp ((shift x xb p hx mxb).mp gp)
    exact val_eq E hf fq' fq ▸ invEq


private theorem exists_projection (model : Models E ZF) {G D W : M} (mem : Members E G D W) :
    ∃ proj, Map E W G proj ∧
      ∀ u a, EdgeSpec E proj u a ↔ E u W ∧ ∃ f, OrderedPairSpec E u f a := by
  let φ : Formula 2 := .ex (orderedPair 0 2 1)
  let params : Fin 0 → M := Fin.elim0
  have meaning (u a : M) : Realize E (Fin.snoc (Fin.snoc params u) a) φ ↔
      ∃ f, OrderedPairSpec E u f a := by
    simp only [φ, Realize, realize_orderedPair]
    rfl
  have total (u : M) (hu : E u W) : ∃! a, Realize E (Fin.snoc (Fin.snoc params u) a) φ := by
    obtain ⟨f, a, uo, _⟩ := (mem u).mp hu
    refine ⟨a, (meaning u a).mpr ⟨f, uo⟩, ?_⟩
    intro b hb
    obtain ⟨g, uo'⟩ := (meaning u b).mp hb
    exact (orderedPair_injective E uo' uo).2
  obtain ⟨proj, on, edges⟩ := exists_functionGraph E model φ params W total
  have spec (u a : M) : EdgeSpec E proj u a ↔ E u W ∧ ∃ f, OrderedPairSpec E u f a :=
    (realize_edge E ![proj, u, a] 0 1 2).symm.trans ((edges u a).trans
      (and_congr_right fun _ => meaning u a))
  refine ⟨proj, (realize_mapsTo E ![proj, W, G] 0 1 2).mpr ⟨on, ?_⟩, spec⟩
  intro u a hu edge
  obtain ⟨_, f, uf⟩ := (spec u a).mp edge
  obtain ⟨g, b, ug, _, hb⟩ := (mem u).mp hu
  exact (orderedPair_injective E ug uf).2 ▸ hb

/-- Construct the full internal function wreath product and its canonical
projection. Neither group needs a well-order or a choice function. -/
theorem exists_wreath (model : Models E ZF) {G Gs m e D Ds n d : M}
    (hG : GroupTable E G Gs m e) (hD : GroupTable E D Ds n d) :
    ∃ W Ws op unit proj, Wreath E G m e D n d W Ws op unit proj := by
  obtain ⟨F, functions⟩ := InternalFunctionSpaces.exists_functionSpace E model G D
  obtain ⟨W, carrier⟩ := InternalSetOperations.exists_cartesian E model F G
  have pairs := (realize_cartesian E ![W, F, G] 0 1 2).mp carrier
  have mem : Members E G D W := by
    intro u
    refine (pairs u).trans ?_
    constructor
    · rintro ⟨f, a, hf, ha, uo⟩
      exact ⟨f, a, uo, (functions f).mp hf, ha⟩
    · rintro ⟨f, a, uo, hf, ha⟩
      exact ⟨f, a, (functions f).mpr hf, ha, uo⟩
  obtain ⟨Ws, op, cart, opm, mul⟩ := exists_operation E model hG hD mem
  obtain ⟨z, zhom, hz⟩ := exists_constantGroupHom E model hG hD
  obtain ⟨unit, uz⟩ := orderedPair_exists E model z e
  have hunit := (mem unit).mpr ⟨z, e, uz, zhom.1, hG.1⟩
  have grp : GroupTable E W Ws op unit := by
    refine ⟨hunit, cart, opm, ?_, ?_, ?_⟩
    · intro u v w uv vw l r hu hv hw p q left right
      exact product_assoc E model hG hD mem hu hv hw
        ((mul _ _ _).mp p).2.2 ((mul _ _ _).mp q).2.2
        ((mul _ _ _).mp left).2.2 ((mul _ _ _).mp right).2.2
    · intro u hu
      obtain ⟨left, right⟩ := product_unit E model hG hD mem uz hz hu
      exact ⟨(mul _ _ _).mpr ⟨hunit, hu, left⟩, (mul _ _ _).mpr ⟨hu, hunit, right⟩⟩
    · intro u hu
      obtain ⟨v, hv, right, left⟩ := product_inverse E model hG hD mem uz zhom.1 hz hu
      exact ⟨v, hv, (mul _ _ _).mpr ⟨hu, hv, right⟩, (mul _ _ _).mpr ⟨hv, hu, left⟩⟩
  obtain ⟨proj, pm, pe⟩ := exists_projection E model mem
  have hom : GroupHomomorphism E W G op m unit e proj := by
    refine ⟨pm, (pe unit e).mpr ⟨hunit, z, uz⟩, ?_⟩
    intro u v r a b c huv pu pv pr
    obtain ⟨_, f, uo⟩ := (pe u a).mp pu
    obtain ⟨_, g, vo⟩ := (pe v b).mp pv
    obtain ⟨_, h, ro⟩ := (pe r c).mp pr
    exact (product_components E ((mul _ _ _).mp huv).2.2 uo vo ro).1
  refine ⟨W, Ws, op, unit, proj, grp, mem, hom, ?_, ⟨z, uz, ?_⟩, ?_⟩
  · intro u f a hu uo
    exact (pe u a).mpr ⟨hu, f, uo⟩
  · intro x hx
    exact (hz x d).mpr ⟨hx, rfl⟩
  · intro u v r f a g b h c huv uo vo ro
    obtain ⟨abc, _, coordinates⟩ := product_components E ((mul _ _ _).mp huv).2.2 uo vo ro
    exact ⟨abc, coordinates⟩

end OAI.PartitionConsistency.InternalNSWreath

end

/- InternalNSWreathCocycle · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal extension of generator labels to a cocycle

The free group's universal property lifts a labeling of the positive
generator edges to a homomorphism into the function wreath product.
The second component is the identity by uniqueness. Its first components
give one internal cocycle. For each fixed related pair of starting points,
the set on which the two evaluations agree is internal and is invariant in
both directions along each generator edge.
-/

namespace OAI.PartitionConsistency.InternalNSWreathCocycle

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalGroupTable InternalEvaluationHomomorphism InternalFreeUniversalProperty
open InternalNSWreath InternalNSPrinciples InternalNSGeneration InternalGroupHomComposition
open InternalPointwiseOperations InternalFreeRankOneCentral

variable {M : Type*} (E : M → M → Prop)

/-- The cocycle is a single graph on the internal Cartesian square of the acting group. -/
structure Cocycle (G gs m e gen D n d L C : M) (rel : M → M → Prop) : Prop where
  maps : Realize E ![C, gs, D] (mapsTo 0 1 2)
  unit : ∀ x, E x G → StepValue E C x e d
  letter : ∀ x a b y, E x G → EdgeSpec E gen a b → StepValue E L x a y → StepValue E C x b y
  mul : ∀ x g h xg gh p q t, E x G → StepValue E m x g xg → StepValue E m g h gh →
    StepValue E C x g p → StepValue E C xg h q → StepValue E C x gh t → StepValue E n p q t
  invariant : ∀ x y g p q, E x G → E y G → rel x y →
    StepValue E C x g p → StepValue E C y g q → p = q

theorem pair_val (model : Models E ZF) {A B P D L x a : M}
    (cart : Realize E ![P, A, B] (cartesian 0 1 2))
    (maps : Realize E ![L, P, D] (mapsTo 0 1 2)) (hx : E x A) (ha : E a B) :
    ∃ y, StepValue E L x a y := by
  obtain ⟨p, hp⟩ := orderedPair_exists E model x a
  have pin := ((realize_cartesian E ![P, A, B] 0 1 2).mp cart p).mpr ⟨x, a, hx, ha, hp⟩
  obtain ⟨y, hy⟩ := val E maps pin
  exact ⟨y, p, hp, hy⟩

theorem pair_single (model : Models E ZF) {P D L x a y z : M}
    (maps : Realize E ![L, P, D] (mapsTo 0 1 2))
    (hy : StepValue E L x a y) (hz : StepValue E L x a z) : y = z := by
  obtain ⟨p, hp, ep⟩ := hy
  obtain ⟨q, hq, eq⟩ := hz
  obtain rfl := orderedPair_unique E model hp hq
  exact single E maps ep eq

theorem pair_mem {A B P D L x a y : M}
    (cart : Realize E ![P, A, B] (cartesian 0 1 2))
    (maps : Realize E ![L, P, D] (mapsTo 0 1 2)) (h : StepValue E L x a y) :
    E x A ∧ E a B ∧ E y D := by
  obtain ⟨p, hp, edge⟩ := h
  obtain ⟨u, v, hu, hv, puv⟩ := ((realize_cartesian E ![P, A, B] 0 1 2).mp cart p).mp (dom E maps edge)
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hp puv
  exact ⟨hu, hv, ran E maps edge⟩

def Column (G D L a f : M) : Prop :=
  Realize E ![f, G, D] (mapsTo 0 1 2) ∧ ∀ x y, EdgeSpec E f x y → StepValue E L x a y

def column {k : ℕ} (G D L a f : Fin k) : Formula k :=
  rename ![G, D, L, a, f] ((mapsTo 4 0 1).conj
    (.all (.all ((edge 4 5 6).imp (stepValue 2 5 3 6)))) : Formula 5)

private theorem realize_column {k : ℕ} (v : Fin k → M) (G D L a f : Fin k) :
    Realize E v (column G D L a f) ↔ Column E (v G) (v D) (v L) (v a) (v f) := by
  simp only [column, Column, Realize, realize_rename, realize_mapsTo, realize_edge, realize_stepValue]
  rfl

private theorem exists_column (model : Models E ZF) {G B P D L a : M}
    (cart : Realize E ![P, G, B] (cartesian 0 1 2))
    (maps : Realize E ![L, P, D] (mapsTo 0 1 2)) (ha : E a B) :
    ∃! f, Column E G D L a f := by
  let φ : Formula 4 := stepValue 0 2 1 3
  have total (x : M) (hx : E x G) : ∃! y, Realize E (Fin.snoc (Fin.snoc ![L, a] x) y) φ := by
    obtain ⟨y, hy⟩ := pair_val E model cart maps hx ha
    refine ⟨y, (realize_stepValue E _ 0 2 1 3).mpr hy, ?_⟩
    intro z hz
    exact pair_single E model maps ((realize_stepValue E _ 0 2 1 3).mp hz) hy
  obtain ⟨f, on, edges⟩ := exists_functionGraph E model φ ![L, a] G total
  have spec (x y : M) : EdgeSpec E f x y ↔ E x G ∧ StepValue E L x a y :=
    (realize_edge E ![f, x, y] 0 1 2).symm.trans ((edges x y).trans
      (and_congr_right fun _ => realize_stepValue E _ 0 2 1 3))
  refine ⟨f, ⟨(realize_mapsTo E ![f, G, D] 0 1 2).mpr ⟨on, ?_⟩,
    fun x y h => ((spec x y).mp h).2⟩, ?_⟩
  · intro x y _ h
    exact (pair_mem E cart maps ((spec x y).mp h).2).2.2
  · intro g hg
    apply graph_eq_of_edges E model ((realize_mapsTo E ![g, G, D] 0 1 2).mp hg.1).1 on
    intro x y
    constructor
    · intro h
      exact (spec x y).mpr ⟨dom E hg.1 h, hg.2 x y h⟩
    · intro h
      obtain ⟨hx, hy⟩ := (spec x y).mp h
      obtain ⟨z, gz⟩ := val E hg.1 hx
      exact pair_single E model maps (hg.2 x z gz) hy ▸ gz

def assignmentFormula : Formula 6 :=
  .ex (.ex ((orderedPair 5 6 7).conj ((edge 3 4 7).conj (column 0 1 2 4 6))))

private theorem realize_assignment (G D L gen a u : M) :
    Realize E (Fin.snoc (Fin.snoc ![G, D, L, gen] a) u) assignmentFormula ↔
      ∃ f b, OrderedPairSpec E u f b ∧ EdgeSpec E gen a b ∧ Column E G D L a f := by
  simp only [assignmentFormula, Realize, realize_orderedPair, realize_edge, realize_column]
  rfl

private theorem exists_assignment (model : Models E ZF)
    {G B P D L gen m e n d W Ws op unit proj : M}
    (free : FreeOn E B G m e gen) (wr : Wreath E G m e D n d W Ws op unit proj)
    (cart : Realize E ![P, G, B] (cartesian 0 1 2))
    (maps : Realize E ![L, P, D] (mapsTo 0 1 2)) :
    ∃ input, Realize E ![input, B, W] (mapsTo 0 1 2) ∧
      ∀ a u, EdgeSpec E input a u → ∃ f b,
        OrderedPairSpec E u f b ∧ EdgeSpec E gen a b ∧ Column E G D L a f := by
  have total (a : M) (ha : E a B) :
      ∃! u, Realize E (Fin.snoc (Fin.snoc ![G, D, L, gen] a) u) assignmentFormula := by
    obtain ⟨f, hf, uniq⟩ := exists_column E model cart maps ha
    obtain ⟨b, hb⟩ := val E (free.maps E) ha
    obtain ⟨u, hu⟩ := orderedPair_exists E model f b
    refine ⟨u, (realize_assignment E _ _ _ _ _ _).mpr ⟨f, b, hu, hb, hf⟩, ?_⟩
    intro v hv
    obtain ⟨g, c, vc, hc, hg⟩ := (realize_assignment E _ _ _ _ _ _).mp hv
    have eqg := uniq g hg
    have eqc := single E (free.maps E) hc hb
    subst g c
    exact orderedPair_unique E model vc hu
  obtain ⟨input, on, edges⟩ := exists_functionGraph E model assignmentFormula ![G, D, L, gen] B total
  have spec (a u : M) (edge : EdgeSpec E input a u) : ∃ f b,
      OrderedPairSpec E u f b ∧ EdgeSpec E gen a b ∧ Column E G D L a f :=
    (realize_assignment E _ _ _ _ _ _).mp
      (((edges a u).mp ((realize_edge E ![input, a, u] 0 1 2).mpr edge)).2)
  refine ⟨input, (realize_mapsTo E ![input, B, W] 0 1 2).mpr ⟨on, ?_⟩, spec⟩
  intro a u _ edge
  obtain ⟨f, b, uo, hb, hf⟩ := spec a u edge
  exact (wr.mem u).mpr ⟨f, b, uo, hf.1, ran E (free.maps E) hb⟩


private theorem exists_lift (model : Models E ZF) {G gs B P D L gen m e n d W Ws op unit proj : M}
    (grp : GroupTable E G gs m e) (free : FreeOn E B G m e gen)
    (wr : Wreath E G m e D n d W Ws op unit proj)
    (cart : Realize E ![P, G, B] (cartesian 0 1 2))
    (maps : Realize E ![L, P, D] (mapsTo 0 1 2)) :
    ∃ lift, GroupHomomorphism E G W m op e unit lift ∧
      (∀ g u f a, EdgeSpec E lift g u → OrderedPairSpec E u f a → a = g) ∧
      ∀ x a b y, E x G → EdgeSpec E gen a b → StepValue E L x a y →
        ∃ u f, EdgeSpec E lift b u ∧ OrderedPairSpec E u f b ∧ EdgeSpec E f x y := by
  obtain ⟨input, inputMap, spec⟩ := exists_assignment E model free wr cart maps
  obtain ⟨lift, ⟨hom, ext⟩, _⟩ := free.2 W Ws op unit input wr.group inputMap
  obtain ⟨composite, compHom, comp⟩ := exists_composedGroupHom E model hom wr.hom
  obtain ⟨ident, idHom, idSpec⟩ := exists_identityHom E model grp
  have compExt : ExtendsGeneratorMap E gen gen composite := by
    intro a b c hb hc
    obtain ⟨u, hu⟩ := val E inputMap (dom E (free.maps E) hb)
    obtain ⟨f, b', uo, hb', _⟩ := spec a u hu
    obtain rfl := single E (free.maps E) hb' hc
    exact (comp b _).mpr ⟨ran E (free.maps E) hb, u, ext _ _ _ hb hu,
      wr.projection _ _ _ (ran E inputMap hu) uo⟩
  have idExt : ExtendsGeneratorMap E gen gen ident := by
    intro a b c hb hc
    exact (idSpec b c).mpr ⟨ran E (free.maps E) hb, single E (free.maps E) hc hb⟩
  have same := (free.2 G gs m e gen grp (free.maps E)).unique ⟨compHom, compExt⟩ ⟨idHom, idExt⟩
  subst composite
  refine ⟨lift, hom, ?_, ?_⟩
  · intro g u f a hu uo
    exact ((idSpec g a).mp ((comp g a).mpr ⟨dom E hom.1 hu, u, hu,
      wr.projection _ _ _ (ran E hom.1 hu) uo⟩)).2
  · intro x a b y hx hb hy
    obtain ⟨u, hu⟩ := val E inputMap (dom E (free.maps E) hb)
    obtain ⟨f, c, uo, hc, hf⟩ := spec a u hu
    have eq := single E (free.maps E) hc hb
    subst c
    obtain ⟨z, fz⟩ := val E hf.1 hx
    exact ⟨u, f, ext a b u hb hu, uo, pair_single E model maps (hf.2 x z fz) hy ▸ fz⟩

def coordinateFormula : Formula 3 :=
  .ex (.ex (.ex (.ex ((orderedPair 1 3 4).conj ((edge 0 4 5).conj
    ((orderedPair 5 6 4).conj (edge 6 3 2)))))))

private theorem realize_coordinate (lift pair p : M) :
    Realize E (Fin.snoc (Fin.snoc ![lift] pair) p) coordinateFormula ↔
      ∃ x g u f, OrderedPairSpec E pair x g ∧ EdgeSpec E lift g u ∧
        OrderedPairSpec E u f g ∧ EdgeSpec E f x p := by
  simp only [coordinateFormula, Realize, realize_orderedPair, realize_edge]
  rfl

private theorem exists_coordinates (model : Models E ZF)
    {G gs D genM e n d W Ws op unit proj lift : M}
    (grp : GroupTable E G gs genM e) (wr : Wreath E G genM e D n d W Ws op unit proj)
    (hom : GroupHomomorphism E G W genM op e unit lift)
    (second : ∀ g u f a, EdgeSpec E lift g u → OrderedPairSpec E u f a → a = g) :
    ∃ C, Realize E ![C, gs, D] (mapsTo 0 1 2) ∧
      ∀ x g u f p, E x G → EdgeSpec E lift g u → OrderedPairSpec E u f g →
        (StepValue E C x g p ↔ EdgeSpec E f x p) := by
  have coord {g u f : M} (hu : EdgeSpec E lift g u) (uo : OrderedPairSpec E u f g) :
      Realize E ![f, G, D] (mapsTo 0 1 2) := by
    obtain ⟨f', a, uo', hf, _⟩ := (wr.mem u).mp (ran E hom.1 hu)
    exact (orderedPair_injective E uo' uo).1 ▸ hf
  have square := (realize_cartesian E ![gs, G] 0 1 1).mp grp.2.1
  have total (pair : M) (hp : E pair gs) :
      ∃! p, Realize E (Fin.snoc (Fin.snoc ![lift] pair) p) coordinateFormula := by
    obtain ⟨x, g, hx, hg, xg⟩ := (square pair).mp hp
    obtain ⟨u, hu⟩ := val E hom.1 hg
    obtain ⟨f, a, uo, hf, _⟩ := (wr.mem u).mp (ran E hom.1 hu)
    have eq := second _ _ _ _ hu uo
    subst a
    obtain ⟨p, fp⟩ := val E hf hx
    refine ⟨p, (realize_coordinate E _ _ _).mpr ⟨x, g, u, f, xg, hu, uo, fp⟩, ?_⟩
    intro q hq
    obtain ⟨x', g', v, k, xg', hv, vo, kq⟩ := (realize_coordinate E _ _ _).mp hq
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E xg' xg
    obtain rfl := single E hom.1 hv hu
    obtain rfl := (orderedPair_injective E vo uo).1
    exact single E hf kq fp
  obtain ⟨C, on, edges⟩ := exists_functionGraph E model coordinateFormula ![lift] gs total
  have spec (pair p : M) : EdgeSpec E C pair p ↔ E pair gs ∧
      ∃ x g u f, OrderedPairSpec E pair x g ∧ EdgeSpec E lift g u ∧
        OrderedPairSpec E u f g ∧ EdgeSpec E f x p :=
    (realize_edge E ![C, pair, p] 0 1 2).symm.trans ((edges _ _).trans
      (and_congr_right fun _ => realize_coordinate E _ _ _))
  refine ⟨C, (realize_mapsTo E ![C, gs, D] 0 1 2).mpr ⟨on, ?_⟩, ?_⟩
  · intro pair p _ h
    obtain ⟨_, _, _, _, _, _, hu, uo, fp⟩ := (spec pair p).mp h
    exact ran E (coord hu uo) fp
  · intro x g u f p hx hu uo
    constructor
    · rintro ⟨pair, xg, edge⟩
      obtain ⟨_, x', g', v, k, xg', hv, vo, kp⟩ := (spec pair p).mp edge
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E xg' xg
      obtain rfl := single E hom.1 hv hu
      exact (orderedPair_injective E vo uo).1 ▸ kp
    · intro fp
      obtain ⟨pair, xg⟩ := orderedPair_exists E model x g
      exact ⟨pair, xg, (spec pair p).mpr ⟨(square pair).mpr ⟨x, g, hx, dom E hom.1 hu, xg⟩,
        x, g, u, f, xg, hu, uo, fp⟩⟩



private theorem invariant (model : Models E ZF)
    {G gs B P D ds L C gen m e n d : M}
    (grp : GroupTable E G gs m e) (free : FreeOn E B G m e gen)
    (target : GroupTable E D ds n d)
    (cart : Realize E ![P, G, B] (cartesian 0 1 2))
    (maps : Realize E ![L, P, D] (mapsTo 0 1 2))
    (rel : M → M → Prop)
    (compat : ∀ x y g xg yg, rel x y → StepValue E m x g xg → StepValue E m y g yg → rel xg yg)
    (labels : ∀ x y a p q, rel x y → StepValue E L x a p → StepValue E L y a q → p = q)
    (cm : Realize E ![C, gs, D] (mapsTo 0 1 2))
    (unit : ∀ x, E x G → StepValue E C x e d)
    (letter : ∀ x a b y, E x G → EdgeSpec E gen a b → StepValue E L x a y → StepValue E C x b y)
    (mul : ∀ x g h xg gh p q t, E x G → StepValue E m x g xg → StepValue E m g h gh →
      StepValue E C x g p → StepValue E C xg h q → StepValue E C x gh t → StepValue E n p q t)
    (x y g p q : M) (hx : E x G) (hy : E y G) (hxy : rel x y)
    (xp : StepValue E C x g p) (yq : StepValue E C y g q) : p = q := by
  let φ : Formula 4 := .ex ((stepValue 0 1 3 4).conj (stepValue 0 2 3 4))
  obtain ⟨J, raw⟩ := (realize_separation E φ).mp (model _ (IsZFAxiom.separation φ)) ![C, x, y] G
  have spec (a : M) : E a J ↔ E a G ∧ ∃ t, StepValue E C x a t ∧ StepValue E C y a t := by
    refine (raw a).trans ?_
    simp only [φ, Realize, realize_stepValue]
    rfl
  have agree {a r s : M} (ha : E a G) (xr : StepValue E C x a r) (ys : StepValue E C y a s) :
      E a J ↔ r = s := by
    constructor
    · intro hj
      obtain ⟨_, t, xt, yt⟩ := (spec a).mp hj
      exact (pair_single E model cm xr xt).trans (pair_single E model cm yt ys)
    · rintro rfl
      exact (spec a).mpr ⟨ha, r, xr, ys⟩
  have sq := InternalGroupBridge.cart E grp
  have all : ∀ a, E a G → E a J := by
    refine generated_right E model grp free J ((spec e).mpr ⟨grp.1, d, unit x hx, unit y hy⟩) ?_
    intro a b u v hb hu hv uv
    have ha := dom E (free.maps E) hb
    obtain ⟨xu, hxu, mx⟩ := prod_exists E model grp hx hu
    obtain ⟨yu, hyu, my⟩ := prod_exists E model grp hy hu
    obtain ⟨i, xi⟩ := pair_val E model sq cm hx hu
    obtain ⟨j, yj⟩ := pair_val E model sq cm hy hu
    obtain ⟨s, xs⟩ := pair_val E model sq cm hx hv
    obtain ⟨t, yt⟩ := pair_val E model sq cm hy hv
    obtain ⟨l, xl⟩ := pair_val E model cart maps hxu ha
    obtain ⟨r, yr⟩ := pair_val E model cart maps hyu ha
    have lr := labels _ _ _ _ _ (compat _ _ _ _ _ hxy mx my) xl yr
    subst r
    have il := mul x u b xu v i l s hx mx uv xi (letter xu a b l hxu hb xl) xs
    have jl := mul y u b yu v j l t hy my uv yj (letter yu a b l hyu hb yr) yt
    rw [agree hu xi yj, agree hv xs yt]
    constructor
    · rintro rfl
      exact prod_eq E model target il jl
    · rintro rfl
      exact cancel_right E model target il jl
  have hg := (pair_mem E sq cm xp).2.1
  exact (agree hg xp yq).mp (all g hg)

/-- Extend any compatible internal labeling of the generator edges to a cocycle.
The relation may be external. Only the two points being compared are parameters
of the internal separation instance in the proof of invariance. -/
theorem exists_cocycle (model : Models E ZF) {G gs B P D ds L gen m e n d : M}
    (grp : GroupTable E G gs m e) (free : FreeOn E B G m e gen)
    (target : GroupTable E D ds n d)
    (cart : Realize E ![P, G, B] (cartesian 0 1 2))
    (maps : Realize E ![L, P, D] (mapsTo 0 1 2))
    (rel : M → M → Prop)
    (compat : ∀ x y g xg yg, rel x y → StepValue E m x g xg → StepValue E m y g yg → rel xg yg)
    (labels : ∀ x y a p q, rel x y → StepValue E L x a p → StepValue E L y a q → p = q) :
    ∃ C, Cocycle E G gs m e gen D n d L C rel := by
  obtain ⟨W, Ws, op, unit, proj, wr⟩ := exists_wreath E model grp target
  obtain ⟨lift, hom, second, onLetters⟩ := exists_lift E model grp free wr cart maps
  obtain ⟨C, cm, coords⟩ := exists_coordinates E model grp wr hom second
  have init (x : M) (hx : E x G) : StepValue E C x e d := by
    obtain ⟨f, uo, const⟩ := wr.identity
    exact (coords x e unit f d hx hom.2.1 uo).mpr (const x hx)
  have letter (x a b y : M) (hx : E x G) (hb : EdgeSpec E gen a b) (hy : StepValue E L x a y) :
      StepValue E C x b y := by
    obtain ⟨u, f, hu, uo, fy⟩ := onLetters x a b y hx hb hy
    exact (coords x b u f y hx hu uo).mpr fy
  have atPoint {g : M} (hg : E g G) : ∃ u f, EdgeSpec E lift g u ∧ OrderedPairSpec E u f g := by
    obtain ⟨u, hu⟩ := val E hom.1 hg
    obtain ⟨f, a, uo, _⟩ := (wr.mem u).mp (ran E hom.1 hu)
    exact ⟨u, f, hu, second _ _ _ _ hu uo ▸ uo⟩
  have mul (x g h xg gh p q t : M) (hx : E x G)
      (mxg : StepValue E m x g xg) (mgh : StepValue E m g h gh)
      (cp : StepValue E C x g p) (cq : StepValue E C xg h q) (ct : StepValue E C x gh t) :
      StepValue E n p q t := by
    obtain ⟨hg, hh, hgh⟩ := prod_mem E grp mgh
    obtain ⟨u, f, hu, uo⟩ := atPoint hg
    obtain ⟨v, k, hv, vo⟩ := atPoint hh
    obtain ⟨r, l, hr, ro⟩ := atPoint hgh
    have mult := hom.2.2 g h gh u v r mgh hu hv hr
    exact (wr.mul u v r f g k h l gh mult uo vo ro).2 x xg p q t hx mxg
      ((coords x g u f p hx hu uo).mp cp)
      ((coords xg h v k q (prod_mem E grp mxg).2.2 hv vo).mp cq)
      ((coords x gh r l t hx hr ro).mp ct)
  exact ⟨C, cm, init, letter, mul, invariant E model grp free target cart maps rel compat labels
    cm init letter mul⟩

end OAI.PartitionConsistency.InternalNSWreathCocycle

end

/- InternalNSWreathExtension · Frederico Cançado, CC BY 4.0. -/
section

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

def Assigned (L input d p y : M) : Prop :=
  (E p L ∧ EdgeSpec E input p y) ∨ (¬ E p L ∧ y = d)

def labelFormula : Formula 6 :=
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

end

/- InternalNSTreeForward · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Choice implies Nielsen–Schreier inside an arbitrary model of ZF

Choice selects the connected transversal. The wreath-product construction
extends assignments on the resulting Schreier generators. Generation gives
uniqueness, and extension to a free target gives injectivity.
-/

namespace OAI.PartitionConsistency.InternalNSTree

open Formula SetLanguage InternalNSPrinciples InternalNSWreathExtension

variable {M : Type*} (E : M → M → Prop)

/-- Every internal subgroup of an internally free group has an internal basis. -/
theorem ac_implies_ns (model : Models E ZF) (choice : Realize E Fin.elim0 AC) :
    NielsenSchreier E := by
  intro G sq m e H hs n grp freeG grpH sub
  obtain ⟨B, genMap, free⟩ := freeG
  obtain ⟨reps, s, L, u, data⟩ := exists_schreier_data E model choice grp grpH sub free
  refine ⟨L, u, free_on_of_extensions E model grp grpH sub free data ?_⟩
  intro D ds t d input target inputMap
  exact exists_extension E model grp grpH sub free data target inputMap

end OAI.PartitionConsistency.InternalNSTree

end

/- InternalNSEquivalence · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Nielsen–Schreier is equivalent to the axiom of choice over first-order ZF

The two statements formalized here are the subgroup and normal-subgroup
equivalences in Frederico Cançado's *Nielsen–Schreier and the axiom of choice
over ZF*. Both use
internal group tables and the universal mapping property. The reverse proof
uses finite detection in place of the manuscript's cyclic weight comparison.

We first verify the equivalences in every model of ZF. Countable-model
completeness for the membership language then gives the existence of
finite first-order derivations. Choice is used in the surrounding Lean
metatheory. It is absent from the object theory `ZF`.
-/

namespace OAI.PartitionConsistency.InternalNSEquivalence

open Formula SetLanguage InternalNSPrinciples InternalNSChoice InternalNSTree

variable {M : Type*} (E : M → M → Prop)

/-- Subgroup freeness is equivalent to ordinary Choice. -/
def nielsenSchreierIffAC : Sentence := nielsenSchreier.iff AC

/-- Freeness of all normal subgroups of free groups is equivalent to Choice. -/
def normalNielsenSchreierIffAC : Sentence := normalNielsenSchreier.iff AC

theorem ns_iff_ac (model : Models E ZF) :
    NielsenSchreier E ↔ Realize E Fin.elim0 AC :=
  ⟨ac_of_ns E model, ac_implies_ns E model⟩

theorem normal_ns_iff_ac (model : Models E ZF) :
    NormalNielsenSchreier E ↔ Realize E Fin.elim0 AC :=
  ⟨ac_of_normal_ns E model, fun choice => normal_of_ns E (ac_implies_ns E model choice)⟩

theorem realize_nielsenSchreierIffAC (model : Models E ZF) :
    Realize E Fin.elim0 nielsenSchreierIffAC := by
  have h := (realize_nielsenSchreier E).trans (ns_iff_ac E model)
  exact ⟨h.mp, h.mpr⟩

theorem realize_normalNielsenSchreierIffAC (model : Models E ZF) :
    Realize E Fin.elim0 normalNielsenSchreierIffAC := by
  have h := (realize_normalNielsenSchreier E).trans (normal_ns_iff_ac E model)
  exact ⟨h.mp, h.mpr⟩

private theorem derive (p : Sentence)
    (valid : ∀ {N : Type} (R : N → N → Prop), Models R ZF → Realize R Fin.elim0 p) :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 p) := by
  classical
  let T : Theory := insert p.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun q hq => model q (Set.mem_insert_of_mem _ hq)
    exact model p.neg (Set.mem_insert _ _) (valid member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

/-- ZF proves that every subgroup of a free group is free if and only if AC holds. -/
theorem derives_nielsenSchreierIffAC :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 nielsenSchreierIffAC) :=
  derive nielsenSchreierIffAC realize_nielsenSchreierIffAC

/-- The same first-order derivability result with only normal subgroups. -/
theorem derives_normalNielsenSchreierIffAC :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 normalNielsenSchreierIffAC) :=
  derive normalNielsenSchreierIffAC realize_normalNielsenSchreierIffAC

end OAI.PartitionConsistency.InternalNSEquivalence

end
