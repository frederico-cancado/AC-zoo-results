import InternalGroupBridge
import InternalGroupHomComposition
import InternalPointwiseInverses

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

private abbrev Map (G D f : M) := Realize E ![f, G, D] (mapsTo 0 1 2)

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
private def Component (G D m n f a g h : M) : Prop :=
  Map E G D h ∧ ∀ x xa p q t, E x G → StepValue E m x a xa →
    EdgeSpec E f x p → EdgeSpec E g xa q → EdgeSpec E h x t → StepValue E n p q t

private def component {k : ℕ} (G D m n f a g h : Fin k) : Formula k :=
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

private def Product (G D m n u v r : M) : Prop :=
  ∃ f a g b h c, OrderedPairSpec E u f a ∧ OrderedPairSpec E v g b ∧
    OrderedPairSpec E r h c ∧ StepValue E m a b c ∧ Component E G D m n f a g h

private def productFormula : Formula 6 :=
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

private def Members (G D W : M) : Prop :=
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
