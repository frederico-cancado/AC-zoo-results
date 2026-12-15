import InternalNSGeneration
import InternalNSWreath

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

private def Column (G D L a f : M) : Prop :=
  Realize E ![f, G, D] (mapsTo 0 1 2) ∧ ∀ x y, EdgeSpec E f x y → StepValue E L x a y

private def column {k : ℕ} (G D L a f : Fin k) : Formula k :=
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

private def assignmentFormula : Formula 6 :=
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

private def coordinateFormula : Formula 3 :=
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
