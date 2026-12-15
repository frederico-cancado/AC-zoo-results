import InternalNSTreeGenerators

/-!
# Uniqueness of extension from Schreier generators

For two extensions, separate the set of group elements `x = h * s(x)` on
whose subgroup coordinate `h` they agree. Multiplication by a basis element
changes that coordinate by a Schreier generator or the identity. Hence the
set is invariant under each generator, and generation makes it all of G.
-/

namespace OAI.PartitionConsistency.InternalNSTree

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalWordOperations
open InternalWordFold InternalGroupTable InternalNSPrinciples InternalNSGeneration
open InternalEvaluationHomomorphism InternalFreeUniversalProperty

variable {M : Type*} (E : M → M → Prop)

private def Agree (f q h : M) : Prop := ∃ d, EdgeSpec E f h d ∧ EdgeSpec E q h d

/-- Agreement is preserved and reflected by multiplication on the right by
an element on which the maps already agree. -/
private theorem agree_mul (model : Models E ZF) {H hs n e D ds t d f q h k l : M}
    (grpH : GroupTable E H hs n e) (target : GroupTable E D ds t d)
    (φ : GroupHomomorphism E H D n t e d f) (ψ : GroupHomomorphism E H D n t e d q)
    (mul : StepValue E n h l k) (agreeL : Agree E f q l) :
    Agree E f q h ↔ Agree E f q k := by
  obtain ⟨hh, _, hk⟩ := prod_mem E grpH mul
  obtain ⟨z, fz, qz⟩ := agreeL
  constructor
  · rintro ⟨a, fa, qa⟩
    obtain ⟨b, fb⟩ := val E φ.1 hk
    obtain ⟨c, qc⟩ := val E ψ.1 hk
    have eq := prod_eq E model target (φ.2.2 h l k a z b mul fa fz fb)
      (ψ.2.2 h l k a z c mul qa qz qc)
    exact ⟨b, fb, eq.symm ▸ qc⟩
  · rintro ⟨b, fb, qb⟩
    obtain ⟨a, fa⟩ := val E φ.1 hh
    obtain ⟨c, qc⟩ := val E ψ.1 hh
    have eq := cancel_right E model target (φ.2.2 h l k a z b mul fa fz fb)
      (ψ.2.2 h l k c z b mul qc qz qb)
    exact ⟨a, fa, eq.symm ▸ qc⟩

private def goodMember : Formula 6 :=
  .ex (.ex ((Formula.mem 6 0).conj ((edge 1 5 7).conj ((stepValue 2 6 7 5).conj
    (.ex ((edge 3 6 8).conj (edge 4 6 8)))))))

private theorem realize_goodMember (H s m f q x : M) :
    Realize E (Fin.snoc ![H, s, m, f, q] x) goodMember ↔
      ∃ h r, E h H ∧ EdgeSpec E s x r ∧ StepValue E m h r x ∧ Agree E f q h := by
  simp only [goodMember, Agree, Realize, realize_edge, realize_stepValue]
  rfl

variable {G sq m e H hs n B genMap reps s L u D ds t d input f q : M}

private theorem agree_factor (model : Models E ZF) (grp : GroupTable E G sq m e)
    (data : SchreierData E G m e H B genMap reps s L u)
    (inputMap : Realize E ![input, L, D] (mapsTo 0 1 2))
    (φ : GroupHomomorphism E H D n t e d f) (ψ : GroupHomomorphism E H D n t e d q)
    (ef : ExtendsGeneratorMap E u input f) (eq : ExtendsGeneratorMap E u input q)
    {r a g w v l : M} (hr : E r reps) (gen : EdgeSpec E genMap a g)
    (rw : StepValue E m r g w) (wv : EdgeSpec E s w v)
    (hl : E l H) (lw : StepValue E m l v w) : Agree E f q l := by
  by_cases hw : E w reps
  · have hwG := data.incl w hw
    have ww := (data.rep w w).mpr
      ⟨hwG, hw, e, dom E φ.1 φ.2.1, (grp.2.2.2.2.1 w hwG).1⟩
    have same := single E data.maps wv ww
    subst v
    have le := cancel_right E model grp lw (grp.2.2.2.2.1 w hwG).1
    exact le.symm ▸ (show Agree E f q e from ⟨d, φ.2.1, ψ.2.1⟩)
  · obtain ⟨p, pair⟩ := orderedPair_exists E model r a
    have hp := (data.mem p).mpr ⟨r, a, g, w, pair, hr, gen, rw, hw⟩
    have pu := (data.gen p l).mpr ⟨hp, hl, r, a, g, w, v, pair, gen, rw, wv, lw⟩
    obtain ⟨z, pz⟩ := val E inputMap hp
    exact ⟨z, ef p l z pu pz, eq p l z pu pz⟩

/-- Two internal homomorphisms agreeing on the prescribed labels agree everywhere. -/
theorem extension_unique (model : Models E ZF)
    (grp : GroupTable E G sq m e) (grpH : GroupTable E H hs n e) (sub : Subgroup E G m H n)
    (free : FreeOn E B G m e genMap) (data : SchreierData E G m e H B genMap reps s L u)
    (target : GroupTable E D ds t d) (inputMap : Realize E ![input, L, D] (mapsTo 0 1 2))
    (φ : GroupHomomorphism E H D n t e d f) (ψ : GroupHomomorphism E H D n t e d q)
    (ef : ExtendsGeneratorMap E u input f) (eq : ExtendsGeneratorMap E u input q) : f = q := by
  obtain ⟨J, raw⟩ := (realize_separation E goodMember).mp
    (model _ (IsZFAxiom.separation goodMember)) ![H, s, m, f, q] G
  have member (x : M) : E x J ↔ E x G ∧ ∃ h r, E h H ∧ EdgeSpec E s x r ∧
      StepValue E m h r x ∧ Agree E f q h :=
    (raw x).trans (and_congr Iff.rfl (realize_goodMember E H s m f q x))
  have iff_agree {x h r : M} (hh : E h H) (xr : EdgeSpec E s x r) (prod : StepValue E m h r x) :
      E x J ↔ Agree E f q h := by
    constructor
    · intro hx
      obtain ⟨_, k, v, _, xv, kv, agree⟩ := (member x).mp hx
      obtain rfl := single E data.maps xv xr
      exact cancel_right E model grp kv prod ▸ agree
    · intro agree
      exact (member x).mpr ⟨dom E data.maps xr, h, r, hh, xr, prod, agree⟩
  have subgroup_agree (h : M) (hh : E h H) : E h J ↔ Agree E f q h := by
    have hg := sub.1 h hh
    have prod := (grp.2.2.2.2.1 h hg).2
    have rep := (data.rep h e).mpr ⟨hg, data.unit, h, hh, prod⟩
    exact iff_agree hh rep prod
  have base := (subgroup_agree e grpH.1).mpr ⟨d, φ.2.1, ψ.2.1⟩
  have closed (a g x y : M) (gen : EdgeSpec E genMap a g) (hx : E x G) (_hy : E y G)
      (xy : StepValue E m x g y) : E x J ↔ E y J := by
    obtain ⟨r, xr⟩ := val E data.maps hx
    obtain ⟨_, hr, h, hh, hxr⟩ := (data.rep x r).mp xr
    have hg := ran E data.basisMaps gen
    have hrG := data.incl r hr
    obtain ⟨w, hw, rw⟩ := prod_exists E model grp hrG hg
    obtain ⟨v, wv⟩ := val E data.maps hw
    obtain ⟨_, hv, l, hl, lw⟩ := (data.rep w v).mp wv
    have agreeL := agree_factor E model grp data inputMap φ ψ ef eq hr gen rw wv hl lw
    obtain ⟨k, hk, hkl⟩ := prod_exists E model grpH hh hl
    have hhG := sub.1 h hh
    obtain ⟨z, _, hz⟩ := prod_exists E model grp hhG hw
    have yz := grp.2.2.2.1 h r g x w y z hhG hrG hg hxr rw xy hz
    obtain ⟨o, _, ko⟩ := prod_exists E model grp (sub.1 k hk) (data.incl v hv)
    have oz := grp.2.2.2.1 h l v k w o z hhG (sub.1 l hl) (data.incl v hv)
      (sub.2 h l k hkl) lw ko hz
    have kv : StepValue E m k v y := oz.trans yz.symm ▸ ko
    have yv := (data.rep y v).mpr ⟨(prod_mem E grp xy).2.2, hv, k, hk, kv⟩
    exact (iff_agree hh xr hxr).trans
      ((agree_mul E model grpH target φ ψ hkl agreeL).trans (iff_agree hk yv kv).symm)
  have covered := generated_right E model grp free J base closed
  have agree (h : M) (hh : E h H) := (subgroup_agree h hh).mp (covered h (sub.1 h hh))
  apply functionGraph_ext E model ((realize_mapsTo E ![f, H, D] 0 1 2).mp φ.1).1
    ((realize_mapsTo E ![q, H, D] 0 1 2).mp ψ.1).1
  intro h z
  constructor
  · intro hz
    obtain ⟨b, fb, qb⟩ := agree h (dom E φ.1 hz)
    exact single E φ.1 fb hz ▸ qb
  · intro hz
    obtain ⟨b, fb, qb⟩ := agree h (dom E ψ.1 hz)
    exact single E ψ.1 qb hz ▸ fb

end OAI.PartitionConsistency.InternalNSTree
