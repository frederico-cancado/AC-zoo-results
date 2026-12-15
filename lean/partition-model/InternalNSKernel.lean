import InternalNSGeneration
import InternalFreeBlockKernels
import InternalConjugateWeight
import InternalFiniteSets

/-!
# The parity kernel attached to a surjection

For a map r from X onto Y we freely generate on X with one extra marker.
The subgroup H is the common kernel of the two-valued homomorphisms for
the fibers of r. The marker conjugates indexed by X belong to H. Within a
fiber they are conjugate in H, so every homomorphism from H to the
two-element group gives them a common value.
-/

namespace OAI.PartitionConsistency.InternalNSKernel

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalEvaluationHomomorphism InternalNSGeneration
  InternalNSPrinciples InternalGroupConjugation InternalGroupBridge InternalGroupInnerHom
  InternalFiniteSets InternalFreeBlockKernels InternalConjugateWeight InternalSignedLetterValues

variable {M : Type*} (E : M → M → Prop)

/-- Data for the parity-kernel construction, including constancy of every
two-valued character on the generator conjugates of each fiber. -/
structure Kernel (r X Y A0 C add zero one G gs m e gen H hs n t conj : M) : Prop where
  group : GroupTable E G gs m e
  free : FreeOn E A0 G m e gen
  hgroup : GroupTable E H hs n e
  sub : Subgroup E G m H n
  normal : Normal E G m e H
  markerEdge : EdgeSpec E gen X t
  conjMaps : Realize E ![conj, X, H] (mapsTo 0 1 2)
  conjSpec : ∀ a q, EdgeSpec E conj a q →
    ∃ g, EdgeSpec E gen a g ∧ Conjugates E G m e t g q
  parity : ∀ i, E i Y → ∃ p, GroupHomomorphism E G C m add e zero p ∧
    (∀ a x, EdgeSpec E gen a x →
      (EdgeSpec E r a i → EdgeSpec E p x one) ∧ (¬ EdgeSpec E r a i → EdgeSpec E p x zero)) ∧
    ∀ x, E x H → EdgeSpec E p x zero
  same : ∀ a a' i q q' k v, EdgeSpec E r a i → EdgeSpec E r a' i →
    EdgeSpec E conj a q → EdgeSpec E conj a' q' → GroupHomomorphism E H C n add e zero k →
    EdgeSpec E k q v → EdgeSpec E k q' v

/-- Separation builds a fiber and Replacement collects the fibers as a set.
The domain condition is redundant for edges of an internal map. -/
theorem exists_fibers (model : Models E ZF) {r X Y : M}
    (maps : Realize E ![r, X, Y] (mapsTo 0 1 2)) :
    ∃ blocks, (∀ i, E i Y → ∃ S, E S blocks ∧ ∀ a, E a S ↔ EdgeSpec E r a i) ∧
      ∀ S, E S blocks → ∃ i, E i Y ∧ ∀ a, E a S ↔ EdgeSpec E r a i := by
  let φ : Formula 3 := .all ((Formula.mem 3 2).iff (edge 0 3 1))
  have spec (i S : M) : Realize E (Fin.snoc (Fin.snoc ![r] i) S) φ ↔
      ∀ a, E a S ↔ EdgeSpec E r a i := by
    simp only [φ, Realize, realize_edge]
    exact forall_congr' fun _ => iff_def.symm
  let ψ : Formula 3 := edge 0 2 1
  have total (i : M) (_ : E i Y) : ∃! S, Realize E (Fin.snoc (Fin.snoc ![r] i) S) φ := by
    obtain ⟨S, hS⟩ := (realize_separation E ψ).mp (model _ (IsZFAxiom.separation ψ)) ![r, i] X
    have hs (a : M) : E a S ↔ EdgeSpec E r a i := by
      have h : E a S ↔ E a X ∧ EdgeSpec E r a i :=
        (hS a).trans (and_congr_right fun _ => realize_edge E _ 0 2 1)
      exact h.trans ⟨And.right, fun he => ⟨dom E maps he, he⟩⟩
    refine ⟨S, (spec _ _).mpr hs, fun u hu => model_extensionality E model fun a => ?_⟩
    exact (((spec _ _).mp hu) a).trans (hs a).symm
  obtain ⟨blocks, hBlocks⟩ := (realize_replacement E φ).mp
    (model _ (IsZFAxiom.replacement φ)) ![r] Y total
  refine ⟨blocks, ?_, ?_⟩
  · intro i hi
    obtain ⟨S, hs, _⟩ := total i hi
    exact ⟨S, (hBlocks _).mpr ⟨i, hi, hs⟩, (spec _ _).mp hs⟩
  · intro S hS
    obtain ⟨i, hi, hs⟩ := (hBlocks _).mp hS
    exact ⟨i, hi, (spec _ _).mp hs⟩

/-- Ambient conjugacy by a subgroup element gives conjugacy for the
inherited operation. -/
private theorem conjugates_in_subgroup (model : Models E ZF)
    {G gs m e H hs n q u q' : M}
    (grp : GroupTable E G gs m e) (hgrp : GroupTable E H hs n e)
    (sub : Subgroup E G m H n) (hq : E q H) (hu : E u H)
    (hc : Conjugates E G m e q u q') : Conjugates E H n e q u q' := by
  obtain ⟨v, hv, uv, vu⟩ := hgrp.2.2.2.2.2 u hu
  obtain ⟨v', w, hv', uv', _, uw, wv'⟩ := hc
  have eq := groupInverse_unique E grp (sub.1 u hu) (sub.1 v hv) hv' (sub.2 _ _ _ vu) uv'
  subst v'
  obtain ⟨w', hw', uw'⟩ := prod_exists E model hgrp hu hq
  have eq := prod_eq E model grp (sub.2 _ _ _ uw') uw
  subst w
  obtain ⟨out, _, step⟩ := prod_exists E model hgrp hw' hv
  have eq := prod_eq E model grp (sub.2 _ _ _ step) wv'
  exact ⟨v, w', hv, uv, vu, uw', eq ▸ step⟩

/-- The two ambient conjugators have identical values under every
homomorphism in the family, so their quotient belongs to the common kernel. -/
private theorem common_kernel_conjugacy (model : Models E ZF)
    {G gs m e H hs n C cs add zero family t g r q s : M}
    (grp : GroupTable E G gs m e) (hgrp : GroupTable E H hs n e)
    (sub : Subgroup E G m H n) (bits : GroupTable E C cs add zero)
    (kernel : ∀ x, E x H ↔ E x G ∧ ∀ p, E p family → EdgeSpec E p x zero)
    (agree : ∀ p, E p family → GroupHomomorphism E G C m add e zero p ∧
      ∃ v, EdgeSpec E p g v ∧ EdgeSpec E p r v)
    (ht : E t G) (hg : E g G) (hr : E r G) (hq : E q H) (hs' : E s H)
    (cg : Conjugates E G m e t g q) (cr : Conjugates E G m e t r s) :
    ∃ u, E u H ∧ Conjugates E H n e q u s := by
  let := groupStructure E model grp
  let a : Carrier E (carrier := G) := ⟨g, hg⟩
  let b : Carrier E (carrier := G) := ⟨r, hr⟩
  let t' : Carrier E (carrier := G) := ⟨t, ht⟩
  let q' : Carrier E (carrier := G) := ⟨q, sub.1 q hq⟩
  let s' : Carrier E (carrier := G) := ⟨s, sub.1 s hs'⟩
  let inv := a⁻¹
  let u := b * a⁻¹
  have mem : E (u : M) H := by
    refine (kernel _).mpr ⟨u.property, ?_⟩
    intro p hp
    obtain ⟨hom, v, gv, rv⟩ := agree p hp
    obtain ⟨w, iw⟩ := val E hom.1 (a⁻¹).property
    obtain ⟨z, uz⟩ := val E hom.1 u.property
    have vw := hom.2.2 g inv e v w zero (group_inv_spec E model grp a).2 gv iw hom.2.1
    have vz := hom.2.2 r inv u v w z (mul_spec E model grp b a⁻¹) rv iw uz
    exact prod_eq E model bits vz vw ▸ uz
  refine ⟨u, mem, conjugates_in_subgroup E model grp hgrp sub hq mem ?_⟩
  have eqG := (conjugates_iff_group E model grp a t' q').mp cg
  have eqR := (conjugates_iff_group E model grp b t' s').mp cr
  apply (conjugates_iff_group E model grp u q' s').mpr
  rw [eqG, eqR]
  dsimp [u]
  group

private theorem comm (model : Models E ZF) {C cs add zero one v : M}
    (bits : GroupTable E C cs add zero) (pair : PairSpec E C zero one) (hv : E v C) :
    ∀ x l r, E x C → StepValue E add v x l → StepValue E add x v r → l = r := by
  intro x l r hx hl hr
  have unit := bits.2.2.2.2.1
  rcases (pair v).mp hv with h | h
  · subst v
    exact (prod_eq E model bits hl (unit x hx).1).trans (prod_eq E model bits (unit x hx).2 hr)
  · subst v
    rcases (pair x).mp hx with h | h
    · subst x
      exact (prod_eq E model bits hl (unit one hv).2).trans (prod_eq E model bits (unit one hv).1 hr)
    · subst x
      exact prod_eq E model bits hl hr

/-- Construct the free group, its normal parity kernel, the conjugate graph
and the blockwise parity homomorphisms, without choosing a point of any fiber. -/
theorem exists_kernel (model : Models E ZF) {r X Y A0 C cs add zero one : M}
    (surj : Realize E ![r, X, Y] (surjection 0 1 2))
    (letters : ∀ x, E x A0 ↔ E x X ∨ x = X)
    (bits : GroupTable E C cs add zero) (hne : zero ≠ one) (pair : PairSpec E C zero one) :
    ∃ G gs m e gen H hs n t conj, Kernel E r X Y A0 C add zero one G gs m e gen H hs n t conj := by
  have maps := ((realize_surjection E ![r, X, Y] 0 1 2).mp surj).1
  obtain ⟨blocks, getBlock, blockFiber⟩ := exists_fibers E model maps
  have oneIn : E one C := (pair _).mpr (.inr rfl)
  obtain ⟨G, gs, m, e, gen, H, hs, n, grp, inj, universal, hgrp, hsub,
    ⟨byBlock, inputs, homGraph, family, on, indSpec, inputsSpec, homOn, homSpec, famSpec, kernel⟩,
    inherited, _, normal, marker, _⟩ :=
    exists_freeBlockKernel E model bits oneIn hne.symm (generators := A0) (blocks := blocks)
  have free : FreeOn E A0 G m e gen :=
    ⟨inj, fun D ds op d input target => universal D ds op d input
      ((realize_groupTable E ![D, ds, op, d] 0 1 2 3).mpr target)⟩
  have sub : Subgroup E G m H n := ⟨hsub, inherited⟩
  have xIn := (letters X).mpr (.inr rfl)
  have avoid (S : M) (hS : E S blocks) : ¬ E X S := by
    obtain ⟨i, _, fiber⟩ := blockFiber S hS
    exact fun h => mem_irrefl E model X (dom E maps ((fiber _).mp h))
  obtain ⟨t, markerEdge⟩ := val E (free.maps E) xIn
  have ht := marker X t xIn avoid markerEdge
  obtain ⟨full, fullMaps, fullEdges⟩ := exists_conjugationGraph E model grp ht hsub normal
  obtain ⟨all, allMaps, allEdges⟩ := exists_composition E model (free.maps E) fullMaps
  have allInfo := (realize_mapsTo E ![all, A0, H] 0 1 2).mp allMaps
  have subset (a : M) (ha : E a X) := (letters a).mpr (Or.inl ha)
  obtain ⟨conj, conjOn, conjEdges⟩ := exists_graphRestriction E model allInfo.1 subset
  have conjMaps : Realize E ![conj, X, H] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![conj, X, H] 0 1 2).mpr
      ⟨conjOn, fun _ _ _ h => ran E allMaps ((conjEdges _ _).mp h).2⟩
  have conjSpec (a q : M) (h : EdgeSpec E conj a q) :
      ∃ g, EdgeSpec E gen a g ∧ Conjugates E G m e t g q := by
    obtain ⟨_, g, hg, gq⟩ := (allEdges _ _).mp ((conjEdges _ _).mp h).2
    exact ⟨g, hg, ((fullEdges _ _).mp gq).2⟩
  refine ⟨G, gs, m, e, gen, H, hs, n, t, conj,
    ⟨grp, free, hgrp, sub, normal, markerEdge, conjMaps, conjSpec, ?_, ?_⟩⟩
  · intro i hi
    obtain ⟨S, hS, fiber⟩ := getBlock i hi
    obtain ⟨input, edge, _⟩ := ((realize_functionOn E ![byBlock, blocks] 0 1).mp on).2 S hS
    have hInput := (inputsSpec _).mpr ⟨S, hS, edge⟩
    have ind := ((indSpec _ _).mp edge).2
    obtain ⟨p, hEdge, _⟩ := ((realize_functionOn E ![homGraph, inputs] 0 1).mp homOn).2 input hInput
    obtain ⟨_, hom, ext⟩ := (homSpec _ _).mp hEdge
    have hp := (famSpec _).mpr ⟨input, hInput, hEdge⟩
    refine ⟨p, hom, ?_, fun x hx => ((kernel _).mp hx).2 _ hp⟩
    intro a x hx
    have ha := dom E (free.maps E) hx
    exact ⟨fun h => ext a x one hx ((ind.2 _ _).mpr ⟨ha, .inl ⟨(fiber _).mpr h, rfl⟩⟩),
      fun h => ext a x zero hx ((ind.2 _ _).mpr ⟨ha, .inr ⟨mt (fiber _).mp h, rfl⟩⟩)⟩
  · intro a b i q s k v ai bi aq bs hom qv
    obtain ⟨g, ag, cg⟩ := conjSpec a q aq
    obtain ⟨g', bg, cr⟩ := conjSpec b s bs
    have agree (p : M) (hp : E p family) :
        GroupHomomorphism E G C m add e zero p ∧ ∃ w, EdgeSpec E p g w ∧ EdgeSpec E p g' w := by
      obtain ⟨input, hInput, hEdge⟩ := (famSpec _).mp hp
      obtain ⟨S, hS, edge⟩ := (inputsSpec _).mp hInput
      obtain ⟨j, _, fiber⟩ := blockFiber S hS
      have ind := ((indSpec _ _).mp edge).2
      obtain ⟨_, hp', ext⟩ := (homSpec _ _).mp hEdge
      have ha := dom E (free.maps E) ag
      have hb := dom E (free.maps E) bg
      refine ⟨hp', ?_⟩
      by_cases h : i = j
      · subst j
        exact ⟨one, ext _ _ _ ag ((ind.2 _ _).mpr ⟨ha, .inl ⟨(fiber _).mpr ai, rfl⟩⟩),
          ext _ _ _ bg ((ind.2 _ _).mpr ⟨hb, .inl ⟨(fiber _).mpr bi, rfl⟩⟩)⟩
      · have na : ¬ E a S := fun hS => h (single E maps ai ((fiber _).mp hS))
        have nb : ¬ E b S := fun hS => h (single E maps bi ((fiber _).mp hS))
        exact ⟨zero, ext _ _ _ ag ((ind.2 _ _).mpr ⟨ha, .inr ⟨na, rfl⟩⟩),
          ext _ _ _ bg ((ind.2 _ _).mpr ⟨hb, .inr ⟨nb, rfl⟩⟩)⟩
    have hq := ran E conjMaps aq
    obtain ⟨u, hu, hc⟩ := common_kernel_conjugacy E model grp hgrp sub bits kernel agree
      (hsub _ ht) (ran E (free.maps E) ag) (ran E (free.maps E) bg) hq (ran E conjMaps bs) cg cr
    have hv := ran E hom.1 qv
    exact hom_conjugates_have_central_value E model hgrp bits hom hq hv qv
      (comm E model bits pair hv) hu hc

end OAI.PartitionConsistency.InternalNSKernel
