import Init

namespace Diagonals

universe u v w t

class GroupOps (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  assoc (a b c : G) : mul (mul a b) c = mul a (mul b c)
  one_mul (a : G) : mul one a = a
  mul_one (a : G) : mul a one = a
  inv_mul (a : G) : mul (inv a) a = one
  mul_inv (a : G) : mul a (inv a) = one

infixl:70 " ⋆ " => GroupOps.mul
prefix:75 "⁻" => GroupOps.inv
abbrev unit {G : Type u} [GroupOps G] : G := GroupOps.one

section Group
variable {G : Type u} [GroupOps G]

theorem inv_left (a b : G) : (⁻a) ⋆ (a ⋆ b) = b := by
  rw [← GroupOps.assoc, GroupOps.inv_mul, GroupOps.one_mul]

theorem inv_right (a b : G) : a ⋆ ((⁻a) ⋆ b) = b := by
  rw [← GroupOps.assoc, GroupOps.mul_inv, GroupOps.one_mul]

def conj (a b : G) := a ⋆ (b ⋆ (⁻a))

theorem conj_mul (a b : G) : conj a b ⋆ a = a ⋆ b := by
  simp only [conj, GroupOps.assoc, GroupOps.inv_mul, GroupOps.mul_one]

theorem conj_surj (a x : G) : ∃ y, conj a y = x := by
  refine ⟨(⁻a) ⋆ (x ⋆ a), ?_⟩
  simp only [conj, GroupOps.assoc, GroupOps.mul_inv, GroupOps.mul_one, inv_right]

def Centerless (G : Type u) [GroupOps G] : Prop :=
  ∀ c : G, (∀ x, c ⋆ x = x ⋆ c) → c = unit

theorem inner_faithful (centerless : Centerless G) {a b : G}
    (eqInner : ∀ x, conj a x = conj b x) : a = b := by
  have hc : (⁻b) ⋆ a = unit := by
    apply centerless
    intro x
    calc
      ((⁻b) ⋆ a) ⋆ x = (⁻b) ⋆ (a ⋆ x) := GroupOps.assoc _ _ _
      _ = (⁻b) ⋆ (conj b x ⋆ a) := by rw [← eqInner, conj_mul]
      _ = x ⋆ ((⁻b) ⋆ a) := by simp only [conj, GroupOps.assoc, inv_left]
  calc
    a = b ⋆ ((⁻b) ⋆ a) := (inv_right b a).symm
    _ = b := by rw [hc, GroupOps.mul_one]

end Group

structure Hom (G : Type u) (H : Type v) [GroupOps G] [GroupOps H] where
  map : G → H
  mapMul (a b : G) : map (a ⋆ b) = map a ⋆ map b
  mapInv (a : G) : map (⁻a) = ⁻(map a)

theorem Hom.mapConj {G : Type u} {H : Type v} [GroupOps G] [GroupOps H]
    (f : Hom G H) (a x : G) : f.map (conj a x) = conj (f.map a) (f.map x) := by
  simp only [conj, f.mapMul, f.mapInv]

/-- Membership in the normalizer tested in only the forward direction. -/
def ConjInto {G : Type u} [GroupOps G] (H : G → Prop) (g : G) : Prop :=
  ∀ h, H h → H (conj g h)

instance prodOps {G : Type u} {K : Type v} [GroupOps G] [GroupOps K] : GroupOps (G × K) where
  one := (unit, unit)
  mul a b := (a.1 ⋆ b.1, a.2 ⋆ b.2)
  inv a := (⁻a.1, ⁻a.2)
  assoc _ _ _ := Prod.ext (GroupOps.assoc _ _ _) (GroupOps.assoc _ _ _)
  one_mul _ := Prod.ext (GroupOps.one_mul _) (GroupOps.one_mul _)
  mul_one _ := Prod.ext (GroupOps.mul_one _) (GroupOps.mul_one _)
  inv_mul _ := Prod.ext (GroupOps.inv_mul _) (GroupOps.inv_mul _)
  mul_inv _ := Prod.ext (GroupOps.mul_inv _) (GroupOps.mul_inv _)

/-- Centerlessness of the target and surjectivity are sufficient even for a noninjective graph map. -/
theorem graph_normalizer {G : Type u} {K : Type v} [GroupOps G] [GroupOps K]
    (f : Hom G K) (onto : ∀ y, ∃ x, f.map x = y) (centerless : Centerless K) (g : G × K) :
    ConjInto (fun z : G × K => f.map z.1 = z.2) g ↔ f.map g.1 = g.2 := by
  constructor
  · intro h
    apply inner_faithful centerless
    intro y
    obtain ⟨x, rfl⟩ := onto y
    have h' : f.map (conj g.1 x) = conj g.2 (f.map x) := h (x, f.map x) rfl
    rwa [f.mapConj] at h'
  · intro hg z hz
    change f.map (conj g.1 z.1) = conj g.2 z.2
    rw [f.mapConj, hg, hz]

instance piOps {I : Type u} {S : I → Type v} [∀ i, GroupOps (S i)] : GroupOps ((i : I) → S i) where
  one := fun _ => unit
  mul a b := fun i => a i ⋆ b i
  inv a := fun i => ⁻(a i)
  assoc a b c := funext fun i => GroupOps.assoc (a i) (b i) (c i)
  one_mul a := funext fun i => GroupOps.one_mul (a i)
  mul_one a := funext fun i => GroupOps.mul_one (a i)
  inv_mul a := funext fun i => GroupOps.inv_mul (a i)
  mul_inv a := funext fun i => GroupOps.mul_inv (a i)

abbrev Product {B : Type u} (J : B → Type v) (S : B → Type w) := (b : B) → J b → S b

def Diag {B : Type u} {J : B → Type v} {S : B → Type w} (x : Product J S) : Prop :=
  ∀ b (i j : J b), x b i = x b j

/-- In the product indexed by blocks no representatives of the blocks are used. -/
theorem block_normalizer {B : Type u} [DecidableEq B] {J : B → Type v} {S : B → Type w}
    [∀ b, GroupOps (S b)] (centerless : ∀ b, Centerless (S b)) (g : Product J S) :
    ConjInto Diag g ↔ Diag g := by
  constructor
  · intro normal b i j
    apply inner_faithful (centerless b)
    intro x
    let probe : Product J S := fun c _ => if eq : b = c then eq ▸ x else unit
    have fixed : Diag probe := fun _ _ _ => rfl
    have e := normal probe fixed b i j
    change conj (g b i) (probe b i) = conj (g b j) (probe b j) at e
    simpa [probe] using e
  · intro dg h dh b i j
    change conj (g b i) (h b i) = conj (g b j) (h b j)
    rw [dg b i j, dh b i j]

structure Action (G : Type u) (X : Type v) [GroupOps G] where
  act : G → X → X
  oneAct (x : X) : act unit x = x
  mulAct (a b : G) (x : X) : act (a ⋆ b) x = act a (act b x)

def Matches {G : Type u} {X : Type v} [GroupOps G] (A : Action G X) (H : G → Prop) (x : X) : Prop :=
  ∀ h, H h ↔ A.act h x = x

theorem Action.act_injective {G : Type u} {X : Type v} [GroupOps G] (A : Action G X)
    (g : G) {x y : X} (e : A.act g x = A.act g y) : x = y := by
  have h := congrArg (A.act (⁻g)) e
  simpa only [← A.mulAct, GroupOps.inv_mul, A.oneAct] using h

theorem Action.transport_fix {G : Type u} {X : Type v} [GroupOps G] (A : Action G X) (g h : G) (x : X) :
    A.act (conj g h) (A.act g x) = A.act g x ↔ A.act h x = x := by
  rw [← A.mulAct, conj_mul, A.mulAct]
  exact ⟨A.act_injective g, congrArg (A.act g)⟩

/-- Construct the point realizing the target predicate by translating a supplied local point. -/
theorem realization_by_conjugacy {G : Type u} {X : Type v} [GroupOps G]
    (A : Action G X) (H : G → Prop) (x : X) (g : G)
    (gauge : ∀ h, A.act h x = x ↔ H (conj g h)) : Matches A H (A.act g x) := by
  intro k
  obtain ⟨h, rfl⟩ := conj_surj g k
  exact (gauge h).symm.trans (A.transport_fix g h x).symm

theorem unique_realization {G : Type u} {X : Type v} [GroupOps G] (A : Action G X)
    (transitive : ∀ x y : X, ∃ g : G, A.act g x = y) (H : G → Prop)
    (selfNormal : ∀ g, ConjInto H g → H g) {x y : X} (mx : Matches A H x) (my : Matches A H y) :
    x = y := by
  obtain ⟨g, hxy⟩ := transitive x y
  have normal : ConjInto H g := by
    intro h hh
    apply (my (conj g h)).mpr
    rw [← hxy]
    exact (A.transport_fix g h x).mpr ((mx h).mp hh)
  exact ((mx g).mp (selfNormal g normal)).symm.trans hxy

/-- Correct a lift by an element in the kernel to prove exact stabilizer projection. -/
theorem fixed_iff_fixed_lift {G : Type u} {K : Type v} {X : Type w} {Y : Type t}
    [GroupOps G] [GroupOps K] (A : Action G X) (D : Action K Y) (f : Hom G K)
    (onto : ∀ k, ∃ g, f.map g = k) (r : X → Y)
    (equivariant : ∀ g x, r (A.act g x) = D.act (f.map g) (r x))
    (fiber : ∀ x z, r x = r z → ∃ c, f.map c = unit ∧ A.act c x = z)
    (x : X) (k : K) : D.act k (r x) = r x ↔ ∃ g, f.map g = k ∧ A.act g x = x := by
  constructor
  · intro hk
    obtain ⟨g, hg⟩ := onto k
    have e : r (A.act g x) = r x := by rw [equivariant, hg, hk]
    obtain ⟨c, hc, hcx⟩ := fiber (A.act g x) x e
    exact ⟨c ⋆ g, by rw [f.mapMul, hc, GroupOps.one_mul, hg], by rw [A.mulAct, hcx]⟩
  · rintro ⟨g, rfl, h⟩
    rw [← equivariant, h]


/-- Decidable universal quantification along an explicit finite list. -/
def AllIn {A : Type u} (P : A → Prop) : List A → Prop
  | [] => True
  | a :: tail => P a ∧ AllIn P tail

instance allInDec {A : Type u} (P : A → Prop) [DecidablePred P] (xs : List A) : Decidable (AllIn P xs) :=
  match xs with
  | [] => isTrue True.intro
  | a :: tail =>
    let _ : Decidable (AllIn P tail) := allInDec P tail
    inferInstanceAs (Decidable (P a ∧ AllIn P tail))

theorem allIn_iff {A : Type u} (P : A → Prop) (xs : List A) :
    AllIn P xs ↔ ∀ a, a ∈ xs → P a := by
  induction xs with
  | nil =>
    constructor
    · intro _ a ha; cases ha
    · intro _; exact True.intro
  | cons a tail ih =>
    constructor
    · intro h z hz
      cases hz with
      | head => exact h.1
      | tail _ hm => exact ih.mp h.2 z hm
    · intro h
      exact ⟨h a (.head _), ih.mpr (fun z hz => h z (.tail _ hz))⟩

/-- Finite search into Type, using the existential proof only to exclude failure. -/
def firstWitness {A : Type u} (P : A → Prop) [DecidablePred P] :
    (xs : List A) → (∃ a, a ∈ xs ∧ P a) → {a // P a}
  | [], h => False.elim (by obtain ⟨_, hm, _⟩ := h; cases hm)
  | a :: tail, h =>
    if ha : P a then ⟨a, ha⟩ else firstWitness P tail (by
      obtain ⟨z, hz, hp⟩ := h
      cases hz with
      | head => exact False.elim (ha hp)
      | tail _ hm => exact ⟨z, hm, hp⟩)

/-- The old comparisons after the prescribed new frames identify each block with one group. -/
def FramedDiag {B : Type u} {J : B → Type v} {S : B → Type w}
    (old : (b : B) → J b → S b → S b) (h : Product J S) : Prop :=
  ∀ b i j, old b i (h b i) = old b j (h b j)

/-- A pointwise inner discrepancy relative to one map per block suffices to conjugate all
    old diagonal equalities to literal equalities. No choice operator selects conjugators. -/
theorem outer_frames_give_gauge {B : Type u} {J : B → Type v} {S : B → Type w}
    [∀ b, GroupOps (S b)] [∀ b, DecidableEq (S b)]
    (entries : (b : B) → List (S b)) (covers : ∀ b (s : S b), s ∈ entries b)
    (old : (b : B) → J b → S b → S b) (common : (b : B) → S b → S b)
    (injective : ∀ b x y, common b x = common b y → x = y)
    (outer : ∀ b i, ∃ g : S b, ∀ x, old b i x = common b (conj g x)) :
    ∃ g : Product J S, ∀ h, FramedDiag old h ↔ Diag (conj g h) := by
  let check := fun b (i : J b) (g : S b) =>
    AllIn (fun x => old b i x = common b (conj g x)) (entries b)
  have test (b) (i : J b) : ∃ g, g ∈ entries b ∧ check b i g := by
    obtain ⟨g, hg⟩ := outer b i
    exact ⟨g, covers b g, (allIn_iff _ _).mpr (fun x _ => hg x)⟩
  let witness := fun b (i : J b) => firstWitness (check b i) (entries b) (test b i)
  let g : Product J S := fun b i => (witness b i).val
  have eqn (b) (i : J b) (x : S b) : old b i x = common b (conj (g b i) x) :=
    (allIn_iff _ _).mp (witness b i).property x (covers b x)
  refine ⟨g, fun h => ⟨?_, ?_⟩⟩
  · intro hh b i j
    apply injective b
    exact (eqn b i _).symm.trans ((hh b i j).trans (eqn b j _))
  · intro hh b i j
    exact (eqn b i _).trans ((congrArg (common b) (hh b i j)).trans (eqn b j _).symm)

/-- Entire local bridge: outer frame agreement produces exactly one point realizing
    the prescribed diagonal product, from one actual point with the old stabilizer. -/
theorem unique_point_of_outer_frames {B : Type u} [DecidableEq B]
    {J : B → Type v} {S : B → Type w} [∀ b, GroupOps (S b)] [∀ b, DecidableEq (S b)]
    (centerless : ∀ b, Centerless (S b)) (entries : (b : B) → List (S b))
    (covers : ∀ b (s : S b), s ∈ entries b)
    {X : Type t} (A : Action (Product J S) X)
    (transitive : ∀ x y : X, ∃ g, A.act g x = y)
    (old : (b : B) → J b → S b → S b) (common : (b : B) → S b → S b)
    (injective : ∀ b x y, common b x = common b y → x = y)
    (outer : ∀ b i, ∃ g : S b, ∀ x, old b i x = common b (conj g x))
    (realizable : ∃ x : X, Matches A (FramedDiag old) x) :
    ∃ x : X, Matches A Diag x ∧ ∀ y, Matches A Diag y → x = y := by
  obtain ⟨x, mx⟩ := realizable
  obtain ⟨g, gauge⟩ := outer_frames_give_gauge entries covers old common injective outer
  have m := realization_by_conjugacy A Diag x g (fun h => (mx h).symm.trans (gauge h))
  exact ⟨A.act g x, m, fun _ my => unique_realization A transitive Diag
    (fun k => (block_normalizer centerless k).mp) m my⟩

/-- A projection of an equivariant orbit quotient carries the uniquely prescribed
    point to the uniquely prescribed point if it maps the prescribed stabilizers onto. -/
theorem restriction_coherence {G : Type u} {K : Type v} {X : Type w} {Y : Type t}
    [GroupOps G] [GroupOps K] (A : Action G X) (D : Action K Y) (f : Hom G K)
    (onto : ∀ k, ∃ g, f.map g = k) (r : X → Y)
    (equivariant : ∀ g x, r (A.act g x) = D.act (f.map g) (r x))
    (fiber : ∀ x z, r x = r z → ∃ c, f.map c = unit ∧ A.act c x = z)
    (transitive : ∀ x y : Y, ∃ k, D.act k x = y) (H : G → Prop) (L : K → Prop)
    (image : ∀ k, L k ↔ ∃ g, f.map g = k ∧ H g) (selfNormal : ∀ k, ConjInto L k → L k)
    {x : X} {y : Y} (mx : Matches A H x) (my : Matches D L y) : r x = y := by
  apply unique_realization D transitive L selfNormal _ my
  intro k
  rw [image, fixed_iff_fixed_lift A D f onto r equivariant fiber]
  constructor
  · rintro ⟨g, e, hg⟩; exact ⟨g, e, (mx g).mp hg⟩
  · rintro ⟨g, e, hg⟩; exact ⟨g, e, (mx g).mpr hg⟩

/-- Coordinate restriction can drop whole blocks, modeled by an empty retained fiber. -/
def restriction {B : Type u} {J J' : B → Type v} {S : B → Type w} [∀ b, GroupOps (S b)]
    (includeAt : (b : B) → J' b → J b) : Hom (Product J S) (Product J' S) where
  map x := fun b j => x b (includeAt b j)
  mapMul _ _ := rfl
  mapInv _ := rfl

/-- `sample` may be none exactly at an empty retained block; on a finite coordinate
    set it can always be computed as the head of its retained coordinate list. -/
theorem restriction_diagonal_image {B : Type u} {J J' : B → Type v} {S : B → Type w}
    [∀ b, GroupOps (S b)] (includeAt : (b : B) → J' b → J b)
    (sample : (b : B) → Option (J' b)) (empty : ∀ b, sample b = none → J' b → False)
    (k : Product J' S) : Diag k ↔ ∃ g, (restriction includeAt).map g = k ∧ Diag g := by
  constructor
  · intro dk
    let value : (b : B) → S b := fun b => match sample b with
      | none => unit
      | some j => k b j
    refine ⟨fun b _ => value b, ?_, fun _ _ _ => rfl⟩
    funext b j
    change value b = k b j
    cases e : sample b with
    | none => exact False.elim (empty b e j)
    | some j' => simpa [value, e] using dk b j' j
  · rintro ⟨g, rfl, dg⟩
    exact fun b i j => dg b (includeAt b i) (includeAt b j)

/-- A partial inverse for the coordinate inclusions, computed by finite index search
    in the intended application, gives surjectivity on the whole ambient products. -/
theorem restriction_onto {B : Type u} {J J' : B → Type v} {S : B → Type w}
    [∀ b, GroupOps (S b)] (includeAt : (b : B) → J' b → J b)
    (lookup : (b : B) → J b → Option (J' b))
    (hit : ∀ b j, lookup b (includeAt b j) = some j)
    (k : Product J' S) : ∃ g, (restriction includeAt).map g = k := by
  refine ⟨fun b i => match lookup b i with | none => unit | some j => k b j, ?_⟩
  funext b j
  simp only [restriction, hit]

#print axioms graph_normalizer
#print axioms block_normalizer
#print axioms outer_frames_give_gauge
#print axioms unique_point_of_outer_frames
#print axioms fixed_iff_fixed_lift
#print axioms restriction_diagonal_image
#print axioms restriction_onto
#print axioms restriction_coherence

structure Frame (S : Type u) (G : Type v) [GroupOps S] [GroupOps G] extends Hom S G where
  unmap : G → S
  unmapMap (s : S) : unmap (map s) = s
  mapUnmap (g : G) : map (unmap g) = g

/-- If the old transfer differs from the prescribed coordinate transfer by an inner
    automorphism in the target, expressing it in the two chosen frames makes it inner. -/
theorem outer_class_in_frames {S : Type u} {G : Type v} {K : Type w}
    [GroupOps S] [GroupOps G] [GroupOps K] (u : Frame S G) (v : Frame S K) (transfer : G → K)
    (sameOuter : ∃ k, ∀ x, transfer (u.map x) = conj k (v.map x)) :
    ∃ c : S, ∀ x, v.unmap (transfer (u.map x)) = conj c x := by
  obtain ⟨k, hk⟩ := sameOuter
  refine ⟨v.unmap k, fun x => ?_⟩
  calc
    v.unmap (transfer (u.map x)) = v.unmap (conj k (v.map x)) := congrArg v.unmap (hk x)
    _ = v.unmap (v.map (conj (v.unmap k) x)) := by rw [v.toHom.mapConj, v.mapUnmap]
    _ = conj (v.unmap k) x := v.unmapMap _

def LinkDiag {B : Type u} {J : B → Type v} {S : B → Type w}
    (link : (b : B) → J b → J b → S b → S b) (h : Product J S) : Prop :=
  ∀ b i j, link b i j (h b i) = h b j

/-- At one finite stage the links to a locally chosen anchor encode all pairwise links.
    No representative is chosen in any global equivalence class. -/
theorem links_to_anchor {B : Type u} {J : B → Type v} {S : B → Type w}
    (anchor : ∀ b, J b) (link : (b : B) → J b → J b → S b → S b)
    (idLink : ∀ b i x, link b i i x = x)
    (composeLink : ∀ b i j k x, link b j k (link b i j x) = link b i k x)
    (h : Product J S) :
    LinkDiag link h ↔ FramedDiag (fun b i => link b i (anchor b)) h := by
  constructor
  · intro hl b i j
    exact (hl b i (anchor b)).trans (hl b j (anchor b)).symm
  · intro hf b i j
    have e := congrArg (link b (anchor b) j) (hf b i j)
    simpa only [composeLink, idLink] using e

/-- Pairwise outer agreement, in the prescribed coordinate frames, implies a unique
    point with the prescribed stabilizer. Only the reference point/frames at this
    stage are supplied, not a compatible family of points or conjugators. -/
theorem unique_point_of_pairwise_outer {B : Type u} [DecidableEq B]
    {J : B → Type v} {S : B → Type w} [∀ b, GroupOps (S b)] [∀ b, DecidableEq (S b)]
    (centerless : ∀ b, Centerless (S b)) (entries : (b : B) → List (S b))
    (covers : ∀ b (s : S b), s ∈ entries b)
    {X : Type t} (A : Action (Product J S) X)
    (transitive : ∀ x y : X, ∃ g, A.act g x = y)
    (anchor : ∀ b, J b) (link : (b : B) → J b → J b → S b → S b)
    (idLink : ∀ b i x, link b i i x = x)
    (composeLink : ∀ b i j k x, link b j k (link b i j x) = link b i k x)
    (pairOuter : ∀ b i j, ∃ g : S b, ∀ x, link b i j x = conj g x)
    (actual : ∃ x : X, Matches A (LinkDiag link) x) :
    ∃ x : X, Matches A Diag x ∧ ∀ y, Matches A Diag y → x = y := by
  obtain ⟨x, mx⟩ := actual
  apply unique_point_of_outer_frames centerless entries covers A transitive
    (fun b i => link b i (anchor b)) (fun _ a => a) (fun _ _ _ e => e)
    (fun b i => pairOuter b i (anchor b))
  exact ⟨x, fun h => (links_to_anchor anchor link idLink composeLink h).symm.trans (mx h)⟩

/-- Coherence specialized to coordinate projections of principal block diagonals.
    Empty retained blocks are explicitly allowed by sample/lookup. -/
theorem diagonal_points_restrict {B : Type u} [DecidableEq B]
    {J J' : B → Type v} {S : B → Type w} [∀ b, GroupOps (S b)]
    (centerless : ∀ b, Centerless (S b)) (includeAt : (b : B) → J' b → J b)
    (lookup : (b : B) → J b → Option (J' b)) (hit : ∀ b j, lookup b (includeAt b j) = some j)
    (sample : (b : B) → Option (J' b)) (empty : ∀ b, sample b = none → J' b → False)
    {X Y : Type t} (A : Action (Product J S) X) (D : Action (Product J' S) Y) (r : X → Y)
    (equivariant : ∀ g x, r (A.act g x) = D.act ((restriction includeAt).map g) (r x))
    (fiber : ∀ x z, r x = r z → ∃ c, (restriction includeAt).map c = unit ∧ A.act c x = z)
    (transitive : ∀ x y : Y, ∃ k, D.act k x = y) {x : X} {y : Y}
    (mx : Matches A Diag x) (my : Matches D Diag y) : r x = y :=
  restriction_coherence A D (restriction includeAt) (restriction_onto includeAt lookup hit)
    r equivariant fiber transitive Diag Diag (restriction_diagonal_image includeAt sample empty)
    (fun k => (block_normalizer centerless k).mp) mx my

#print axioms outer_class_in_frames
#print axioms links_to_anchor
#print axioms unique_point_of_pairwise_outer
#print axioms diagonal_points_restrict

/-- One linked class; F a is the set of outer frames at its coordinate a. -/
structure Transport {I : Type u} (F : I → Type v) where
  move : (a b : I) → F a → F b
  same : ∀ a x, move a a x = x
  compose : ∀ a b c x, move b c (move a b x) = move a c x

namespace Transport
variable {I : Type u} {F : I → Type v}
def Related (T : Transport F) (x y : Sigma F) : Prop := T.move x.1 y.1 x.2 = y.2
def Labels (T : Transport F) := Quot (Related T)

/-- Map from any one fiber to the quotient, which itself needs no chosen coordinate. -/
def code (T : Transport F) (a : I) (x : F a) : Labels T := Quot.mk _ ⟨a, x⟩

/-- Evaluation in a specified fiber requires no selection of a representative. -/
def value (T : Transport F) (a : I) : Labels T → F a :=
  Quot.lift (fun x : Sigma F => T.move x.1 a x.2) (by
    intro x y h
    change T.move x.1 y.1 x.2 = y.2 at h
    exact ((T.compose x.1 y.1 a x.2).symm).trans (congrArg (T.move y.1 a) h))

theorem value_code (T : Transport F) (a : I) (x : F a) : T.value a (T.code a x) = x :=
  T.same a x

theorem code_value (T : Transport F) (a : I) (z : Labels T) : T.code a (T.value a z) = z := by
  refine Quot.inductionOn z ?_
  intro x
  apply Eq.symm
  apply Quot.sound
  rfl

/-- One quotient label yields a coherent family in its whole linked class. -/
theorem value_coherent (T : Transport F) (z : Labels T) (a b : I) :
    T.move a b (T.value a z) = T.value b z := by
  refine Quot.inductionOn z ?_
  exact fun x => T.compose x.1 a b x.2

/-- Finiteness of one fiber gives finiteness of the quotient within a single class. -/
theorem covers_labels (T : Transport F) (a : I) (items : List (F a))
    (covers : ∀ x, x ∈ items) (z : Labels T) : z ∈ items.map (T.code a) := by
  rw [← T.code_value a z]
  exact List.mem_map_of_mem (covers _)
end Transport

#print axioms Transport.value_code
#print axioms Transport.code_value
#print axioms Transport.value_coherent
#print axioms Transport.covers_labels

section PairData
variable {G : Type u} {K : Type v} {X : Type w} [GroupOps G] [GroupOps K]

theorem inv_product (a b : G) : ⁻(a ⋆ b) = (⁻b) ⋆ (⁻a) := by
  have h : (a ⋆ b) ⋆ ((⁻b) ⋆ (⁻a)) = unit := by
    rw [GroupOps.assoc, ← GroupOps.assoc b, GroupOps.mul_inv, GroupOps.one_mul, GroupOps.mul_inv]
  calc
    ⁻(a ⋆ b) = (⁻(a ⋆ b)) ⋆ ((a ⋆ b) ⋆ ((⁻b) ⋆ (⁻a))) := by rw [h, GroupOps.mul_one]
    _ = (⁻b) ⋆ (⁻a) := inv_left _ _

theorem conjugate_comp (a b x : G) : conj a (conj b x) = conj (a ⋆ b) x := by
  simp only [conj, inv_product, GroupOps.assoc]

/-- In a transitive pair action, the graph isomorphisms occurring as point stabilizers
    actually belong to one outer class. The coordinate on which the inner automorphism
    acts is the target. -/
theorem stabilizer_graphs_same_outer (A : Action (G × K) X)
    (transitive : ∀ x y : X, ∃ g, A.act g x = y) (f f' : Hom G K) {x y : X}
    (old : Matches A (fun pair => f.map pair.1 = pair.2) x)
    (new : Matches A (fun pair => f'.map pair.1 = pair.2) y) :
    ∃ k : K, ∀ a, f'.map a = conj k (f.map a) := by
  obtain ⟨p, hp⟩ := transitive x y
  refine ⟨p.2 ⋆ (⁻(f.map p.1)), fun a => ?_⟩
  obtain ⟨b, rfl⟩ := conj_surj p.1 a
  have e := (A.transport_fix p (b, f.map b) x).mpr ((old (b, f.map b)).mp rfl)
  rw [hp] at e
  have h := (new _).mpr e
  change f'.map (conj p.1 b) = conj p.2 (f.map b) at h
  rw [h, f.mapConj, conjugate_comp, GroupOps.assoc, GroupOps.inv_mul, GroupOps.mul_one]

/-- Conversely every target-inner twist is realized by translating the source point.
    This together with graph_normalizer gives exactly one point per such isomorphism
    when the action is transitive and the homomorphism is surjective to a centerless target. -/
theorem realizes_every_inner_twist (A : Action (G × K) X) (f : Hom G K) {x : X}
    (old : Matches A (fun pair => f.map pair.1 = pair.2) x) (k : K) :
    Matches A (fun pair => conj k (f.map pair.1) = pair.2) (A.act (unit,k) x) := by
  apply realization_by_conjugacy
  intro h
  rw [← old h]
  change f.map h.1 = h.2 ↔ conj k (f.map (conj unit h.1)) = conj k h.2
  have oid : ⁻(unit : G) = unit := by
    have hi := GroupOps.inv_mul (unit : G)
    rwa [GroupOps.mul_one] at hi
  have cu : conj unit h.1 = h.1 := by simp only [conj, oid, GroupOps.mul_one, GroupOps.one_mul]
  rw [cu]
  constructor
  · exact congrArg (conj k)
  · intro eqn
    have he := congrArg (fun z => ((⁻k) ⋆ z) ⋆ k) eqn
    simpa only [conj, inv_left, GroupOps.assoc, GroupOps.inv_mul, GroupOps.mul_one] using he
end PairData

/-- Actual triple stabilizer elements witness compatibility of its pair graphs.
    Only surjectivity of the first projection is needed. -/
theorem triple_graphs_compose {G : Type u} {K : Type v} {M : Type w}
    (H : G → K → M → Prop) (leftOnto : ∀ g, ∃ k m, H g k m)
    (ab : G → K) (bc : K → M) (ac : G → M)
    (gab : ∀ g k m, H g k m → ab g = k) (gbc : ∀ g k m, H g k m → bc k = m)
    (gac : ∀ g k m, H g k m → ac g = m) (g : G) : bc (ab g) = ac g := by
  obtain ⟨k, m, h⟩ := leftOnto g
  rw [gab g k m h, gbc g k m h, gac g k m h]

#print axioms stabilizer_graphs_same_outer
#print axioms realizes_every_inner_twist
#print axioms triple_graphs_compose

end Diagonals
