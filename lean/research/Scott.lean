import Diagonals

namespace Scott
open Diagonals
universe u v w

def Onto {G : Type u} {S : Type v} (f : G → S) := ∀ s, ∃ g, f g = s
def OneToOne {G : Type u} {S : Type v} (f : G → S) := ∀ x y, f x = f y → x = y

/-- A subgroup given by its element predicate. -/
structure IsSub {G : Type u} [GroupOps G] (N : G → Prop) : Prop where
  idMem : N unit
  mulMem : ∀ {x y}, N x → N y → N (x ⋆ y)
  invMem : ∀ {x}, N x → N (⁻x)

def Normal {G : Type u} [GroupOps G] (N : G → Prop) :=
  ∀ g x, N x → N (conj g x)

/-- The normal-subgroup property of a simple group. Nontriviality (or
    noncommutativity) is stated separately where it is used. -/
def Simple (G : Type u) [GroupOps G] :=
  ∀ N : G → Prop, IsSub N → Normal N →
    (∀ x, N x → x = unit) ∨ (∀ x, N x)

def Nonabelian (G : Type u) [GroupOps G] := ∃ a b : G, a ⋆ b ≠ b ⋆ a

theorem idInv {G : Type u} [GroupOps G] : ⁻(unit : G) = unit := by
  have h := GroupOps.inv_mul (unit : G)
  rwa [GroupOps.mul_one] at h

theorem map_id {G : Type u} {S : Type v} [GroupOps G] [GroupOps S] (f : Hom G S) :
    f.map unit = unit := by
  have e : f.map (unit : G) = f.map unit ⋆ f.map unit := by
    simpa only [GroupOps.one_mul] using f.mapMul (unit : G) unit
  have h := congrArg (fun x => (⁻(f.map unit)) ⋆ x) e
  simpa only [GroupOps.inv_mul, inv_left] using h.symm

theorem div_left_eq {G : Type u} [GroupOps G] (a b : G) (h : (⁻a) ⋆ b = unit) : a = b := by
  have e := congrArg (fun x => a ⋆ x) h
  simpa only [inv_right, GroupOps.mul_one] using e.symm

/-- A subgroup of a binary product, expressed as a relation. -/
structure RelSub {P : Type u} {S : Type v} [GroupOps P] [GroupOps S]
    (R : P → S → Prop) : Prop where
  idMem : R unit unit
  mulMem : ∀ {p p' s s'}, R p s → R p' s' → R (p ⋆ p') (s ⋆ s')
  invMem : ∀ {p s}, R p s → R (⁻p) (⁻s)

namespace RelSub
variable {P : Type u} {S : Type v} [GroupOps P] [GroupOps S] {R : P → S → Prop}
theorem conjugate (r : RelSub R) {p q s t} (rp : R p s) (rq : R q t) :
    R (conj p q) (conj s t) := r.mulMem rp (r.mulMem rq (r.invMem rp))

theorem kerSub (r : RelSub R) : IsSub (fun s => R unit s) where
  idMem := r.idMem
  mulMem := fun hx hy => by simpa only [GroupOps.one_mul] using r.mulMem hx hy
  invMem := fun hx => by simpa only [idInv] using r.invMem hx

theorem kerNormal (r : RelSub R) (rightOn : ∀ s, ∃ p, R p s) :
    Normal (fun s => R unit s) := by
  intro t s hs
  obtain ⟨p, hp⟩ := rightOn t
  have h := r.conjugate hp hs
  simpa only [conj, GroupOps.one_mul, GroupOps.mul_inv] using h

theorem fibers_unique (r : RelSub R) (trivial : ∀ s, R unit s → s = unit)
    {p s t} (hs : R p s) (ht : R p t) : s = t := by
  apply div_left_eq
  apply trivial
  simpa only [GroupOps.inv_mul] using r.mulMem (r.invMem hs) ht

theorem full_of_kernel (r : RelSub R) (leftOn : ∀ p, ∃ s, R p s)
    (full : ∀ t, R unit t) : ∀ p t, R p t := by
  intro p t
  obtain ⟨s, hs⟩ := leftOn p
  simpa only [GroupOps.mul_one, inv_right] using r.mulMem hs (full ((⁻s) ⋆ t))

/-- Binary induction step: a subdirect relation over a simple target is the
    entire product or the graph of a surjective homomorphism. Only the target is
    searched, using an explicit finite list and decidable membership. -/
theorem full_or_graph (r : RelSub R) (simple : Simple S)
    (leftOn : ∀ p, ∃ s, R p s) (rightOn : ∀ s, ∃ p, R p s)
    [∀ p s, Decidable (R p s)] (entries : List S) (covers : ∀ s, s ∈ entries) :
    (∀ p s, R p s) ∨
    (∃ f : Hom P S, Onto f.map ∧ ∀ p s, R p s ↔ f.map p = s) := by
  cases simple _ r.kerSub (r.kerNormal rightOn) with
  | inl trivial =>
    right
    let selected := fun p => firstWitness (R p) entries (by
      obtain ⟨s, h⟩ := leftOn p
      exact ⟨s, covers s, h⟩)
    let f : Hom P S := {
      map := fun p => (selected p).val
      mapMul := fun p q => r.fibers_unique trivial (selected (p ⋆ q)).property
        (r.mulMem (selected p).property (selected q).property)
      mapInv := fun p => r.fibers_unique trivial (selected (⁻p)).property
        (r.invMem (selected p).property) }
    have mem (p) : R p (f.map p) := (selected p).property
    refine ⟨f, ?_, ?_⟩
    · intro s
      obtain ⟨p, hp⟩ := rightOn s
      exact ⟨p, r.fibers_unique trivial (mem p) hp⟩
    · intro p s
      exact ⟨r.fibers_unique trivial (mem p), fun e => e ▸ mem p⟩
  | inr full => exact Or.inl (r.full_of_kernel leftOn full)
end RelSub

#print axioms RelSub.full_or_graph

section Product
variable {I : Type u} [DecidableEq I] {A : I → Type v} [∀ i, GroupOps (A i)]

/-- Insert an element of one factor, with identity at all other coordinates. -/
def spike (i : I) (a : A i) : (j : I) → A j :=
  fun j => if e : i = j then e ▸ a else unit

@[simp] theorem spike_self (i : I) (a : A i) : spike i a i = a := by simp [spike]
theorem spike_other {i j : I} (h : i ≠ j) (a : A i) : spike i a j = unit := by
  simp [spike, h]

theorem spike_unit (i : I) : spike i (unit : A i) = unit := by
  funext j
  by_cases e : i = j
  · subst j; exact spike_self _ _
  · exact spike_other e _

def includeFactor (i : I) : Hom (A i) ((j : I) → A j) where
  map := spike i
  mapMul a b := by
    funext j
    change spike i (a ⋆ b) j = spike i a j ⋆ spike i b j
    by_cases e : i = j
    · subst j; simp only [spike_self]
    · simp only [spike_other e, GroupOps.one_mul]
  mapInv a := by
    funext j
    change spike i (⁻a) j = ⁻(spike i a j)
    by_cases e : i = j
    · subst j; simp only [spike_self]
    · simp only [spike_other e, idInv]

theorem commute_spikes {i j : I} (ij : i ≠ j) (a : A i) (b : A j) :
    spike i a ⋆ spike j b = spike j b ⋆ spike i a := by
  funext k
  change spike i a k ⋆ spike j b k = spike j b k ⋆ spike i a k
  by_cases e : i = k
  · subst k; simp only [spike_other (Ne.symm ij), GroupOps.one_mul, GroupOps.mul_one]
  · simp only [spike_other e, GroupOps.one_mul, GroupOps.mul_one]

theorem conjugate_spike (x : (i : I) → A i) (i : I) (a : A i) :
    conj x (spike i a) = spike i (conj (x i) a) := by
  funext j
  change conj (x j) (spike i a j) = spike i (conj (x i) a) j
  by_cases e : i = j
  · subst j; simp only [spike_self]
  · simp only [spike_other e, conj, GroupOps.one_mul, GroupOps.mul_inv]

def eraseCoord (x : (i : I) → A i) (i j : I) : A j := if j = i then unit else x j

theorem split_spike (x : (i : I) → A i) (i : I) :
    x = spike i (x i) ⋆ eraseCoord x i := by
  funext j
  change x j = spike i (x i) j ⋆ eraseCoord x i j
  by_cases e : i = j
  · subst j; simp only [spike_self, eraseCoord, ite_true, GroupOps.mul_one]
  · simp only [spike_other e, eraseCoord, ite_eq_right (Ne.symm e), GroupOps.one_mul]

variable {S : Type w} [GroupOps S]

def coordHom (f : Hom ((j : I) → A j) S) (i : I) : Hom (A i) S where
  map a := f.map (spike i a)
  mapMul a b := by rw [← f.mapMul]; exact congrArg f.map ((includeFactor i).mapMul a b)
  mapInv a := by rw [← f.mapInv]; exact congrArg f.map ((includeFactor i).mapInv a)

def Range {G : Type u} {K : Type v} (f : G → K) (k : K) := ∃ g, f g = k

theorem rangeSub {G : Type u} {K : Type v} [GroupOps G] [GroupOps K] (f : Hom G K) :
    IsSub (Range f.map) where
  idMem := ⟨unit, map_id f⟩
  mulMem := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a ⋆ b, f.mapMul _ _⟩
  invMem := by rintro _ ⟨a,rfl⟩; exact ⟨⁻a, f.mapInv _⟩

theorem coord_range_normal (f : Hom ((j : I) → A j) S) (surj : Onto f.map) (i : I) :
    Normal (Range (coordHom f i).map) := by
  rintro t _ ⟨a,rfl⟩
  obtain ⟨x,rfl⟩ := surj t
  refine ⟨conj (x i) a, ?_⟩
  change f.map (spike i (conj (x i) a)) = conj (f.map x) (f.map (spike i a))
  rw [← conjugate_spike, f.mapConj]

theorem coord_dichotomy (f : Hom ((j : I) → A j) S) (surj : Onto f.map) (simple : Simple S)
    (i : I) : (∀ a : A i, (coordHom f i).map a = unit) ∨ Onto (coordHom f i).map := by
  cases simple _ (rangeSub (coordHom f i)) (coord_range_normal f surj i) with
  | inl trivial => exact Or.inl (fun a => trivial _ ⟨a,rfl⟩)
  | inr full => exact Or.inr full

theorem coord_onto_unique (f : Hom ((j : I) → A j) S) (na : Nonabelian S)
    {i j : I} (onto_i : Onto (coordHom f i).map) (onto_j : Onto (coordHom f j).map) : i = j := by
  by_cases e : i = j
  · exact e
  · obtain ⟨s,t,ne⟩ := na
    obtain ⟨a,rfl⟩ := onto_i s
    obtain ⟨b,rfl⟩ := onto_j t
    apply False.elim
    apply ne
    change f.map (spike i a) ⋆ f.map (spike j b) = f.map (spike j b) ⋆ f.map (spike i a)
    rw [← f.mapMul, ← f.mapMul, commute_spikes e a b]

/-- Finite generation by the individual coordinates, proved by peeling off a
    spike. The input list is the support bound; no separate product-generation
    premise or enumeration of any of the individual groups is used. -/
theorem product_vanish (f : Hom ((j : I) → A j) S) (l : List I) (x : (j : I) → A j)
    (supported : ∀ j, j ∉ l → x j = unit)
    (vanish : ∀ j, f.map (spike j (x j)) = unit) : f.map x = unit := by
  induction l generalizing x with
  | nil =>
    have e : x = unit := funext fun j => supported j (fun h => nomatch h)
    rw [e, map_id]
  | cons i l ih =>
    have rest : f.map (eraseCoord x i) = unit := by
      apply ih
      · intro j hj
        by_cases e : j = i
        · simp [eraseCoord, e]
        · have h : j ∉ i::l := by
            intro mem
            cases mem with
            | head => exact e rfl
            | tail _ mem => exact hj mem
          simpa [eraseCoord, e] using supported j h
      · intro j
        by_cases e : j = i
        · subst j; simp only [eraseCoord, ite_true, spike_unit, map_id]
        · simpa [eraseCoord, e] using vanish j
    calc
      f.map x = f.map (spike i (x i) ⋆ eraseCoord x i) := congrArg _ (split_spike x i)
      _ = unit := by rw [f.mapMul, vanish i, rest, GroupOps.one_mul]

theorem search_coordinate (f : Hom ((j : I) → A j) S) (surj : Onto f.map) (simple : Simple S)
    (l : List I) : (∃ i, Onto (coordHom f i).map) ∨
       (∀ i, i ∈ l → ∀ a, (coordHom f i).map a = unit) := by
  induction l with
  | nil => exact Or.inr (fun _ h => nomatch h)
  | cons i l ih =>
    cases coord_dichotomy f surj simple i with
    | inr hi => exact Or.inl ⟨i,hi⟩
    | inl hi =>
      cases ih with
      | inl q => exact Or.inl q
      | inr h =>
        right
        intro j hj
        cases hj with
        | head => exact hi
        | tail _ mem => exact h j mem

/-- Every epimorphism from a finite product of arbitrary groups onto a
    nonabelian simple group factors through its one and only active coordinate. -/
theorem one_coordinate (f : Hom ((j : I) → A j) S) (surj : Onto f.map)
    (simple : Simple S) (na : Nonabelian S) (coords : List I) (covers : ∀ i, i ∈ coords) :
    ∃ i, Onto (coordHom f i).map ∧
      (∀ x, f.map x = (coordHom f i).map (x i)) ∧
      (∀ j, Onto (coordHom f j).map → j = i) ∧
      (∀ j, j ≠ i → ∀ a, (coordHom f j).map a = unit) := by
  have noneMissing (x : (j : I) → A j) : ∀ j, j ∉ coords → x j = unit :=
    fun j no => False.elim (no (covers j))
  cases search_coordinate f surj simple coords with
  | inr allTrivial =>
    have allId (s : S) : s = unit := by
      obtain ⟨x,rfl⟩ := surj s
      exact product_vanish f coords x (noneMissing x) (fun j => allTrivial j (covers j) _)
    obtain ⟨a,b,ne⟩ := na
    exact False.elim (ne (by rw [allId a, allId b]))
  | inl active =>
    obtain ⟨i,hi⟩ := active
    have uniq (j) (hj : Onto (coordHom f j).map) : j = i := coord_onto_unique f na hj hi
    have off (j) (ne : j ≠ i) : ∀ a, (coordHom f j).map a = unit := by
      cases coord_dichotomy f surj simple j with
      | inl h => exact h
      | inr h => exact False.elim (ne (uniq j h))
    refine ⟨i,hi,?_,uniq,off⟩
    intro x
    have rest : f.map (eraseCoord x i) = unit := by
      apply product_vanish f coords _ (noneMissing _)
      intro j
      by_cases e : j = i
      · subst j; simp only [eraseCoord, ite_true, spike_unit, map_id]
      · exact off j e _
    calc
      f.map x = f.map (spike i (x i) ⋆ eraseCoord x i) := congrArg _ (split_spike x i)
      _ = (coordHom f i).map (x i) := by rw [f.mapMul, rest, GroupOps.mul_one]; rfl
end Product

#print axioms one_coordinate

section Kernel
variable {G : Type u} {S : Type v} [GroupOps G] [GroupOps S]

def Ker (f : Hom G S) (x : G) := f.map x = unit
theorem ker_sub (f : Hom G S) : IsSub (Ker f) where
  idMem := map_id f
  mulMem := by
    intro x y hx hy
    change f.map _ = unit
    rw [f.mapMul, show f.map x = unit from hx, show f.map y = unit from hy, GroupOps.one_mul]
  invMem := by
    intro x hx
    change f.map _ = unit
    rw [f.mapInv, show f.map x = unit from hx, idInv]

theorem ker_normal (f : Hom G S) : Normal (Ker f) := by
  intro g x hx
  change f.map _ = unit
  rw [f.mapConj, show f.map x = unit from hx]
  simp only [conj, GroupOps.one_mul, GroupOps.mul_inv]

theorem simple_epi_injective (f : Hom G S) (simple : Simple G) (onto : Onto f.map)
    (na : Nonabelian S) : OneToOne f.map := by
  cases simple _ (ker_sub f) (ker_normal f) with
  | inl trivial =>
    intro x y xy
    apply div_left_eq
    apply trivial
    change f.map _ = unit
    rw [f.mapMul, f.mapInv, xy, GroupOps.inv_mul]
  | inr full =>
    have allId (s : S) : s = unit := by
      obtain ⟨g,rfl⟩ := onto s
      exact full g
    obtain ⟨a,b,ne⟩ := na
    exact False.elim (ne (by rw [allId a, allId b]))

/-- The inverse is found by finite search instead of using choice on the fibers. -/
def finiteFrame (f : Hom G S) (onto : Onto f.map) (inj : OneToOne f.map)
    [DecidableEq S] (elements : List G) (covers : ∀ x, x ∈ elements) : Frame G S :=
  let pick := fun s => firstWitness (fun x => f.map x = s) elements (by
    obtain ⟨x,h⟩ := onto s
    exact ⟨x,covers x,h⟩)
  { toHom := f
    unmap := fun s => (pick s).val
    unmapMap := fun x => inj _ _ (pick _).property
    mapUnmap := fun s => (pick s).property }

end Kernel

/-- The full induction update over previously independent block parameters.
    In the graph branch the new coordinate is an ISOMORPHIC copy of one block
    coordinate, with uniqueness of the active source factor. -/
theorem full_or_link {I : Type u} [DecidableEq I] {A : I → Type v} [∀ i, GroupOps (A i)]
    {S : Type w} [GroupOps S] [DecidableEq S] (active : ∀ i, Simple (A i))
    (simple : Simple S) (na : Nonabelian S)
    (coords : List I) (coverI : ∀ i, i ∈ coords)
    (entries : (i : I) → List (A i)) (coverA : ∀ i a, a ∈ entries i)
    (elems : List S) (coverS : ∀ s, s ∈ elems)
    (R : ((j : I) → A j) → S → Prop) [∀ x s, Decidable (R x s)] (r : RelSub R)
    (leftOn : ∀ x, ∃ s, R x s) (rightOn : ∀ s, ∃ x, R x s) :
    (∀ x s, R x s) ∨
    (∃ i, ∃ t : Frame (A i) S, (∀ x s, R x s ↔ t.map (x i) = s) ∧
      ∀ j, (∃ q : Hom (A j) S, ∀ x s, R x s ↔ q.map (x j) = s) → j = i) := by
  cases r.full_or_graph simple leftOn rightOn elems coverS with
  | inl all => exact Or.inl all
  | inr graph =>
    obtain ⟨f, surj, eqn⟩ := graph
    obtain ⟨i,onto_i,fac,unique_i,_⟩ := one_coordinate f surj simple na coords coverI
    let t := finiteFrame (coordHom f i) onto_i
      (simple_epi_injective (coordHom f i) (active i) onto_i na) (entries i) (coverA i)
    refine Or.inr ⟨i,t,fun x s => (eqn x s).trans (by rw [fac x]; rfl),?_⟩
    rintro j ⟨q,hq⟩
    apply unique_i
    intro s
    obtain ⟨x,hx⟩ := rightOn s
    refine ⟨x j,?_⟩
    change f.map (spike j (x j)) = s
    apply (eqn _ s).mp
    apply (hq _ s).mpr
    rw [spike_self]
    exact (hq x s).mp hx

#print axioms simple_epi_injective
#print axioms full_or_link

/-- The ordinary ambient group carried by a subgroup predicate. -/
@[instance_reducible] def IsSub.ops {G : Type u} [GroupOps G] {N : G → Prop} (sub : IsSub N) : GroupOps {g // N g} where
  one := ⟨unit,sub.idMem⟩
  mul a b := ⟨a.val ⋆ b.val,sub.mulMem a.property b.property⟩
  inv a := ⟨⁻a.val,sub.invMem a.property⟩
  assoc a b c := Subtype.ext (GroupOps.assoc a.val b.val c.val)
  one_mul a := Subtype.ext (GroupOps.one_mul a.val)
  mul_one a := Subtype.ext (GroupOps.mul_one a.val)
  inv_mul a := Subtype.ext (GroupOps.inv_mul a.val)
  mul_inv a := Subtype.ext (GroupOps.mul_inv a.val)

namespace RelSub
variable {P : Type u} {S : Type v} [GroupOps P] [GroupOps S] {R : P → S → Prop}

theorem left_isSub (r : RelSub R) : IsSub (fun p => ∃ s, R p s) where
  idMem := ⟨unit,r.idMem⟩
  mulMem := by rintro _ _ ⟨s,hs⟩ ⟨t,ht⟩; exact ⟨s ⋆ t,r.mulMem hs ht⟩
  invMem := by rintro _ ⟨s,hs⟩; exact ⟨⁻s,r.invMem hs⟩

/-- The first projection can be proper in the originally specified ambient P.
    Its carrier and group operations are constructed from R itself. -/
theorem projected_full_or_graph (r : RelSub R) (simple : Simple S)
    (rightOn : ∀ s, ∃ p, R p s) [∀ p s, Decidable (R p s)]
    (entries : List S) (covers : ∀ s, s ∈ entries) :
    let _ : GroupOps {p // ∃ s, R p s} := r.left_isSub.ops
    (∀ p : {p // ∃ s, R p s}, ∀ s, R p.val s) ∨
    (∃ f : Hom {p // ∃ s, R p s} S, Onto f.map ∧ ∀ p s, R p.val s ↔ f.map p = s) := by
  let _ : GroupOps {p // ∃ s, R p s} := r.left_isSub.ops
  have rs : RelSub (fun (p : {p // ∃ s, R p s}) s => R p.val s) := {
    idMem := r.idMem
    mulMem := r.mulMem
    invMem := r.invMem }
  apply rs.full_or_graph simple (fun p => p.property) _ entries covers
  intro s
  obtain ⟨p,hp⟩ := rightOn s
  exact ⟨⟨p,s,hp⟩,hp⟩
end RelSub

/-- Nonabelian simplicity gives the centerlessness required in the earlier
    diagonal-normalizer proof. -/
theorem centerless_of_simple {G : Type u} [GroupOps G] (simple : Simple G)
    (na : Nonabelian G) : Centerless G := by
  let Z := fun a : G => ∀ x, a ⋆ x = x ⋆ a
  have sub : IsSub Z := {
    idMem := fun x => (GroupOps.one_mul x).trans (GroupOps.mul_one x).symm
    mulMem := by
      intro a b ha hb x
      calc
        (a ⋆ b) ⋆ x = a ⋆ (b ⋆ x) := GroupOps.assoc _ _ _
        _ = a ⋆ (x ⋆ b) := congrArg _ (hb x)
        _ = (a ⋆ x) ⋆ b := (GroupOps.assoc _ _ _).symm
        _ = (x ⋆ a) ⋆ b := congrArg (fun z => z ⋆ b) (ha x)
        _ = x ⋆ (a ⋆ b) := GroupOps.assoc _ _ _
    invMem := by
      intro a ha x
      have h : a ⋆ (x ⋆ (⁻a)) = x := by
        rw [← GroupOps.assoc,ha x,GroupOps.assoc,GroupOps.mul_inv,GroupOps.mul_one]
      have e := congrArg (fun z => (⁻a) ⋆ z) h
      simpa only [inv_left] using e.symm }
  have norm : Normal Z := by
    intro g z hz
    have e : conj g z = z := by
      rw [conj,← GroupOps.assoc,← hz g,GroupOps.assoc,GroupOps.mul_inv,GroupOps.mul_one]
    rwa [e]
  cases simple _ sub norm with
  | inl h => exact h
  | inr h =>
    obtain ⟨a,b,ne⟩ := na
    exact False.elim (ne (h a b))

#print axioms RelSub.projected_full_or_graph
#print axioms centerless_of_simple
end Scott
