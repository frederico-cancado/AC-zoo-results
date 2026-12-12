import Lean

/- Strict posets with specified carriers in one ambient type. Relations have no
   endpoints outside their carriers. No decidability of the relations is used. -/
namespace Locality

structure Side (α : Type) where
  dom : α → Prop
  lt : α → α → Prop
  src : ∀ {x y}, lt x y → dom x
  tgt : ∀ {x y}, lt x y → dom y
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  irrefl : ∀ {x}, ¬ lt x x

def Agree (a b : Side α) :=
  ∀ {x y}, a.dom x → b.dom x → a.dom y → b.dom y → (a.lt x y ↔ b.lt x y)

theorem agreeSwap {a b : Side α} (h : Agree a b) : Agree b a :=
  fun {_ _} bx ax by' ay => (h ax bx ay by').symm

inductive Path {α : Type} (edge : α → α → Prop) : α → α → Prop
  | one {x y} : edge x y → Path edge x y
  | snoc {x y z} : Path edge x y → edge y z → Path edge x z

theorem Path.append {edge : α → α → Prop} (p : Path edge x y)
    (q : Path edge y z) : Path edge x z := by
  induction q with
  | one e => exact .snoc p e
  | snoc _ e ih => exact .snoc ih e

theorem Path.mapEdges {e f : α → α → Prop} (h : ∀ {x y}, e x y → f x y)
    (p : Path e x y) : Path f x y := by
  induction p with
  | one k => exact .one (h k)
  | snoc _ k ih => exact .snoc ih (h k)

def Edge (a b : Side α) (x y : α) := a.lt x y ∨ b.lt x y

theorem pathSource {a b : Side α} (p : Path (Edge a b) x y) : a.dom x ∨ b.dom x := by
  induction p with
  | one e => exact e.elim (fun k => .inl (a.src k)) (fun k => .inr (b.src k))
  | snoc _ _ ih => exact ih

theorem pathTarget {a b : Side α} (p : Path (Edge a b) x y) : a.dom y ∨ b.dom y := by
  cases p with
  | one e => exact e.elim (fun k => .inl (a.tgt k)) (fun k => .inr (b.tgt k))
  | snoc _ e => exact e.elim (fun k => .inl (a.tgt k)) (fun k => .inr (b.tgt k))

/- Normal form for a path starting on the left. Its final segment on the right
   can be taken to be a single step starting at a common vertex. -/
def FromLeft (a b : Side α) (x y : α) :=
  a.lt x y ∨ ∃ c, a.dom c ∧ b.dom c ∧ (x = c ∨ a.lt x c) ∧ b.lt c y

theorem FromLeft.finish {a b : Side α} (h : Agree a b)
    (p : FromLeft a b x y) (ay : a.dom y) : a.lt x y := by
  rcases p with v | ⟨c, ac, bc, xc, cy⟩
  · exact v
  · have cy' := (h ac bc ay (b.tgt cy)).mpr cy
    rcases xc with eq | lt
    · cases eq
      exact cy'
    · exact a.trans lt cy'

theorem pathNormal {a b : Side α} (h : Agree a b) (p : Path (Edge a b) x y)
    (ax : a.dom x) : FromLeft a b x y := by
  induction p with
  | @one y edge =>
    rcases edge with l | r
    · exact Or.inl l
    · exact Or.inr ⟨x, ax, b.src r, .inl rfl, r⟩
  | @snoc y z _ edge ih =>
    have pre := ih
    rcases edge with l | r
    · exact Or.inl (a.trans (pre.finish h (a.src l)) l)
    · rcases pre with xy | ⟨c, ac, bc, xc, cy⟩
      · exact Or.inr ⟨y, a.tgt xy, b.src r, .inr xy, r⟩
      · exact Or.inr ⟨c, ac, bc, xc, b.trans cy r⟩

theorem inducedLeft {a b : Side α} (h : Agree a b) (ax : a.dom x) (ay : a.dom y) :
    Path (Edge a b) x y ↔ a.lt x y :=
  ⟨fun p => (pathNormal h p ax).finish h ay, fun e => .one (.inl e)⟩

theorem inducedRight {a b : Side α} (h : Agree a b) (bx : b.dom x) (by' : b.dom y) :
    Path (Edge a b) x y ↔ b.lt x y :=
  ⟨fun p => (inducedLeft (agreeSwap h) bx by').mp
    (p.mapEdges (fun k => k.elim Or.inr Or.inl)), fun e => .one (.inr e)⟩

def amalgam {a b : Side α} (h : Agree a b) : Side α where
  dom x := a.dom x ∨ b.dom x
  lt := Path (Edge a b)
  src := pathSource
  tgt := pathTarget
  trans := Path.append
  irrefl := fun p => (pathSource p).elim
    (fun ax => a.irrefl ((inducedLeft h ax ax).mp p))
    (fun bx => b.irrefl ((inducedRight h bx bx).mp p))

#print axioms inducedLeft
#print axioms inducedRight
#print axioms amalgam

end Locality

namespace Locality

/- Conditions allow finitely many Cohen bit prescriptions and an induced poset
   on their numerical support, with unused indices allowed in that domain. -/
structure Cond where
  order : Side Nat
  cap : Nat
  bounded : ∀ {i}, order.dom i → i < cap
  bit : Nat → Nat → Bool → Prop
  bitDom : ∀ {i k v}, bit i k v → order.dom i
  bitBound : ∀ {i k v}, bit i k v → k < cap
  uniqueBit : ∀ {i k a b}, bit i k a → bit i k b → a = b

def Strong (q p : Cond) :=
  (∀ {i}, p.order.dom i → q.order.dom i) ∧
  (∀ {i j}, p.order.dom i → p.order.dom j → (q.order.lt i j ↔ p.order.lt i j)) ∧
  (∀ {i k v}, p.bit i k v → q.bit i k v)

theorem strongRefl (p : Cond) : Strong p p :=
  ⟨fun h => h, fun _ _ => Iff.rfl, fun h => h⟩

theorem strongTrans {a b c : Cond} (ab : Strong a b) (bc : Strong b c) : Strong a c :=
  ⟨fun h => ab.1 (bc.1 h), fun x y => (ab.2.1 (bc.1 x) (bc.1 y)).trans (bc.2.1 x y),
   fun h => ab.2.2 (bc.2.2 h)⟩

def restrict (p : Cond) (s : Nat → Bool) : Cond where
  order := {
    dom := fun i => p.order.dom i ∧ s i = true
    lt := fun i j => p.order.lt i j ∧ s i = true ∧ s j = true
    src := fun h => ⟨p.order.src h.1, h.2.1⟩
    tgt := fun h => ⟨p.order.tgt h.1, h.2.2⟩
    trans := fun h k => ⟨p.order.trans h.1 k.1, h.2.1, k.2.2⟩
    irrefl := fun h => p.order.irrefl h.1 }
  cap := p.cap
  bounded := fun h => p.bounded h.1
  bit := fun i k v => p.bit i k v ∧ s i = true
  bitDom := fun h => ⟨p.bitDom h.1, h.2⟩
  bitBound := fun h => p.bitBound h.1
  uniqueBit := fun h k => p.uniqueBit h.1 k.1

theorem fullExtendsRestrict (p : Cond) (s : Nat → Bool) : Strong p (restrict p s) :=
  ⟨fun h => h.1, fun x y => ⟨fun h => ⟨h, x.2, y.2⟩, fun h => h.1⟩, fun h => h.1⟩

def BitsAgree (p r : Cond) := ∀ {i k a b}, p.bit i k a → r.bit i k b → a = b

def combine {p r : Cond} (hp : Agree p.order r.order) (hb : BitsAgree p r) : Cond where
  order := amalgam hp
  cap := p.cap + r.cap
  bounded := fun h => h.elim
    (fun l => Nat.lt_of_lt_of_le (p.bounded l) (Nat.le_add_right _ _))
    (fun r' => Nat.lt_of_lt_of_le (r.bounded r') (Nat.le_add_left _ _))
  bit i k v := p.bit i k v ∨ r.bit i k v
  bitDom := fun h => h.elim (fun l => Or.inl (p.bitDom l)) (fun r' => Or.inr (r.bitDom r'))
  bitBound := fun h => h.elim
    (fun l => Nat.lt_of_lt_of_le (p.bitBound l) (Nat.le_add_right _ _))
    (fun r' => Nat.lt_of_lt_of_le (r.bitBound r') (Nat.le_add_left _ _))
  uniqueBit := fun h j => h.elim
    (fun l => j.elim (p.uniqueBit l) (fun r' => hb l r'))
    (fun r' => j.elim (fun l => (hb l r').symm) (r.uniqueBit r'))

theorem combineExtends {p r : Cond} (hp : Agree p.order r.order) (hb : BitsAgree p r) :
    Strong (combine hp hb) p ∧ Strong (combine hp hb) r :=
  ⟨⟨fun h => Or.inl h, fun x y => inducedLeft hp x y, fun h => Or.inl h⟩,
   ⟨fun h => Or.inr h, fun x y => inducedRight hp x y, fun h => Or.inr h⟩⟩

/- The only reindexings needed are bounded-support involutions. -/
structure Involution where
  act : Nat → Nat
  twice : ∀ i, act (act i) = i
  cut : Nat
  above : ∀ {i}, cut ≤ i → act i = i

def rename (f : Involution) (p : Cond) : Cond where
  order := {
    dom := fun i => p.order.dom (f.act i)
    lt := fun i j => p.order.lt (f.act i) (f.act j)
    src := p.order.src
    tgt := p.order.tgt
    trans := p.order.trans
    irrefl := p.order.irrefl }
  cap := p.cap + f.cut
  bounded := by
    intro i h
    have hi := p.bounded h
    rcases Nat.lt_or_ge i f.cut with lo | hc
    · exact Nat.lt_of_lt_of_le lo (Nat.le_add_left _ _)
    · rw [f.above hc] at hi
      exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
  bit := fun i k v => p.bit (f.act i) k v
  bitDom := p.bitDom
  bitBound := fun h => Nat.lt_of_lt_of_le (p.bitBound h) (Nat.le_add_right _ _)
  uniqueBit := p.uniqueBit

theorem renameStrong (f : Involution) {q p : Cond} (h : Strong q p) :
    Strong (rename f q) (rename f p) :=
  ⟨fun a => h.1 a, fun a b => h.2.1 a b, fun a => h.2.2 a⟩

theorem renameTwice (f : Involution) (p : Cond) : Strong (rename f (rename f p)) p := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    change p.order.dom (f.act (f.act i))
    rwa [f.twice]
  · intro i j _ _
    change p.order.lt (f.act (f.act i)) (f.act (f.act j)) ↔ _
    rw [f.twice, f.twice]
  · intro i k v h
    change p.bit (f.act (f.act i)) k v
    rwa [f.twice]

def swapOn (s : Nat → Bool) (c i : Nat) : Nat :=
  if i < c then if s i then i else i+c
  else if i < c+c then if s (i-c) then i else i-c else i

theorem swapLow (s : Nat → Bool) (h : i < c) :
    swapOn s c i = if s i then i else i+c := ite_eq_left h

theorem swapHigh (s : Nat → Bool) (h : c+c ≤ i) : swapOn s c i = i := by
  have h1 : ¬i<c := Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) h)
  have h2 : ¬i<c+c := Nat.not_lt_of_ge h
  unfold swapOn
  exact (ite_eq_right h1).trans (ite_eq_right h2)

theorem swapMid (s : Nat → Bool) (h1 : c ≤ i) (h2 : i < c+c) :
    swapOn s c i = if s (i-c) then i else i-c := by
  unfold swapOn
  exact (ite_eq_right (Nat.not_lt_of_ge h1)).trans (ite_eq_left h2)

private theorem plusMinus (n k : Nat) : n+k-k = n := by
  induction k with
  | zero => rfl
  | succ k ih => exact (Nat.succ_sub_succ (n+k) k).trans ih

private theorem leSuffix {m n : Nat} (h : m ≤ n) : ∃ k, n=k+m := by
  induction h with
  | refl => exact ⟨0, (Nat.zero_add _).symm⟩
  | step _ ih =>
    obtain ⟨k, e⟩ := ih
    exact ⟨k+1, (congrArg Nat.succ e).trans (Nat.succ_add k m).symm⟩

private theorem minusPlus {n k : Nat} (h : k ≤ n) : n-k+k = n := by
  obtain ⟨m, e⟩ := leSuffix h
  rw [e, plusMinus]

theorem swapTwice (s : Nat → Bool) (c i : Nat) : swapOn s c (swapOn s c i) = i := by
  rcases Nat.lt_or_ge i c with lo | ge
  · rw [swapLow s lo]
    cases hs : s i with
    | true => exact swapLow s lo |>.trans (ite_eq_left hs)
    | false =>
      change swapOn s c (i+c) = i
      rw [swapMid s (Nat.le_add_left _ _) (Nat.add_lt_add_right lo c)]
      rw [plusMinus, hs]
      rfl
  · rcases Nat.lt_or_ge i (c+c) with mid | hi
    · rw [swapMid s ge mid]
      cases hs : s (i-c) with
      | true => exact swapMid s ge mid |>.trans (ite_eq_left hs)
      | false =>
        change swapOn s c (i-c) = i
        have lo : i-c < c := Nat.lt_of_add_lt_add_right ((minusPlus ge).symm ▸ mid)
        rw [swapLow s lo, hs]
        exact minusPlus ge
    · exact congrArg (swapOn s c) (swapHigh s hi) |>.trans (swapHigh s hi)

def freshSwap (s : Nat → Bool) (c : Nat) : Involution :=
  ⟨swapOn s c, swapTwice s c, c+c, swapHigh s⟩

#print axioms combineExtends
#print axioms freshSwap

end Locality

namespace Locality

def Contains (p : Cond) (s : Nat → Bool) := ∀ i, s i = true → p.order.dom i
def Fixes (f : Involution) (s : Nat → Bool) := ∀ i, s i = true → f.act i = i

theorem movedCommon {p r : Cond} {s : Nat → Bool} (hs : Contains p s)
    (hr : Strong r (restrict p s)) :
    ∃ f : Involution, Fixes f s ∧ ∃ t : Cond, Strong t (rename f p) ∧ Strong t r := by
  let c := p.cap+r.cap
  let f := freshSwap s c
  have pc : p.cap ≤ c := Nat.le_add_right _ _
  have rc : r.cap ≤ c := Nat.le_add_left _ _
  have fixS : Fixes f s := by
    intro i si
    have lo := Nat.lt_of_lt_of_le (p.bounded (hs i si)) pc
    exact (swapLow s lo).trans (ite_eq_left si)
  have overlap {i} (left : (rename f p).order.dom i) (right : r.order.dom i) : s i = true := by
    have lo := Nat.lt_of_lt_of_le (r.bounded right) rc
    cases si : s i with
    | true => rfl
    | false =>
      have up : f.act i = i+c := (swapLow s lo).trans (ite_eq_right (fun e => Bool.noConfusion (si.symm.trans e)))
      have small := p.bounded left
      change f.act i < p.cap at small
      rw [up] at small
      exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans pc (Nat.le_add_left _ _))) small)
  have eqOrd : Agree (rename f p).order r.order := by
    intro i j li ri lj rj
    have si := overlap li ri
    have sj := overlap lj rj
    have rest := hr.2.1 ⟨hs i si, si⟩ ⟨hs j sj, sj⟩
    change p.order.lt (f.act i) (f.act j) ↔ r.order.lt i j
    rw [fixS i si, fixS j sj]
    exact ⟨fun l => rest.mpr ⟨l, si, sj⟩, fun l => (rest.mp l).1⟩
  have eqBits : BitsAgree (rename f p) r := by
    intro i k a b l rr
    have si := overlap ((rename f p).bitDom l) (r.bitDom rr)
    change p.bit (f.act i) k a at l
    rw [fixS i si] at l
    exact r.uniqueBit (hr.2.2 ⟨l, si⟩) rr
  exact ⟨f, fixS, combine eqOrd eqBits, combineExtends eqOrd eqBits⟩

/- The regular-open forcing interpretation of an arbitrary downward-open set
   U is the set of conditions below which U is dense. The result below actually
   works for arbitrary U, including this usual downward-open instance. -/
def Forces (u : Cond → Prop) (p : Cond) :=
  ∀ q, Strong q p → ∃ t, Strong t q ∧ u t

theorem weakerForce {u : Cond → Prop} {p q : Cond} (h : Forces u p)
    (hq : Strong q p) : Forces u q :=
  fun t ht => h t (strongTrans ht hq)

def Invariant (u : Cond → Prop) (s : Nat → Bool) :=
  ∀ (f : Involution), Fixes f s → ∀ p, u p → u (rename f p)

theorem forceRename {u : Cond → Prop} {s : Nat → Bool} (inv : Invariant u s)
    (f : Involution) (fixS : Fixes f s) {p : Cond} (hp : Forces u p) :
    Forces u (rename f p) := by
  intro q hq
  obtain ⟨t, ht, yes⟩ :=
    hp (rename f q) (strongTrans (renameStrong f hq) (renameTwice f p))
  exact ⟨rename f t, strongTrans (renameStrong f ht) (renameTwice f q), inv f fixS t yes⟩

theorem restrictionDecides {u : Cond → Prop} {p : Cond} {s : Nat → Bool}
    (inv : Invariant u s) (hs : Contains p s) :
    Forces u p ↔ Forces u (restrict p s) := by
  constructor
  · intro hp q hq
    obtain ⟨f, fixS, r, rp, rq⟩ := movedCommon hs hq
    obtain ⟨t, tr, yes⟩ := forceRename inv f fixS hp r rp
    exact ⟨t, strongTrans tr rq, yes⟩
  · intro hp
    exact weakerForce hp (fullExtendsRestrict p s)

#print axioms movedCommon
#print axioms forceRename
#print axioms restrictionDecides

end Locality

namespace Locality

/- Densely enlarge a condition so its domain contains the specified finite set.
   The new points impose no additional strict comparisons or bit constraints. -/
def adjoin (p : Cond) (s : Nat → Bool) (b : Nat) (bound : ∀ i, s i = true → i < b) : Cond where
  order := {
    dom := fun i => p.order.dom i ∨ s i = true
    lt := p.order.lt
    src := fun l => Or.inl (p.order.src l)
    tgt := fun l => Or.inl (p.order.tgt l)
    trans := p.order.trans
    irrefl := p.order.irrefl }
  cap := p.cap+b
  bounded := fun h => h.elim
    (fun l => Nat.lt_of_lt_of_le (p.bounded l) (Nat.le_add_right _ _))
    (fun r => Nat.lt_of_lt_of_le (bound _ r) (Nat.le_add_left _ _))
  bit := p.bit
  bitDom := fun l => Or.inl (p.bitDom l)
  bitBound := fun l => Nat.lt_of_lt_of_le (p.bitBound l) (Nat.le_add_right _ _)
  uniqueBit := p.uniqueBit

theorem denselyContains (p : Cond) (s : Nat → Bool) (b : Nat) (bound : ∀ i, s i = true → i < b) :
    ∃ t, Strong t p ∧ Contains t s :=
  ⟨adjoin p s b bound, ⟨fun h => Or.inl h, fun _ _ => Iff.rfl, fun h => h⟩,
   fun _ h => Or.inr h⟩

/- Forcing the negation of a regular-open event means no stronger condition
   forces the positive event. -/
def Refutes (u : Cond → Prop) (p : Cond) :=
  ∀ q, Strong q p → ¬ Forces u q

theorem restrictionRefutes {u : Cond → Prop} {p : Cond} {s : Nat → Bool}
    (inv : Invariant u s) (hs : Contains p s) :
    Refutes u p ↔ Refutes u (restrict p s) := by
  constructor
  · intro hp q hq yes
    obtain ⟨f, fixS, r, rp, rq⟩ := movedCommon hs hq
    have yes' := forceRename inv f fixS (weakerForce yes rq)
    exact hp (rename f r) (strongTrans (renameStrong f rp) (renameTwice f p)) yes'
  · intro hp q hq
    exact hp q (strongTrans hq (fullExtendsRestrict p s))

theorem oppositeDecisions {u : Cond → Prop} {p q : Cond} {s : Nat → Bool}
    (inv : Invariant u s) (sp : Contains p s) (sq : Contains q s)
    (yes : Forces u p) (no : Refutes u q) :
    ¬ ∃ r, Strong r (restrict p s) ∧ Strong r (restrict q s) := by
  intro overlap
  obtain ⟨r, rp, rq⟩ := overlap
  exact (restrictionRefutes inv sq).mp no r rq
    (weakerForce ((restrictionDecides inv sp).mp yes) rp)

#print axioms denselyContains
#print axioms restrictionRefutes
#print axioms oppositeDecisions

end Locality
