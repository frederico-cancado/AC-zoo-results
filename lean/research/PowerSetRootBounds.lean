import FiniteBasis

/-!
# Bounded depths of power-set roots

Frederico Cançado, *Choice principles after the OpenAI partition-principle model*,
version 2026-10-07.1, `reports/2026-10-07/sections/cardinals.tex`, equation (6).

The order-theoretic argument applies when the family of roots has a finite
coinitial list. The powerset instance uses predicates on a Lean type and
mutual injections to express its cardinal comparison.
-/

namespace ACZoo.PowerSetRootBounds

open ACZoo.FiniteBasis

universe u

/-- Iterate an operation a finite number of times. -/
def iterate {α : Type u} (step : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => step (iterate step n x)

/-- The `n`th iterate of `x` is equivalent to `target` in the given preorder. -/
def IsRootAtDepth {α : Type u} (r : α → α → Prop) (step : α → α)
    (target : α) (n : Nat) (x : α) : Prop :=
  r (iterate step n x) target ∧ r target (iterate step n x)

private theorem iterate_mono {α : Type u} {r : α → α → Prop} {step : α → α}
    (mono : ∀ {x y}, r x y → r (step x) (step y)) (n : Nat)
    {x y : α} (hxy : r x y) : r (iterate step n x) (iterate step n y) := by
  induction n with
  | zero => exact hxy
  | succ n ih => exact mono ih

private theorem iterate_le_of_le {α : Type u} {r : α → α → Prop} {step : α → α}
    (refl : ∀ x, r x x) (trans : ∀ {x y z}, r x y → r y z → r x z)
    (increase : ∀ x, r x (step x)) (x : α) {i j : Nat} (hij : i ≤ j) :
    r (iterate step i x) (iterate step j x) := by
  induction hij with
  | refl => exact refl _
  | step _ ih => exact trans ih (increase _)

private theorem depth_bound_of_list {α : Type u} {r : α → α → Prop} {step : α → α}
    {target : α} (basis : List α) (roots : ∀ x, x ∈ basis → ∃ n, IsRootAtDepth r step target n x) :
    ∃ bound, ∀ x, x ∈ basis → ∃ n, n ≤ bound ∧ IsRootAtDepth r step target n x := by
  induction basis with
  | nil => exact ⟨0, by simp⟩
  | cons x tail ih =>
    obtain ⟨n, hn⟩ := roots x List.mem_cons_self
    obtain ⟨bound, hbound⟩ := ih (fun y hy => roots y (List.mem_cons_of_mem x hy))
    refine ⟨max n bound, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨n, Nat.le_max_left _ _, hn⟩
    · obtain ⟨m, hm, hyRoot⟩ := hbound y hy
      exact ⟨m, Nat.le_trans hm (Nat.le_max_right _ _), hyRoot⟩

/-- A monotone, strictly increasing operation on a preorder has bounded root
depths at a given target if the roots have a finite coinitial list. -/
theorem bounded_root_depths {α : Type u} {r : α → α → Prop} {step : α → α}
    (refl : ∀ x, r x x) (trans : ∀ {x y z}, r x y → r y z → r x z)
    (mono : ∀ {x y}, r x y → r (step x) (step y))
    (increase : ∀ x, r x (step x) ∧ ¬ r (step x) x)
    (target : α) {basis : List α}
    (hbasis : IsCoinitial r (fun x => ∃ n, IsRootAtDepth r step target n x) basis) :
    ∃ bound, ∀ x n, IsRootAtDepth r step target n x → n ≤ bound := by
  obtain ⟨bound, hbound⟩ := depth_bound_of_list basis hbasis.subset
  refine ⟨bound, ?_⟩
  intro x n hx
  obtain ⟨y, hy, hyx⟩ := hbasis.covers x ⟨n, hx⟩
  obtain ⟨m, hm, hyRoot⟩ := hbound y hy
  apply Nat.le_of_not_gt
  intro hlarge
  have hmn : m + 1 ≤ n := Nat.lt_of_le_of_lt hm hlarge
  have backToRoot : r (iterate step n x) (iterate step m x) :=
    trans hx.1 (trans hyRoot.2 (iterate_mono mono m hyx))
  have nextToNth : r (iterate step (m + 1) x) (iterate step n x) :=
    iterate_le_of_le refl trans (fun z => (increase z).1) x hmn
  exact (increase (iterate step m x)).2 (trans nextToNth backToRoot)

/-- Injection comparison of types, expressed as a proposition. -/
def Injects (X Y : Type u) : Prop :=
  ∃ f : X → Y, Function.Injective f

/-- Predicates on a type represent its subsets. -/
def PowerSet (X : Type u) : Type u := X → Prop

private theorem injects_refl (X : Type u) : Injects X X := by
  refine ⟨id, ?_⟩
  intro a b h
  exact h

private theorem injects_trans {X Y Z : Type u} (hXY : Injects X Y) (hYZ : Injects Y Z) :
    Injects X Z := by
  obtain ⟨f, hf⟩ := hXY
  obtain ⟨g, hg⟩ := hYZ
  refine ⟨g ∘ f, ?_⟩
  intro a b h
  exact hf (hg h)

/-- Images of subsets along an injection give an injection of powersets. -/
theorem powerSet_mono {X Y : Type u} (h : Injects X Y) :
    Injects (PowerSet X) (PowerSet Y) := by
  obtain ⟨f, hf⟩ := h
  let image (P : PowerSet X) : PowerSet Y := fun b => ∃ a, f a = b ∧ P a
  have image_at (P : PowerSet X) (a : X) : image P (f a) ↔ P a := by
    constructor
    · rintro ⟨b, hb, hP⟩
      have hba := hf hb
      exact hba ▸ hP
    · intro hP
      exact ⟨a, rfl, hP⟩
  refine ⟨image, ?_⟩
  intro P Q hPQ
  apply funext
  intro a
  apply propext
  calc
    P a ↔ image P (f a) := (image_at P a).symm
    _ ↔ image Q (f a) := hPQ ▸ Iff.rfl
    _ ↔ Q a := image_at Q a

private theorem no_surjection_to_powerSet (X : Type u) (f : X → PowerSet X) :
    ¬ Function.Surjective f := by
  intro hf
  obtain ⟨a, ha⟩ := hf (fun x => ¬ f x x)
  have selfNegating : f a a ↔ ¬ f a a := Iff.of_eq (congrFun ha a)
  have notSelf : ¬ f a a := fun h => selfNegating.mp h h
  exact notSelf (selfNegating.mpr notSelf)

/-- Cantor's argument gives strict growth for injection comparison. -/
theorem powerSet_strict_growth (X : Type u) :
    Injects X (PowerSet X) ∧ ¬ Injects (PowerSet X) X := by
  constructor
  · refine ⟨fun a b => a = b, ?_⟩
    intro a b h
    exact (congrFun h b).mpr rfl
  · rintro ⟨f, hf⟩
    let inverse (a : X) : PowerSet X := fun x => ∃ P : PowerSet X, f P = a ∧ P x
    apply no_surjection_to_powerSet X inverse
    intro Q
    refine ⟨f Q, funext fun x => propext ?_⟩
    constructor
    · rintro ⟨P, hPQ, hP⟩
      exact (hf hPQ) ▸ hP
    · intro hQ
      exact ⟨Q, rfl, hQ⟩

/-- The power-set-root bound in the injection preorder of Lean types. The
coinitial list is an explicit hypothesis, independently of its source. -/
theorem powerSet_root_depths_bounded (target : Type u) {basis : List (Type u)}
    (hbasis : IsCoinitial Injects (fun X => ∃ n, IsRootAtDepth Injects PowerSet target n X) basis) :
    ∃ bound, ∀ X n, IsRootAtDepth Injects PowerSet target n X → n ≤ bound :=
  bounded_root_depths injects_refl injects_trans powerSet_mono powerSet_strict_growth target hbasis

private theorem greatest_nat_of_bounded {p : Nat → Prop} (em : ∀ q : Prop, q ∨ ¬ q)
    (bound : Nat) (inhabited : ∃ n, n ≤ bound ∧ p n) :
    ∃ n, n ≤ bound ∧ p n ∧ ∀ m, m ≤ bound → p m → m ≤ n := by
  induction bound with
  | zero =>
    obtain ⟨n, hn, hp⟩ := inhabited
    exact ⟨0, Nat.le_refl _, (Nat.eq_zero_of_le_zero hn) ▸ hp, fun _ hm _ => hm⟩
  | succ bound ih =>
    rcases em (p (bound + 1)) with top | notTop
    · exact ⟨bound + 1, Nat.le_refl _, top, fun _ hm _ => hm⟩
    · have below m (hm : m ≤ bound + 1) (hp : p m) : m ≤ bound := by
        apply Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hm ?_)
        intro h
        rw [h] at hp
        exact notTop hp
      obtain ⟨m, hm, hp⟩ := inhabited
      obtain ⟨n, hn, hpn, greatest⟩ := ih ⟨m, below m hm hp, hp⟩
      exact ⟨n, Nat.le_trans hn (Nat.le_succ bound), hpn,
        fun j hj hpj => greatest j (below j hj hpj) hpj⟩

private theorem iterate_step {α : Type u} (step : α → α) (n : Nat) (x : α) :
    iterate step n (step x) = iterate step (n + 1) x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg step ih

/-- A deepest power-set root is not itself equivalent to a powerset. -/
theorem powerSet_exists_terminal_root (em : ∀ p : Prop, p ∨ ¬ p) (target : Type u)
    {basis : List (Type u)}
    (hbasis : IsCoinitial Injects (fun X => ∃ n, IsRootAtDepth Injects PowerSet target n X) basis) :
    ∃ X n, IsRootAtDepth Injects PowerSet target n X ∧
      ¬ ∃ Y, IsRootAtDepth Injects PowerSet X 1 Y := by
  obtain ⟨bound, hbound⟩ := powerSet_root_depths_bounded target hbasis
  let hasRoot (n : Nat) := ∃ X, IsRootAtDepth Injects PowerSet target n X
  have rootZero : hasRoot 0 := ⟨target, injects_refl target, injects_refl target⟩
  have inhabited : ∃ n, n ≤ bound ∧ hasRoot n := ⟨0, Nat.zero_le bound, rootZero⟩
  obtain ⟨n, _, ⟨X, hx⟩, greatest⟩ := greatest_nat_of_bounded em bound inhabited
  refine ⟨X, n, hx, ?_⟩
  rintro ⟨Y, hy⟩
  have nextRoot : IsRootAtDepth Injects PowerSet target (n + 1) Y := by
    rw [IsRootAtDepth, ← iterate_step]
    exact ⟨injects_trans (iterate_mono powerSet_mono n hy.1) hx.1,
      injects_trans hx.2 (iterate_mono powerSet_mono n hy.2)⟩
  exact Nat.not_succ_le_self n (greatest (n + 1) (hbound Y (n + 1) nextRoot) ⟨Y, nextRoot⟩)

/-- info: 'ACZoo.PowerSetRootBounds.bounded_root_depths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bounded_root_depths

/-- info: 'ACZoo.PowerSetRootBounds.powerSet_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms powerSet_mono

/-- info: 'ACZoo.PowerSetRootBounds.powerSet_strict_growth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms powerSet_strict_growth

/-- info: 'ACZoo.PowerSetRootBounds.powerSet_root_depths_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms powerSet_root_depths_bounded

/-- info: 'ACZoo.PowerSetRootBounds.powerSet_exists_terminal_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms powerSet_exists_terminal_root

end ACZoo.PowerSetRootBounds
