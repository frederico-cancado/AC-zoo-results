import Init

namespace MalcevFactors

abbrev Operation (A : Type) := A → A → A → A

structure Malcev {A : Type} (m : Operation A) : Prop where
  left (x y : A) : m x x y = y
  right (x y : A) : m x y y = x

/-- A polynomial on two finite blocks of variables with one named parameter. -/
inductive Term (n k : Nat) where
  | left (i : Fin n)
  | right (i : Fin k)
  | origin
  | app (a b c : Term n k)

def eval {A : Type} {n k : Nat} (m : Operation A) (o : A)
    (xs : Fin n → A) (ys : Fin k → A) : Term n k → A
  | .left i => xs i
  | .right j => ys j
  | .origin => o
  | .app a b c => m (eval m o xs ys a) (eval m o xs ys b) (eval m o xs ys c)

def Rectangle {A : Type} (m : Operation A) (o : A) : Prop :=
  ∀ {n k : Nat} (t : Term n k) (x y : Fin n → A) (a b : Fin k → A),
    m (eval m o x a t) (eval m o y a t) (eval m o y b t) = eval m o x b t

def plus {A : Type} (m : Operation A) (o x y : A) := m x o y
def inverse {A : Type} (m : Operation A) (o x : A) := m o x o

/-- Explicit group operations and their relation to the given ternary operation. -/
structure AbelianHeapAt {A : Type} (m : Operation A) (o : A) : Prop where
  identityLeft (x : A) : plus m o o x = x
  identityRight (x : A) : plus m o x o = x
  comm (x y : A) : plus m o x y = plus m o y x
  assoc (x y z : A) : plus m o (plus m o x y) z = plus m o x (plus m o y z)
  inverseLeft (x : A) : plus m o (inverse m o x) x = o
  inverseRight (x : A) : plus m o x (inverse m o x) = o
  formula (x y z : A) : m x y z = plus m o (plus m o x (inverse m o y)) z

private def pair {A : Type} (x y : A) (i : Fin 2) := if i.val = 0 then x else y

theorem rectangle_gives_abelian_heap {A : Type} {m : Operation A}
    (mal : Malcev m) (o : A) (rect : Rectangle m o) : AbelianHeapAt m o := by
  have split {n k : Nat} (t : Term n k) (x : Fin n → A) (y : Fin k → A) :=
    rect t x (fun _ => o) (fun _ => o) y
  have comm (x y : A) : m x o y = m y o x := by
    have h := split (.app (.right 0) .origin (.left 0) : Term 1 1) (fun _ => x) (fun _ => y)
    simpa only [eval, mal.left, mal.right] using h
  have assoc (x y z : A) : m (m x o y) o z = m x o (m y o z) := by
    have h := split (.app (.app (.left 0) .origin (.right 0)) .origin (.right 1) : Term 1 2)
      (fun _ => x) (pair y z)
    change m (m (m x o o) o o) (m (m o o o) o o) (m (m o o y) o z) = m (m x o y) o z at h
    simpa only [mal.left, mal.right] using h.symm
  have withLast (x y z : A) : m (m x y o) o z = m x y z := by
    have h := split (.app (.left 0) (.left 1) (.right 0) : Term 2 1) (pair x y) (fun _ => z)
    change m (m x y o) (m o o o) (m o o z) = m x y z at h
    simpa only [mal.left] using h
  have withMiddle (x y : A) : m x o (m o y o) = m x y o := by
    have h := split (.app (.left 0) (.right 0) .origin : Term 1 1) (fun _ => x) (fun _ => y)
    simpa only [eval, mal.left, mal.right] using h
  have inv (x : A) : m x o (m o x o) = o := (withMiddle x x).trans (mal.left _ _)
  refine ⟨mal.left o, fun x => mal.right x o, comm, assoc,
    fun x => (comm (m o x o) x).trans (inv x), inv, ?_⟩
  intro x y z
  exact (withLast x y z).symm.trans (congrArg (fun w => m w o z) (withMiddle x y).symm)

#print axioms rectangle_gives_abelian_heap

end MalcevFactors

namespace MalcevFactors

variable {U V S : Type}

def Preserves (mU : Operation U) (mV : Operation V) (mS : Operation S) (f : U → V → S) : Prop :=
  ∀ a b c u v w, f (mU a b c) (mV u v w) = mS (f a u) (f b v) (f c w)

def Onto (f : U → V → S) : Prop := ∀ s, ∃ u v, f u v = s

def LeftChange (f : U → V → S) (s t : S) : Prop :=
  ∃ a b v, f a v = s ∧ f b v = t

structure Congruence (m : Operation S) (R : S → S → Prop) : Prop where
  refl (x : S) : R x x
  symm {x y : S} : R x y → R y x
  trans {x y z : S} : R x y → R y z → R x z
  compat {a b c u v w : S} : R a u → R b v → R c w → R (m a b c) (m u v w)

def Simple (m : Operation S) : Prop :=
  ∀ R : S → S → Prop, Congruence m R →
    (∀ x y, R x y → x = y) ∨ (∀ x y, R x y)

private theorem congruence_of_reflexive_compatible {m : Operation S} (mal : Malcev m)
    (R : S → S → Prop) (refl : ∀ x, R x x)
    (compat : ∀ {a b c u v w}, R a u → R b v → R c w → R (m a b c) (m u v w)) :
    Congruence m R := by
  refine ⟨refl, ?_, ?_, compat⟩
  · intro a b ab
    simpa only [mal.right, mal.left] using compat (refl b) ab (refl a)
  · intro a b c ab bc
    simpa only [mal.right, mal.left] using compat ab (refl b) bc

theorem change_congruence {mU : Operation U} {mV : Operation V} {mS : Operation S}
    (mal : Malcev mS) (f : U → V → S) (hom : Preserves mU mV mS f) (onto : Onto f) :
    Congruence mS (LeftChange f) := by
  apply congruence_of_reflexive_compatible mal
  · intro s
    obtain ⟨u,v,eq⟩ := onto s
    exact ⟨u,u,v,eq,eq⟩
  · intro a b c u v w h₁ h₂ h₃
    obtain ⟨a₁,b₁,v₁,rfl,rfl⟩ := h₁
    obtain ⟨a₂,b₂,v₂,rfl,rfl⟩ := h₂
    obtain ⟨a₃,b₃,v₃,rfl,rfl⟩ := h₃
    exact ⟨mU a₁ a₂ a₃, mU b₁ b₂ b₃, mV v₁ v₂ v₃, hom .., hom ..⟩

private theorem finite_witnesses {A : Type} {n : Nat} (P : Fin n → A → Prop)
    (possible : ∀ i, ∃ a, P i a) : ∃ f : Fin n → A, ∀ i, P i (f i) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := possible 0
    obtain ⟨f,hf⟩ := ih (fun i => P i.succ) (fun i => possible i.succ)
    exact ⟨Fin.cases a f, Fin.cases ha (fun i => hf i)⟩

private theorem eval_map {mU : Operation U} {mV : Operation V} {mS : Operation S}
    (f : U → V → S) (hom : Preserves mU mV mS f)
    {oU : U} {oV : V} {o : S} (ho : f oU oV = o)
    {n k : Nat} (t : Term n k)
    (u₁ : Fin n → U) (v₁ : Fin n → V) (u₂ : Fin k → U) (v₂ : Fin k → V)
    {left : Fin n → S} {right : Fin k → S}
    (hl : ∀ i, f (u₁ i) (v₁ i) = left i) (hr : ∀ j, f (u₂ j) (v₂ j) = right j) :
    f (eval mU oU u₁ u₂ t) (eval mV oV v₁ v₂ t) = eval mS o left right t := by
  induction t with
  | left i => exact hl i
  | right j => exact hr j
  | origin => exact ho
  | app a b c ha hb hc =>
    simp only [eval]
    rw [hom, ha, hb, hc]

theorem rectangle_from_two_full_changes {mU : Operation U} {mV : Operation V} {mS : Operation S}
    (malU : Malcev mU) (malV : Malcev mV) (f : U → V → S)
    (hom : Preserves mU mV mS f) (onto : Onto f) (o : S)
    (left : ∀ x y, LeftChange f x y)
    (right : ∀ x y, LeftChange (fun v u => f u v) x y) : Rectangle mS o := by
  intro n k t x y a b
  obtain ⟨oU,oV,ho⟩ := onto o
  obtain ⟨l,hl⟩ := finite_witnesses
    (fun i (w : U × U × V) => f w.1 w.2.2 = x i ∧ f w.2.1 w.2.2 = y i)
    (fun i => by
      obtain ⟨u,v,c,h₁,h₂⟩ := left (x i) (y i)
      exact ⟨⟨u,v,c⟩,h₁,h₂⟩)
  obtain ⟨r,hr⟩ := finite_witnesses
    (fun j (w : V × V × U) => f w.2.2 w.1 = a j ∧ f w.2.2 w.2.1 = b j)
    (fun j => by
      obtain ⟨u,v,c,h₁,h₂⟩ := right (a j) (b j)
      exact ⟨⟨u,v,c⟩,h₁,h₂⟩)
  let xU := fun i => (l i).1
  let yU := fun i => (l i).2.1
  let fixedV := fun i => (l i).2.2
  let aV := fun j => (r j).1
  let bV := fun j => (r j).2.1
  let fixedU := fun j => (r j).2.2
  have xa := eval_map f hom ho t xU fixedV fixedU aV (fun i => (hl i).1) (fun j => (hr j).1)
  have ya := eval_map f hom ho t yU fixedV fixedU aV (fun i => (hl i).2) (fun j => (hr j).1)
  have yb := eval_map f hom ho t yU fixedV fixedU bV (fun i => (hl i).2) (fun j => (hr j).2)
  have xb := eval_map f hom ho t xU fixedV fixedU bV (fun i => (hl i).1) (fun j => (hr j).2)
  rw [← xa, ← ya, ← yb, ← xb, ← hom, malU.right, malV.left]

/-- A coordinate factorization is through a surjective homomorphism of
    ternary algebras, with no finite or absorption assumptions. -/
def ThroughFirst (mU : Operation U) (mS : Operation S) (f : U → V → S) : Prop :=
  ∃ g : U → S, (∀ x y z, g (mU x y z) = mS (g x) (g y) (g z)) ∧
    (∀ s, ∃ u, g u = s) ∧ (∀ u v, f u v = g u)

private theorem through_first_of_trivial_second {mU : Operation U} {mV : Operation V}
    {mS : Operation S} (malV : Malcev mV) (f : U → V → S) (hom : Preserves mU mV mS f)
    (onto : Onto f) (v₀ : V)
    (trivial : ∀ s t, LeftChange (fun v u => f u v) s t → s = t) : ThroughFirst mU mS f := by
  have fixed (u : U) (v : V) : f u v = f u v₀ :=
    trivial _ _ ⟨v, v₀, u, rfl, rfl⟩
  refine ⟨fun u => f u v₀, ?_, ?_, fixed⟩
  · intro x y z
    simpa only [malV.left] using hom x y z v₀ v₀ v₀
  · intro s
    obtain ⟨u,v,h⟩ := onto s
    exact ⟨u, (fixed u v).symm.trans h⟩

theorem simple_nonabelian_quotient_factors {mU : Operation U} {mV : Operation V}
    {mS : Operation S} (malU : Malcev mU) (malV : Malcev mV) (malS : Malcev mS)
    (f : U → V → S) (hom : Preserves mU mV mS f) (onto : Onto f)
    (o : S) (simple : Simple mS) (nonabelian : ¬AbelianHeapAt mS o) :
    ThroughFirst mU mS f ∨ ThroughFirst mV mS (fun v u => f u v) := by
  let flip := fun v u => f u v
  have revHom : Preserves mV mU mS flip := fun a b c u v w => hom u v w a b c
  have revOnto : Onto flip := fun s => by
    obtain ⟨u,v,h⟩ := onto s
    exact ⟨v,u,h⟩
  obtain ⟨u₀,v₀,_⟩ := onto o
  rcases simple _ (change_congruence malS f hom onto) with trivialLeft | fullLeft
  · exact Or.inr (through_first_of_trivial_second malU flip revHom revOnto u₀ trivialLeft)
  · rcases simple _ (change_congruence malS flip revHom revOnto) with trivialRight | fullRight
    · exact Or.inl (through_first_of_trivial_second malV f hom onto v₀ trivialRight)
    · exact False.elim (nonabelian (rectangle_gives_abelian_heap malS o
        (rectangle_from_two_full_changes malU malV f hom onto o fullLeft fullRight)))

#print axioms change_congruence
#print axioms rectangle_from_two_full_changes
#print axioms simple_nonabelian_quotient_factors

end MalcevFactors

namespace MalcevFactors

variable {U S : Type}

def Subdirect (R : U → S → Prop) : Prop :=
  (∀ u, ∃ s, R u s) ∧ (∀ s, ∃ u, R u s)

def Closed (mU : Operation U) (mS : Operation S) (R : U → S → Prop) : Prop :=
  ∀ {a b c x y z}, R a x → R b y → R c z → R (mU a b c) (mS x y z)

private def Shared (R : U → S → Prop) (x y : S) : Prop := ∃ u, R u x ∧ R u y

/-- When the new coordinate is simple, its subdirect relation with ANY
    previous projection is either full or a single-valued graph onto it.
    The relational formulation uses no choice operator for unique outputs. -/
theorem subdirect_simple_full_or_graph {mU : Operation U} {mS : Operation S}
    (malU : Malcev mU) (malS : Malcev mS) (R : U → S → Prop)
    (sub : Subdirect R) (closed : Closed mU mS R) (simple : Simple mS) :
    (∀ u s, R u s) ∨ (∀ u, ∃ s, R u s ∧ ∀ t, R u t → t = s) := by
  have equiv : Congruence mS (Shared R) := by
    apply congruence_of_reflexive_compatible malS
    · intro s
      obtain ⟨u,hu⟩ := sub.2 s
      exact ⟨u,hu,hu⟩
    · intro a b c x y z ha hb hc
      obtain ⟨u,ua,ux⟩ := ha
      obtain ⟨v,vb,vy⟩ := hb
      obtain ⟨w,wc,wz⟩ := hc
      exact ⟨mU u v w, closed ua vb wc, closed ux vy wz⟩
  rcases simple _ equiv with trivial | total
  · right
    intro u
    obtain ⟨s,hs⟩ := sub.1 u
    exact ⟨s, hs, fun t ht => trivial t s ⟨u,ht,hs⟩⟩
  · left
    intro u t
    obtain ⟨s,us⟩ := sub.1 u
    obtain ⟨v,vs,vt⟩ := total s t
    simpa only [malU.right, malS.left] using closed us vs vt

#print axioms subdirect_simple_full_or_graph

end MalcevFactors
