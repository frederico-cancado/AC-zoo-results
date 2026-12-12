import Lean

set_option linter.unusedSectionVars false

namespace SignedMargins

variable {α : Type} [DecidableEq α]

/-- Erase all occurrences; on an injective word this is ordinary letter deletion. -/
def erase (i : α) : List α → List α
  | [] => []
  | x :: xs => if x = i then erase i xs else x :: erase i xs

/-- Insert immediately before the first element satisfying `after`, or at the end. -/
def insert (i : α) (after : α → Bool) : List α → List α
  | [] => [i]
  | x :: xs => if after x then i :: x :: xs else x :: insert i after xs

theorem erase_idem (i : α) (xs : List α) : erase i (erase i xs) = erase i xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : x = i <;> simp [erase, h, ih]

theorem erase_comm (i j : α) (xs : List α) :
    erase i (erase j xs) = erase j (erase i xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hi : x = i
    · subst x
      by_cases hj : i = j
      · subst j
        rfl
      · simp [erase, hj, ih]
    · by_cases hj : x = j
      · subst x
        simp [erase, hi, ih]
      · simp [erase, hi, hj, ih]

theorem erase_insert_self (i : α) (after : α → Bool) (xs : List α) :
    erase i (insert i after xs) = erase i xs := by
  induction xs with
  | nil => simp [insert, erase]
  | cons x xs ih =>
    by_cases he : x = i
    · subst x
      by_cases hp : after i = true <;> simp [insert, erase, hp, ih]
    · by_cases hp : after x = true <;> simp [insert, erase, hp, he, ih]

theorem erase_insert_other (i j : α) (after : α → Bool) (xs : List α)
    (hne : i ≠ j) (hnonsucc : after j = false) :
    erase j (insert i after xs) = insert i after (erase j xs) := by
  induction xs with
  | nil => simp [insert, erase, hne]
  | cons x xs ih =>
    by_cases he : x = j
    · subst x
      simp [insert, erase, hnonsucc, ih]
    · by_cases hp : after x = true <;> simp [insert, erase, he, hne, hp, ih]

/-- Exactly the reversed-comparison test for being a linear extension of the
    subposet on the letters of a word. Injectivity is recorded separately. -/
def Respects (r : α → α → Prop) : List α → Prop
  | [] => True
  | a :: w => (∀ x ∈ w, ¬r x a) ∧ Respects r w

def InjectiveWord : List α → Prop
  | [] => True
  | a :: w => a ∉ w ∧ InjectiveWord w

theorem mem_insert (i x : α) (after : α → Bool) (w : List α) :
    x ∈ insert i after w ↔ x = i ∨ x ∈ w := by
  induction w with
  | nil => simp [insert]
  | cons a w ih =>
    by_cases hp : after a = true
    · simp [insert, hp, List.mem_cons]
    · simp only [insert, ite_eq_right hp, List.mem_cons, ih]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

theorem insert_injective (i : α) (after : α → Bool) (w : List α)
    (fresh : i ∉ w) (nodup : InjectiveWord w) : InjectiveWord (insert i after w) := by
  induction w with
  | nil => simp [insert, InjectiveWord]
  | cons a w ih =>
    obtain ⟨headFresh,tailNodup⟩ := nodup
    by_cases hp : after a = true
    · simp only [insert, ite_eq_left hp]
      exact ⟨fresh, headFresh, tailNodup⟩
    · simp only [insert, ite_eq_right hp]
      constructor
      · intro mem
        rcases (mem_insert i a after w).mp mem with eq | contained
        · subst a
          exact fresh (List.mem_cons_self)
        · exact headFresh contained
      · exact ih (fun h => fresh (List.mem_cons_of_mem _ h)) tailNodup

theorem insert_respects (r : α → α → Prop) (i : α) (after : α → Bool)
    (irrefl : ∀ a, ¬r a a) (trans : ∀ {a b c}, r a b → r b c → r a c)
    (query : ∀ a, after a = true ↔ r i a) (w : List α) (old : Respects r w) :
    Respects r (insert i after w) := by
  induction w with
  | nil => simp [insert, Respects]
  | cons a w ih =>
    obtain ⟨head,tail⟩ := old
    by_cases hp : after a = true
    · simp only [insert, ite_eq_left hp]
      constructor
      · intro y mem pred
        rcases List.mem_cons.mp mem with eq | contained
        · subst y
          exact irrefl i (trans ((query a).mp hp) pred)
        · exact head y contained (trans pred ((query a).mp hp))
      · exact ⟨head,tail⟩
    · simp only [insert, ite_eq_right hp]
      constructor
      · intro y mem
        rcases (mem_insert i y after w).mp mem with eq | contained
        · subst y
          exact fun pred => hp ((query a).mpr pred)
        · exact head y contained
      · exact ih tail

#print axioms mem_insert
#print axioms insert_injective
#print axioms insert_respects

/-- We use explicit finite lists of signed atoms, including repetitions and zeros.
    Testing them on every integer-valued function is equality of signed vectors. -/
abbrev Weight (α : Type) := List (Int × List α)

def eval (w : Weight α) (f : List α → Int) : Int :=
  match w with
  | [] => 0
  | (a,x) :: t => a * f x + eval t f

def push (g : List α → List α) (w : Weight α) : Weight α :=
  w.map (fun term => (term.1, g term.2))

def neg (w : Weight α) : Weight α :=
  w.map (fun term => (-term.1, term.2))

theorem eval_append (u v : Weight α) (f : List α → Int) :
    eval (u ++ v) f = eval u f + eval v f := by
  induction u with
  | nil => simp [eval]
  | cons head u ih =>
    obtain ⟨a,x⟩ := head
    simp [eval, ih, Int.add_assoc]

theorem eval_push (g : List α → List α) (w : Weight α) (f : List α → Int) :
    eval (push g w) f = eval w (fun x => f (g x)) := by
  induction w with
  | nil => rfl
  | cons head t ih =>
    obtain ⟨a,x⟩ := head
    simp [push, eval, push] at ih ⊢
    exact ih

theorem eval_neg (w : Weight α) (f : List α → Int) : eval (neg w) f = -eval w f := by
  induction w with
  | nil => simp [neg,eval]
  | cons head t ih =>
    obtain ⟨a,x⟩ := head
    change -a * f x + eval (neg t) f = -(a * f x + eval t f)
    rw [Int.neg_mul, ih, Int.neg_add]

variable (succ : α → α → Bool) (target : α → Weight α)

def step (w : Weight α) (i : α) : Weight α :=
  w ++ push (insert i (succ i)) (target i ++ neg (push (erase i) w))

theorem eval_step (w : Weight α) (i : α) (f : List α → Int) :
    eval (step succ target w i) f = eval w f +
    (eval (target i) (fun x => f (insert i (succ i) x)) -
     eval w (fun x => f (insert i (succ i) (erase i x)))) := by
  simp only [step, eval_append, eval_push, eval_neg, Int.sub_eq_add_neg]

def Good (w : Weight α) (i : α) : Prop :=
  ∀ f : List α → Int, eval w (fun x => f (erase i x)) = eval (target i) f

/-- The target i-marginal is supported on words omitting i (extensional form). -/
def FaceOK (i : α) : Prop :=
  ∀ f : List α → Int, eval (target i) (fun x => f (erase i x)) = eval (target i) f

def Compatible (i j : α) : Prop :=
  ∀ f : List α → Int, eval (target i) (fun x => f (erase j x)) =
                       eval (target j) (fun x => f (erase i x))

def Safe (i j : α) : Prop := i ≠ j ∧ succ i j = false

theorem repaired (w : Weight α) (i : α) (face : FaceOK target i) :
    Good target (step succ target w i) i := by
  intro f
  rw [eval_step]
  simp only [erase_insert_self, erase_idem]
  rw [face f, ← Int.add_sub_assoc, Int.add_comm, Int.add_sub_cancel]

theorem preserved (w : Weight α) (i j : α) (safe : Safe succ i j)
    (both : Compatible target i j) (old : Good target w j) :
    Good target (step succ target w i) j := by
  intro f
  rw [eval_step]
  simp only [erase_insert_other i j (succ i) _ safe.1 safe.2]
  simp only [erase_comm j i]
  rw [old f]
  have h₁ := both (fun x => f (insert i (succ i) x))
  have h₂ := old (fun x => f (insert i (succ i) (erase i x)))
  rw [h₁, h₂, Int.sub_self, Int.add_zero]

def sweep (w : Weight α) : List α → Weight α
  | [] => w
  | i :: rest => sweep (step succ target w i) rest

/-- Every later label regards every earlier label as distinct and a nonsuccessor. -/
def Schedule : List α → Prop
  | [] => True
  | i :: tail => (∀ k ∈ tail, Safe succ k i) ∧ Schedule tail

theorem sweep_correct (sched : List α) (order : Schedule succ sched)
    (faces : ∀ i ∈ sched, FaceOK target i)
    (consistent : ∀ i ∈ sched, ∀ j ∈ sched, Compatible target i j)
    (w : Weight α) :
    (∀ i ∈ sched, Good target (sweep succ target w sched) i) ∧
    (∀ j, (∀ i ∈ sched, Safe succ i j) →
      (∀ i ∈ sched, Compatible target i j) →
      Good target w j → Good target (sweep succ target w sched) j) := by
  induction sched generalizing w with
  | nil => simp [sweep]
  | cons i tail ih =>
    obtain ⟨tailSafe,tailOrder⟩ := order
    have headMem : i ∈ i :: tail := List.mem_cons_self
    have liftMem : ∀ k, k ∈ tail → k ∈ i :: tail := fun k hk => List.mem_cons_of_mem _ hk
    obtain ⟨doneFields,keptFields⟩ := ih tailOrder
      (fun k hk => faces k (liftMem k hk))
      (fun k hk j hj => consistent k (liftMem k hk) j (liftMem j hj))
      (step succ target w i)
    constructor
    · intro j hj
      rcases List.mem_cons.mp hj with h | ht
      · subst j
        exact keptFields i tailSafe
          (fun k hk => consistent k (liftMem k hk) i headMem)
          (repaired succ target w i (faces i headMem))
      · exact doneFields j ht
    · intro j safe both old
      exact keptFields j (fun k hk => safe k (liftMem k hk))
        (fun k hk => both k (liftMem k hk))
        (preserved succ target w i j (safe i headMem) (both i headMem) old)

theorem fills_from_zero (sched : List α) (order : Schedule succ sched)
    (faces : ∀ i ∈ sched, FaceOK target i)
    (consistent : ∀ i ∈ sched, ∀ j ∈ sched, Compatible target i j) :
    ∀ i ∈ sched, Good target (sweep succ target [] sched) i :=
  (sweep_correct succ target sched order faces consistent []).1

theorem mem_erase (i x : α) (w : List α) : x ∈ erase i w ↔ x ∈ w ∧ x ≠ i := by
  induction w with
  | nil => simp [erase]
  | cons a w ih =>
    by_cases eq : a = i
    · subst a
      have he : erase i (i :: w) = erase i w := by simp [erase]
      rw [he, ih, List.mem_cons]
      constructor
      · rintro ⟨h,ne⟩
        exact ⟨Or.inr h,ne⟩
      · rintro ⟨h,ne⟩
        exact ⟨h.resolve_left ne,ne⟩
    · simp only [erase, ite_eq_right eq, List.mem_cons, ih]
      constructor
      · rintro (same | ⟨inside,ne⟩)
        · subst x
          exact ⟨Or.inl rfl,eq⟩
        · exact ⟨Or.inr inside,ne⟩
      · rintro ⟨same | inside, ne⟩
        · exact Or.inl same
        · exact Or.inr ⟨inside,ne⟩

theorem erase_absent (i : α) (w : List α) (absent : i ∉ w) : erase i w = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ne : a ≠ i := fun e => absent (List.mem_cons.mpr (Or.inl e.symm))
    have ht : i ∉ w := fun h => absent (List.mem_cons_of_mem _ h)
    simp [erase, ne, ih ht]

theorem erase_injective (i : α) (w : List α) (old : InjectiveWord w) :
    InjectiveWord (erase i w) := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    obtain ⟨hf,ht⟩ := old
    by_cases eq : a = i
    · simp only [erase, ite_eq_left eq]
      exact ih ht
    · simp only [erase, ite_eq_right eq]
      exact ⟨fun h => hf ((mem_erase i a w).mp h).1, ih ht⟩

theorem erase_respects (r : α → α → Prop) (i : α) (w : List α) (old : Respects r w) :
    Respects r (erase i w) := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    obtain ⟨hf,ht⟩ := old
    by_cases eq : a = i
    · simp only [erase, ite_eq_left eq]
      exact ih ht
    · simp only [erase, ite_eq_right eq]
      exact ⟨fun x h => hf x ((mem_erase i x w).mp h).1, ih ht⟩

def Legal (r : α → α → Prop) (support : α → Prop) (word : List α) : Prop :=
  InjectiveWord word ∧ Respects r word ∧ (∀ x, x ∈ word ↔ support x)

theorem schedule_of_extension (r : α → α → Prop)
    (query : ∀ i a, succ i a = true ↔ r i a) (w : List α)
    (unique : InjectiveWord w) (ordered : Respects r w) : Schedule succ w := by
  induction w with
  | nil => trivial
  | cons i tail ih =>
    obtain ⟨fresh,uniqueTail⟩ := unique
    obtain ⟨first,orderedTail⟩ := ordered
    refine ⟨?_, ih uniqueTail orderedTail⟩
    intro j member
    constructor
    · intro eq
      exact fresh (eq ▸ member)
    · cases hp : succ j i with
      | false => rfl
      | true => exact False.elim (first j member ((query j i).mp hp))

def Without (support : α → Prop) (i x : α) : Prop := support x ∧ x ≠ i

theorem erase_legal (r : α → α → Prop) (support : α → Prop) (i : α) (w : List α)
    (old : Legal r support w) : Legal r (Without support i) (erase i w) := by
  obtain ⟨unique,ordered,letters⟩ := old
  refine ⟨erase_injective i w unique, erase_respects r i w ordered, ?_⟩
  intro x
  rw [mem_erase, letters]
  rfl

theorem insert_legal (r : α → α → Prop) (support : α → Prop) (i : α)
    (after : α → Bool) (hi : support i) (irrefl : ∀ a, ¬r a a)
    (trans : ∀ {a b c}, r a b → r b c → r a c)
    (query : ∀ a, after a = true ↔ r i a) (w : List α)
    (old : Legal r (Without support i) w) : Legal r support (insert i after w) := by
  obtain ⟨unique,ordered,letters⟩ := old
  have fresh : i ∉ w := fun h => ((letters i).mp h).2 rfl
  refine ⟨insert_injective i after w fresh unique,
    insert_respects r i after irrefl trans query w ordered, ?_⟩
  intro x
  rw [mem_insert, letters]
  constructor
  · rintro (eq | member)
    · simpa [eq] using hi
    · exact member.1
  · intro h
    by_cases eq : x = i
    · exact Or.inl eq
    · exact Or.inr ⟨h,eq⟩

/-- Every term (even a cancelling or zero term) is a legal order. -/
def On (P : List α → Prop) (w : Weight α) : Prop :=
  ∀ term ∈ w, P term.2

theorem on_append (P : List α → Prop) (u v : Weight α) (hu : On P u) (hv : On P v) :
    On P (u ++ v) := by
  induction u with
  | nil => exact hv
  | cons a t ih =>
    intro term mem
    rcases List.mem_cons.mp mem with eq | member
    · subst term
      exact hu a (List.mem_cons_self)
    · exact ih (fun b hb => hu b (List.mem_cons_of_mem _ hb)) term member

theorem on_push (P Q : List α → Prop) (g : List α → List α) (w : Weight α)
    (hw : On P w) (hg : ∀ x, P x → Q (g x)) : On Q (push g w) := by
  intro term mem
  obtain ⟨src, old, eq⟩ := List.mem_map.mp mem
  subst term
  exact hg _ (hw src old)

theorem on_neg (P : List α → Prop) (u : Weight α) (hu : On P u) : On P (neg u) := by
  intro term mem
  obtain ⟨src,old,eq⟩ := List.mem_map.mp mem
  subst term
  exact hu src old

theorem eval_congr_on (u : Weight α) (f g : List α → Int)
    (same : ∀ term ∈ u, f term.2 = g term.2) : eval u f = eval u g := by
  induction u with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨a,x⟩ := head
    change a * f x + eval tail f = a * g x + eval tail g
    rw [same (a,x) (List.mem_cons_self)]
    rw [ih (fun term h => same term (List.mem_cons_of_mem _ h))]

theorem on_sweep (P : List α → Prop) (Q : α → List α → Prop) (sched : List α)
    (hfaces : ∀ i ∈ sched, On (Q i) (target i))
    (hdel : ∀ i ∈ sched, ∀ x, P x → Q i (erase i x))
    (hins : ∀ i ∈ sched, ∀ x, Q i x → P (insert i (succ i) x))
    (w : Weight α) (hw : On P w) : On P (sweep succ target w sched) := by
  induction sched generalizing w with
  | nil => exact hw
  | cons i tail ih =>
    have h : i ∈ i :: tail := List.mem_cons_self
    have liftMem : ∀ k, k ∈ tail → k ∈ i :: tail := fun k hk => List.mem_cons_of_mem _ hk
    apply ih (fun k hk => hfaces k (liftMem k hk)) (fun k hk => hdel k (liftMem k hk))
      (fun k hk => hins k (liftMem k hk)) (step succ target w i)
    apply on_append _ _ _ hw
    apply on_push (Q i) _ _ _ _ (hins i h)
    apply on_append _ _ _ (hfaces i h)
    exact on_neg _ _ (on_push P _ _ _ hw (hdel i h))

/-- A constructive filling with finite integer coefficients, supported entirely
    on linear extensions of the specified finite poset, realizing all given
    codimension-one marginals. Indices of the support are enumerated by sched. -/
theorem finite_poset_filling (r : α → α → Prop) (support : α → Prop)
    (sched : List α) (processing : Legal r support sched)
    (irrefl : ∀ a, ¬ r a a) (trans : ∀ {a b c}, r a b → r b c → r a c)
    (query : ∀ i a, succ i a = true ↔ r i a)
    (valid : ∀ i ∈ sched, On (Legal r (Without support i)) (target i))
    (consistent : ∀ i ∈ sched, ∀ j ∈ sched, Compatible target i j) :
    On (Legal r support) (sweep succ target [] sched) ∧
    ∀ i, support i → Good target (sweep succ target [] sched) i := by
  have order := schedule_of_extension succ r query sched processing.1 processing.2.1
  have covers := processing.2.2
  constructor
  · apply on_sweep succ target (Legal r support) (fun i => Legal r (Without support i))
      sched valid (fun i _ => erase_legal r support i)
      (fun i hi => insert_legal r support i (succ i) ((covers i).mp hi) irrefl trans (query i))
    intro term mem
    cases mem
  · intro i hi
    apply fills_from_zero succ target sched order _ consistent i ((covers i).mpr hi)
    intro j hj f
    apply eval_congr_on
    intro term member
    have face := valid j hj term member
    have absent : j ∉ term.2 := fun contains => ((face.2.2 j).mp contains).2 rfl
    rw [erase_absent j term.2 absent]

def mass (w : Weight α) : Int := eval w (fun _ => 1)

theorem mass_of_good (w : Weight α) (i : α) (good : Good target w i) :
    mass w = mass (target i) :=
  good (fun _ => 1)

def coefficient (w : Weight α) (word : List α) : Int :=
  eval w (fun x => if x = word then 1 else 0)

theorem marginal_coefficient (w : Weight α) (i : α) (good : Good target w i)
    (word : List α) : coefficient (push (erase i) w) word = coefficient (target i) word := by
  unfold coefficient
  rw [eval_push]
  exact good (fun x => if x = word then 1 else 0)

theorem empty_base : mass ([(1,[])] : Weight α) = 1 := rfl

#print axioms finite_poset_filling
#print axioms mass_of_good
#print axioms marginal_coefficient
#print axioms empty_base

#print axioms erase_insert_other
#print axioms repaired
#print axioms preserved
#print axioms sweep_correct
#print axioms fills_from_zero

end SignedMargins

namespace SignedMargins

variable {α : Type} [DecidableEq α]

/-- The presentation list is in a fixed reference order. Insert its letters
    recursively to obtain a processing order extending the partial order. -/
def processingOrder (succ : α → α → Bool) : List α → List α
  | [] => []
  | a :: s => insert a (succ a) (processingOrder succ s)

theorem processing_mem (succ : α → α → Bool) (s : List α) (x : α) :
    x ∈ processingOrder succ s ↔ x ∈ s := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [processingOrder, mem_insert, List.mem_cons, ih]

theorem processing_legal (succ : α → α → Bool) (r : α → α → Prop)
    (irrefl : ∀ a, ¬r a a) (trans : ∀ {a b c}, r a b → r b c → r a c)
    (query : ∀ i a, succ i a = true ↔ r i a)
    (s : List α) (distinct : InjectiveWord s) :
    Legal r (fun x => x ∈ s) (processingOrder succ s) := by
  induction s with
  | nil => exact ⟨True.intro, True.intro, fun _ => Iff.rfl⟩
  | cons a s ih =>
    obtain ⟨fresh, unique⟩ := distinct
    obtain ⟨nodup, ordered, _⟩ := ih unique
    exact ⟨insert_injective a _ _ (fun h => fresh ((processing_mem succ s a).mp h)) nodup,
      insert_respects r a _ irrefl trans (query a) _ ordered, processing_mem succ (a :: s)⟩

theorem erase_length_le (i : α) (s : List α) : (erase i s).length ≤ s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons a s ih =>
    by_cases eq : a = i
    · simpa [erase, eq] using Nat.le_trans ih (Nat.le_succ _)
    · simpa [erase, eq] using Nat.succ_le_succ ih

theorem erase_length_lt (i : α) (s : List α) (member : i ∈ s) :
    (erase i s).length < s.length := by
  induction s with
  | nil => cases member
  | cons a s ih =>
    by_cases eq : a = i
    · simpa [erase, eq] using Nat.lt_succ_of_le (erase_length_le i s)
    · have tail := (List.mem_cons.mp member).resolve_left (Ne.symm eq)
      simpa [erase, eq] using Nat.succ_lt_succ (ih tail)

/-- Each support is encoded by its list in reference order. Deletion preserves
    this presentation. The value on an absent label is never used by a sweep. -/
def globalWeight (succ : α → α → Bool) (s : List α) : Weight α :=
  match s with
  | [] => [(1, [])]
  | a :: t => sweep succ
      (fun i => if _member : i ∈ a :: t then globalWeight succ (erase i (a :: t)) else [])
      [] (processingOrder succ (a :: t))
termination_by s.length
decreasing_by exact erase_length_lt _ _ _member

theorem global_empty (succ : α → α → Bool) : globalWeight succ [] = [(1, [])] := by
  rw [globalWeight]

def faceWeight (succ : α → α → Bool) (s : List α) (i : α) : Weight α :=
  if i ∈ s then globalWeight succ (erase i s) else []

theorem globalWeight_cons (succ : α → α → Bool) (a : α) (s : List α) :
    globalWeight succ (a :: s) =
    sweep succ (faceWeight succ (a :: s)) [] (processingOrder succ (a :: s)) := by
  rw [globalWeight]
  rfl

/-- All faces in this statement are computed by the same global function. -/
structure FamilyLaws (r : α → α → Prop) (succ : α → α → Bool) (s : List α) : Prop where
  support : On (Legal r (fun x => x ∈ s)) (globalWeight succ s)
  marginal : ∀ i ∈ s, ∀ f : List α → Int,
    eval (globalWeight succ s) (fun x => f (erase i x)) = eval (globalWeight succ (erase i s)) f
  unitMass : mass (globalWeight succ s) = 1

theorem global_family (succ : α → α → Bool) (r : α → α → Prop)
    (irrefl : ∀ a, ¬r a a) (trans : ∀ {a b c}, r a b → r b c → r a c)
    (query : ∀ i a, succ i a = true ↔ r i a)
    (s : List α) (distinct : InjectiveWord s) : FamilyLaws r succ s := by
  match s with
  | [] =>
    constructor
    · rw [globalWeight]
      intro t ht
      have eq : t = (1, []) := by simpa using ht
      subst t
      exact ⟨True.intro, True.intro, fun _ => Iff.rfl⟩
    · intro i hi
      cases hi
    · rw [globalWeight]
      exact empty_base
  | a :: s =>
    let S := a :: s
    have small (i : α) (_hi : i ∈ S) : FamilyLaws r succ (erase i S) :=
      global_family succ r irrefl trans query (erase i S) (erase_injective i S distinct)
    have law (i : α) (hi : i ∈ S) :
        faceWeight succ S i = globalWeight succ (erase i S) := by simp [faceWeight, hi]
    have order := processing_legal succ r irrefl trans query S distinct
    have valid (i : α) (hi : i ∈ processingOrder succ S) :
        On (Legal r (Without (fun x => x ∈ S) i)) (faceWeight succ S i) := by
      have h := (processing_mem succ S i).mp hi
      rw [law i h]
      intro term ht
      obtain ⟨uniq, ext, supp⟩ := (small i h).support term ht
      exact ⟨uniq, ext, fun x => (supp x).trans (mem_erase i x S)⟩
    have compatible (i : α) (hi : i ∈ processingOrder succ S)
        (j : α) (hj : j ∈ processingOrder succ S) : Compatible (faceWeight succ S) i j := by
      have imem := (processing_mem succ S i).mp hi
      have jmem := (processing_mem succ S j).mp hj
      intro f
      by_cases eq : i = j
      · subst j
        rfl
      · rw [law i imem, law j jmem,
            (small i imem).marginal j ((mem_erase i j S).mpr ⟨jmem, Ne.symm eq⟩),
            (small j jmem).marginal i ((mem_erase j i S).mpr ⟨imem, eq⟩),
            erase_comm j i]
    have filled := finite_poset_filling succ (faceWeight succ S) r (fun x => x ∈ S)
      (processingOrder succ S) order irrefl trans query valid compatible
    have form : globalWeight succ S = sweep succ (faceWeight succ S) [] (processingOrder succ S) :=
      globalWeight_cons succ a s
    have marginal (i : α) (hi : i ∈ S) (f : List α → Int) :
        eval (globalWeight succ S) (fun x => f (erase i x)) = eval (globalWeight succ (erase i S)) f := by
      rw [form, ← law i hi]
      exact filled.2 i hi f
    refine ⟨form ▸ filled.1, marginal, ?_⟩
    have head : a ∈ S := List.mem_cons_self
    exact (marginal a head (fun _ => 1)).trans (small a head).unitMass
termination_by s.length
decreasing_by exact erase_length_lt _ _ _hi

/-- Apply a list of deletions from left to right, allowing repetitions and
    labels that are absent from the support. -/
def eraseMany : List α → List α → List α
  | [], s => s
  | i :: is, s => eraseMany is (erase i s)

theorem global_marginal_any (r : α → α → Prop) (succ : α → α → Bool)
    (s : List α) (law : FamilyLaws r succ s) (i : α) (f : List α → Int) :
    eval (globalWeight succ s) (fun x => f (erase i x)) =
      eval (globalWeight succ (erase i s)) f := by
  by_cases hi : i ∈ s
  · exact law.marginal i hi f
  · rw [erase_absent i s hi]
    apply eval_congr_on
    intro term mem
    have absent : i ∉ term.2 := fun h => hi (((law.support term mem).2.2 i).mp h)
    rw [erase_absent i term.2 absent]

theorem global_iterated_restriction (succ : α → α → Bool) (r : α → α → Prop)
    (irrefl : ∀ a, ¬r a a) (trans : ∀ {a b c}, r a b → r b c → r a c)
    (query : ∀ i a, succ i a = true ↔ r i a)
    (drop s : List α) (distinct : InjectiveWord s) (f : List α → Int) :
    eval (globalWeight succ s) (fun w => f (eraseMany drop w)) =
      eval (globalWeight succ (eraseMany drop s)) f := by
  induction drop generalizing s with
  | nil => rfl
  | cons i is ih =>
    exact (global_marginal_any r succ s (global_family succ r irrefl trans query s distinct)
      i (fun w => f (eraseMany is w))).trans (ih (erase i s) (erase_injective i s distinct))

theorem eraseMany_nil (drop : List α) : eraseMany drop [] = [] := by
  induction drop with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem eraseMany_cons (drop : List α) (x : α) (xs : List α) :
    eraseMany drop (x :: xs) =
    if x ∈ drop then eraseMany drop xs else x :: eraseMany drop xs := by
  induction drop generalizing xs with
  | nil => simp [eraseMany]
  | cons i is ih =>
    by_cases eq : x = i
    · subst x
      simp [eraseMany, erase, List.mem_cons]
    · simp only [eraseMany, erase, List.mem_cons, eq, false_or]
      exact ih (erase i xs)

/-- Restricting to a target's letters in a larger support is just filtering
    each word. All that is used about that word is containment in the support. -/
theorem eraseMany_complement (s t w : List α) (inside : ∀ x ∈ w, x ∈ s) :
    eraseMany (s.filter (fun x => decide (x ∉ t))) w =
      w.filter (fun x => decide (x ∈ t)) := by
  induction w with
  | nil => exact eraseMany_nil _
  | cons x xs ih =>
    have hs := inside x (List.mem_cons_self)
    have tail := ih (fun y hy => inside y (List.mem_cons_of_mem _ hy))
    rw [eraseMany_cons, tail]
    by_cases h : x ∈ t <;> simp [List.mem_filter, hs, h]

theorem respects_filter (r : α → α → Prop) (p : α → Bool) (s : List α)
    (ordered : Respects r s) : Respects r (s.filter p) := by
  induction s with
  | nil => trivial
  | cons a s ih =>
    obtain ⟨first,tail⟩ := ordered
    cases h : p a with
    | false => simpa [List.filter,h] using ih tail
    | true =>
      simp only [List.filter,h]
      exact ⟨fun x hx => first x (List.mem_filter.mp hx).1, ih tail⟩

/-- Two lists in the same strict total reference order and with the same
    letters coincide. Only comparability of distinct labels is needed here. -/
theorem ordered_presentation_unique (ref : α → α → Prop)
    (compare : ∀ {a b}, a ≠ b → ref a b ∨ ref b a)
    (s t : List α) (uniqueS : InjectiveWord s) (uniqueT : InjectiveWord t)
    (orderedS : Respects ref s) (orderedT : Respects ref t)
    (same : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons b t => exact nomatch ((same b).mpr (List.mem_cons_self))
  | cons a s ih =>
    cases t with
    | nil => exact nomatch ((same a).mp (List.mem_cons_self))
    | cons b t =>
      obtain ⟨freshS, noDupS⟩ := uniqueS
      obtain ⟨freshT, noDupT⟩ := uniqueT
      obtain ⟨firstS, ordTailS⟩ := orderedS
      obtain ⟨firstT, ordTailT⟩ := orderedT
      have ab : a = b := by
        by_cases h : a = b
        · exact h
        · have ain := (List.mem_cons.mp ((same a).mp (List.mem_cons_self))).resolve_left h
          have bin := (List.mem_cons.mp ((same b).mpr (List.mem_cons_self))).resolve_left (Ne.symm h)
          exact False.elim ((compare h).elim (firstT a ain) (firstS b bin))
      subst b
      congr 1
      apply ih t noDupS noDupT ordTailS ordTailT
      intro x
      by_cases eq : x = a
      · subst x
        exact ⟨fun h => (freshS h).elim, fun h => (freshT h).elim⟩
      · simpa [List.mem_cons, eq] using same x

theorem injective_filter (p : α → Bool) (s : List α) (distinct : InjectiveWord s) :
    InjectiveWord (s.filter p) := by
  induction s with
  | nil => trivial
  | cons a s ih =>
    obtain ⟨fresh,tail⟩ := distinct
    cases h : p a with
    | false => simpa [List.filter,h] using ih tail
    | true =>
      simp only [List.filter,h]
      exact ⟨fun mem => fresh (List.mem_filter.mp mem).1, ih tail⟩

/-- Projective compatibility for any inclusion of independently presented
    finite supports in a common reference order. The two input lists need
    not themselves extend the given partial order. -/
theorem global_subsupport (succ : α → α → Bool) (r : α → α → Prop)
    (irrefl : ∀ a, ¬r a a) (trans : ∀ {a b c}, r a b → r b c → r a c)
    (query : ∀ i a, succ i a = true ↔ r i a)
    (ref : α → α → Prop) (compare : ∀ {a b}, a ≠ b → ref a b ∨ ref b a)
    (s t : List α) (uniqS : InjectiveWord s) (uniqT : InjectiveWord t)
    (ordS : Respects ref s) (ordT : Respects ref t) (sub : ∀ x ∈ t, x ∈ s)
    (f : List α → Int) :
    eval (globalWeight succ s) (fun w => f (w.filter (fun x => decide (x ∈ t)))) =
      eval (globalWeight succ t) f := by
  let drop := s.filter (fun x => decide (x ∉ t))
  have filtered : s.filter (fun x => decide (x ∈ t)) = t := by
    apply ordered_presentation_unique ref compare _ _ (injective_filter _ s uniqS) uniqT
      (respects_filter ref _ s ordS) ordT
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hx => ⟨sub x hx,hx⟩⟩
  have face : eraseMany drop s = t :=
    (eraseMany_complement s t s (fun _ h => h)).trans filtered
  have marginal := global_iterated_restriction succ r irrefl trans query drop s uniqS f
  rw [face] at marginal
  rw [← marginal]
  apply eval_congr_on
  intro term mem
  have supp := (global_family succ r irrefl trans query s uniqS).support term mem
  rw [eraseMany_complement s t term.2 (fun x hx => (supp.2.2 x).mp hx)]

#print axioms globalWeight
#print axioms global_empty
#print axioms global_family
#print axioms global_iterated_restriction
#print axioms global_subsupport

end SignedMargins
