import InternalOrdinalBounds

/-!
# Lexicographic order of two internal ordinals

The lexicographic comparison is first-order definable on the internal
Cartesian product. Every internally nonempty subset has a minimum, obtained
by separate minimization of its first and second coordinates.
-/

namespace OAI.PartitionConsistency.InternalLexicographicOrder

open Formula SetLanguage InternalGraphs InternalSlices InternalOrdinalBounds

variable {M : Type*} (E : M → M → Prop)

def Lex (p q : M) : Prop :=
  ∃ a b c d, OrderedPairSpec E p a b ∧ OrderedPairSpec E q c d ∧
    (E a c ∨ (a = c ∧ E b d))

def lex {n : ℕ} (p q : Fin n) : Formula n :=
  rename ![p, q] (.ex (.ex (.ex (.ex ((orderedPair 0 2 3).conj ((orderedPair 1 4 5).conj
    ((Formula.mem 2 4).disj ((Formula.equal 2 4).conj (Formula.mem 3 5)))))))) : Formula 2)

theorem realize_lex {n : ℕ} (v : Fin n → M) (p q : Fin n) :
    Realize E v (lex p q) ↔ Lex E (v p) (v q) := by
  simp [lex, Lex, Realize, realize_orderedPair, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def Appears (s a b : M) : Prop := ∃ p, E p s ∧ OrderedPairSpec E p a b

def appears {n : ℕ} (s a b : Fin n) : Formula n :=
  rename ![s, a, b] (.ex ((Formula.mem 3 0).conj (orderedPair 3 1 2)) : Formula 3)

theorem realize_appears {n : ℕ} (v : Fin n → M) (s a b : Fin n) :
    Realize E v (appears s a b) ↔ Appears E (v s) (v a) (v b) := by
  simp [appears, Appears, Realize, realize_orderedPair, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

/-- Every nonempty internal subset of the product has a lexicographic minimum. -/
theorem exists_lexMinimum (model : Models E ZF) {a b c s : M}
    (hA : Realize E ![a] (ordinal 0)) (hB : Realize E ![b] (ordinal 0))
    (hC : Realize E ![c, a, b] (cartesian 0 1 2))
    (hSub : ∀ w, E w s → E w c) (inhabited : ∃ w, E w s) :
    ∃ m, E m s ∧ ∀ w, E w s → ¬ Lex E w m := by
  let first : Formula 2 := .ex (appears 0 1 2)
  have firstMeaning (x : M) : Realize E (Fin.snoc ![s] x) first ↔ ∃ y, Appears E s x y := by
    simp [first, Realize, realize_appears]
  obtain ⟨project, hProject⟩ := (SetLanguage.realize_separation E first).mp
    (model _ (IsZFAxiom.separation first)) ![s] a
  have pr (x : M) : E x project ↔ E x a ∧ ∃ y, Appears E s x y :=
    (hProject x).trans (and_congr_right fun _ => firstMeaning x)
  have cart := (realize_cartesian E ![c, a, b] 0 1 2).mp hC
  have coords {p x y : M} (hp : E p s) (pair : OrderedPairSpec E p x y) : E x a ∧ E y b := by
    obtain ⟨u, v, hU, hV, pair'⟩ := (cart p).mp (hSub p hp)
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair' pair
    exact ⟨hU, hV⟩
  obtain ⟨w, hw⟩ := inhabited
  obtain ⟨x, y, hx, _, hPair⟩ := (cart w).mp (hSub w hw)
  obtain ⟨i, hi, minI⟩ := (realize_membershipWellFounded E ![a] 0).mp hA.2.2 project
    (fun u hu => ((pr u).mp hu).1) ⟨x, (pr x).mpr ⟨hx, y, w, hw, hPair⟩⟩
  let second : Formula 3 := appears 0 1 2
  obtain ⟨fiber, hFiber⟩ := (SetLanguage.realize_separation E second).mp
    (model _ (IsZFAxiom.separation second)) ![s, i] b
  have fb (j : M) : E j fiber ↔ E j b ∧ Appears E s i j :=
    (hFiber j).trans (and_congr_right fun _ => realize_appears E (Fin.snoc ![s, i] j) 0 1 2)
  obtain ⟨j, w', hw', p'⟩ := ((pr i).mp hi).2
  obtain ⟨k, hk, minK⟩ := (realize_membershipWellFounded E ![b] 0).mp hB.2.2 fiber
    (fun v hv => ((fb v).mp hv).1) ⟨j, (fb j).mpr ⟨(coords hw' p').2, w', hw', p'⟩⟩
  obtain ⟨m, hm, pair⟩ := ((fb k).mp hk).2
  refine ⟨m, hm, ?_⟩
  intro p hp before
  obtain ⟨u, v, i', k', pairP, pairM, order⟩ := before
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairM pair
  rcases order with lt | ⟨eq, lt⟩
  · exact minI u ((pr u).mpr ⟨(coords hp pairP).1, v, p, hp, pairP⟩) lt
  · subst u
    exact minK v ((fb v).mpr ⟨(coords hp pairP).2, p, hp, pairP⟩) lt

/-- The definable lexicographic comparison is a strict linear order on the
Cartesian product of two internal ordinals. -/
theorem lex_linear (model : Models E ZF) {a b c : M}
    (hA : Realize E ![a] (ordinal 0)) (hB : Realize E ![b] (ordinal 0))
    (hC : Realize E ![c, a, b] (cartesian 0 1 2)) :
    (∀ p, E p c → ¬ Lex E p p) ∧
    (∀ p q r, E p c → E q c → E r c → Lex E p q → Lex E q r → Lex E p r) ∧
    (∀ p q, E p c → E q c → p = q ∨ Lex E p q ∨ Lex E q p) := by
  have lA := (realize_membershipLinear E ![a] 0).mp hA.2.1
  have lB := (realize_membershipLinear E ![b] 0).mp hB.2.1
  have cart := (realize_cartesian E ![c, a, b] 0 1 2).mp hC
  have coords {p x y : M} (hp : E p c) (pair : OrderedPairSpec E p x y) : E x a ∧ E y b := by
    obtain ⟨u, v, hu, hv, pair'⟩ := (cart p).mp hp
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair' pair
    exact ⟨hu, hv⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp before
    obtain ⟨x, y, x', y', pair, pair', lt⟩ := before
    obtain ⟨eqX, eqY⟩ := orderedPair_injective E pair' pair
    subst x'
    subst y'
    obtain ⟨hx, hy⟩ := coords hp pair
    exact lt.elim (lA.1 x hx) (fun h => lB.1 y hy h.2)
  · intro p q r hp hq hr lpq lqr
    obtain ⟨x, y, u, v, pairP, pairQ, first⟩ := lpq
    obtain ⟨u', v', z, w, pairQ', pairR, second⟩ := lqr
    obtain ⟨eqU, eqV⟩ := orderedPair_injective E pairQ' pairQ
    subst u'
    subst v'
    obtain ⟨hx, hy⟩ := coords hp pairP
    obtain ⟨hu, hv⟩ := coords hq pairQ
    obtain ⟨hz, hw⟩ := coords hr pairR
    refine ⟨x, y, z, w, pairP, pairR, ?_⟩
    rcases first with hxu | ⟨exu, hyv⟩
    · rcases second with huz | ⟨euz, _⟩
      · exact .inl (lA.2.1 x u z hx hu hz hxu huz)
      · exact .inl (euz ▸ hxu)
    · rcases second with huz | ⟨euz, hvw⟩
      · exact .inl (exu.symm ▸ huz)
      · exact .inr ⟨exu.trans euz, lB.2.1 y v w hy hv hw hyv hvw⟩
  · intro p q hp hq
    obtain ⟨x, y, hx, hy, pairP⟩ := (cart p).mp hp
    obtain ⟨u, v, hu, hv, pairQ⟩ := (cart q).mp hq
    rcases lA.2.2 x u hx hu with eq | lt | gt
    · rcases lB.2.2 y v hy hv with eq' | lt | gt
      · subst u
        subst v
        exact .inl (orderedPair_unique E model pairP pairQ)
      · exact .inr (.inl ⟨x, y, u, v, pairP, pairQ, .inr ⟨eq, lt⟩⟩)
      · exact .inr (.inr ⟨u, v, x, y, pairQ, pairP, .inr ⟨eq.symm, gt⟩⟩)
    · exact .inr (.inl ⟨x, y, u, v, pairP, pairQ, .inl lt⟩)
    · exact .inr (.inr ⟨u, v, x, y, pairQ, pairP, .inl gt⟩)

/-- An internal well-order supports induction for each first-order formula
with parameters. Separation produces the set of counterexamples. -/
theorem internal_wellOrder_induction {n : ℕ} (model : Models E ZF) {domain : M}
    {before : M → M → Prop}
    (minimum : ∀ s, (∀ x, E x s → E x domain) → (∃ x, E x s) →
      ∃ m, E m s ∧ ∀ w, E w s → ¬ before w m)
    (p : Formula (n + 1)) (v : Fin n → M)
    (step : ∀ x, E x domain →
      (∀ y, E y domain → before y x → Realize E (Fin.snoc v y) p) → Realize E (Fin.snoc v x) p) :
    ∀ x, E x domain → Realize E (Fin.snoc v x) p := by
  classical
  obtain ⟨counterexamples, spec⟩ := (SetLanguage.realize_separation E p.neg).mp
    (model _ (IsZFAxiom.separation p.neg)) v domain
  have mem (x : M) : E x counterexamples ↔ E x domain ∧ ¬ Realize E (Fin.snoc v x) p := spec x
  intro x hx
  by_contra notP
  obtain ⟨m, hM, hLeast⟩ := minimum counterexamples (fun y hy => ((mem y).mp hy).1)
    ⟨x, (mem x).mpr ⟨hx, notP⟩⟩
  have mCounter := (mem m).mp hM
  apply mCounter.2 (step m mCounter.1 ?_)
  intro y hy hBefore
  by_contra hyP
  exact hLeast y ((mem y).mpr ⟨hy, hyP⟩) hBefore

end OAI.PartitionConsistency.InternalLexicographicOrder
