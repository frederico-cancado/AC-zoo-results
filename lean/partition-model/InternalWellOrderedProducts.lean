import InternalLexicographicOrder
import InternalWellOrderCodes
import InternalFiniteLinearOrder
import InternalSetOperations

/-! Lexicographic products of internal well-orders. -/

namespace OAI.PartitionConsistency.InternalWellOrderedProducts

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalOrdinalBounds InternalSetOperations InternalWellOrderCodes InternalFiniteLinearOrder
open InternalLexicographicOrder

variable {M : Type*} (E : M → M → Prop)

def PairLex (relA relB p q : M) : Prop :=
  ∃ a b c d, OrderedPairSpec E p a b ∧ OrderedPairSpec E q c d ∧
    (EdgeSpec E relA a c ∨ (a = c ∧ EdgeSpec E relB b d))

def pairLex {n : ℕ} (relA relB p q : Fin n) : Formula n :=
  rename ![relA, relB, p, q] (.ex (.ex (.ex (.ex ((orderedPair 2 4 5).conj
    ((orderedPair 3 6 7).conj ((edge 0 4 6).disj
      ((Formula.equal 4 6).conj (edge 1 5 7)))))))) : Formula 4)

theorem realize_pairLex {n : ℕ} (v : Fin n → M) (relA relB p q : Fin n) :
    Realize E v (pairLex relA relB p q) ↔ PairLex E (v relA) (v relB) (v p) (v q) := by
  simp [pairLex, PairLex, Realize, realize_orderedPair, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

theorem exists_pairLexMinimum (model : Models E ZF) {a b c s relA relB : M}
    (hA : WellOrderCode E a relA) (hB : WellOrderCode E b relB)
    (hC : Realize E ![c, a, b] (cartesian 0 1 2))
    (hSub : ∀ w, E w s → E w c) (inhabited : ∃ w, E w s) :
    ∃ m, E m s ∧ ∀ w, E w s → ¬ PairLex E relA relB w m := by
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
  obtain ⟨i, hi, minI⟩ := hA.minimum project
    (fun u hu => ((pr u).mp hu).1) ⟨x, (pr x).mpr ⟨hx, y, w, hw, hPair⟩⟩
  let second : Formula 3 := appears 0 1 2
  obtain ⟨fiber, hFiber⟩ := (SetLanguage.realize_separation E second).mp
    (model _ (IsZFAxiom.separation second)) ![s, i] b
  have fb (j : M) : E j fiber ↔ E j b ∧ Appears E s i j :=
    (hFiber j).trans (and_congr_right fun _ => realize_appears E (Fin.snoc ![s, i] j) 0 1 2)
  obtain ⟨j, w', hw', p'⟩ := ((pr i).mp hi).2
  obtain ⟨k, hk, minK⟩ := hB.minimum fiber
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
Cartesian product of two internal well-orders. -/
theorem pairLex_linear (model : Models E ZF) {a b c relA relB : M}
    (hA : WellOrderCode E a relA) (hB : WellOrderCode E b relB)
    (hC : Realize E ![c, a, b] (cartesian 0 1 2)) :
    (∀ p, E p c → ¬ PairLex E relA relB p p) ∧
    (∀ p q r, E p c → E q c → E r c → PairLex E relA relB p q → PairLex E relA relB q r → PairLex E relA relB p r) ∧
    (∀ p q, E p c → E q c → p = q ∨ PairLex E relA relB p q ∨ PairLex E relA relB q p) := by
  have lA : LinearOn E relA a := ⟨hA.irrefl, hA.trans, hA.total⟩
  have lB : LinearOn E relB b := ⟨hB.irrefl, hB.trans, hB.total⟩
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


private def pairLexMember : Formula 3 :=
  .ex (.ex ((orderedPair 2 3 4).conj (pairLex 0 1 3 4)))

private theorem realize_pairLexMember (relA relB pair : M) :
    Realize E (Fin.snoc ![relA, relB] pair) pairLexMember ↔
      ∃ x y, OrderedPairSpec E pair x y ∧ PairLex E relA relB x y := by
  simp [pairLexMember, Realize, realize_orderedPair, realize_pairLex]

/-- The lexicographic product of two internal well-orders is an internal
well-order, with its comparison represented by a set. -/
theorem exists_lexProductWellOrder (model : Models E ZF) {a b product relA relB : M}
    (orderA : WellOrderCode E a relA) (orderB : WellOrderCode E b relB)
    (cart : Realize E ![product, a, b] (cartesian 0 1 2)) :
    ∃ rel, WellOrderCode E product rel ∧ ∀ x y, E x product → E y product →
      (EdgeSpec E rel x y ↔ PairLex E relA relB x y) := by
  obtain ⟨square, squareSpec⟩ := exists_cartesian E model product product
  obtain ⟨rel, spec⟩ := (realize_separation E pairLexMember).mp
    (model _ (IsZFAxiom.separation pairLexMember)) ![relA, relB] square
  have member (p : M) : E p rel ↔ E p square ∧
      ∃ x y, OrderedPairSpec E p x y ∧ PairLex E relA relB x y :=
    (spec p).trans (and_congr_right fun _ => realize_pairLexMember E relA relB p)
  have edges (x y : M) (hx : E x product) (hy : E y product) :
      EdgeSpec E rel x y ↔ PairLex E relA relB x y := by
    constructor
    · rintro ⟨p, hp, pair⟩
      obtain ⟨_, u, v, otherPair, lex⟩ := (member p).mp hp
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E otherPair pair
      exact lex
    · intro lex
      obtain ⟨p, pair⟩ := orderedPair_exists E model x y
      exact ⟨p, (member p).mpr ⟨((realize_cartesian E ![square, product, product] 0 1 2).mp squareSpec p).mpr
        ⟨x, y, hx, hy, pair⟩, x, y, pair, lex⟩, pair⟩
  obtain ⟨irrefl, trans, total⟩ := pairLex_linear E model orderA orderB cart
  refine ⟨rel, ⟨?_, ?_, ?_, ?_⟩, edges⟩
  · intro x hx before
    exact irrefl x hx ((edges x x hx hx).mp before)
  · intro x y z hx hy hz xy yz
    exact (edges x z hx hz).mpr (trans x y z hx hy hz ((edges x y hx hy).mp xy) ((edges y z hy hz).mp yz))
  · intro x y hx hy
    rcases total x y hx hy with eq | before | after
    · exact .inl eq
    · exact .inr (.inl ((edges x y hx hy).mpr before))
    · exact .inr (.inr ((edges y x hy hx).mpr after))
  · intro subset sub inhabited
    obtain ⟨least, leastIn, minimal⟩ := exists_pairLexMinimum E model orderA orderB cart sub inhabited
    exact ⟨least, leastIn, fun other otherIn before => minimal other otherIn
      ((edges other least (sub other otherIn) (sub least leastIn)).mp before)⟩

#print axioms exists_lexProductWellOrder
#print axioms exists_pairLexMinimum
#print axioms pairLex_linear

end OAI.PartitionConsistency.InternalWellOrderedProducts
