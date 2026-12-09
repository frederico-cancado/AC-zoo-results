import InternalFiniteSets
import InternalLexicographicOrder

/-!
# Finite coinitial sets of internal ordinal pairs

The lexicographically first pair covers its coordinatewise upper cone. All
remaining second coordinates lie below that pair's second coordinate. This
allows first-order induction on the second ordinal and needs no internal choice.
-/

namespace OAI.PartitionConsistency.InternalOrdinalPairBases

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
open InternalFiniteSets InternalLexicographicOrder InternalOrdinalBounds

variable {M : Type*} (E : M → M → Prop)

def CoordinateLE (p q : M) : Prop :=
  ∃ a b c d, OrderedPairSpec E p a b ∧ OrderedPairSpec E q c d ∧
    (E a c ∨ a = c) ∧ (E b d ∨ b = d)

def coordinateLE {n : ℕ} (p q : Fin n) : Formula n :=
  let compare : Formula 6 := (orderedPair 0 2 3).conj ((orderedPair 1 4 5).conj
    (((Formula.mem 2 4).disj (Formula.equal 2 4)).conj
      ((Formula.mem 3 5).disj (Formula.equal 3 5))))
  rename ![p, q] (.ex (.ex (.ex (.ex compare))))

theorem realize_coordinateLE {n : ℕ} (v : Fin n → M) (p q : Fin n) :
    Realize E v (coordinateLE p q) ↔ CoordinateLE E (v p) (v q) := by
  simp [coordinateLE, CoordinateLE, Realize, realize_orderedPair, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

def coordinateCoinitial {n : ℕ} (basis s : Fin n) : Formula n :=
  rename ![basis, s] (.all ((Formula.mem 2 1).imp
    (.ex ((Formula.mem 3 0).conj (coordinateLE 3 2)))) : Formula 2)

def finiteCoinitial {n : ℕ} (s : Fin n) : Formula n :=
  rename ![s] (.ex ((subset 1 0).conj ((finiteSet 1).conj (coordinateCoinitial 1 0))) : Formula 1)

def HasFiniteCoinitial (s : M) : Prop :=
  ∃ basis, (∀ x, E x basis → E x s) ∧ Realize E ![basis] finiteFormula ∧
    ∀ x, E x s → ∃ y, E y basis ∧ CoordinateLE E y x

theorem realize_coordinateCoinitial {n : ℕ} (v : Fin n → M) (basis s : Fin n) :
    Realize E v (coordinateCoinitial basis s) ↔ ∀ x, E x (v s) →
      ∃ y, E y (v basis) ∧ CoordinateLE E y x := by
  simp [coordinateCoinitial, Realize, realize_coordinateLE, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

theorem realize_finiteCoinitial {n : ℕ} (v : Fin n → M) (s : Fin n) :
    Realize E v (finiteCoinitial s) ↔ HasFiniteCoinitial E (v s) := by
  simp [finiteCoinitial, HasFiniteCoinitial, Realize, realize_subset, realize_finiteSet,
    realize_coordinateCoinitial, Function.comp_def, Fin.snoc]

def secondBound {n : ℕ} (s cap : Fin n) : Formula n :=
  rename ![s, cap] (.all ((Formula.mem 2 0).imp
    (.ex (.ex ((orderedPair 2 3 4).conj (Formula.mem 4 1))))) : Formula 2)

def SecondBound (s cap : M) : Prop :=
  ∀ p, E p s → ∃ x y, OrderedPairSpec E p x y ∧ E y cap

theorem realize_secondBound {n : ℕ} (v : Fin n → M) (s cap : Fin n) :
    Realize E v (secondBound s cap) ↔ SecondBound E (v s) (v cap) := by
  simp [secondBound, SecondBound, Realize, realize_orderedPair, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

def boundedClaim : Formula 2 :=
  .all (((subset 2 0).conj (secondBound 2 1)).imp (finiteCoinitial 2))

def BoundedClaim (c cap : M) : Prop :=
  ∀ s, (∀ p, E p s → E p c) → SecondBound E s cap → HasFiniteCoinitial E s

theorem realize_boundedClaim (c cap : M) :
    Realize E (Fin.snoc ![c] cap) boundedClaim ↔ BoundedClaim E c cap := by
  simp only [boundedClaim, BoundedClaim, Realize, realize_subset, realize_secondBound,
    realize_finiteCoinitial, and_imp]
  rfl

private theorem basis_step (model : Models E ZF) {a b c s : M}
    (hA : Realize E ![a] (ordinal 0)) (hB : Realize E ![b] (ordinal 0))
    (hC : Realize E ![c, a, b] (cartesian 0 1 2))
    (sub : ∀ p, E p s → E p c)
    (lower : ∀ p x y, E p s → OrderedPairSpec E p x y → BoundedClaim E c y) :
    HasFiniteCoinitial E s := by
  classical
  by_cases inhabited : ∃ p, E p s
  · obtain ⟨p, hp, minimum⟩ := exists_lexMinimum E model hA hB hC sub inhabited
    have cart := (realize_cartesian E ![c, a, b] 0 1 2).mp hC
    obtain ⟨x, y, hx, hy, pairP⟩ := (cart p).mp (sub p hp)
    let φ : Formula 2 := (coordinateLE 0 1).neg
    obtain ⟨r, hR⟩ := (realize_separation E φ).mp (model _ (IsZFAxiom.separation φ)) ![p] s
    have res (q : M) : E q r ↔ E q s ∧ ¬ CoordinateLE E p q := by
      have rel : Realize E (Fin.snoc ![p] q) (coordinateLE 0 1) ↔ CoordinateLE E p q :=
        realize_coordinateLE E (Fin.snoc ![p] q) 0 1
      exact (hR q).trans (and_congr_right fun _ => not_congr rel)
    have bound : SecondBound E r y := by
      intro q hq
      obtain ⟨hqS, outside⟩ := (res q).mp hq
      obtain ⟨u, v, hu, hv, pairQ⟩ := (cart q).mp (sub q hqS)
      have huLE : E x u ∨ x = u := by
        rcases ordinal_comparable E ![a] 0 hA hx hu with eq | lt | gt
        · exact .inr eq
        · exact .inl lt
        · exact (minimum q hqS ⟨u, v, x, y, pairQ, pairP, .inl gt⟩).elim
      have notLE : ¬ (E y v ∨ y = v) := fun h => outside ⟨x, y, u, v, pairP, pairQ, huLE, h⟩
      refine ⟨u, v, pairQ, ?_⟩
      rcases ordinal_comparable E ![b] 0 hB hy hv with eq | lt | gt
      · exact (notLE (.inr eq)).elim
      · exact (notLE (.inl lt)).elim
      · exact gt
    obtain ⟨small, hSmall, finite, coinitial⟩ := lower p x y hp pairP r
      (fun q hq => sub q ((res q).mp hq).1) bound
    obtain ⟨basis, hBasis⟩ := exists_adjoin E model small p
    have fresh : ¬ E p small := fun h => ((res p).mp (hSmall p h)).2
      ⟨x, y, x, y, pairP, pairP, .inr rfl, .inr rfl⟩
    refine ⟨basis, fun q hq => ?_, adjoin_is_finite E model finite fresh hBasis, fun q hq => ?_⟩
    · rcases (hBasis q).mp hq with member | same
      · exact ((res q).mp (hSmall q member)).1
      · exact same.symm ▸ hp
    · by_cases above : CoordinateLE E p q
      · exact ⟨p, (hBasis p).mpr (.inr rfl), above⟩
      · obtain ⟨w, hw, below⟩ := coinitial q ((res q).mpr ⟨hq, above⟩)
        exact ⟨w, (hBasis w).mpr (.inl hw), below⟩
  · have empty : EmptySpec E s := fun p hp => inhabited ⟨p, hp⟩
    exact ⟨s, fun _ h => h, empty_is_finite E model empty, fun p hp => (empty p hp).elim⟩

/-- Every internal subset of a product of ordinals has a finite coinitial
subset. The same assertion for a nonempty set of arbitrary ordinal pairs
follows by taking an ordinal bound on each coordinate. -/
theorem exists_finiteCoinitial_of_product (model : Models E ZF) {a b c s : M}
    (hA : Realize E ![a] (ordinal 0)) (hB : Realize E ![b] (ordinal 0))
    (hC : Realize E ![c, a, b] (cartesian 0 1 2)) (sub : ∀ p, E p s → E p c) :
    HasFiniteCoinitial E s := by
  have minimum := (realize_membershipWellFounded E ![b] 0).mp hB.2.2
  have below (cap : M) (hcap : E cap b) : BoundedClaim E c cap := by
    apply (realize_boundedClaim E c cap).mp
    apply internal_wellOrder_induction E model (domain := b) (before := E) minimum boundedClaim ![c] _ cap hcap
    intro k hk ih
    apply (realize_boundedClaim E c k).mpr
    intro r hR bound
    apply basis_step E model hA hB hC hR
    intro p x y hp pair
    obtain ⟨u, v, pair', hv⟩ := bound p hp
    have eq := (orderedPair_injective E pair' pair).2
    have hy : E y k := eq ▸ hv
    exact (realize_boundedClaim E c y).mp
      (ih y (InternalOrdinalOrder.ordinal_transitive E hB hk hy) hy)
  apply basis_step E model hA hB hC sub
  intro p x y hp pair
  obtain ⟨u, v, _, hv, pair'⟩ := (realize_cartesian E ![c, a, b] 0 1 2).mp hC p |>.mp (sub p hp)
  exact below y ((orderedPair_injective E pair' pair).2 ▸ hv)

private def coordinateValue (first : Bool) : Formula 2 :=
  .ex (orderedPair 0 (if first then 1 else 2) (if first then 2 else 1))

private theorem realize_coordinateValue (first : Bool) (p x : M) :
    Realize E (Fin.snoc (Fin.snoc Fin.elim0 p) x) (coordinateValue first) ↔
      ∃ y, OrderedPairSpec E p (if first then x else y) (if first then y else x) := by
  cases first <;> simp [coordinateValue, Realize, realize_orderedPair] <;> rfl

/-- Replacement collects each coordinate set. Ordinal covers for the two
coordinate sets reduce the unrestricted assertion to the product theorem. -/
theorem exists_finiteCoinitial_of_ordinalPairs (model : Models E ZF) {s : M}
    (pairs : ∀ p, E p s → ∃ x y, OrderedPairSpec E p x y ∧
      Realize E ![x] (ordinal 0) ∧ Realize E ![y] (ordinal 0)) : HasFiniteCoinitial E s := by
  have cover (first : Bool) : ∃ a, Realize E ![a] (ordinal 0) ∧
      ∀ p x y, E p s → OrderedPairSpec E p x y → E (if first then x else y) a := by
    have total (p : M) (hp : E p s) :
        ∃! u, Realize E (Fin.snoc (Fin.snoc Fin.elim0 p) u) (coordinateValue first) := by
      obtain ⟨x, y, hPair, _, _⟩ := pairs p hp
      refine ⟨if first then x else y, (realize_coordinateValue E first p _).mpr ⟨if first then y else x, ?_⟩, ?_⟩
      · cases first <;> exact hPair
      · intro u hu
        obtain ⟨v, hOther⟩ := (realize_coordinateValue E first p u).mp hu
        cases first
        · exact (orderedPair_injective E hOther hPair).2
        · exact (orderedPair_injective E hOther hPair).1
    obtain ⟨r, hr⟩ := (realize_replacement E (coordinateValue first)).mp
      (model _ (IsZFAxiom.replacement _)) Fin.elim0 s (fun p hp => total p hp)
    have ord (u : M) (hu : E u r) : Realize E ![u] (ordinal 0) := by
      obtain ⟨p, hp, val⟩ := (hr u).mp hu
      obtain ⟨x, y, hPair, hX, hY⟩ := pairs p hp
      obtain ⟨v, hOther⟩ := (realize_coordinateValue E first p u).mp val
      cases first
      · have eq : u = y := (orderedPair_injective E hOther hPair).2
        exact eq.symm ▸ hY
      · have eq : u = x := (orderedPair_injective E hOther hPair).1
        exact eq.symm ▸ hX
    obtain ⟨a, ha, hCover⟩ := exists_ordinalCover E model ord
    refine ⟨a, ha, fun p x y hp pair => hCover _ ((hr _).mpr ⟨p, hp, ?_⟩)⟩
    apply (realize_coordinateValue E first p _).mpr
    exact ⟨if first then y else x, by cases first <;> exact pair⟩
  obtain ⟨a, hA, boundA⟩ := cover true
  obtain ⟨b, hB, boundB⟩ := cover false
  obtain ⟨c, hC⟩ := InternalSetOperations.exists_cartesian E model a b
  apply exists_finiteCoinitial_of_product E model hA hB hC
  intro p hp
  obtain ⟨x, y, hPair, _, _⟩ := pairs p hp
  exact ((realize_cartesian E ![c, a, b] 0 1 2).mp hC p).mpr
    ⟨x, y, boundA p x y hp hPair, boundB p x y hp hPair, hPair⟩

end OAI.PartitionConsistency.InternalOrdinalPairBases
