import InternalGraphOperations

/-!
# Assembling disjoint internal copies of one set

An internal family of injections with disjoint images and a common domain
gives a single internal bijection from the Cartesian product of the domain
and index set onto the union of the images.
-/

namespace OAI.PartitionConsistency.InternalIndexedBijection

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations

variable {M : Type*} (E : M → M → Prop)

def evaluateAtIndex : Formula 3 := .ex (.ex (.ex
  ((orderedPair 1 3 4).conj ((edge 0 4 5).conj (edge 5 3 2)))))

theorem realize_evaluateAtIndex (family pair y : M) :
    Realize E (Fin.snoc (Fin.snoc ![family] pair) y) evaluateAtIndex ↔
      ∃ a i f, OrderedPairSpec E pair a i ∧ EdgeSpec E family i f ∧ EdgeSpec E f a y := by
  simp [evaluateAtIndex, Realize, realize_orderedPair, realize_edge]

/-- Assemble the internal function graph whose value at `(a,i)` is the value
of the `i`-th injection at `a`. -/
theorem exists_indexedBijection (model : Models E ZF) {family A I P X : M}
    (product : Realize E ![P, A, I] (cartesian 0 1 2))
    (function : Realize E ![family, I] (functionOn 0 1))
    (injective : ∀ i, E i I → ∀ f, EdgeSpec E family i f →
      Realize E ![f, A, X] (injection 0 1 2))
    (covers : ∀ y, E y X → ∃ i, E i I ∧ ∃ f, EdgeSpec E family i f ∧ ∃ a, E a A ∧ EdgeSpec E f a y)
    (disjoint : ∀ i j f g, E i I → E j I → EdgeSpec E family i f → EdgeSpec E family j g →
      ∀ a b y, E a A → E b A → EdgeSpec E f a y → EdgeSpec E g b y → i = j) :
    ∃ h, Realize E ![h, P, X] (surjection 0 1 2) ∧ Realize E ![h, P, X] (injection 0 1 2) := by
  have cart := (realize_cartesian E ![P, A, I] 0 1 2).mp product
  have lookup := ((realize_functionOn E ![family, I] 0 1).mp function).2
  have maps (i : M) (hi : E i I) (f : M) (hf : EdgeSpec E family i f) :=
    ((realize_injection E ![f, A, X] 0 1 2).mp (injective i hi f hf)).1
  have total (p : M) (hp : E p P) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![family] p) y) evaluateAtIndex := by
    obtain ⟨a, i, ha, hi, hPair⟩ := (cart p).mp hp
    obtain ⟨f, hf, uniqueF⟩ := lookup i hi
    have hFun := ((realize_mapsTo E ![f, A, X] 0 1 2).mp (maps i hi f hf)).1
    obtain ⟨y, hy, uniqueY⟩ := ((realize_functionOn E ![f, A] 0 1).mp hFun).2 a ha
    refine ⟨y, (realize_evaluateAtIndex E family p y).mpr ⟨a, i, f, hPair, hf, hy⟩, ?_⟩
    intro z hz
    obtain ⟨a', i', f', hp', hf', hy'⟩ := (realize_evaluateAtIndex E family p z).mp hz
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E hp' hPair
    exact uniqueY z (uniqueF f' hf' ▸ hy')
  obtain ⟨h, hh, graph⟩ := exists_functionGraph E model evaluateAtIndex ![family] P total
  have edge (p y : M) : EdgeSpec E h p y ↔ E p P ∧
      ∃ a i f, OrderedPairSpec E p a i ∧ EdgeSpec E family i f ∧ EdgeSpec E f a y :=
    (realize_edge E ![h, p, y] 0 1 2).symm.trans
      ((graph p y).trans (and_congr_right fun _ => realize_evaluateAtIndex E family p y))
  have coordinates {p a i : M} (hp : E p P) (pair : OrderedPairSpec E p a i) : E a A ∧ E i I := by
    obtain ⟨a', i', ha, hi, pair'⟩ := (cart p).mp hp
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair' pair
    exact ⟨ha, hi⟩
  have into : Realize E ![h, P, X] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![h, P, X] 0 1 2).mpr ⟨hh, fun p y hp hy => ?_⟩
    obtain ⟨_, a, i, f, pair, hf, hy'⟩ := (edge p y).mp hy
    obtain ⟨ha, hi⟩ := coordinates hp pair
    exact ((realize_mapsTo E ![f, A, X] 0 1 2).mp (maps i hi f hf)).2 a y ha hy'
  refine ⟨h, (realize_surjection E ![h, P, X] 0 1 2).mpr ⟨into, ?_⟩,
    (realize_injection E ![h, P, X] 0 1 2).mpr ⟨into, ?_⟩⟩
  · intro y hy
    obtain ⟨i, hi, f, hf, a, ha, hValue⟩ := covers y hy
    obtain ⟨p, pair⟩ := orderedPair_exists E model a i
    have hp := (cart p).mpr ⟨a, i, ha, hi, pair⟩
    exact ⟨p, hp, (edge p y).mpr ⟨hp, a, i, f, pair, hf, hValue⟩⟩
  · intro p q y hp hq hPy hQy
    obtain ⟨_, a, i, f, pair, hf, hValue⟩ := (edge p y).mp hPy
    obtain ⟨_, b, j, g, pair', hg, hValue'⟩ := (edge q y).mp hQy
    obtain ⟨ha, hi⟩ := coordinates hp pair
    obtain ⟨hb, hj⟩ := coordinates hq pair'
    have eq := disjoint i j f g hi hj hf hg a b y ha hb hValue hValue'
    subst j
    obtain ⟨chosen, _, unique⟩ := lookup i hi
    have same := (unique g hg).trans (unique f hf).symm
    subst g
    have sameArgument := ((realize_injection E ![f, A, X] 0 1 2).mp (injective i hi f hf)).2
      a b y ha hb hValue hValue'
    exact orderedPair_unique E model pair (sameArgument.symm ▸ pair')

end OAI.PartitionConsistency.InternalIndexedBijection
