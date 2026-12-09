import HomogeneousInputs
import InternalAntichains

/-!
# First appearances in an internal ordinal-indexed presentation

This file checks the slicing step in the October 7 report. Separation defines
each slice and Replacement collects the slices in an internal graph. The
ordinal's internal well-foundedness guarantees a unique first index. Each
nonempty slice is an internal image of the generator and hence, under the
homogeneous-image hypothesis, admits a bijection if it is not well-orderable.
-/

namespace OAI.PartitionConsistency.InternalSlices

open Formula SetLanguage InternalGraphs InternalAntichains

variable {M : Type*} (E : M → M → Prop)

theorem realize_productMember {n : ℕ} (v : Fin n → M) (a b z : Fin n) :
    Realize E v (productMember a b z) ↔
      ∃ x y, E x (v a) ∧ E y (v b) ∧ OrderedPairSpec E (v z) x y := by
  simp [productMember, Realize, realize_orderedPair, Function.comp_def, Fin.snoc,
    Fin.castPred, Fin.castLT, and_assoc]

theorem realize_cartesian {n : ℕ} (v : Fin n → M) (c a b : Fin n) :
    Realize E v (cartesian c a b) ↔
      ∀ z, E z (v c) ↔ ∃ x y, E x (v a) ∧ E y (v b) ∧ OrderedPairSpec E z x y := by
  simp [cartesian, Realize, realize_productMember, Function.comp_def, Fin.snoc,
    Fin.castPred, Fin.castLT]
  constructor
  · intro h z
    exact ⟨(h z).1, fun ⟨x, hx, y, hy, pair⟩ => (h z).2 x hx y hy pair⟩
  · intro h z
    exact ⟨(h z).mp, fun x hx y hy pair => (h z).mpr ⟨x, hx, y, hy, pair⟩⟩

theorem realize_mapsTo {n : ℕ} (v : Fin n → M) (f d r : Fin n) :
    Realize E v (mapsTo f d r) ↔
      Realize E ![v f, v d] (functionOn 0 1) ∧
      ∀ x y, E x (v d) → EdgeSpec E (v f) x y → E y (v r) := by
  simp [mapsTo, Realize, realize_functionOn, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

theorem realize_surjection {n : ℕ} (v : Fin n → M) (f d r : Fin n) :
    Realize E v (surjection f d r) ↔
      Realize E ![v f, v d, v r] (mapsTo 0 1 2) ∧
      ∀ y, E y (v r) → ∃ x, E x (v d) ∧ EdgeSpec E (v f) x y := by
  simp [surjection, Realize, realize_mapsTo, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

theorem realize_membershipWellFounded {n : ℕ} (v : Fin n → M) (o : Fin n) :
    Realize E v (membershipWellFounded o) ↔
      ∀ b, (∀ x, E x b → E x (v o)) → (∃ x, E x b) →
        ∃ m, E m b ∧ ∀ x, E x b → ¬ E x m := by
  simp [membershipWellFounded, Realize, realize_subset, realize_nonempty,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT, and_imp]

theorem ordinal_comparable {n : ℕ} (v : Fin n → M) (o : Fin n)
    (h : Realize E v (ordinal o)) {x y : M} (hx : E x (v o)) (hy : E y (v o)) :
    x = y ∨ E x y ∨ E y x := by
  have hlin := h.2.1
  unfold membershipLinear at hlin
  rw [realize_rename] at hlin
  exact hlin.2.2 x y hx hy

/-- An element `x` in the image of `A × {i}` under `f`. -/
def hit {n : ℕ} (f A i x : Fin n) : Formula n :=
  rename ![f, A, i, x] (.ex (.ex ((Formula.mem 4 1).conj
    ((orderedPair 5 4 2).conj (edge 0 5 3)))) : Formula 4)

def Hit (f A i x : M) : Prop :=
  ∃ a p, E a A ∧ OrderedPairSpec E p a i ∧ EdgeSpec E f p x

theorem realize_hit {n : ℕ} (v : Fin n → M) (f A i x : Fin n) :
    Realize E v (hit f A i x) ↔ Hit E (v f) (v A) (v i) (v x) := by
  simp [hit, Hit, Realize, realize_orderedPair, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

def firstHit {n : ℕ} (f A i x : Fin n) : Formula n :=
  rename ![f, A, i, x] ((hit 0 1 2 3).conj
    (.all ((Formula.mem 4 2).imp (hit 0 1 4 3).neg)) : Formula 4)

def FirstHit (f A i x : M) : Prop := Hit E f A i x ∧ ∀ j, E j i → ¬ Hit E f A j x

theorem realize_firstHit {n : ℕ} (v : Fin n → M) (f A i x : Fin n) :
    Realize E v (firstHit f A i x) ↔ FirstHit E (v f) (v A) (v i) (v x) := by
  simp [firstHit, FirstHit, Realize, realize_hit, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

def sliceSet {n : ℕ} (f A X i T : Fin n) : Formula n :=
  rename ![f, A, X, i, T] (.all ((Formula.mem 5 4).iff
    ((Formula.mem 5 2).conj (firstHit 0 1 3 5))) : Formula 5)

theorem realize_sliceSet {n : ℕ} (v : Fin n → M) (f A X i T : Fin n) :
    Realize E v (sliceSet f A X i T) ↔
      ∀ x, E x (v T) ↔ E x (v X) ∧ FirstHit E (v f) (v A) (v i) x := by
  simp [sliceSet, Realize, realize_firstHit, Function.comp_def, Fin.snoc,
    Fin.castPred, Fin.castLT]
  constructor
  · intro h x
    exact ⟨(h x).1, fun ⟨inX, least⟩ => (h x).2 inX least⟩
  · intro h x
    exact ⟨(h x).mp, fun inX least => (h x).mpr ⟨inX, least⟩⟩

theorem exists_slice (model : Models E ZF) (f A X i : M) :
    ∃ T, ∀ x, E x T ↔ E x X ∧ FirstHit E f A i x := by
  let φ : Formula 4 := firstHit 0 1 2 3
  obtain ⟨T, spec⟩ := (SetLanguage.realize_separation E φ).mp
    (model _ (IsZFAxiom.separation φ)) ![f, A, i] X
  exact ⟨T, fun x => (spec x).trans (and_congr_right fun _ =>
    realize_firstHit E (Fin.snoc ![f, A, i] x) 0 1 2 3)⟩

/-- Replacement forms the family of first-appearance slices as an internal graph. -/
theorem exists_sliceFamily (model : Models E ZF) (f A X eta : M) :
    ∃ G, Realize E ![G, eta] (functionOn 0 1) ∧ ∀ i T,
      EdgeSpec E G i T ↔ E i eta ∧ (∀ x, E x T ↔ E x X ∧ FirstHit E f A i x) := by
  let φ : Formula 5 := sliceSet 0 1 2 3 4
  have spec (i T : M) : Realize E (Fin.snoc (Fin.snoc ![f, A, X] i) T) φ ↔
      ∀ x, E x T ↔ E x X ∧ FirstHit E f A i x :=
    realize_sliceSet E (Fin.snoc (Fin.snoc ![f, A, X] i) T) 0 1 2 3 4
  obtain ⟨G, function, graph⟩ := exists_functionGraph E model φ ![f, A, X] eta (by
    intro i _
    obtain ⟨T, hT⟩ := exists_slice E model f A X i
    refine ⟨T, (spec i T).mpr hT, fun S hS => ?_⟩
    exact model_extensionality E model fun x => (((spec i S).mp hS) x).trans (hT x).symm)
  exact ⟨G, function, fun i T => (realize_edge E ![G, i, T] 0 1 2).symm.trans
    ((graph i T).trans (and_congr_right fun _ => spec i T))⟩

/-- Each element is hit at a unique least internal index. -/
theorem existsUnique_firstHit (model : Models E ZF) {f A X eta C x : M}
    (hOrd : Realize E ![eta] (ordinal 0))
    (hCart : Realize E ![C, A, eta] (cartesian 0 1 2))
    (hSurj : Realize E ![f, C, X] (surjection 0 1 2)) (hx : E x X) :
    ∃! i, E i eta ∧ FirstHit E f A i x := by
  let φ : Formula 4 := hit 0 1 3 2
  obtain ⟨B, hB⟩ := (SetLanguage.realize_separation E φ).mp
    (model _ (IsZFAxiom.separation φ)) ![f, A, x] eta
  have spec (i : M) : E i B ↔ E i eta ∧ Hit E f A i x :=
    (hB i).trans (and_congr_right fun _ => realize_hit E (Fin.snoc ![f, A, x] i) 0 1 3 2)
  have surj := (realize_surjection E ![f, C, X] 0 1 2).mp hSurj
  obtain ⟨p, hp, edge⟩ := surj.2 x hx
  obtain ⟨a, i, ha, hi, hPair⟩ := ((realize_cartesian E ![C, A, eta] 0 1 2).mp hCart p).mp hp
  obtain ⟨m, hm, hmin⟩ := (realize_membershipWellFounded E ![eta] 0).mp hOrd.2.2 B
    (fun j hj => ((spec j).mp hj).1) ⟨i, (spec i).mpr ⟨hi, a, p, ha, hPair, edge⟩⟩
  have hm' := (spec m).mp hm
  refine ⟨m, ⟨hm'.1, hm'.2, ?_⟩, ?_⟩
  · intro j hj hitJ
    have hTrans : Realize E ![eta] (transitiveSet 0) := hOrd.1
    have trans : ∀ s t, E s eta → E t s → E t eta := by
      unfold transitiveSet at hTrans
      rw [realize_rename] at hTrans
      exact hTrans
    exact hmin j ((spec j).mpr ⟨trans m j hm'.1 hj, hitJ⟩) hj
  · intro j hj
    rcases ordinal_comparable E ![eta] 0 hOrd hj.1 hm'.1 with eq | lt | gt
    · exact eq
    · exact (hmin j ((spec j).mpr ⟨hj.1, hj.2.1⟩) lt).elim
    · exact (hj.2.2 m gt hm'.2).elim

/-- Read the presentation at `i` and redirect values outside `T` to `t ∈ T`. -/
def redirect : Formula 6 :=
  .ex (.ex ((orderedPair 6 4 1).conj ((edge 0 6 7).conj
    (((Formula.mem 7 2).conj (Formula.equal 5 7)).disj
      ((Formula.mem 7 2).neg.conj (Formula.equal 5 3))))))

theorem realize_redirect (f i T t a y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, i, T, t] a) y) redirect ↔
      ∃ p z, OrderedPairSpec E p a i ∧ EdgeSpec E f p z ∧
        ((E z T ∧ y = z) ∨ (¬ E z T ∧ y = t)) := by
  simp [redirect, Realize, realize_orderedPair, realize_edge, Fin.snoc, Fin.castPred, Fin.castLT]

/-- A nonempty first-appearance slice is an internal surjective image of `A`. -/
theorem exists_surjectionToSlice (model : Models E ZF) {f A X eta C i T t : M}
    (hCart : Realize E ![C, A, eta] (cartesian 0 1 2))
    (hSurj : Realize E ![f, C, X] (surjection 0 1 2))
    (hi : E i eta) (hT : ∀ x, E x T ↔ E x X ∧ FirstHit E f A i x) (ht : E t T) :
    ∃ g, Realize E ![g, A, T] (surjection 0 1 2) := by
  classical
  have cart := (realize_cartesian E ![C, A, eta] 0 1 2).mp hCart
  have maps := (realize_surjection E ![f, C, X] 0 1 2).mp hSurj |>.1
  have function := (realize_mapsTo E ![f, C, X] 0 1 2).mp maps |>.1
  have rawTotal (a : M) (ha : E a A) :
      ∃! z, ∃ p, OrderedPairSpec E p a i ∧ EdgeSpec E f p z := by
    obtain ⟨p, hp⟩ := orderedPair_exists E model a i
    have hpC := (cart p).mpr ⟨a, i, ha, hi, hp⟩
    obtain ⟨z, hz, unique⟩ := ((realize_functionOn E ![f, C] 0 1).mp function).2 p hpC
    refine ⟨z, ⟨p, hp, hz⟩, ?_⟩
    rintro w ⟨q, hq, hw⟩
    exact unique w (orderedPair_unique E model hq hp ▸ hw)
  have selected (a : M) (ha : E a A) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![f, i, T, t] a) y) redirect := by
    obtain ⟨z, ⟨p, hp, edge⟩, unique⟩ := rawTotal a ha
    refine ⟨if E z T then z else t, (realize_redirect E f i T t a _).mpr ⟨p, z, hp, edge, ?_⟩, ?_⟩
    · by_cases hz : E z T
      · exact .inl ⟨hz, by simp [hz]⟩
      · exact .inr ⟨hz, by simp [hz]⟩
    · intro y hy
      obtain ⟨q, w, hq, edge', hMem⟩ := (realize_redirect E f i T t a y).mp hy
      have eq := unique w ⟨q, hq, edge'⟩
      subst w
      exact hMem.elim (fun h => h.2.trans (by simp [h.1])) (fun h => h.2.trans (by simp [h.1]))
  obtain ⟨g, graph, follows⟩ := exists_functionGraph E model redirect ![f, i, T, t] A selected
  have edge (a y : M) := realize_edge E ![g, a, y] 0 1 2
  refine ⟨g, (realize_surjection E ![g, A, T] 0 1 2).mpr ⟨?_, ?_⟩⟩
  · refine (realize_mapsTo E ![g, A, T] 0 1 2).mpr ⟨graph, fun a y _ hy => ?_⟩
    obtain ⟨_, _, _, _, hMem⟩ := (realize_redirect E f i T t a y).mp ((follows a y).mp ((edge a y).mpr hy)).2
    exact hMem.elim (fun h => h.2.symm ▸ h.1) (fun h => h.2.symm ▸ ht)
  · intro y hy
    obtain ⟨a, p, ha, hp, hyEdge⟩ := ((hT y).mp hy).2.1
    exact ⟨a, ha, (edge a y).mp ((follows a y).mpr ⟨ha,
      (realize_redirect E f i T t a y).mpr ⟨p, y, hp, hyEdge, .inl ⟨hy, rfl⟩⟩⟩)⟩

/-- Renaming the free variables of an internal surjection keeps its realization. -/
theorem surjection_normalize {n : ℕ} (v : Fin n → M) (f a b : Fin n) :
    Realize E v (surjection f a b) ↔ Realize E ![v f, v a, v b] (surjection 0 1 2) := by
  simp only [surjection, realize_rename]
  have environment : v ∘ ![f, a, b] = ![v f, v a, v b] ∘ ![0, 1, 2] := by
    funext j
    fin_cases j <;> rfl
  rw [environment]

theorem injection_normalize {n : ℕ} (v : Fin n → M) (f a b : Fin n) :
    Realize E v (injection f a b) ↔ Realize E ![v f, v a, v b] (injection 0 1 2) := by
  simp only [injection, realize_rename]
  have environment : v ∘ ![f, a, b] = ![v f, v a, v b] ∘ ![0, 1, 2] := by
    funext j
    fin_cases j <;> rfl
  rw [environment]

theorem wellorderable_normalize {n : ℕ} (v : Fin n → M) (a : Fin n) :
    Realize E v (wellorderable a) ↔ Realize E ![v a] (wellorderable 0) := by
  simp only [wellorderable, realize_rename]
  have environment : v ∘ ![a] = ![v a] ∘ ![0] := by
    funext j
    fin_cases j
    rfl
  rw [environment]

theorem realize_homogeneousImages (A : M) :
    Realize E ![A] homogeneousImages ↔ ∀ T g,
      Realize E ![g, A, T] (surjection 0 1 2) → ¬ Realize E ![T] (wellorderable 0) →
      ∃ b, Realize E ![b, A, T] (surjection 0 1 2) ∧
        Realize E ![b, A, T] (injection 0 1 2) := by
  simp only [homogeneousImages, Realize]
  apply forall_congr'
  intro T
  apply forall_congr'
  intro g
  simp only [surjection_normalize E (Fin.snoc (Fin.snoc ![A] T) g) 2 0 1,
    wellorderable_normalize E (Fin.snoc (Fin.snoc ![A] T) g) 1]
  have equiv (b : M) := surjection_normalize E (Fin.snoc (Fin.snoc (Fin.snoc ![A] T) g) b) 3 0 1
  have equiv' (b : M) := injection_normalize E (Fin.snoc (Fin.snoc (Fin.snoc ![A] T) g) b) 3 0 1
  simp only [equiv, equiv', and_imp]
  rfl

/-- Each non-well-orderable nonempty first-appearance slice admits an internal
bijection with the generator, using its single-slice surjection. -/
theorem exists_bijectionToSlice (model : Models E ZF) {f A X eta C i T t : M}
    (hImages : Realize E ![A] homogeneousImages)
    (hCart : Realize E ![C, A, eta] (cartesian 0 1 2))
    (hSurj : Realize E ![f, C, X] (surjection 0 1 2))
    (hi : E i eta) (hT : ∀ x, E x T ↔ E x X ∧ FirstHit E f A i x) (ht : E t T)
    (hNotWO : ¬ Realize E ![T] (wellorderable 0)) :
    ∃ b, Realize E ![b, A, T] (surjection 0 1 2) ∧
      Realize E ![b, A, T] (injection 0 1 2) := by
  obtain ⟨g, h⟩ := exists_surjectionToSlice E model hCart hSurj hi hT ht
  exact (realize_homogeneousImages E A).mp hImages T g h hNotWO

end OAI.PartitionConsistency.InternalSlices
