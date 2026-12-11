import InternalFiniteRanges

/-!
# Minima of internal finite linearly ordered sets

The fixed-field section argument selects the least element of a finite
support intersection in the lexicographic order on subsets of an ordinal.
This module establishes finite minima for any supplied internal linear order.
Induction takes place in the model's own omega.
-/

namespace OAI.PartitionConsistency.InternalFiniteLinearOrder

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFiniteRanges InternalOmegaInduction

variable {M : Type*} (E : M → M → Prop)

def LinearOn (relation carrier : M) : Prop :=
  (∀ a, E a carrier → ¬ EdgeSpec E relation a a) ∧
  (∀ a b c, E a carrier → E b carrier → E c carrier →
    EdgeSpec E relation a b → EdgeSpec E relation b c → EdgeSpec E relation a c) ∧
  ∀ a b, E a carrier → E b carrier → a = b ∨ EdgeSpec E relation a b ∨ EdgeSpec E relation b a

def Least (relation s x : M) : Prop :=
  E x s ∧ ∀ y, E y s → y = x ∨ EdgeSpec E relation x y

def least {n : ℕ} (relation s x : Fin n) : Formula n :=
  rename ![relation, s, x] ((Formula.mem 2 1).conj
    (.all ((Formula.mem 3 1).imp ((Formula.equal 3 2).disj (edge 0 2 3)))) : Formula 3)

theorem realize_least {n : ℕ} (v : Fin n → M) (relation s x : Fin n) :
    Realize E v (least relation s x) ↔ Least E (v relation) (v s) (v x) := by
  simp [least, Least, Realize, realize_edge, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def rangeLeast {n : ℕ} (relation f d x : Fin n) : Formula n :=
  rename ![relation, f, d, x] ((rangeAt 1 2 3).conj
    (.all ((rangeAt 1 2 4).imp ((Formula.equal 4 3).disj (edge 0 3 4)))) : Formula 4)

theorem realize_rangeLeast {n : ℕ} (v : Fin n → M) (relation f d x : Fin n) :
    Realize E v (rangeLeast relation f d x) ↔
      RangeAt E (v f) (v d) (v x) ∧
        ∀ y, RangeAt E (v f) (v d) y → y = v x ∨ EdgeSpec E (v relation) (v x) y := by
  simp [rangeLeast, Realize, realize_rangeAt, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

private def finiteRangeMinimum : Formula 3 :=
  .all ((mapsTo 3 2 1).imp ((nonempty 2).imp (.ex (rangeLeast 0 3 2 4))))

private theorem realize_finiteRangeMinimum (relation carrier d : M) :
    Realize E (Fin.snoc ![relation, carrier] d) finiteRangeMinimum ↔
      ∀ f, Realize E ![f, d, carrier] (mapsTo 0 1 2) →
        (∃ x, E x d) → ∃ x, RangeAt E f d x ∧
          ∀ y, RangeAt E f d y → y = x ∨ EdgeSpec E relation x y := by
  simp [finiteRangeMinimum, Realize, realize_mapsTo, realize_nonempty, realize_rangeLeast]

/-- Every nonempty finite range in an internally linearly ordered carrier
has a least element. -/
theorem finite_range_has_least (model : Models E ZF) {w d f carrier relation : M}
    (hOmega : Realize E ![w] (omega 0)) (hD : E d w)
    (order : LinearOn E relation carrier) (maps : Realize E ![f, d, carrier] (mapsTo 0 1 2))
    (nonempty : ∃ x, E x d) :
    ∃ x, RangeAt E f d x ∧ ∀ y, RangeAt E f d y → y = x ∨ EdgeSpec E relation x y := by
  classical
  have claim := omega_induction E model hOmega finiteRangeMinimum ![relation, carrier] (by
    intro z _ empty
    apply (realize_finiteRangeMinimum E relation carrier z).mpr
    intro _ _ nonempty
    obtain ⟨x, hx⟩ := nonempty
    exact (empty x hx).elim) (by
    intro i j _ _ next ih
    apply (realize_finiteRangeMinimum E relation carrier j).mpr
    intro f maps _
    have mapsF := (realize_mapsTo E ![f, j, carrier] 0 1 2).mp maps
    obtain ⟨g, last, graphG, split⟩ := exists_succRangeRestriction E model mapsF.1 next
    have lastIn : E last carrier := by
      have inRange := (split last).mpr (.inr rfl)
      obtain ⟨k, hk, edge⟩ := inRange
      exact mapsF.2 k last hk edge
    have gMaps : Realize E ![g, i, carrier] (mapsTo 0 1 2) := by
      refine (realize_mapsTo E ![g, i, carrier] 0 1 2).mpr ⟨graphG, fun k v hk edge => ?_⟩
      have inRange := (split v).mpr (.inl ⟨k, hk, edge⟩)
      obtain ⟨p, hp, fp⟩ := inRange
      exact mapsF.2 p v hp fp
    by_cases has : ∃ x, E x i
    · obtain ⟨m, hm, least⟩ := (realize_finiteRangeMinimum E relation carrier i).mp ih g gMaps has
      have mIn : E m carrier := by
        obtain ⟨k, hk, edge⟩ := hm
        exact ((realize_mapsTo E ![g, i, carrier] 0 1 2).mp gMaps).2 k m hk edge
      rcases order.2.2 m last mIn lastIn with same | before | after
      · refine ⟨m, (split m).mpr (.inl hm), fun v hv => ?_⟩
        rcases (split v).mp hv with old | equal
        · exact least v old
        · exact .inl (equal.trans same.symm)
      · refine ⟨m, (split m).mpr (.inl hm), fun v hv => ?_⟩
        rcases (split v).mp hv with old | equal
        · exact least v old
        · exact .inr (equal.symm ▸ before)
      · refine ⟨last, (split last).mpr (.inr rfl), fun v hv => ?_⟩
        rcases (split v).mp hv with old | equal
        · rcases least v old with eq | mv
          · exact .inr (eq.symm ▸ after)
          · have vIn : E v carrier := by
              obtain ⟨k, hk, edge⟩ := old
              exact ((realize_mapsTo E ![g, i, carrier] 0 1 2).mp gMaps).2 k v hk edge
            exact .inr (order.2.1 last m v lastIn mIn vIn after mv)
        · exact .inl equal
    · refine ⟨last, (split last).mpr (.inr rfl), fun v hv => ?_⟩
      rcases (split v).mp hv with ⟨k, hk, _⟩ | equal
      · exact (has ⟨k, hk⟩).elim
      · exact .inl equal)
  exact (realize_finiteRangeMinimum E relation carrier d).mp (claim d hD) f maps nonempty

/-- Every nonempty internally finite subset of a linearly ordered set has
a unique least member. -/
theorem finite_set_has_unique_least (model : Models E ZF) {s carrier relation : M}
    (finite : Realize E ![s] finiteFormula) (subset : ∀ x, E x s → E x carrier)
    (order : LinearOn E relation carrier) (inhabited : ∃ x, E x s) :
    ∃! x, Least E relation s x := by
  obtain ⟨w, hw, n, hn, f, _, onto⟩ := (realize_finiteFormula E s).mp finite
  have surj := (realize_surjection E ![f, n, s] 0 1 2).mp onto
  have mapS := (realize_mapsTo E ![f, n, s] 0 1 2).mp surj.1
  have mapCarrier : Realize E ![f, n, carrier] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![f, n, carrier] 0 1 2).mpr ⟨mapS.1, fun i x hi edge => subset x (mapS.2 i x hi edge)⟩
  have nonemptyN : ∃ i, E i n := by
    obtain ⟨x, hx⟩ := inhabited
    obtain ⟨i, hi, _⟩ := surj.2 x hx
    exact ⟨i, hi⟩
  have range (x : M) : RangeAt E f n x ↔ E x s :=
    ⟨fun ⟨i, hi, edge⟩ => mapS.2 i x hi edge, fun hx => surj.2 x hx⟩
  obtain ⟨m, hm, min⟩ := finite_range_has_least E model hw hn order mapCarrier nonemptyN
  have isLeast : Least E relation s m := ⟨(range m).mp hm, fun y hy => min y ((range y).mpr hy)⟩
  refine ⟨m, isLeast, fun y hy => ?_⟩
  rcases hy.2 m isLeast.1 with same | ym
  · exact same.symm
  · rcases isLeast.2 y hy.1 with same | my
    · exact same
    · exact (order.1 y (subset y hy.1) (order.2.1 y m y (subset y hy.1)
        (subset m isLeast.1) (subset y hy.1) ym my)).elim

end OAI.PartitionConsistency.InternalFiniteLinearOrder
