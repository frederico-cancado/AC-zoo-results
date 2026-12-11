import InternalFiniteRanges

/-!
# Binary unions of internal finite sets

Induction over the model's own omega adds one range value at a time to a
fixed finite set. This applies also to externally nonstandard finite sets.
-/

namespace OAI.PartitionConsistency.InternalFiniteUnions

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFiniteRanges InternalOmegaInduction InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

def unionRangeSpec {n : ℕ} (a f d t : Fin n) : Formula n :=
  rename ![a, f, d, t] (.all ((Formula.mem 4 3).iff
    ((Formula.mem 4 0).disj (rangeAt 1 2 4))) : Formula 4)

theorem realize_unionRangeSpec {n : ℕ} (v : Fin n → M) (a f d t : Fin n) :
    Realize E v (unionRangeSpec a f d t) ↔
      ∀ x, E x (v t) ↔ E x (v a) ∨ RangeAt E (v f) (v d) x := by
  simp [unionRangeSpec, Realize, realize_rangeAt, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]
  constructor
  · intro h x
    exact ⟨(h x).1, (h x).2⟩
  · intro h x
    exact ⟨(h x).mp, (h x).mpr⟩

def finiteUnionRange : Formula 2 :=
  .all ((functionOn 2 1).imp (.all ((unionRangeSpec 0 2 1 3).imp (finiteSet 3))))

theorem realize_finiteUnionRange (a n : M) :
    Realize E (Fin.snoc ![a] n) finiteUnionRange ↔ ∀ f,
      Realize E ![f, n] (functionOn 0 1) → ∀ t,
      (∀ x, E x t ↔ E x a ∨ RangeAt E f n x) → Realize E ![t] finiteFormula := by
  simp [finiteUnionRange, Realize, realize_functionOn, realize_unionRangeSpec, realize_finiteSet]

/-- A union of two internally finite sets is internally finite. -/
theorem finite_union (model : Models E ZF) {a b u : M}
    (ha : Realize E ![a] finiteFormula) (hb : Realize E ![b] finiteFormula)
    (union : ∀ x, E x u ↔ E x a ∨ E x b) : Realize E ![u] finiteFormula := by
  classical
  obtain ⟨w, hw, n, hn, f, _, surj⟩ := (realize_finiteFormula E b).mp hb
  have onto := (realize_surjection E ![f, n, b] 0 1 2).mp surj
  have graph := ((realize_mapsTo E ![f, n, b] 0 1 2).mp onto.1).1
  have claim : ∀ k, E k w → Realize E (Fin.snoc ![a] k) finiteUnionRange :=
    omega_induction E model hw finiteUnionRange ![a] (by
    intro z _ empty
    apply (realize_finiteUnionRange E a z).mpr
    intro f' _ t spec
    have eq : t = a := model_extensionality E model fun x => (spec x).trans
      ⟨fun h => h.elim id (fun ⟨i, hi, _⟩ => (empty i hi).elim), Or.inl⟩
    exact eq.symm ▸ ha) (by
    intro i j _ _ succ ih
    apply (realize_finiteUnionRange E a j).mpr
    intro f' graph' t spec
    obtain ⟨g, v, graphG, added⟩ := exists_succRangeRestriction E model graph' succ
    obtain ⟨r, rangeR⟩ := exists_image E model graphG (fun _ h => h)
    obtain ⟨old, unionOld⟩ := exists_binaryUnion E model a r
    have oldSpec (x : M) : E x old ↔ E x a ∨ RangeAt E g i x :=
      (unionOld x).trans (or_congr Iff.rfl (rangeR x))
    have oldFinite := (realize_finiteUnionRange E a i).mp ih g graphG old oldSpec
    have specT (x : M) : E x t ↔ E x old ∨ x = v :=
      (spec x).trans ((or_congr Iff.rfl (added x)).trans
        (by rw [← or_assoc, ← oldSpec x]))
    by_cases hv : E v old
    · have eq : t = old := model_extensionality E model fun x => (specT x).trans
        ⟨fun h => h.elim id (fun e => e.symm ▸ hv), Or.inl⟩
      exact eq.symm ▸ oldFinite
    · exact adjoin_is_finite E model oldFinite hv specT)
  apply (realize_finiteUnionRange E a n).mp (claim n hn) f graph u
  intro x
  exact (union x).trans (or_congr Iff.rfl ⟨fun hx => onto.2 x hx,
    fun ⟨i, hi, value⟩ => ((realize_mapsTo E ![f, n, b] 0 1 2).mp onto.1).2 i x hi value⟩)

end OAI.PartitionConsistency.InternalFiniteUnions
