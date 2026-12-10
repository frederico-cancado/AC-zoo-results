import InternalFiniteSets
import InternalOmegaInduction

/-!
# Finite subranges of internal functions

Induction over the model's internal omega proves that every subset of the
range of an internal function on a finite ordinal is internally finite.
The result applies to finite domains and in particular to finite subsets
and finite images.
-/

namespace OAI.PartitionConsistency.InternalFiniteRanges

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
open InternalGraphOperations InternalFiniteSets InternalOmegaInduction

variable {M : Type*} (E : M → M → Prop)

def rangeAt {n : ℕ} (f d x : Fin n) : Formula n :=
  rename ![f, d, x] (.ex ((Formula.mem 3 1).conj (edge 0 3 2)) : Formula 3)

def RangeAt (f d x : M) : Prop := ∃ i, E i d ∧ EdgeSpec E f i x

theorem realize_rangeAt {n : ℕ} (v : Fin n → M) (f d x : Fin n) :
    Realize E v (rangeAt f d x) ↔ RangeAt E (v f) (v d) (v x) := by
  simp [rangeAt, RangeAt, Realize, realize_edge, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- Removing the last argument leaves the old image and one distinguished value. -/
theorem exists_succRangeRestriction (model : Models E ZF) {f d d' : M}
    (graph : Realize E ![f, d'] (functionOn 0 1)) (succ : SuccessorSpec E d' d) :
    ∃ g a, Realize E ![g, d] (functionOn 0 1) ∧
      ∀ x, RangeAt E f d' x ↔ RangeAt E g d x ∨ x = a := by
  have sub (i : M) (hi : E i d) : E i d' := (succ i).mpr (.inl hi)
  have lastIn := (succ d).mpr (.inr rfl)
  have total := ((realize_functionOn E ![f, d'] 0 1).mp graph).2
  obtain ⟨a, val, unique⟩ := total d lastIn
  obtain ⟨g, graphG, edges⟩ := exists_graphRestriction E model graph sub
  refine ⟨g, a, graphG, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨i, hi, hx⟩
    rcases (succ i).mp hi with h | rfl
    · exact .inl ⟨i, h, (edges i x).mpr ⟨h, hx⟩⟩
    · exact .inr (unique x hx)
  · rintro (⟨i, hi, hx⟩ | rfl)
    · exact ⟨i, sub i hi, ((edges i x).mp hx).2⟩
    · exact ⟨d, lastIn, val⟩

def subsetOfRange {n : ℕ} (f d s : Fin n) : Formula n :=
  rename ![f, d, s] (.all ((Formula.mem 3 2).imp (rangeAt 0 1 3)) : Formula 3)

theorem realize_subsetOfRange {n : ℕ} (v : Fin n → M) (f d s : Fin n) :
    Realize E v (subsetOfRange f d s) ↔ ∀ x, E x (v s) → RangeAt E (v f) (v d) x := by
  simp [subsetOfRange, Realize, realize_rangeAt, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def finiteSubrange : Formula 1 :=
  .all ((functionOn 1 0).imp (.all ((subsetOfRange 1 0 2).imp (finiteSet 2))))

theorem realize_finiteSubrange (d : M) : Realize E (Fin.snoc Fin.elim0 d) finiteSubrange ↔
    ∀ f, Realize E ![f, d] (functionOn 0 1) → ∀ s,
      (∀ x, E x s → RangeAt E f d x) → Realize E ![s] finiteFormula := by
  simp only [finiteSubrange, Realize, realize_subsetOfRange, realize_finiteSet, realize_functionOn]
  rfl

theorem finite_subrange (model : Models E ZF) {w d f s : M}
    (hW : Realize E ![w] (omega 0)) (hD : E d w)
    (hF : Realize E ![f, d] (functionOn 0 1)) (sub : ∀ x, E x s → RangeAt E f d x) :
    Realize E ![s] finiteFormula := by
  classical
  have claim := omega_induction E model hW finiteSubrange Fin.elim0 (by
    intro z _ empty
    exact (realize_finiteSubrange E z).mpr fun _ _ t hT =>
      empty_is_finite E model (a := t) fun x hx => by
        obtain ⟨i, hi, _⟩ := hT x hx
        exact empty i hi) (by
    intro i j _ _ succ ih
    apply (realize_finiteSubrange E j).mpr
    intro f' graph t subT
    obtain ⟨g, a, graphG, added⟩ := exists_succRangeRestriction E model graph succ
    let p : Formula 2 := (Formula.equal 1 0).neg
    obtain ⟨old, spec⟩ := (realize_separation E p).mp (model _ (IsZFAxiom.separation p)) ![a] t
    have oldSpec (x : M) : E x old ↔ E x t ∧ x ≠ a := spec x
    have oldFinite := (realize_finiteSubrange E i).mp ih g graphG old (fun x hx => by
      obtain ⟨hxT, ne⟩ := (oldSpec x).mp hx
      exact ((added x).mp (subT x hxT)).resolve_right ne)
    by_cases hA : E a t
    · apply adjoin_is_finite E model oldFinite (fun h => ((oldSpec a).mp h).2 rfl)
      intro x
      refine ⟨fun hx => ?_, ?_⟩
      · by_cases eq : x = a
        · exact .inr eq
        · exact .inl ((oldSpec x).mpr ⟨hx, eq⟩)
      · rintro (hx | rfl)
        · exact ((oldSpec x).mp hx).1
        · exact hA
    · have equal : old = t := model_extensionality E model fun x =>
        ⟨fun h => ((oldSpec x).mp h).1,
          fun h => (oldSpec x).mpr ⟨h, fun eq => hA (eq ▸ h)⟩⟩
      exact equal ▸ oldFinite)
  exact (realize_finiteSubrange E d).mp (claim d hD) f hF s sub

theorem finite_of_subset (model : Models E ZF) {a b : M}
    (finite : Realize E ![b] finiteFormula) (sub : ∀ x, E x a → E x b) :
    Realize E ![a] finiteFormula := by
  obtain ⟨w, hw, n, hn, f, _, surj⟩ := (realize_finiteFormula E b).mp finite
  have onto := (realize_surjection E ![f, n, b] 0 1 2).mp surj
  have graph := ((realize_mapsTo E ![f, n, b] 0 1 2).mp onto.1).1
  exact finite_subrange E model hw hn graph (fun x hx => onto.2 x (sub x hx))

theorem finite_image_of_finite_domain (model : Models E ZF) {f d r : M}
    (graph : Realize E ![f, d] (functionOn 0 1)) (finite : Realize E ![d] finiteFormula)
    (range : ∀ y, E y r ↔ RangeAt E f d y) : Realize E ![r] finiteFormula := by
  obtain ⟨w, hw, n, hn, g, _, surj⟩ := (realize_finiteFormula E d).mp finite
  have onto := (realize_surjection E ![g, n, d] 0 1 2).mp surj
  have maps : Realize E ![f, d, r] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![f, d, r] 0 1 2).mpr ⟨graph, fun x y hx hy => (range y).mpr ⟨x, hx, hy⟩⟩
  obtain ⟨composition, hComp, compEdge⟩ := exists_composition E model onto.1 maps
  have hGraph := ((realize_mapsTo E ![composition, n, r] 0 1 2).mp hComp).1
  apply finite_subrange E model hw hn hGraph
  intro y hy
  obtain ⟨x, hx, hy⟩ := (range y).mp hy
  obtain ⟨i, hi, hxEdge⟩ := onto.2 x hx
  exact ⟨i, hi, (compEdge i y).mpr ⟨hi, x, hxEdge, hy⟩⟩

end OAI.PartitionConsistency.InternalFiniteRanges
