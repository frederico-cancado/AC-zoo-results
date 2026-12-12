import InternalFiniteRanges
import InternalFiniteUnions

/-! The power set of an internally finite set is internally finite. -/

namespace OAI.PartitionConsistency.InternalFinitePowerSet

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteSets InternalOmegaInduction InternalFiniteRanges InternalFiniteUnions

variable {M : Type*} (E : M → M → Prop)

def powerOfRange {n : ℕ} (f d p : Fin n) : Formula n :=
  rename ![f, d, p] (.all ((Formula.mem 3 2).iff (subsetOfRange 0 1 3)) : Formula 3)

theorem realize_powerOfRange {n : ℕ} (v : Fin n → M) (f d p : Fin n) :
    Realize E v (powerOfRange f d p) ↔ ∀ s, E s (v p) ↔ ∀ x, E x s → RangeAt E (v f) (v d) x := by
  simp [powerOfRange, Realize, realize_subsetOfRange, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT, iff_def]

def finitePowerRange : Formula 1 :=
  .all ((functionOn 1 0).imp (.all ((powerOfRange 1 0 2).imp (finiteSet 2))))

theorem realize_finitePowerRange (d : M) : Realize E (Fin.snoc Fin.elim0 d) finitePowerRange ↔
    ∀ f, Realize E ![f, d] (functionOn 0 1) → ∀ p,
      (∀ s, E s p ↔ ∀ x, E x s → RangeAt E f d x) → Realize E ![p] finiteFormula := by
  simp only [finitePowerRange, Realize, realize_functionOn, realize_powerOfRange, realize_finiteSet]
  rfl

private def adjoinValue : Formula 3 :=
  .all ((Formula.mem 3 2).iff ((Formula.mem 3 1).disj (Formula.equal 3 0)))

private theorem realize_adjoinValue (a s t : M) :
    Realize E (Fin.snoc (Fin.snoc ![a] s) t) adjoinValue ↔ ∀ x, E x t ↔ E x s ∨ x = a := by
  simp [adjoinValue, Realize, Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

/-- If the power set of a finite range is finite, adjoining one point to
the range preserves finiteness of its power set. -/
private theorem finitePower_adjoin (model : Models E ZF) {old new a oldPower newPower : M}
    (oldPowerSpec : ∀ s, E s oldPower ↔ ∀ x, E x s → E x old)
    (newPowerSpec : ∀ s, E s newPower ↔ ∀ x, E x s → E x new)
    (newSpec : ∀ x, E x new ↔ E x old ∨ x = a)
    (oldFinite : Realize E ![oldPower] finiteFormula) : Realize E ![newPower] finiteFormula := by
  classical
  have total (s : M) (_ : E s oldPower) : ∃! t,
      Realize E (Fin.snoc (Fin.snoc ![a] s) t) adjoinValue := by
    obtain ⟨t, spec⟩ := exists_adjoin E model s a
    refine ⟨t, (realize_adjoinValue E a s t).mpr spec, ?_⟩
    intro other h
    exact model_extensionality E model fun x => ((realize_adjoinValue E a s other).mp h x).trans (spec x).symm
  obtain ⟨adjoinMap, on, edgesRaw⟩ := exists_functionGraph E model adjoinValue ![a] oldPower total
  have edges (s t : M) : EdgeSpec E adjoinMap s t ↔ E s oldPower ∧ ∀ x, E x t ↔ E x s ∨ x = a :=
    (realize_edge E ![adjoinMap, s, t] 0 1 2).symm.trans
      ((edgesRaw s t).trans (and_congr_right fun _ => realize_adjoinValue E a s t))
  obtain ⟨added, addedSpec⟩ := exists_image E model on (fun _ h => h)
  have addedFinite := finite_image_of_finite_domain E model on oldFinite addedSpec
  obtain ⟨combined, combinedSpec⟩ := exists_binaryUnion E model oldPower added
  have combinedFinite := finite_union E model oldFinite addedFinite combinedSpec
  apply finite_of_subset E model combinedFinite
  intro s hs
  have subNew := (newPowerSpec s).mp hs
  let p : Formula 2 := (Formula.equal 1 0).neg
  obtain ⟨without, withoutRaw⟩ := (realize_separation E p).mp (model _ (IsZFAxiom.separation p)) ![a] s
  have withoutSpec (x : M) : E x without ↔ E x s ∧ x ≠ a := withoutRaw x
  have withoutOld : E without oldPower := (oldPowerSpec without).mpr (by
    intro x hx
    obtain ⟨xs, ne⟩ := (withoutSpec x).mp hx
    exact ((newSpec x).mp (subNew x xs)).resolve_right ne)
  by_cases hasA : E a s
  · have adjoinSpec (x : M) : E x s ↔ E x without ∨ x = a := by
      constructor
      · intro hx
        by_cases eq : x = a
        · exact .inr eq
        · exact .inl ((withoutSpec x).mpr ⟨hx, eq⟩)
      · rintro (hx | rfl)
        · exact ((withoutSpec x).mp hx).1
        · exact hasA
    have imageIn : E s added := (addedSpec s).mpr ⟨without, withoutOld, (edges without s).mpr ⟨withoutOld, adjoinSpec⟩⟩
    exact (combinedSpec s).mpr (.inr imageIn)
  · have same : s = without := model_extensionality E model fun x =>
      ⟨fun hx => (withoutSpec x).mpr ⟨hx, fun eq => hasA (eq ▸ hx)⟩, fun hx => ((withoutSpec x).mp hx).1⟩
    exact (combinedSpec s).mpr (.inl (same.symm ▸ withoutOld))

/-- Power sets of internally finite ranges are internally finite, including
ranges indexed by nonstandard natural numbers in a model of ZF. -/
theorem finite_powerOfRange (model : Models E ZF) {w d f p : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hd : E d w)
    (graph : Realize E ![f, d] (functionOn 0 1))
    (powerSpec : ∀ s, E s p ↔ ∀ x, E x s → RangeAt E f d x) : Realize E ![p] finiteFormula := by
  have all := omega_induction E model omegaSpec finitePowerRange Fin.elim0 (by
    intro d _ empty
    apply (realize_finitePowerRange E d).mpr
    intro f graph p spec
    obtain ⟨emptySet, emptyRaw⟩ := model emptySet IsZFAxiom.emptySet
    have emptySpec := (realize_empty E _ 0).mp emptyRaw
    obtain ⟨single, singleSpec⟩ := exists_adjoin E model emptySet emptySet
    have singleFinite := adjoin_is_finite E model (empty_is_finite E model emptySpec) (emptySpec emptySet) singleSpec
    apply finite_of_subset E model singleFinite
    intro s hs
    have sEmpty : EmptySpec E s := by
      intro x hx
      obtain ⟨i, hi, _⟩ := (spec s).mp hs x hx
      exact empty i hi
    have eq : s = emptySet := model_extensionality E model fun x =>
      ⟨fun hx => (sEmpty x hx).elim, fun hx => (emptySpec x hx).elim⟩
    exact (singleSpec s).mpr (.inr eq)) (by
    intro d d' _ _ succ ih
    apply (realize_finitePowerRange E d').mpr
    intro f graph p spec
    obtain ⟨g, a, graphG, ranges⟩ := exists_succRangeRestriction E model graph succ
    obtain ⟨old, oldSpec⟩ := exists_image E model graphG (fun _ h => h)
    obtain ⟨oldPower, oldPowerSpec⟩ := exists_powerSet E model old
    obtain ⟨new, newSpec⟩ := exists_image E model graph (fun _ h => h)
    have oldRangeSpec (s : M) : E s oldPower ↔ ∀ x, E x s → RangeAt E g d x := by
      exact (oldPowerSpec s).trans (forall_congr' fun x => imp_congr_right fun _ => oldSpec x)
    have oldFinite := (realize_finitePowerRange E d).mp ih g graphG oldPower oldRangeSpec
    have newPowerSpec (s : M) : E s p ↔ ∀ x, E x s → E x new :=
      (spec s).trans (forall_congr' fun x => imp_congr_right fun _ => (newSpec x).symm)
    have newRange (x : M) : E x new ↔ E x old ∨ x = a := (newSpec x).trans ((ranges x).trans (or_congr_left (oldSpec x).symm))
    exact finitePower_adjoin E model oldPowerSpec newPowerSpec newRange oldFinite)
  exact (realize_finitePowerRange E d).mp (all d hd) f graph p powerSpec

/-- ZF proves that the power set of any internally finite set is finite. -/
theorem finite_powerSet (model : Models E ZF) {s p : M}
    (finite : Realize E ![s] finiteFormula) (power : ∀ t, E t p ↔ ∀ x, E x t → E x s) :
    Realize E ![p] finiteFormula := by
  obtain ⟨w, hw, d, hd, f, _, surj⟩ := (realize_finiteFormula E s).mp finite
  have onto := (realize_surjection E ![f, d, s] 0 1 2).mp surj
  have map := (realize_mapsTo E ![f, d, s] 0 1 2).mp onto.1
  have range (x : M) : E x s ↔ RangeAt E f d x := by
    constructor
    · exact onto.2 x
    · rintro ⟨i, hi, edge⟩
      exact map.2 i x hi edge
  exact finite_powerOfRange E model hw hd map.1
    (fun t => (power t).trans (forall_congr' fun x => imp_congr_right fun _ => range x))

#print axioms finite_powerOfRange
#print axioms finite_powerSet

end OAI.PartitionConsistency.InternalFinitePowerSet
