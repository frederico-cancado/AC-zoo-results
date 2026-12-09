import InternalCardinalOperations
import InternalNormalFormParts

/-!
# Comparing internal ordinal profiles

A profile records a bijection with a tagged sum of a generator product and
an ordinal. Coordinate inclusions induce an injection between any sets with
the supplied profiles. All maps in the proof are internal graphs.
-/

namespace OAI.PartitionConsistency.InternalCardinalNormalForm

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalDisjointUnion InternalAntichains InternalFiniteSets InternalCardinalOperations
open InternalOrdinalOrder

variable {M : Type*} (E : M → M → Prop)

def cardinalForm {n : ℕ} (A l r X α β : Fin n) : Formula n :=
  let witness : Formula 9 := (cartesian 6 0 4).conj ((disjointUnion 7 6 5 1 2).conj
    ((injection 8 7 3).conj (surjection 8 7 3)))
  rename ![A, l, r, X, α, β] (.ex (.ex (.ex witness)))

def CardinalForm (A l r X α β : M) : Prop :=
  ∃ P D f, Realize E ![P, A, α] (cartesian 0 1 2) ∧
    Realize E ![D, P, β, l, r] (disjointUnion 0 1 2 3 4) ∧
    Realize E ![f, D, X] (injection 0 1 2) ∧ Realize E ![f, D, X] (surjection 0 1 2)

theorem realize_cardinalForm {n : ℕ} (v : Fin n → M) (A l r X α β : Fin n) :
    Realize E v (cardinalForm A l r X α β) ↔ CardinalForm E (v A) (v l) (v r) (v X) (v α) (v β) := by
  simp only [cardinalForm, CardinalForm, realize_rename, Realize]
  apply exists_congr
  intro P
  apply exists_congr
  intro D
  apply exists_congr
  intro f
  refine and_congr ((realize_cartesian E _ 6 0 4).trans (realize_cartesian E ![P, v A, v α] 0 1 2).symm) ?_
  refine and_congr ((realize_disjointUnion E _ 7 6 5 1 2).trans
    (realize_disjointUnion E ![D, P, v β, v l, v r] 0 1 2 3 4).symm) ?_
  exact and_congr (injection_normalize E _ 8 7 3) (surjection_normalize E _ 8 7 3)

theorem exists_distinctTags (model : Models E ZF) : ∃ l r : M, l ≠ r := by
  obtain ⟨l, hL⟩ := model emptySet IsZFAxiom.emptySet
  have emptyL := (realize_empty E _ 0).mp hL
  obtain ⟨r, hR⟩ := unorderedPair_exists E model l l
  exact ⟨l, r, fun eq => emptyL l (eq.symm ▸ (hR l).mpr (.inl rfl))⟩

theorem ordinal_normalize {n : ℕ} (v : Fin n → M) (a : Fin n) :
    Realize E v (ordinal a) ↔ Realize E ![v a] (ordinal 0) := by
  have env : v ∘ ![a] = ![v a] ∘ ![0] := by
    funext i
    fin_cases i
    rfl
  simp only [ordinal, transitiveSet, membershipLinear, membershipWellFounded, Realize,
    realize_rename, env]

theorem realize_ordinalProductImages (A : M) : Realize E ![A] ordinalProductImages ↔
    ∀ X, (∃ x, E x X) → ∃ eta, Realize E ![eta] (ordinal 0) ∧
      ∃ C, Realize E ![C, A, eta] (cartesian 0 1 2) ∧ ∃ f, Realize E ![f, C, X] (surjection 0 1 2) := by
  simp only [ordinalProductImages, Realize]
  apply forall_congr'
  intro X
  let ax : Fin 2 → M := Fin.snoc ![A] X
  refine imp_congr (realize_nonempty E ax 1) ?_
  apply exists_congr
  intro eta
  let axEta : Fin 3 → M := Fin.snoc ax eta
  refine and_congr (ordinal_normalize E axEta 2) ?_
  apply exists_congr
  intro C
  let axEtaC : Fin 4 → M := Fin.snoc axEta C
  refine and_congr ((realize_cartesian E axEtaC 3 0 2).trans (realize_cartesian E ![C, A, eta] 0 1 2).symm) ?_
  apply exists_congr
  intro f
  exact surjection_normalize E (Fin.snoc axEtaC f) 4 3 1

/-- The formal representatives used by the normal-form proof are monotone in
both ordinal coordinates. -/
theorem embeds_of_profile_le (model : Models E ZF) {A l r X Y α β α' β' : M}
    (hX : CardinalForm E A l r X α β) (hY : CardinalForm E A l r Y α' β')
    (hα' : Realize E ![α'] (ordinal 0)) (hβ' : Realize E ![β'] (ordinal 0))
    (leA : E α α' ∨ α = α') (leB : E β β' ∨ β = β') :
    ∃ h, Realize E ![h, X, Y] (injection 0 1 2) := by
  obtain ⟨P, D, f, prod, sum, inj, onto⟩ := hX
  obtain ⟨P', D', f', prod', sum', inj', _⟩ := hY
  have incα (x : M) (hx : E x α) : E x α' :=
    leA.elim (fun lt => ordinal_transitive E hα' lt hx) (fun eq => eq ▸ hx)
  have incβ (x : M) (hx : E x β) : E x β' :=
    leB.elim (fun lt => ordinal_transitive E hβ' lt hx) (fun eq => eq ▸ hx)
  have incP (x : M) (hx : E x P) : E x P' := by
    obtain ⟨a, v, ha, hv, pair⟩ := ((realize_cartesian E ![P, A, α] 0 1 2).mp prod x).mp hx
    exact ((realize_cartesian E ![P', A, α'] 0 1 2).mp prod' x).mpr ⟨a, v, ha, incα v hv, pair⟩
  have incD (x : M) (hx : E x D) : E x D' := by
    obtain ⟨a, left | right⟩ := ((realize_disjointUnion E ![D, P, β, l, r] 0 1 2 3 4).mp sum x).mp hx
    · exact ((realize_disjointUnion E ![D', P', β', l, r] 0 1 2 3 4).mp sum' x).mpr
        ⟨a, .inl ⟨incP a left.1, left.2⟩⟩
    · exact ((realize_disjointUnion E ![D', P', β', l, r] 0 1 2 3 4).mp sum' x).mpr
        ⟨a, .inr ⟨incβ a right.1, right.2⟩⟩
  obtain ⟨reverse, reverseInj, _, _⟩ := exists_inverse_bijection E model inj onto
  obtain ⟨incl, inclInj⟩ := exists_inclusion_injection E model incD
  obtain ⟨mid, midInj⟩ := exists_composition_injection E model reverseInj inclInj
  exact exists_composition_injection E model midInj inj'

theorem cardinalForm_empty (model : Models E ZF) {A l r X : M} (hX : EmptySpec E X) :
    CardinalForm E A l r X X X := by
  obtain ⟨P, hP⟩ := InternalSetOperations.exists_cartesian E model A X
  obtain ⟨D, hD⟩ := exists_disjointUnion E model P X l r
  have emptyP : EmptySpec E P := by
    intro p hp
    obtain ⟨_, x, _, hx, _⟩ := ((realize_cartesian E ![P, A, X] 0 1 2).mp hP p).mp hp
    exact hX x hx
  have emptyD : EmptySpec E D := by
    intro d hd
    obtain ⟨x, ⟨hx, _⟩ | ⟨hx, _⟩⟩ :=
      ((realize_disjointUnion E ![D, P, X, l, r] 0 1 2 3 4).mp hD d).mp hd
    · exact emptyP x hx
    · exact hX x hx
  obtain ⟨f, hi, hs⟩ := exists_empty_bijection E model emptyD hX
  exact ⟨P, D, f, hP, hD, hi, hs⟩

theorem cardinalForm_of_parts (model : Models E ZF) {A l r X J Y W P α β f g h : M}
    (tags : l ≠ r) (cover : ∀ x, E x X ↔ E x Y ∨ E x W) (disjoint : ∀ x, E x Y → ¬ E x W)
    (product : Realize E ![P, A, J] (cartesian 0 1 2))
    (iF : Realize E ![f, P, Y] (injection 0 1 2)) (sF : Realize E ![f, P, Y] (surjection 0 1 2))
    (iG : Realize E ![g, α, J] (injection 0 1 2)) (sG : Realize E ![g, α, J] (surjection 0 1 2))
    (iH : Realize E ![h, β, W] (injection 0 1 2)) (sH : Realize E ![h, β, W] (surjection 0 1 2)) :
    CardinalForm E A l r X α β := by
  obtain ⟨Q, hQ⟩ := InternalSetOperations.exists_cartesian E model A α
  obtain ⟨mid, iMid, sMid⟩ := exists_productBijection_right E model iG sG hQ product
  obtain ⟨left, iLeft, sLeft⟩ := exists_composition_bijection E model iMid sMid iF sF
  obtain ⟨D, hD⟩ := exists_disjointUnion E model Q β l r
  obtain ⟨out, iOut, sOut⟩ := exists_bijection_of_disjointParts E model tags hD iLeft sLeft iH sH cover disjoint
  exact ⟨Q, D, out, hQ, hD, iOut, sOut⟩

end OAI.PartitionConsistency.InternalCardinalNormalForm
