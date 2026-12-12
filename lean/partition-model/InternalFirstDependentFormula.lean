import InternalLeastDependentSubset

/-! Total first-order selection from a fixed well-order. -/

namespace OAI.PartitionConsistency.InternalFirstDependentFormula

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
open InternalLeastDependentSubset InternalFiniteSubsetSizeOrder InternalWellOrderCodes

variable {M : Type*} (E : M → M → Prop)

/-- Select the first candidate, or a fixed default when there is none. -/
def firstOrDefault {n : ℕ} (candidate : Formula (n + 1)) : Formula (n + 4) :=
  let domain : Fin (n + 4) := (Fin.last n).castSucc.castSucc.castSucc
  let priority : Fin (n + 4) := (Fin.last (n + 1)).castSucc.castSucc
  let fallback : Fin (n + 4) := (Fin.last (n + 2)).castSucc
  let selected : Fin (n + 4) := Fin.last (n + 3)
  let args : Fin (n + 1) → Fin (n + 4) :=
    Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc) selected
  let other : Fin (n + 5) := Fin.last (n + 4)
  let otherArgs : Fin (n + 1) → Fin (n + 5) :=
    Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc.castSucc) other
  let candidateOther : Formula (n + 5) := rename otherArgs candidate
  let otherIn : Formula (n + 5) := Formula.mem other domain.castSucc
  let first : Formula (n + 4) := ((Formula.mem selected domain).conj (rename args candidate)).conj
    (.all ((otherIn.conj candidateOther).imp (edge priority.castSucc other selected.castSucc).neg))
  first.disj ((Formula.all (otherIn.imp candidateOther.neg)).conj (Formula.equal selected fallback))

/-- The formula expresses firstness and has an unambiguous fallback. -/
theorem realize_firstOrDefault {n : ℕ} (candidate : Formula (n + 1)) (params : Fin n → M)
    (domain priority fallback selected : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params domain) priority) fallback) selected) (firstOrDefault candidate) ↔
      (E selected domain ∧ Realize E (Fin.snoc params selected) candidate ∧
        ∀ other, E other domain → Realize E (Fin.snoc params other) candidate → ¬ EdgeSpec E priority other selected) ∨
      ((∀ other, E other domain → ¬ Realize E (Fin.snoc params other) candidate) ∧ selected = fallback) := by
  have envSelected :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params domain) priority) fallback) selected) ∘
        Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc) (Fin.last (n + 3)) =
      Fin.snoc params selected := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Function.comp_apply]
  have envOther (other : M) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params domain) priority) fallback) selected) other) ∘
        Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc.castSucc) (Fin.last (n + 4)) =
      Fin.snoc params other := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Function.comp_apply]
  simp [firstOrDefault, Realize, realize_rename, envSelected, envOther, realize_edge, and_imp, and_assoc]

theorem existsUnique_firstOrDefault {n : ℕ} (model : Models E ZF)
    (candidate : Formula (n + 1)) (params : Fin n → M)
    {domain priority fallback : M} (order : WellOrderCode E domain priority) :
    ∃! selected, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params domain) priority) fallback) selected) (firstOrDefault candidate) := by
  classical
  by_cases inhabited : ∃ s, E s domain ∧ Realize E (Fin.snoc params s) candidate
  · obtain ⟨selected, first, unique⟩ := exists_unique_firstCandidate E model candidate params order inhabited
    refine ⟨selected, (realize_firstOrDefault E candidate params domain priority fallback selected).mpr (.inl first), ?_⟩
    intro other h
    rcases (realize_firstOrDefault E candidate params domain priority fallback other).mp h with firstOther | ⟨none, _⟩
    · exact unique other firstOther
    · exact (none selected first.1 first.2.1).elim
  · have none : ∀ other, E other domain → ¬ Realize E (Fin.snoc params other) candidate := by
      intro other hs dep
      exact inhabited ⟨other, hs, dep⟩
    refine ⟨fallback, (realize_firstOrDefault E candidate params domain priority fallback fallback).mpr (.inr ⟨none, rfl⟩), ?_⟩
    intro other h
    rcases (realize_firstOrDefault E candidate params domain priority fallback other).mp h with firstOther | ⟨_, eq⟩
    · exact (none other firstOther.1 firstOther.2.1).elim
    · exact eq

/-- With a dependent restriction available, the formula selects the first
dependent restriction in the supplied, fixed well-order. -/
theorem existsUnique_firstIndexedDependent (model : Models E ZF)
    {w scalars vectors scalarZero zero alphabet eval projected finiteSets priority fallback : M}
    (order : WellOrderCode E finiteSets priority)
    (inhabited : ∃ s, E s finiteSets ∧ IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected s) :
    ∃! selected,
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        ![w, scalars, vectors, scalarZero, zero, alphabet, eval, projected] finiteSets) priority) fallback) selected)
        (firstOrDefault indexedDependent) ∧
      E selected finiteSets ∧ IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected selected ∧
      ∀ other, E other finiteSets → IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected other →
        ¬ EdgeSpec E priority other selected := by
  let params : Fin 8 → M := ![w, scalars, vectors, scalarZero, zero, alphabet, eval, projected]
  obtain ⟨selected, selectedFormula, unique⟩ :=
    existsUnique_firstOrDefault E model indexedDependent params order
  have semantics := (realize_firstOrDefault E indexedDependent params finiteSets priority fallback selected).mp selectedFormula
  have first : E selected finiteSets ∧ IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected selected ∧
      ∀ other, E other finiteSets → IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected other →
        ¬ EdgeSpec E priority other selected := by
    rcases semantics with ⟨hs, hd, minimal⟩ | ⟨none, _⟩
    · refine ⟨hs, (realize_indexedDependent E w scalars vectors scalarZero zero alphabet eval projected selected).mp hd, ?_⟩
      intro other ho dep
      exact minimal other ho ((realize_indexedDependent E w scalars vectors scalarZero zero alphabet eval projected other).mpr dep)
    · obtain ⟨s, hs, dep⟩ := inhabited
      exact (none s hs ((realize_indexedDependent E w scalars vectors scalarZero zero alphabet eval projected s).mpr dep)).elim
  refine ⟨selected, ⟨selectedFormula, first⟩, ?_⟩
  intro other h
  exact unique other h.1

#print axioms existsUnique_firstIndexedDependent

/-- A dependent projected family supplies a candidate for the fixed-order
formula; no new order is selected at the stage. -/
theorem existsUnique_firstDependent_of_indexedDependence (model : Models E ZF)
    {w scalars vectors scalarZero zero alphabet eval projected carrier family finiteSets priority fallback : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (projectedMap : Realize E ![projected, carrier, vectors] (mapsTo 0 1 2))
    (familySpec : ∀ v, E v family ↔ ∃ i, E i carrier ∧ EdgeSpec E projected i v)
    (dependent : ¬ (Realize E ![projected, carrier, vectors] (injection 0 1 2) ∧
      InternalIndependentSubsets.Independent E w scalars vectors family scalarZero zero alphabet eval))
    (finiteSpec : ∀ s, E s finiteSets ↔ (∀ i, E i s → E i carrier) ∧ Realize E ![s] finiteFormula)
    (order : WellOrderCode E finiteSets priority) :
    ∃! selected,
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        ![w, scalars, vectors, scalarZero, zero, alphabet, eval, projected] finiteSets) priority) fallback) selected)
        (firstOrDefault indexedDependent) ∧
      E selected finiteSets ∧ IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected selected ∧
      ∀ other, E other finiteSets → IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected other →
        ¬ EdgeSpec E priority other selected := by
  obtain ⟨s, sub, finite, dep⟩ := finiteDependentSubset_of_indexedDependence E model omegaSpec projectedMap familySpec dependent
  exact existsUnique_firstIndexedDependent E model order ⟨s, (finiteSpec s).mpr ⟨sub, finite⟩, dep⟩

#print axioms existsUnique_firstDependent_of_indexedDependence

#print axioms existsUnique_firstOrDefault

end OAI.PartitionConsistency.InternalFirstDependentFormula
