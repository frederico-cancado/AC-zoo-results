import InternalFiniteIndexedPadding
import InternalFiniteCoefficientSum

/-! Expressing a coefficient sum over a larger finite set. -/

namespace OAI.PartitionConsistency.InternalCoefficientSumExtension

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFiniteSets InternalFiniteIndexedFold
open InternalFiniteIndexedPadding InternalFiniteCoefficientSum

variable {M : Type*} (E : M → M → Prop)

/-- A finite support sum can be taken over any finite set containing
that support and contained in the domain of the coefficient graph. -/
theorem coefficientSum_over_finite_superset (model : Models E ZF)
    {w carrier square op zero domain graph support large value : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (graphMap : Realize E ![graph, domain, carrier] (mapsTo 0 1 2))
    (supportSpec : SupportSpec E domain zero graph support)
    (finite : Realize E ![large] finiteFormula)
    (subDomain : ∀ i, E i large → E i domain)
    (subSupport : ∀ i, E i support → E i large)
    (fold : FiniteIndexedFold E w carrier op zero support graph value) :
    FiniteIndexedFold E w carrier op zero large graph value := by
  classical
  have graphInfo := (realize_mapsTo E ![graph, domain, carrier] 0 1 2).mp graphMap
  obtain ⟨restricted, restrictedOn, restriction⟩ := exists_graphRestriction E model graphInfo.1 subDomain
  have restrictedMap : Realize E ![restricted, large, carrier] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![restricted, large, carrier] 0 1 2).mpr
      ⟨restrictedOn, fun i a hi edge => graphInfo.2 i a (subDomain i hi) ((restriction i a).mp edge).2⟩
  obtain ⟨other, _, otherFold⟩ := exists_finiteIndexedFold E model omegaSpec group finite restrictedMap
  obtain ⟨n, en, letters, code, hn, inj, surj, lettersMap, edges, pair, wordFold⟩ := otherFold
  have enInfo := (realize_mapsTo E ![en, n, large] 0 1 2).mp
    ((realize_injection E ![en, n, large] 0 1 2).mp inj).1
  have graphEdges (i a : M) : EdgeSpec E letters i a ↔ E i n ∧
      ∃ x, EdgeSpec E en i x ∧ EdgeSpec E graph x a := by
    rw [edges i a]
    constructor
    · rintro ⟨hi, x, ex, ev⟩
      exact ⟨hi, x, ex, ((restriction x a).mp ev).2⟩
    · rintro ⟨hi, x, ex, ev⟩
      exact ⟨hi, x, ex, (restriction x a).mpr ⟨enInfo.2 i x hi ex, ev⟩⟩
  have largeFold : FiniteIndexedFold E w carrier op zero large graph other :=
    ⟨n, en, letters, code, hn, inj, surj, lettersMap, graphEdges, pair, wordFold⟩
  obtain ⟨m, em, smallLetters, smallCode, hm, smallInj, smallSurj, smallMap, smallEdges, smallPair, smallWordFold⟩ := fold
  have emInfo := (realize_mapsTo E ![em, m, support] 0 1 2).mp
    ((realize_injection E ![em, m, support] 0 1 2).mp smallInj).1
  have restrictedEdges (i a : M) : EdgeSpec E smallLetters i a ↔ E i m ∧
      ∃ x, EdgeSpec E em i x ∧ EdgeSpec E restricted x a := by
    rw [smallEdges i a]
    constructor
    · rintro ⟨hi, x, ex, ev⟩
      exact ⟨hi, x, ex, (restriction x a).mpr ⟨subSupport x (emInfo.2 i x hi ex), ev⟩⟩
    · rintro ⟨hi, x, ex, ev⟩
      exact ⟨hi, x, ex, ((restriction x a).mp ev).2⟩
  have smallRestricted : FiniteIndexedFold E w carrier op zero support restricted value :=
    ⟨m, em, smallLetters, smallCode, hm, smallInj, smallSurj, smallMap, restrictedEdges, smallPair, smallWordFold⟩
  have zeroExtra (i a : M) (hi : E i large) (notSupport : ¬ E i support)
      (edge : EdgeSpec E restricted i a) : a = zero := by
    by_contra ne
    exact notSupport ((supportSpec i).mpr ⟨subDomain i hi, a, ((restriction i a).mp edge).2, ne⟩)
  have same := finiteIndexedFold_zero_extension E model omegaSpec group comm restrictedMap subSupport zeroExtra smallRestricted
    ⟨n, en, letters, code, hn, inj, surj, lettersMap, edges, pair, wordFold⟩
  exact same.symm ▸ largeFold

#print axioms coefficientSum_over_finite_superset

end OAI.PartitionConsistency.InternalCoefficientSumExtension
