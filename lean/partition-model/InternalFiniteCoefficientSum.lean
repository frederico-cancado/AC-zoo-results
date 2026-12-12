import InternalFunctionSpaces
import InternalFiniteIndexedFold
import InternalTranspositionInduction

/-! Summing a finitely supported internal coefficient graph. -/

namespace OAI.PartitionConsistency.InternalFiniteCoefficientSum

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFiniteIndexedFold InternalTranspositionInduction

variable {M : Type*} (E : M → M → Prop)

def CoefficientSum (w scalars add zero domain graph result : M) : Prop :=
  ∃ support, SupportSpec E domain zero graph support ∧
    FiniteIndexedFold E w scalars add zero support graph result

def coefficientSum : Formula 7 :=
  .ex ((supportSpec 4 3 5 7).conj (finiteIndexedFold 0 1 2 3 7 5 6))

theorem realize_coefficientSum (w scalars add zero domain graph result : M) :
    Realize E ![w, scalars, add, zero, domain, graph, result] coefficientSum ↔
      CoefficientSum E w scalars add zero domain graph result := by
  simp [coefficientSum, CoefficientSum, Realize, realize_supportSpec, realize_finiteIndexedFold,
    ]

/-- The sum over the exact finite support is uniquely defined, independently
of its internal enumeration. -/
theorem existsUnique_coefficientSum (model : Models E ZF)
    {w scalars square add zero domain graph support : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E scalars square add zero)
    (comm : ∀ a b ab ba, E a scalars → E b scalars → StepValue E add a b ab → StepValue E add b a ba → ab = ba)
    (graphMap : Realize E ![graph, domain, scalars] (mapsTo 0 1 2))
    (finite : Realize E ![support] finiteFormula) (supportSpec : SupportSpec E domain zero graph support) :
    ∃! result, E result scalars ∧ CoefficientSum E w scalars add zero domain graph result := by
  have info := (realize_mapsTo E ![graph, domain, scalars] 0 1 2).mp graphMap
  have sub (x : M) (hx : E x support) : E x domain := ((supportSpec x).mp hx).1
  obtain ⟨restricted, restrictedOn, restriction⟩ := exists_graphRestriction E model info.1 sub
  have restrictedMap : Realize E ![restricted, support, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![restricted, support, scalars] 0 1 2).mpr
      ⟨restrictedOn, fun x y hx edge => info.2 x y (sub x hx) ((restriction x y).mp edge).2⟩
  obtain ⟨result, resultIn, fold⟩ := exists_finiteIndexedFold E model omegaSpec group finite restrictedMap
  obtain ⟨n, enumeration, letters, code, hn, inj, surj, lettersMap, letterEdges, pair, wordFold⟩ := fold
  have enInfo := (realize_mapsTo E ![enumeration, n, support] 0 1 2).mp
    ((realize_injection E ![enumeration, n, support] 0 1 2).mp inj).1
  have graphEdges (i a : M) : EdgeSpec E letters i a ↔ E i n ∧
      ∃ x, EdgeSpec E enumeration i x ∧ EdgeSpec E graph x a := by
    rw [letterEdges i a]
    constructor
    · rintro ⟨hi, x, ex, ev⟩
      exact ⟨hi, x, ex, ((restriction x a).mp ev).2⟩
    · rintro ⟨hi, x, ex, ev⟩
      exact ⟨hi, x, ex, (restriction x a).mpr ⟨enInfo.2 i x hi ex, ev⟩⟩
  have originalFold : FiniteIndexedFold E w scalars add zero support graph result :=
    ⟨n, enumeration, letters, code, hn, inj, surj, lettersMap, graphEdges, pair, wordFold⟩
  refine ⟨result, ⟨resultIn, support, supportSpec, originalFold⟩, ?_⟩
  rintro other ⟨_, otherSupport, otherSpec, otherFold⟩
  have supportEq : otherSupport = support := model_extensionality E model fun x => (otherSpec x).trans (supportSpec x).symm
  subst otherSupport
  exact finiteIndexedFold_unique_of_reordering E model (wordFold_reordering_invariant E model omegaSpec group comm)
    otherFold originalFold

#print axioms existsUnique_coefficientSum

end OAI.PartitionConsistency.InternalFiniteCoefficientSum
