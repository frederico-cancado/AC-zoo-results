import InternalSingletonCoefficientSum

/-! Finite sums of coefficient graphs supported at a single coordinate. -/

namespace OAI.PartitionConsistency.InternalSingleValueSum

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFiniteIndexedFold
open InternalFiniteCoefficientSum InternalOneHotFold InternalPrefixTracker

variable {M : Type*} (E : M → M → Prop)

/-- A graph with value `value` at one index and zero elsewhere sums to
`value`, including the case where `value` itself is zero. -/
theorem singleValue_coefficientSum (model : Models E ZF)
    {w scalars square add zero value domain graph support selected : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E scalars square add zero)
    (comm : ∀ a b ab ba, E a scalars → E b scalars →
      StepValue E add a b ab → StepValue E add b a ba → ab = ba)
    (valueIn : E value scalars) (selectedIn : E selected domain)
    (graphMap : Realize E ![graph, domain, scalars] (mapsTo 0 1 2))
    (graphValues : ∀ x a, EdgeSpec E graph x a ↔ E x domain ∧
      ((x = selected ∧ a = value) ∨ (x ≠ selected ∧ a = zero)))
    (finite : Realize E ![support] finiteFormula) (supportSpec : SupportSpec E domain zero graph support) :
    CoefficientSum E w scalars add zero domain graph value := by
  classical
  obtain ⟨result, ⟨_, sum⟩, _⟩ := existsUnique_coefficientSum E model omegaSpec group comm graphMap finite supportSpec
  obtain ⟨actualSupport, actualSpec, n, enumeration, letters, code, hn, inj, surj, lettersMap, letterEdges, pair, fold⟩ := sum
  have supportEq : actualSupport = support := model_extensionality E model fun x => (actualSpec x).trans (supportSpec x).symm
  subst actualSupport
  have enInfo := (realize_mapsTo E ![enumeration, n, support] 0 1 2).mp
    ((realize_injection E ![enumeration, n, support] 0 1 2).mp inj).1
  have letterValue (i tag a : M) (hi : E i n) (tagEdge : EdgeSpec E enumeration i tag)
      (valueEdge : EdgeSpec E letters i a) :
      (tag = selected → a = value) ∧ (tag ≠ selected → a = zero) := by
    obtain ⟨_, tag', tagEdge', graphEdge⟩ := (letterEdges i a).mp valueEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![enumeration, n] 0 1).mp enInfo.1).2 i hi
    have eq := (unique tag' tagEdge').trans (unique tag tagEdge).symm
    subst tag'
    rcases ((graphValues tag a).mp graphEdge).2 with ⟨tagEq, valueEq⟩ | ⟨tagNe, valueEq⟩
    · exact ⟨fun _ => valueEq, fun h => (h tagEq).elim⟩
    · exact ⟨fun h => (tagNe h).elim, fun _ => valueEq⟩
  have foldValue := oneHotFold_value E model omegaSpec hn group valueIn inj lettersMap pair letterValue fold
  have resultEq : result = value := by
    by_cases hs : E selected support
    · have onto := (realize_surjection E ![enumeration, n, support] 0 1 2).mp surj
      obtain ⟨i, hi, tag⟩ := onto.2 selected hs
      exact foldValue.1 ⟨i, hi, tag⟩
    · have valueEq : value = zero := by
        by_contra ne
        exact hs ((supportSpec selected).mpr
          ⟨selectedIn, value, (graphValues selected value).mpr ⟨selectedIn, .inl ⟨rfl, rfl⟩⟩, ne⟩)
      have absent : ¬ HasTag E enumeration selected n := by
        rintro ⟨i, hi, edge⟩
        exact hs (enInfo.2 i selected hi edge)
      exact (foldValue.2 absent).trans valueEq.symm
  subst result
  exact ⟨support, supportSpec, n, enumeration, letters, code, hn, inj, surj, lettersMap, letterEdges, pair, fold⟩

end OAI.PartitionConsistency.InternalSingleValueSum
