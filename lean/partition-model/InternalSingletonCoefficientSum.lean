import InternalFiniteCoefficientSum
import InternalOneHotFold

/-! The finite sum of a one-hot coefficient graph is one. -/

namespace OAI.PartitionConsistency.InternalSingletonCoefficientSum

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFields InternalFunctionSpaces InternalFiniteIndexedFold
open InternalFiniteCoefficientSum InternalOneHotFold InternalPrefixTracker

variable {M : Type*} (E : M → M → Prop)

/-- A coefficient graph equal to one at a selected index and zero elsewhere
has coefficient sum one. -/
theorem oneHot_coefficientSum (model : Models E ZF)
    {w scalars square add mul zero one domain graph support selected : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars square add mul zero one)
    (selectedIn : E selected domain)
    (graphMap : Realize E ![graph, domain, scalars] (mapsTo 0 1 2))
    (graphValues : ∀ x a, EdgeSpec E graph x a ↔ E x domain ∧
      ((x = selected ∧ a = one) ∨ (x ≠ selected ∧ a = zero)))
    (finite : Realize E ![support] finiteFormula) (supportSpec : SupportSpec E domain zero graph support) :
    CoefficientSum E w scalars add zero domain graph one := by
  have oneNe : one ≠ zero := Ne.symm field.distinct
  have selectedSupport : E selected support := (supportSpec selected).mpr
    ⟨selectedIn, one, (graphValues selected one).mpr ⟨selectedIn, .inl ⟨rfl, rfl⟩⟩, oneNe⟩
  obtain ⟨result, ⟨_, sum⟩, _⟩ := existsUnique_coefficientSum E model omegaSpec
    field.scalarLaws.addGroup field.scalarLaws.addComm graphMap finite supportSpec
  obtain ⟨actualSupport, actualSpec, n, enumeration, letters, code, hn, inj, surj, lettersMap, letterEdges, pair, fold⟩ := sum
  have supportEq : actualSupport = support := model_extensionality E model fun x => (actualSpec x).trans (supportSpec x).symm
  subst actualSupport
  have enInfo := (realize_mapsTo E ![enumeration, n, support] 0 1 2).mp
    ((realize_injection E ![enumeration, n, support] 0 1 2).mp inj).1
  have letterValue (i tag value : M) (hi : E i n) (tagEdge : EdgeSpec E enumeration i tag)
      (valueEdge : EdgeSpec E letters i value) :
      (tag = selected → value = one) ∧ (tag ≠ selected → value = zero) := by
    obtain ⟨_, tag', tagEdge', graphEdge⟩ := (letterEdges i value).mp valueEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![enumeration, n] 0 1).mp enInfo.1).2 i hi
    have eq := (unique tag' tagEdge').trans (unique tag tagEdge).symm
    subst tag'
    rcases ((graphValues tag value).mp graphEdge).2 with ⟨tagEq, valueEq⟩ | ⟨tagNe, valueEq⟩
    · exact ⟨fun _ => valueEq, fun h => (h tagEq).elim⟩
    · exact ⟨fun h => (tagNe h).elim, fun _ => valueEq⟩
  have onto := (realize_surjection E ![enumeration, n, support] 0 1 2).mp surj
  obtain ⟨i, hi, tag⟩ := onto.2 selected selectedSupport
  have resultEq := (oneHotFold_value E model omegaSpec hn field.scalarLaws.addGroup field.scalarLaws.oneIn
    inj lettersMap pair letterValue fold).1 ⟨i, hi, tag⟩
  subst result
  exact ⟨support, supportSpec, n, enumeration, letters, code, hn, inj, surj, lettersMap, letterEdges, pair, fold⟩

#print axioms oneHot_coefficientSum

end OAI.PartitionConsistency.InternalSingletonCoefficientSum
