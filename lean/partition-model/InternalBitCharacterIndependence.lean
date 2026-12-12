import InternalFiniteSeparatorIteration
import InternalLinearComplement

/-! Internal independence from distinct zero-one operator characters. -/

namespace OAI.PartitionConsistency.InternalBitCharacterIndependence

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFields InternalLinearBasis
open InternalProjectionLinearity InternalLinearComplement InternalIndependentSubsets InternalFiniteSeparatorIteration

variable {M : Type*} (E : M → M → Prop)

/-- Nonzero common zero-one eigenvectors carrying distinct internal character
sets are internally linearly independent. -/
theorem independent_of_distinct_bitCharacters (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval indices family labels characters : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (sub : ∀ v, E v generating → E v vectors)
    (nonzero : ∀ v, E v generating → v ≠ zero)
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (operatorLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (labelsMap : Realize E ![labels, generating, characters] (mapsTo 0 1 2))
    (labelSub : ∀ v label, E v generating → EdgeSpec E labels v label → ∀ i, E i label → E i indices)
    (labelInjective : ∀ u v lu lv, E u generating → E v generating →
      EdgeSpec E labels u lu → EdgeSpec E labels v lv → lu = lv → u = v)
    (eigen : ∀ i op v label, E i indices → EdgeSpec E family i op → E v generating → EdgeSpec E labels v label →
      (E i label → EdgeSpec E op v v) ∧ (¬ E i label → EdgeSpec E op v zero)) :
    Independent E w scalars vectors generating scalarZero zero alphabet eval := by
  classical
  have labelInfo := (realize_mapsTo E ![labels, generating, characters] 0 1 2).mp labelsMap
  apply independent_of_stable_pairwise_separators E model omegaSpec field space setup sub nonzero
  intro n tags targetIndex target hn tagsInj targetIndexIn targetTag i v hi tag different
  have tagInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
    ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  have targetGen := tagInfo.2 targetIndex target targetIndexIn targetTag
  have vGen := tagInfo.2 i v hi tag
  obtain ⟨targetLabel, targetLabelEdge, _⟩ := ((realize_functionOn E ![labels, generating] 0 1).mp labelInfo.1).2 target targetGen
  obtain ⟨vLabel, vLabelEdge, _⟩ := ((realize_functionOn E ![labels, generating] 0 1).mp labelInfo.1).2 v vGen
  have labelsNe : targetLabel ≠ vLabel := by
    intro eq
    exact different (labelInjective v target vLabel targetLabel vGen targetGen vLabelEdge targetLabelEdge eq.symm)
  have difference : ∃ k, E k indices ∧ ((E k targetLabel ∧ ¬ E k vLabel) ∨ (¬ E k targetLabel ∧ E k vLabel)) := by
    by_contra absent
    apply labelsNe
    apply model_extensionality E model
    intro k
    constructor
    · intro kt
      by_contra kv
      exact absent ⟨k, labelSub target targetLabel targetGen targetLabelEdge k kt, .inl ⟨kt, kv⟩⟩
    · intro kv
      by_contra kt
      exact absent ⟨k, labelSub v vLabel vGen vLabelEdge k kv, .inr ⟨kt, kv⟩⟩
  obtain ⟨k, kIn, opposite⟩ := difference
  obtain ⟨op, opEdge, _⟩ := ((realize_functionOn E ![family, indices] 0 1).mp familyOn).2 k kIn
  have linear := operatorLinear k op kIn opEdge
  rcases opposite with ⟨targetBit, vBit⟩ | ⟨targetBit, vBit⟩
  · refine ⟨op, linear, (eigen k op target targetLabel kIn opEdge targetGen targetLabelEdge).1 targetBit,
      (eigen k op v vLabel kIn opEdge vGen vLabelEdge).2 vBit, ?_⟩
    intro j u hj tagU
    have uGen := tagInfo.2 j u hj tagU
    obtain ⟨uLabel, uLabelEdge, _⟩ := ((realize_functionOn E ![labels, generating] 0 1).mp labelInfo.1).2 u uGen
    by_cases bit : E k uLabel
    · exact .inl ((eigen k op u uLabel kIn opEdge uGen uLabelEdge).1 bit)
    · exact .inr ((eigen k op u uLabel kIn opEdge uGen uLabelEdge).2 bit)
  · obtain ⟨complement, complementLinear, equation⟩ := exists_linearComplement E model space linear
    have complementInfo := (realize_mapsTo E ![complement, vectors, vectors] 0 1 2).mp complementLinear.1
    have compValues (u : M) (hu : E u generating) : ∃ out, EdgeSpec E complement u out ∧
        (EdgeSpec E op u u → out = zero) ∧ (EdgeSpec E op u zero → out = u) := by
      have uIn := sub u hu
      obtain ⟨out, edge, _⟩ := ((realize_functionOn E ![complement, vectors] 0 1).mp complementInfo.1).2 u uIn
      exact ⟨out, edge, complement_swaps_zero_and_fixed E model space complementLinear.1 equation uIn edge⟩
    obtain ⟨targetOut, targetOutEdge, _, targetKilled⟩ := compValues target targetGen
    obtain ⟨vOut, vOutEdge, vFixed, _⟩ := compValues v vGen
    have targetEq := targetKilled ((eigen k op target targetLabel kIn opEdge targetGen targetLabelEdge).2 targetBit)
    have vEq := vFixed ((eigen k op v vLabel kIn opEdge vGen vLabelEdge).1 vBit)
    refine ⟨complement, complementLinear, targetEq ▸ targetOutEdge, vEq ▸ vOutEdge, ?_⟩
    intro j u hj tagU
    have uGen := tagInfo.2 j u hj tagU
    obtain ⟨uLabel, uLabelEdge, _⟩ := ((realize_functionOn E ![labels, generating] 0 1).mp labelInfo.1).2 u uGen
    obtain ⟨out, outEdge, wasFixed, wasKilled⟩ := compValues u uGen
    by_cases bit : E k uLabel
    · exact .inr ((wasFixed ((eigen k op u uLabel kIn opEdge uGen uLabelEdge).1 bit)) ▸ outEdge)
    · exact .inl ((wasKilled ((eigen k op u uLabel kIn opEdge uGen uLabelEdge).2 bit)) ▸ outEdge)

#print axioms independent_of_distinct_bitCharacters

end OAI.PartitionConsistency.InternalBitCharacterIndependence
