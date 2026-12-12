import InternalCoordinateCoefficientValues

/-! Uniform internal families of finite exact-coordinate-support groups. -/

namespace OAI.PartitionConsistency.InternalUniformCoordinateSupportGroups

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis InternalFunctionSpaces InternalFunctionVectorSpace InternalFields
open InternalPointwiseLaws InternalScalarActionLaws InternalIndependentSubsets InternalVectorSupports
open InternalCoordinateCoefficientValues

variable {M : Type*} (E : M → M → Prop)

private def fiberAt : Formula 4 :=
  .all ((Formula.mem 4 3).iff ((Formula.mem 4 1).conj (edge 0 4 2)))

private theorem realize_fiberAt (f x d group : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, x] d) group) fiberAt ↔
      ∀ v, E v group ↔ E v x ∧ EdgeSpec E f v d := by
  simp only [fiberAt, Realize, realize_edge]
  exact forall_congr' fun _ => iff_def.symm

/-- An independent family of finitely supported functions has one internal
support map and one internal family of its finite exact-support groups. -/
theorem exists_uniform_coordinateSupportGroups (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd action actionProduct
      alphabet vectorProduct vectorEval zeroVector units unitImage generating : M}
    (hOmega : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit → ∀ x y,
      EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (imageSpec : ∀ unit, E unit unitImage ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit)
    (basisSpec : BasisSpec E w scalars vectors unitImage zero zeroVector alphabet vectorEval)
    (independent : Independent E w scalars vectors generating zero zeroVector alphabet vectorEval) :
    ∃ supports supportRange groups,
      Realize E ![supports, generating] (functionOn 0 1) ∧
      (∀ v d, EdgeSpec E supports v d ↔ E v generating ∧ SupportSpec E domain zero v d) ∧
      (∀ d, E d supportRange ↔ ∃ v, E v generating ∧ EdgeSpec E supports v d) ∧
      (∀ d, E d supportRange → Realize E ![d] finiteFormula ∧ ∀ x, E x d → E x domain) ∧
      Realize E ![groups, supportRange] (functionOn 0 1) ∧
      (∀ d group, EdgeSpec E groups d group ↔ E d supportRange ∧
        ∀ v, E v group ↔ E v generating ∧ SupportSpec E domain zero v d) ∧
      ∀ d group, EdgeSpec E groups d group → Realize E ![group] finiteFormula := by
  let identityFormula : Formula 2 := Formula.equal 0 1
  obtain ⟨identity, identityOn, identityEdges⟩ := exists_functionGraph E model identityFormula Fin.elim0 generating (by
    intro v _; exact ⟨v, rfl, fun other h => h.symm⟩)
  have identitySpec (v u : M) : EdgeSpec E identity v u ↔ E v generating ∧ v = u := by
    have meaning : Realize E (Fin.snoc (Fin.snoc Fin.elim0 v) u) identityFormula ↔ v = u := by rfl
    exact (realize_edge E ![identity, v, u] 0 1 2).symm.trans
      ((identityEdges v u).trans (and_congr_right fun _ => meaning))
  obtain ⟨supports, supportsOn, rawSupportEdges⟩ := exists_vectorSupportGraph E model identityOn
  have supportEdges (v d : M) : EdgeSpec E supports v d ↔ E v generating ∧ SupportSpec E domain zero v d := by
    rw [rawSupportEdges]
    constructor
    · rintro ⟨hv, u, ue, support⟩
      have same := ((identitySpec v u).mp ue).2
      subst u
      exact ⟨hv, support⟩
    · rintro ⟨hv, support⟩
      exact ⟨hv, v, (identitySpec v v).mpr ⟨hv, rfl⟩, support⟩
  have supportFinite (v d : M) (edge : EdgeSpec E supports v d) :
      Realize E ![d] finiteFormula ∧ ∀ x, E x d → E x domain := by
    obtain ⟨vIn, support⟩ := (supportEdges v d).mp edge
    obtain ⟨_, other, otherFinite, otherSpec⟩ := (finite v).mp (independent.1 v vIn)
    have equal : d = other := model_extensionality E model fun x => (support x).trans (otherSpec x).symm
    exact ⟨equal.symm ▸ otherFinite, fun x hx => ((support x).mp hx).1⟩
  obtain ⟨supportRange, rangeSpec⟩ := exists_image E model supportsOn (fun _ h => h)
  have finiteFiber (d : M) (hd : E d supportRange) : ∃ group, Realize E ![group] finiteFormula ∧
      ∀ v, E v group ↔ E v generating ∧ EdgeSpec E supports v d := by
    obtain ⟨v, _, edge⟩ := (rangeSpec d).mp hd
    obtain ⟨dFinite, dSub⟩ := supportFinite v d edge
    obtain ⟨group, groupFinite, groupSpec⟩ := exists_finite_exactCoordinateSupport_group E model
      hOmega field space (fun f hf => ((finite f).mp hf).1) addSpec actionSpec setup zeroValues
      unitInj unitValues imageSpec basisSpec independent dFinite dSub
    refine ⟨group, groupFinite, fun u => ?_⟩
    rw [groupSpec u, supportEdges u d]
    exact ⟨fun h => ⟨h.1, h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have total (d : M) (hd : E d supportRange) :
      ∃! group, Realize E (Fin.snoc (Fin.snoc ![supports, generating] d) group) fiberAt := by
    obtain ⟨group, _, spec⟩ := finiteFiber d hd
    refine ⟨group, (realize_fiberAt E supports generating d group).mpr spec, ?_⟩
    intro other otherSpec
    exact model_extensionality E model fun v =>
      ((realize_fiberAt E supports generating d other).mp otherSpec v).trans (spec v).symm
  obtain ⟨groups, groupsOn, rawEdges⟩ := exists_functionGraph E model fiberAt ![supports, generating] supportRange total
  have groupEdges (d group : M) : EdgeSpec E groups d group ↔ E d supportRange ∧
      ∀ v, E v group ↔ E v generating ∧ SupportSpec E domain zero v d := by
    have raw : EdgeSpec E groups d group ↔ E d supportRange ∧
        ∀ v, E v group ↔ E v generating ∧ EdgeSpec E supports v d :=
      (realize_edge E ![groups, d, group] 0 1 2).symm.trans
        ((rawEdges d group).trans (and_congr_right fun _ => realize_fiberAt E supports generating d group))
    rw [raw]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro v
    rw [supportEdges v d]
    exact iff_congr Iff.rfl ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1, h.2⟩⟩
  refine ⟨supports, supportRange, groups, supportsOn, supportEdges, rangeSpec, ?_, groupsOn, groupEdges, ?_⟩
  · intro d hd
    obtain ⟨v, _, edge⟩ := (rangeSpec d).mp hd
    exact supportFinite v d edge
  · intro d group edge
    have hd := ((groupEdges d group).mp edge).1
    obtain ⟨other, finite, spec⟩ := finiteFiber d hd
    have same : group = other := model_extensionality E model fun v => by
      rw [((groupEdges d group).mp edge).2 v, spec v, supportEdges v d]
      exact ⟨fun h => ⟨h.1, h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    exact same.symm ▸ finite

#print axioms exists_uniform_coordinateSupportGroups

end OAI.PartitionConsistency.InternalUniformCoordinateSupportGroups
