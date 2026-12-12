import InternalFiniteIndependentSpan
import InternalBasisSpanSupport
import InternalVectorSupports

/-! Independent vectors with a fixed finite basis-coordinate support form a finite set. -/

namespace OAI.PartitionConsistency.InternalFiniteSupportGroups

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalIndependentSubsets InternalLinearSpan InternalFiniteIndependentSpan InternalBasisSpanSupport
open InternalVectorSupports InternalFiniteSets InternalFiniteCoefficientRealization

variable {M : Type*} (E : M → M → Prop)

private def fiberMember : Formula 3 := edge 0 2 1

private theorem realize_fiberMember (f d x : M) :
    Realize E (Fin.snoc ![f, d] x) fiberMember ↔ EdgeSpec E f x d := by
  simp only [fiberMember, realize_edge]
  rfl

private def fiberAt : Formula 4 :=
  .all ((Formula.mem 4 3).iff ((Formula.mem 4 1).conj (edge 0 4 2)))

private theorem realize_fiberAt (f x d group : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, x] d) group) fiberAt ↔
      ∀ v, E v group ↔ E v x ∧ EdgeSpec E f v d := by
  simp only [fiberAt, Realize, realize_edge]
  exact forall_congr' fun _ => iff_def.symm

/-- For each finite subset of a basis, the vectors of an independent family
with precisely that coefficient support form an internally finite set. -/
theorem exists_finite_exactSupport_group (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap d generating : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (dFinite : Realize E ![d] finiteFormula) (dSub : ∀ b, E b d → E b basis)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval) :
    ∃ group, Realize E ![group] finiteFormula ∧ ∀ v, E v group ↔ E v generating ∧
      ∃ g, EdgeSpec E coefficientMap v g ∧ SupportSpec E basis scalarZero g d := by
  have coeffOn := ((realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap).1
  obtain ⟨supports, _, supportEdges⟩ := exists_vectorSupportGraph E model coeffOn
  obtain ⟨group, groupSpec⟩ := (realize_separation E fiberMember).mp
    (model _ (IsZFAxiom.separation fiberMember)) ![supports, d] generating
  have groupMeaning (v : M) : E v group ↔ E v generating ∧
      ∃ g, EdgeSpec E coefficientMap v g ∧ SupportSpec E basis scalarZero g d := by
    rw [groupSpec v]
    rw [realize_fiberMember E supports d v, supportEdges v d]
    constructor
    · rintro ⟨hv, _, g, edge, support⟩
      exact ⟨hv, g, edge, support⟩
    · rintro ⟨hv, g, edge, support⟩
      exact ⟨hv, independent.1 v hv, g, edge, support⟩
  refine ⟨group, ?_, groupMeaning⟩
  apply independent_in_finite_basisSpan_finite E model omegaSpec field space setup basisSpec finiteSpec
    coeffMap coeffSpec dFinite dSub (independent_subset E independent (fun v hv => (groupMeaning v).mp hv |>.1))
  intro v hv
  obtain ⟨_, g, edge, support⟩ := (groupMeaning v).mp hv
  have gIn := ((realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap).2
    v g (independent.1 v ((groupMeaning v).mp hv).1) edge
  have graphMap := ((finiteSpec g).mp gIn).1
  exact basisSupported_spanned E model omegaSpec field space setup basisSpec.1
    ((coeffSpec v g).mp edge).2 graphMap dFinite support (fun _ hb => hb)

/-- The exact-support assignment on an independent family is an internal
function with internally finite fibers. No choices of enumerations or bases
of the individual fibers are made. -/
theorem exists_finiteFiber_supportMap (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap generating : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval) :
    ∃ supports, Realize E ![supports, generating] (functionOn 0 1) ∧
      (∀ v d, EdgeSpec E supports v d ↔ E v generating ∧
        ∃ g, EdgeSpec E coefficientMap v g ∧ SupportSpec E basis scalarZero g d) ∧
      (∀ v d, EdgeSpec E supports v d → Realize E ![d] finiteFormula ∧
        ∀ b, E b d → E b basis) ∧
      ∀ d, ∃ group, Realize E ![group] finiteFormula ∧
        ∀ v, E v group ↔ E v generating ∧ EdgeSpec E supports v d := by
  classical
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  obtain ⟨allSupports, allOn, allEdges⟩ := exists_vectorSupportGraph E model coeffInfo.1
  obtain ⟨supports, supportsOn, restricted⟩ := exists_graphRestriction E model allOn independent.1
  have supportEdges (v d : M) : EdgeSpec E supports v d ↔ E v generating ∧
      ∃ g, EdgeSpec E coefficientMap v g ∧ SupportSpec E basis scalarZero g d := by
    rw [restricted v d, allEdges v d]
    constructor
    · rintro ⟨hv, _, g, edge, support⟩
      exact ⟨hv, g, edge, support⟩
    · rintro ⟨hv, g, edge, support⟩
      exact ⟨hv, independent.1 v hv, g, edge, support⟩
  have supportFinite (v d : M) (edge : EdgeSpec E supports v d) :
      Realize E ![d] finiteFormula ∧ ∀ b, E b d → E b basis := by
    obtain ⟨vIn, g, coeffEdge, support⟩ := (supportEdges v d).mp edge
    have gIn := coeffInfo.2 v g (independent.1 v vIn) coeffEdge
    obtain ⟨_, finiteSupport, finite, finiteSupportSpec⟩ := (finiteSpec g).mp gIn
    have same : d = finiteSupport := model_extensionality E model fun x =>
      (support x).trans (finiteSupportSpec x).symm
    exact ⟨same.symm ▸ finite, fun b hb => ((support b).mp hb).1⟩
  refine ⟨supports, supportsOn, supportEdges, supportFinite, ?_⟩
  intro d
  obtain ⟨group, spec⟩ := (realize_separation E fiberMember).mp
    (model _ (IsZFAxiom.separation fiberMember)) ![supports, d] generating
  have meaning (v : M) : E v group ↔ E v generating ∧ EdgeSpec E supports v d :=
    (spec v).trans (and_congr_right fun _ => realize_fiberMember E supports d v)
  refine ⟨group, ?_, meaning⟩
  by_cases nonempty : ∃ v, E v group
  · obtain ⟨v, hv⟩ := nonempty
    obtain ⟨dFinite, dSub⟩ := supportFinite v d ((meaning v).mp hv).2
    obtain ⟨other, otherFinite, otherSpec⟩ := exists_finite_exactSupport_group E model
      omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec dFinite dSub independent
    have groupEq : group = other := model_extensionality E model fun x => by
      rw [meaning x, supportEdges x d, otherSpec x]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1, h.2⟩⟩
    exact groupEq.symm ▸ otherFinite
  · apply empty_is_finite E model
    intro v hv
    exact nonempty ⟨v, hv⟩

/-- A basis itself supplies the coefficient and finite-fiber support maps
for any independent family in the same vector space. -/
theorem exists_basisSupportMap_with_finiteFibers (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval generating : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval) :
    ∃ coefficientMap supports,
      Realize E ![coefficientMap, vectors] (functionOn 0 1) ∧
      (∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g) ∧
      Realize E ![supports, generating] (functionOn 0 1) ∧
      (∀ v d, EdgeSpec E supports v d ↔ E v generating ∧
        ∃ g, EdgeSpec E coefficientMap v g ∧ SupportSpec E basis scalarZero g d) ∧
      (∀ v d, EdgeSpec E supports v d → Realize E ![d] finiteFormula ∧
        ∀ b, E b d → E b basis) ∧
      ∀ d, ∃ group, Realize E ![group] finiteFormula ∧
        ∀ v, E v group ↔ E v generating ∧ EdgeSpec E supports v d := by
  obtain ⟨finiteSpace, coefficientMap, finiteSpec, inj, _, coeffSpec⟩ :=
    exists_basisCoefficientBijection E model omegaSpec field space setup basisSpec
  have coeffMap := (realize_injection E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp inj |>.1
  obtain ⟨supports, supportsOn, supportEdges, finiteValues, finiteFibers⟩ :=
    exists_finiteFiber_supportMap E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec independent
  exact ⟨coefficientMap, supports, ((realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap).1,
    coeffSpec, supportsOn, supportEdges, finiteValues, finiteFibers⟩

/-- Replacement collects the finite support fibers into a single internal
family indexed by exactly the supports that occur. -/
theorem exists_uniform_basisSupportGroups (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval generating : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval) :
    ∃ coefficientMap supports supportRange groups,
      Realize E ![coefficientMap, vectors] (functionOn 0 1) ∧
      (∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g) ∧
      Realize E ![supports, generating] (functionOn 0 1) ∧
      (∀ v d, EdgeSpec E supports v d ↔ E v generating ∧
        ∃ g, EdgeSpec E coefficientMap v g ∧ SupportSpec E basis scalarZero g d) ∧
      (∀ d, E d supportRange ↔ ∃ v, E v generating ∧ EdgeSpec E supports v d) ∧
      (∀ d, E d supportRange → Realize E ![d] finiteFormula ∧ ∀ b, E b d → E b basis) ∧
      Realize E ![groups, supportRange] (functionOn 0 1) ∧
      (∀ d group, EdgeSpec E groups d group ↔ E d supportRange ∧
        ∀ v, E v group ↔ E v generating ∧ EdgeSpec E supports v d) ∧
      ∀ d group, EdgeSpec E groups d group → Realize E ![group] finiteFormula := by
  obtain ⟨coefficientMap, supports, coeffOn, coeffSpec, supportsOn, supportEdges, finiteValues, finiteFibers⟩ :=
    exists_basisSupportMap_with_finiteFibers E model omegaSpec field space setup basisSpec independent
  obtain ⟨supportRange, rangeSpec⟩ := exists_image E model supportsOn (fun _ h => h)
  have total (d : M) (_ : E d supportRange) :
      ∃! group, Realize E (Fin.snoc (Fin.snoc ![supports, generating] d) group) fiberAt := by
    obtain ⟨group, _, groupSpec⟩ := finiteFibers d
    refine ⟨group, (realize_fiberAt E supports generating d group).mpr groupSpec, ?_⟩
    intro other otherSpec
    exact model_extensionality E model fun v =>
      ((realize_fiberAt E supports generating d other).mp otherSpec v).trans (groupSpec v).symm
  obtain ⟨groups, groupsOn, edges⟩ :=
    exists_functionGraph E model fiberAt ![supports, generating] supportRange total
  have groupEdges (d group : M) : EdgeSpec E groups d group ↔ E d supportRange ∧
      ∀ v, E v group ↔ E v generating ∧ EdgeSpec E supports v d :=
    (realize_edge E ![groups, d, group] 0 1 2).symm.trans
      ((edges d group).trans (and_congr_right fun _ => realize_fiberAt E supports generating d group))
  refine ⟨coefficientMap, supports, supportRange, groups, coeffOn, coeffSpec, supportsOn,
    supportEdges, rangeSpec, ?_, groupsOn, groupEdges, ?_⟩
  · intro d hd
    obtain ⟨v, _, edge⟩ := (rangeSpec d).mp hd
    exact finiteValues v d edge
  · intro d group edge
    obtain ⟨other, finite, spec⟩ := finiteFibers d
    have same : group = other := model_extensionality E model fun v =>
      (((groupEdges d group).mp edge).2 v).trans (spec v).symm
    exact same.symm ▸ finite

#print axioms exists_finite_exactSupport_group
#print axioms exists_finiteFiber_supportMap
#print axioms exists_basisSupportMap_with_finiteFibers
#print axioms exists_uniform_basisSupportGroups

end OAI.PartitionConsistency.InternalFiniteSupportGroups
