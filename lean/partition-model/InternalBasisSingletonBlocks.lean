import InternalSeededGreedyBasis
import InternalFixedFieldBasisEquivalence
import InternalFunctionVectorSpaceSpecs
import InternalCoordinateFamily
import InternalCoordinateIndependence
import InternalFiniteSingletonMap
import InternalOwnerHartogs

/-! The source's disjoint-block lemma, using the proved Choice equivalence. -/

namespace OAI.PartitionConsistency.InternalBasisSingletonBlocks

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis InternalFields InternalFixedFieldBasis InternalFullChoiceGraphs
open InternalFixedFieldChoiceComplete InternalLeastCodes InternalFunctionVectorSpace
open InternalFunctionVectorSpaceSpecs InternalCoordinateFamily InternalCoordinateIndependence
open InternalIndependentSubsets InternalSeededGreedyBasis InternalOwnerHartogs InternalFiniteSingletonMap
open InternalFiniteSets

variable {M : Type*} (E : M → M → Prop)

/-- Under the fixed-field basis hypothesis, for any internal index set there
is a full function-product vector space with a basis and an internal family
of pairwise disjoint nonempty finite subsets of that basis indexed by the
set. The proof first derives Choice, then extends the coordinate units to a
basis; it therefore proves the source lemma by a different route. -/
theorem basis_with_disjoint_singleton_blocks (model : Models E ZF)
    {domain scalars scalarSquare scalarAdd scalarMul scalarZero one : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one) :
    ∃ vectors square add zero product action alphabet evalProduct eval w basis blocks,
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
      Realize E ![w] (omega 0) ∧
      CombinationSetup E scalars vectors add action alphabet evalProduct eval ∧
      BasisSpec E w scalars vectors basis scalarZero zero alphabet eval ∧
      Realize E ![blocks, domain] (functionOn 0 1) ∧
      (∀ i block, E i domain → EdgeSpec E blocks i block →
        Realize E ![block] finiteFormula ∧ (∃ x, E x block) ∧ ∀ x, E x block → E x basis) ∧
      ∀ i j left right x, E i domain → E j domain → EdgeSpec E blocks i left →
        EdgeSpec E blocks j right → E x left → E x right → i = j := by
  have choice := AC_of_fixedFieldBases E model field bases
  obtain ⟨vectors, square, add, zero, product, action, space, full, zeroValues, addSpec, actionSpec⟩ :=
    exists_productVectorSpaceWithZeroSpec E model (domain := domain) field.scalarLaws
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨alphabet, evalProduct, eval, setup⟩ := exists_combinationSetup E model
    space.productCart space.actionMap addCart space.additiveGroup.2.2.1
  obtain ⟨w, wInductive, wLeast⟩ := exists_omega E model
  have omegaSpec : Realize E ![w] (omega 0) := (realize_omega E ![w] 0).mpr ⟨wInductive, wLeast⟩
  obtain ⟨units, unitInj, unitSpec⟩ := exists_coordinateUnitFamily E model
    field.scalarLaws.addGroup.1 field.scalarLaws.oneIn field.distinct.symm full
  have unitMap := ((realize_injection E ![units, domain, vectors] 0 1 2).mp unitInj).1
  have unitInfo := (realize_mapsTo E ![units, domain, vectors] 0 1 2).mp unitMap
  obtain ⟨seed, seedSpec⟩ := exists_image E model unitInfo.1 (fun _ h => h)
  have seedSub (x : M) (hx : E x seed) : E x vectors := by
    obtain ⟨i, hi, edge⟩ := (seedSpec x).mp hx
    exact unitInfo.2 i x hi edge
  have seedIndependent : Independent E w scalars vectors seed scalarZero zero alphabet eval := by
    refine ⟨seedSub, ?_⟩
    intro code coefficients combination fold
    exact coordinate_units_independent E model omegaSpec field (fun f hf => (full f).mp hf)
      space.productCart space.actionMap addSpec actionSpec setup space.additiveGroup.1 zeroValues unitInj
      (fun i unit edge => (unitSpec i unit).mp edge |>.2.2) seedSpec combination fold
  have ordered := all_sets_wellorderable_of_AC E model choice vectors
  obtain ⟨bound, forward, boundOrd, injective, surjective⟩ :=
    exists_ordinalBijection_of_wellorderable E model ordered
  obtain ⟨enumeration, _, enumSurj, _⟩ := exists_inverse_bijection E model injective surjective
  obtain ⟨basis, basisSpec, seedSubBasis⟩ :=
    basis_extending_seed_of_ordinal_surjection E model omegaSpec field space setup seedIndependent boundOrd enumSurj
  obtain ⟨finiteSets, finiteSpec⟩ := exists_finiteSubsetSet E model basis
  obtain ⟨singletons, singletonMap, singletonEdges⟩ := exists_finiteSingletonMap E model finiteSpec
  have unitsToBasis : Realize E ![units, domain, basis] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![units, domain, basis] 0 1 2).mpr
      ⟨unitInfo.1, fun i unit hi edge => seedSubBasis unit ((seedSpec unit).mpr ⟨i, hi, edge⟩)⟩
  obtain ⟨blocks, blockMap, blockEdges⟩ := exists_composition E model unitsToBasis singletonMap
  have blockInfo := (realize_mapsTo E ![blocks, domain, finiteSets] 0 1 2).mp blockMap
  have blockMeaning (i block : M) (edge : EdgeSpec E blocks i block) :
      E i domain ∧ ∃ unit, EdgeSpec E units i unit ∧ ∀ x, E x block ↔ x = unit := by
    obtain ⟨hi, unit, unitEdge, singleEdge⟩ := (blockEdges i block).mp edge
    exact ⟨hi, unit, unitEdge, ((singletonEdges unit block).mp singleEdge).2⟩
  refine ⟨vectors, square, add, zero, product, action, alphabet, evalProduct, eval, w, basis, blocks,
    space, full, omegaSpec, setup, basisSpec, blockInfo.1, ?_, ?_⟩
  · intro i block hi edge
    have blockIn := blockInfo.2 i block hi edge
    obtain ⟨_, unit, unitEdge, singleton⟩ := blockMeaning i block edge
    refine ⟨((finiteSpec block).mp blockIn).2, ⟨unit, (singleton unit).mpr rfl⟩, ?_⟩
    intro x hx
    have unitBasis := ((realize_mapsTo E ![units, domain, basis] 0 1 2).mp unitsToBasis).2 i unit hi unitEdge
    exact (singleton x).mp hx ▸ unitBasis
  · intro i j left right x hi hj leftEdge rightEdge xLeft xRight
    obtain ⟨_, first, firstEdge, firstSingleton⟩ := blockMeaning i left leftEdge
    obtain ⟨_, second, secondEdge, secondSingleton⟩ := blockMeaning j right rightEdge
    have same : first = second := ((firstSingleton x).mp xLeft).symm.trans ((secondSingleton x).mp xRight)
    subst second
    exact ((realize_injection E ![units, domain, vectors] 0 1 2).mp unitInj).2 i j first hi hj firstEdge secondEdge

end OAI.PartitionConsistency.InternalBasisSingletonBlocks
