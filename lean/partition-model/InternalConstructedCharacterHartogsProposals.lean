import InternalUniformCharacterHartogsProductProposals
import InternalBasisReachability
import InternalUniformStagePriorityComplete
import InternalFiniteWordFamilyOrder
import InternalFiniteWordsWellorderable
import InternalFiniteCoefficientRealization
import InternalLeastDependentSubset

/-! Construct the auxiliary graphs for the uniform character-Hartogs proposal system. -/

namespace OAI.PartitionConsistency.InternalConstructedCharacterHartogsProposals

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionSpaces InternalBasisCoordinates InternalWellOrderCodes InternalOrdinalRecursion
open InternalFunctionVectorSpace InternalLinearBasis InternalProjectionLinearity InternalSortedFiniteSubsets
open InternalPointwiseLaws InternalScalarActionLaws InternalHartogs InternalPointReachabilitySystem
open InternalUniformCharacterHartogsProductProposals InternalUniformCharacterSlices InternalProposalRecursion
open InternalFiniteCoefficientRealization InternalBasisReachability InternalUniformStagePriorityComplete
open InternalFiniteWordFamilyOrder InternalFiniteWordsWellorderable InternalEmbeddingOrdinals InternalCardinalMinima
open InternalFiniteSubsetSizeOrder InternalLeastDependentSubset InternalPowerSets InternalWordOperations
open InternalOwnerHartogs InternalCoordinateFamily InternalFixedFieldBasis InternalFiniteOrdinalTypes
open InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

/-- From a product with basis and coordinate-unit tables, ZF constructs the
auxiliary graphs and uniformly gives each character a character-Hartogs-length list of eligible,
finite nonempty, pairwise disjoint blocks. -/
theorem exists_constructedUniformCharacterHartogsProposals (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta domain units coordinateSubsets indices family characters
      characterFinite hartogsTarget bound : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (ordinalBound : Realize E ![bound] (ordinal 0))
    (characterHartogs : Realize E ![characters, bound] (hartogsFor 0 1))
    (ordinalIndices : Realize E ![indices] (ordinal 0))
    (charactersSub : ∀ c, E c characters → ∀ i, E i c → E i indices)
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (characterFiniteSpec : ∀ a, E a characterFinite ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hartogsProduct : Realize E ![hartogsTarget, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![hartogsTarget, theta] (hartogsFor 0 1))
    (coordinateProduct : Realize E ![domain, characters, theta] (cartesian 0 1 2))
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors scalarAdd add)
    (actionSpec : ActionSpec E domain scalars vectors scalarMul action)
    (zeroGraph : Realize E ![zero, domain] (functionOn 0 1))
    (zeroValues : ∀ x y, EdgeSpec E zero x y ↔ E x domain ∧ y = scalarZero)
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit ↔ E coordinate domain ∧
      Realize E ![unit, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = scalarZero)))
    (coordinateSubsetValues : ∀ index selected, EdgeSpec E coordinateSubsets index selected ↔ E index indices ∧
      ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
        ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character)
    (familyValues : ∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
      ∃ selected, EdgeSpec E coordinateSubsets index selected ∧
        Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
        MaskSpec E domain scalarZero selected vectors projection) (defaultBlock : M) :
    ∃ eligibles priorities runs,
      Realize E ![eligibles, basis] (functionOn 0 1) ∧
      Realize E ![priorities, basis] (functionOn 0 1) ∧
      Realize E ![runs, characters] (functionOn 0 1) ∧
      (∀ point eligible priority, EdgeSpec E eligibles point eligible → EdgeSpec E priorities point priority →
        WellOrderCode E eligible priority) ∧
      ∀ character graph, E character characters → EdgeSpec E runs character graph →
        Realize E ![graph, bound] (functionOn 0 1) ∧
        ∀ i block, E i bound → EdgeSpec E graph i block →
          Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
          (∀ b, E b block → E b basis ∧ ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible) ∧
          ∀ j old b, E j i → EdgeSpec E graph j old → E b old → ¬ E b block := by
  have operatorMap (i op : M) (edge : EdgeSpec E family i op) : Realize E ![op, vectors, vectors] (mapsTo 0 1 2) :=
    ((familyValues i op).mp edge).2.choose_spec.2.1
  obtain ⟨coefficientMap, supports, pairSpace, transitions, coeffOn, supportsOn, coeffSpec, supportsSpec,
    pairCart, transitionsOn, transitionSpec, transitionFinite, ⟨system⟩⟩ :=
    exists_basisReachability E model omegaSpec field space setup basisSpec familyOn operatorMap
  obtain ⟨finiteSpace, canonical, finiteSpec, coeffInj, _, canonicalSpec⟩ :=
    exists_basisCoefficientBijection E model omegaSpec field space setup basisSpec
  have canonicalOn := ((realize_mapsTo E ![canonical, vectors, finiteSpace] 0 1 2).mp
    ((realize_injection E ![canonical, vectors, finiteSpace] 0 1 2).mp coeffInj).1).1
  have sameCoeff : canonical = coefficientMap := functionGraph_ext E model canonicalOn coeffOn fun v g =>
    (canonicalSpec v g).trans (coeffSpec v g).symm
  subst canonical
  have coeffMap := ((realize_injection E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffInj).1
  have indicesWO : Realize E ![indices] (wellorderable 0) :=
    (realize_wellorderable E ![indices] 0).mpr ⟨indices, ordinalIndices, injects_refl E model indices⟩
  obtain ⟨wordOrder, wordOrderSpec⟩ := exists_wordFamilyOrder_of_finiteWords E model omegaSpec indicesWO
    (fun _ _ alphabetWO wordsSpec => finiteWords_wellorderable E model omegaSpec alphabetWO wordsSpec) system
  obtain ⟨subsets, characterGraph, powers, stages, eligibles, priorities, subsetsSpec, characterOn, characterSpec,
    powersOn, powersSpec, stagesOn, stagesSpec, stagesFinite, eligibleOn, prioritiesOn, eligibleSpec, prioritySpec⟩ :=
    exists_uniformCompressedCharacterPriority E model omegaSpec field space setup basisSpec coeffOn coeffSpec familyOn
      familyLinear ordinalIndices charactersSub system wordOrderSpec
  obtain ⟨carrierOrder, carrierOrderSpec, _⟩ := exists_ordinalMembershipWellOrder E model ordinalTheta
  obtain ⟨finiteSets, words, sorted, lengths, sizes, priority, finiteIndexSpec, _, sortedInj, sortedSpec,
    _, lengthSpec, sizesMap, sizesSpec, order, sizeFirst⟩ :=
    exists_sizeFirstFiniteSubsetOrder E model omegaSpec carrierOrderSpec
  have sortedMap := ((realize_injection E ![sorted, finiteSets, words] 0 1 2).mp sortedInj).1
  have sizeMeaning (s n : M) : EdgeSpec E sizes s n ↔ E s finiteSets ∧ ∃ code graph,
      EdgeSpec E sorted s code ∧ OrderedPairSpec E code n graph := by
    rw [sizesSpec s n]
    constructor
    · rintro ⟨hs, code, sortedEdge, lengthEdge⟩
      obtain ⟨_, graph, pair⟩ := (lengthSpec code n).mp lengthEdge
      exact ⟨hs, code, graph, sortedEdge, pair⟩
    · rintro ⟨hs, code, graph, sortedEdge, pair⟩
      have codeIn := ((realize_mapsTo E ![sorted, finiteSets, words] 0 1 2).mp sortedMap).2 s code hs sortedEdge
      exact ⟨hs, code, sortedEdge, (lengthSpec code n).mpr ⟨codeIn, graph, pair⟩⟩
  obtain ⟨slices, runs, slicesOn, runsOn, sliceSpec, runsSpec, good⟩ :=
    exists_productUniformCharacterHartogsProposals E model (fallback := defaultBlock) omegaSpec field space setup basisSpec ordinalTheta ordinalBound characterHartogs finiteIndexSpec sortedSpec
      sizesMap sizeMeaning order sizeFirst familyLinear finiteSpec coeffMap coeffSpec supportsOn supportsSpec pairCart transitionSpec
      system subsetsSpec characterOn characterSpec powersOn powersSpec stagesOn stagesSpec eligibleOn eligibleSpec coeffInj defaultBlock
      characterFiniteSpec hartogsProduct hartogs coordinateProduct full addSpec actionSpec zeroGraph zeroValues unitInj unitValues
      coordinateSubsetValues familyValues
  refine ⟨eligibles, priorities, runs, eligibleOn, prioritiesOn, runsOn, prioritySpec, ?_⟩
  intro character graph hc edge
  obtain ⟨_, slice, sliceEdge, graphRun⟩ := (runsSpec character graph).mp edge
  exact ⟨graphRun.1, fun i block hi blockEdge => good character graph i block hc edge hi blockEdge⟩

/-- Under the encoded basis principle, construct the product and all
auxiliary graphs needed for the uniform character-Hartogs proposal family. -/
theorem bases_construct_uniformCharacterHartogsProposals (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one indices characters : M}
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (ordinalIndices : Realize E ![indices] (ordinal 0))
    (charactersSub : ∀ c, E c characters → ∀ i, E i c → E i indices) :
    ∃ w theta characterFinite hartogsTarget bound basis eligibles priorities runs,
      (∀ a, E a characterFinite ↔ (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula) ∧
      Realize E ![w] (omega 0) ∧
      Realize E ![hartogsTarget, characterFinite, w] (cartesian 0 1 2) ∧
      Realize E ![hartogsTarget, theta] (hartogsFor 0 1) ∧
      Realize E ![characters, bound] (hartogsFor 0 1) ∧
      Realize E ![eligibles, basis] (functionOn 0 1) ∧
      Realize E ![priorities, basis] (functionOn 0 1) ∧
      Realize E ![runs, characters] (functionOn 0 1) ∧
      (∀ point eligible priority, EdgeSpec E eligibles point eligible → EdgeSpec E priorities point priority →
        WellOrderCode E eligible priority) ∧
      ∀ character graph, E character characters → EdgeSpec E runs character graph →
        Realize E ![graph, bound] (functionOn 0 1) ∧
        ∀ i block, E i bound → EdgeSpec E graph i block →
          Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
          (∀ b, E b block → E b basis ∧ ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible) ∧
          ∀ j old b, E j i → EdgeSpec E graph j old → E b old → ¬ E b block := by
  obtain ⟨characterFinite, w, hartogsTarget, theta, characterFiniteSpec, omegaSpec, hartogsProduct, hartogs⟩ :=
    exists_finiteSubsetHartogsSetup E model characters
  have ordinalTheta := ((realize_hartogsFor E ![hartogsTarget, theta] 0 1).mp hartogs).1
  obtain ⟨bound, boundSpec, _⟩ := existsUnique_hartogs E model characters
  have characterHartogs := (realize_hartogsFor E ![characters, bound] 0 1).mpr boundSpec
  have ordinalBound := boundSpec.1
  obtain ⟨domain, coordinateProduct⟩ := exists_cartesian E model characters theta
  obtain ⟨vectors, square, add, zero, product, action, alphabet, evalProduct, eval, otherW, basis,
    coordinateSubsets, family, zeroVector, units, space, full, addSpec, actionSpec, otherOmega, setup,
    basisSpec, familyOn, coordinateSubsetValues, familyValues, familyLinear, zeroIn, sameZero, zeroValues, unitInj, unitValues⟩ :=
      exists_characterProductWithUnits E model (domain := domain) (indices := indices) field bases
  have sameW := omega_unique E model otherOmega omegaSpec
  subst otherW
  subst zeroVector
  have zeroGraph := ((realize_mapsTo E ![zero, domain, scalars] 0 1 2).mp ((full zero).mp zeroIn)).1
  obtain ⟨eligibles, priorities, runs, eligibleOn, prioritiesOn, runsOn, prioritySpec, good⟩ :=
    exists_constructedUniformCharacterHartogsProposals E model omegaSpec field space setup basisSpec ordinalTheta ordinalBound characterHartogs ordinalIndices charactersSub
      familyOn (fun i op _ edge => familyLinear i op edge) characterFiniteSpec hartogsProduct hartogs coordinateProduct full
      addSpec actionSpec zeroGraph zeroValues unitInj unitValues coordinateSubsetValues familyValues scalarZero
  exact ⟨w, theta, characterFinite, hartogsTarget, bound, basis, eligibles, priorities, runs, characterFiniteSpec, omegaSpec,
    hartogsProduct, hartogs, characterHartogs, eligibleOn, prioritiesOn, runsOn, prioritySpec, good⟩

#print axioms bases_construct_uniformCharacterHartogsProposals
#print axioms exists_constructedUniformCharacterHartogsProposals

end OAI.PartitionConsistency.InternalConstructedCharacterHartogsProposals
