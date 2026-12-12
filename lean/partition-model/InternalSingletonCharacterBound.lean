import InternalSingletonSpan
import InternalFieldCancellation
import InternalCompressedWitnessUnique
import InternalProjectionLinearity

/-! Compressed bit characters on one coordinate. -/

namespace OAI.PartitionConsistency.InternalSingletonCharacterBound

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteRanges InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionVectorSpace InternalFunctionSpaces
open InternalLinearBasis InternalBasisCoordinates InternalBasisCoordinateScaling InternalProjectionLinearity
open InternalCompressedNonempty InternalCompressedCharacters InternalCompressedWitnessUnique InternalSingletonSpan InternalFieldCancellation

variable {M : Type*} (E : M → M → Prop)

/-- A singleton-compressed witness has bit one exactly when the operator's
diagonal coefficient at that basis element is nonzero. -/
theorem singletonWitness_bit_iff_diagonal_nonzero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap d character vector graph generator
      i op opGenerator opGeneratorGraph diagonal : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (coeffOn : Realize E ![coefficientMap, vectors] (functionOn 0 1))
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (coefficientMaps : ∀ vector graph, EdgeSpec E coefficientMap vector graph → Realize E ![graph, basis, scalars] (mapsTo 0 1 2))
    (singleton : ∀ b, E b d ↔ b = generator) (generatorIn : E generator basis)
    (witness : CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph)
    (iIn : E i indices) (opEdge : EdgeSpec E family i op)
    (opLinear : LinearMapSpec E scalars vectors add action op)
    (opGeneratorEdge : EdgeSpec E op generator opGenerator)
    (opGeneratorGraphEdge : EdgeSpec E coefficientMap opGenerator opGeneratorGraph)
    (diagonalEdge : EdgeSpec E opGeneratorGraph generator diagonal) : E i character ↔ diagonal ≠ scalarZero := by
  classical
  obtain ⟨b, coefficient, bIn, bd, coefficientEdge, coefficientNe⟩ :=
    compressedWitness_has_nonzero_coordinate E model omegaSpec field space setup basisSpec coeffSpec witness
  have sameB := (singleton b).mp bd
  subst b
  have vectorIn := witness.1
  have graphEdge := witness.2.2.1
  have graphMap := coefficientMaps vector graph graphEdge
  have graphInfo := (realize_mapsTo E ![graph, basis, scalars] 0 1 2).mp graphMap
  have coefficientIn := graphInfo.2 generator coefficient generatorIn coefficientEdge
  have outside (b a : M) (hb : E b basis) (edge : EdgeSpec E graph b a) (ne : b ≠ generator) : a = scalarZero := by
    by_contra nonzero
    exact ne ((singleton b).mp (witness.2.2.2.1 b a hb edge nonzero))
  have scaleVector := singletonSupported_eq_scalar_multiple E model omegaSpec field space setup basisSpec
    ((coeffSpec vector graph).mp graphEdge).2 graphMap generatorIn coefficientEdge outside
  have genVectorIn := basisSpec.1 generator generatorIn
  have opInfo := (realize_mapsTo E ![op, vectors, vectors] 0 1 2).mp opLinear.1
  have opGeneratorIn := opInfo.2 generator opGenerator genVectorIn opGeneratorEdge
  obtain ⟨output, outputEdge, _⟩ := ((realize_functionOn E ![op, vectors] 0 1).mp opInfo.1).2 vector vectorIn
  have outputIn := opInfo.2 vector output vectorIn outputEdge
  obtain ⟨actionPair, pairSpec⟩ := orderedPair_exists E model coefficient opGenerator
  have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart actionPair).mpr
    ⟨coefficient, opGenerator, coefficientIn, opGeneratorIn, pairSpec⟩
  have actionInfo := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  obtain ⟨scaledOutput, scaledEdge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionInfo.1).2 actionPair pairIn
  have scaleOutput : StepValue E action coefficient opGenerator scaledOutput := ⟨actionPair, pairSpec, scaledEdge⟩
  have outputEq := opLinear.2.2 coefficient generator vector opGenerator output scaledOutput coefficientIn genVectorIn
    scaleVector opGeneratorEdge outputEdge scaleOutput
  have scaleOutput' : StepValue E action coefficient opGenerator output := outputEq.symm ▸ scaleOutput
  obtain ⟨outputGraph, outputGraphEdge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffOn).2 output outputIn
  have outputMap := (realize_mapsTo E ![outputGraph, basis, scalars] 0 1 2).mp (coefficientMaps output outputGraph outputGraphEdge)
  obtain ⟨result, resultEdge, _⟩ := ((realize_functionOn E ![outputGraph, basis] 0 1).mp outputMap.1).2 generator generatorIn
  have resultIn := outputMap.2 generator result generatorIn resultEdge
  have diagonalMap := (realize_mapsTo E ![opGeneratorGraph, basis, scalars] 0 1 2).mp
    (coefficientMaps opGenerator opGeneratorGraph opGeneratorGraphEdge)
  have diagonalIn := diagonalMap.2 generator diagonal generatorIn diagonalEdge
  have multiply := basisCoefficientGraph_scale E model omegaSpec field space setup basisSpec coefficientIn generatorIn
    ((coeffSpec opGenerator opGeneratorGraph).mp opGeneratorGraphEdge).2
    ((coeffSpec output outputGraph).mp outputGraphEdge).2 scaleOutput' diagonalEdge resultEdge
  have genD := (singleton generator).mpr rfl
  have bits := witness.2.2.2.2 i op output outputGraph generator coefficient result iIn opEdge outputEdge
    outputGraphEdge genD coefficientEdge resultEdge
  constructor
  · intro bit diagonalZero
    subst diagonal
    have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
      (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
        ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap coefficientIn field.scalarLaws.addGroup.1
    have resultZero := (unique result ⟨resultIn, multiply⟩).trans
      (unique scalarZero ⟨field.scalarLaws.addGroup.1, field.scalarLaws.zeroAbsorbs coefficient coefficientIn⟩).symm
    exact coefficientNe ((bits.1 bit).symm.trans resultZero)
  · intro diagonalNe
    by_contra notBit
    have resultZero := bits.2 notBit
    have productZero : StepValue E scalarMul coefficient diagonal scalarZero := resultZero ▸ multiply
    exact diagonalNe (nonzero_mul_eq_zero E model field coefficientIn diagonalIn coefficientNe productZero)

/-- At most one bit character can be realized by compression to a single
basis coordinate. -/
theorem singleton_compressedCharacters_unique (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap d generator charA charB : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (coeffOn : Realize E ![coefficientMap, vectors] (functionOn 0 1))
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (coefficientMaps : ∀ vector graph, EdgeSpec E coefficientMap vector graph → Realize E ![graph, basis, scalars] (mapsTo 0 1 2))
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (familyLinear : ∀ i op, EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (singleton : ∀ b, E b d ↔ b = generator) (generatorIn : E generator basis)
    (subA : ∀ i, E i charA → E i indices) (subB : ∀ i, E i charB → E i indices)
    (charAValid : CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d charA)
    (charBValid : CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d charB) : charA = charB := by
  obtain ⟨vectorA, graphA, witnessA⟩ := (compressedCharacter_iff_witness E).mp charAValid
  obtain ⟨vectorB, graphB, witnessB⟩ := (compressedCharacter_iff_witness E).mp charBValid
  have genIn := basisSpec.1 generator generatorIn
  have compare (i : M) (hi : E i indices) : E i charA ↔ E i charB := by
    obtain ⟨op, opEdge, _⟩ := ((realize_functionOn E ![family, indices] 0 1).mp familyOn).2 i hi
    have linear := familyLinear i op opEdge
    have opInfo := (realize_mapsTo E ![op, vectors, vectors] 0 1 2).mp linear.1
    obtain ⟨opGenerator, genEdge, _⟩ := ((realize_functionOn E ![op, vectors] 0 1).mp opInfo.1).2 generator genIn
    have opGeneratorIn := opInfo.2 generator opGenerator genIn genEdge
    obtain ⟨outGraph, outGraphEdge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffOn).2 opGenerator opGeneratorIn
    have outInfo := (realize_mapsTo E ![outGraph, basis, scalars] 0 1 2).mp (coefficientMaps opGenerator outGraph outGraphEdge)
    obtain ⟨diagonal, diagonalEdge, _⟩ := ((realize_functionOn E ![outGraph, basis] 0 1).mp outInfo.1).2 generator generatorIn
    have bitA := singletonWitness_bit_iff_diagonal_nonzero E model omegaSpec field space setup basisSpec coeffOn coeffSpec
      coefficientMaps singleton generatorIn witnessA hi opEdge linear genEdge outGraphEdge diagonalEdge
    have bitB := singletonWitness_bit_iff_diagonal_nonzero E model omegaSpec field space setup basisSpec coeffOn coeffSpec
      coefficientMaps singleton generatorIn witnessB hi opEdge linear genEdge outGraphEdge diagonalEdge
    exact bitA.trans bitB.symm
  exact model_extensionality E model fun i => ⟨fun h => (compare i (subA i h)).mp h, fun h => (compare i (subB i h)).mpr h⟩

/-- A compressed-character set on a single basis coordinate is finite. -/
theorem singleton_compressedCharacterSet_finite (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap d generator characters result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (coeffOn : Realize E ![coefficientMap, vectors] (functionOn 0 1))
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (coefficientMaps : ∀ vector graph, EdgeSpec E coefficientMap vector graph → Realize E ![graph, basis, scalars] (mapsTo 0 1 2))
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (familyLinear : ∀ i op, EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (singleton : ∀ b, E b d ↔ b = generator) (generatorIn : E generator basis)
    (charactersSub : ∀ character, E character characters → ∀ i, E i character → E i indices)
    (resultSpec : ∀ character, E character result ↔ E character characters ∧
      CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character) :
    Realize E ![result] finiteFormula := by
  classical
  by_cases nonempty : ∃ character, E character result
  · obtain ⟨character, characterIn⟩ := nonempty
    have characterData := (resultSpec character).mp characterIn
    obtain ⟨empty, emptyRaw⟩ := model emptySet IsZFAxiom.emptySet
    have emptySpec := (realize_empty E _ 0).mp emptyRaw
    obtain ⟨single, singleSpec⟩ := InternalFiniteSets.exists_adjoin E model empty character
    have singleFinite := adjoin_is_finite E model (empty_is_finite E model emptySpec) (emptySpec character) singleSpec
    apply finite_of_subset E model singleFinite
    intro other otherIn
    have otherData := (resultSpec other).mp otherIn
    have same := singleton_compressedCharacters_unique E model omegaSpec field space setup basisSpec coeffOn coeffSpec
      coefficientMaps familyOn familyLinear singleton generatorIn (charactersSub other otherData.1)
      (charactersSub character characterData.1) otherData.2 characterData.2
    exact (singleSpec other).mpr (.inr same)
  · exact empty_is_finite E model (fun character h => nonempty ⟨character, h⟩)

theorem atMostOne_compressedCharacterSet_finite (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap d characters result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (coeffOn : Realize E ![coefficientMap, vectors] (functionOn 0 1))
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (coefficientMaps : ∀ vector graph, EdgeSpec E coefficientMap vector graph → Realize E ![graph, basis, scalars] (mapsTo 0 1 2))
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (familyLinear : ∀ i op, EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (dSub : ∀ b, E b d → E b basis)
    (atMostOne : ∀ a b, E a d → E b d → a = b)
    (charactersSub : ∀ character, E character characters → ∀ i, E i character → E i indices)
    (resultSpec : ∀ character, E character result ↔ E character characters ∧
      CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character) :
    Realize E ![result] finiteFormula := by
  classical
  by_cases nonempty : ∃ generator, E generator d
  · obtain ⟨generator, generatorInD⟩ := nonempty
    have singleton (b : M) : E b d ↔ b = generator :=
      ⟨fun hb => atMostOne b generator hb generatorInD, fun eq => eq.symm ▸ generatorInD⟩
    exact singleton_compressedCharacterSet_finite E model omegaSpec field space setup basisSpec coeffOn coeffSpec
      coefficientMaps familyOn familyLinear singleton (dSub generator generatorInD) charactersSub resultSpec
  · have emptyD : EmptySpec E d := fun b hb => nonempty ⟨b, hb⟩
    apply empty_is_finite E model
    intro character h
    have compressed := ((resultSpec character).mp h).2
    exact empty_has_no_compressedCharacter E model omegaSpec field space setup basisSpec coeffSpec emptyD compressed


#print axioms atMostOne_compressedCharacterSet_finite
#print axioms singleton_compressedCharacterSet_finite
#print axioms singleton_compressedCharacters_unique
#print axioms singletonWitness_bit_iff_diagonal_nonzero

end OAI.PartitionConsistency.InternalSingletonCharacterBound
