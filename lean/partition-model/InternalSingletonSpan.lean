import InternalFiniteCoefficientRealization
import InternalBasisCoordinateScaling
import InternalGeneratorCombination

/-! Vectors with one possible basis coordinate lie on that basis line. -/

namespace OAI.PartitionConsistency.InternalSingletonSpan

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionVectorSpace InternalLinearBasis
open InternalBasisCoordinates InternalBasisCoordinateScaling InternalGeneratorCombination
open InternalCoefficientGraphInjective InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

/-- A vector whose coefficient graph vanishes away from one basis vector is
its coefficient at that vector times that basis vector. -/
theorem singletonSupported_eq_scalar_multiple (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval vector graph generator coefficient : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (graphSpec : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (graphMap : Realize E ![graph, basis, scalars] (mapsTo 0 1 2))
    (generatorIn : E generator basis) (coefficientEdge : EdgeSpec E graph generator coefficient)
    (outside : ∀ b a, E b basis → EdgeSpec E graph b a → b ≠ generator → a = scalarZero) :
    StepValue E action coefficient generator vector := by
  classical
  have graphInfo := (realize_mapsTo E ![graph, basis, scalars] 0 1 2).mp graphMap
  have coefficientIn := graphInfo.2 generator coefficient generatorIn coefficientEdge
  have generatorVectorIn := basisSpec.1 generator generatorIn
  obtain ⟨generatorGraph, generatorSpec, generatorMap, generatorValues, _, _, _⟩ :=
    generator_has_oneHotCoefficients E model omegaSpec field space setup basisSpec.1 generatorIn
  obtain ⟨actionPair, actionPairSpec⟩ := orderedPair_exists E model coefficient generator
  have actionPairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart actionPair).mpr
    ⟨coefficient, generator, coefficientIn, generatorVectorIn, actionPairSpec⟩
  have actionInfo := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  obtain ⟨scaled, scaledEdge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionInfo.1).2 actionPair actionPairIn
  have scaledIn := actionInfo.2 actionPair scaled actionPairIn scaledEdge
  have scale : StepValue E action coefficient generator scaled := ⟨actionPair, actionPairSpec, scaledEdge⟩
  obtain ⟨scaledGraph, ⟨scaledSpec, scaledMap, _⟩, _⟩ :=
    existsUnique_vectorCoefficientGraph E model omegaSpec field space setup basisSpec scaledIn
  have generatorInfo := (realize_mapsTo E ![generatorGraph, basis, scalars] 0 1 2).mp generatorMap
  have scaledInfo := (realize_mapsTo E ![scaledGraph, basis, scalars] 0 1 2).mp scaledMap
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have valuesEqual (b u v : M) (hb : E b basis) (eu : EdgeSpec E graph b u) (ev : EdgeSpec E scaledGraph b v) : u = v := by
    obtain ⟨g, eg, _⟩ := ((realize_functionOn E ![generatorGraph, basis] 0 1).mp generatorInfo.1).2 b hb
    have gIn := generatorInfo.2 b g hb eg
    have vIn := scaledInfo.2 b v hb ev
    have scaledValue := basisCoefficientGraph_scale E model omegaSpec field space setup basisSpec coefficientIn hb
      generatorSpec scaledSpec scale eg ev
    by_cases same : b = generator
    · subst b
      have gOne : g = one := by
        rcases ((generatorValues generator g).mp eg).2 with ⟨_, eq⟩ | ⟨ne, _⟩
        · exact eq
        · exact (ne rfl).elim
      subst g
      have vCoefficient : v = coefficient := field.mulComm coefficient one v coefficient coefficientIn field.scalarLaws.oneIn
        scaledValue (field.scalarLaws.mulUnit coefficient coefficientIn)
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![graph, basis] 0 1).mp graphInfo.1).2 generator generatorIn
      have uCoefficient := (unique u eu).trans (unique coefficient coefficientEdge).symm
      exact uCoefficient.trans vCoefficient.symm
    · have uZero := outside b u hb eu same
      have gZero : g = scalarZero := by
        rcases ((generatorValues b g).mp eg).2 with ⟨eq, _⟩ | ⟨_, eq⟩
        · exact (same eq).elim
        · exact eq
      subst g
      obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap coefficientIn field.scalarLaws.addGroup.1
      have vZero := (unique v ⟨vIn, scaledValue⟩).trans
        (unique scalarZero ⟨field.scalarLaws.addGroup.1, field.scalarLaws.zeroAbsorbs coefficient coefficientIn⟩).symm
      exact uZero.trans vZero.symm
  have sameGraph : graph = scaledGraph := graph_eq_of_edges E model graphInfo.1 scaledInfo.1 (by
    intro b value
    constructor
    · intro edge
      have hb := edge_mem_domain E graphInfo.1 edge
      obtain ⟨other, otherEdge, _⟩ := ((realize_functionOn E ![scaledGraph, basis] 0 1).mp scaledInfo.1).2 b hb
      have same := valuesEqual b value other hb edge otherEdge
      exact same.symm ▸ otherEdge
    · intro edge
      have hb := edge_mem_domain E scaledInfo.1 edge
      obtain ⟨other, otherEdge, _⟩ := ((realize_functionOn E ![graph, basis] 0 1).mp graphInfo.1).2 b hb
      have same := valuesEqual b other value hb otherEdge edge
      exact same ▸ otherEdge)
  have sameVector := vectorCoefficientGraph_same_implies_equal E model omegaSpec field space setup basisSpec.1
    graphSpec (sameGraph.symm ▸ scaledSpec)
  exact sameVector.symm ▸ scale

#print axioms singletonSupported_eq_scalar_multiple

end OAI.PartitionConsistency.InternalSingletonSpan
