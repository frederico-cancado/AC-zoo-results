import InternalFreeUniversalProperty
import InternalTwoField
import InternalBlockIndicators

/-!
# An internally free group on one generator

Every ZF model contains a free group on a singleton and its distinguished
nonidentity generator. This is a group-theoretic presentation of an integer
coordinate target; identifying its internal elements with a separately
constructed integer arithmetic has not been formalized here.
-/

namespace OAI.PartitionConsistency.InternalFreeRankOne

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalGroupTable InternalEvaluationHomomorphism InternalFreeUniversalProperty InternalBlockIndicators

variable {M : Type*} (E : M → M → Prop)

/-- Every ZF model contains a free group on a singleton, and its distinguished
generator is not its identity. -/
theorem exists_freeRankOneGroup (model : Models E ZF) :
    ∃ singleton generator carrier square op unit genMap weight,
      (∀ x, E x singleton ↔ x = generator) ∧
      GroupTable E carrier square op unit ∧
      Realize E ![genMap, singleton, carrier] (injection 0 1 2) ∧
      (∀ target targetSquare targetOp targetOne assignment,
        Realize E ![target, targetSquare, targetOp, targetOne] (groupTable 0 1 2 3) →
        Realize E ![assignment, singleton, target] (mapsTo 0 1 2) →
        ∃! hom, GroupHomomorphism E carrier target op targetOp unit targetOne hom ∧
          ExtendsGeneratorMap E genMap assignment hom) ∧
      EdgeSpec E genMap generator weight ∧ E weight carrier ∧ weight ≠ unit := by
  obtain ⟨generator, raw⟩ := model emptySet IsZFAxiom.emptySet
  obtain ⟨singleton, pair⟩ := unorderedPair_exists E model generator generator
  have single (x : M) : E x singleton ↔ x = generator := by simpa using pair x
  have generatorIn := (single generator).mpr rfl
  obtain ⟨carrier, square, op, unit, genMap, group, inject, universal⟩ :=
    exists_freeGroup_in_model E model singleton
  have groupSpec := (realize_groupTable E _ 0 1 2 3).mp group
  have genMaps := ((realize_injection E ![genMap, singleton, carrier] 0 1 2).mp inject).1
  have genInfo := (realize_mapsTo E ![genMap, singleton, carrier] 0 1 2).mp genMaps
  obtain ⟨weight, genEdge, _⟩ := ((realize_functionOn E ![genMap, singleton] 0 1).mp genInfo.1).2
    generator generatorIn
  have weightIn := genInfo.2 generator weight generatorIn genEdge
  obtain ⟨scalars, scalarSquare, add, mul, zero, one, field, _⟩ := InternalTwoField.exists_twoField E model
  obtain ⟨assignment, assignmentMaps, indicator⟩ := exists_indicator E model
    field.scalarLaws.addGroup.1 field.scalarLaws.oneIn (domain := singleton) (selected := singleton)
  have targetGroup := (realize_groupTable E ![scalars, scalarSquare, add, zero] 0 1 2 3).mpr
    field.scalarLaws.addGroup
  obtain ⟨hom, ⟨homSpec, extension⟩, _⟩ := universal scalars scalarSquare add zero assignment
    targetGroup assignmentMaps
  have assigned := (indicator.2 generator one).mpr ⟨generatorIn, .inl ⟨generatorIn, rfl⟩⟩
  have weightEdge := extension generator weight one genEdge assigned
  have homOn := ((realize_mapsTo E ![hom, carrier, scalars] 0 1 2).mp homSpec.1).1
  have distinct : weight ≠ unit := by
    intro eq
    have mappedUnit : EdgeSpec E hom unit one := eq ▸ weightEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![hom, carrier] 0 1).mp homOn).2 unit groupSpec.1
    exact field.distinct ((unique zero homSpec.2.1).trans (unique one mappedUnit).symm)
  exact ⟨singleton, generator, carrier, square, op, unit, genMap, weight, single, groupSpec,
    inject, universal, genEdge, weightIn, distinct⟩

end OAI.PartitionConsistency.InternalFreeRankOne
