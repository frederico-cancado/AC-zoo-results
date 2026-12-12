import InternalCompressedCharacters
import InternalFiniteCharacterStages
import InternalOwnerHartogs

/-! Finite character stages, conditional on the compressed-character bound. -/

namespace OAI.PartitionConsistency.InternalCompressedCharacterStages

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalOwnerHartogs InternalPowerSets InternalPointReachabilitySystem
open InternalFinitePowerGraph InternalFiniteCharacterStages InternalCompressedCharacters

variable {M : Type*} (E : M → M → Prop)

/-- Assuming each compressed-character set on a finite coordinate subset is
finite, construct the finite character stages associated with reachability. -/
theorem exists_finiteCompressedCharacterStages (model : Models E ZF)
    {w labels vectors basis scalarZero zero indices family coefficientMap characters transitions : M}
    (system : PointReachabilitySystem E w labels basis transitions)
    (bound : ∀ d, (∀ b, E b d → E b basis) → Realize E ![d] finiteFormula →
      ∀ result, (∀ character, E character result ↔ E character characters ∧
        CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character) →
        Realize E ![result] finiteFormula) :
    ∃ subsets characterGraph powers stages,
      (∀ d, E d subsets ↔ (∀ b, E b d → E b basis) ∧ Realize E ![d] finiteFormula) ∧
      Realize E ![characterGraph, subsets] (functionOn 0 1) ∧
      (∀ d result, EdgeSpec E characterGraph d result ↔ E d subsets ∧ ∀ character,
        E character result ↔ E character characters ∧
          CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character) ∧
      Realize E ![powers, system.pointInputs] (functionOn 0 1) ∧
      (∀ pair p, EdgeSpec E powers pair p ↔ E pair system.pointInputs ∧ ∃ reached,
        EdgeSpec E system.pointReach pair reached ∧ PowerSetSpec E reached p) ∧
      Realize E ![stages, system.pointInputs] (functionOn 0 1) ∧
      (∀ pair stage, EdgeSpec E stages pair stage ↔ E pair system.pointInputs ∧ ∃ p,
        EdgeSpec E powers pair p ∧ ∀ character, E character stage ↔
          ∃ d values, E d p ∧ EdgeSpec E characterGraph d values ∧ E character values) ∧
      ∀ pair stage, EdgeSpec E stages pair stage → Realize E ![stage] finiteFormula := by
  obtain ⟨subsets, subsetSpec⟩ := exists_finiteSubsetSet E model basis
  obtain ⟨characterGraph, characterOn, characterEdges⟩ :=
    exists_compressedCharacterGraph E model vectors basis scalarZero zero indices family coefficientMap characters subsets
  obtain ⟨powers, powerOn, powerEdges, powerFinite, powerMembers⟩ := exists_reachableSubsetFamilies E model system
  have familySub (pair p d : M) (edge : EdgeSpec E powers pair p) (hd : E d p) : E d subsets := by
    have properties := powerMembers pair p d edge hd
    exact (subsetSpec d).mpr ⟨properties.2, properties.1⟩
  have charFinite (d values : M) (edge : EdgeSpec E characterGraph d values) : Realize E ![values] finiteFormula := by
    obtain ⟨hd, spec⟩ := (characterEdges d values).mp edge
    exact bound d ((subsetSpec d).mp hd).1 ((subsetSpec d).mp hd).2 values spec
  obtain ⟨stages, stageOn, stageEdges, stageFinite⟩ :=
    exists_finiteCharacterStages E model powerOn powerFinite familySub characterOn charFinite
  exact ⟨subsets, characterGraph, powers, stages, subsetSpec, characterOn, characterEdges, powerOn, powerEdges,
    stageOn, stageEdges, stageFinite⟩

#print axioms exists_finiteCompressedCharacterStages

end OAI.PartitionConsistency.InternalCompressedCharacterStages
