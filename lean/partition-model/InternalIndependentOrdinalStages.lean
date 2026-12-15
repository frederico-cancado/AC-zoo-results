import InternalIndependentStageOwners
import InternalSetOperations

/-! Independence of internally ordinal-indexed increasing stages. -/

namespace OAI.PartitionConsistency.InternalIndependentOrdinalStages

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalAntichains InternalOrdinalBounds InternalOrdinalOrder InternalSetOperations
open InternalFiniteLinearOrder InternalIndependentSubsets InternalIndependentStageCapture
open InternalIndependentStageOwners

variable {M : Type*} (E : M → M → Prop)

private def reverseMembershipPair : Formula 1 :=
  .ex (.ex ((orderedPair 0 1 2).conj (Formula.mem 2 1)))

private theorem realize_reverseMembershipPair (pair : M) :
    Realize E (Fin.snoc Fin.elim0 pair) reverseMembershipPair ↔
      ∃ first second, OrderedPairSpec E pair first second ∧ E second first := by
  simp [reverseMembershipPair, Realize, realize_orderedPair, Fin.snoc, Fin.castPred, Fin.castLT]

/-- An ordinal has an internal graph for the reverse of membership, which is
a strict linear order on its elements. -/
theorem exists_reverseOrdinalOrder (model : Models E ZF) {bound : M}
    (boundOrd : Realize E ![bound] (ordinal 0)) :
    ∃ relation, LinearOn E relation bound ∧
      ∀ a b, E a bound → E b bound → (EdgeSpec E relation a b ↔ E b a) := by
  obtain ⟨square, squareCart⟩ := exists_cartesian E model bound bound
  obtain ⟨relation, spec⟩ := (realize_separation E reverseMembershipPair).mp
    (model _ (IsZFAxiom.separation reverseMembershipPair)) Fin.elim0 square
  have edgeSpec (a b : M) (ha : E a bound) (hb : E b bound) :
      EdgeSpec E relation a b ↔ E b a := by
    constructor
    · rintro ⟨pair, inRelation, ordered⟩
      obtain ⟨_, h⟩ := (spec pair).mp inRelation
      obtain ⟨a', b', ordered', membership⟩ := (realize_reverseMembershipPair E pair).mp h
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered' ordered
      exact membership
    · intro h
      obtain ⟨pair, ordered⟩ := orderedPair_exists E model a b
      have pairIn : E pair square := ((realize_cartesian E ![square, bound, bound] 0 1 2).mp
        squareCart pair).mpr ⟨a, b, ha, hb, ordered⟩
      exact ⟨pair, (spec pair).mpr ⟨pairIn,
        (realize_reverseMembershipPair E pair).mpr ⟨a, b, ordered, h⟩⟩, ordered⟩
  have linear := (realize_membershipLinear E ![bound] 0).mp boundOrd.2.1
  refine ⟨relation, ⟨?_, ?_, ?_⟩, edgeSpec⟩
  · intro a ha h
    exact linear.1 a ha ((edgeSpec a a ha ha).mp h)
  · intro a b c ha hb hc hab hbc
    exact (edgeSpec a c ha hc).mpr (linear.2.1 c b a hc hb ha
      ((edgeSpec b c hb hc).mp hbc) ((edgeSpec a b ha hb).mp hab))
  · intro a b ha hb
    rcases linear.2.2 a b ha hb with eq | before | after
    · exact .inl eq
    · exact .inr (.inr ((edgeSpec b a hb ha).mpr before))
    · exact .inr (.inl ((edgeSpec a b ha hb).mpr after))

/-- The union of a covered, increasing ordinal-indexed family of internally
independent stages is independent. The family, stage graph and covering are
all internal to the arbitrary model of ZF. -/
theorem independent_of_ordinal_stages (model : Models E ZF)
    {w scalars vectors family scalarZero vectorZero alphabet eval bound stages : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (boundOrd : Realize E ![bound] (ordinal 0))
    (familySub : ∀ x, E x family → E x vectors)
    (stageGraph : Realize E ![stages, bound] (functionOn 0 1))
    (stageIndependent : ∀ index stage, E index bound → EdgeSpec E stages index stage →
      Independent E w scalars vectors stage scalarZero vectorZero alphabet eval)
    (covered : ∀ x, E x family → ∃ index stage, E index bound ∧
      EdgeSpec E stages index stage ∧ E x stage)
    (increasing : ∀ first second firstStage secondStage,
      E first bound → E second bound → E first second →
      EdgeSpec E stages first firstStage → EdgeSpec E stages second secondStage →
      ∀ x, E x firstStage → E x secondStage) :
    Independent E w scalars vectors family scalarZero vectorZero alphabet eval := by
  obtain ⟨owners, ownerMap, ownerSpec⟩ := exists_least_stage_owner E model boundOrd covered
  obtain ⟨relation, order, reverse⟩ := exists_reverseOrdinalOrder E model boundOrd
  apply independent_of_owned_monotone_stages E model omegaSpec familySub order stageGraph ownerMap stageIndependent
  · intro x index stage _ ownerEdge stageEdge
    obtain ⟨_, _, selected, _⟩ := ownerSpec x index ownerEdge
    obtain ⟨other, otherEdge, xOther⟩ := selected
    have ownerIn := ((realize_mapsTo E ![owners, family, bound] 0 1 2).mp ownerMap).2
    have xIn := (ownerSpec x index ownerEdge).1
    have indexIn := ownerIn x index xIn ownerEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![stages, bound] 0 1).mp stageGraph).2 index indexIn
    have equal := (unique other otherEdge).trans (unique stage stageEdge).symm
    exact equal ▸ xOther
  · intro first second firstStage secondStage firstIn secondIn edge firstEdge secondEdge x hx
    exact increasing second first secondStage firstStage secondIn firstIn
      ((reverse first second firstIn secondIn).mp edge) secondEdge firstEdge x hx

end OAI.PartitionConsistency.InternalIndependentOrdinalStages
