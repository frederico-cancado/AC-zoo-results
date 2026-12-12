import InternalConstructedBlockSplitting
import InternalBlockAllocation

/-! Compose allocation of finite blocks with their basis-induced splitting. -/

namespace OAI.PartitionConsistency.InternalAllocatedBlockSplitting

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalOrdinalBounds InternalOrdinalOrder InternalOrdinalChoice InternalFiniteRanges InternalHartogs
open InternalRejectionFixedPoint InternalWinningOffers InternalOwnerGraph InternalOfferedPoints
open InternalOwnerHoldings InternalTerminalProposal InternalBlockAllocation
open InternalWordFold InternalFunctionSpaces InternalFields InternalFunctionVectorSpace InternalWeightedBlockAdditivity
open InternalConstructedBlockSplitting InternalFixedFieldBasis

variable {M : Type*} (E : M → M → Prop)

/-- Supplied proposal lists and priorities yield disjoint finite blocks,
whose finite-support spaces split under the fixed-field basis hypothesis. -/
theorem allocation_has_constructed_splitting {n : ℕ} (model : Models E ZF)
    (earlier block : Formula (n + 2)) (better : Formula (n + 3)) (v : Fin n → M)
    (s theta projection carrier characters finiteSets w target scalars scalarSquare add mul zero one : M)
    (hw : Realize E ![w] (omega 0))
    (finiteSpec : ∀ a, E a finiteSets ↔ (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (product : Realize E ![target, finiteSets, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (projectionMap : Realize E ![projection, s, characters] (mapsTo 0 1 2))
    (lists : ∀ a, E a characters → ∃ proposals blocks,
      CharacterProposals E earlier block v s theta projection carrier a proposals blocks)
    (priorities : ∀ r c, E c carrier →
      (∃ x, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) c) x) (offersPoint earlier block)) →
      ∃ eligible priority, PriorityAt E earlier block better v s r projection c eligible priority)
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (bases : BasesForField E scalars scalarSquare add mul zero one) :
    ∃ allocation big bigSquare bigAdd bigZero bigProduct bigAction small smallSquare smallAdd smallZero smallProduct smallAction expand retract,
      Realize E ![allocation, characters] (functionOn 0 1) ∧
      (∀ a set, E a characters → EdgeSpec E allocation a set →
        Realize E ![set] finiteFormula ∧ (∃ c, E c set) ∧ ∀ c, E c set → E c carrier) ∧
      (∀ a b as bs c, E a characters → E b characters →
        EdgeSpec E allocation a as → EdgeSpec E allocation b bs → E c as → E c bs → a = b) ∧
      VectorSpaceTable E scalars add mul zero one big bigSquare bigAdd bigZero bigProduct bigAction ∧
      VectorSpaceTable E scalars add mul zero one small smallSquare smallAdd smallZero smallProduct smallAction ∧
      (∀ f, E f big ↔ Realize E ![f, carrier, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E carrier zero f support) ∧
      (∀ f, E f small ↔ Realize E ![f, characters, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E characters zero f support) ∧
      LinearBetween E scalars small big smallAdd bigAdd smallAction bigAction expand ∧
      LinearBetween E scalars big small bigAdd smallAdd bigAction smallAction retract ∧
      ∀ source expanded result, E source small → EdgeSpec E expand source expanded →
        EdgeSpec E retract expanded result → result = source := by
  obtain ⟨allocation, graph, properties, disjoint⟩ :=
    exists_allocatedBlocks E model earlier block better v s theta projection carrier characters finiteSets w target
      hw finiteSpec product hartogs projectionMap lists priorities
  obtain ⟨big, bigSquare, bigAdd, bigZero, bigProduct, bigAction, small, smallSquare, smallAdd, smallZero, smallProduct, smallAction,
    expand, retract, bigLaws, smallLaws, bigSpace, smallSpace, expandLinear, retractLinear, composite⟩ :=
    exists_constructedBlockSplitting E model hw field bases graph
      (fun i b hi hb => (properties i b hi hb).1)
      (fun i b hi hb => (properties i b hi hb).2.1)
      (fun i b c hi hb hc => (properties i b hi hb).2.2 c hc) disjoint
  exact ⟨allocation, big, bigSquare, bigAdd, bigZero, bigProduct, bigAction, small, smallSquare, smallAdd, smallZero, smallProduct,
    smallAction, expand, retract, graph, properties, disjoint, bigLaws, smallLaws, bigSpace, smallSpace, expandLinear, retractLinear, composite⟩

#print axioms allocation_has_constructed_splitting

end OAI.PartitionConsistency.InternalAllocatedBlockSplitting
