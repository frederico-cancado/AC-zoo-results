import InternalBooleanSplitting
import InternalFiniteSets
import InternalFiniteOrdinalTypes

/-!
# Finite decision conditions for internal Boolean algebras

For any internally finite collection of Boolean elements, a single element
outside a proper ideal decides every member. The finite set, enumeration,
operation graphs and witness are all internal to the ZF model.
-/

namespace OAI.PartitionConsistency.InternalBooleanFiniteDecisions

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalWordCodes
  InternalFiniteSets InternalFiniteOrdinalTypes InternalWordFold InternalBooleanTables InternalBooleanIdeals
  InternalBooleanSplitting

variable {M : Type*} (E : M → M → Prop) (model : Models E ZF)
variable {carrier square compl meet join zero one ideal : M}
variable (table : BooleanTable E carrier square compl meet join zero one)

include model table in
/-- Every internally finite set of Boolean elements has a common positive
refinement deciding each of its elements. -/
theorem finite_set_has_deciding_refinement
    (hi : TableIdeal E carrier meet join zero one ideal)
    {w finiteSet initial : M} (omegaSpec : Realize E ![w] (omega 0))
    (finite : Realize E ![finiteSet] finiteFormula)
    (subset : ∀ b, E b finiteSet → E b carrier)
    (initialIn : E initial carrier) (initialPositive : ¬ E initial ideal) :
    ∃ result, E result carrier ∧ ¬ E result ideal ∧ StepValue E meet result initial result ∧
      ∀ b, E b finiteSet → StepValue E meet result b result ∨
        ∃ c, EdgeSpec E compl b c ∧ StepValue E meet result c result := by
  obtain ⟨w', hw', n, hn, enum, _, enumSurj⟩ := (realize_finiteFormula E finiteSet).mp finite
  have same := omega_unique E model hw' omegaSpec
  subst w'
  have enumMap := ((realize_surjection E ![enum, n, finiteSet] 0 1 2).mp enumSurj).1
  have info := (realize_mapsTo E ![enum, n, finiteSet] 0 1 2).mp enumMap
  have enumCarrier : Realize E ![enum, n, carrier] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![enum, n, carrier] 0 1 2).mpr
      ⟨info.1, fun i b hi edge => subset b (info.2 i b hi edge)⟩
  obtain ⟨code, pair⟩ := orderedPair_exists E model n enum
  have codeSpec : Realize E ![w, carrier, code] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, carrier, code] 0 1 2).mpr ⟨n, hn, enum, enumCarrier, pair⟩
  obtain ⟨_, result, len, word, _, resultIn, positive, below, _, pair', _, decisions⟩ :=
    finite_splits_decide_word E model table hi omegaSpec codeSpec initialIn initialPositive
  obtain ⟨lenEq, wordEq⟩ := orderedPair_injective E pair' pair
  rw [lenEq, wordEq] at decisions
  refine ⟨result, resultIn, positive, below, ?_⟩
  intro b hb
  obtain ⟨i, hi, edge⟩ := ((realize_surjection E ![enum, n, finiteSet] 0 1 2).mp enumSurj).2 b hb
  exact decisions i b hi edge

end OAI.PartitionConsistency.InternalBooleanFiniteDecisions
