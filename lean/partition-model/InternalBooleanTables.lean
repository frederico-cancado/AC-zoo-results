import InternalBooleanIdeals
import InternalAlgebraFormulas

/-!
# Boolean algebras in internal operation tables

A bounded distributive lattice with complementation, presented by set-valued
operation graphs, and a construction of such a table on every internal powerset.
-/

namespace OAI.PartitionConsistency.InternalBooleanTables

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
  InternalSetOperations InternalPowersetDuality InternalPowersetOperations
  InternalBooleanIdeals InternalAlgebraFormulas InternalDiscreteCoverEquivalence InternalWordFold

variable {M : Type*} (E : M → M → Prop)

/-- The usual bounded distributive lattice and complement laws for total
internal operation tables. Degenerate Boolean algebras are permitted. -/
structure BooleanTable (carrier square compl meet join zero one : M) : Prop where
  cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2)
  complMap : Realize E ![compl, carrier, carrier] (mapsTo 0 1 2)
  meetMap : Realize E ![meet, square, carrier] (mapsTo 0 1 2)
  joinMap : Realize E ![join, square, carrier] (mapsTo 0 1 2)
  zeroIn : E zero carrier
  oneIn : E one carrier
  meetComm : ∀ a b l r, E a carrier → E b carrier →
    StepValue E meet a b l → StepValue E meet b a r → l = r
  joinComm : ∀ a b l r, E a carrier → E b carrier →
    StepValue E join a b l → StepValue E join b a r → l = r
  meetAssoc : ∀ a b c ab bc l r, E a carrier → E b carrier → E c carrier →
    StepValue E meet a b ab → StepValue E meet b c bc →
    StepValue E meet ab c l → StepValue E meet a bc r → l = r
  joinAssoc : ∀ a b c ab bc l r, E a carrier → E b carrier → E c carrier →
    StepValue E join a b ab → StepValue E join b c bc →
    StepValue E join ab c l → StepValue E join a bc r → l = r
  meetAbsorb : ∀ a b ab, E a carrier → E b carrier →
    StepValue E join a b ab → StepValue E meet a ab a
  joinAbsorb : ∀ a b ab, E a carrier → E b carrier →
    StepValue E meet a b ab → StepValue E join a ab a
  distrib : ∀ a b c bc ab ac l r, E a carrier → E b carrier → E c carrier →
    StepValue E join b c bc → StepValue E meet a b ab → StepValue E meet a c ac →
    StepValue E meet a bc l → StepValue E join ab ac r → l = r
  meetOne : ∀ a, E a carrier → StepValue E meet one a a
  joinZero : ∀ a, E a carrier → StepValue E join zero a a
  complement : ∀ a b, E a carrier → EdgeSpec E compl a b →
    StepValue E meet a b zero ∧ StepValue E join a b one

/-- Every powerset has internal operation tables satisfying the Boolean laws. -/
theorem exists_powersetBooleanTable (model : Models E ZF) (space : M) :
    ∃ power square compl meet join zero,
      (∀ A, E A power ↔ ∀ x, E x A → E x space) ∧
      (∀ x, ¬ E x zero) ∧ BooleanTable E power square compl meet join zero space ∧
      (∀ A B C, E A power → E B power →
        (StepValue E meet A B C ↔ SetOperation E false A B C)) ∧
      ∀ A B C, E A power → E B power →
        (StepValue E join A B C ↔ SetOperation E true A B C) := by
  classical
  obtain ⟨power, square, compl, meet, join, hp, hc, hcm, hmm, hjm, hcs, hms, hjs⟩ :=
    exists_powersetOperations E model space
  obtain ⟨zero, raw⟩ := model emptySet IsZFAxiom.emptySet
  have hz : ∀ x, ¬ E x zero := (realize_empty E _ 0).mp raw
  have iz : E zero power := (hp zero).mpr fun x h => (hz x h).elim
  have io : E space power := (hp space).mpr fun _ h => h
  have inResult (isJoin : Bool) {a b c : M} (ha : E a power) (hb : E b power)
      (h : SetOperation E isJoin a b c) : E c power := by
    apply (hp c).mpr
    intro x hx
    have hmem := (h x).mp hx
    cases isJoin with
    | false => exact (hp a).mp ha x hmem.1
    | true => exact hmem.elim ((hp a).mp ha x) ((hp b).mp hb x)
  refine ⟨power, square, compl, meet, join, zero, hp, hz, ?_, hms, hjs⟩
  refine ⟨hc, hcm, hmm, hjm, iz, io, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b l r ha hb hl hr
    have hl' := (hms a b l ha hb).mp hl
    have hr' := (hms b a r hb ha).mp hr
    apply model_extensionality E model
    intro x
    rw [hl' x, hr' x]
    exact and_comm
  · intro a b l r ha hb hl hr
    have hl' := (hjs a b l ha hb).mp hl
    have hr' := (hjs b a r hb ha).mp hr
    apply model_extensionality E model
    intro x
    rw [hl' x, hr' x]
    exact or_comm
  · intro a b c ab bc l r ha hb hc' hab hbc hl hr
    have hab' := (hms a b ab ha hb).mp hab
    have hbc' := (hms b c bc hb hc').mp hbc
    have hl' := (hms ab c l (inResult false ha hb hab') hc').mp hl
    have hr' := (hms a bc r ha (inResult false hb hc' hbc')).mp hr
    apply model_extensionality E model
    intro x
    rw [hl' x, hr' x, hab' x, hbc' x]
    exact and_assoc
  · intro a b c ab bc l r ha hb hc' hab hbc hl hr
    have hab' := (hjs a b ab ha hb).mp hab
    have hbc' := (hjs b c bc hb hc').mp hbc
    have hl' := (hjs ab c l (inResult true ha hb hab') hc').mp hl
    have hr' := (hjs a bc r ha (inResult true hb hc' hbc')).mp hr
    apply model_extensionality E model
    intro x
    rw [hl' x, hr' x, hab' x, hbc' x]
    exact or_assoc
  · intro a b ab ha hb hab
    have hab' := (hjs a b ab ha hb).mp hab
    apply (hms a ab a ha (inResult true ha hb hab')).mpr
    intro x
    rw [hab' x]
    simp
    tauto
  · intro a b ab ha hb hab
    have hab' := (hms a b ab ha hb).mp hab
    apply (hjs a ab a ha (inResult false ha hb hab')).mpr
    intro x
    rw [hab' x]
    simp
    tauto
  · intro a b c bc ab ac l r ha hb hc' hbc hab hac hl hr
    have hbc' := (hjs b c bc hb hc').mp hbc
    have hab' := (hms a b ab ha hb).mp hab
    have hac' := (hms a c ac ha hc').mp hac
    have hl' := (hms a bc l ha (inResult true hb hc' hbc')).mp hl
    have hr' := (hjs ab ac r (inResult false ha hb hab') (inResult false ha hc' hac')).mp hr
    exact intersection_distributes_over_union E model hbc' hl' hab' hac' hr'
  · intro a ha
    apply (hms space a a io ha).mpr
    intro x
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun hx => ⟨(hp a).mp ha x hx, hx⟩, And.right⟩
  · intro a ha
    apply (hjs zero a a iz ha).mpr
    intro x
    simp [hz x]
  · intro a b ha edge
    have comp := (hcs a b ha).mp edge
    have hb : E b power := (hp b).mpr fun x hx => ((comp x).mp hx).1
    constructor
    · apply (hms a b zero ha hb).mpr
      intro x
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [comp x]
      exact ⟨fun h => (hz x h).elim, fun h => (h.2.2 h.1).elim⟩
    · apply (hjs a b space ha hb).mpr
      intro x
      simp only [↓reduceIte]
      rw [comp x]
      constructor
      · intro hx
        by_cases h : E x a
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩
      · rintro (h | h)
        · exact (hp a).mp ha x h
        · exact h.1

/-- Prime-ideal extension for every internal Boolean operation table. -/
def BooleanPrimeIdealExtension : Prop :=
  ∀ carrier square compl meet join zero one ideal,
    BooleanTable E carrier square compl meet join zero one →
    TableIdeal E carrier meet join zero one ideal →
    ∃ prime, TablePrimeIdeal E carrier meet join zero one prime ∧
      ∀ A, E A ideal → E A prime

/-- Global Boolean prime-ideal extension implies its powerset instance in
every ZF model. All algebras and ideals here are internal to that model. -/
theorem powersetBPI_of_booleanPrimeIdealExtension (model : Models E ZF)
    (bpi : BooleanPrimeIdealExtension E) : PowersetBPI E := by
  intro space ideal hi
  obtain ⟨power, square, compl, meet, join, zero, hp, hz, table, hm, hj⟩ :=
    exists_powersetBooleanTable E model space
  have hi' := (tableIdeal_iff_powersetIdeal E model hp hz hm hj).mpr hi
  obtain ⟨prime, hprime, extension⟩ := bpi power square compl meet join zero space ideal table hi'
  exact ⟨prime, (tablePrimeIdeal_iff_powersetPrimeIdeal E model hp hz hm hj).mp hprime, extension⟩

/-- Global Boolean prime-ideal extension yields ultrafilter extension in
every ZF model. This is a semantic implication for explicitly encoded tables. -/
theorem ultrafilterExtension_of_booleanPrimeIdealExtension (model : Models E ZF)
    (bpi : BooleanPrimeIdealExtension E) : UltrafilterExtension E :=
  ultrafilterExtension_of_powersetBPI E model
    (powersetBPI_of_booleanPrimeIdealExtension E model bpi)

end OAI.PartitionConsistency.InternalBooleanTables
