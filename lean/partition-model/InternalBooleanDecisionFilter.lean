import InternalBooleanFiniteDecisions
import InternalFiniteUnions
import InternalPowersetDuality

/-!
# Internal filter of Boolean finite-decision conditions
-/

namespace OAI.PartitionConsistency.InternalBooleanDecisionFilter

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalSetOperations
  InternalWordFold InternalBooleanTables InternalBooleanIdeals InternalBooleanFiniteDecisions
  InternalFiniteSets InternalFiniteUnions InternalPowersetDuality

variable {M : Type*} (E : M → M → Prop)

def Decides (meet compl state b : M) : Prop :=
  StepValue E meet state b state ∨ ∃ c, EdgeSpec E compl b c ∧ StepValue E meet state c state

def Good (carrier meet compl ideal finiteSet state : M) : Prop :=
  E state carrier ∧ ¬ E state ideal ∧ ∀ b, E b finiteSet → Decides E meet compl state b

def goodFormula {n : ℕ} (carrier meet compl ideal finiteSet state : Fin n) : Formula n :=
  rename ![carrier, meet, compl, ideal, finiteSet, state]
    (((Formula.mem 5 0).conj (Formula.mem 5 3).neg).conj
      (.all ((Formula.mem 6 4).imp ((stepValue 1 5 6 5).disj
        (.ex ((edge 2 6 7).conj (stepValue 1 5 7 5)))))) : Formula 6)

theorem realize_goodFormula {n : ℕ} (v : Fin n → M) (carrier meet compl ideal finiteSet state : Fin n) :
    Realize E v (goodFormula carrier meet compl ideal finiteSet state) ↔
      Good E (v carrier) (v meet) (v compl) (v ideal) (v finiteSet) (v state) := by
  simp [goodFormula, Good, Decides, Realize, realize_stepValue, realize_edge,
    Fin.snoc, Fin.castLT, Fin.castPred, Function.comp_def, and_assoc]

def filterMember : Formula 5 :=
  .ex (((rename ![5] finiteFormula).conj (subset 5 0)).conj
    (.all ((goodFormula 0 1 2 3 5 6).imp (Formula.mem 6 4))))

theorem realize_filterMember (carrier meet compl ideal candidate : M) :
    Realize E ![carrier, meet, compl, ideal, candidate] filterMember ↔
      ∃ finiteSet, Realize E ![finiteSet] finiteFormula ∧
        (∀ b, E b finiteSet → E b carrier) ∧
        ∀ state, Good E carrier meet compl ideal finiteSet state → E state candidate := by
  have env (x : M) : (fun _ : Fin 1 => x) = ![x] := by
    funext i
    fin_cases i
    rfl
  simp [filterMember, Realize, realize_rename, realize_subset, realize_goodFormula,
    Fin.snoc, Fin.castLT, Fin.castPred, Function.comp_def, and_assoc, env]

/-- Separation forms the family of sets containing a finite-decision condition. -/
theorem exists_decisionFamily (model : Models E ZF) (carrier meet compl ideal : M) :
    ∃ family, ∀ candidate, E candidate family ↔
      (∀ x, E x candidate → E x carrier) ∧
      ∃ finiteSet, Realize E ![finiteSet] finiteFormula ∧
        (∀ b, E b finiteSet → E b carrier) ∧
        ∀ state, Good E carrier meet compl ideal finiteSet state → E state candidate := by
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model carrier
  obtain ⟨family, spec⟩ := (realize_separation E filterMember).mp
    (model _ (IsZFAxiom.separation filterMember)) ![carrier, meet, compl, ideal] power
  refine ⟨family, fun candidate => ?_⟩
  rw [spec candidate, powerSpec candidate]
  change ((∀ x, E x candidate → E x carrier) ∧
    Realize E (Fin.snoc ![carrier, meet, compl, ideal] candidate) filterMember) ↔ _
  simpa [Fin.snoc, Fin.castLT] using (and_congr_right fun _ =>
    realize_filterMember E carrier meet compl ideal candidate)

/-- Finite-decision conditions generate a proper filter in every ZF model. -/
theorem decisionFamily_is_filter (model : Models E ZF)
    {carrier square compl meet join zero one ideal family : M}
    (table : BooleanTable E carrier square compl meet join zero one)
    (hi : TableIdeal E carrier meet join zero one ideal)
    (familySpec : ∀ candidate, E candidate family ↔
      (∀ x, E x candidate → E x carrier) ∧
      ∃ finiteSet, Realize E ![finiteSet] finiteFormula ∧
        (∀ b, E b finiteSet → E b carrier) ∧
        ∀ state, Good E carrier meet compl ideal finiteSet state → E state candidate) :
    ProperFilter E carrier family := by
  obtain ⟨w, wInd, wLeast⟩ := exists_omega E model
  have omegaSpec : Realize E ![w] (omega 0) := (realize_omega E ![w] 0).mpr ⟨wInd, wLeast⟩
  refine ⟨fun A hA => ((familySpec A).mp hA).1, ?_, ?_, ?_, ?_⟩
  · obtain ⟨empty, raw⟩ := model emptySet IsZFAxiom.emptySet
    have emptySpec : ∀ x, ¬ E x empty := (realize_empty E _ 0).mp raw
    apply (familySpec carrier).mpr
    refine ⟨fun _ h => h, empty, empty_is_finite E model emptySpec, ?_, ?_⟩
    · intro b hb
      exact (emptySpec b hb).elim
    · intro state good
      exact good.1
  · intro empty emptySpec hEmpty
    obtain ⟨_, finiteSet, finite, sub, contained⟩ := (familySpec empty).mp hEmpty
    obtain ⟨x, hx, positive, _, decisions⟩ := finite_set_has_deciding_refinement E model table hi
      omegaSpec finite sub table.oneIn hi.2.2.1
    exact emptySpec x (contained x ⟨hx, positive, decisions⟩)
  · intro A B hA hAB hB
    obtain ⟨_, finiteSet, finite, sub, contained⟩ := (familySpec A).mp hA
    apply (familySpec B).mpr
    exact ⟨hB, finiteSet, finite, sub, fun state good => hAB state (contained state good)⟩
  · intro A B hA hB
    obtain ⟨subA, fA, finA, finSubA, containsA⟩ := (familySpec A).mp hA
    obtain ⟨subB, fB, finB, finSubB, containsB⟩ := (familySpec B).mp hB
    obtain ⟨u, union⟩ := exists_binaryUnion E model fA fB
    obtain ⟨inter, interSpec⟩ := exists_intersection E model A B
    refine ⟨inter, interSpec, (familySpec inter).mpr ⟨?_, u, finite_union E model finA finB union, ?_, ?_⟩⟩
    · intro x hx
      exact subA x ((interSpec x).mp hx).1
    · intro b hb
      exact ((union b).mp hb).elim (finSubA b) (finSubB b)
    · intro state good
      have goodA : Good E carrier meet compl ideal fA state :=
        ⟨good.1, good.2.1, fun b hb => good.2.2 b ((union b).mpr (.inl hb))⟩
      have goodB : Good E carrier meet compl ideal fB state :=
        ⟨good.1, good.2.1, fun b hb => good.2.2 b ((union b).mpr (.inr hb))⟩
      exact (interSpec state).mpr ⟨containsA state goodA, containsB state goodB⟩

end OAI.PartitionConsistency.InternalBooleanDecisionFilter
