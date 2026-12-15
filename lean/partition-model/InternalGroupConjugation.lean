import InternalGroupHomKernel
import InternalSignedLetterValues

/-! Internal conjugation graphs for normal subgroups. -/

namespace OAI.PartitionConsistency.InternalGroupConjugation

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalSignedLetterValues

variable {M : Type*} (E : M → M → Prop)

def Conjugates (carrier op unit marker g result : M) : Prop :=
  ∃ inverse intermediate, E inverse carrier ∧ StepValue E op g inverse unit ∧
    StepValue E op inverse g unit ∧ StepValue E op g marker intermediate ∧
    StepValue E op intermediate inverse result

def conjugatesFormula : Formula 6 :=
  .ex (.ex ((Formula.mem 6 0).conj ((stepValue 1 4 6 2).conj
    ((stepValue 1 6 4 2).conj ((stepValue 1 4 3 7).conj (stepValue 1 7 6 5))))))

theorem realize_conjugatesFormula (carrier op unit marker g result : M) :
    Realize E (Fin.snoc (Fin.snoc ![carrier, op, unit, marker] g) result) conjugatesFormula ↔
      Conjugates E carrier op unit marker g result := by
  simp [conjugatesFormula, Conjugates, Realize, realize_stepValue, Fin.snoc, Fin.castLT, Fin.castPred]

/-- Conjugation by every element of an internal group is given by an internal
graph. If the marker lies in a supplied normal subgroup, its entire image lies
in that subgroup. -/
theorem exists_conjugationGraph (model : Models E ZF)
    {carrier square op unit marker kernel : M}
    (group : GroupTable E carrier square op unit) (markerIn : E marker kernel)
    (kernelSub : ∀ x, E x kernel → E x carrier)
    (normal : ∀ g inv k intermediate conjugate, E g carrier → E inv carrier → E k kernel →
      StepValue E op g inv unit → StepValue E op g k intermediate →
        StepValue E op intermediate inv conjugate → E conjugate kernel) :
    ∃ graph, Realize E ![graph, carrier, kernel] (mapsTo 0 1 2) ∧
      ∀ g result, EdgeSpec E graph g result ↔ E g carrier ∧ Conjugates E carrier op unit marker g result := by
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have markerCarrier := kernelSub marker markerIn
  have resultIn {a b c : M} (ha : E a carrier) (hb : E b carrier) (step : StepValue E op a b c) :
      E c carrier := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp cart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![op, square, carrier] 0 1 2).mp group.2.2.1).2 pair c hp edge
  have uniqueStep {a b c d : M} (ha : E a carrier) (hb : E b carrier)
      (hc : StepValue E op a b c) (hd : StepValue E op a b d) : c = d := by
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart group.2.2.1 ha hb
    exact (unique c ⟨resultIn ha hb hc, hc⟩).trans (unique d ⟨resultIn ha hb hd, hd⟩).symm
  have total (g : M) (hg : E g carrier) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![carrier, op, unit, marker] g) result) conjugatesFormula := by
    obtain ⟨inverse, hi, gi, ig⟩ := group.2.2.2.2.2 g hg
    obtain ⟨intermediate, ⟨hm, gm⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 hg markerCarrier
    obtain ⟨result, ⟨_, resultStep⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 hm hi
    refine ⟨result, (realize_conjugatesFormula E carrier op unit marker g result).mpr
      ⟨inverse, intermediate, hi, gi, ig, gm, resultStep⟩, ?_⟩
    intro other h
    obtain ⟨inverse', intermediate', hi', gi', ig', gm', resultStep'⟩ :=
      (realize_conjugatesFormula E carrier op unit marker g other).mp h
    have invEq := groupInverse_unique E group hg hi' hi ig' gi
    subst inverse'
    have midEq := uniqueStep hg markerCarrier gm' gm
    subst intermediate'
    exact uniqueStep hm hi resultStep' resultStep
  obtain ⟨graph, on, edges⟩ := exists_functionGraph E model conjugatesFormula ![carrier, op, unit, marker] carrier total
  have spec (g result : M) : EdgeSpec E graph g result ↔ E g carrier ∧ Conjugates E carrier op unit marker g result :=
    (realize_edge E ![graph, g, result] 0 1 2).symm.trans
      ((edges g result).trans (and_congr_right fun _ => realize_conjugatesFormula E carrier op unit marker g result))
  refine ⟨graph, (realize_mapsTo E ![graph, carrier, kernel] 0 1 2).mpr ⟨on, ?_⟩, spec⟩
  intro g result hg edge
  obtain ⟨_, inverse, intermediate, hi, gi, _, gm, resultStep⟩ := (spec g result).mp edge
  exact normal g inverse marker intermediate result hg hi markerIn gi gm resultStep

end OAI.PartitionConsistency.InternalGroupConjugation
