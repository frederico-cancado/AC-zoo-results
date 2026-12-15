import InternalCoordinateTrackerFold

/-! Tracking a finite injectively indexed product of single-coordinate values. -/

namespace OAI.PartitionConsistency.InternalGroupCoordinateTracker

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalOmegaBounds InternalOrdinalBounds InternalOrdinalOrder
open InternalWordFold InternalGroupTable InternalPrefixTracker

variable {M : Type*} (E : M → M → Prop)

/-- If each letter contributes only its uniquely indexed coordinate value,
its fold is that value at the selected coordinate, or the identity if absent. -/
theorem tracker_computes_groupCoordinateFold (model : Models E ZF)
    {w n k domain carrier square op zero tags coefficients word code target targetCoefficient : M}
    (hOmega : Realize E ![w] (omega 0)) (hn : E n w) (succK : SuccessorSpec E k n)
    (group : GroupTable E carrier square op zero)
    (wordMap : Realize E ![word, n, carrier] (mapsTo 0 1 2))
    (codePair : OrderedPairSpec E code n word)
    (tagInj : Realize E ![tags, n, domain] (injection 0 1 2))
    (coefMap : Realize E ![coefficients, n, carrier] (mapsTo 0 1 2))
    (wordTerms : ∀ i, E i n → ∃ coefficient coordinate letter,
      EdgeSpec E coefficients i coefficient ∧ EdgeSpec E tags i coordinate ∧ EdgeSpec E word i letter ∧
      ((coordinate = target ∧ letter = coefficient) ∨ (coordinate ≠ target ∧ letter = zero)))
    (targetCase : (∃ i, E i n ∧ EdgeSpec E tags i target ∧ EdgeSpec E coefficients i targetCoefficient) ∨
      (¬ HasTag E tags target n ∧ targetCoefficient = zero)) :
    WordFold E w carrier op carrier zero code targetCoefficient := by
  classical
  obtain ⟨tracker, trackerMap, trackerSpec⟩ := exists_prefixTracker E model hOmega hn succK tagInj coefMap
    group.1
  have wordSpec := (realize_mapsTo E ![word, n, carrier] 0 1 2).mp wordMap
  have coef := (realize_mapsTo E ![coefficients, n, carrier] 0 1 2).mp coefMap
  have tm := (realize_mapsTo E ![tracker, k, carrier] 0 1 2).mp trackerMap
  have ordN := ordinal_of_mem E model (omega_is_ordinal E model hOmega) hn
  have nextInK (i next : M) (hi : E i n) (succ : SuccessorSpec E next i) : E next k := by
    have ordI := ordinal_of_mem E model ordN hi
    have ordNext := ordinal_successor E model ordI succ
    have sub (x : M) (hx : E x next) : E x n := by
      rcases (succ x).mp hx with h | eq
      · exact ordinal_transitive E ordN hi h
      · exact eq.symm ▸ hi
    rcases ordinal_eq_or_mem_of_subset E model ordNext ordN sub with eq | lt
    · exact (succK next).mpr (.inr eq)
    · exact (succK next).mpr (.inl lt)
  have run : RunOn E op carrier zero n word k tracker := by
    refine ⟨succK, trackerMap, ?_, ?_⟩
    · intro empty emptySpec
      have emptyIn : E empty k := by
        obtain ⟨z, zw, hz⟩ := ((realize_omega E ![w] 0).mp hOmega).1.1
        have eq : empty = z := model_extensionality E model
          (fun x => ⟨fun h => (emptySpec x h).elim, fun h => (hz x h).elim⟩)
        have emptyW : E empty w := eq.symm ▸ zw
        have emptyOrd := ordinal_of_mem E model (omega_is_ordinal E model hOmega) emptyW
        have sub : ∀ x, E x empty → E x n := fun x hx => (emptySpec x hx).elim
        rcases ordinal_eq_or_mem_of_subset E model emptyOrd ordN sub with same | before
        · exact (succK empty).mpr (.inr same)
        · exact (succK empty).mpr (.inl before)
      have noTag : ¬ HasTag E tags target empty := by
        rintro ⟨i, hi, _⟩
        exact emptySpec i hi
      exact (trackerSpec empty zero).mpr ⟨emptyIn, .inr ⟨noTag, rfl⟩⟩
    · intro i next old letter new hi succ oldEdge letterEdge newEdge
      have nextIn := nextInK i next hi succ
      have iIn : E i k := (succK i).mpr (.inl hi)
      obtain ⟨coefficient, coordinate, termLetter, coefEdge, tagEdge, termEdge, letterValue⟩ := wordTerms i hi
      obtain ⟨_, _, wordUnique⟩ := ((realize_functionOn E ![word, n] 0 1).mp wordSpec.1).2 i hi
      have letterEq := (wordUnique termLetter termEdge).trans (wordUnique letter letterEdge).symm
      subst termLetter
      have coefIn := coef.2 i coefficient hi coefEdge
      have letterIn := wordSpec.2 i letter hi letterEdge
      have oldIn := tm.2 i old iIn oldEdge
      have newIn := tm.2 next new nextIn newEdge
      by_cases eq : coordinate = target
      · subst coordinate
        have letterEq : letter = coefficient := by
          rcases letterValue with hit | miss
          · exact hit.2
          · exact (miss.1 rfl).elim
        subst letter
        have changes := tracker_hit E model hOmega hn succK tagInj trackerSpec hi nextIn succ tagEdge coefEdge
        obtain ⟨_, _, oldUnique⟩ := ((realize_functionOn E ![tracker, k] 0 1).mp tm.1).2 i iIn
        obtain ⟨_, _, newUnique⟩ := ((realize_functionOn E ![tracker, k] 0 1).mp tm.1).2 next nextIn
        have oldEq := (oldUnique old oldEdge).trans (oldUnique zero changes.1).symm
        have newEq := (newUnique new newEdge).trans (newUnique coefficient changes.2).symm
        subst old
        subst new
        exact (group.2.2.2.2.1 coefficient coefIn).1
      · have letterEq : letter = zero := by
          rcases letterValue with hit | miss
          · exact (eq hit.1).elim
          · exact miss.2
        subst letter
        have prefixSub : ∀ j, E j i → E j n := fun j hj => ordinal_transitive E ordN hi hj
        have same := tracker_miss E tagInj coefMap trackerSpec prefixSub hi succ tagEdge eq oldEdge newEdge
        subst new
        exact (group.2.2.2.2.1 old oldIn).2
  have finalEdge : EdgeSpec E tracker n targetCoefficient :=
    (trackerSpec n targetCoefficient).mpr ⟨(succK n).mpr (.inr rfl), targetCase⟩
  exact ⟨n, word, tracker, ⟨n, word, k, hn, codePair, wordMap, run⟩, codePair, finalEdge⟩

end OAI.PartitionConsistency.InternalGroupCoordinateTracker
