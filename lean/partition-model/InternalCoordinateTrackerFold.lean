import InternalCoordinateTags

/-!
# Evaluating finite combinations of coordinate units

A prefix tracker is a scalar fold run for a finite injectively tagged list
of coordinate units. At a listed coordinate, its final value is exactly the
coefficient attached to that coordinate.
-/

namespace OAI.PartitionConsistency.InternalCoordinateTrackerFold

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalOmegaBounds InternalOrdinalBounds InternalOrdinalOrder
open InternalWordFold InternalFields InternalPrefixTracker

variable {M : Type*} (E : M → M → Prop)

/-- A prefix tracker computes the scalar fold of an internally finite list of
coordinate units, and returns the coefficient at any listed target tag. -/
theorem tracker_computes_coordinateFold (model : Models E ZF)
    {w n k domain scalars scalarSquare add mul zero one alphabet scalarEval
      units tags coefficients word code target targetIndex targetCoefficient : M}
    (hOmega : Realize E ![w] (omega 0)) (hn : E n w) (succK : SuccessorSpec E k n)
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2))
    (scalarEvalSpec : ∀ state letter result, StepValue E scalarEval state letter result ↔
      E state scalars ∧ E letter alphabet ∧ ∃ scalar vector coefficient scaled,
        OrderedPairSpec E letter scalar vector ∧ EdgeSpec E vector target coefficient ∧
        StepValue E mul scalar coefficient scaled ∧ StepValue E add state scaled result)
    (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (codePair : OrderedPairSpec E code n word)
    (tagInj : Realize E ![tags, n, domain] (injection 0 1 2))
    (coefMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2))
    (targetIn : E target domain)
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit →
      ∀ y, EdgeSpec E unit target y ↔ E target domain ∧
        ((target = coordinate ∧ y = one) ∨ (target ≠ coordinate ∧ y = zero)))
    (wordTerms : ∀ i, E i n → ∃ coefficient coordinate unit letter,
      EdgeSpec E coefficients i coefficient ∧ EdgeSpec E tags i coordinate ∧
      EdgeSpec E units coordinate unit ∧ EdgeSpec E word i letter ∧
      OrderedPairSpec E letter coefficient unit)
    (targetIndexIn : E targetIndex n) (targetTag : EdgeSpec E tags targetIndex target)
    (targetCoef : EdgeSpec E coefficients targetIndex targetCoefficient) :
    WordFold E w alphabet scalarEval scalars zero code targetCoefficient := by
  classical
  obtain ⟨tracker, trackerMap, trackerSpec⟩ := exists_prefixTracker E model hOmega hn succK tagInj coefMap
    field.scalarLaws.addGroup.1
  have wordSpec := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap
  have coef := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coefMap
  have tm := (realize_mapsTo E ![tracker, k, scalars] 0 1 2).mp trackerMap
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
  have run : RunOn E scalarEval scalars zero n word k tracker := by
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
      obtain ⟨coefficient, coordinate, unit, termLetter, coefEdge, tagEdge, unitEdge, termEdge, letterPair⟩ := wordTerms i hi
      obtain ⟨_, _, wordUnique⟩ := ((realize_functionOn E ![word, n] 0 1).mp wordSpec.1).2 i hi
      have letterEq := (wordUnique termLetter termEdge).trans (wordUnique letter letterEdge).symm
      subst termLetter
      have coefIn := coef.2 i coefficient hi coefEdge
      have letterIn := wordSpec.2 i letter hi letterEdge
      have oldIn := tm.2 i old iIn oldEdge
      have newIn := tm.2 next new nextIn newEdge
      by_cases eq : coordinate = target
      · subst coordinate
        have changes := tracker_hit E model hOmega hn succK tagInj trackerSpec hi nextIn succ tagEdge coefEdge
        obtain ⟨_, _, oldUnique⟩ := ((realize_functionOn E ![tracker, k] 0 1).mp tm.1).2 i iIn
        obtain ⟨_, _, newUnique⟩ := ((realize_functionOn E ![tracker, k] 0 1).mp tm.1).2 next nextIn
        have oldEq := (oldUnique old oldEdge).trans (oldUnique zero changes.1).symm
        have newEq := (newUnique new newEdge).trans (newUnique coefficient changes.2).symm
        subst old
        subst new
        have unitAt : EdgeSpec E unit target one := (unitValues target unit unitEdge one).mpr
          ⟨targetIn, .inl ⟨rfl,rfl⟩⟩
        obtain ⟨scaled, ⟨scaledIn, scale⟩, _⟩ :=
          existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap coefIn field.scalarLaws.oneIn
        have scaleEq := field.mulComm coefficient one scaled coefficient coefIn field.scalarLaws.oneIn scale
          (field.scalarLaws.mulUnit coefficient coefIn)
        subst scaled
        exact (scalarEvalSpec zero letter coefficient).mpr ⟨field.scalarLaws.addGroup.1, letterIn,
          coefficient, unit, one, coefficient, letterPair, unitAt,
          scale, (field.scalarLaws.addGroup.2.2.2.2.1 coefficient coefIn).1⟩
      · have prefixSub : ∀ j, E j i → E j n := fun j hj => ordinal_transitive E ordN hi hj
        have same := tracker_miss E tagInj coefMap trackerSpec prefixSub hi succ tagEdge eq oldEdge newEdge
        subst new
        have targetNe : target ≠ coordinate := fun h => eq h.symm
        have unitAt : EdgeSpec E unit target zero := (unitValues coordinate unit unitEdge zero).mpr
          ⟨targetIn, .inr ⟨targetNe,rfl⟩⟩
        exact (scalarEvalSpec old letter old).mpr ⟨oldIn, letterIn, coefficient, unit, zero, zero,
          letterPair, unitAt, field.scalarLaws.zeroAbsorbs coefficient coefIn,
          (field.scalarLaws.addGroup.2.2.2.2.1 old oldIn).2⟩
  have finalEdge : EdgeSpec E tracker n targetCoefficient :=
    (trackerSpec n targetCoefficient).mpr ⟨(succK n).mpr (.inr rfl),
      .inl ⟨targetIndex, targetIndexIn, targetTag, targetCoef⟩⟩
  exact ⟨n, word, tracker, ⟨n, word, k, hn, codePair, wordMap, run⟩, codePair, finalEdge⟩

end OAI.PartitionConsistency.InternalCoordinateTrackerFold
