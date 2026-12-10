import InternalGroupTable
import InternalSignedWordReduction
import InternalWordInduction

/-!
# Extending generator values to the signed alphabet

For any internal assignment of generators to an internal group, Replacement
assigns their values to positive letters and their inverses to negative
letters. The resulting signed assignment respects opposite letters.
-/

namespace OAI.PartitionConsistency.InternalSignedLetterValues

open Formula SetLanguage InternalGraphs InternalSlices InternalSetOperations InternalWordFold
open InternalGroupTable InternalSignedWordReduction

variable {M : Type*} (E : M → M → Prop)

/-- Two two-sided inverses of one element in the internal group are equal. -/
theorem groupInverse_unique {carrier square op unit a b c : M}
    (group : GroupTable E carrier square op unit) (ha : E a carrier) (hb : E b carrier) (hc : E c carrier)
    (ba : StepValue E op b a unit) (ac : StepValue E op a c unit) : b = c :=
  (group.2.2.2.1 b a c unit unit c b hb ha hc ba ac
    (group.2.2.2.2.1 c hc).1 (group.2.2.2.2.1 b hb).2).symm

private def signedValue : Formula 8 :=
  .ex (((orderedPair 6 0 8).conj (edge 2 8 7)).disj
    ((orderedPair 6 1 8).conj ((Formula.mem 7 3).conj (.ex
      ((edge 2 8 9).conj ((stepValue 4 9 7 5).conj (stepValue 4 7 9 5)))))))

private theorem realize_signedValue (pos neg assigned carrier op unit letter result : M) :
    Realize E (Fin.snoc (Fin.snoc ![pos, neg, assigned, carrier, op, unit] letter) result) signedValue ↔
      ∃ a, (OrderedPairSpec E letter pos a ∧ EdgeSpec E assigned a result) ∨
        (OrderedPairSpec E letter neg a ∧ E result carrier ∧ ∃ v, EdgeSpec E assigned a v ∧
          StepValue E op v result unit ∧ StepValue E op result v unit) := by
  simp [signedValue, Realize, realize_orderedPair, realize_edge, realize_stepValue]

set_option maxHeartbeats 540000 in
/-- A generator assignment determines an internal graph on the alphabet
which sends positive letters to the prescribed values and opposite letters
to inverses. -/
theorem exists_signedLetterValues (model : Models E ZF)
    {pos neg signs alphabet inverse generators assigned carrier square op unit : M}
    (distinct : pos ≠ neg) (signSpec : PairSpec E signs pos neg)
    (alphabetSpec : Realize E ![alphabet, signs, generators] (cartesian 0 1 2))
    (inverseSpec : ∀ p q, EdgeSpec E inverse p q ↔ E p alphabet ∧ Opposite E pos neg p q)
    (group : GroupTable E carrier square op unit)
    (assign : Realize E ![assigned, generators, carrier] (mapsTo 0 1 2)) :
    ∃ values, Realize E ![values, alphabet, carrier] (mapsTo 0 1 2) ∧
      (∀ a p y, OrderedPairSpec E p pos a → EdgeSpec E assigned a y → EdgeSpec E values p y) ∧
      ∀ p q x y, EdgeSpec E inverse p q → EdgeSpec E values p x →
        EdgeSpec E values q y → StepValue E op x y unit := by
  have letters := (realize_cartesian E ![alphabet, signs, generators] 0 1 2).mp alphabetSpec
  have assignMap := (realize_mapsTo E ![assigned, generators, carrier] 0 1 2).mp assign
  have assignOn := (realize_functionOn E ![assigned, generators] 0 1).mp assignMap.1
  have unique (p : M) (hp : E p alphabet) :
      ∃! t, Realize E (Fin.snoc (Fin.snoc ![pos, neg, assigned, carrier, op, unit] p) t) signedValue := by
    obtain ⟨sgn, a, hSign, ha, pair⟩ := (letters p).mp hp
    obtain ⟨v, hv, uniq⟩ := assignOn.2 a ha
    have hvCarrier := assignMap.2 a v ha hv
    rcases (signSpec sgn).mp hSign with isPositive | isNegative
    · subst sgn
      refine ⟨v, (realize_signedValue E pos neg assigned carrier op unit p v).mpr
        ⟨a, .inl ⟨pair, hv⟩⟩, ?_⟩
      intro t ht
      obtain ⟨b, ⟨h, hValue⟩ | ⟨h, _⟩⟩ := (realize_signedValue E pos neg assigned carrier op unit p t).mp ht
      · exact uniq t ((orderedPair_injective E h pair).2 ▸ hValue)
      · exact (distinct (orderedPair_injective E pair h).1).elim
    · subst sgn
      obtain ⟨t, htCarrier, vt, tv⟩ := group.2.2.2.2.2 v hvCarrier
      refine ⟨t, (realize_signedValue E pos neg assigned carrier op unit p t).mpr
        ⟨a, .inr ⟨pair, htCarrier, v, hv, vt, tv⟩⟩, ?_⟩
      intro u hu
      obtain ⟨b, ⟨h, _⟩ | ⟨h, huCarrier, v', hv', _, uv⟩⟩ :=
        (realize_signedValue E pos neg assigned carrier op unit p u).mp hu
      · exact (distinct (orderedPair_injective E h pair).1).elim
      · have vEq := uniq v' ((orderedPair_injective E h pair).2 ▸ hv')
        exact groupInverse_unique E group hvCarrier huCarrier htCarrier (vEq ▸ uv) vt
  obtain ⟨values, onLetters, graph⟩ := exists_functionGraph E model signedValue ![pos, neg, assigned, carrier, op, unit] alphabet unique
  have spec (p t : M) : EdgeSpec E values p t ↔
      E p alphabet ∧ ∃ a, (OrderedPairSpec E p pos a ∧ EdgeSpec E assigned a t) ∨
        (OrderedPairSpec E p neg a ∧ E t carrier ∧ ∃ v, EdgeSpec E assigned a v ∧
          StepValue E op v t unit ∧ StepValue E op t v unit) :=
    ((realize_edge E ![values, p, t] 0 1 2).symm.trans (graph p t)).trans
      (and_congr_right fun _ => realize_signedValue E pos neg assigned carrier op unit p t)
  have generatorMem {sgn p a : M} (hp : E p alphabet) (pair : OrderedPairSpec E p sgn a) : E a generators := by
    obtain ⟨_, b, _, hb, h⟩ := (letters p).mp hp
    exact (orderedPair_injective E h pair).2 ▸ hb
  have positive {a p t : M} (pair : OrderedPairSpec E p pos a) (h : EdgeSpec E values p t) :
      EdgeSpec E assigned a t := by
    obtain ⟨_, b, ⟨hPair, hValue⟩ | ⟨hPair, _⟩⟩ := (spec p t).mp h
    · exact (orderedPair_injective E hPair pair).2 ▸ hValue
    · exact (distinct (orderedPair_injective E pair hPair).1).elim
  have negative {a p t : M} (pair : OrderedPairSpec E p neg a) (h : EdgeSpec E values p t) :
      ∃ v, EdgeSpec E assigned a v ∧ StepValue E op v t unit ∧ StepValue E op t v unit := by
    obtain ⟨_, b, ⟨hPair, _⟩ | ⟨hPair, _, hValue⟩⟩ := (spec p t).mp h
    · exact (distinct (orderedPair_injective E hPair pair).1).elim
    · exact (orderedPair_injective E hPair pair).2 ▸ hValue
  refine ⟨values, (realize_mapsTo E ![values, alphabet, carrier] 0 1 2).mpr ⟨onLetters, ?_⟩, ?_, ?_⟩
  · intro p t hp h
    obtain ⟨_, a, ⟨pair, hValue⟩ | ⟨_, hCarrier, _⟩⟩ := (spec p t).mp h
    · exact assignMap.2 a t (generatorMem hp pair) hValue
    · exact hCarrier
  · intro a p t pair h
    have hIn := InternalWordInduction.edge_mem_domain E assignMap.1 h
    have hp := (letters p).mpr ⟨pos, a, (signSpec pos).mpr (.inl rfl), hIn, pair⟩
    exact (spec p t).mpr ⟨hp, a, .inl ⟨pair, h⟩⟩
  · intro p q x y opposite hP hQ
    obtain ⟨hMem, a, ⟨pp, qq⟩ | ⟨pp, qq⟩⟩ := (inverseSpec p q).mp opposite
    · obtain ⟨z, hZ, zy, _⟩ := negative qq hQ
      obtain ⟨_, _, uniq⟩ := assignOn.2 a (generatorMem hMem pp)
      have eq := (uniq z hZ).trans (uniq x (positive pp hP)).symm
      exact eq ▸ zy
    · obtain ⟨z, hZ, _, xz⟩ := negative pp hP
      obtain ⟨_, _, uniq⟩ := assignOn.2 a (generatorMem hMem pp)
      have eq := (uniq z hZ).trans (uniq y (positive qq hQ)).symm
      exact eq ▸ xz

end OAI.PartitionConsistency.InternalSignedLetterValues
