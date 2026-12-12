import InternalPrefixTracker
import InternalZeroWordFold

/-! Isolating one tagged contribution of an internal finite group fold. -/

namespace OAI.PartitionConsistency.InternalSingleTaggedFold

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalOmegaBounds InternalOrdinalBounds InternalOrdinalOrder InternalWordCodes
open InternalWordFold InternalWordInduction InternalGroupTable InternalPrefixTracker InternalZeroWordFold

variable {M : Type*} (E : M → M → Prop)

/-- If all positions except the unique target tag carry the group identity,
the fold equals the value at that tag, even for internally nonstandard lengths. -/
theorem single_tagged_wordFold (model : Models E ZF)
    {w n carrier square op zero tags tagSet word code result target targetIndex targetValue : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (group : GroupTable E carrier square op zero)
    (tagsInj : Realize E ![tags, n, tagSet] (injection 0 1 2))
    (wordMap : Realize E ![word, n, carrier] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E code n word)
    (fold : WordFold E w carrier op carrier zero code result)
    (targetIndexIn : E targetIndex n) (targetTag : EdgeSpec E tags targetIndex target)
    (targetEdge : EdgeSpec E word targetIndex targetValue)
    (otherZero : ∀ i tag value, E i n → EdgeSpec E tags i tag → EdgeSpec E word i value →
      tag ≠ target → value = zero) : result = targetValue := by
  classical
  obtain ⟨k, _, succK⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 n hn
  obtain ⟨tracker, trackerMap, trackerSpec⟩ := exists_prefixTracker E model omegaSpec hn succK tagsInj wordMap group.1
  have wordInfo := (realize_mapsTo E ![word, n, carrier] 0 1 2).mp wordMap
  have tagInfo := (realize_mapsTo E ![tags, n, tagSet] 0 1 2).mp
    ((realize_injection E ![tags, n, tagSet] 0 1 2).mp tagsInj).1
  have tm := (realize_mapsTo E ![tracker, k, carrier] 0 1 2).mp trackerMap
  have ordN := ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) hn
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
        obtain ⟨z, zw, hz⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.1
        have eq : empty = z := model_extensionality E model
          (fun x => ⟨fun h => (emptySpec x h).elim, fun h => (hz x h).elim⟩)
        have emptyW : E empty w := eq.symm ▸ zw
        have emptyOrd := ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) emptyW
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
      obtain ⟨tag, tagEdge, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagInfo.1).2 i hi
      have letterIn := wordInfo.2 i letter hi letterEdge
      have oldIn := tm.2 i old iIn oldEdge
      by_cases same : tag = target
      · subst tag
        have changes := tracker_hit E model omegaSpec hn succK tagsInj trackerSpec hi nextIn succ tagEdge letterEdge
        obtain ⟨_, _, oldUnique⟩ := ((realize_functionOn E ![tracker, k] 0 1).mp tm.1).2 i iIn
        obtain ⟨_, _, newUnique⟩ := ((realize_functionOn E ![tracker, k] 0 1).mp tm.1).2 next nextIn
        have oldEq := (oldUnique old oldEdge).trans (oldUnique zero changes.1).symm
        have newEq := (newUnique new newEdge).trans (newUnique letter changes.2).symm
        subst old
        subst new
        exact (group.2.2.2.2.1 letter letterIn).1
      · have prefixSub : ∀ j, E j i → E j n := fun j hj => ordinal_transitive E ordN hi hj
        have sameValue := tracker_miss E tagsInj wordMap trackerSpec prefixSub hi succ tagEdge same oldEdge newEdge
        subst new
        have letterZero := otherZero i tag letter hi tagEdge letterEdge same
        subst letter
        exact (group.2.2.2.2.1 old oldIn).2
  have finalEdge : EdgeSpec E tracker n targetValue :=
    (trackerSpec n targetValue).mpr ⟨(succK n).mpr (.inr rfl),
      .inl ⟨targetIndex, targetIndexIn, targetTag, targetEdge⟩⟩
  have targetFold : WordFold E w carrier op carrier zero code targetValue :=
    ⟨n, word, tracker, ⟨n, word, k, hn, pair, wordMap, run⟩, pair, finalEdge⟩
  have codeSpec := (realize_wordCode E ![w, carrier, code] 0 1 2).mpr ⟨n, hn, word, wordMap, pair⟩
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  obtain ⟨_, _, unique⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 codeSpec
  have value (x : M) (h : WordFold E w carrier op carrier zero code x) :
      E x carrier ∧ Realize E ![w, carrier, op, carrier, zero, code, x] (wordFold 0 1 2 3 4 5 6) :=
    ⟨wordFold_result_mem E h, (realize_wordFold E _ 0 1 2 3 4 5 6).mpr h⟩
  exact (unique result (value result fold)).trans (unique targetValue (value targetValue targetFold)).symm

#print axioms single_tagged_wordFold

end OAI.PartitionConsistency.InternalSingleTaggedFold
