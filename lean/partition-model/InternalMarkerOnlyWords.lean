import InternalWordInduction

/-! Internally finite words all of whose letters are signed markers. -/

namespace OAI.PartitionConsistency.InternalMarkerOnlyWords

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

/-- Every position in a word carries one of two distinguished marker letters. -/
def markerOnly : Formula 3 :=
  .all (.all (.all (.all ((orderedPair 2 3 4).imp ((Formula.mem 5 3).imp
    ((edge 4 5 6).imp ((Formula.equal 6 0).disj (Formula.equal 6 1))))))))

theorem realize_markerOnly (positive negative code : M) :
    Realize E (Fin.snoc ![positive, negative] code) markerOnly ↔
      ∀ length graph, OrderedPairSpec E code length graph → ∀ i letter, E i length →
        EdgeSpec E graph i letter → letter = positive ∨ letter = negative := by
  simp [markerOnly, Realize, realize_orderedPair, realize_edge, Fin.snoc, Fin.castLT, Fin.castPred]
  constructor
  · intro h length graph pair i letter hi edge
    exact h length graph i letter pair hi edge
  · intro h length graph i letter pair hi edge
    exact h length graph pair i letter hi edge

/-- Appending one letter preserves the marker-only property exactly when the
old word is marker-only and the new letter is a marker. -/
theorem markerOnly_append_iff {positive negative before letter after : M}
    (append : Realize E ![before, letter, after] (wordAppend 0 1 2)) :
    Realize E (Fin.snoc ![positive, negative] after) markerOnly ↔
      Realize E (Fin.snoc ![positive, negative] before) markerOnly ∧ (letter = positive ∨ letter = negative) := by
  obtain ⟨length, graph, next, nextGraph, pair, succ, nextPair, _, edges⟩ :=
    (realize_wordAppend E ![before, letter, after] 0 1 2).mp append
  constructor
  · intro allAfter
    have all := (realize_markerOnly E positive negative after).mp allAfter
    refine ⟨(realize_markerOnly E positive negative before).mpr ?_, ?_⟩
    · intro otherLength otherGraph otherPair i a hi edge
      obtain ⟨sameLength, sameGraph⟩ := orderedPair_injective E otherPair pair
      subst otherLength
      subst otherGraph
      exact all next nextGraph nextPair i a ((succ i).mpr (.inl hi)) ((edges i a).mpr (.inl ⟨hi, edge⟩))
    · exact all next nextGraph nextPair length letter ((succ length).mpr (.inr rfl))
        ((edges length letter).mpr (.inr ⟨rfl, rfl⟩))
  · rintro ⟨allBefore, shape⟩
    apply (realize_markerOnly E positive negative after).mpr
    intro otherLength otherGraph otherPair i a hi edge
    obtain ⟨sameLength, sameGraph⟩ := orderedPair_injective E otherPair nextPair
    subst otherLength
    subst otherGraph
    rcases (edges i a).mp edge with ⟨hiOld, oldEdge⟩ | ⟨_, same⟩
    · exact (realize_markerOnly E positive negative before).mp allBefore length graph pair i a hiOld oldEdge
    · exact same.symm ▸ shape

end OAI.PartitionConsistency.InternalMarkerOnlyWords
