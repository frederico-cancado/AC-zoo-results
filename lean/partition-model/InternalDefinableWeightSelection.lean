import InternalWordLexSuccessor

/-! First-order expression for the unique least-weight candidate. -/
namespace OAI.PartitionConsistency.InternalDefinableWeightSelection

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordLexSuccessor

variable {M : Type*} (E : M → M → Prop)

/-- An object belongs to the candidate family and maps to a least tuple. -/
def selectedByWeight : Formula 5 :=
  (Formula.mem 4 0).conj (.ex ((edge 2 4 5).conj ((Formula.mem 5 1).conj
    (.all ((Formula.mem 6 1).imp ((Formula.equal 6 5).disj (wordLex 3 5 6)))))))

theorem realize_selectedByWeight (candidates tuples weights order chosen : M) :
    Realize E (Fin.snoc ![candidates, tuples, weights, order] chosen) selectedByWeight ↔
      E chosen candidates ∧ ∃ tuple, EdgeSpec E weights chosen tuple ∧ E tuple tuples ∧
        ∀ other, E other tuples → other = tuple ∨ WordLex E order tuple other := by
  simp [selectedByWeight, Realize, realize_edge, realize_wordLex]

end OAI.PartitionConsistency.InternalDefinableWeightSelection
