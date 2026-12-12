import InternalSetOperations

/-! The directed graph induced by labeled support transitions on a subset. -/

namespace OAI.PartitionConsistency.InternalSupportAdjacency

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

private def supportEdgeMember : Formula 3 :=
  .ex (.ex (.ex (.ex (.ex ((orderedPair 2 3 4).conj ((Formula.mem 5 0).conj
    ((orderedPair 6 5 3).conj ((edge 1 6 7).conj (Formula.mem 4 7)))))))))

private theorem realize_supportEdgeMember (labels transitions pair : M) :
    Realize E (Fin.snoc ![labels, transitions] pair) supportEdgeMember ↔
      ∃ x y label input out, OrderedPairSpec E pair x y ∧ E label labels ∧
        OrderedPairSpec E input label x ∧ EdgeSpec E transitions input out ∧ E y out := by
  simp [supportEdgeMember, Realize, realize_orderedPair, realize_edge]

/-- Restrict the union of all labeled transition edges to a vertex set. -/
theorem exists_supportAdjacency (model : Models E ZF) (vertices labels transitions : M) :
    ∃ edges, ∀ x y, EdgeSpec E edges x y ↔ E x vertices ∧ E y vertices ∧
      ∃ label input out, E label labels ∧ OrderedPairSpec E input label x ∧
        EdgeSpec E transitions input out ∧ E y out := by
  obtain ⟨square, squareSpec⟩ := exists_cartesian E model vertices vertices
  obtain ⟨edges, raw⟩ := (realize_separation E supportEdgeMember).mp
    (model _ (IsZFAxiom.separation supportEdgeMember)) ![labels, transitions] square
  have member (pair : M) : E pair edges ↔ E pair square ∧
      ∃ x y label input out, OrderedPairSpec E pair x y ∧ E label labels ∧
        OrderedPairSpec E input label x ∧ EdgeSpec E transitions input out ∧ E y out :=
    (raw pair).trans (and_congr_right fun _ => realize_supportEdgeMember E labels transitions pair)
  refine ⟨edges, fun x y => ?_⟩
  constructor
  · rintro ⟨p, hp, pair⟩
    obtain ⟨squareIn, u, v, label, input, out, otherPair, labelIn, inputPair, transition, outIn⟩ := (member p).mp hp
    obtain ⟨eqX, eqY⟩ := orderedPair_injective E otherPair pair
    subst u
    subst v
    obtain ⟨u, v, uIn, vIn, cartPair⟩ := ((realize_cartesian E ![square, vertices, vertices] 0 1 2).mp squareSpec p).mp squareIn
    obtain ⟨eqU, eqV⟩ := orderedPair_injective E cartPair pair
    subst u
    subst v
    exact ⟨uIn, vIn, label, input, out, labelIn, inputPair, transition, outIn⟩
  · rintro ⟨xIn, yIn, label, input, out, labelIn, inputPair, transition, outIn⟩
    obtain ⟨p, pair⟩ := orderedPair_exists E model x y
    exact ⟨p, (member p).mpr ⟨((realize_cartesian E ![square, vertices, vertices] 0 1 2).mp squareSpec p).mpr
      ⟨x, y, xIn, yIn, pair⟩, x, y, label, input, out, pair, labelIn, inputPair, transition, outIn⟩, pair⟩

#print axioms exists_supportAdjacency

end OAI.PartitionConsistency.InternalSupportAdjacency
