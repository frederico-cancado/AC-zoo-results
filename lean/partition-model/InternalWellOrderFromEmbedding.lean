import InternalLeastCodes
import InternalWellOrderCodes

/-! Convert the internal embedding definition of well-orderability to an order graph. -/

namespace OAI.PartitionConsistency.InternalWellOrderFromEmbedding

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWellOrderCodes InternalLeastCodes InternalEmbeddingOrdinals InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

private def transportedOrder : Formula 2 :=
  .ex (.ex (.ex (.ex ((orderedPair 1 2 3).conj
    ((edge 0 2 4).conj ((edge 0 3 5).conj (Formula.mem 4 5)))))))

private theorem realize_transportedOrder (g pair : M) :
    Realize E (Fin.snoc ![g] pair) transportedOrder ↔
      ∃ x y a b, OrderedPairSpec E pair x y ∧ EdgeSpec E g x a ∧ EdgeSpec E g y b ∧ E a b := by
  simp [transportedOrder, Realize, realize_orderedPair, realize_edge]

/-- Every internally well-orderable set carries an internal well-order graph. -/
theorem exists_wellOrder_of_wellorderable (model : Models E ZF) {domain : M}
    (ordered : Realize E ![domain] (wellorderable 0)) : ∃ rel, WellOrderCode E domain rel := by
  obtain ⟨o, g, ordinalO, injective, surjective⟩ := exists_ordinalBijection_of_wellorderable E model ordered
  obtain ⟨square, squareSpec⟩ := exists_cartesian E model domain domain
  obtain ⟨rel, spec⟩ := (realize_separation E transportedOrder).mp
    (model _ (IsZFAxiom.separation transportedOrder)) ![g] square
  have members (p : M) : E p rel ↔ E p square ∧
      ∃ x y a b, OrderedPairSpec E p x y ∧ EdgeSpec E g x a ∧ EdgeSpec E g y b ∧ E a b :=
    (spec p).trans (and_congr_right fun _ => realize_transportedOrder E g p)
  have squarePairs := (realize_cartesian E ![square, domain, domain] 0 1 2).mp squareSpec
  have gm := (realize_mapsTo E ![g, domain, o] 0 1 2).mp
    ((realize_surjection E ![g, domain, o] 0 1 2).mp surjective).1
  have values := (realize_functionOn E ![g, domain] 0 1).mp gm.1
  have presentation : OrdinalPresentation E domain rel o g := by
    refine ⟨ordinalO, injective, surjective, ?_⟩
    intro a b u v ha hb hu hv
    constructor
    · rintro ⟨p, hp, pair⟩
      obtain ⟨_, a', b', u', v', pair', hu', hv', uv⟩ := (members p).mp hp
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair pair'
      obtain ⟨_, _, aUnique⟩ := values.2 a ha
      obtain ⟨_, _, bUnique⟩ := values.2 b hb
      have aEq := (aUnique u' hu').trans (aUnique u hu).symm
      have bEq := (bUnique v' hv').trans (bUnique v hv).symm
      exact aEq ▸ bEq ▸ uv
    · intro uv
      obtain ⟨p, pair⟩ := orderedPair_exists E model a b
      exact ⟨p, (members p).mpr ⟨(squarePairs p).mpr ⟨a, b, ha, hb, pair⟩,
        a, b, u, v, pair, hu, hv, uv⟩, pair⟩
  exact ⟨rel, wellOrder_of_ordinalPresentation E model presentation⟩

#print axioms exists_wellOrder_of_wellorderable

end OAI.PartitionConsistency.InternalWellOrderFromEmbedding
