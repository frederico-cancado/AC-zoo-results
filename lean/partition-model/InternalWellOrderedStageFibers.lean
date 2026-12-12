import InternalFiniteStagePriority

/-! Well-ordering ordinal-indexed families with well-ordered fibers. -/

namespace OAI.PartitionConsistency.InternalWellOrderedStageFibers

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalOrdinalBounds InternalOrdinalOrder InternalFiniteSets
open InternalFiniteRanges InternalFiniteLinearOrder InternalWellOrderCodes

variable {M : Type*} (E : M → M → Prop)

private def orderedStagePair : Formula 3 :=
  .ex (.ex (.ex (.ex ((orderedPair 2 3 4).conj
    ((edge 0 3 5).conj ((edge 0 4 6).conj
      ((Formula.mem 5 6).disj ((Formula.equal 5 6).conj (edge 1 3 4)))))))))

private theorem realize_orderedStagePair (stages tie pair : M) :
    Realize E (Fin.snoc ![stages, tie] pair) orderedStagePair ↔
      ∃ x y a b, OrderedPairSpec E pair x y ∧ EdgeSpec E stages x a ∧ EdgeSpec E stages y b ∧
        (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) := by
  simp [orderedStagePair, Realize, realize_orderedPair, realize_edge]

private def isStage : Formula 3 := edge 0 2 1

/-- Lexicographic comparison by ordinal stage and a well-order on each
stage fiber is an internal well-order. -/
theorem exists_wellOrder_of_wellOrderedStageFibers (model : Models E ZF)
    {eligible ordinalStages stages tie : M}
    (ordinal : Realize E ![ordinalStages] (ordinal 0))
    (stageMap : Realize E ![stages, eligible, ordinalStages] (mapsTo 0 1 2))
    (fiberOrders : ∀ a, E a ordinalStages → ∃ fiber,
      (∀ x, E x fiber ↔ E x eligible ∧ EdgeSpec E stages x a) ∧ WellOrderCode E fiber tie) :
    ∃ priority, WellOrderCode E eligible priority ∧
      ∀ x y, E x eligible → E y eligible →
        (EdgeSpec E priority x y ↔ ∃ a b, EdgeSpec E stages x a ∧ EdgeSpec E stages y b ∧
          (E a b ∨ (a = b ∧ EdgeSpec E tie x y))) := by
  have sm := (realize_mapsTo E ![stages, eligible, ordinalStages] 0 1 2).mp stageMap
  have values := ((realize_functionOn E ![stages, eligible] 0 1).mp sm.1).2
  obtain ⟨square, hs⟩ := exists_cartesian E model eligible eligible
  have squareSpec := (realize_cartesian E ![square, eligible, eligible] 0 1 2).mp hs
  obtain ⟨priority, hp⟩ := (realize_separation E orderedStagePair).mp
    (model _ (IsZFAxiom.separation orderedStagePair)) ![stages, tie] square
  have pairSpec (p : M) : E p priority ↔ E p square ∧
      ∃ x y a b, OrderedPairSpec E p x y ∧ EdgeSpec E stages x a ∧ EdgeSpec E stages y b ∧
        (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) :=
    (hp p).trans (and_congr_right fun _ => realize_orderedStagePair E stages tie p)
  have rel (x y : M) (hx : E x eligible) (hy : E y eligible) :
      EdgeSpec E priority x y ↔ ∃ a b, EdgeSpec E stages x a ∧ EdgeSpec E stages y b ∧
        (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) := by
    constructor
    · rintro ⟨p, hp, pair⟩
      obtain ⟨_, u, v, a, b, pair', ea, eb, order⟩ := (pairSpec p).mp hp
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair pair'
      exact ⟨a, b, ea, eb, order⟩
    · rintro ⟨a, b, ea, eb, order⟩
      obtain ⟨p, pair⟩ := orderedPair_exists E model x y
      exact ⟨p, (pairSpec p).mpr ⟨(squareSpec p).mpr ⟨x, y, hx, hy, pair⟩,
        x, y, a, b, pair, ea, eb, order⟩, pair⟩
  have compare (x y a b : M) (hx : E x eligible) (hy : E y eligible)
      (xa : EdgeSpec E stages x a) (yb : EdgeSpec E stages y b) :
      EdgeSpec E priority x y ↔ E a b ∨ (a = b ∧ EdgeSpec E tie x y) := by
    rw [rel x y hx hy]
    constructor
    · rintro ⟨a', b', xa', yb', order⟩
      obtain ⟨_, _, ux⟩ := values x hx
      obtain ⟨_, _, uy⟩ := values y hy
      have ea := (ux a' xa').trans (ux a xa).symm
      have eb := (uy b' yb').trans (uy b yb).symm
      exact ea ▸ eb ▸ order
    · exact fun h => ⟨a, b, xa, yb, h⟩
  refine ⟨priority, ⟨?_, ?_, ?_, ?_⟩, rel⟩
  · intro x hx before
    obtain ⟨a, xa, _⟩ := values x hx
    rcases (compare x x a a hx hx xa xa).mp before with h | ⟨_, h⟩
    · exact mem_irrefl E model a h
    · obtain ⟨fiber, fiberSpec, fiberOrder⟩ := fiberOrders a (sm.2 x a hx xa)
      exact fiberOrder.irrefl x ((fiberSpec x).mpr ⟨hx, xa⟩) h
  · intro x y z hx hy hz xy yz
    obtain ⟨a, xa, _⟩ := values x hx
    obtain ⟨b, yb, _⟩ := values y hy
    obtain ⟨c, zc, _⟩ := values z hz
    have ab := (compare x y a b hx hy xa yb).mp xy
    have bc := (compare y z b c hy hz yb zc).mp yz
    apply (compare x z a c hx hz xa zc).mpr
    rcases ab with ab | ⟨rfl, ab⟩ <;> rcases bc with bc | ⟨rfl, bc⟩
    · exact .inl (ordinal_transitive E (ordinal_of_mem E model ordinal (sm.2 z c hz zc)) bc ab)
    · exact .inl ab
    · exact .inl bc
    · obtain ⟨fiber, fiberSpec, fiberOrder⟩ := fiberOrders a (sm.2 x a hx xa)
      exact .inr ⟨rfl, fiberOrder.trans x y z ((fiberSpec x).mpr ⟨hx, xa⟩)
        ((fiberSpec y).mpr ⟨hy, yb⟩) ((fiberSpec z).mpr ⟨hz, zc⟩) ab bc⟩
  · intro x y hx hy
    obtain ⟨a, xa, _⟩ := values x hx
    obtain ⟨b, yb, _⟩ := values y hy
    have ordA := ordinal_of_mem E model ordinal (sm.2 x a hx xa)
    have ordB := ordinal_of_mem E model ordinal (sm.2 y b hy yb)
    rcases ordinal_trichotomy E model ordA ordB with same | before | after
    · obtain ⟨fiber, fiberSpec, fiberOrder⟩ := fiberOrders a (sm.2 x a hx xa)
      rcases fiberOrder.total x y ((fiberSpec x).mpr ⟨hx, xa⟩)
        ((fiberSpec y).mpr ⟨hy, same ▸ yb⟩) with eq | lt | gt
      · exact .inl eq
      · exact .inr (.inl ((compare x y a b hx hy xa yb).mpr (.inr ⟨same, lt⟩)))
      · exact .inr (.inr ((compare y x b a hy hx yb xa).mpr (.inr ⟨same.symm, gt⟩)))
    · exact .inr (.inl ((compare x y a b hx hy xa yb).mpr (.inl before)))
    · exact .inr (.inr ((compare y x b a hy hx yb xa).mpr (.inl after)))
  · intro set sub inhabited
    obtain ⟨image, himage⟩ := exists_image E model sm.1 sub
    have imageSub (a : M) (ha : E a image) : E a ordinalStages := by
      obtain ⟨x, hx, edge⟩ := (himage a).mp ha
      exact sm.2 x a (sub x hx) edge
    obtain ⟨x, hx⟩ := inhabited
    obtain ⟨a, xa, _⟩ := values x (sub x hx)
    have imageHas : ∃ a, E a image := ⟨a, (himage a).mpr ⟨x, hx, xa⟩⟩
    obtain ⟨first, firstIn, minimal⟩ :=
      (realize_membershipWellFounded E ![ordinalStages] 0).mp ordinal.2.2 image imageSub imageHas
    obtain ⟨fiber, fiberSpec, fiberOrder⟩ := fiberOrders first (imageSub first firstIn)
    obtain ⟨slice, hslice⟩ := (realize_separation E isStage).mp
      (model _ (IsZFAxiom.separation isStage)) ![stages, first] set
    have sliceSpec (x : M) : E x slice ↔ E x set ∧ EdgeSpec E stages x first := by
      simpa [isStage, realize_edge] using hslice x
    have sliceSub (x : M) (hx : E x slice) : E x fiber := by
      obtain ⟨hxSet, hxStage⟩ := (sliceSpec x).mp hx
      exact (fiberSpec x).mpr ⟨sub x hxSet, hxStage⟩
    obtain ⟨u, hu, stageU⟩ := (himage first).mp firstIn
    have sliceHas : ∃ x, E x slice := ⟨u, (sliceSpec u).mpr ⟨hu, stageU⟩⟩
    obtain ⟨winner, winnerIn, least⟩ := fiberOrder.minimum slice sliceSub sliceHas
    have ⟨winnerSet, winnerStage⟩ := (sliceSpec winner).mp winnerIn
    refine ⟨winner, winnerSet, ?_⟩
    intro other otherIn earlier
    obtain ⟨b, otherStage, _⟩ := values other (sub other otherIn)
    rcases (compare other winner b first (sub other otherIn) (sub winner winnerSet) otherStage winnerStage).mp earlier with before | ⟨eq, tieBefore⟩
    · exact minimal b ((himage b).mpr ⟨other, otherIn, otherStage⟩) before
    · have otherSlice := (sliceSpec other).mpr ⟨otherIn, eq ▸ otherStage⟩
      exact least other otherSlice tieBefore

#print axioms exists_wellOrder_of_wellOrderedStageFibers

end OAI.PartitionConsistency.InternalWellOrderedStageFibers
