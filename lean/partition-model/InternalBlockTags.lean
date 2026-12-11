import InternalBlockIndicators
import InternalCoordinateTags
import InternalFiniteChoice

/-!
# Tags for a finite list of block indicators

Only the internally finite list being tested is tagged. Finite choice picks
one coordinate in each listed block, and disjointness makes the tags
injective. No selector for the full family of blocks is constructed.
-/

namespace OAI.PartitionConsistency.InternalBlockTags

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalBlockIndicators InternalCoordinateTags InternalFiniteChoice InternalFiniteRanges InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

private def chosenCoordinate : Formula 5 :=
  .ex (.ex (.ex ((edge 0 3 5).conj ((edge 1 6 5).conj
    ((edge 2 6 7).conj (Formula.mem 4 7))))))

private theorem realize_chosenCoordinate (list indicators blocks i c : M) :
    Realize E (Fin.snoc (Fin.snoc ![list, indicators, blocks] i) c) chosenCoordinate ↔
      ∃ vector label set, EdgeSpec E list i vector ∧ EdgeSpec E indicators label vector ∧
        EdgeSpec E blocks label set ∧ E c set := by
  simp [chosenCoordinate, Realize, realize_edge]

/-- Finite choice and disjointness give injective coordinate tags for a
finite injective list of block indicators. -/
theorem exists_blockTags (model : Models E ZF)
    {w n domain indices blocks indicators indicatorImage vectorList : M}
    (hOmega : Realize E ![w] (omega 0)) (hn : E n w)
    (indicatorInj : Realize E ![indicators, indices, indicatorImage] (injection 0 1 2))
    (listInj : Realize E ![vectorList, n, indicatorImage] (injection 0 1 2))
    (indicatorSpec : ∀ a vector, EdgeSpec E indicators a vector → ∃ set, EdgeSpec E blocks a set)
    (blockSub : ∀ a set, E a indices → EdgeSpec E blocks a set → ∀ c, E c set → E c domain)
    (blockNonempty : ∀ a set, E a indices → EdgeSpec E blocks a set → ∃ c, E c set)
    (disjoint : ∀ a b sa sb c, E a indices → E b indices → EdgeSpec E blocks a sa →
      EdgeSpec E blocks b sb → E c sa → E c sb → a = b)
    (imageSpec : ∀ vector, E vector indicatorImage ↔
      ∃ a, E a indices ∧ EdgeSpec E indicators a vector) :
    ∃ tags, Realize E ![tags, n, domain] (injection 0 1 2) ∧
      ∀ i c, E i n → EdgeSpec E tags i c →
        ∃ vector label set, EdgeSpec E vectorList i vector ∧ EdgeSpec E indicators label vector ∧
          EdgeSpec E blocks label set ∧ E c set := by
  have list := (realize_injection E ![vectorList, n, indicatorImage] 0 1 2).mp listInj
  have lm := (realize_mapsTo E ![vectorList, n, indicatorImage] 0 1 2).mp list.1
  have im := (realize_mapsTo E ![indicators, indices, indicatorImage] 0 1 2).mp
    ((realize_injection E ![indicators, indices, indicatorImage] 0 1 2).mp indicatorInj).1
  have candidates (i : M) (hi : E i n) : ∃ c, E c domain ∧
      Realize E (Fin.snoc (Fin.snoc ![vectorList, indicators, blocks] i) c) chosenCoordinate := by
    obtain ⟨vector, listEdge, _⟩ := ((realize_functionOn E ![vectorList, n] 0 1).mp lm.1).2 i hi
    obtain ⟨label, labelIn, indicatorEdge⟩ := (imageSpec vector).mp (lm.2 i vector hi listEdge)
    obtain ⟨set, setEdge⟩ := indicatorSpec label vector indicatorEdge
    obtain ⟨c, hc⟩ := blockNonempty label set labelIn setEdge
    exact ⟨c, blockSub label set labelIn setEdge c hc,
      (realize_chosenCoordinate E vectorList indicators blocks i c).mpr ⟨vector, label, set, listEdge, indicatorEdge, setEdge, hc⟩⟩
  obtain ⟨tags, graph, chosen⟩ := exists_bounded_finiteChoiceGraph E model hOmega hn
    chosenCoordinate ![vectorList, indicators, blocks] candidates
  have maps : Realize E ![tags, n, domain] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![tags, n, domain] 0 1 2).mpr
      ⟨graph, fun i c hi edge => (chosen i c hi edge).1⟩
  have chosenSpec (i c : M) (hi : E i n) (edge : EdgeSpec E tags i c) :=
    (realize_chosenCoordinate E vectorList indicators blocks i c).mp (chosen i c hi edge).2
  refine ⟨tags, (realize_injection E ![tags, n, domain] 0 1 2).mpr ⟨maps, ?_⟩, chosenSpec⟩
  intro i j c hi hj it jt
  obtain ⟨vi, ai, si, iv, ia, ib, ci⟩ := chosenSpec i c hi it
  obtain ⟨vj, aj, sj, jv, ja, jb, cj⟩ := chosenSpec j c hj jt
  have aiIn := edge_mem_domain E im.1 ia
  have ajIn := edge_mem_domain E im.1 ja
  have sameLabel := disjoint ai aj si sj c aiIn ajIn ib jb ci cj
  subst aj
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![indicators, indices] 0 1).mp im.1).2 ai aiIn
  have sameVector := (unique vi ia).trans (unique vj ja).symm
  exact list.2 i j vi hi hj iv (sameVector.symm ▸ jv)

end OAI.PartitionConsistency.InternalBlockTags
