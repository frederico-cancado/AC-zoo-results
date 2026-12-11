import InternalWordTransposition

/-! Fold preservation for a transposition of the final two positions. -/

namespace OAI.PartitionConsistency.InternalLastTwoTransposition

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteTranspositions InternalEnumerationReordering InternalAlignedReordering
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordFoldLaws
open InternalGroupTable InternalCommutativeFold InternalPointwiseOperations InternalWordTransposition

variable {M : Type*} (E : M → M → Prop)

/-- Resolve a transposed graph at a particular exchanged index. -/
theorem transposed_at {domain a b f g i k : M}
    (transposed : ∀ i value, EdgeSpec E g i value ↔ E i domain ∧
      ∃ j, SwapValue a b i j ∧ EdgeSpec E f j value)
    (hi : E i domain) (swap : SwapValue a b i k) :
    ∀ value, EdgeSpec E g i value ↔ EdgeSpec E f k value := by
  intro value
  constructor
  · intro edge
    obtain ⟨_, j, sj, fj⟩ := (transposed i value).mp edge
    have eq := swapValue_unique sj swap
    exact eq ▸ fj
  · intro edge
    exact (transposed i value).mpr ⟨hi, k, swap, edge⟩

/-- Extract the edge description of an append using named word codes. -/
theorem append_edges_for_pairs {before letter after n ns f g : M}
    (append : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (beforePair : OrderedPairSpec E before n f) (afterPair : OrderedPairSpec E after ns g) :
    ∀ i value, EdgeSpec E g i value ↔ (E i n ∧ EdgeSpec E f i value) ∨ (i = n ∧ value = letter) := by
  obtain ⟨n', f', ns', g', old, _, new, _, edges⟩ :=
    (realize_wordAppend E ![before, letter, after] 0 1 2).mp append
  obtain ⟨eqN, eqF⟩ := orderedPair_injective E old beforePair
  obtain ⟨eqNS, eqG⟩ := orderedPair_injective E new afterPair
  subst n'; subst f'; subst ns'; subst g'
  exact edges

/-- A transposition of the two final positions preserves a fold in an
internal commutative group. -/
theorem wordFold_lastTwo_transposition (model : Models E ZF)
    {w carrier square op zero k n ns left right f g x y : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier →
      StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (hk : E k w) (hn : E n w) (succK : SuccessorSpec E n k) (succN : SuccessorSpec E ns n)
    (leftPair : OrderedPairSpec E left ns f) (rightPair : OrderedPairSpec E right ns g)
    (leftMap : Realize E ![f, ns, carrier] (mapsTo 0 1 2))
    (rightMap : Realize E ![g, ns, carrier] (mapsTo 0 1 2))
    (transposed : ∀ i value, EdgeSpec E g i value ↔ E i ns ∧
      ∃ j, SwapValue k n i j ∧ EdgeSpec E f j value)
    (foldL : WordFold E w carrier op carrier zero left x)
    (foldR : WordFold E w carrier op carrier zero right y) : x = y := by
  obtain ⟨preL, f1, lastL, preLPair, f1Map, lastLIn, appL⟩ :=
    decompose_successor_word E model succN leftPair leftMap
  obtain ⟨preR, g1, lastR, preRPair, g1Map, lastRIn, appR⟩ :=
    decompose_successor_word E model succN rightPair rightMap
  obtain ⟨baseL, f0, prevL, baseLPair, f0Map, prevLIn, appPreL⟩ :=
    decompose_successor_word E model succK preLPair f1Map
  obtain ⟨baseR, g0, prevR, baseRPair, g0Map, prevRIn, appPreR⟩ :=
    decompose_successor_word E model succK preRPair g1Map
  have edgesL := append_edges_for_pairs E appL preLPair leftPair
  have edgesR := append_edges_for_pairs E appR preRPair rightPair
  have edgesPreL := append_edges_for_pairs E appPreL baseLPair preLPair
  have edgesPreR := append_edges_for_pairs E appPreR baseRPair preRPair
  have kInN : E k n := (succK k).mpr (.inr rfl)
  have kInNS : E k ns := (succN k).mpr (.inl kInN)
  have nInNS : E n ns := (succN n).mpr (.inr rfl)
  have kNeN : k ≠ n := fun eq => mem_irrefl E model n (eq ▸ kInN)
  have fLast : EdgeSpec E f n lastL := (edgesL n lastL).mpr (.inr ⟨rfl, rfl⟩)
  have gLast : EdgeSpec E g n lastR := (edgesR n lastR).mpr (.inr ⟨rfl, rfl⟩)
  have fPrev : EdgeSpec E f k prevL := (edgesL k prevL).mpr
    (.inl ⟨kInN, (edgesPreL k prevL).mpr (.inr ⟨rfl, rfl⟩)⟩)
  have gPrev : EdgeSpec E g k prevR := (edgesR k prevR).mpr
    (.inl ⟨kInN, (edgesPreR k prevR).mpr (.inr ⟨rfl, rfl⟩)⟩)
  have gPrevToLast : EdgeSpec E f n prevR :=
    (transposed_at E transposed kInNS (.inl ⟨rfl, rfl⟩) prevR).mp gPrev
  have gLastToPrev : EdgeSpec E f k lastR :=
    (transposed_at E transposed nInNS (.inr (.inl ⟨rfl, Ne.symm kNeN, rfl⟩)) lastR).mp gLast
  have fm := (realize_mapsTo E ![f, ns, carrier] 0 1 2).mp leftMap
  obtain ⟨_, _, lastUnique⟩ := ((realize_functionOn E ![f, ns] 0 1).mp fm.1).2 n nInNS
  obtain ⟨_, _, prevUnique⟩ := ((realize_functionOn E ![f, ns] 0 1).mp fm.1).2 k kInNS
  have eqPrev : prevR = lastL := (lastUnique prevR gPrevToLast).trans (lastUnique lastL fLast).symm
  have eqLast : lastR = prevL := (prevUnique lastR gLastToPrev).trans (prevUnique prevL fPrev).symm
  subst prevR; subst lastR
  have f0Graph := ((realize_mapsTo E ![f0, k, carrier] 0 1 2).mp f0Map).1
  have g0Graph := ((realize_mapsTo E ![g0, k, carrier] 0 1 2).mp g0Map).1
  have baseGraphs : f0 = g0 := by
    apply graph_eq_of_edges E model f0Graph g0Graph
    intro i value
    constructor <;> intro edge
    all_goals
      have hi : E i k := by
        first | exact edge_mem_domain E f0Graph edge | exact edge_mem_domain E g0Graph edge
      have hiN : E i n := (succK i).mpr (.inl hi)
      have hiNS : E i ns := (succN i).mpr (.inl hiN)
      have neK : i ≠ k := fun eq => mem_irrefl E model k (eq ▸ hi)
      have neN : i ≠ n := fun eq => mem_irrefl E model n (eq ▸ hiN)
      have fixed : SwapValue k n i i := .inr (.inr ⟨neK, neN, rfl⟩)
      have equalEdge := transposed_at E transposed hiNS fixed value
      first
      | have f1Edge := (edgesPreL i value).mpr (.inl ⟨hi, edge⟩)
        have fEdge := (edgesL i value).mpr (.inl ⟨hiN, f1Edge⟩)
        have gEdge := equalEdge.mpr fEdge
        have g1Edge := ((edgesR i value).mp gEdge).elim And.right
          (fun h => (neN h.1).elim)
        exact ((edgesPreR i value).mp g1Edge).elim And.right (fun h => (neK h.1).elim)
      | have g1Edge := (edgesPreR i value).mpr (.inl ⟨hi, edge⟩)
        have gEdge := (edgesR i value).mpr (.inl ⟨hiN, g1Edge⟩)
        have fEdge := equalEdge.mp gEdge
        have f1Edge := ((edgesL i value).mp fEdge).elim And.right
          (fun h => (neN h.1).elim)
        exact ((edgesPreL i value).mp f1Edge).elim And.right (fun h => (neK h.1).elim)
  subst g0
  have bases : baseL = baseR := orderedPair_unique E model baseLPair baseRPair
  subst baseR
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have codeBase : Realize E ![w, carrier, baseL] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, carrier, baseL] 0 1 2).mpr ⟨k, hk, f0, f0Map, baseLPair⟩
  have codePreL : Realize E ![w, carrier, preL] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, carrier, preL] 0 1 2).mpr ⟨n, hn, f1, f1Map, preLPair⟩
  have codePreR : Realize E ![w, carrier, preR] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, carrier, preR] 0 1 2).mpr ⟨n, hn, g1, g1Map, preRPair⟩
  have foldExists (code : M) (hcode : Realize E ![w, carrier, code] (wordCode 0 1 2)) :
      ∃ v, WordFold E w carrier op carrier zero code v := by
    obtain ⟨v, ⟨_, fv⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 hcode
    exact ⟨v, (realize_wordFold E ![w, carrier, op, carrier, zero, code, v] 0 1 2 3 4 5 6).mp fv⟩
  obtain ⟨v0, foldBase⟩ := foldExists baseL codeBase
  obtain ⟨vL, foldPreL⟩ := foldExists preL codePreL
  obtain ⟨vR, foldPreR⟩ := foldExists preR codePreR
  exact wordFold_swap_lastTwo E model omegaSpec group comm prevLIn lastLIn appPreL appPreR appL appR
    foldBase foldPreL foldPreR foldL foldR

#print axioms wordFold_lastTwo_transposition

end OAI.PartitionConsistency.InternalLastTwoTransposition
