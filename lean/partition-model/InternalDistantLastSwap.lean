import InternalLastTwoTransposition

/-! Reduce a distant final-position transposition to the adjacent case. -/

namespace OAI.PartitionConsistency.InternalDistantLastSwap

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteTranspositions InternalEnumerationReordering InternalAlignedReordering
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordFoldLaws
open InternalGroupTable InternalCommutativeFold InternalPointwiseOperations InternalWordTransposition
open InternalLastTwoTransposition

variable {M : Type*} (E : M → M → Prop)

/-- Swapping `a` with `b` on both sides converts an `a`–`c` word
transposition into a `b`–`c` word transposition. -/
theorem transposed_graphs_braid {domain a b c f g f' g' : M}
    (ha : E a domain) (hb : E b domain) (hc : E c domain)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (f'Map : Realize E ![f', domain] (functionOn 0 1))
    (g'Map : Realize E ![g', domain] (functionOn 0 1))
    (fg : ∀ i value, EdgeSpec E g i value ↔ E i domain ∧ ∃ j, SwapValue a c i j ∧ EdgeSpec E f j value)
    (ff' : ∀ i value, EdgeSpec E f' i value ↔ E i domain ∧ ∃ j, SwapValue a b i j ∧ EdgeSpec E f j value)
    (gg' : ∀ i value, EdgeSpec E g' i value ↔ E i domain ∧ ∃ j, SwapValue a b i j ∧ EdgeSpec E g j value) :
    ∀ i value, EdgeSpec E g' i value ↔ E i domain ∧ ∃ j, SwapValue b c i j ∧ EdgeSpec E f' j value := by
  intro i value
  constructor
  · intro edge
    have hi := edge_mem_domain E g'Map edge
    let s := transposedIndex a b i
    let t := transposedIndex b c i
    have hs : SwapValue a b i s := swapValue_iff_transposedIndex.mpr rfl
    have ht : SwapValue b c i t := swapValue_iff_transposedIndex.mpr rfl
    have hsIn := swapValue_in_set E ha hb hi hs
    have htIn := swapValue_in_set E hb hc hi ht
    have hG := (transposed_at E gg' hi hs value).mp edge
    have hF := (transposed_at E fg hsIn (swapValue_iff_transposedIndex.mpr rfl) value).mp hG
    have braid := transposition_braid (x := i) ab ac bc
    have hF' := (transposed_at E ff' htIn (swapValue_iff_transposedIndex.mpr rfl) value).mpr (braid ▸ hF)
    exact ⟨hi, t, ht, hF'⟩
  · rintro ⟨hi, j, swap, fEdge⟩
    have jIn := edge_mem_domain E f'Map fEdge
    let s := transposedIndex a b i
    let t := transposedIndex b c i
    have hs : SwapValue a b i s := swapValue_iff_transposedIndex.mpr rfl
    have ht : SwapValue b c i t := swapValue_iff_transposedIndex.mpr rfl
    have same := swapValue_unique swap ht
    subst j
    have hsIn := swapValue_in_set E ha hb hi hs
    have hF := (transposed_at E ff' jIn (swapValue_iff_transposedIndex.mpr rfl) value).mp fEdge
    have braid := transposition_braid (x := i) ab ac bc
    have hG := (transposed_at E fg hsIn (swapValue_iff_transposedIndex.mpr rfl) value).mpr (braid.symm ▸ hF)
    exact (transposed_at E gg' hi hs value).mpr hG

/-- Move a distant last-position swap to the final two positions by swapping
both words on the prefix. -/
theorem wordFold_distantLastSwap (model : Models E ZF)
    {w carrier square op zero k n ns left right f g j x y : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (hk : E k w) (hn : E n w) (hns : E ns w)
    (succK : SuccessorSpec E n k) (succN : SuccessorSpec E ns n) (hj : E j k)
    (leftPair : OrderedPairSpec E left ns f) (rightPair : OrderedPairSpec E right ns g)
    (leftMap : Realize E ![f, ns, carrier] (mapsTo 0 1 2))
    (rightMap : Realize E ![g, ns, carrier] (mapsTo 0 1 2))
    (transposed : ∀ i value, EdgeSpec E g i value ↔ E i ns ∧
      ∃ z, SwapValue j n i z ∧ EdgeSpec E f z value)
    (prefixInvariant : ∀ u v left' right' f' g' x' y', E u n → E v n →
      OrderedPairSpec E left' n f' → OrderedPairSpec E right' n g' →
      Realize E ![f', n, carrier] (mapsTo 0 1 2) → Realize E ![g', n, carrier] (mapsTo 0 1 2) →
      (∀ i value, EdgeSpec E g' i value ↔ E i n ∧ ∃ z, SwapValue u v i z ∧ EdgeSpec E f' z value) →
      WordFold E w carrier op carrier zero left' x' → WordFold E w carrier op carrier zero right' y' → x' = y')
    (foldL : WordFold E w carrier op carrier zero left x)
    (foldR : WordFold E w carrier op carrier zero right y) : x = y := by
  have jInN : E j n := (succK j).mpr (.inl hj)
  have kInN : E k n := (succK k).mpr (.inr rfl)
  have jInNS : E j ns := (succN j).mpr (.inl jInN)
  have kInNS : E k ns := (succN k).mpr (.inl kInN)
  have nInNS : E n ns := (succN n).mpr (.inr rfl)
  have jk : j ≠ k := fun eq => mem_irrefl E model k (eq ▸ hj)
  have jn : j ≠ n := fun eq => mem_irrefl E model n (eq ▸ jInN)
  have kn : k ≠ n := fun eq => mem_irrefl E model n (eq ▸ kInN)
  obtain ⟨left', f', leftPair', leftMap', _, leftSwap⟩ :=
    exists_transposedWord E model hns leftPair leftMap jInNS kInNS
  obtain ⟨right', g', rightPair', rightMap', _, rightSwap⟩ :=
    exists_transposedWord E model hns rightPair rightMap jInNS kInNS
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have foldExists (code : M) (word : Realize E ![w, carrier, code] (wordCode 0 1 2)) :
      ∃ value, WordFold E w carrier op carrier zero code value := by
    obtain ⟨value, ⟨_, fold⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 word
    exact ⟨value, (realize_wordFold E ![w, carrier, op, carrier, zero, code, value] 0 1 2 3 4 5 6).mp fold⟩
  have leftCode : Realize E ![w, carrier, left'] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, carrier, left'] 0 1 2).mpr ⟨ns, hns, f', leftMap', leftPair'⟩
  have rightCode : Realize E ![w, carrier, right'] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, carrier, right'] 0 1 2).mpr ⟨ns, hns, g', rightMap', rightPair'⟩
  obtain ⟨x', foldL'⟩ := foldExists left' leftCode
  obtain ⟨y', foldR'⟩ := foldExists right' rightCode
  have xEq := wordFold_transposition_of_prefix E model omegaSpec group hn succN jInN kInN
    leftPair leftPair' leftMap leftMap' leftSwap (fun l r fl gr u v => prefixInvariant j k l r fl gr u v jInN kInN) foldL foldL'
  have yEq := wordFold_transposition_of_prefix E model omegaSpec group hn succN jInN kInN
    rightPair rightPair' rightMap rightMap' rightSwap (fun l r fl gr u v => prefixInvariant j k l r fl gr u v jInN kInN) foldR foldR'
  have adjacent := transposed_graphs_braid E jInNS kInNS nInNS jk jn kn
    ((realize_mapsTo E ![f', ns, carrier] 0 1 2).mp leftMap').1
    ((realize_mapsTo E ![g', ns, carrier] 0 1 2).mp rightMap').1 transposed leftSwap rightSwap
  have xy := wordFold_lastTwo_transposition E model omegaSpec group comm hk hn succK succN
    leftPair' rightPair' leftMap' rightMap' adjacent foldL' foldR'
  exact xEq.trans (xy.trans yEq.symm)

#print axioms wordFold_distantLastSwap

#print axioms transposed_graphs_braid

end OAI.PartitionConsistency.InternalDistantLastSwap
