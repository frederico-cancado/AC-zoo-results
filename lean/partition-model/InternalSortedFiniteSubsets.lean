import InternalOrdinalPresentationUnique
import InternalFiniteOrdinalTypes
import InternalWordCodes
import InternalLeastCodes

/-! Canonical increasing word codes for finite subsets of a well-order. -/

namespace OAI.PartitionConsistency.InternalSortedFiniteSubsets

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteOrdinalTypes InternalWellOrderCodes InternalOrdinalPresentationUnique
open InternalWordCodes InternalPointwiseOperations InternalLeastCodes InternalEmbeddingOrdinals

variable {M : Type*} (E : M → M → Prop)

def SortedCode (w rel subset code : M) : Prop :=
  ∃ n forward inverse, E n w ∧ OrdinalPresentation E subset rel n forward ∧
    Realize E ![inverse, n, subset] (injection 0 1 2) ∧
    Realize E ![inverse, n, subset] (surjection 0 1 2) ∧
    (∀ i x, EdgeSpec E inverse i x ↔ E i n ∧ E x subset ∧ EdgeSpec E forward x i) ∧
    OrderedPairSpec E code n inverse

def sortedCode : Formula 4 :=
  .ex (.ex (.ex ((Formula.mem 4 0).conj ((ordinalPresentation 2 1 4 5).conj
    ((injection 6 4 2).conj ((surjection 6 4 2).conj
      ((Formula.all (Formula.all ((edge 6 7 8).iff ((Formula.mem 7 4).conj
        ((Formula.mem 8 2).conj (edge 5 8 7)))))).conj (orderedPair 3 4 6))))))))

theorem realize_sortedCode (w rel subset code : M) :
    Realize E (Fin.snoc (Fin.snoc ![w, rel] subset) code) sortedCode ↔ SortedCode E w rel subset code := by
  simp [sortedCode, SortedCode, Realize, realize_ordinalPresentation, realize_injection, realize_surjection,
    realize_edge, realize_orderedPair, iff_def]

/-- Finite subsets of an internally well-ordered set have canonical finite
increasing enumerations, including when the model's finite length is nonstandard. -/
theorem exists_unique_sortedCode (model : Models E ZF)
    {w carrier rel subset : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (order : WellOrderCode E carrier rel)
    (sub : ∀ x, E x subset → E x carrier)
    (finite : Realize E ![subset] finiteFormula) :
    ∃! code, SortedCode E w rel subset code := by
  have restricted : WellOrderCode E subset rel := ⟨
    fun x hx => order.irrefl x (sub x hx),
    fun x y z hx hy hz => order.trans x y z (sub x hx) (sub y hy) (sub z hz),
    fun x y hx hy => order.total x y (sub x hx) (sub y hy),
    fun s hs inhabited => order.minimum s (fun x hx => sub x (hs x hx)) inhabited⟩
  obtain ⟨n, forward, presentation⟩ := exists_ordinalPresentation E model restricted
  have nIn := finiteOrderType_mem_omega E model omegaSpec finite presentation
  obtain ⟨inverse, invInj, invSurj, invEdges⟩ :=
    exists_inverse_bijection E model presentation.injection presentation.surjection
  obtain ⟨code, codePair⟩ := orderedPair_exists E model n inverse
  refine ⟨code, ⟨n, forward, inverse, nIn, presentation, invInj, invSurj, invEdges, codePair⟩, ?_⟩
  intro other h
  obtain ⟨n', forward', inverse', _, pres', invInj', _, invEdges', otherPair⟩ := h
  have sameN := ordinalPresentation_unique E model pres' presentation
  have sameForward := ordinalPresentation_graph_unique E model pres' presentation
  subst n'
  subst forward'
  have invOn : Realize E ![inverse, n] (functionOn 0 1) :=
    ((realize_mapsTo E ![inverse, n, subset] 0 1 2).mp
      ((realize_injection E ![inverse, n, subset] 0 1 2).mp invInj).1).1
  have invOn' : Realize E ![inverse', n] (functionOn 0 1) :=
    ((realize_mapsTo E ![inverse', n, subset] 0 1 2).mp
      ((realize_injection E ![inverse', n, subset] 0 1 2).mp invInj').1).1
  have sameInverse := graph_eq_of_edges E model invOn' invOn fun i x => (invEdges' i x).trans (invEdges i x).symm
  subst inverse'
  exact orderedPair_unique E model otherPair codePair

/-- A single internal injection sends each finite subset to its uniquely
sorted finite word over the well-ordered carrier. -/
theorem exists_sortedCodeInjection (model : Models E ZF)
    {w carrier rel finiteSubsets words : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (order : WellOrderCode E carrier rel)
    (finiteSpec : ∀ s, E s finiteSubsets ↔ (∀ x, E x s → E x carrier) ∧ Realize E ![s] finiteFormula)
    (wordsSpec : Realize E ![words, w, carrier] (wordCodesSet 0 1 2)) :
    ∃ graph, Realize E ![graph, finiteSubsets, words] (injection 0 1 2) ∧
      ∀ subset code, EdgeSpec E graph subset code ↔ E subset finiteSubsets ∧ SortedCode E w rel subset code := by
  have total (subset : M) (hs : E subset finiteSubsets) : ∃! code,
      Realize E (Fin.snoc (Fin.snoc ![w, rel] subset) code) sortedCode := by
    obtain ⟨code, spec, unique⟩ := exists_unique_sortedCode E model omegaSpec order
      ((finiteSpec subset).mp hs).1 ((finiteSpec subset).mp hs).2
    exact ⟨code, (realize_sortedCode E w rel subset code).mpr spec,
      fun other h => unique other ((realize_sortedCode E w rel subset other).mp h)⟩
  obtain ⟨graph, on, raw⟩ := exists_functionGraph E model sortedCode ![w, rel] finiteSubsets total
  have edges (subset code : M) : EdgeSpec E graph subset code ↔ E subset finiteSubsets ∧ SortedCode E w rel subset code :=
    (realize_edge E ![graph, subset, code] 0 1 2).symm.trans
      ((raw subset code).trans (and_congr_right fun _ => realize_sortedCode E w rel subset code))
  have maps : Realize E ![graph, finiteSubsets, words] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![graph, finiteSubsets, words] 0 1 2).mpr ⟨on, ?_⟩
    intro subset code hs edge
    obtain ⟨_, n, forward, inverse, hn, pres, invInj, _, _, codePair⟩ := (edges subset code).mp edge
    have invMap := (realize_mapsTo E ![inverse, n, subset] 0 1 2).mp
      ((realize_injection E ![inverse, n, subset] 0 1 2).mp invInj).1
    have carrierMap : Realize E ![inverse, n, carrier] (mapsTo 0 1 2) :=
      (realize_mapsTo E ![inverse, n, carrier] 0 1 2).mpr
        ⟨invMap.1, fun i x hi edge => ((finiteSpec subset).mp hs).1 x (invMap.2 i x hi edge)⟩
    apply ((realize_wordCodesSet E ![words, w, carrier] 0 1 2).mp wordsSpec code).mpr
    exact (realize_wordCode E ![w, carrier, code] 0 1 2).mpr ⟨n, hn, inverse, carrierMap, codePair⟩
  have injective : Realize E ![graph, finiteSubsets, words] (injection 0 1 2) := by
    apply (realize_injection E ![graph, finiteSubsets, words] 0 1 2).mpr
    refine ⟨maps, ?_⟩
    intro s t code hs ht sc tc
    obtain ⟨_, n, f, g, hn, hp, gi, gs, gedges, sp⟩ := (edges s code).mp sc
    obtain ⟨_, n', f', g', hn', hp', gi', gs', gedges', tp⟩ := (edges t code).mp tc
    obtain ⟨sameN, sameG⟩ := orderedPair_injective E sp tp
    subst n'
    subst g'
    have surS := (realize_surjection E ![g, n, s] 0 1 2).mp gs
    have surT := (realize_surjection E ![g, n, t] 0 1 2).mp gs'
    have mapS := (realize_mapsTo E ![g, n, s] 0 1 2).mp surS.1
    have mapT := (realize_mapsTo E ![g, n, t] 0 1 2).mp surT.1
    apply model_extensionality E model
    intro x
    constructor
    · intro hx
      obtain ⟨i, hi, edge⟩ := surS.2 x hx
      exact mapT.2 i x hi edge
    · intro hx
      obtain ⟨i, hi, edge⟩ := surT.2 x hx
      exact mapS.2 i x hi edge
  exact ⟨graph, injective, edges⟩

/-- If finite words over a well-ordered carrier are well-orderable, then so
is its set of finite subsets. -/
theorem finiteSubsets_wellorderable_of_words (model : Models E ZF)
    {w carrier rel finiteSubsets words : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (order : WellOrderCode E carrier rel)
    (finiteSpec : ∀ s, E s finiteSubsets ↔ (∀ x, E x s → E x carrier) ∧ Realize E ![s] finiteFormula)
    (wordsSpec : Realize E ![words, w, carrier] (wordCodesSet 0 1 2))
    (wordsWellorderable : Realize E ![words] (wellorderable 0)) :
    Realize E ![finiteSubsets] (wellorderable 0) := by
  obtain ⟨graph, inject, _⟩ := exists_sortedCodeInjection E model omegaSpec order finiteSpec wordsSpec
  exact wellorderable_of_injects E model ⟨graph, inject⟩ wordsWellorderable

#print axioms finiteSubsets_wellorderable_of_words
#print axioms exists_sortedCodeInjection
#print axioms realize_sortedCode
#print axioms exists_unique_sortedCode

end OAI.PartitionConsistency.InternalSortedFiniteSubsets
