import InternalSignedWordGroup

/-!
# Generators of the internal signed-word group

The positive letter for each generator gives a reduced word of length one.
Replacement collects the resulting injective generator map in the model.
-/

namespace OAI.PartitionConsistency.InternalWordGenerators

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalSetOperations
open InternalWordCodes InternalWordOperations InternalWordReduction InternalReducedWords InternalWordFold InternalRewriteCongruence
open InternalSignedWordReduction InternalSignedWordGroup InternalGroupTable

variable {M : Type*} (E : M → M → Prop)

theorem no_append_to_emptyWord {w alphabet zero before letter : M}
    (empty : EmptyWord E w alphabet zero)
    (appended : Realize E ![before, letter, zero] (wordAppend 0 1 2)) : False := by
  obtain ⟨n, f, _, hn, pair, _⟩ := empty
  obtain ⟨k, g, m, h, _, next, pair', _, _⟩ :=
    (realize_wordAppend E ![before, letter, zero] 0 1 2).mp appended
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair pair'
  exact hn k ((next k).mpr (.inr rfl))

theorem singletonWord_reduced (model : Models E ZF)
    {w alphabet words inverse zero letter result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (empty : EmptyWord E w alphabet zero) (letterMem : E letter alphabet)
    (appended : Realize E ![zero, letter, result] (wordAppend 0 1 2)) :
    WordReduced E w alphabet inverse result := by
  have zeroMem := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec zero).mpr
    (emptyWord_is_wordCode E empty)
  have resultMem := wordAppend_mem E model omegaSpec wordsSpec zeroMem letterMem appended
  apply wordReduced_append_of_no_cancel E model omegaSpec wordsSpec
    (emptyWord_reduced E empty) resultMem appended
  rintro ⟨before, _, last, _, inEmpty, _⟩
  exact no_append_to_emptyWord E empty inEmpty

def generatorWord {n : ℕ} (tag zero generator result : Fin n) : Formula n :=
  rename ![tag, zero, generator, result]
    (.ex ((orderedPair 4 0 2).conj (wordAppend 1 4 3)) : Formula 4)

theorem realize_generatorWord {n : ℕ} (v : Fin n → M) (tag zero generator result : Fin n) :
    Realize E v (generatorWord tag zero generator result) ↔
      ∃ letter, OrderedPairSpec E letter (v tag) (v generator) ∧
        Realize E ![v zero, letter, v result] (wordAppend 0 1 2) := by
  simp [generatorWord, Realize, realize_orderedPair, realize_wordAppend, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

/-- Positive one-letter words form an injective internal map of generators. -/
theorem exists_generatorGraph_for_tag (model : Models E ZF)
    {generators w alphabet words inverse zero reduced tag right tags : M}
    (tagSpec : PairSpec E tags tag right)
    (cart : Realize E ![alphabet, tags, generators] (cartesian 0 1 2))
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (empty : EmptyWord E w alphabet zero)
    (members : ∀ word, E word reduced ↔ WordReduced E w alphabet inverse word) :
    ∃ graph, Realize E ![graph, generators, reduced] (mapsTo 0 1 2) ∧
      (∀ x y, EdgeSpec E graph x y ↔ E x generators ∧
        Realize E ![tag, zero, x, y] (generatorWord 0 1 2 3)) ∧
      ∀ x y word, EdgeSpec E graph x word → EdgeSpec E graph y word → x = y := by
  have inAlphabet {x letter : M} (hx : E x generators) (pair : OrderedPairSpec E letter tag x) :
      E letter alphabet :=
    ((realize_cartesian E ![alphabet, tags, generators] 0 1 2).mp cart letter).mpr
      ⟨tag, x, (tagSpec tag).mpr (.inl rfl), hx, pair⟩
  let φ : Formula 4 := generatorWord 0 1 2 3
  have meaning (x y : M) :
      Realize E (Fin.snoc (Fin.snoc ![tag, zero] x) y) φ ↔
        ∃ letter, OrderedPairSpec E letter tag x ∧
          Realize E ![zero, letter, y] (wordAppend 0 1 2) :=
    realize_generatorWord E _ 0 1 2 3
  have zeroCode := emptyWord_is_wordCode E empty
  have unique (x : M) (hx : E x generators) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![tag, zero] x) y) φ := by
    obtain ⟨letter, pair⟩ := orderedPair_exists E model tag x
    obtain ⟨y, append, uniq⟩ := existsUnique_wordAppend E model omegaSpec zeroCode (inAlphabet hx pair)
    refine ⟨y, (meaning x y).mpr ⟨letter, pair, append⟩, ?_⟩
    intro z hz
    obtain ⟨other, otherPair, otherAppend⟩ := (meaning x z).mp hz
    exact uniq z (orderedPair_unique E model otherPair pair ▸ otherAppend)
  obtain ⟨graph, domain, edges⟩ := exists_functionGraph E model φ ![tag, zero] generators unique
  have spec (x y : M) : EdgeSpec E graph x y ↔ E x generators ∧
      Realize E ![tag, zero, x, y] (generatorWord 0 1 2 3) := by
    exact ((realize_edge E ![graph, x, y] 0 1 2).symm.trans (edges x y)).trans
      (and_congr_right fun _ => (meaning x y).trans (realize_generatorWord E ![tag, zero, x, y] 0 1 2 3).symm)
  refine ⟨graph, (realize_mapsTo E _ 0 1 2).mpr ⟨domain, ?_⟩, spec, ?_⟩
  · intro x y hx hEdge
    obtain ⟨letter, pair, append⟩ := (realize_generatorWord E ![tag, zero, x, y] 0 1 2 3).mp
      ((spec x y).mp hEdge).2
    exact (members y).mpr (singletonWord_reduced E model omegaSpec wordsSpec empty (inAlphabet hx pair) append)
  · intro x y word gx gy
    obtain ⟨a, pa, ha⟩ := (realize_generatorWord E ![tag, zero, x, word] 0 1 2 3).mp
      ((spec x word).mp gx).2
    obtain ⟨b, pb, hb⟩ := (realize_generatorWord E ![tag, zero, y, word] 0 1 2 3).mp
      ((spec y word).mp gy).2
    obtain ⟨_, eq⟩ := last_append_unique E model zeroCode zeroCode ha hb
    exact (orderedPair_injective E pa (eq.symm ▸ pb)).2

/-- The positive tag supplied by a signed alphabet gives an injective generator graph. -/
theorem exists_generatorGraph (model : Models E ZF)
    {generators w alphabet words inverse zero reduced : M}
    (signed : SignedAlphabet E alphabet inverse generators)
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (empty : EmptyWord E w alphabet zero)
    (members : ∀ word, E word reduced ↔ WordReduced E w alphabet inverse word) :
    ∃ tag graph, Realize E ![graph, generators, reduced] (mapsTo 0 1 2) ∧
      (∀ x y, EdgeSpec E graph x y ↔ E x generators ∧
        Realize E ![tag, zero, x, y] (generatorWord 0 1 2 3)) ∧
      ∀ x y word, EdgeSpec E graph x word → EdgeSpec E graph y word → x = y := by
  obtain ⟨tag, right, tags, _, tagSpec, cart, _, _⟩ := signed
  obtain ⟨graph, spec, edges, injective⟩ :=
    exists_generatorGraph_for_tag E model tagSpec cart omegaSpec wordsSpec empty members
  exact ⟨tag, graph, spec, edges, injective⟩

/-- Each internal set injects into its internal group of reduced signed words. -/
theorem exists_signedWordGroup_with_generators (model : Models E ZF) (generators : M) :
    ∃ alphabet inverse w words reduced square op zero tag graph,
      SignedAlphabet E alphabet inverse generators ∧ Realize E ![w] (omega 0) ∧
      Realize E ![words, w, alphabet] (wordCodesSet 0 1 2) ∧ EmptyWord E w alphabet zero ∧
      (∀ x, E x reduced ↔ WordReduced E w alphabet inverse x) ∧
      Realize E ![reduced, square, op, zero] (groupTable 0 1 2 3) ∧
      (∀ a b r, StepValue E op a b r ↔ E a reduced ∧ E b reduced ∧
        InternalReducedProduct.ReducedProduct E w alphabet words inverse a b r) ∧
      Realize E ![graph, generators, reduced] (mapsTo 0 1 2) ∧
      (∀ x y, EdgeSpec E graph x y ↔ E x generators ∧
        Realize E ![tag, zero, x, y] (generatorWord 0 1 2 3)) ∧
      ∀ x y word, EdgeSpec E graph x word → EdgeSpec E graph y word → x = y := by
  obtain ⟨alphabet, inverse, w, words, reduced, square, op, zero, signed, omegaSpec, wordsSpec,
    empty, members, group, products⟩ := exists_signedWordGroup E model generators
  obtain ⟨tag, graph, maps, edges, injective⟩ :=
    exists_generatorGraph E model signed omegaSpec wordsSpec empty members
  exact ⟨alphabet, inverse, w, words, reduced, square, op, zero, tag, graph, signed, omegaSpec,
    wordsSpec, empty, members, group, products, maps, edges, injective⟩

end OAI.PartitionConsistency.InternalWordGenerators
