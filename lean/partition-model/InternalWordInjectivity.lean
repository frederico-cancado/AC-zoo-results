import InternalWordConcatenationRange
import InternalEnumerationReordering

/-! Injective internal words and appending a fresh letter. -/

namespace OAI.PartitionConsistency.InternalWordInjectivity

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordConcatenation
open InternalFiniteSets InternalWordConcatenationRange InternalIndexedChainInvariant InternalEnumerationReordering
open InternalOrdinalBounds InternalOrdinalOrder InternalOmegaBounds

variable {M : Type*} (E : M → M → Prop)

def WordInjective (w alphabet code : M) : Prop :=
  ∃ n word, E n w ∧ Realize E ![word, n, alphabet] (injection 0 1 2) ∧ OrderedPairSpec E code n word

def wordInjective {n : ℕ} (w alphabet code : Fin n) : Formula n :=
  rename ![w, alphabet, code] (.ex (.ex ((Formula.mem 3 0).conj
    ((injection 4 3 1).conj (orderedPair 2 3 4)))) : Formula 3)

theorem realize_wordInjective {n : ℕ} (v : Fin n → M) (w alphabet code : Fin n) :
    Realize E v (wordInjective w alphabet code) ↔ WordInjective E (v w) (v alphabet) (v code) := by
  simp [wordInjective, WordInjective, Realize, realize_injection, realize_orderedPair,
    Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

/-- Appending a fresh letter to an injective internal word keeps it injective. -/
theorem wordAppend_injective (model : Models E ZF) {w alphabet before letter after : M}
    (omegaSpec : Realize E ![w] (omega 0)) (oldInj : WordInjective E w alphabet before)
    (letterIn : E letter alphabet) (fresh : ¬ WordOccurs E before letter)
    (append : Realize E ![before, letter, after] (wordAppend 0 1 2)) :
    WordInjective E w alphabet after := by
  obtain ⟨n, f, hn, fInj, pair⟩ := oldInj
  obtain ⟨n', f', k, g, pair', succ, pairAfter, on, edges⟩ :=
    (realize_wordAppend E ![before, letter, after] 0 1 2).mp append
  obtain ⟨en, ef⟩ := orderedPair_injective E pair' pair
  subst n'
  subst f'
  obtain ⟨k', hk, succ'⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 n hn
  have eq := successor_unique E model succ succ'
  subst k'
  have info := (realize_injection E ![f, n, alphabet] 0 1 2).mp fInj
  have map := (realize_mapsTo E ![f, n, alphabet] 0 1 2).mp info.1
  have newMap : Realize E ![g, k, alphabet] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![g, k, alphabet] 0 1 2).mpr ⟨on, ?_⟩
    intro i a hi edge
    rcases (edges i a).mp edge with ⟨old, oldEdge⟩ | ⟨_, eq⟩
    · exact map.2 i a old oldEdge
    · exact eq.symm ▸ letterIn
  have injective : Realize E ![g, k, alphabet] (injection 0 1 2) := by
    refine (realize_injection E ![g, k, alphabet] 0 1 2).mpr ⟨newMap, ?_⟩
    intro i j a hi hj ei ej
    rcases (edges i a).mp ei with ⟨inI, oldI⟩ | ⟨eqI, eqA⟩
    · rcases (edges j a).mp ej with ⟨inJ, oldJ⟩ | ⟨eqJ, eqA⟩
      · exact info.2 i j a inI inJ oldI oldJ
      · subst a
        exact (fresh ⟨n, f, i, pair, inI, oldI⟩).elim
    · rcases (edges j a).mp ej with ⟨inJ, oldJ⟩ | ⟨eqJ, _⟩
      · subst a
        exact (fresh ⟨n, f, j, pair, inJ, oldJ⟩).elim
      · exact eqI.trans eqJ.symm
  exact ⟨k, g, hk, injective, pairAfter⟩

/-- Concatenation of two injective internal words with disjoint letter
ranges is injective. -/
theorem wordConcatenation_injective (model : Models E ZF)
    {w alphabet words left right result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (leftInj : WordInjective E w alphabet left) (rightInj : WordInjective E w alphabet right)
    (disjoint : ∀ letter, WordOccurs E left letter → WordOccurs E right letter → False)
    (concat : WordConcatenation E w alphabet words left right result) : WordInjective E w alphabet result := by
  obtain ⟨product, op, appendSpec, fold⟩ := concat
  obtain ⟨n, f, trace, run, rightPair, endEdge⟩ := fold
  obtain ⟨n', f', domain, hn, pair, wordMap, runOn⟩ := run
  obtain ⟨eqN, eqF⟩ := orderedPair_injective E pair rightPair
  subst n'
  subst f'
  obtain ⟨rightN, rightF, _, rightInfo, rightPair'⟩ := rightInj
  obtain ⟨eqN, eqF⟩ := orderedPair_injective E rightPair' rightPair
  subst rightN
  subst rightF
  have rightInfo := (realize_injection E ![f, n, alphabet] 0 1 2).mp rightInfo
  obtain ⟨domain', domainIn, successor⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 n hn
  have eqDomain := successor_unique E model runOn.1 successor
  subst domain'
  obtain ⟨empty, _, emptySpec⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.1
  have traceInfo := (realize_mapsTo E ![trace, domain, words] 0 1 2).mp runOn.2.1
  have wordInfo := (realize_mapsTo E ![f, n, alphabet] 0 1 2).mp wordMap
  have ordN := ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) hn
  let params : Fin 4 → M := ![w, alphabet, left, f]
  let p : Formula 6 := (wordInjective 0 1 5).conj (.all ((wordOccurs 5 6).iff
    ((wordOccurs 2 6).disj (.ex ((Formula.mem 7 4).conj (edge 3 7 6))))))
  have meaning (i code : M) : Realize E (Fin.snoc (Fin.snoc params i) code) p ↔
      WordInjective E w alphabet code ∧ ∀ a, (WordOccurs E code a ↔
        WordOccurs E left a ∨ ∃ j, E j i ∧ EdgeSpec E f j a) := by
    simp [p, params, Realize, realize_wordInjective, realize_wordOccurs, realize_edge, iff_def,
      Fin.snoc, Fin.castLT, Fin.castPred]
  have initial : Realize E (Fin.snoc (Fin.snoc params empty) left) p := by
    apply (meaning empty left).mpr
    refine ⟨leftInj, ?_⟩
    intro a
    constructor
    · intro h; exact .inl h
    · rintro (h | ⟨j, hj, _⟩)
      · exact h
      · exact (emptySpec j hj).elim
  have preserved := finiteChain_indexedInvariant E model omegaSpec emptySpec domainIn traceInfo.1
    (fun _ => runOn.2.2.1 empty emptySpec) p params initial (by
      intro i j old new hi hj next oldEdge newEdge oldProp
      have iInJ : E i j := (next i).mpr (.inr rfl)
      have iInN : E i n := by
        rcases (runOn.1 j).mp hj with jIn | eq
        · exact ordinal_transitive E ordN jIn iInJ
        · exact eq ▸ iInJ
      obtain ⟨letter, letterEdge, unique⟩ := ((realize_functionOn E ![f, n] 0 1).mp wordInfo.1).2 i iInN
      have letterIn := wordInfo.2 i letter iInN letterEdge
      have step := runOn.2.2.2 i j old letter new iInN next oldEdge letterEdge newEdge
      obtain ⟨pair, pairSpec, edge⟩ := step
      obtain ⟨_, old', letter', pair', append⟩ := (appendSpec.2.2 pair new).mp edge
      obtain ⟨eo, el⟩ := orderedPair_injective E pair' pairSpec
      subst old'
      subst letter'
      obtain ⟨oldInj, oldRange⟩ := (meaning i old).mp oldProp
      have fresh : ¬ WordOccurs E old letter := by
        intro oldOccurs
        rcases (oldRange letter).mp oldOccurs with leftOccurs | ⟨k, ki, kl⟩
        · exact disjoint letter leftOccurs ⟨n, f, i, rightPair, iInN, letterEdge⟩
        · have kInN := ordinal_transitive E ordN iInN ki
          have same := rightInfo.2 k i letter kInN iInN kl letterEdge
          subst k
          exact mem_irrefl E model i ki
      apply (meaning j new).mpr
      refine ⟨wordAppend_injective E model omegaSpec oldInj letterIn fresh append, ?_⟩
      intro a
      have added := wordAppend_occurs E append (target := a)
      constructor
      · intro occurs
        rcases added.mp occurs with oldOccurs | eq
        · rcases (oldRange a).mp oldOccurs with leftOccurs | ⟨k, ki, kl⟩
          · exact .inl leftOccurs
          · exact .inr ⟨k, (next k).mpr (.inl ki), kl⟩
        · subst a
          exact .inr ⟨i, iInJ, letterEdge⟩
      · rintro (leftOccurs | ⟨k, kj, kl⟩)
        · exact added.mpr (.inl ((oldRange a).mpr (.inl leftOccurs)))
        · rcases (next k).mp kj with ki | eq
          · exact added.mpr (.inl ((oldRange a).mpr (.inr ⟨k, ki, kl⟩)))
          · subst k
            have same := (unique a kl).trans (unique letter letterEdge).symm
            exact added.mpr (.inr same))
  have nIn := (runOn.1 n).mpr (.inr rfl)
  exact ((meaning n result).mp (preserved n nIn result endEdge)).1

/-- An injective target word whose letters are exactly the union of two
disjoint injective input ranges is a reordering of their concatenation. -/
theorem wordConcatenation_reordering_of_range (model : Models E ZF)
    {w alphabet words left right result target : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (leftInj : WordInjective E w alphabet left) (rightInj : WordInjective E w alphabet right)
    (targetInj : WordInjective E w alphabet target)
    (disjoint : ∀ letter, WordOccurs E left letter → WordOccurs E right letter → False)
    (concat : WordConcatenation E w alphabet words left right result)
    (targetRange : ∀ letter, WordOccurs E target letter ↔ WordOccurs E left letter ∨ WordOccurs E right letter) :
    WordReordering E w alphabet result target := by
  have resultInj := wordConcatenation_injective E model omegaSpec leftInj rightInj disjoint concat
  obtain ⟨n, f, hn, fInj, resultPair⟩ := resultInj
  obtain ⟨m, g, hm, gInj, targetPair⟩ := targetInj
  have occursResult (letter : M) : WordOccurs E result letter ↔ ∃ i, E i n ∧ EdgeSpec E f i letter := by
    constructor
    · rintro ⟨n', f', i, p, hi, edge⟩
      obtain ⟨en, ef⟩ := orderedPair_injective E p resultPair
      subst n'
      subst f'
      exact ⟨i, hi, edge⟩
    · rintro ⟨i, hi, edge⟩
      exact ⟨n, f, i, resultPair, hi, edge⟩
  have occursTarget (letter : M) : WordOccurs E target letter ↔ ∃ i, E i m ∧ EdgeSpec E g i letter := by
    constructor
    · rintro ⟨m', g', i, p, hi, edge⟩
      obtain ⟨em, eg⟩ := orderedPair_injective E p targetPair
      subst m'
      subst g'
      exact ⟨i, hi, edge⟩
    · rintro ⟨i, hi, edge⟩
      exact ⟨m, g, i, targetPair, hi, edge⟩
  apply wordReordering_of_sameRange E model hn hm resultPair targetPair fInj gInj
  intro letter
  exact (occursResult letter).symm.trans
    ((wordConcatenation_occurs E model omegaSpec concat letter).trans
      ((targetRange letter).symm.trans (occursTarget letter)))

#print axioms wordConcatenation_reordering_of_range

#print axioms wordConcatenation_injective

#print axioms wordAppend_injective

end OAI.PartitionConsistency.InternalWordInjectivity
