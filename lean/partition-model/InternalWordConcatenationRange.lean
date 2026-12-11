import InternalIndexedChainInvariant
import InternalWordConcatenation

/-! Track the letters occurring in internally finite word concatenations. -/

namespace OAI.PartitionConsistency.InternalWordConcatenationRange

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordConcatenation
open InternalOrdinalBounds InternalOrdinalOrder InternalOmegaBounds InternalIndexedChainInvariant

variable {M : Type*} (E : M → M → Prop)

def WordOccurs (code letter : M) : Prop := ∃ n word i, OrderedPairSpec E code n word ∧ E i n ∧ EdgeSpec E word i letter

def wordOccurs {n : ℕ} (code letter : Fin n) : Formula n :=
  rename ![code, letter] (.ex (.ex (.ex ((orderedPair 0 2 3).conj ((Formula.mem 4 2).conj (edge 3 4 1))))) : Formula 2)

theorem realize_wordOccurs {n : ℕ} (v : Fin n → M) (code letter : Fin n) :
    Realize E v (wordOccurs code letter) ↔ WordOccurs E (v code) (v letter) := by
  simp [wordOccurs, WordOccurs, Realize, realize_orderedPair, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castLT, Fin.castPred]

/-- A letter occurs in an appended word exactly when it was already present
or is the appended letter. -/
theorem wordAppend_occurs {before letter after target : M}
    (append : Realize E ![before, letter, after] (wordAppend 0 1 2)) :
    WordOccurs E after target ↔ WordOccurs E before target ∨ target = letter := by
  obtain ⟨n, f, k, g, pair, succ, pair', on, edges⟩ :=
    (realize_wordAppend E ![before, letter, after] 0 1 2).mp append
  constructor
  · rintro ⟨m, h, i, pairH, _, edge⟩
    obtain ⟨em, eh⟩ := orderedPair_injective E pairH pair'
    subst m
    subst h
    rcases (edges i target).mp edge with ⟨inN, oldEdge⟩ | ⟨_, eq⟩
    · exact .inl ⟨n, f, i, pair, inN, oldEdge⟩
    · exact .inr eq
  · rintro (⟨m, h, i, pairH, inN, edge⟩ | eq)
    · obtain ⟨em, eh⟩ := orderedPair_injective E pairH pair
      subst m
      subst h
      exact ⟨k, g, i, pair', (succ i).mpr (.inl inN), (edges i target).mpr (.inl ⟨inN, edge⟩)⟩
    · subst target
      exact ⟨k, g, n, pair', (succ n).mpr (.inr rfl), (edges n letter).mpr (.inr ⟨rfl, rfl⟩)⟩

/-- The set of letters appearing in a concatenation is the union of the
sets of letters in its two inputs. -/
theorem wordConcatenation_occurs (model : Models E ZF)
    {w alphabet words left right result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (concat : WordConcatenation E w alphabet words left right result) (target : M) :
    WordOccurs E result target ↔ WordOccurs E left target ∨ WordOccurs E right target := by
  obtain ⟨product, op, appendSpec, fold⟩ := concat
  obtain ⟨n, f, trace, run, rightPair, endEdge⟩ := fold
  obtain ⟨n', f', domain, hn, pair, wordMap, runOn⟩ := run
  obtain ⟨eqN, eqF⟩ := orderedPair_injective E pair rightPair
  subst n'
  subst f'
  obtain ⟨domain', domainIn, successor⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 n hn
  have eqDomain := successor_unique E model runOn.1 successor
  subst domain'
  obtain ⟨empty, _, emptySpec⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.1
  have traceInfo := (realize_mapsTo E ![trace, domain, words] 0 1 2).mp runOn.2.1
  have wordInfo := (realize_mapsTo E ![f, n, alphabet] 0 1 2).mp wordMap
  have ordN := ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) hn
  let params : Fin 3 → M := ![left, f, target]
  let p : Formula 5 := (wordOccurs 4 2).iff
    ((wordOccurs 0 2).disj (.ex ((Formula.mem 5 3).conj (edge 1 5 2))))
  have meaning (i code : M) : Realize E (Fin.snoc (Fin.snoc params i) code) p ↔
      (WordOccurs E code target ↔ WordOccurs E left target ∨ ∃ j, E j i ∧ EdgeSpec E f j target) := by
    simp [p, params, Realize, realize_wordOccurs, realize_edge, iff_def, Fin.snoc, Fin.castLT, Fin.castPred]
  have initial : Realize E (Fin.snoc (Fin.snoc params empty) left) p := by
    apply (meaning empty left).mpr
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
      have step := runOn.2.2.2 i j old letter new iInN next oldEdge letterEdge newEdge
      obtain ⟨pair, pairSpec, edge⟩ := step
      obtain ⟨_, old', letter', pair', append⟩ := (appendSpec.2.2 pair new).mp edge
      obtain ⟨eo, el⟩ := orderedPair_injective E pair' pairSpec
      subst old'
      subst letter'
      have added := wordAppend_occurs E append (target := target)
      have oldMeaning := (meaning i old).mp oldProp
      apply (meaning j new).mpr
      constructor
      · intro occurs
        rcases added.mp occurs with oldOccurs | eq
        · rcases oldMeaning.mp oldOccurs with leftOccurs | ⟨k, ki, kl⟩
          · exact .inl leftOccurs
          · exact .inr ⟨k, (next k).mpr (.inl ki), kl⟩
        · subst target
          exact .inr ⟨i, iInJ, letterEdge⟩
      · rintro (leftOccurs | ⟨k, kj, kl⟩)
        · exact added.mpr (.inl (oldMeaning.mpr (.inl leftOccurs)))
        · rcases (next k).mp kj with ki | eq
          · exact added.mpr (.inl (oldMeaning.mpr (.inr ⟨k, ki, kl⟩)))
          · subst k
            have same := (unique target kl).trans (unique letter letterEdge).symm
            exact added.mpr (.inr same))
  have nIn := (runOn.1 n).mpr (.inr rfl)
  have final := (meaning n result).mp (preserved n nIn result endEdge)
  have rightMeaning : WordOccurs E right target ↔ ∃ j, E j n ∧ EdgeSpec E f j target := by
    constructor
    · rintro ⟨m, g, j, pg, hj, edge⟩
      obtain ⟨em, eg⟩ := orderedPair_injective E pg rightPair
      subst m
      subst g
      exact ⟨j, hj, edge⟩
    · rintro ⟨j, hj, edge⟩
      exact ⟨n, f, j, rightPair, hj, edge⟩
  exact final.trans (or_congr Iff.rfl rightMeaning.symm)

#print axioms wordConcatenation_occurs

end OAI.PartitionConsistency.InternalWordConcatenationRange
