import InternalPrefixTracker
import InternalZeroWordFold

/-! A finite injectively tagged list contributes one at its target tag and
zero when the target does not occur. -/

namespace OAI.PartitionConsistency.InternalOneHotFold

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalOmegaBounds InternalOrdinalBounds InternalOrdinalOrder
open InternalWordCodes InternalWordFold InternalWordInduction InternalGroupTable InternalPrefixTracker InternalZeroWordFold

variable {M : Type*} (E : M → M → Prop)

/-- Fold a 0–1 word whose one positions are determined by an injective tag
map. The conclusion is valid for the model's own finite lengths. -/
theorem oneHotFold_value (model : Models E ZF)
    {w n domain scalars square add zero one tags word code result target : M}
    (hOmega : Realize E ![w] (omega 0)) (hn : E n w)
    (group : GroupTable E scalars square add zero) (oneIn : E one scalars)
    (tagInj : Realize E ![tags, n, domain] (injection 0 1 2))
    (wordMap : Realize E ![word, n, scalars] (mapsTo 0 1 2))
    (codePair : OrderedPairSpec E code n word)
    (letterValue : ∀ i tag value, E i n → EdgeSpec E tags i tag → EdgeSpec E word i value →
      (tag = target → value = one) ∧ (tag ≠ target → value = zero))
    (fold : WordFold E w scalars add scalars zero code result) :
    (HasTag E tags target n → result = one) ∧ (¬ HasTag E tags target n → result = zero) := by
  classical
  let constant : Formula 3 := Formula.equal 2 0
  obtain ⟨coefficients, coefficientGraph, coefficientEdges⟩ := exists_functionGraph E model constant ![one] n (by
    intro i _
    exact ⟨one, rfl, fun value h => h⟩)
  have coefficientSpec (i value : M) : EdgeSpec E coefficients i value ↔ E i n ∧ value = one := by
    have meaning : Realize E (Fin.snoc (Fin.snoc ![one] i) value) constant ↔ value = one := by rfl
    exact (realize_edge E ![coefficients, i, value] 0 1 2).symm.trans
      ((coefficientEdges i value).trans (and_congr_right fun _ => meaning))
  have coefficientMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mpr
      ⟨coefficientGraph, fun i value _ edge => ((coefficientSpec i value).mp edge).2.symm ▸ oneIn⟩
  obtain ⟨k, _, succK⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 n hn
  obtain ⟨tracker, trackerMap, trackerSpec⟩ := exists_prefixTracker E model hOmega hn succK tagInj coefficientMap group.1
  have tagsInfo := (realize_mapsTo E ![tags, n, domain] 0 1 2).mp
    ((realize_injection E ![tags, n, domain] 0 1 2).mp tagInj).1
  have tagsTotal := ((realize_functionOn E ![tags, n] 0 1).mp tagsInfo.1).2
  have trackerInfo := (realize_mapsTo E ![tracker, k, scalars] 0 1 2).mp trackerMap
  have ordN := ordinal_of_mem E model (omega_is_ordinal E model hOmega) hn
  have nextInK (i next : M) (hi : E i n) (succ : SuccessorSpec E next i) : E next k := by
    have ordI := ordinal_of_mem E model ordN hi
    have ordNext := ordinal_successor E model ordI succ
    have sub (x : M) (hx : E x next) : E x n := by
      rcases (succ x).mp hx with h | eq
      · exact ordinal_transitive E ordN hi h
      · exact eq.symm ▸ hi
    rcases ordinal_eq_or_mem_of_subset E model ordNext ordN sub with eq | lt
    · exact (succK next).mpr (.inr eq)
    · exact (succK next).mpr (.inl lt)
  have run : RunOn E add scalars zero n word k tracker := by
    refine ⟨succK, trackerMap, ?_, ?_⟩
    · intro empty emptySpec
      have emptyIn : E empty k := by
        obtain ⟨z, zw, hz⟩ := ((realize_omega E ![w] 0).mp hOmega).1.1
        have eq : empty = z := model_extensionality E model
          (fun x => ⟨fun h => (emptySpec x h).elim, fun h => (hz x h).elim⟩)
        have emptyW : E empty w := eq.symm ▸ zw
        have emptyOrd := ordinal_of_mem E model (omega_is_ordinal E model hOmega) emptyW
        have sub : ∀ x, E x empty → E x n := fun x hx => (emptySpec x hx).elim
        rcases ordinal_eq_or_mem_of_subset E model emptyOrd ordN sub with same | before
        · exact (succK empty).mpr (.inr same)
        · exact (succK empty).mpr (.inl before)
      have noTag : ¬ HasTag E tags target empty := by
        rintro ⟨i, hi, _⟩
        exact emptySpec i hi
      exact (trackerSpec empty zero).mpr ⟨emptyIn, .inr ⟨noTag, rfl⟩⟩
    · intro i next old letter new hi succ oldEdge letterEdge newEdge
      have nextIn := nextInK i next hi succ
      have iIn : E i k := (succK i).mpr (.inl hi)
      obtain ⟨tag, tagEdge, _⟩ := tagsTotal i hi
      by_cases eq : tag = target
      · subst tag
        have changes := tracker_hit E model hOmega hn succK tagInj trackerSpec hi nextIn succ tagEdge
          ((coefficientSpec i one).mpr ⟨hi, rfl⟩)
        obtain ⟨_, _, oldUnique⟩ := ((realize_functionOn E ![tracker, k] 0 1).mp trackerInfo.1).2 i iIn
        obtain ⟨_, _, newUnique⟩ := ((realize_functionOn E ![tracker, k] 0 1).mp trackerInfo.1).2 next nextIn
        have oldEq := (oldUnique old oldEdge).trans (oldUnique zero changes.1).symm
        have newEq := (newUnique new newEdge).trans (newUnique one changes.2).symm
        have letterEq := (letterValue i target letter hi tagEdge letterEdge).1 rfl
        subst old
        subst new
        subst letter
        exact (group.2.2.2.2.1 one oneIn).1
      · have prefixSub : ∀ j, E j i → E j n := fun j hj => ordinal_transitive E ordN hi hj
        have same := tracker_miss E tagInj coefficientMap trackerSpec prefixSub hi succ tagEdge eq oldEdge newEdge
        have oldIn := trackerInfo.2 i old iIn oldEdge
        have letterEq := (letterValue i tag letter hi tagEdge letterEdge).2 eq
        subst new
        subst letter
        exact (group.2.2.2.2.1 old oldIn).2
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp group.2.1)
  have codeSpec := (realize_wordCode E ![w, scalars, code] 0 1 2).mpr ⟨n, hn, word, wordMap, codePair⟩
  obtain ⟨_, _, unique⟩ := existsUnique_wordFold E model hOmega cart group.2.2.1 group.1 codeSpec
  have inK : E n k := (succK n).mpr (.inr rfl)
  constructor
  · intro ⟨i, hi, tag⟩
    have trackerEdge := (trackerSpec n one).mpr ⟨inK, .inl ⟨i, hi, tag, (coefficientSpec i one).mpr ⟨hi, rfl⟩⟩⟩
    have trackerFold : WordFold E w scalars add scalars zero code one :=
      ⟨n, word, tracker, ⟨n, word, k, hn, codePair, wordMap, run⟩, codePair, trackerEdge⟩
    exact (unique result ⟨wordFold_result_mem E fold, (realize_wordFold E _ 0 1 2 3 4 5 6).mpr fold⟩).trans
      (unique one ⟨oneIn, (realize_wordFold E _ 0 1 2 3 4 5 6).mpr trackerFold⟩).symm
  · intro noTag
    have trackerEdge := (trackerSpec n zero).mpr ⟨inK, .inr ⟨noTag, rfl⟩⟩
    have trackerFold : WordFold E w scalars add scalars zero code zero :=
      ⟨n, word, tracker, ⟨n, word, k, hn, codePair, wordMap, run⟩, codePair, trackerEdge⟩
    exact (unique result ⟨wordFold_result_mem E fold, (realize_wordFold E _ 0 1 2 3 4 5 6).mpr fold⟩).trans
      (unique zero ⟨group.1, (realize_wordFold E _ 0 1 2 3 4 5 6).mpr trackerFold⟩).symm

#print axioms oneHotFold_value

end OAI.PartitionConsistency.InternalOneHotFold
