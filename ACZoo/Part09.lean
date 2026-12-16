module

public import ACZoo.Part05
public import ACZoo.Part06
public import ACZoo.Part07
public import ACZoo.Part08
public import Mathlib.Algebra.Field.MinimalAxioms

@[expose] public section

/- InternalPrefixTracker · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Tracking one tagged coefficient through internal finite prefixes

For an internal injection of finite positions to tags and a coefficient
function, the tracker records zero until the target tag appears and then
records its unique coefficient. All prefixes are the model's own ordinals.
-/

namespace OAI.PartitionConsistency.InternalPrefixTracker

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalOmegaBounds InternalOrdinalOrder InternalOrdinalBounds

variable {M : Type*} (E : M → M → Prop)

def Seen (tags coefficients target segment value : M) : Prop :=
  ∃ i, E i segment ∧ EdgeSpec E tags i target ∧ EdgeSpec E coefficients i value

def HasTag (tags target segment : M) : Prop := ∃ i, E i segment ∧ EdgeSpec E tags i target

def TrackerValue (tags coefficients target zero segment value : M) : Prop :=
  Seen E tags coefficients target segment value ∨ (¬ HasTag E tags target segment ∧ value = zero)

def trackerValue : Formula 6 :=
  (Formula.ex ((Formula.mem 6 4).conj ((edge 0 6 2).conj (edge 1 6 5)))).disj
    (((Formula.ex ((Formula.mem 6 4).conj (edge 0 6 2))).neg).conj (Formula.equal 5 3))

private theorem realize_trackerValue (tags coefficients target zero segment value : M) :
    Realize E (Fin.snoc (Fin.snoc ![tags, coefficients, target, zero] segment) value) trackerValue ↔
      TrackerValue E tags coefficients target zero segment value := by
  simp only [trackerValue, TrackerValue, Seen, HasTag, Realize, realize_edge]
  rfl

/-- A total internal tracker exists on all prefixes through the length of an
injectively tagged internal finite list. -/
theorem exists_prefixTracker (model : Models E ZF)
    {w n k tags tagSet coefficients scalars target zero : M}
    (omegaW : Realize E ![w] (omega 0)) (hn : E n w) (succK : SuccessorSpec E k n)
    (tagInj : Realize E ![tags, n, tagSet] (injection 0 1 2))
    (coefficientMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2))
    (zeroIn : E zero scalars) :
    ∃ tracker, Realize E ![tracker, k, scalars] (mapsTo 0 1 2) ∧
      ∀ segment value, EdgeSpec E tracker segment value ↔ E segment k ∧
        TrackerValue E tags coefficients target zero segment value := by
  classical
  have tagInfo := (realize_injection E ![tags, n, tagSet] 0 1 2).mp tagInj
  have coef := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coefficientMap
  have coefValues := ((realize_functionOn E ![coefficients, n] 0 1).mp coef.1).2
  have ordW := omega_is_ordinal E model omegaW
  have ordN := ordinal_of_mem E model ordW hn
  have prefixSub (segment : M) (hp : E segment k) : ∀ i, E i segment → E i n := by
    rcases (succK segment).mp hp with h | eq
    · exact fun i hi => ordinal_transitive E ordN h hi
    · exact fun i hi => eq ▸ hi
  have seenUnique (segment a b : M) (hp : E segment k)
      (ha : Seen E tags coefficients target segment a) (hb : Seen E tags coefficients target segment b) : a = b := by
    obtain ⟨i, hi, it, ia⟩ := ha
    obtain ⟨j, hj, jt, jb⟩ := hb
    have eq := tagInfo.2 i j target (prefixSub segment hp i hi) (prefixSub segment hp j hj) it jt
    subst j
    obtain ⟨_, _, unique⟩ := coefValues i (prefixSub segment hp i hi)
    exact (unique a ia).trans (unique b jb).symm
  have total (segment : M) (hp : E segment k) :
      ∃! value, Realize E (Fin.snoc (Fin.snoc ![tags, coefficients, target, zero] segment) value) trackerValue := by
    by_cases has : HasTag E tags target segment
    · obtain ⟨i, hi, it⟩ := has
      obtain ⟨value, iv, _⟩ := coefValues i (prefixSub segment hp i hi)
      have seen : Seen E tags coefficients target segment value := ⟨i, hi, it, iv⟩
      refine ⟨value, (realize_trackerValue E tags coefficients target zero segment value).mpr (.inl seen), ?_⟩
      intro other h
      rcases (realize_trackerValue E tags coefficients target zero segment other).mp h with hs | hnone
      · exact seenUnique segment other value hp hs seen
      · exact (hnone.1 ⟨i, hi, it⟩).elim
    · refine ⟨zero, (realize_trackerValue E tags coefficients target zero segment zero).mpr (.inr ⟨has,rfl⟩), ?_⟩
      intro other h
      rcases (realize_trackerValue E tags coefficients target zero segment other).mp h with hs | hnone
      · obtain ⟨i, hi, it, _⟩ := hs
        exact (has ⟨i,hi,it⟩).elim
      · exact hnone.2
  obtain ⟨tracker, graph, edges⟩ :=
    exists_functionGraph E model trackerValue ![tags, coefficients, target, zero] k total
  have spec (segment value : M) : EdgeSpec E tracker segment value ↔ E segment k ∧
      TrackerValue E tags coefficients target zero segment value :=
    (realize_edge E ![tracker, segment, value] 0 1 2).symm.trans
      ((edges segment value).trans (and_congr_right fun _ => realize_trackerValue E tags coefficients target zero segment value))
  refine ⟨tracker, (realize_mapsTo E ![tracker, k, scalars] 0 1 2).mpr ⟨graph, ?_⟩, spec⟩
  intro segment value hp edge
  rcases ((spec segment value).mp edge).2 with seen | hnone
  · obtain ⟨i, hi, _, iv⟩ := seen
    exact coef.2 i value (prefixSub segment hp i hi) iv
  · exact hnone.2.symm ▸ zeroIn

/-- When the current tag is the target, it has not occurred earlier, so the
tracker changes from zero to that position's coefficient. -/
theorem tracker_hit (model : Models E ZF)
    {w n k tags tagSet coefficients target zero tracker i next coefficient : M}
    (omegaW : Realize E ![w] (omega 0)) (hn : E n w) (succK : SuccessorSpec E k n)
    (tagInj : Realize E ![tags, n, tagSet] (injection 0 1 2))
    (trackerSpec : ∀ segment value, EdgeSpec E tracker segment value ↔ E segment k ∧
      TrackerValue E tags coefficients target zero segment value)
    (hi : E i n) (nextIn : E next k) (succ : SuccessorSpec E next i)
    (hit : EdgeSpec E tags i target) (coef : EdgeSpec E coefficients i coefficient) :
    EdgeSpec E tracker i zero ∧ EdgeSpec E tracker next coefficient := by
  have ordN := ordinal_of_mem E model (omega_is_ordinal E model omegaW) hn
  have tagInfo := (realize_injection E ![tags, n, tagSet] 0 1 2).mp tagInj
  have noEarlier : ¬ HasTag E tags target i := by
    rintro ⟨j, hj, jt⟩
    have jn := ordinal_transitive E ordN hi hj
    have eq := tagInfo.2 j i target jn hi jt hit
    exact mem_irrefl E model i (eq ▸ hj)
  have iIn : E i k := (succK i).mpr (.inl hi)
  exact ⟨(trackerSpec i zero).mpr ⟨iIn, .inr ⟨noEarlier,rfl⟩⟩,
    (trackerSpec next coefficient).mpr ⟨nextIn, .inl ⟨i, (succ i).mpr (.inr rfl), hit, coef⟩⟩⟩

/-- Adding a position whose tag differs from the target leaves the tracker
value unchanged. -/
theorem tracker_miss
    {n k tags tagSet coefficients scalars target zero tracker i next tag old new : M}
    (tagInj : Realize E ![tags, n, tagSet] (injection 0 1 2))
    (coefficientMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2))
    (trackerSpec : ∀ segment value, EdgeSpec E tracker segment value ↔ E segment k ∧
      TrackerValue E tags coefficients target zero segment value)
    (prefixSub : ∀ j, E j i → E j n) (hi : E i n) (succ : SuccessorSpec E next i)
    (tagEdge : EdgeSpec E tags i tag) (different : tag ≠ target)
    (oldEdge : EdgeSpec E tracker i old) (newEdge : EdgeSpec E tracker next new) : old = new := by
  have tagInfo := (realize_injection E ![tags, n, tagSet] 0 1 2).mp tagInj
  have tagGraph := ((realize_mapsTo E ![tags, n, tagSet] 0 1 2).mp tagInfo.1).1
  have coefGraph := ((realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coefficientMap).1
  have notCurrent : ¬ EdgeSpec E tags i target := by
    intro hit
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagGraph).2 i hi
    exact different ((unique tag tagEdge).trans (unique target hit).symm)
  have seenOldToNew (c : M) : Seen E tags coefficients target i c → Seen E tags coefficients target next c := by
    rintro ⟨j, hj, jt, jc⟩
    exact ⟨j, (succ j).mpr (.inl hj), jt, jc⟩
  have seenNewToOld (c : M) : Seen E tags coefficients target next c → Seen E tags coefficients target i c := by
    rintro ⟨j, hj, jt, jc⟩
    rcases (succ j).mp hj with before | eq
    · exact ⟨j,before,jt,jc⟩
    · subst j
      exact (notCurrent jt).elim
  have hasOldToNew : HasTag E tags target i → HasTag E tags target next := by
    rintro ⟨j, hj, jt⟩
    exact ⟨j,(succ j).mpr (.inl hj),jt⟩
  have hasNewToOld : HasTag E tags target next → HasTag E tags target i := by
    rintro ⟨j, hj, jt⟩
    rcases (succ j).mp hj with before | eq
    · exact ⟨j,before,jt⟩
    · subst j
      exact (notCurrent jt).elim
  have compare (a b : M) (ha : Seen E tags coefficients target i a)
      (hb : Seen E tags coefficients target i b) : a = b := by
    obtain ⟨u, hu, ut, ua⟩ := ha
    obtain ⟨v, hv, vt, vb⟩ := hb
    have eq := tagInfo.2 u v target (prefixSub u hu) (prefixSub v hv) ut vt
    subst v
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp coefGraph).2 u (prefixSub u hu)
    exact (unique a ua).trans (unique b vb).symm
  rcases ((trackerSpec i old).mp oldEdge).2 with oldSeen | ⟨oldNone, oldEq⟩ <;>
    rcases ((trackerSpec next new).mp newEdge).2 with newSeen | ⟨newNone, newEq⟩
  · exact compare old new oldSeen (seenNewToOld new newSeen)
  · exact (newNone (hasOldToNew ⟨_, oldSeen.choose_spec.1, oldSeen.choose_spec.2.1⟩)).elim
  · exact (oldNone (hasNewToOld ⟨_, newSeen.choose_spec.1, newSeen.choose_spec.2.1⟩)).elim
  · exact oldEq.trans newEq.symm

end OAI.PartitionConsistency.InternalPrefixTracker

end

/- InternalOneHotFold · Frederico Cançado, CC BY 4.0. -/
section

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



end OAI.PartitionConsistency.InternalOneHotFold

end

/- InternalFieldBridge · Frederico Cançado, CC BY 4.0. -/
section

/-! From a field table in a model of ZF, construct an ordinary Lean field on
its external carrier. This is a metatheoretic interpretation, not an internal
ZF theorem asserting existence of bases. -/

namespace OAI.PartitionConsistency.InternalFieldBridge
open Formula SetLanguage InternalGraphs InternalSlices InternalWordFold
open InternalGroupTable InternalFunctionVectorSpace InternalFields

variable {M : Type*} (E : M → M → Prop) (model : Models E ZF)
variable {scalars square add mul zero one : M}
variable (field : FieldTable E scalars square add mul zero one)

abbrev Carrier := { x : M // E x scalars }

theorem cart (field : FieldTable E scalars square add mul zero one) : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
  (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
    ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)

noncomputable def op (f : M) (maps : Realize E ![f, square, scalars] (mapsTo 0 1 2))
    (a b : Carrier E (scalars := scalars)) : Carrier E (scalars := scalars) :=
  ⟨Classical.choose (existsUnique_stepValue E model (cart E field) maps a.property b.property),
   (Classical.choose_spec (existsUnique_stepValue E model (cart E field) maps a.property b.property)).1.1⟩

theorem op_spec (f : M) (maps : Realize E ![f, square, scalars] (mapsTo 0 1 2))
    (a b : Carrier E (scalars := scalars)) : StepValue E f a b (op E model field f maps a b) :=
  (Classical.choose_spec (existsUnique_stepValue E model (cart E field) maps a.property b.property)).1.2

theorem op_eq (f : M) (maps : Realize E ![f, square, scalars] (mapsTo 0 1 2))
    (a b r : Carrier E (scalars := scalars)) (h : StepValue E f a b r) :
    op E model field f maps a b = r := by
  apply Subtype.ext
  exact (Classical.choose_spec (existsUnique_stepValue E model (cart E field) maps a.property b.property)).2 r ⟨r.property, h⟩ |>.symm

noncomputable def addOp := op E model field add field.scalarLaws.addGroup.2.2.1
noncomputable def mulOp := op E model field mul field.scalarLaws.mulMap

def zeroEl : Carrier E (scalars := scalars) := ⟨zero, field.scalarLaws.addGroup.1⟩
def oneEl : Carrier E (scalars := scalars) := ⟨one, field.scalarLaws.oneIn⟩

noncomputable def negOp (a : Carrier E (scalars := scalars)) : Carrier E (scalars := scalars) :=
  ⟨Classical.choose (field.scalarLaws.addGroup.2.2.2.2.2 a a.property),
    (Classical.choose_spec (field.scalarLaws.addGroup.2.2.2.2.2 a a.property)).1⟩

theorem neg_spec (a : Carrier E (scalars := scalars)) :
    StepValue E add (negOp E field a) a zero :=
  (Classical.choose_spec (field.scalarLaws.addGroup.2.2.2.2.2 a a.property)).2.2

noncomputable def invOp (a : Carrier E (scalars := scalars)) : Carrier E (scalars := scalars) := by
  classical
  exact if h : a = zeroEl E field then zeroEl E field else
    ⟨Classical.choose (field.inverse a a.property (fun eq => h (Subtype.ext eq))),
      (Classical.choose_spec (field.inverse a a.property (fun eq => h (Subtype.ext eq)))).1⟩

theorem inv_spec (a : Carrier E (scalars := scalars)) (h : a ≠ zeroEl E field) :
    StepValue E mul a (invOp E field a) one := by
  simp only [invOp, dite_eq_right h]
  exact (Classical.choose_spec (field.inverse a a.property (fun eq => h (Subtype.ext eq)))).2

@[instance_reducible] noncomputable def fieldStructure : Field (Carrier E (scalars := scalars)) := by
  letI : Add (Carrier E (scalars := scalars)) := ⟨addOp E model field⟩
  letI : Mul (Carrier E (scalars := scalars)) := ⟨mulOp E model field⟩
  letI : Zero (Carrier E (scalars := scalars)) := ⟨zeroEl E field⟩
  letI : One (Carrier E (scalars := scalars)) := ⟨oneEl E field⟩
  letI : Neg (Carrier E (scalars := scalars)) := ⟨negOp E field⟩
  letI : Inv (Carrier E (scalars := scalars)) := ⟨invOp E field⟩
  apply Field.ofMinimalAxioms
  · intro a b c
    apply Subtype.ext
    exact field.scalarLaws.addGroup.2.2.2.1 a b c (addOp E model field a b)
      (addOp E model field b c) (addOp E model field (addOp E model field a b) c)
      (addOp E model field a (addOp E model field b c)) a.property b.property c.property
      (op_spec E model field _ _ a b) (op_spec E model field _ _ b c)
      (op_spec E model field _ _ (addOp E model field a b) c)
      (op_spec E model field _ _ a (addOp E model field b c))
  · intro a
    exact op_eq E model field add field.scalarLaws.addGroup.2.2.1 _ _ _
      ((field.scalarLaws.addGroup.2.2.2.2.1 a a.property).1)
  · intro a
    exact op_eq E model field add field.scalarLaws.addGroup.2.2.1 _ _ _ (neg_spec E field a)
  · intro a b c
    apply Subtype.ext
    exact field.scalarLaws.mulAssoc a b c (mulOp E model field a b) (mulOp E model field b c)
      (mulOp E model field (mulOp E model field a b) c)
      (mulOp E model field a (mulOp E model field b c)) a.property b.property c.property
      (op_spec E model field _ _ a b) (op_spec E model field _ _ b c)
      (op_spec E model field _ _ (mulOp E model field a b) c)
      (op_spec E model field _ _ a (mulOp E model field b c))
  · intro a b
    apply Subtype.ext
    exact field.mulComm a b (mulOp E model field a b) (mulOp E model field b a) a.property b.property
      (op_spec E model field _ _ a b) (op_spec E model field _ _ b a)
  · intro a
    exact op_eq E model field mul field.scalarLaws.mulMap _ _ _ (field.scalarLaws.mulUnit a a.property)
  · intro a ha
    exact op_eq E model field mul field.scalarLaws.mulMap _ _ _ (inv_spec E field a ha)
  · change invOp E field (zeroEl E field) = zeroEl E field
    simp [invOp]
  · intro a b c
    apply Subtype.ext
    exact field.scalarLaws.vectorDistrib a b c (addOp E model field b c)
      (mulOp E model field a b) (mulOp E model field a c)
      (mulOp E model field a (addOp E model field b c))
      (addOp E model field (mulOp E model field a b) (mulOp E model field a c))
      a.property b.property c.property (op_spec E model field _ _ b c)
      (op_spec E model field _ _ a b) (op_spec E model field _ _ a c)
      (op_spec E model field _ _ a (addOp E model field b c))
      (op_spec E model field _ _ (mulOp E model field a b) (mulOp E model field a c))
  · exact ⟨zeroEl E field, oneEl E field, fun eq => field.distinct (congrArg Subtype.val eq)⟩

/-- The induced field addition is precisely the internal addition graph. -/
theorem field_add_spec (a b c : Carrier E (scalars := scalars)) :
    letI := fieldStructure E model field
    StepValue E add a b c ↔ a + b = c := by
  change StepValue E add a b c ↔ addOp E model field a b = c
  constructor
  · exact op_eq E model field add field.scalarLaws.addGroup.2.2.1 a b c
  · intro h
    exact h ▸ op_spec E model field add field.scalarLaws.addGroup.2.2.1 a b

/-- The induced field multiplication is precisely the internal multiplication graph. -/
theorem field_mul_spec (a b c : Carrier E (scalars := scalars)) :
    letI := fieldStructure E model field
    StepValue E mul a b c ↔ a * b = c := by
  change StepValue E mul a b c ↔ mulOp E model field a b = c
  constructor
  · exact op_eq E model field mul field.scalarLaws.mulMap a b c
  · intro h
    exact h ▸ op_spec E model field mul field.scalarLaws.mulMap a b

theorem field_zero_val :
    letI := fieldStructure E model field
    ((0 : Carrier E (scalars := scalars)) : M) = zero := rfl

theorem field_one_val :
    letI := fieldStructure E model field
    ((1 : Carrier E (scalars := scalars)) : M) = one := rfl

end OAI.PartitionConsistency.InternalFieldBridge

end

/- InternalVectorBridge · Frederico Cançado, CC BY 4.0. -/
section

/-! External module interpretation of internal vector-space tables.
This result uses the Lean metatheory; it is not a proof of internal bases. -/
namespace OAI.PartitionConsistency.InternalVectorBridge
open Formula SetLanguage InternalGraphs InternalSlices InternalWordFold
open InternalGroupTable InternalFunctionVectorSpace InternalFields InternalFieldBridge

variable {M : Type*} (E : M → M → Prop) (model : Models E ZF)
variable {scalars scalarSquare add mul zero one : M}
variable (field : FieldTable E scalars scalarSquare add mul zero one)
variable {vectors square addOp z product action : M}
variable (space : VectorSpaceTable E scalars add mul zero one vectors square addOp z product action)

abbrev V := { x : M // E x vectors }

theorem cart (space : VectorSpaceTable E scalars add mul zero one vectors square addOp z product action) :
    Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
  (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
    ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)

noncomputable def vadd (a b : V E (vectors := vectors)) : V E (vectors := vectors) :=
  ⟨Classical.choose (existsUnique_stepValue E model (cart E space)
      space.additiveGroup.2.2.1 a.property b.property),
   (Classical.choose_spec (existsUnique_stepValue E model (cart E space)
      space.additiveGroup.2.2.1 a.property b.property)).1.1⟩

theorem vadd_spec (a b : V E (vectors := vectors)) : StepValue E addOp a b (vadd E model space a b) :=
  (Classical.choose_spec (existsUnique_stepValue E model (cart E space)
    space.additiveGroup.2.2.1 a.property b.property)).1.2

theorem vadd_eq (a b r : V E (vectors := vectors)) (h : StepValue E addOp a b r) :
    vadd E model space a b = r := by
  apply Subtype.ext
  exact (Classical.choose_spec (existsUnique_stepValue E model (cart E space)
    space.additiveGroup.2.2.1 a.property b.property)).2 r ⟨r.property, h⟩ |>.symm

def vzero : V E (vectors := vectors) := ⟨z, space.additiveGroup.1⟩

noncomputable def vneg (a : V E (vectors := vectors)) : V E (vectors := vectors) :=
  ⟨Classical.choose (space.additiveGroup.2.2.2.2.2 a a.property),
   (Classical.choose_spec (space.additiveGroup.2.2.2.2.2 a a.property)).1⟩

theorem vneg_spec (a : V E (vectors := vectors)) : StepValue E addOp (vneg E space a) a z :=
  (Classical.choose_spec (space.additiveGroup.2.2.2.2.2 a a.property)).2.2

@[instance_reducible] noncomputable def groupStructure : AddCommGroup (V E (vectors := vectors)) := by
  letI : Zero (V E (vectors := vectors)) := ⟨vzero E space⟩
  letI : Add (V E (vectors := vectors)) := ⟨vadd E model space⟩
  letI : Neg (V E (vectors := vectors)) := ⟨vneg E space⟩
  exact {
    zero := vzero E space
    add := vadd E model space
    neg := vneg E space
    nsmul := nsmulRec
    zsmul := zsmulRec
    zero_add := by
      intro a
      exact vadd_eq E model space _ _ _ ((space.additiveGroup.2.2.2.2.1 a a.property).1)
    add_zero := by
      intro a
      exact vadd_eq E model space _ _ _ ((space.additiveGroup.2.2.2.2.1 a a.property).2)
    neg_add_cancel := by
      intro a
      exact vadd_eq E model space _ _ _ (vneg_spec E space a)
    add_comm := by
      intro a b
      apply Subtype.ext
      exact space.addComm a b (vadd E model space a b) (vadd E model space b a) a.property b.property
        (vadd_spec E model space a b) (vadd_spec E model space b a)
    add_assoc := by
      intro a b c
      apply Subtype.ext
      exact space.additiveGroup.2.2.2.1 a b c (vadd E model space a b) (vadd E model space b c)
        (vadd E model space (vadd E model space a b) c)
        (vadd E model space a (vadd E model space b c)) a.property b.property c.property
        (vadd_spec E model space a b) (vadd_spec E model space b c)
        (vadd_spec E model space (vadd E model space a b) c)
        (vadd_spec E model space a (vadd E model space b c)) }

theorem group_add_spec (a b c : V E (vectors := vectors)) :
    letI := groupStructure E model space
    StepValue E addOp a b c ↔ a + b = c := by
  change StepValue E addOp a b c ↔ vadd E model space a b = c
  constructor
  · exact vadd_eq E model space a b c
  · intro h
    exact h ▸ vadd_spec E model space a b

theorem group_zero_val :
    letI := groupStructure E model space
    ((0 : V E (vectors := vectors)) : M) = z := rfl

/-- Scalar action graphs are total and single-valued on the displayed carriers. -/
theorem existsUnique_action (model : Models E ZF)
    (space : VectorSpaceTable E scalars add mul zero one vectors square addOp z product action)
    (a : Carrier E (scalars := scalars)) (v : V E (vectors := vectors)) :
    ∃! r, E r vectors ∧ StepValue E action a v r := by
  obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model a v
  have pairIn : E pair product :=
    ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
      ⟨a, v, a.property, v.property, pairSpec⟩
  have map := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  obtain ⟨result, edge, unique⟩ :=
    ((realize_functionOn E ![action, product] 0 1).mp map.1).2 pair pairIn
  refine ⟨result, ⟨map.2 pair result pairIn edge, pair, pairSpec, edge⟩, ?_⟩
  intro other h
  obtain ⟨pair', pairSpec', edge'⟩ := h.2
  have same := orderedPair_unique E model pairSpec' pairSpec
  rw [same] at edge'
  exact unique other edge'

noncomputable def smulOp (a : Carrier E (scalars := scalars)) (v : V E (vectors := vectors)) :
    V E (vectors := vectors) :=
  ⟨Classical.choose (existsUnique_action E model space a v),
   (Classical.choose_spec (existsUnique_action E model space a v)).1.1⟩

theorem smul_spec (a : Carrier E (scalars := scalars)) (v : V E (vectors := vectors)) :
    StepValue E action a v (smulOp E model space a v) :=
  (Classical.choose_spec (existsUnique_action E model space a v)).1.2

theorem smul_eq (a : Carrier E (scalars := scalars)) (v r : V E (vectors := vectors))
    (h : StepValue E action a v r) : smulOp E model space a v = r := by
  apply Subtype.ext
  exact (Classical.choose_spec (existsUnique_action E model space a v)).2 r ⟨r.property, h⟩ |>.symm

/-- The external carrier of the internal vector-space table is a module over
its external scalar field. -/
@[instance_reducible] noncomputable def moduleStructure :
    letI := fieldStructure E model field
    letI := groupStructure E model space
    Module (Carrier E (scalars := scalars)) (V E (vectors := vectors)) := by
  letI := fieldStructure E model field
  letI := groupStructure E model space
  letI : SMul (Carrier E (scalars := scalars)) (V E (vectors := vectors)) := ⟨smulOp E model space⟩
  have hmul (a b : Carrier E (scalars := scalars)) (v : V E (vectors := vectors)) :
      (a * b) • v = a • (b • v) := by
    apply Subtype.ext
    symm
    exact space.actionAssoc a b (a*b) v (smulOp E model space b v)
      (smulOp E model space a (smulOp E model space b v))
      (smulOp E model space (a*b) v)
      a.property b.property (a*b).property v.property
      (op_spec E model field mul field.scalarLaws.mulMap a b)
      (smul_spec E model space b v) (smul_spec E model space a (b • v))
      (smul_spec E model space (a*b) v)
  have hone (v : V E (vectors := vectors)) : (1 : Carrier E (scalars := scalars)) • v = v := by
    apply Subtype.ext
    exact space.actionUnit v (smulOp E model space (oneEl E field) v) v.property
      (smul_spec E model space (oneEl E field) v)
  have hvadd (a : Carrier E (scalars := scalars)) (v w : V E (vectors := vectors)) :
      a • (v + w) = a • v + a • w := by
    apply Subtype.ext
    exact space.vectorDistrib a v w (vadd E model space v w) (smulOp E model space a v)
      (smulOp E model space a w) (smulOp E model space a (vadd E model space v w))
      (vadd E model space (smulOp E model space a v) (smulOp E model space a w))
      a.property v.property w.property (vadd_spec E model space v w)
      (smul_spec E model space a v) (smul_spec E model space a w)
      (smul_spec E model space a (v+w)) (vadd_spec E model space (a • v) (a • w))
  have hsadd (a b : Carrier E (scalars := scalars)) (v : V E (vectors := vectors)) :
      (a+b) • v = a • v + b • v := by
    apply Subtype.ext
    exact space.scalarDistrib a b (a+b) v (smulOp E model space a v) (smulOp E model space b v)
      (smulOp E model space (a+b) v)
      (vadd E model space (smulOp E model space a v) (smulOp E model space b v))
      a.property b.property (a+b).property v.property
      (op_spec E model field add field.scalarLaws.addGroup.2.2.1 a b)
      (smul_spec E model space a v) (smul_spec E model space b v)
      (smul_spec E model space (a+b) v) (vadd_spec E model space (a • v) (b • v))
  refine { smul := smulOp E model space
           mul_smul := hmul
           one_smul := hone
           smul_add := hvadd
           add_smul := hsadd
           smul_zero := ?_
           zero_smul := ?_ }
  · intro a
    have h := hvadd a 0 0
    simp only [add_zero] at h
    apply add_left_cancel (a := a • (0 : V E (vectors := vectors)))
    simpa using h.symm
  · intro v
    have h := hsadd 0 0 v
    simp only [add_zero] at h
    apply add_left_cancel (a := (0 : Carrier E (scalars := scalars)) • v)
    simpa using h.symm

theorem module_smul_spec (a : Carrier E (scalars := scalars)) (v w : V E (vectors := vectors)) :
    letI := fieldStructure E model field
    letI := groupStructure E model space
    letI := moduleStructure E model field space
    StepValue E action a v w ↔ a • v = w := by
  change StepValue E action a v w ↔ smulOp E model space a v = w
  constructor
  · exact smul_eq E model space a v w
  · intro h
    exact h ▸ smul_spec E model space a v

end OAI.PartitionConsistency.InternalVectorBridge

end

/- InternalSingleActiveCombination · Frederico Cançado, CC BY 4.0. -/
section

/-! A combination with at most one active position. -/

namespace OAI.PartitionConsistency.InternalSingleActiveCombination

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalWordInduction InternalZeroWordFold InternalLinearBasis InternalFields
open InternalFunctionVectorSpace InternalCombinationReordering InternalAlignedCombinationAddition
open InternalPrefixTracker InternalOneHotFold InternalVectorBridge InternalBasisNonzero

variable {M : Type*} (E : M → M → Prop)

/-- If all coefficients except one are zero, the fold is the scalar multiple
at that position, for the model's own finite lengths. -/
theorem combination_one_active_value (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval n tags coefficients word code result i scalar pivot scaled : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (hn : E n w) (coeffMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2))
    (tagsInj : Realize E ![tags, n, generating] (injection 0 1 2))
    (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2)) (pair : OrderedPairSpec E code n word)
    (wordEdges : ∀ j letter, EdgeSpec E word j letter ↔ E j n ∧
      ∃ a v, EdgeSpec E coefficients j a ∧ EdgeSpec E tags j v ∧ OrderedPairSpec E letter a v)
    (fold : WordFold E w alphabet eval vectors zero code result)
    (iIn : E i n) (tagAt : EdgeSpec E tags i pivot) (coeffAt : EdgeSpec E coefficients i scalar)
    (otherZero : ∀ j a, E j n → j ≠ i → EdgeSpec E coefficients j a → a = scalarZero)
    (scale : StepValue E action scalar pivot scaled) : result = scaled := by
  have ti := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
    ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  have ci := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have scalarIn := ci.2 i scalar iIn coeffAt
  have pivotIn := generatingSub pivot (ti.2 i pivot iIn tagAt)
  obtain ⟨actionValue, ⟨actionIn, actionStep⟩, actionUnique⟩ :=
    existsUnique_action E model space ⟨scalar, scalarIn⟩ ⟨pivot, pivotIn⟩
  have scaledEq : scaled = actionValue := actionUnique scaled ⟨by
    obtain ⟨p, hp, he⟩ := scale
    have pIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart p).mpr
      ⟨scalar, pivot, scalarIn, pivotIn, hp⟩
    exact ((realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap).2 p scaled pIn he, scale⟩
  subst scaled
  obtain ⟨letterMap, letterMapSpec, letterSpec⟩ :=
    exists_scaledLetterMap E model setup.1 space.productCart space.actionMap
  obtain ⟨scaledWord, scaledCode, scaledMap, scaledPair, scaledEdges, scaledFold⟩ :=
    exists_scaledWordFold E model omegaSpec hn space.additiveGroup space.actionMap setup letterMapSpec
      letterSpec wordMap pair fold
  have tagsValues := ((realize_functionOn E ![tags, n] 0 1).mp ti.1).2
  have coeffValues := ((realize_functionOn E ![coefficients, n] 0 1).mp ci.1).2
  have inj := (realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj
  have letters (j tag value : M) (hj : E j n) (tagEdge : EdgeSpec E tags j tag)
      (valueEdge : EdgeSpec E scaledWord j value) :
      (tag = pivot → value = actionValue) ∧ (tag ≠ pivot → value = zero) := by
    obtain ⟨_, letter, wordEdge, letterEdge⟩ := (scaledEdges j value).mp valueEdge
    obtain ⟨_, a, v, ca, tv, letterPair⟩ := (wordEdges j letter).mp wordEdge
    obtain ⟨_, a', v', letterPair', action⟩ := (letterSpec letter value).mp letterEdge
    obtain ⟨ea, ev⟩ := orderedPair_injective E letterPair' letterPair
    subst a'
    subst v'
    obtain ⟨_, _, tagUnique⟩ := tagsValues j hj
    have vEq : v = tag := (tagUnique v tv).trans (tagUnique tag tagEdge).symm
    subst v
    constructor
    · intro tagEq
      subst tag
      have jEq : j = i := inj.2 j i pivot hj iIn tagEdge tagAt
      subst j
      obtain ⟨_, _, coeffUnique⟩ := coeffValues i iIn
      have aEq : a = scalar := (coeffUnique a ca).trans (coeffUnique scalar coeffAt).symm
      subst a
      exact actionUnique value ⟨by
        obtain ⟨p, hp, he⟩ := action
        have pIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart p).mpr
          ⟨scalar, pivot, scalarIn, pivotIn, hp⟩
        exact ((realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap).2 p value pIn he, action⟩
    · intro tagNe
      have jNe : j ≠ i := by
        intro eq
        subst j
        exact tagNe ((tagUnique tag tagEdge).trans (tagUnique pivot tagAt).symm)
      have aZero := otherZero j a hj jNe ca
      subst a
      have tagIn := generatingSub tag (ti.2 j tag hj tagEdge)
      exact zeroScalar_action E model field space tagIn action
  have result := oneHotFold_value E model omegaSpec hn space.additiveGroup actionIn tagsInj
    scaledMap scaledPair letters scaledFold
  exact result.1 ⟨i, iIn, tagAt⟩

end OAI.PartitionConsistency.InternalSingleActiveCombination

end

/- InternalIndexedCombination · Frederico Cançado, CC BY 4.0. -/
section

/-! Construct an encoded combination from indexed coefficients and tags. -/

namespace OAI.PartitionConsistency.InternalIndexedCombination

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalLinearBasis

variable {M : Type*} (E : M → M → Prop)

def pairedTerm : Formula 4 :=
  .ex (.ex ((edge 0 2 4).conj ((edge 1 2 5).conj (orderedPair 3 4 5))))

private theorem realize_pairedTerm (coefficients tags i letter : M) :
    Realize E (Fin.snoc (Fin.snoc ![coefficients, tags] i) letter) pairedTerm ↔
      ∃ a v, EdgeSpec E coefficients i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v := by
  simp [pairedTerm, Realize, realize_edge, realize_orderedPair]

/-- Indexed scalar coefficients and injective basis tags determine an
encoded combination with exactly those coefficients. -/
theorem exists_indexedCombination (model : Models E ZF)
    {w scalars vectors basis alphabet n tags coefficients : M}
    (hn : E n w) (alphabetCart : Realize E ![alphabet, scalars, vectors] (cartesian 0 1 2))
    (basisSub : ∀ v, E v basis → E v vectors)
    (tagsInj : Realize E ![tags, n, basis] (injection 0 1 2))
    (coeffMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2)) :
    ∃ code word, Combination E w scalars basis alphabet code coefficients ∧
      OrderedPairSpec E code n word ∧ Realize E ![word, n, alphabet] (mapsTo 0 1 2) ∧
      ∀ i letter, EdgeSpec E word i letter ↔ E i n ∧
        ∃ a v, EdgeSpec E coefficients i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v := by
  have tagMap := ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have tagInfo := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp tagMap
  have coeffInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have total (i : M) (hi : E i n) : ∃! letter,
      Realize E (Fin.snoc (Fin.snoc ![coefficients, tags] i) letter) pairedTerm := by
    obtain ⟨a, ca, uniqueA⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp coeffInfo.1).2 i hi
    obtain ⟨v, tv, uniqueV⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagInfo.1).2 i hi
    obtain ⟨letter, pair⟩ := orderedPair_exists E model a v
    refine ⟨letter, (realize_pairedTerm E coefficients tags i letter).mpr ⟨a, v, ca, tv, pair⟩, ?_⟩
    intro other h
    obtain ⟨a', v', ca', tv', pair'⟩ := (realize_pairedTerm E coefficients tags i other).mp h
    have eqA := (uniqueA a' ca').trans (uniqueA a ca).symm
    have eqV := (uniqueV v' tv').trans (uniqueV v tv).symm
    subst a'
    subst v'
    exact orderedPair_unique E model pair' pair
  obtain ⟨word, wordOn, wordEdges'⟩ := exists_functionGraph E model pairedTerm ![coefficients, tags] n total
  have wordEdges (i letter : M) : EdgeSpec E word i letter ↔ E i n ∧
      ∃ a v, EdgeSpec E coefficients i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v :=
    (realize_edge E ![word, i, letter] 0 1 2).symm.trans
      ((wordEdges' i letter).trans (and_congr_right fun _ => realize_pairedTerm E coefficients tags i letter))
  have wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![word, n, alphabet] 0 1 2).mpr ⟨wordOn, ?_⟩
    intro i letter hi edge
    obtain ⟨_, a, v, ca, tv, pair⟩ := (wordEdges i letter).mp edge
    exact ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp alphabetCart letter).mpr
      ⟨a, v, coeffInfo.2 i a hi ca, basisSub v (tagInfo.2 i v hi tv), pair⟩
  obtain ⟨code, codePair⟩ := orderedPair_exists E model n word
  have terms (i : M) (hi : E i n) : ∃ a v letter, EdgeSpec E coefficients i a ∧
      EdgeSpec E tags i v ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter a v := by
    obtain ⟨letter, edge, _⟩ := ((realize_functionOn E ![word, n] 0 1).mp wordOn).2 i hi
    obtain ⟨_, a, v, ca, tv, pair⟩ := (wordEdges i letter).mp edge
    exact ⟨a, v, letter, ca, tv, edge, pair⟩
  exact ⟨code, word, ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, codePair, terms⟩, codePair, wordMap, wordEdges⟩



end OAI.PartitionConsistency.InternalIndexedCombination

end

/- InternalCoefficientDifference · Frederico Cançado, CC BY 4.0. -/
section

/-! Pointwise differences of internal indexed coefficient lists. -/

namespace OAI.PartitionConsistency.InternalCoefficientDifference

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalPointwiseInverses InternalPointwiseOperations
open InternalWordCodes InternalLinearBasis InternalFunctionVectorSpace InternalIndexedCombination
open InternalAlignedCombinationAddition InternalZeroWordFold

variable {M : Type*} (E : M → M → Prop)

/-- Two internally indexed coefficient functions admit a difference function
satisfying `first + difference = second` at every index. -/
theorem exists_coefficientDifference (model : Models E ZF)
    {indices scalars square add zero first second : M}
    (group : GroupTable E scalars square add zero)
    (comm : ∀ a b ab ba, E a scalars → E b scalars →
      StepValue E add a b ab → StepValue E add b a ba → ab = ba)
    (firstMap : Realize E ![first, indices, scalars] (mapsTo 0 1 2))
    (secondMap : Realize E ![second, indices, scalars] (mapsTo 0 1 2)) :
    ∃ difference, Realize E ![difference, indices, scalars] (mapsTo 0 1 2) ∧
      ∀ i a b d, E i indices → EdgeSpec E first i a → EdgeSpec E second i b →
        EdgeSpec E difference i d → StepValue E add a d b := by
  obtain ⟨inverse, inverseMap, inverseEdges⟩ := exists_productInverse E model group firstMap
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp group.2.1)
  obtain ⟨difference, differenceMap, differenceEdges⟩ :=
    exists_pointwiseFunction E model cart group.2.2.1 secondMap inverseMap
  have firstInfo := (realize_mapsTo E ![first, indices, scalars] 0 1 2).mp firstMap
  have secondInfo := (realize_mapsTo E ![second, indices, scalars] 0 1 2).mp secondMap
  have differenceInfo := (realize_mapsTo E ![difference, indices, scalars] 0 1 2).mp differenceMap
  refine ⟨difference, differenceMap, ?_⟩
  intro i a b d hi fa sb dd
  obtain ⟨_, b', inv, sb', invEdge, bInv⟩ := (differenceEdges i d).mp dd
  obtain ⟨_, invIn, a', fa', aInv, invA⟩ := (inverseEdges i inv).mp invEdge
  obtain ⟨_, _, uniqueA⟩ := ((realize_functionOn E ![first, indices] 0 1).mp firstInfo.1).2 i hi
  obtain ⟨_, _, uniqueB⟩ := ((realize_functionOn E ![second, indices] 0 1).mp secondInfo.1).2 i hi
  have eqA := (uniqueA a' fa').trans (uniqueA a fa).symm
  have eqB := (uniqueB b' sb').trans (uniqueB b sb).symm
  subst a'
  subst b'
  have aIn := firstInfo.2 i a hi fa
  have bIn := secondInfo.2 i b hi sb
  have dIn := differenceInfo.2 i d hi dd
  obtain ⟨da, ⟨daIn, daStep⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 dIn aIn
  have assoc := group.2.2.2.1 b inv a d zero da b bIn invIn aIn bInv invA daStep
    (group.2.2.2.2.1 b bIn).2
  subst da
  obtain ⟨ad, ⟨_, adStep⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 aIn dIn
  have eq := comm a d ad b aIn dIn adStep daStep
  exact eq ▸ adStep

/-- Two combinations over the same tags with the same value have equal
coefficient graphs, by subtracting them and applying basis independence. -/
theorem alignedCombination_coefficients_unique_of_independent (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval n tags coeffA coeffB wordA wordB codeA codeB value : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSub : ∀ v, E v basis → E v vectors)
    (independent : ∀ code coefficients, Combination E w scalars basis alphabet code coefficients →
      WordFold E w alphabet eval vectors zero code zero → ∀ i c, EdgeSpec E coefficients i c → c = scalarZero)
    (tagsInj : Realize E ![tags, n, basis] (injection 0 1 2))
    (coeffMapA : Realize E ![coeffA, n, scalars] (mapsTo 0 1 2))
    (coeffMapB : Realize E ![coeffB, n, scalars] (mapsTo 0 1 2))
    (wordMapA : Realize E ![wordA, n, alphabet] (mapsTo 0 1 2))
    (wordMapB : Realize E ![wordB, n, alphabet] (mapsTo 0 1 2))
    (pairA : OrderedPairSpec E codeA n wordA) (pairB : OrderedPairSpec E codeB n wordB)
    (wordEdgesA : ∀ i letter, EdgeSpec E wordA i letter ↔ E i n ∧
      ∃ a v, EdgeSpec E coeffA i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v)
    (wordEdgesB : ∀ i letter, EdgeSpec E wordB i letter ↔ E i n ∧
      ∃ a v, EdgeSpec E coeffB i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v)
    (foldA : WordFold E w alphabet eval vectors zero codeA value)
    (foldB : WordFold E w alphabet eval vectors zero codeB value) : coeffA = coeffB := by
  have scalarGroup := field.scalarLaws.addGroup
  obtain ⟨difference, diffMap, pointwise⟩ := exists_coefficientDifference E model scalarGroup
    field.scalarLaws.addComm coeffMapA coeffMapB
  obtain ⟨diffCode, diffWord, diffCombination, diffPair, diffWordMap, diffWordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 basisSub tagsInj diffMap
  have diffCodeSpec : Realize E ![w, alphabet, diffCode] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, diffCode] 0 1 2).mpr ⟨n, hn, diffWord, diffWordMap, diffPair⟩
  obtain ⟨diffValue, ⟨diffValueIn, diffFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 diffCodeSpec
  have diffFold' := (realize_wordFold E ![w, alphabet, eval, vectors, zero, diffCode, diffValue] 0 1 2 3 4 5 6).mp diffFold
  have tagInfo := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp
    ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have tagMap : Realize E ![tags, n, vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![tags, n, vectors] 0 1 2).mpr
      ⟨tagInfo.1, fun i v hi edge => basisSub v (tagInfo.2 i v hi edge)⟩
  have vectorSum := combinationFold_add_aligned E model omegaSpec hn space setup tagMap coeffMapA diffMap coeffMapB
    wordMapA diffWordMap wordMapB pairA diffPair pairB wordEdgesA diffWordEdges wordEdgesB
    (fun i a d b hi ea ed eb => pointwise i a b d hi ea eb ed) foldA diffFold' foldB
  have valueIn := wordFold_result_mem E foldA
  obtain ⟨inverse, inverseIn, invValue, valueInv⟩ := space.additiveGroup.2.2.2.2.2 value valueIn
  have diffZero := space.additiveGroup.2.2.2.1 inverse value diffValue zero value diffValue zero
    inverseIn valueIn diffValueIn valueInv vectorSum (space.additiveGroup.2.2.2.2.1 diffValue diffValueIn).1 valueInv
  have diffZeroFold : WordFold E w alphabet eval vectors zero diffCode zero := diffZero ▸ diffFold'
  have allZero := independent diffCode difference diffCombination diffZeroFold
  have infoA := (realize_mapsTo E ![coeffA, n, scalars] 0 1 2).mp coeffMapA
  have infoB := (realize_mapsTo E ![coeffB, n, scalars] 0 1 2).mp coeffMapB
  have infoD := (realize_mapsTo E ![difference, n, scalars] 0 1 2).mp diffMap
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have sameAt (i a b : M) (hi : E i n) (ea : EdgeSpec E coeffA i a) (eb : EdgeSpec E coeffB i b) : a = b := by
    obtain ⟨d, ed, _⟩ := ((realize_functionOn E ![difference, n] 0 1).mp infoD.1).2 i hi
    have dz := allZero i d ed
    subst d
    have aIn := infoA.2 i a hi ea
    have bIn := infoB.2 i b hi eb
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 aIn scalarGroup.1
    exact (unique a ⟨aIn, (scalarGroup.2.2.2.2.1 a aIn).2⟩).trans
      (unique b ⟨bIn, pointwise i a b scalarZero hi ea eb ed⟩).symm
  apply InternalPointwiseOperations.graph_eq_of_edges E model infoA.1 infoB.1
  intro i a
  constructor
  · intro edge
    have hi := InternalWordInduction.edge_mem_domain E infoA.1 edge
    obtain ⟨b, eb, _⟩ := ((realize_functionOn E ![coeffB, n] 0 1).mp infoB.1).2 i hi
    exact (sameAt i a b hi edge eb).symm ▸ eb
  · intro edge
    have hi := InternalWordInduction.edge_mem_domain E infoB.1 edge
    obtain ⟨b, eb, _⟩ := ((realize_functionOn E ![coeffA, n] 0 1).mp infoA.1).2 i hi
    exact (sameAt i b a hi eb edge) ▸ eb


theorem alignedCombination_coefficients_unique (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval n tags coeffA coeffB wordA wordB codeA codeB value : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (tagsInj : Realize E ![tags, n, basis] (injection 0 1 2))
    (coeffMapA : Realize E ![coeffA, n, scalars] (mapsTo 0 1 2))
    (coeffMapB : Realize E ![coeffB, n, scalars] (mapsTo 0 1 2))
    (wordMapA : Realize E ![wordA, n, alphabet] (mapsTo 0 1 2))
    (wordMapB : Realize E ![wordB, n, alphabet] (mapsTo 0 1 2))
    (pairA : OrderedPairSpec E codeA n wordA) (pairB : OrderedPairSpec E codeB n wordB)
    (wordEdgesA : ∀ i letter, EdgeSpec E wordA i letter ↔ E i n ∧
      ∃ a v, EdgeSpec E coeffA i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v)
    (wordEdgesB : ∀ i letter, EdgeSpec E wordB i letter ↔ E i n ∧
      ∃ a v, EdgeSpec E coeffB i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v)
    (foldA : WordFold E w alphabet eval vectors zero codeA value)
    (foldB : WordFold E w alphabet eval vectors zero codeB value) : coeffA = coeffB := by
  exact alignedCombination_coefficients_unique_of_independent E model omegaSpec hn field space setup
    basisSpec.1 basisSpec.2.2 tagsInj coeffMapA coeffMapB wordMapA wordMapB pairA pairB wordEdgesA wordEdgesB foldA foldB






end OAI.PartitionConsistency.InternalCoefficientDifference

end

/- InternalBasisCoordinateUniqueness · Frederico Cançado, CC BY 4.0. -/
section

/-! Uniqueness of basis coefficient graphs across arbitrary expansions. -/

namespace OAI.PartitionConsistency.InternalBasisCoordinateUniqueness

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold
open InternalLinearBasis InternalFunctionVectorSpace InternalBasisCoefficientGraph InternalCombinationCodeUnique
open InternalBasisPaddingInvariant InternalCoefficientDifference InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

/-- Two encoded basis expansions of the same vector determine the same
coefficient graph on the whole basis. -/
theorem basisCombinationGraph_unique_of_independent (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval codeA codeB graphA graphB value : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSub : ∀ v, E v basis → E v vectors)
    (independent : ∀ code coefficients, Combination E w scalars basis alphabet code coefficients →
      WordFold E w alphabet eval vectors zero code zero → ∀ i c, EdgeSpec E coefficients i c → c = scalarZero)
    (graphSpecA : CombinationGraph E w scalars basis scalarZero alphabet codeA graphA)
    (graphSpecB : CombinationGraph E w scalars basis scalarZero alphabet codeB graphB)
    (foldA : WordFold E w alphabet eval vectors zero codeA value)
    (foldB : WordFold E w alphabet eval vectors zero codeB value) : graphA = graphB := by
  classical
  have graphSpecACopy := graphSpecA
  have graphSpecBCopy := graphSpecB
  obtain ⟨coeffA, nA, tagsA, wordA, hnA, cmA, tiA, wmA, pairA, termsA, assignA⟩ := graphSpecA
  obtain ⟨coeffB, nB, tagsB, wordB, hnB, cmB, tiB, wmB, pairB, termsB, assignB⟩ := graphSpecB
  have combA : Combination E w scalars basis alphabet codeA coeffA :=
    ⟨nA, tagsA, wordA, hnA, cmA, tiA, wmA, pairA, termsA⟩
  have combB : Combination E w scalars basis alphabet codeB coeffB :=
    ⟨nB, tagsB, wordB, hnB, cmB, tiB, wmB, pairB, termsB⟩
  obtain ⟨n, tags, paddedA, ca, ga, wa, paddedB, cb, gb, wb, hn, tagsInj,
    paddedCombA, paddedFoldA, paddedPairA, wordEdgesA, paddedCombB, paddedFoldB, paddedPairB, wordEdgesB,
    coeffEdgesA, coeffEdgesB, graphA', graphB', supportA, supportB⟩ :=
    exists_commonTagCombinations E model omegaSpec field space setup basisSub combA combB foldA foldB
  have gaEq := combinationGraph_unique E model graphA' graphSpecACopy
  have gbEq := combinationGraph_unique E model graphB' graphSpecBCopy
  subst ga
  subst gb
  obtain ⟨na, ta, fa, _, coeffMapA, _, wordMapA, pairA', _⟩ := paddedCombA
  obtain ⟨nb, tb, fb, _, coeffMapB, _, wordMapB, pairB', _⟩ := paddedCombB
  obtain ⟨eqNa, eqWa⟩ := orderedPair_injective E pairA' paddedPairA
  obtain ⟨eqNb, eqWb⟩ := orderedPair_injective E pairB' paddedPairB
  subst na
  subst fa
  subst nb
  subst fb
  have coeffEq := alignedCombination_coefficients_unique_of_independent E model omegaSpec hn field space setup basisSub independent tagsInj
    coeffMapA coeffMapB wordMapA wordMapB paddedPairA paddedPairB wordEdgesA wordEdgesB paddedFoldA paddedFoldB
  have tagInfo := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp
    ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have onA := assignA.1
  have onB := assignB.1
  have matchingAtoB (v a i : M) (hi : E i n) (tag : EdgeSpec E tags i v) (edge : EdgeSpec E graphA v a) :
      EdgeSpec E graphB v a := by
    have ceA := (coeffEdgesA i a).mpr ⟨hi, v, tag, edge⟩
    have ceB : EdgeSpec E cb i a := coeffEq ▸ ceA
    obtain ⟨_, v', tag', edge'⟩ := (coeffEdgesB i a).mp ceB
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagInfo.1).2 i hi
    have eq := (unique v' tag').trans (unique v tag).symm
    exact eq ▸ edge'
  have matchingBtoA (v a i : M) (hi : E i n) (tag : EdgeSpec E tags i v) (edge : EdgeSpec E graphB v a) :
      EdgeSpec E graphA v a := by
    have ceB := (coeffEdgesB i a).mpr ⟨hi, v, tag, edge⟩
    have ceA : EdgeSpec E ca i a := coeffEq.symm ▸ ceB
    obtain ⟨_, v', tag', edge'⟩ := (coeffEdgesA i a).mp ceA
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagInfo.1).2 i hi
    have eq := (unique v' tag').trans (unique v tag).symm
    exact eq ▸ edge'
  apply graph_eq_of_edges E model onA onB
  intro v a
  constructor
  · intro edge
    by_cases occurs : ∃ i, E i n ∧ EdgeSpec E tags i v
    · obtain ⟨i, hi, tag⟩ := occurs
      exact matchingAtoB v a i hi tag edge
    · have eqA : a = scalarZero := by
        by_contra ne
        exact occurs (supportA v a edge ne)
      have vIn := ((assignA.2 v a).mp edge).1
      obtain ⟨b, eb, _⟩ := ((realize_functionOn E ![graphB, basis] 0 1).mp onB).2 v vIn
      have eqB : b = scalarZero := by
        by_contra ne
        exact occurs (supportB v b eb ne)
      exact eqA.symm ▸ eqB ▸ eb
  · intro edge
    by_cases occurs : ∃ i, E i n ∧ EdgeSpec E tags i v
    · obtain ⟨i, hi, tag⟩ := occurs
      exact matchingBtoA v a i hi tag edge
    · have eqB : a = scalarZero := by
        by_contra ne
        exact occurs (supportB v a edge ne)
      have vIn := ((assignB.2 v a).mp edge).1
      obtain ⟨b, eb, _⟩ := ((realize_functionOn E ![graphA, basis] 0 1).mp onA).2 v vIn
      have eqA : b = scalarZero := by
        by_contra ne
        exact occurs (supportA v b eb ne)
      exact eqB.symm ▸ eqA ▸ eb


theorem basisCombinationGraph_unique (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval codeA codeB graphA graphB value : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (graphSpecA : CombinationGraph E w scalars basis scalarZero alphabet codeA graphA)
    (graphSpecB : CombinationGraph E w scalars basis scalarZero alphabet codeB graphB)
    (foldA : WordFold E w alphabet eval vectors zero codeA value)
    (foldB : WordFold E w alphabet eval vectors zero codeB value) : graphA = graphB := by
  exact basisCombinationGraph_unique_of_independent E model omegaSpec field space setup basisSpec.1 basisSpec.2.2
    graphSpecA graphSpecB foldA foldB




end OAI.PartitionConsistency.InternalBasisCoordinateUniqueness

end

/- InternalBasisCoordinates · Frederico Cançado, CC BY 4.0. -/
section

/-! Internal coefficient graphs for all vectors in a basis-spanned space. -/

namespace OAI.PartitionConsistency.InternalBasisCoordinates

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalLinearBasis InternalFunctionVectorSpace InternalFunctionSpaces
open InternalCombinationCodeUnique InternalBasisCoordinateUniqueness InternalBasisCoefficientGraph InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

def VectorCoefficientGraph (w scalars vectors basis scalarZero zero alphabet eval vector graph : M) : Prop :=
  ∃ code, CombinationGraph E w scalars basis scalarZero alphabet code graph ∧
    WordFold E w alphabet eval vectors zero code vector

def vectorCoefficientGraph : Formula 10 :=
  .ex ((rename ![0, 1, 3, 4, 6, 10, 9] combinationGraph).conj (wordFold 0 6 7 2 5 10 8))

theorem realize_vectorCoefficientGraph (w scalars vectors basis scalarZero zero alphabet eval vector graph : M) :
    Realize E ![w, scalars, vectors, basis, scalarZero, zero, alphabet, eval, vector, graph] vectorCoefficientGraph ↔
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph := by
  have env (code : M) : Fin.snoc ![w, scalars, vectors, basis, scalarZero, zero, alphabet, eval, vector, graph] code ∘
      ![0, 1, 3, 4, 6, 10, 9] = ![w, scalars, basis, scalarZero, alphabet, code, graph] := by
    funext i; fin_cases i <;> rfl
  simp only [vectorCoefficientGraph, VectorCoefficientGraph, Realize, realize_rename, env,
    realize_combinationGraph, realize_wordFold]
  rfl

/-- Every vector has exactly one coefficient graph, and it is a scalar-valued
function with internally finite support. -/
theorem existsUnique_vectorCoefficientGraph (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (vectorIn : E vector vectors) :
    ∃! graph, VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph ∧
      Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support := by
  obtain ⟨code, coefficients, combination, fold⟩ := basisSpec.2.1 vector vectorIn
  obtain ⟨graph, ⟨graphSpec, maps, finite⟩, _⟩ :=
    existsUnique_combinationGraph E model omegaSpec field.scalarLaws.addGroup.1 combination
  refine ⟨graph, ⟨⟨code, graphSpec, fold⟩, maps, finite⟩, ?_⟩
  rintro other ⟨⟨otherCode, otherGraph, otherFold⟩, _, _⟩
  exact basisCombinationGraph_unique E model omegaSpec field space setup basisSpec otherGraph graphSpec otherFold fold

/-- Replacement constructs a single internal function assigning the unique
finite-support coefficient graph to every vector. -/
theorem exists_basisCoefficientMap (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval) :
    ∃ coefficientMap, Realize E ![coefficientMap, vectors] (functionOn 0 1) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph →
        Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support) := by
  let params : Fin 8 → M := ![w, scalars, vectors, basis, scalarZero, zero, alphabet, eval]
  have env (vector graph : M) : Fin.snoc (Fin.snoc params vector) graph =
      ![w, scalars, vectors, basis, scalarZero, zero, alphabet, eval, vector, graph] := by
    funext i; fin_cases i <;> rfl
  have total (vector : M) (hv : E vector vectors) : ∃! graph,
      Realize E (Fin.snoc (Fin.snoc params vector) graph) vectorCoefficientGraph := by
    obtain ⟨graph, ⟨spec, _, _⟩, _⟩ := existsUnique_vectorCoefficientGraph E model omegaSpec field space setup basisSpec hv
    refine ⟨graph, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc params vector) graph) vectorCoefficientGraph
      rw [env]
      exact (realize_vectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph).mpr spec
    · intro other h
      rw [env] at h
      obtain ⟨code, graphOther, foldOther⟩ :=
        (realize_vectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector other).mp h
      obtain ⟨code', graph', fold'⟩ := spec
      exact basisCombinationGraph_unique E model omegaSpec field space setup basisSpec graphOther graph' foldOther fold'
  obtain ⟨coefficientMap, on, edges⟩ := exists_functionGraph E model vectorCoefficientGraph params vectors total
  have spec (vector graph : M) : EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph := by
    have edge := edges vector graph
    rw [env] at edge
    exact (realize_edge E ![coefficientMap, vector, graph] 0 1 2).symm.trans
      (edge.trans (and_congr_right fun _ => realize_vectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph))
  refine ⟨coefficientMap, on, spec, ?_⟩
  intro vector graph edge
  have ⟨hv, ⟨code, graphSpec, fold⟩⟩ := (spec vector graph).mp edge
  obtain ⟨canonical, ⟨⟨code', graphSpec', fold'⟩, maps, finite⟩, _⟩ :=
    existsUnique_vectorCoefficientGraph E model omegaSpec field space setup basisSpec hv
  have same := basisCombinationGraph_unique E model omegaSpec field space setup basisSpec graphSpec graphSpec' fold fold'
  exact same.symm ▸ ⟨maps, finite⟩

def coordinateValue : Formula 4 := .ex ((edge 0 2 4).conj (edge 4 1 3))

private theorem realize_coordinateValue (coefficientMap basisVector vector value : M) :
    Realize E (Fin.snoc (Fin.snoc ![coefficientMap, basisVector] vector) value) coordinateValue ↔
      ∃ graph, EdgeSpec E coefficientMap vector graph ∧ EdgeSpec E graph basisVector value := by
  simp [coordinateValue, Realize, realize_edge]

/-- Evaluation at a supplied basis vector gives an internal scalar-valued
coordinate function. Linearity is not asserted here. -/
theorem exists_basisCoordinateFunction (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval basisVector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (basisVectorIn : E basisVector basis) :
    ∃ coefficientMap coordinate,
      Realize E ![coefficientMap, vectors] (functionOn 0 1) ∧
      Realize E ![coordinate, vectors, scalars] (mapsTo 0 1 2) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
      (∀ vector value, EdgeSpec E coordinate vector value ↔ E vector vectors ∧
        ∃ graph, EdgeSpec E coefficientMap vector graph ∧ EdgeSpec E graph basisVector value) := by
  obtain ⟨coefficientMap, coeffOn, coeffSpec, graphProperties⟩ :=
    exists_basisCoefficientMap E model omegaSpec field space setup basisSpec
  have total (vector : M) (hv : E vector vectors) : ∃! value,
      Realize E (Fin.snoc (Fin.snoc ![coefficientMap, basisVector] vector) value) coordinateValue := by
    obtain ⟨graph, graphEdge, graphUnique⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffOn).2 vector hv
    have graphMap := (realize_mapsTo E ![graph, basis, scalars] 0 1 2).mp (graphProperties vector graph graphEdge).1
    obtain ⟨value, valueEdge, valueUnique⟩ := ((realize_functionOn E ![graph, basis] 0 1).mp graphMap.1).2 basisVector basisVectorIn
    refine ⟨value, (realize_coordinateValue E coefficientMap basisVector vector value).mpr ⟨graph, graphEdge, valueEdge⟩, ?_⟩
    intro other h
    obtain ⟨graph', graphEdge', valueEdge'⟩ := (realize_coordinateValue E coefficientMap basisVector vector other).mp h
    have same := graphUnique graph' graphEdge'
    subst graph'
    exact valueUnique other valueEdge'
  obtain ⟨coordinate, on, edges⟩ := exists_functionGraph E model coordinateValue ![coefficientMap, basisVector] vectors total
  have spec (vector value : M) : EdgeSpec E coordinate vector value ↔ E vector vectors ∧
      ∃ graph, EdgeSpec E coefficientMap vector graph ∧ EdgeSpec E graph basisVector value :=
    (realize_edge E ![coordinate, vector, value] 0 1 2).symm.trans
      ((edges vector value).trans (and_congr_right fun _ => realize_coordinateValue E coefficientMap basisVector vector value))
  have maps : Realize E ![coordinate, vectors, scalars] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![coordinate, vectors, scalars] 0 1 2).mpr ⟨on, ?_⟩
    intro vector value _ edge
    obtain ⟨_, graph, graphEdge, valueEdge⟩ := (spec vector value).mp edge
    exact ((realize_mapsTo E ![graph, basis, scalars] 0 1 2).mp (graphProperties vector graph graphEdge).1).2
      basisVector value basisVectorIn valueEdge
  exact ⟨coefficientMap, coordinate, coeffOn, maps, coeffSpec, spec⟩

/-- Every nonzero vector has a basis coordinate function which takes a
nonzero value there. Linearity of that function is not asserted here. -/
theorem nonzero_has_nonzero_basisCoordinate (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (vectorIn : E vector vectors) (nonzero : vector ≠ zero) :
    ∃ basisVector coordinate value coefficientMap, E basisVector basis ∧
      Realize E ![coordinate, vectors, scalars] (mapsTo 0 1 2) ∧
      EdgeSpec E coordinate vector value ∧ value ≠ scalarZero ∧
      (∀ x graph, EdgeSpec E coefficientMap x graph ↔ E x vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval x graph) ∧
      (∀ x result, EdgeSpec E coordinate x result ↔ E x vectors ∧
        ∃ graph, EdgeSpec E coefficientMap x graph ∧ EdgeSpec E graph basisVector result) := by
  obtain ⟨code, coefficients, i, value, combination, fold, coefficientEdge, valueNonzero⟩ :=
    InternalBasisNonzero.basis_nonzero_has_nonzero_coefficient E model omegaSpec field space setup basisSpec vectorIn nonzero
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩ := combination
  have coeffInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have tagsInfo := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp
    ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have hi := edge_mem_domain E coeffInfo.1 coefficientEdge
  obtain ⟨basisVector, tagEdge, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagsInfo.1).2 i hi
  have basisIn := tagsInfo.2 i basisVector hi tagEdge
  obtain ⟨graph, _, _, assignment⟩ :=
    exists_coefficientAssignment E model omegaSpec hn field.scalarLaws.addGroup.1 tagsInj coeffMap
  have graphEdge := (assignment.2 basisVector value).mpr ⟨basisIn, .inl ⟨i, tagEdge, coefficientEdge⟩⟩
  have graphSpec : CombinationGraph E w scalars basis scalarZero alphabet code graph :=
    ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩
  obtain ⟨coefficientMap, coordinate, _, coordinateMap, coeffSpec, coordinateSpec⟩ :=
    exists_basisCoordinateFunction E model omegaSpec field space setup basisSpec basisIn
  have coeffEdge := (coeffSpec vector graph).mpr ⟨vectorIn, code, graphSpec, fold⟩
  have coordinateEdge := (coordinateSpec vector value).mpr ⟨vectorIn, graph, coeffEdge, graphEdge⟩
  exact ⟨basisVector, coordinate, value, coefficientMap, basisIn, coordinateMap, coordinateEdge, valueNonzero, coeffSpec, coordinateSpec⟩








end OAI.PartitionConsistency.InternalBasisCoordinates

end

/- InternalBasisCoordinateAddition · Frederico Cançado, CC BY 4.0. -/
section

/-! Addition of the coefficients of encoded basis expansions. -/

namespace OAI.PartitionConsistency.InternalBasisCoordinateAddition

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalZeroWordFold
open InternalGroupTable InternalFunctionVectorSpace InternalLinearBasis InternalIndexedCombination
open InternalAlignedCombinationAddition InternalPointwiseOperations InternalBasisCoordinates
open InternalBasisPaddingInvariant InternalCombinationCodeUnique InternalBasisCoefficientGraph
open InternalBasisCoordinateUniqueness

variable {M : Type*} (E : M → M → Prop)

/-- Add coefficients of aligned combinations pointwise, producing an
encoded combination whose fold is their vector sum. -/
theorem exists_sumCombination (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval n tags coeffA coeffB wordA wordB codeA codeB valueA valueB : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSub : ∀ v, E v basis → E v vectors)
    (tagsInj : Realize E ![tags, n, basis] (injection 0 1 2))
    (coeffMapA : Realize E ![coeffA, n, scalars] (mapsTo 0 1 2))
    (coeffMapB : Realize E ![coeffB, n, scalars] (mapsTo 0 1 2))
    (wordMapA : Realize E ![wordA, n, alphabet] (mapsTo 0 1 2))
    (wordMapB : Realize E ![wordB, n, alphabet] (mapsTo 0 1 2))
    (pairA : OrderedPairSpec E codeA n wordA) (pairB : OrderedPairSpec E codeB n wordB)
    (wordEdgesA : ∀ i letter, EdgeSpec E wordA i letter ↔ E i n ∧
      ∃ a v, EdgeSpec E coeffA i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v)
    (wordEdgesB : ∀ i letter, EdgeSpec E wordB i letter ↔ E i n ∧
      ∃ a v, EdgeSpec E coeffB i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v)
    (foldA : WordFold E w alphabet eval vectors zero codeA valueA)
    (foldB : WordFold E w alphabet eval vectors zero codeB valueB) :
    ∃ sumCoeff sumCode sumWord sumValue,
      Realize E ![sumCoeff, n, scalars] (mapsTo 0 1 2) ∧
      (∀ i c, EdgeSpec E sumCoeff i c ↔ E i n ∧
        ∃ a b, EdgeSpec E coeffA i a ∧ EdgeSpec E coeffB i b ∧ StepValue E scalarAdd a b c) ∧
      Combination E w scalars basis alphabet sumCode sumCoeff ∧
      WordFold E w alphabet eval vectors zero sumCode sumValue ∧ StepValue E add valueA valueB sumValue ∧
      OrderedPairSpec E sumCode n sumWord ∧
      (∀ i letter, EdgeSpec E sumWord i letter ↔ E i n ∧
        ∃ a v, EdgeSpec E sumCoeff i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v) := by
  have scalarGroup := field.scalarLaws.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  obtain ⟨sumCoeff, sumMap, sumEdges⟩ := exists_pointwiseFunction E model scalarCart scalarGroup.2.2.1 coeffMapA coeffMapB
  obtain ⟨sumCode, sumWord, sumCombination, sumPair, sumWordMap, sumWordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 basisSub tagsInj sumMap
  have sumCodeSpec : Realize E ![w, alphabet, sumCode] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, sumCode] 0 1 2).mpr ⟨n, hn, sumWord, sumWordMap, sumPair⟩
  obtain ⟨sumValue, ⟨_, sumFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 sumCodeSpec
  have sumFold' := (realize_wordFold E ![w, alphabet, eval, vectors, zero, sumCode, sumValue] 0 1 2 3 4 5 6).mp sumFold
  have tagInfo := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp
    ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have tagMap : Realize E ![tags, n, vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![tags, n, vectors] 0 1 2).mpr
      ⟨tagInfo.1, fun i v hi edge => basisSub v (tagInfo.2 i v hi edge)⟩
  have infoA := (realize_mapsTo E ![coeffA, n, scalars] 0 1 2).mp coeffMapA
  have infoB := (realize_mapsTo E ![coeffB, n, scalars] 0 1 2).mp coeffMapB
  have pointwise (i a b c : M) (hi : E i n) (ea : EdgeSpec E coeffA i a) (eb : EdgeSpec E coeffB i b)
      (ec : EdgeSpec E sumCoeff i c) : StepValue E scalarAdd a b c := by
    obtain ⟨_, a', b', ea', eb', step⟩ := (sumEdges i c).mp ec
    obtain ⟨_, _, uniqueA⟩ := ((realize_functionOn E ![coeffA, n] 0 1).mp infoA.1).2 i hi
    obtain ⟨_, _, uniqueB⟩ := ((realize_functionOn E ![coeffB, n] 0 1).mp infoB.1).2 i hi
    have eqA := (uniqueA a' ea').trans (uniqueA a ea).symm
    have eqB := (uniqueB b' eb').trans (uniqueB b eb).symm
    subst a'
    subst b'
    exact step
  have sumStep := combinationFold_add_aligned E model omegaSpec hn space setup tagMap coeffMapA coeffMapB sumMap
    wordMapA wordMapB sumWordMap pairA pairB sumPair wordEdgesA wordEdgesB sumWordEdges pointwise foldA foldB sumFold'
  exact ⟨sumCoeff, sumCode, sumWord, sumValue, sumMap, sumEdges, sumCombination, sumFold', sumStep, sumPair, sumWordEdges⟩

/-- The coefficient graphs of a vector sum add pointwise on the basis. -/
theorem basisCoefficientGraph_add (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval x y z graphX graphY graphZ basisVector a b c : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (graphSpecX : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval x graphX)
    (graphSpecY : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval y graphY)
    (graphSpecZ : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval z graphZ)
    (sum : StepValue E add x y z) (basisIn : E basisVector basis)
    (edgeX : EdgeSpec E graphX basisVector a) (edgeY : EdgeSpec E graphY basisVector b)
    (edgeZ : EdgeSpec E graphZ basisVector c) : StepValue E scalarAdd a b c := by
  classical
  obtain ⟨codeX, graphXSpec, foldX⟩ := graphSpecX
  obtain ⟨codeY, graphYSpec, foldY⟩ := graphSpecY
  obtain ⟨codeZ, graphZSpec, foldZ⟩ := graphSpecZ
  have gxCopy := graphXSpec
  have gyCopy := graphYSpec
  have gzCopy := graphZSpec
  obtain ⟨coeffX, nx, tx, wx, hnx, cmx, tix, wmx, px, termsX, assignX⟩ := graphXSpec
  obtain ⟨coeffY, ny, ty, wy, hny, cmy, tiy, wmy, py, termsY, assignY⟩ := graphYSpec
  have combX : Combination E w scalars basis alphabet codeX coeffX := ⟨nx, tx, wx, hnx, cmx, tix, wmx, px, termsX⟩
  have combY : Combination E w scalars basis alphabet codeY coeffY := ⟨ny, ty, wy, hny, cmy, tiy, wmy, py, termsY⟩
  obtain ⟨n, tags, paddedX, ca, ga, wa, paddedY, cb, gb, wb, hn, tagsInj,
    combA, foldA, pairA, wordEdgesA, combB, foldB, pairB, wordEdgesB,
    coeffEdgesA, coeffEdgesB, graphA, graphB, supportA, supportB⟩ :=
    exists_commonTagCombinations E model omegaSpec field space setup basisSpec.1 combX combY foldX foldY
  have sameA := combinationGraph_unique E model graphA gxCopy
  have sameB := combinationGraph_unique E model graphB gyCopy
  subst ga
  subst gb
  obtain ⟨na, ta, fa, _, coeffMapA, _, wordMapA, pairA', _⟩ := combA
  obtain ⟨nb, tb, fb, _, coeffMapB, _, wordMapB, pairB', _⟩ := combB
  obtain ⟨ea, ewa⟩ := orderedPair_injective E pairA' pairA
  obtain ⟨eb, ewb⟩ := orderedPair_injective E pairB' pairB
  subst na
  subst fa
  subst nb
  subst fb
  obtain ⟨sumCoeff, sumCode, sumWord, sumValue, sumMap, sumEdges, sumComb, sumFold, sumStep, sumPair, sumWordEdges⟩ :=
    exists_sumCombination E model omegaSpec hn field space setup basisSpec.1 tagsInj coeffMapA coeffMapB
      wordMapA wordMapB pairA pairB wordEdgesA wordEdgesB foldA foldB
  have xIn := wordFold_result_mem E foldX
  have yIn := wordFold_result_mem E foldY
  have sumIn := wordFold_result_mem E sumFold
  have zIn := wordFold_result_mem E foldZ
  have vectorCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨_, _, uniqueSum⟩ := existsUnique_stepValue E model vectorCart space.additiveGroup.2.2.1 xIn yIn
  have eqSum := (uniqueSum sumValue ⟨sumIn, sumStep⟩).trans (uniqueSum z ⟨zIn, sum⟩).symm
  subst sumValue
  obtain ⟨sumGraph, _, _, sumAssignment⟩ :=
    InternalBasisCoefficientGraph.exists_coefficientAssignment E model omegaSpec hn field.scalarLaws.addGroup.1 tagsInj sumMap
  have sumCombCopy := sumComb
  obtain ⟨ns, ts, ws, _, _, _, sumWordMap, sumPair', _⟩ := sumCombCopy
  obtain ⟨ens, ews⟩ := orderedPair_injective E sumPair' sumPair
  subst ns
  subst ws
  have sumWordInfo := (realize_mapsTo E ![sumWord, n, alphabet] 0 1 2).mp sumWordMap
  have sumTerms (i : M) (hi : E i n) : ∃ d v letter, EdgeSpec E sumCoeff i d ∧
      EdgeSpec E tags i v ∧ EdgeSpec E sumWord i letter ∧ OrderedPairSpec E letter d v := by
    obtain ⟨letter, edge, _⟩ := ((realize_functionOn E ![sumWord, n] 0 1).mp sumWordInfo.1).2 i hi
    obtain ⟨_, d, v, ed, et, pair⟩ := (sumWordEdges i letter).mp edge
    exact ⟨d, v, letter, ed, et, edge, pair⟩
  have sumGraphSpec : CombinationGraph E w scalars basis scalarZero alphabet sumCode sumGraph :=
    ⟨sumCoeff, n, tags, sumWord, hn, sumMap, tagsInj, sumWordMap, sumPair, sumTerms, sumAssignment⟩
  have sameGraph := basisCombinationGraph_unique E model omegaSpec field space setup basisSpec sumGraphSpec gzCopy sumFold foldZ
  subst sumGraph
  have tagInfo := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp
    ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have scalarGroup := field.scalarLaws.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  by_cases occurs : ∃ i, E i n ∧ EdgeSpec E tags i basisVector
  · obtain ⟨i, hi, tag⟩ := occurs
    have caEdge := (coeffEdgesA i a).mpr ⟨hi, basisVector, tag, edgeX⟩
    have cbEdge := (coeffEdgesB i b).mpr ⟨hi, basisVector, tag, edgeY⟩
    have aIn := ((realize_mapsTo E ![ca, n, scalars] 0 1 2).mp coeffMapA).2 i a hi caEdge
    have bIn := ((realize_mapsTo E ![cb, n, scalars] 0 1 2).mp coeffMapB).2 i b hi cbEdge
    obtain ⟨d, ⟨_, scalarStep⟩, _⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 aIn bIn
    have sumCoeffEdge := (sumEdges i d).mpr ⟨hi, a, b, caEdge, cbEdge, scalarStep⟩
    have graphEdge := (sumAssignment.2 basisVector d).mpr ⟨basisIn, .inl ⟨i, tag, sumCoeffEdge⟩⟩
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![graphZ, basis] 0 1).mp sumAssignment.1).2 basisVector basisIn
    have eq := (unique d graphEdge).trans (unique c edgeZ).symm
    exact eq ▸ scalarStep
  · have az : a = scalarZero := by
      by_contra ne
      exact occurs (supportA basisVector a edgeX ne)
    have bz : b = scalarZero := by
      by_contra ne
      exact occurs (supportB basisVector b edgeY ne)
    have noTag : ¬ ∃ i, EdgeSpec E tags i basisVector := by
      rintro ⟨i, edge⟩
      exact occurs ⟨i, edge_mem_domain E tagInfo.1 edge, edge⟩
    have zeroEdge := (sumAssignment.2 basisVector scalarZero).mpr ⟨basisIn, .inr ⟨noTag, rfl⟩⟩
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![graphZ, basis] 0 1).mp sumAssignment.1).2 basisVector basisIn
    have cz := (unique c edgeZ).trans (unique scalarZero zeroEdge).symm
    subst a
    subst b
    subst c
    exact (scalarGroup.2.2.2.2.1 scalarZero scalarGroup.1).1

/-- A coordinate function defined by coefficient-graph evaluation
preserves addition. -/
theorem basisCoordinate_preserves_add (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval coefficientMap coordinate basisVector x y z a b c : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (basisIn : E basisVector basis)
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (coordinateSpec : ∀ vector value, EdgeSpec E coordinate vector value ↔ E vector vectors ∧
      ∃ graph, EdgeSpec E coefficientMap vector graph ∧ EdgeSpec E graph basisVector value)
    (sum : StepValue E add x y z)
    (coordX : EdgeSpec E coordinate x a) (coordY : EdgeSpec E coordinate y b)
    (coordZ : EdgeSpec E coordinate z c) : StepValue E scalarAdd a b c := by
  obtain ⟨_, gx, gxEdge, ea⟩ := (coordinateSpec x a).mp coordX
  obtain ⟨_, gy, gyEdge, eb⟩ := (coordinateSpec y b).mp coordY
  obtain ⟨_, gz, gzEdge, ec⟩ := (coordinateSpec z c).mp coordZ
  exact basisCoefficientGraph_add E model omegaSpec field space setup basisSpec
    ((coeffSpec x gx).mp gxEdge).2 ((coeffSpec y gy).mp gyEdge).2 ((coeffSpec z gz).mp gzEdge).2
    sum basisIn ea eb ec







end OAI.PartitionConsistency.InternalBasisCoordinateAddition

end

/- InternalAdditiveFunctional · Frederico Cançado, CC BY 4.0. -/
section

/-! Internal additive functionals preserve zero and transport finite sums. -/

namespace OAI.PartitionConsistency.InternalAdditiveFunctional

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFiniteIndexedFold InternalAlignedWordFolds

variable {M : Type*} (E : M → M → Prop)

def AdditiveFunctional (vectors scalars addV addS hom : M) : Prop :=
  Realize E ![hom, vectors, scalars] (mapsTo 0 1 2) ∧
  ∀ x y z hx hy hz sum, E x vectors → E y vectors →
    StepValue E addV x y z → EdgeSpec E hom x hx → EdgeSpec E hom y hy → EdgeSpec E hom z hz →
    StepValue E addS hx hy sum → hz = sum

def additiveFunctional {n : ℕ} (vectors scalars addV addS hom : Fin n) : Formula n :=
  let addLaw : Formula 12 := (mem 5 0).imp ((mem 6 0).imp
    ((stepValue 2 5 6 7).imp ((edge 4 5 8).imp ((edge 4 6 9).imp
    ((edge 4 7 10).imp ((stepValue 3 8 9 11).imp (Formula.equal 10 11)))))))
  rename ![vectors, scalars, addV, addS, hom]
    ((mapsTo 4 0 1).conj (.all (.all (.all (.all (.all (.all (.all addLaw))))))))

theorem realize_additiveFunctional {n : ℕ} (v : Fin n → M) (vectors scalars addV addS hom : Fin n) :
    Realize E v (additiveFunctional vectors scalars addV addS hom) ↔
      AdditiveFunctional E (v vectors) (v scalars) (v addV) (v addS) (v hom) := by
  simp [additiveFunctional, AdditiveFunctional, Realize, realize_mapsTo, realize_edge, realize_stepValue,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- An internal additive functional takes the group identity to the identity. -/
theorem additiveFunctional_zero (model : Models E ZF)
    {vectors vectorSquare addV zeroV scalars scalarSquare addS zeroS hom : M}
    (vectorGroup : GroupTable E vectors vectorSquare addV zeroV)
    (scalarGroup : GroupTable E scalars scalarSquare addS zeroS)
    (functional : AdditiveFunctional E vectors scalars addV addS hom) : EdgeSpec E hom zeroV zeroS := by
  have hm := (realize_mapsTo E ![hom, vectors, scalars] 0 1 2).mp functional.1
  obtain ⟨a, edge, unique⟩ := ((realize_functionOn E ![hom, vectors] 0 1).mp hm.1).2 zeroV vectorGroup.1
  have aIn := hm.2 zeroV a vectorGroup.1 edge
  have cart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  obtain ⟨sum, ⟨_, sumStep⟩, _⟩ := existsUnique_stepValue E model cart scalarGroup.2.2.1 aIn aIn
  have same := functional.2 zeroV zeroV zeroV a a a sum vectorGroup.1 vectorGroup.1
    (vectorGroup.2.2.2.2.1 zeroV vectorGroup.1).1 edge edge edge sumStep
  subst sum
  obtain ⟨b, bIn, inverse, _⟩ := scalarGroup.2.2.2.2.2 a aIn
  have equal := scalarGroup.2.2.2.1 a a b a zeroS zeroS a aIn aIn bIn sumStep inverse inverse
    (scalarGroup.2.2.2.2.1 a aIn).2
  exact equal ▸ edge

/-- Additivity yields the step compatibility required by aligned-fold
simulation, without adding an extra homomorphism assumption. -/
theorem additiveFunctional_operationImage
    {vectors vectorSquare addV zeroV scalars addS hom x y x' y' z z' : M}
    (vectorGroup : GroupTable E vectors vectorSquare addV zeroV)
    (functional : AdditiveFunctional E vectors scalars addV addS hom)
    (hx : E x vectors) (hy : E y vectors)
    (ex : EdgeSpec E hom x x') (ey : EdgeSpec E hom y y')
    (sumV : StepValue E addV x y z) (sumS : StepValue E addS x' y' z') : EdgeSpec E hom z z' := by
  have vectorCart : Realize E ![vectorSquare, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![vectorSquare, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![vectorSquare, vectors] 0 1 1).mp vectorGroup.2.1)
  obtain ⟨pair, pairSpec, edge⟩ := sumV
  have pairIn := ((realize_cartesian E ![vectorSquare, vectors, vectors] 0 1 2).mp vectorCart pair).mpr
    ⟨x, y, hx, hy, pairSpec⟩
  have zIn := ((realize_mapsTo E ![addV, vectorSquare, vectors] 0 1 2).mp vectorGroup.2.2.1).2 pair z pairIn edge
  have hm := (realize_mapsTo E ![hom, vectors, scalars] 0 1 2).mp functional.1
  obtain ⟨image, imageEdge, _⟩ := ((realize_functionOn E ![hom, vectors] 0 1).mp hm.1).2 z zIn
  have eq := functional.2 x y z x' y' image z' hx hy ⟨pair, pairSpec, edge⟩ ex ey imageEdge sumS
  exact eq ▸ imageEdge

/-- The values of an additive functional on a finite family form a
normalized scalar fold whenever the functional maps their vector sum to one. -/
theorem additiveFunctional_normalizes_fold (model : Models E ZF)
    {w vectors vectorSquare addV zeroV scalars scalarSquare addS zeroS one indexSet units vectorSum hom : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (vectorGroup : GroupTable E vectors vectorSquare addV zeroV)
    (scalarGroup : GroupTable E scalars scalarSquare addS zeroS)
    (functional : AdditiveFunctional E vectors scalars addV addS hom)
    (unitsMap : Realize E ![units, indexSet, vectors] (mapsTo 0 1 2))
    (vectorFold : FiniteIndexedFold E w vectors addV zeroV indexSet units vectorSum)
    (sumImage : EdgeSpec E hom vectorSum one) :
    ∃ weights, Realize E ![weights, indexSet, scalars] (mapsTo 0 1 2) ∧
      (∀ c a, EdgeSpec E weights c a ↔ E c indexSet ∧ ∃ vector,
        EdgeSpec E units c vector ∧ EdgeSpec E hom vector a) ∧
      FiniteIndexedFold E w scalars addS zeroS indexSet weights one := by
  apply exists_normalizedImageFold E model omegaSpec scalarGroup unitsMap functional.1 vectorFold
    (additiveFunctional_zero E model vectorGroup scalarGroup functional) sumImage
  intro x y x' y' z z' hx hy _ _ ex ey sumV sumS
  exact additiveFunctional_operationImage E vectorGroup functional hx hy ex ey sumV sumS






end OAI.PartitionConsistency.InternalAdditiveFunctional

end

/- InternalFiniteFoldScaling · Frederico Cançado, CC BY 4.0. -/
section

/-! Scalar multiplication commutes with internally finite scalar folds. -/

namespace OAI.PartitionConsistency.InternalFiniteFoldScaling

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionVectorSpace InternalAdditiveFunctional
open InternalFiniteIndexedFold InternalZeroWordFold InternalEnumerationReordering InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

/-- Multiplication by a fixed scalar is an internal additive functional. -/
theorem exists_scalarMultiplier (model : Models E ZF)
    {scalars square add mul zero one scalar : M}
    (laws : ScalarLaws E scalars square add mul zero one) (scalarIn : E scalar scalars) :
    ∃ multiplier, AdditiveFunctional E scalars scalars add add multiplier ∧
      ∀ x y, EdgeSpec E multiplier x y ↔ E x scalars ∧ StepValue E mul scalar x y := by
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp laws.addGroup.2.1)
  let p : Formula 4 := stepValue 0 1 2 3
  have meaning (x y : M) : Realize E (Fin.snoc (Fin.snoc ![mul, scalar] x) y) p ↔ StepValue E mul scalar x y :=
    realize_stepValue E _ 0 1 2 3
  have total (x : M) (hx : E x scalars) : ∃! y, Realize E (Fin.snoc (Fin.snoc ![mul, scalar] x) y) p := by
    obtain ⟨y, ⟨_, step⟩, unique⟩ := existsUnique_stepValue E model cart laws.mulMap scalarIn hx
    refine ⟨y, (meaning x y).mpr step, ?_⟩
    intro z hz
    have zStep := (meaning x z).mp hz
    obtain ⟨pair, pairSpec, edge⟩ := zStep
    have pairIn := ((realize_cartesian E ![square, scalars, scalars] 0 1 2).mp cart pair).mpr
      ⟨scalar, x, scalarIn, hx, pairSpec⟩
    have zIn := ((realize_mapsTo E ![mul, square, scalars] 0 1 2).mp laws.mulMap).2 pair z pairIn edge
    exact unique z ⟨zIn, pair, pairSpec, edge⟩
  obtain ⟨multiplier, graph, edges⟩ := exists_functionGraph E model p ![mul, scalar] scalars total
  have edge (x y : M) : EdgeSpec E multiplier x y ↔ E x scalars ∧ StepValue E mul scalar x y :=
    (realize_edge E ![multiplier, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => meaning x y))
  have outMem (x y : M) (hx : E x scalars) (step : StepValue E mul scalar x y) : E y scalars := by
    obtain ⟨pair, pairSpec, pairEdge⟩ := step
    have pairIn := ((realize_cartesian E ![square, scalars, scalars] 0 1 2).mp cart pair).mpr
      ⟨scalar, x, scalarIn, hx, pairSpec⟩
    exact ((realize_mapsTo E ![mul, square, scalars] 0 1 2).mp laws.mulMap).2 pair y pairIn pairEdge
  have maps : Realize E ![multiplier, scalars, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![multiplier, scalars, scalars] 0 1 2).mpr
      ⟨graph, fun x y hx h => outMem x y hx ((edge x y).mp h).2⟩
  refine ⟨multiplier, ⟨maps, ?_⟩, edge⟩
  intro x y xy ax ay axy sum hx hy xyStep hax hay haxy sumStep
  have axStep := ((edge x ax).mp hax).2
  have ayStep := ((edge y ay).mp hay).2
  have axyStep := ((edge xy axy).mp haxy).2
  exact laws.vectorDistrib scalar x y xy ax ay axy sum scalarIn hx hy xyStep axStep ayStep axyStep sumStep

/-- A scalar multiple of every term has a fold equal to the same scalar
multiple of the original fold, with no reordering assumption. -/
theorem finiteIndexedFold_scale (model : Models E ZF)
    {w scalars square add mul zero one indexSet values sum scalar scaledSum : M}
    (omegaSpec : Realize E ![w] (omega 0)) (laws : ScalarLaws E scalars square add mul zero one)
    (scalarIn : E scalar scalars) (valuesMap : Realize E ![values, indexSet, scalars] (mapsTo 0 1 2))
    (fold : FiniteIndexedFold E w scalars add zero indexSet values sum)
    (scaleSum : StepValue E mul scalar sum scaledSum) :
    ∃ scaled, Realize E ![scaled, indexSet, scalars] (mapsTo 0 1 2) ∧
      (∀ c a, EdgeSpec E scaled c a ↔ E c indexSet ∧ ∃ v,
        EdgeSpec E values c v ∧ StepValue E mul scalar v a) ∧
      FiniteIndexedFold E w scalars add zero indexSet scaled scaledSum := by
  obtain ⟨multiplier, functional, multiplierEdges⟩ := exists_scalarMultiplier E model laws scalarIn
  have sumIn : E sum scalars := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, sumFold⟩ := fold
    exact wordFold_result_mem E sumFold
  have image : EdgeSpec E multiplier sum scaledSum := (multiplierEdges sum scaledSum).mpr ⟨sumIn, scaleSum⟩
  obtain ⟨scaled, scaledMap, scaledEdges, scaledFold⟩ := additiveFunctional_normalizes_fold E model omegaSpec
    laws.addGroup laws.addGroup functional valuesMap fold image
  refine ⟨scaled, scaledMap, ?_, scaledFold⟩
  intro c a
  rw [scaledEdges c a]
  constructor
  · rintro ⟨hc, v, ev, image⟩
    exact ⟨hc, v, ev, ((multiplierEdges v a).mp image).2⟩
  · rintro ⟨hc, v, ev, step⟩
    have vIn := ((realize_mapsTo E ![values, indexSet, scalars] 0 1 2).mp valuesMap).2 c v hc ev
    exact ⟨hc, v, ev, (multiplierEdges v a).mpr ⟨vIn, step⟩⟩

/-- If two finite-indexed value functions differ by pointwise scaling,
their fold results differ by the same scaling, assuming folds are invariant
under reordering. -/
theorem finiteIndexedFold_scale_of_pointwise (model : Models E ZF)
    {w scalars square add mul zero one indexSet values scaledValues sum scaledSum scalar : M}
    (omegaSpec : Realize E ![w] (omega 0)) (laws : ScalarLaws E scalars square add mul zero one)
    (scalarIn : E scalar scalars)
    (valuesMap : Realize E ![values, indexSet, scalars] (mapsTo 0 1 2))
    (scaledMap : Realize E ![scaledValues, indexSet, scalars] (mapsTo 0 1 2))
    (pointwise : ∀ c x y, E c indexSet → EdgeSpec E values c x → EdgeSpec E scaledValues c y →
      StepValue E mul scalar x y)
    (fold : FiniteIndexedFold E w scalars add zero indexSet values sum)
    (scaledFold : FiniteIndexedFold E w scalars add zero indexSet scaledValues scaledSum)
    (invariant : ∀ x y a b, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x a → WordFold E w scalars add scalars zero y b → a = b) :
    StepValue E mul scalar sum scaledSum := by
  have sumIn : E sum scalars := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, sumFold⟩ := fold
    exact wordFold_result_mem E sumFold
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp laws.addGroup.2.1)
  obtain ⟨canonicalSum, ⟨_, canonicalStep⟩, _⟩ := existsUnique_stepValue E model cart laws.mulMap scalarIn sumIn
  obtain ⟨canonical, canonicalMap, canonicalEdges, canonicalFold⟩ :=
    finiteIndexedFold_scale E model omegaSpec laws scalarIn valuesMap fold canonicalStep
  have vm := (realize_mapsTo E ![values, indexSet, scalars] 0 1 2).mp valuesMap
  have sm := (realize_mapsTo E ![scaledValues, indexSet, scalars] 0 1 2).mp scaledMap
  have cm := (realize_mapsTo E ![canonical, indexSet, scalars] 0 1 2).mp canonicalMap
  have same : canonical = scaledValues := graph_eq_of_edges E model cm.1 sm.1 (by
    intro c y
    constructor
    · intro edge
      obtain ⟨hc, x, ex, scale⟩ := (canonicalEdges c y).mp edge
      obtain ⟨actual, actualEdge, _⟩ := ((realize_functionOn E ![scaledValues, indexSet] 0 1).mp sm.1).2 c hc
      have actualIn := sm.2 c actual hc actualEdge
      have yIn := cm.2 c y hc edge
      have xIn := vm.2 c x hc ex
      obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart laws.mulMap scalarIn xIn
      have eq := (unique y ⟨yIn, scale⟩).trans (unique actual ⟨actualIn, pointwise c x actual hc ex actualEdge⟩).symm
      exact eq.symm ▸ actualEdge
    · intro edge
      have hc := InternalWordInduction.edge_mem_domain E sm.1 edge
      obtain ⟨x, ex, _⟩ := ((realize_functionOn E ![values, indexSet] 0 1).mp vm.1).2 c hc
      exact (canonicalEdges c y).mpr ⟨hc, x, ex, pointwise c x y hc ex edge⟩)
  subst canonical
  have eq := finiteIndexedFold_unique_of_reordering E model invariant canonicalFold scaledFold
  exact eq ▸ canonicalStep






end OAI.PartitionConsistency.InternalFiniteFoldScaling

end

/- InternalBasisCoordinateScaling · Frederico Cançado, CC BY 4.0. -/
section

/-! Scalar multiplication for internal basis coordinate constructions. -/

namespace OAI.PartitionConsistency.InternalBasisCoordinateScaling

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalZeroWordFold
open InternalGroupTable InternalFunctionVectorSpace InternalLinearBasis InternalAdditiveFunctional
open InternalAlignedWordFolds InternalAlignedCombinationAddition InternalCombinationReordering
open InternalFiniteFoldScaling InternalBasisCoordinates InternalBasisCoefficientGraph
open InternalCombinationCodeUnique InternalBasisCoordinateUniqueness InternalIndexedCombination

variable {M : Type*} (E : M → M → Prop)

/-- Multiplication by a fixed scalar is an internally defined additive
endomorphism of the vector space. -/
theorem exists_vectorMultiplier (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action scalar : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (scalarIn : E scalar scalars) :
    ∃ multiplier, AdditiveFunctional E vectors vectors add add multiplier ∧
      ∀ v result, EdgeSpec E multiplier v result ↔ E v vectors ∧ StepValue E action scalar v result := by
  let p : Formula 4 := stepValue 0 1 2 3
  have meaning (v result : M) : Realize E (Fin.snoc (Fin.snoc ![action, scalar] v) result) p ↔
      StepValue E action scalar v result := realize_stepValue E _ 0 1 2 3
  have actionInfo := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  have total (v : M) (hv : E v vectors) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![action, scalar] v) result) p := by
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model scalar v
    have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
      ⟨scalar, v, scalarIn, hv, ordered⟩
    obtain ⟨result, edge, unique⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionInfo.1).2 pair pairIn
    refine ⟨result, (meaning v result).mpr ⟨pair, ordered, edge⟩, ?_⟩
    intro other h
    obtain ⟨pair', ordered', edge'⟩ := (meaning v other).mp h
    have eq := orderedPair_unique E model ordered' ordered
    subst pair'
    exact unique other edge'
  obtain ⟨multiplier, on, edges⟩ := exists_functionGraph E model p ![action, scalar] vectors total
  have spec (v result : M) : EdgeSpec E multiplier v result ↔ E v vectors ∧ StepValue E action scalar v result :=
    (realize_edge E ![multiplier, v, result] 0 1 2).symm.trans
      ((edges v result).trans (and_congr_right fun _ => meaning v result))
  have maps : Realize E ![multiplier, vectors, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![multiplier, vectors, vectors] 0 1 2).mpr ⟨on, ?_⟩
    intro v result hv edge
    obtain ⟨_, pair, ordered, pairEdge⟩ := (spec v result).mp edge
    have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
      ⟨scalar, v, scalarIn, hv, ordered⟩
    exact actionInfo.2 pair result pairIn pairEdge
  refine ⟨multiplier, ⟨maps, ?_⟩, spec⟩
  intro x y xy sx sy sxy sum hx hy xyStep esx esy esxy sumStep
  exact space.vectorDistrib scalar x y xy sx sy sxy sum scalarIn hx hy xyStep
    ((spec x sx).mp esx).2 ((spec y sy).mp esy).2 ((spec xy sxy).mp esxy).2 sumStep

/-- Pointwise scaling of coefficients in two aligned combination words
scales their vector-fold values. -/
theorem combinationFold_scale_aligned (model : Models E ZF)
    {w scalars scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval scalar n tags coeffA coeffB wordA wordB codeA codeB outA outB : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (scalarIn : E scalar scalars)
    (tagMap : Realize E ![tags, n, vectors] (mapsTo 0 1 2))
    (coeffMapA : Realize E ![coeffA, n, scalars] (mapsTo 0 1 2))
    (coeffMapB : Realize E ![coeffB, n, scalars] (mapsTo 0 1 2))
    (wordMapA : Realize E ![wordA, n, alphabet] (mapsTo 0 1 2))
    (wordMapB : Realize E ![wordB, n, alphabet] (mapsTo 0 1 2))
    (pairA : OrderedPairSpec E codeA n wordA) (pairB : OrderedPairSpec E codeB n wordB)
    (wordEdgesA : ∀ i letter, EdgeSpec E wordA i letter ↔ E i n ∧
      ∃ a v, EdgeSpec E coeffA i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v)
    (wordEdgesB : ∀ i letter, EdgeSpec E wordB i letter ↔ E i n ∧
      ∃ a v, EdgeSpec E coeffB i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v)
    (pointwise : ∀ i a b, E i n → EdgeSpec E coeffA i a → EdgeSpec E coeffB i b → StepValue E scalarMul scalar a b)
    (foldA : WordFold E w alphabet eval vectors zero codeA outA)
    (foldB : WordFold E w alphabet eval vectors zero codeB outB) : StepValue E action scalar outA outB := by
  obtain ⟨letterMap, letterMapSpec, letterSpec⟩ := exists_scaledLetterMap E model setup.1 space.productCart space.actionMap
  obtain ⟨scaledA, scaledCodeA, scaledMapA, scaledPairA, scaledEdgesA, scaledFoldA⟩ :=
    exists_scaledWordFold E model omegaSpec hn space.additiveGroup space.actionMap setup letterMapSpec letterSpec wordMapA pairA foldA
  obtain ⟨scaledB, scaledCodeB, scaledMapB, scaledPairB, scaledEdgesB, scaledFoldB⟩ :=
    exists_scaledWordFold E model omegaSpec hn space.additiveGroup space.actionMap setup letterMapSpec letterSpec wordMapB pairB foldB
  obtain ⟨multiplier, functional, multiplierSpec⟩ := exists_vectorMultiplier E model space scalarIn
  have multiplierInfo := (realize_mapsTo E ![multiplier, vectors, vectors] 0 1 2).mp functional.1
  have tagInfo := (realize_mapsTo E ![tags, n, vectors] 0 1 2).mp tagMap
  have coeffInfoA := (realize_mapsTo E ![coeffA, n, scalars] 0 1 2).mp coeffMapA
  have coeffInfoB := (realize_mapsTo E ![coeffB, n, scalars] 0 1 2).mp coeffMapB
  have scaledInfoA := (realize_mapsTo E ![scaledA, n, vectors] 0 1 2).mp scaledMapA
  have scaledTerm (word coeff scaled : M)
      (wordEdges : ∀ i letter, EdgeSpec E word i letter ↔ E i n ∧
        ∃ a v, EdgeSpec E coeff i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v)
      (scaledEdges : ∀ i result, EdgeSpec E scaled i result ↔ E i n ∧
        ∃ letter, EdgeSpec E word i letter ∧ EdgeSpec E letterMap letter result)
      (i result : M) (edge : EdgeSpec E scaled i result) :
      ∃ a v, EdgeSpec E coeff i a ∧ EdgeSpec E tags i v ∧ StepValue E action a v result := by
    obtain ⟨_, letter, wordEdge, letterEdge⟩ := (scaledEdges i result).mp edge
    obtain ⟨_, a, v, ca, tv, pair⟩ := (wordEdges i letter).mp wordEdge
    obtain ⟨_, a', v', pair', step⟩ := (letterSpec letter result).mp letterEdge
    obtain ⟨eqA, eqV⟩ := orderedPair_injective E pair' pair
    subst a'
    subst v'
    exact ⟨a, v, ca, tv, step⟩
  have aligned (i av bv : M) (hi : E i n) (ea : EdgeSpec E scaledA i av)
      (eb : EdgeSpec E scaledB i bv) : EdgeSpec E multiplier av bv := by
    obtain ⟨a, va, ca, ta, actionA⟩ := scaledTerm wordA coeffA scaledA wordEdgesA scaledEdgesA i av ea
    obtain ⟨b, vb, cb, tb, actionB⟩ := scaledTerm wordB coeffB scaledB wordEdgesB scaledEdgesB i bv eb
    obtain ⟨_, _, uniqueTag⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagInfo.1).2 i hi
    have eq := (uniqueTag vb tb).trans (uniqueTag va ta).symm
    subst vb
    have avIn := scaledInfoA.2 i av hi ea
    obtain ⟨image, imageEdge, _⟩ := ((realize_functionOn E ![multiplier, vectors] 0 1).mp multiplierInfo.1).2 av avIn
    have imageStep := ((multiplierSpec av image).mp imageEdge).2
    have same := space.actionAssoc scalar a b va av image bv scalarIn (coeffInfoA.2 i a hi ca)
      (coeffInfoB.2 i b hi cb) (tagInfo.2 i va hi ta) (pointwise i a b hi ca cb) actionA imageStep actionB
    exact same ▸ imageEdge
  have zeroImage := additiveFunctional_zero E model space.additiveGroup space.additiveGroup functional
  have image := wordFold_operationHom E model omegaSpec scaledPairA scaledPairB scaledFoldA scaledFoldB aligned zeroImage
    (by
      intro x y x' y' z z' hx hy hx' hy' ex ey sumV sumS
      exact additiveFunctional_operationImage E space.additiveGroup functional hx hy ex ey sumV sumS)
  exact ((multiplierSpec outA outB).mp image).2

/-- A combination presentation determines exactly the letter at each
index from the corresponding scalar and tag. -/
theorem combination_wordEdges (model : Models E ZF)
    {w scalars basis alphabet code coefficients : M}
    (combination : Combination E w scalars basis alphabet code coefficients) :
    ∃ n tags word, E n w ∧ Realize E ![coefficients, n, scalars] (mapsTo 0 1 2) ∧
      Realize E ![tags, n, basis] (injection 0 1 2) ∧
      Realize E ![word, n, alphabet] (mapsTo 0 1 2) ∧ OrderedPairSpec E code n word ∧
      (∀ i, E i n → ∃ a v letter, EdgeSpec E coefficients i a ∧ EdgeSpec E tags i v ∧
        EdgeSpec E word i letter ∧ OrderedPairSpec E letter a v) ∧
      ∀ i letter, EdgeSpec E word i letter ↔ E i n ∧
        ∃ a v, EdgeSpec E coefficients i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v := by
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩ := combination
  have ci := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have ti := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp
    ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have wi := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap
  refine ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, ?_⟩
  intro i letter
  constructor
  · intro edge
    have hi := edge_mem_domain E wi.1 edge
    obtain ⟨a, v, l, ca, tv, wl, lp⟩ := terms i hi
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![word, n] 0 1).mp wi.1).2 i hi
    have eq := (unique l wl).trans (unique letter edge).symm
    subst l
    exact ⟨hi, a, v, ca, tv, lp⟩
  · rintro ⟨hi, a, v, ca, tv, lp⟩
    obtain ⟨a', v', l, ca', tv', wl, lp'⟩ := terms i hi
    obtain ⟨_, _, uniqueC⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp ci.1).2 i hi
    obtain ⟨_, _, uniqueT⟩ := ((realize_functionOn E ![tags, n] 0 1).mp ti.1).2 i hi
    have ea := (uniqueC a' ca').trans (uniqueC a ca).symm
    have ev := (uniqueT v' tv').trans (uniqueT v tv).symm
    subst a'
    subst v'
    have eq := orderedPair_unique E model lp' lp
    exact eq ▸ wl

/-- Coefficient graphs commute with scalar multiplication at every basis
vector. -/
theorem basisCoefficientGraph_scale (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval scalar x y graphX graphY basisVector a b : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (scalarIn : E scalar scalars) (basisIn : E basisVector basis)
    (graphSpecX : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval x graphX)
    (graphSpecY : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval y graphY)
    (scale : StepValue E action scalar x y)
    (edgeX : EdgeSpec E graphX basisVector a) (edgeY : EdgeSpec E graphY basisVector b) :
    StepValue E scalarMul scalar a b := by
  classical
  obtain ⟨codeX, graphXSpec, foldX⟩ := graphSpecX
  obtain ⟨codeY, graphYSpec, foldY⟩ := graphSpecY
  have graphXCopy := graphXSpec
  obtain ⟨coeffX, nx, tx, wx, hnx, cmx, tix, wmx, px, termsX, assignX⟩ := graphXSpec
  have combX : Combination E w scalars basis alphabet codeX coeffX := ⟨nx, tx, wx, hnx, cmx, tix, wmx, px, termsX⟩
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, wordEdges⟩ :=
    combination_wordEdges E model combX
  obtain ⟨graph, _, _, assignment⟩ :=
    exists_coefficientAssignment E model omegaSpec hn field.scalarLaws.addGroup.1 tagsInj coeffMap
  have graphSpec : CombinationGraph E w scalars basis scalarZero alphabet codeX graph :=
    ⟨coeffX, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩
  have eqGraph := combinationGraph_unique E model graphSpec graphXCopy
  subst graph
  obtain ⟨multiplier, multiplierFunctional, multiplierEdges⟩ :=
    exists_scalarMultiplier E model field.scalarLaws scalarIn
  obtain ⟨scaledCoeff, scaledMap, scaledEdges⟩ := exists_composition E model coeffMap multiplierFunctional.1
  obtain ⟨scaledCode, scaledWord, scaledComb, scaledPair, scaledWordMap, scaledWordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 basisSpec.1 tagsInj scaledMap
  have scaledCodeSpec : Realize E ![w, alphabet, scaledCode] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, scaledCode] 0 1 2).mpr ⟨n, hn, scaledWord, scaledWordMap, scaledPair⟩
  obtain ⟨scaledValue, ⟨scaledValueIn, scaledFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 scaledCodeSpec
  have scaledFold' := (realize_wordFold E ![w, alphabet, eval, vectors, zero, scaledCode, scaledValue] 0 1 2 3 4 5 6).mp scaledFold
  have tagInfo := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp
    ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have coeffInfo := (realize_mapsTo E ![coeffX, n, scalars] 0 1 2).mp coeffMap
  have tagMap : Realize E ![tags, n, vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![tags, n, vectors] 0 1 2).mpr
      ⟨tagInfo.1, fun i v hi edge => basisSpec.1 v (tagInfo.2 i v hi edge)⟩
  have pointwise (i a b : M) (hi : E i n) (ea : EdgeSpec E coeffX i a) (eb : EdgeSpec E scaledCoeff i b) :
      StepValue E scalarMul scalar a b := by
    obtain ⟨_, a', ea', multEdge⟩ := (scaledEdges i b).mp eb
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![coeffX, n] 0 1).mp coeffInfo.1).2 i hi
    have eq := (unique a' ea').trans (unique a ea).symm
    subst a'
    exact ((multiplierEdges a b).mp multEdge).2
  have vectorScale := combinationFold_scale_aligned E model omegaSpec hn space setup scalarIn tagMap coeffMap scaledMap
    wordMap scaledWordMap pair scaledPair wordEdges scaledWordEdges pointwise foldX scaledFold'
  have xIn := wordFold_result_mem E foldX
  have yIn := wordFold_result_mem E foldY
  have actionInfo := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  obtain ⟨inputPair, inputOrdered⟩ := orderedPair_exists E model scalar x
  have inputIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart inputPair).mpr
    ⟨scalar, x, scalarIn, xIn, inputOrdered⟩
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionInfo.1).2 inputPair inputIn
  have scaleEdge (out : M) (step : StepValue E action scalar x out) : EdgeSpec E action inputPair out := by
    obtain ⟨p, hp, edge⟩ := step
    have eq := orderedPair_unique E model hp inputOrdered
    exact eq ▸ edge
  have sameValue := (unique scaledValue (scaleEdge scaledValue vectorScale)).trans (unique y (scaleEdge y scale)).symm
  subst scaledValue
  obtain ⟨scaledGraph, _, _, scaledAssignment⟩ :=
    exists_coefficientAssignment E model omegaSpec hn field.scalarLaws.addGroup.1 tagsInj scaledMap
  have scaledTerms (i : M) (hi : E i n) : ∃ d v letter, EdgeSpec E scaledCoeff i d ∧
      EdgeSpec E tags i v ∧ EdgeSpec E scaledWord i letter ∧ OrderedPairSpec E letter d v := by
    have info := (realize_mapsTo E ![scaledWord, n, alphabet] 0 1 2).mp scaledWordMap
    obtain ⟨letter, edge, _⟩ := ((realize_functionOn E ![scaledWord, n] 0 1).mp info.1).2 i hi
    obtain ⟨_, d, v, ed, et, lp⟩ := (scaledWordEdges i letter).mp edge
    exact ⟨d, v, letter, ed, et, edge, lp⟩
  have scaledGraphSpec : CombinationGraph E w scalars basis scalarZero alphabet scaledCode scaledGraph :=
    ⟨scaledCoeff, n, tags, scaledWord, hn, scaledMap, tagsInj, scaledWordMap, scaledPair, scaledTerms, scaledAssignment⟩
  have sameGraph := basisCombinationGraph_unique E model omegaSpec field space setup basisSpec scaledGraphSpec graphYSpec scaledFold' foldY
  subst scaledGraph
  have scalarGroup := field.scalarLaws.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  by_cases occurs : ∃ i, E i n ∧ EdgeSpec E tags i basisVector
  · obtain ⟨i, hi, tag⟩ := occurs
    have aIn : E a scalars := by
      have ca : EdgeSpec E coeffX i a := by
        have graphValue := ((assignment.2 basisVector a).mp edgeX).2
        rcases graphValue with ⟨j, tj, cj⟩ | ⟨absent, _⟩
        · have injInfo := (realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj
          have eq := injInfo.2 j i basisVector (edge_mem_domain E tagInfo.1 tj) hi tj tag
          subst j
          exact cj
        · exact (absent ⟨i, tag⟩).elim
      exact coeffInfo.2 i a hi ca
    obtain ⟨d, ⟨_, scalarStep⟩, _⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap scalarIn aIn
    have ca : EdgeSpec E coeffX i a := by
      rcases ((assignment.2 basisVector a).mp edgeX).2 with ⟨j, tj, cj⟩ | ⟨absent, _⟩
      · have injInfo := (realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj
        have eq := injInfo.2 j i basisVector (edge_mem_domain E tagInfo.1 tj) hi tj tag
        subst j
        exact cj
      · exact (absent ⟨i, tag⟩).elim
    have multiplierEdge := (multiplierEdges a d).mpr ⟨aIn, scalarStep⟩
    have scaledCoeffEdge := (scaledEdges i d).mpr ⟨hi, a, ca, multiplierEdge⟩
    have graphEdge := (scaledAssignment.2 basisVector d).mpr ⟨basisIn, .inl ⟨i, tag, scaledCoeffEdge⟩⟩
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![graphY, basis] 0 1).mp scaledAssignment.1).2 basisVector basisIn
    have eq := (unique d graphEdge).trans (unique b edgeY).symm
    exact eq ▸ scalarStep
  · have noTag : ¬ ∃ i, EdgeSpec E tags i basisVector := by
      rintro ⟨i, edge⟩
      exact occurs ⟨i, edge_mem_domain E tagInfo.1 edge, edge⟩
    have az := ((assignment.2 basisVector a).mp edgeX).2
    have eqA : a = scalarZero := by
      rcases az with ⟨i, tag, _⟩ | ⟨_, eq⟩
      · exact (noTag ⟨i, tag⟩).elim
      · exact eq
    have zeroEdge := (scaledAssignment.2 basisVector scalarZero).mpr ⟨basisIn, .inr ⟨noTag, rfl⟩⟩
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![graphY, basis] 0 1).mp scaledAssignment.1).2 basisVector basisIn
    have eqB := (unique b edgeY).trans (unique scalarZero zeroEdge).symm
    subst a
    subst b
    exact field.scalarLaws.zeroAbsorbs scalar scalarIn

/-- A coordinate function defined by coefficient-graph evaluation
commutes with scalar multiplication. -/
theorem basisCoordinate_preserves_scalar (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval coefficientMap coordinate basisVector scalar x y a b : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (basisIn : E basisVector basis) (scalarIn : E scalar scalars)
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (coordinateSpec : ∀ vector value, EdgeSpec E coordinate vector value ↔ E vector vectors ∧
      ∃ graph, EdgeSpec E coefficientMap vector graph ∧ EdgeSpec E graph basisVector value)
    (scale : StepValue E action scalar x y)
    (coordX : EdgeSpec E coordinate x a) (coordY : EdgeSpec E coordinate y b) : StepValue E scalarMul scalar a b := by
  obtain ⟨_, gx, gxEdge, ea⟩ := (coordinateSpec x a).mp coordX
  obtain ⟨_, gy, gyEdge, eb⟩ := (coordinateSpec y b).mp coordY
  exact basisCoefficientGraph_scale E model omegaSpec field space setup basisSpec scalarIn basisIn
    ((coeffSpec x gx).mp gxEdge).2 ((coeffSpec y gy).mp gyEdge).2 scale ea eb

/-- Each supplied basis vector induces an internal additive and
scalar-preserving coordinate functional. -/
theorem exists_linearBasisCoordinate (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval basisVector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (basisIn : E basisVector basis) :
    ∃ coordinate, AdditiveFunctional E vectors scalars add scalarAdd coordinate ∧
      (∀ scalar x y a b, E scalar scalars → E x vectors → StepValue E action scalar x y →
        EdgeSpec E coordinate x a → EdgeSpec E coordinate y b → StepValue E scalarMul scalar a b) ∧
      ∃ coefficientMap,
        (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
          VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
        (∀ vector value, EdgeSpec E coordinate vector value ↔ E vector vectors ∧
          ∃ graph, EdgeSpec E coefficientMap vector graph ∧ EdgeSpec E graph basisVector value) := by
  obtain ⟨coefficientMap, coordinate, _, coordinateMap, coeffSpec, coordinateSpec⟩ :=
    exists_basisCoordinateFunction E model omegaSpec field space setup basisSpec basisIn
  have scalarGroup := field.scalarLaws.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have coordInfo := (realize_mapsTo E ![coordinate, vectors, scalars] 0 1 2).mp coordinateMap
  have additive : AdditiveFunctional E vectors scalars add scalarAdd coordinate := by
    refine ⟨coordinateMap, ?_⟩
    intro x y z a b c sum hx hy sumVector ea eb ec sumScalar
    have step := InternalBasisCoordinateAddition.basisCoordinate_preserves_add E model omegaSpec field space setup basisSpec
      basisIn coeffSpec coordinateSpec sumVector ea eb ec
    have ain := coordInfo.2 x a hx ea
    have bin := coordInfo.2 y b hy eb
    have cin := ((realize_mapsTo E ![coordinate, vectors, scalars] 0 1 2).mp coordinateMap).2 z c
      ((coordinateSpec z c).mp ec).1 ec
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 ain bin
    have sumIn : E sum scalars := by
      obtain ⟨p, ordered, edge⟩ := sumScalar
      have hp := ((realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mp scalarCart p).mpr ⟨a, b, ain, bin, ordered⟩
      exact ((realize_mapsTo E ![scalarAdd, scalarSquare, scalars] 0 1 2).mp scalarGroup.2.2.1).2 p sum hp edge
    exact (unique c ⟨cin, step⟩).trans (unique sum ⟨sumIn, sumScalar⟩).symm
  refine ⟨coordinate, additive, ?_, coefficientMap, coeffSpec, coordinateSpec⟩
  intro scalar x y a b hs hx actionStep ex ey
  exact basisCoordinate_preserves_scalar E model omegaSpec field space setup basisSpec basisIn hs coeffSpec coordinateSpec actionStep ex ey

/-- Every nonzero vector is separated from zero by an internal linear
functional taking a nonzero scalar value. -/
theorem basis_linear_nonzero_separation (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (vectorIn : E vector vectors) (nonzero : vector ≠ zero) :
    ∃ functional value, AdditiveFunctional E vectors scalars add scalarAdd functional ∧
      (∀ scalar x y a b, E scalar scalars → E x vectors → StepValue E action scalar x y →
        EdgeSpec E functional x a → EdgeSpec E functional y b → StepValue E scalarMul scalar a b) ∧
      EdgeSpec E functional vector value ∧ value ≠ scalarZero := by
  obtain ⟨basisVector, coordinate, value, coeffMap, basisIn, _, coordEdge, valueNonzero, coeffSpec, coordSpec⟩ :=
    nonzero_has_nonzero_basisCoordinate E model omegaSpec field space setup basisSpec vectorIn nonzero
  obtain ⟨linearCoordinate, additive, scalarPreserves, coeffMap', coeffSpec', coordSpec'⟩ :=
    exists_linearBasisCoordinate E model omegaSpec field space setup basisSpec basisIn
  obtain ⟨_, graph, graphEdge, valueEdge⟩ := (coordSpec vector value).mp coordEdge
  have graphEdge' := (coeffSpec' vector graph).mpr ((coeffSpec vector graph).mp graphEdge)
  have coordEdge' := (coordSpec' vector value).mpr ⟨vectorIn, graph, graphEdge', valueEdge⟩
  exact ⟨linearCoordinate, value, additive, scalarPreserves, coordEdge', valueNonzero⟩














end OAI.PartitionConsistency.InternalBasisCoordinateScaling

end

/- InternalCombinationMaskSplit · Frederico Cançado, CC BY 4.0. -/
section

/-! Splitting a finite combination by a definable set of indices. -/

namespace OAI.PartitionConsistency.InternalCombinationMaskSplit

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordFold InternalZeroWordFold InternalFunctionVectorSpace InternalLinearBasis
open InternalFields InternalGroupTable InternalProductProjections InternalIndexedCombination InternalBasisCoordinateAddition
open InternalBasisCoordinateScaling InternalPointwiseOperations InternalAlignedCombinationAddition

variable {M : Type*} (E : M → M → Prop)

/-- Split a coefficient function into its parts on an index set and its
complement; the two values add to the original value at every index. -/
theorem exists_complementaryCoefficientMasks (model : Models E ZF)
    {scalars square add mul zero one n selected coefficients : M}
    (field : FieldTable E scalars square add mul zero one)
    (coeffMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2)) :
    ∃ outside left right, (∀ i, E i outside ↔ E i n ∧ ¬ E i selected) ∧
      Realize E ![left, n, scalars] (mapsTo 0 1 2) ∧
      Realize E ![right, n, scalars] (mapsTo 0 1 2) ∧
      (∀ i a, EdgeSpec E left i a ↔ E i n ∧
        ((E i selected ∧ EdgeSpec E coefficients i a) ∨ (¬ E i selected ∧ a = zero))) ∧
      (∀ i a, EdgeSpec E right i a ↔ E i n ∧
        ((¬ E i selected ∧ EdgeSpec E coefficients i a) ∨ (E i selected ∧ a = zero))) ∧
      ∀ i a b c, E i n → EdgeSpec E left i a → EdgeSpec E right i b →
        EdgeSpec E coefficients i c → StepValue E add a b c := by
  classical
  let predicate : Formula 2 := (Formula.mem 1 0).neg
  obtain ⟨outside, outSpec⟩ := (realize_separation E predicate).mp
    (model _ (IsZFAxiom.separation predicate)) ![selected] n
  have outsideSpec (i : M) : E i outside ↔ E i n ∧ ¬ E i selected := outSpec i
  obtain ⟨left, leftMap, leftEdges⟩ := exists_projectionFunction E model (selected := selected)
    field.scalarLaws.addGroup.1 coeffMap
  obtain ⟨right, rightMap, rawRight⟩ := exists_projectionFunction E model (selected := outside)
    field.scalarLaws.addGroup.1 coeffMap
  have rightEdges (i a : M) : EdgeSpec E right i a ↔ E i n ∧
      ((¬ E i selected ∧ EdgeSpec E coefficients i a) ∨ (E i selected ∧ a = zero)) := by
    rw [rawRight, outsideSpec]
    by_cases hn : E i n <;> by_cases hs : E i selected <;> simp [hn, hs]
  refine ⟨outside, left, right, outsideSpec, leftMap, rightMap, leftEdges, rightEdges, ?_⟩
  intro i a b c hi la rb cc
  have cm := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have cIn := cm.2 i c hi cc
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp cm.1).2 i hi
  by_cases hs : E i selected
  · have aEdge := ((leftEdges i a).mp la).2.resolve_right (fun h => h.1 hs)
    have bZero := ((rightEdges i b).mp rb).2.resolve_left (fun h => h.1 hs)
    have aEq := (unique a aEdge.2).trans (unique c cc).symm
    subst a
    rcases bZero with ⟨_, rfl⟩
    exact (field.scalarLaws.addGroup.2.2.2.2.1 c cIn).2
  · have aZero := ((leftEdges i a).mp la).2.resolve_left (fun h => hs h.1)
    have bEdge := ((rightEdges i b).mp rb).2.resolve_right (fun h => hs h.1)
    have bEq := (unique b bEdge.2).trans (unique c cc).symm
    subst b
    rcases aZero with ⟨_, rfl⟩
    exact (field.scalarLaws.addGroup.2.2.2.2.1 c cIn).1

/-- Split an internal finite combination at any supplied index set. The
new combinations use the original tags and their folds add to the original
fold, even for internally finite nonstandard lengths. -/
theorem combinationFold_split_indices (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval code coefficients result selected : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (combination : Combination E w scalars generating alphabet code coefficients)
    (fold : WordFold E w alphabet eval vectors zero code result) :
    ∃ n tags left right leftCode rightCode leftValue rightValue,
      E n w ∧ Realize E ![tags, n, generating] (injection 0 1 2) ∧
      (∃ originalWord, Realize E ![originalWord, n, alphabet] (mapsTo 0 1 2) ∧
        OrderedPairSpec E code n originalWord ∧ ∀ i letter, EdgeSpec E originalWord i letter ↔ E i n ∧
          ∃ a v, EdgeSpec E coefficients i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v) ∧
      Realize E ![coefficients, n, scalars] (mapsTo 0 1 2) ∧
      (∀ i a, EdgeSpec E left i a ↔ E i n ∧
        ((E i selected ∧ EdgeSpec E coefficients i a) ∨ (¬ E i selected ∧ a = scalarZero))) ∧
      (∀ i a, EdgeSpec E right i a ↔ E i n ∧
        ((¬ E i selected ∧ EdgeSpec E coefficients i a) ∨ (E i selected ∧ a = scalarZero))) ∧
      Combination E w scalars generating alphabet leftCode left ∧
      Combination E w scalars generating alphabet rightCode right ∧
      WordFold E w alphabet eval vectors zero leftCode leftValue ∧
      WordFold E w alphabet eval vectors zero rightCode rightValue ∧
      StepValue E add leftValue rightValue result := by
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, codePair, _, wordEdges⟩ :=
    combination_wordEdges E model combination
  obtain ⟨_, left, right, _, leftMap, rightMap, leftEdges, rightEdges, pointwise⟩ :=
    exists_complementaryCoefficientMasks E model field coeffMap (selected := selected)
  obtain ⟨leftCode, leftWord, leftComb, leftPair, leftWordMap, leftWordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 generatingSub tagsInj leftMap
  obtain ⟨rightCode, rightWord, rightComb, rightPair, rightWordMap, rightWordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 generatingSub tagsInj rightMap
  have leftCodeSpec : Realize E ![w, alphabet, leftCode] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, leftCode] 0 1 2).mpr ⟨n, hn, leftWord, leftWordMap, leftPair⟩
  have rightCodeSpec : Realize E ![w, alphabet, rightCode] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, rightCode] 0 1 2).mpr ⟨n, hn, rightWord, rightWordMap, rightPair⟩
  obtain ⟨leftValue, ⟨_, leftFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 leftCodeSpec
  obtain ⟨rightValue, ⟨_, rightFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 rightCodeSpec
  have lf : WordFold E w alphabet eval vectors zero leftCode leftValue :=
    (realize_wordFold E ![w, alphabet, eval, vectors, zero, leftCode, leftValue] 0 1 2 3 4 5 6).mp leftFold
  have rf : WordFold E w alphabet eval vectors zero rightCode rightValue :=
    (realize_wordFold E ![w, alphabet, eval, vectors, zero, rightCode, rightValue] 0 1 2 3 4 5 6).mp rightFold
  have tagInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
    ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  have tagMap : Realize E ![tags, n, vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![tags, n, vectors] 0 1 2).mpr
      ⟨tagInfo.1, fun i v hi edge => generatingSub v (tagInfo.2 i v hi edge)⟩
  have sum := combinationFold_add_aligned E model omegaSpec hn space setup tagMap leftMap rightMap coeffMap
    leftWordMap rightWordMap wordMap leftPair rightPair codePair leftWordEdges rightWordEdges wordEdges pointwise lf rf fold
  exact ⟨n, tags, left, right, leftCode, rightCode, leftValue, rightValue, hn, tagsInj, ⟨word, wordMap, codePair, wordEdges⟩, coeffMap,
    leftEdges, rightEdges, leftComb, rightComb, lf, rf, sum⟩





end OAI.PartitionConsistency.InternalCombinationMaskSplit

end

/- InternalCoefficientGraphInjective · Frederico Cançado, CC BY 4.0. -/
section

/-! Equal coefficient graphs evaluate to equal vectors. -/

namespace OAI.PartitionConsistency.InternalCoefficientGraphInjective

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordFold InternalZeroWordFold InternalLinearBasis InternalFunctionVectorSpace
open InternalPointwiseOperations InternalBasisCoefficientGraph InternalCombinationCodeUnique InternalBasisPaddingInvariant InternalBasisCoordinates

variable {M : Type*} (E : M → M → Prop)

/-- Two finite combinations represented by the same coefficient graph have
the same value. Independence of the generating set is unnecessary. -/
theorem combinationGraph_same_implies_equal (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval codeA codeB graph x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (graphA : CombinationGraph E w scalars generating scalarZero alphabet codeA graph)
    (graphB : CombinationGraph E w scalars generating scalarZero alphabet codeB graph)
    (foldA : WordFold E w alphabet eval vectors zero codeA x)
    (foldB : WordFold E w alphabet eval vectors zero codeB y) : x = y := by
  have copyA := graphA
  have copyB := graphB
  obtain ⟨coeffA, nA, tagsA, wordA, hnA, cmA, tiA, wmA, pairA, termsA, _⟩ := graphA
  obtain ⟨coeffB, nB, tagsB, wordB, hnB, cmB, tiB, wmB, pairB, termsB, _⟩ := graphB
  have combA : Combination E w scalars generating alphabet codeA coeffA :=
    ⟨nA, tagsA, wordA, hnA, cmA, tiA, wmA, pairA, termsA⟩
  have combB : Combination E w scalars generating alphabet codeB coeffB :=
    ⟨nB, tagsB, wordB, hnB, cmB, tiB, wmB, pairB, termsB⟩
  obtain ⟨n, tags, paddedA, ca, ga, wa, paddedB, cb, gb, wb, hn, tagsInj,
    paddedCombA, paddedFoldA, paddedPairA, wordEdgesA, paddedCombB, paddedFoldB, paddedPairB, wordEdgesB,
    coeffEdgesA, coeffEdgesB, graphA', graphB', _, _⟩ :=
    exists_commonTagCombinations E model omegaSpec field space setup generatingSub combA combB foldA foldB
  have gaEq := combinationGraph_unique E model graphA' copyA
  have gbEq := combinationGraph_unique E model graphB' copyB
  subst ga
  subst gb
  obtain ⟨na, ta, fa, _, coeffMapA, _, wordMapA, pairA', _⟩ := paddedCombA
  obtain ⟨nb, tb, fb, _, coeffMapB, _, wordMapB, pairB', _⟩ := paddedCombB
  obtain ⟨eqNa, eqWa⟩ := orderedPair_injective E pairA' paddedPairA
  obtain ⟨eqNb, eqWb⟩ := orderedPair_injective E pairB' paddedPairB
  subst na
  subst fa
  subst nb
  subst fb
  have coeffEq : ca = cb := graph_eq_of_edges E model
    ((realize_mapsTo E ![ca, n, scalars] 0 1 2).mp coeffMapA).1
    ((realize_mapsTo E ![cb, n, scalars] 0 1 2).mp coeffMapB).1
    (fun i a => (coeffEdgesA i a).trans (coeffEdgesB i a).symm)
  subst cb
  have wordEq : wa = wb := graph_eq_of_edges E model
    ((realize_mapsTo E ![wa, n, alphabet] 0 1 2).mp wordMapA).1
    ((realize_mapsTo E ![wb, n, alphabet] 0 1 2).mp wordMapB).1
    (fun i letter => (wordEdgesA i letter).trans (wordEdgesB i letter).symm)
  subst wb
  have codeEq := orderedPair_unique E model paddedPairB paddedPairA
  subst paddedB
  have codeSpec : Realize E ![w, alphabet, paddedA] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, paddedA] 0 1 2).mpr ⟨n, hn, wa, wordMapA, paddedPairA⟩
  obtain ⟨_, _, unique⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1 space.additiveGroup.1 codeSpec
  exact (unique x ⟨wordFold_result_mem E paddedFoldA, (realize_wordFold E _ 0 1 2 3 4 5 6).mpr paddedFoldA⟩).trans
    (unique y ⟨wordFold_result_mem E paddedFoldB, (realize_wordFold E _ 0 1 2 3 4 5 6).mpr paddedFoldB⟩).symm

/-- A shared coefficient graph determines its vector. -/
theorem vectorCoefficientGraph_same_implies_equal (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval graph x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (graphX : VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval x graph)
    (graphY : VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval y graph) : x = y := by
  obtain ⟨codeA, graphA, foldA⟩ := graphX
  obtain ⟨codeB, graphB, foldB⟩ := graphY
  exact combinationGraph_same_implies_equal E model omegaSpec field space setup generatingSub graphA graphB foldA foldB




end OAI.PartitionConsistency.InternalCoefficientGraphInjective

end

/- InternalFiniteCoefficientSum · Frederico Cançado, CC BY 4.0. -/
section

/-! Summing a finitely supported internal coefficient graph. -/

namespace OAI.PartitionConsistency.InternalFiniteCoefficientSum

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFiniteIndexedFold InternalTranspositionInduction

variable {M : Type*} (E : M → M → Prop)

def CoefficientSum (w scalars add zero domain graph result : M) : Prop :=
  ∃ support, SupportSpec E domain zero graph support ∧
    FiniteIndexedFold E w scalars add zero support graph result

def coefficientSum : Formula 7 :=
  .ex ((supportSpec 4 3 5 7).conj (finiteIndexedFold 0 1 2 3 7 5 6))

theorem realize_coefficientSum (w scalars add zero domain graph result : M) :
    Realize E ![w, scalars, add, zero, domain, graph, result] coefficientSum ↔
      CoefficientSum E w scalars add zero domain graph result := by
  simp [coefficientSum, CoefficientSum, Realize, realize_supportSpec, realize_finiteIndexedFold,
    ]

/-- The sum over the exact finite support is uniquely defined, independently
of its internal enumeration. -/
theorem existsUnique_coefficientSum (model : Models E ZF)
    {w scalars square add zero domain graph support : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E scalars square add zero)
    (comm : ∀ a b ab ba, E a scalars → E b scalars → StepValue E add a b ab → StepValue E add b a ba → ab = ba)
    (graphMap : Realize E ![graph, domain, scalars] (mapsTo 0 1 2))
    (finite : Realize E ![support] finiteFormula) (supportSpec : SupportSpec E domain zero graph support) :
    ∃! result, E result scalars ∧ CoefficientSum E w scalars add zero domain graph result := by
  have info := (realize_mapsTo E ![graph, domain, scalars] 0 1 2).mp graphMap
  have sub (x : M) (hx : E x support) : E x domain := ((supportSpec x).mp hx).1
  obtain ⟨restricted, restrictedOn, restriction⟩ := exists_graphRestriction E model info.1 sub
  have restrictedMap : Realize E ![restricted, support, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![restricted, support, scalars] 0 1 2).mpr
      ⟨restrictedOn, fun x y hx edge => info.2 x y (sub x hx) ((restriction x y).mp edge).2⟩
  obtain ⟨result, resultIn, fold⟩ := exists_finiteIndexedFold E model omegaSpec group finite restrictedMap
  obtain ⟨n, enumeration, letters, code, hn, inj, surj, lettersMap, letterEdges, pair, wordFold⟩ := fold
  have enInfo := (realize_mapsTo E ![enumeration, n, support] 0 1 2).mp
    ((realize_injection E ![enumeration, n, support] 0 1 2).mp inj).1
  have graphEdges (i a : M) : EdgeSpec E letters i a ↔ E i n ∧
      ∃ x, EdgeSpec E enumeration i x ∧ EdgeSpec E graph x a := by
    rw [letterEdges i a]
    constructor
    · rintro ⟨hi, x, ex, ev⟩
      exact ⟨hi, x, ex, ((restriction x a).mp ev).2⟩
    · rintro ⟨hi, x, ex, ev⟩
      exact ⟨hi, x, ex, (restriction x a).mpr ⟨enInfo.2 i x hi ex, ev⟩⟩
  have originalFold : FiniteIndexedFold E w scalars add zero support graph result :=
    ⟨n, enumeration, letters, code, hn, inj, surj, lettersMap, graphEdges, pair, wordFold⟩
  refine ⟨result, ⟨resultIn, support, supportSpec, originalFold⟩, ?_⟩
  rintro other ⟨_, otherSupport, otherSpec, otherFold⟩
  have supportEq : otherSupport = support := model_extensionality E model fun x => (otherSpec x).trans (supportSpec x).symm
  subst otherSupport
  exact finiteIndexedFold_unique_of_reordering E model (wordFold_reordering_invariant E model omegaSpec group comm)
    otherFold originalFold



end OAI.PartitionConsistency.InternalFiniteCoefficientSum

end

/- InternalFiniteCoefficientRealization · Frederico Cançado, CC BY 4.0. -/
section

/-! Every finitely supported coefficient graph is a finite combination. -/

namespace OAI.PartitionConsistency.InternalFiniteCoefficientRealization

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordFold InternalWordInduction InternalLinearBasis InternalFunctionVectorSpace
open InternalCoefficientGraphInjective InternalZeroWordFold InternalCombinationCodeUnique InternalFiniteOrdinalTypes InternalFiniteSets InternalFunctionSpaces InternalBasisCoefficientGraph InternalPaddedCombination InternalBasisCoordinates

variable {M : Type*} (E : M → M → Prop)

/-- A finitely supported scalar graph on a generating set is represented by
a finite combination, without assuming the set is independent. -/
theorem finiteCoefficientGraph_has_vector_supported (model : Models E ZF)
    {w scalars scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval graph support : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (graphMap : Realize E ![graph, generating, scalars] (mapsTo 0 1 2))
    (finite : Realize E ![support] finiteFormula) (supportSpec : SupportSpec E generating scalarZero graph support) :
    ∃ vector, VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph ∧
      ∃ code coefficients, Combination E w scalars support alphabet code coefficients ∧
        WordFold E w alphabet eval vectors zero code vector := by
  classical
  obtain ⟨w', hw', n, hn, tags, tagsInjSupport, tagsSurj⟩ := (realize_finiteFormula E support).mp finite
  have omegaEq := omega_unique E model hw' omegaSpec
  subst w'
  have tagInfo := (realize_injection E ![tags, n, support] 0 1 2).mp tagsInjSupport
  have tagMap := (realize_mapsTo E ![tags, n, support] 0 1 2).mp tagInfo.1
  have supportSub (v : M) (hv : E v support) : E v generating := ((supportSpec v).mp hv).1
  have tagsInj : Realize E ![tags, n, generating] (injection 0 1 2) :=
    (realize_injection E ![tags, n, generating] 0 1 2).mpr
      ⟨(realize_mapsTo E ![tags, n, generating] 0 1 2).mpr
        ⟨tagMap.1, fun i v hi edge => supportSub v (tagMap.2 i v hi edge)⟩, tagInfo.2⟩
  have onto := (realize_surjection E ![tags, n, support] 0 1 2).mp tagsSurj
  have graphInfo := (realize_mapsTo E ![graph, generating, scalars] 0 1 2).mp graphMap
  obtain ⟨code, coefficients, word, combination, pair, coeffEdges, wordEdges⟩ :=
    exists_combination_of_coefficientGraph E model hn setup.1 generatingSub tagsInj graphMap
  have assignment : CoefficientAssignment E tags coefficients scalarZero generating graph := by
    refine ⟨graphInfo.1, ?_⟩
    intro v a
    constructor
    · intro edge
      have vIn := edge_mem_domain E graphInfo.1 edge
      refine ⟨vIn, ?_⟩
      by_cases appears : ∃ i, EdgeSpec E tags i v
      · obtain ⟨i, tag⟩ := appears
        have hi := edge_mem_domain E tagMap.1 tag
        exact .inl ⟨i, tag, (coeffEdges i a).mpr ⟨hi, v, tag, edge⟩⟩
      · have zeroValue : a = scalarZero := by
          by_contra nonzero
          have supportIn := (supportSpec v).mpr ⟨vIn, a, edge, nonzero⟩
          obtain ⟨i, _, tag⟩ := onto.2 v supportIn
          exact appears ⟨i, tag⟩
        exact .inr ⟨appears, zeroValue⟩
    · rintro ⟨vIn, ⟨i, tag, coeff⟩ | ⟨absent, eq⟩⟩
      · obtain ⟨hi, other, otherTag, valueEdge⟩ := (coeffEdges i a).mp coeff
        obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagMap.1).2 i hi
        have same := (unique other otherTag).trans (unique v tag).symm
        exact same ▸ valueEdge
      · obtain ⟨value, valueEdge, _⟩ := ((realize_functionOn E ![graph, generating] 0 1).mp graphInfo.1).2 v vIn
        have same : value = scalarZero := by
          by_contra nonzero
          have supportIn := (supportSpec v).mpr ⟨vIn, value, valueEdge, nonzero⟩
          obtain ⟨i, _, tag⟩ := onto.2 v supportIn
          exact absent ⟨i, tag⟩
        exact eq.symm ▸ same ▸ valueEdge
  obtain ⟨n', tags', word', hn', coeffMap, tagsInj', wordMap, pair', terms⟩ := combination
  obtain ⟨eqN, eqWord⟩ := orderedPair_injective E pair' pair
  subst n'
  subst word'
  have codeSpec : Realize E ![w, alphabet, code] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, code] 0 1 2).mpr ⟨n, hn, word, wordMap, pair⟩
  obtain ⟨vector, ⟨_, fold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1 space.additiveGroup.1 codeSpec
  have fold' := (realize_wordFold E ![w, alphabet, eval, vectors, zero, code, vector] 0 1 2 3 4 5 6).mp fold
  have termsNew (i : M) (hi : E i n) : ∃ a v letter, EdgeSpec E coefficients i a ∧
      EdgeSpec E tags i v ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter a v := by
    obtain ⟨a, ca, _⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp
      ((realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap).1).2 i hi
    obtain ⟨v, tv, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagMap.1).2 i hi
    obtain ⟨letter, letterPair⟩ := orderedPair_exists E model a v
    exact ⟨a, v, letter, ca, tv, (wordEdges i letter).mpr ⟨hi, a, v, ca, tv, letterPair⟩, letterPair⟩
  have graphSpec : CombinationGraph E w scalars generating scalarZero alphabet code graph :=
    ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, termsNew, assignment⟩
  exact ⟨vector, ⟨code, graphSpec, fold'⟩, code, coefficients,
    ⟨n, tags, word, hn, coeffMap, tagsInjSupport, wordMap, pair, termsNew⟩, fold'⟩

/-- A finitely supported scalar graph has a represented vector. -/
theorem finiteCoefficientGraph_has_vector (model : Models E ZF)
    {w scalars scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval graph support : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (graphMap : Realize E ![graph, generating, scalars] (mapsTo 0 1 2))
    (finite : Realize E ![support] finiteFormula) (supportSpec : SupportSpec E generating scalarZero graph support) :
    ∃ vector, VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph := by
  obtain ⟨vector, graphSpec, _⟩ := finiteCoefficientGraph_has_vector_supported E model omegaSpec space setup generatingSub graphMap finite supportSpec
  exact ⟨vector, graphSpec⟩

/-- The coefficient map of an internal basis is a bijection onto all
finitely supported scalar graphs on that basis. -/
theorem exists_basisCoefficientBijection (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval) :
    ∃ finiteSpace coefficientMap,
      (∀ graph, E graph finiteSpace ↔ Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support) ∧
      Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2) ∧
      Realize E ![coefficientMap, vectors, finiteSpace] (surjection 0 1 2) ∧
      ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph := by
  obtain ⟨finiteSpace, finiteSpec⟩ := exists_finitelySupportedSpace E model basis scalars scalarZero
  obtain ⟨coefficientMap, on, coeffSpec, properties⟩ :=
    exists_basisCoefficientMap E model omegaSpec field space setup basisSpec
  have maps : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mpr
      ⟨on, fun vector graph _ edge => (finiteSpec graph).mpr (properties vector graph edge)⟩
  have inj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2) := by
    refine (realize_injection E ![coefficientMap, vectors, finiteSpace] 0 1 2).mpr ⟨maps, ?_⟩
    intro x y graph hx hy ex ey
    exact vectorCoefficientGraph_same_implies_equal E model omegaSpec field space setup basisSpec.1
      ((coeffSpec x graph).mp ex).2 ((coeffSpec y graph).mp ey).2
  have surj : Realize E ![coefficientMap, vectors, finiteSpace] (surjection 0 1 2) := by
    refine (realize_surjection E ![coefficientMap, vectors, finiteSpace] 0 1 2).mpr ⟨maps, ?_⟩
    intro graph hg
    obtain ⟨graphMap, support, finite, supportSpec⟩ := (finiteSpec graph).mp hg
    obtain ⟨vector, graphSpec⟩ := finiteCoefficientGraph_has_vector E model omegaSpec space setup basisSpec.1 graphMap finite supportSpec
    obtain ⟨code, graphCode, fold⟩ := graphSpec
    have vectorIn := wordFold_result_mem E fold
    exact ⟨vector, vectorIn, (coeffSpec vector graph).mpr ⟨vectorIn, code, graphCode, fold⟩⟩
  exact ⟨finiteSpace, coefficientMap, finiteSpec, inj, surj, coeffSpec⟩





end OAI.PartitionConsistency.InternalFiniteCoefficientRealization

end
