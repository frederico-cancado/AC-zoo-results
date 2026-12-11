import InternalCoordinateEvaluation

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

private def trackerValue : Formula 6 :=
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
