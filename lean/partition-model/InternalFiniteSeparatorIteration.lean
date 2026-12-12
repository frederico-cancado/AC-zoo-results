import InternalLinearSeparator
import InternalIdentityLinear
import InternalLinearMapFormulas
import InternalFiniteRanges
import InternalLinearIsolator

/-! Iterating stable separators over an internal finite list. -/

namespace OAI.PartitionConsistency.InternalFiniteSeparatorIteration

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFields InternalProjectionLinearity
open InternalLinearSeparator InternalIdentityLinear InternalLinearMapFormulas InternalFiniteRanges
open InternalLinearIsolator InternalIndependentSubsets
open InternalOmegaInduction InternalOmegaBounds InternalOrdinalOrder InternalOrdinalBounds

variable {M : Type*} (E : M → M → Prop)
set_option maxHeartbeats 400000

/-- The existence of a linear isolator for a prefix, guarded by the prefix
being at most the length. The bound makes induction valid beyond that length. -/
private def prefixIsolator : Formula 9 :=
  let kills : Formula 10 := .all (.all ((Formula.mem 10 8).imp
    ((edge 6 10 11).imp (((Formula.equal 11 7).neg).imp (edge 9 11 5)))))
  let existsIso : Formula 9 := .ex ((linearMap 1 2 3 4 9).conj ((edge 9 7 7).conj kills))
  ((Formula.mem 8 0).disj (Formula.equal 8 0)).imp existsIso

private theorem realize_prefixIsolator (n scalars vectors add action zero tags target segment : M) :
    Realize E ![n, scalars, vectors, add, action, zero, tags, target, segment] prefixIsolator ↔
      (E segment n ∨ segment = n) → ∃ operator, LinearMapSpec E scalars vectors add action operator ∧
        EdgeSpec E operator target target ∧ ∀ i v, E i segment → EdgeSpec E tags i v → v ≠ target → EdgeSpec E operator v zero := by
  simp [prefixIsolator, Realize, realize_linearMap, realize_edge, Fin.snoc, Fin.castPred, Fin.castLT]

/-- Stable pairwise separators can be accumulated over the model's own finite
list, without choosing an infinite family of separators. -/
theorem finite_stable_separators_isolator (model : Models E ZF)
    {w n scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating tags target : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (tagsMap : Realize E ![tags, n, generating] (mapsTo 0 1 2))
    (sub : ∀ v, E v generating → E v vectors) (targetIn : E target vectors)
    (separators : ∀ i v, E i n → EdgeSpec E tags i v → v ≠ target →
      ∃ operator, LinearMapSpec E scalars vectors add action operator ∧ EdgeSpec E operator target target ∧
        EdgeSpec E operator v zero ∧ ∀ j u, E j n → EdgeSpec E tags j u →
          EdgeSpec E operator u u ∨ EdgeSpec E operator u zero) :
    ∃ operator, LinearMapSpec E scalars vectors add action operator ∧ EdgeSpec E operator target target ∧
      ∀ i v, E i n → EdgeSpec E tags i v → v ≠ target → EdgeSpec E operator v zero := by
  classical
  have tagsInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp tagsMap
  have ordN := ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) hn
  let params := ![n, scalars, vectors, add, action, zero, tags, target]
  have atPrefix (segment : M) : Realize E (Fin.snoc params segment) prefixIsolator ↔
      (E segment n ∨ segment = n) → ∃ operator, LinearMapSpec E scalars vectors add action operator ∧
        EdgeSpec E operator target target ∧ ∀ i v, E i segment → EdgeSpec E tags i v → v ≠ target → EdgeSpec E operator v zero :=
    by
      have env : Fin.snoc params segment = ![n, scalars, vectors, add, action, zero, tags, target, segment] := by
        funext i; fin_cases i <;> rfl
      rw [env]
      exact realize_prefixIsolator E n scalars vectors add action zero tags target segment
  have all := omega_induction E model omegaSpec prefixIsolator params (by
    intro empty _ emptySpec
    apply (atPrefix empty).mpr
    intro _
    obtain ⟨identity, identityLinear, identitySpec⟩ := exists_identityLinearMap E model space
    exact ⟨identity, identityLinear, (identitySpec target target).mpr ⟨targetIn, rfl⟩,
      fun i _ hi => (emptySpec i hi).elim⟩) (by
    intro i j _ _ succ ih
    apply (atPrefix j).mpr
    intro jBound
    have iInN : E i n := by
      have iInJ := (succ i).mpr (.inr rfl)
      rcases jBound with jIn | eq
      · exact ordinal_transitive E ordN jIn iInJ
      · exact eq ▸ iInJ
    have prefixSub (k : M) (hk : E k i) : E k n := ordinal_transitive E ordN iInN hk
    obtain ⟨old, oldLinear, oldFixed, oldKills⟩ := (atPrefix i).mp ih (.inl iInN)
    obtain ⟨current, currentEdge, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagsInfo.1).2 i iInN
    have currentGenerating := tagsInfo.2 i current iInN currentEdge
    by_cases eq : current = target
    · refine ⟨old, oldLinear, oldFixed, ?_⟩
      intro k v hk edge different
      rcases (succ k).mp hk with before | same
      · exact oldKills k v before edge different
      · subst k
        obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagsInfo.1).2 i iInN
        have sameValue := (unique v edge).trans (unique current currentEdge).symm
        exact (different (sameValue.trans eq)).elim
    · obtain ⟨separator, separatorLinear, separatorFixed, separatorKills, stable⟩ := separators i current iInN currentEdge eq
      let p : Formula 4 := (rangeAt 0 1 3).conj ((Formula.equal 3 2).neg)
      obtain ⟨oldSet, oldSetSpec⟩ := (realize_separation E p).mp
        (model _ (IsZFAxiom.separation p)) ![tags, i, target] generating
      have oldSetMember (v : M) : E v oldSet ↔ E v generating ∧ (∃ k, E k i ∧ EdgeSpec E tags k v) ∧ v ≠ target := by
        have eval : Realize E (Fin.snoc ![tags, i, target] v) p ↔
            (∃ k, E k i ∧ EdgeSpec E tags k v) ∧ v ≠ target := by
          simp [p, Realize, realize_rangeAt, RangeAt, Fin.snoc, Fin.castPred, Fin.castLT]
        exact (oldSetSpec v).trans (and_congr_right fun _ => eval)
      have oldSub (v : M) (hv : E v oldSet) : E v vectors := sub v ((oldSetMember v).mp hv).1
      have oldKillSet (v : M) (hv : E v oldSet) : EdgeSpec E old v zero := by
        obtain ⟨_, ⟨k, hk, tag⟩, ne⟩ := (oldSetMember v).mp hv
        exact oldKills k v hk tag ne
      have newStable (v : M) (hv : E v oldSet) : EdgeSpec E separator v v ∨ EdgeSpec E separator v zero := by
        obtain ⟨_, ⟨k, hk, tag⟩, _⟩ := (oldSetMember v).mp hv
        exact stable k v (prefixSub k hk) tag
      obtain ⟨combined, combinedLinear, combinedFixed, combinedCurrent, combinedOld⟩ :=
        extend_isolator E model field space oldLinear separatorLinear targetIn (sub current currentGenerating)
          oldFixed separatorFixed separatorKills oldSub oldKillSet newStable
      refine ⟨combined, combinedLinear, combinedFixed, ?_⟩
      intro k v hk tag different
      rcases (succ k).mp hk with before | same
      · have vGenerating := tagsInfo.2 k v (prefixSub k before) tag
        exact combinedOld v ((oldSetMember v).mpr ⟨vGenerating, ⟨k, before, tag⟩, different⟩)
      · subst k
        obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagsInfo.1).2 i iInN
        have sameValue := (unique v tag).trans (unique current currentEdge).symm
        exact sameValue.symm ▸ combinedCurrent)
  exact (atPrefix n).mp (all n hn) (.inr rfl)

/-- Stable separators for each pair in every internal finite list imply that
the family is internally linearly independent. -/
theorem independent_of_stable_pairwise_separators (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : InternalLinearBasis.CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (sub : ∀ v, E v generating → E v vectors)
    (nonzero : ∀ v, E v generating → v ≠ zero)
    (separators : ∀ n tags targetIndex target, E n w →
      Realize E ![tags, n, generating] (injection 0 1 2) → E targetIndex n → EdgeSpec E tags targetIndex target →
      ∀ i v, E i n → EdgeSpec E tags i v → v ≠ target →
        ∃ operator, LinearMapSpec E scalars vectors add action operator ∧ EdgeSpec E operator target target ∧
          EdgeSpec E operator v zero ∧ ∀ j u, E j n → EdgeSpec E tags j u →
            EdgeSpec E operator u u ∨ EdgeSpec E operator u zero) :
    Independent E w scalars vectors generating scalarZero zero alphabet eval := by
  apply independent_of_finite_isolators E model omegaSpec field space setup sub nonzero
  intro n tags targetIndex target hn tagsInj targetIndexIn targetTag
  have tagsMap := ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  have tagsInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp tagsMap
  have targetIn := sub target (tagsInfo.2 targetIndex target targetIndexIn targetTag)
  obtain ⟨operator, linear, fixed, kills⟩ :=
    finite_stable_separators_isolator E model omegaSpec hn field space tagsMap sub targetIn
      (separators n tags targetIndex target hn tagsInj targetIndexIn targetTag)
  exact ⟨operator, linear, fixed, kills⟩

#print axioms finite_stable_separators_isolator
#print axioms independent_of_stable_pairwise_separators

end OAI.PartitionConsistency.InternalFiniteSeparatorIteration
