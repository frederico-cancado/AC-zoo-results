import InternalCoefficientSumExtension
import InternalAlignedFoldAddition
import InternalFiniteFoldScaling
import InternalTranspositionInduction
import InternalFiniteUnions

/-! Finite sums respect pointwise operations. -/

namespace OAI.PartitionConsistency.InternalCoefficientSumLinearity

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFiniteSets InternalFiniteUnions
open InternalFiniteIndexedFold InternalFiniteCoefficientSum InternalCoefficientSumExtension
open InternalAlignedFoldAddition InternalFiniteFoldScaling InternalTranspositionInduction
open InternalFunctionVectorSpace

variable {M : Type*} (E : M → M → Prop)

/-- Restricting a graph to the index set does not change an indexed fold. -/
theorem indexedFold_restrict (model : Models E ZF)
    {w carrier op zero domain graph indexSet value : M}
    (graphMap : Realize E ![graph, domain, carrier] (mapsTo 0 1 2))
    (sub : ∀ i, E i indexSet → E i domain)
    (fold : FiniteIndexedFold E w carrier op zero indexSet graph value) :
    ∃ restricted, Realize E ![restricted, indexSet, carrier] (mapsTo 0 1 2) ∧
      (∀ i a, EdgeSpec E restricted i a ↔ E i indexSet ∧ EdgeSpec E graph i a) ∧
      FiniteIndexedFold E w carrier op zero indexSet restricted value := by
  have graphInfo := (realize_mapsTo E ![graph, domain, carrier] 0 1 2).mp graphMap
  obtain ⟨restricted, on, edges⟩ := exists_graphRestriction E model graphInfo.1 sub
  have restrictedMap : Realize E ![restricted, indexSet, carrier] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![restricted, indexSet, carrier] 0 1 2).mpr
      ⟨on, fun i a hi edge => graphInfo.2 i a (sub i hi) ((edges i a).mp edge).2⟩
  obtain ⟨n, en, letters, code, hn, inj, surj, lettersMap, lettersEdges, pair, wordFold⟩ := fold
  have enInfo := (realize_mapsTo E ![en, n, indexSet] 0 1 2).mp
    ((realize_injection E ![en, n, indexSet] 0 1 2).mp inj).1
  have newEdges (i a : M) : EdgeSpec E letters i a ↔ E i n ∧
      ∃ x, EdgeSpec E en i x ∧ EdgeSpec E restricted x a := by
    rw [lettersEdges i a]
    constructor
    · rintro ⟨hi, x, ex, ev⟩
      exact ⟨hi, x, ex, (edges x a).mpr ⟨enInfo.2 i x hi ex, ev⟩⟩
    · rintro ⟨hi, x, ex, ev⟩
      exact ⟨hi, x, ex, ((edges x a).mp ev).2⟩
  exact ⟨restricted, restrictedMap, edges, n, en, letters, code, hn, inj, surj, lettersMap, newEdges, pair, wordFold⟩

/-- Coefficient sums preserve pointwise addition when evaluated over a
common finite set containing the three supports. -/
theorem coefficientSum_add_on_finite_superset (model : Models E ZF)
    {w carrier square op zero domain ga gb gc sa sb sc large : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (mapA : Realize E ![ga, domain, carrier] (mapsTo 0 1 2))
    (mapB : Realize E ![gb, domain, carrier] (mapsTo 0 1 2))
    (mapC : Realize E ![gc, domain, carrier] (mapsTo 0 1 2))
    (pointwise : ∀ i a b c, E i domain → EdgeSpec E ga i a → EdgeSpec E gb i b → EdgeSpec E gc i c → StepValue E op a b c)
    (sumA : CoefficientSum E w carrier op zero domain ga sa)
    (sumB : CoefficientSum E w carrier op zero domain gb sb)
    (sumC : CoefficientSum E w carrier op zero domain gc sc)
    (finite : Realize E ![large] finiteFormula) (subDomain : ∀ i, E i large → E i domain)
    (contains : ∀ support, SupportSpec E domain zero ga support ∨ SupportSpec E domain zero gb support ∨
      SupportSpec E domain zero gc support → ∀ i, E i support → E i large) :
    StepValue E op sa sb sc := by
  obtain ⟨supportA, specA, foldA⟩ := sumA
  obtain ⟨supportB, specB, foldB⟩ := sumB
  obtain ⟨supportC, specC, foldC⟩ := sumC
  have fa := coefficientSum_over_finite_superset E model omegaSpec group comm mapA specA finite subDomain
    (contains supportA (.inl specA)) foldA
  have fb := coefficientSum_over_finite_superset E model omegaSpec group comm mapB specB finite subDomain
    (contains supportB (.inr (.inl specB))) foldB
  have fc := coefficientSum_over_finite_superset E model omegaSpec group comm mapC specC finite subDomain
    (contains supportC (.inr (.inr specC))) foldC
  obtain ⟨ra, raMap, raEdges, rfa⟩ := indexedFold_restrict E model mapA subDomain fa
  obtain ⟨rb, rbMap, rbEdges, rfb⟩ := indexedFold_restrict E model mapB subDomain fb
  obtain ⟨rc, rcMap, rcEdges, rfc⟩ := indexedFold_restrict E model mapC subDomain fc
  apply finiteIndexedFold_add_of_pointwise E model omegaSpec group comm rbMap rcMap ?_ rfa rfb rfc
    (wordFold_reordering_invariant E model omegaSpec group comm)
  intro i a b c hi ea eb ec
  exact pointwise i a b c (subDomain i hi) ((raEdges i a).mp ea).2 ((rbEdges i b).mp eb).2 ((rcEdges i c).mp ec).2

/-- Coefficient sums preserve pointwise scalar multiplication over a
common finite set containing both supports. -/
theorem coefficientSum_scale_on_finite_superset (model : Models E ZF)
    {w scalars square add mul zero one domain ga gb sa sb scalar large : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (laws : ScalarLaws E scalars square add mul zero one) (scalarIn : E scalar scalars)
    (mapA : Realize E ![ga, domain, scalars] (mapsTo 0 1 2))
    (mapB : Realize E ![gb, domain, scalars] (mapsTo 0 1 2))
    (pointwise : ∀ i a b, E i domain → EdgeSpec E ga i a → EdgeSpec E gb i b → StepValue E mul scalar a b)
    (sumA : CoefficientSum E w scalars add zero domain ga sa)
    (sumB : CoefficientSum E w scalars add zero domain gb sb)
    (finite : Realize E ![large] finiteFormula) (subDomain : ∀ i, E i large → E i domain)
    (contains : ∀ support, SupportSpec E domain zero ga support ∨ SupportSpec E domain zero gb support →
      ∀ i, E i support → E i large) : StepValue E mul scalar sa sb := by
  obtain ⟨supportA, specA, foldA⟩ := sumA
  obtain ⟨supportB, specB, foldB⟩ := sumB
  have fa := coefficientSum_over_finite_superset E model omegaSpec laws.addGroup laws.addComm mapA specA finite subDomain
    (contains supportA (.inl specA)) foldA
  have fb := coefficientSum_over_finite_superset E model omegaSpec laws.addGroup laws.addComm mapB specB finite subDomain
    (contains supportB (.inr specB)) foldB
  obtain ⟨ra, raMap, raEdges, rfa⟩ := indexedFold_restrict E model mapA subDomain fa
  obtain ⟨rb, rbMap, rbEdges, rfb⟩ := indexedFold_restrict E model mapB subDomain fb
  apply finiteIndexedFold_scale_of_pointwise E model omegaSpec laws scalarIn raMap rbMap ?_ rfa rfb
    (wordFold_reordering_invariant E model omegaSpec laws.addGroup laws.addComm)
  intro i a b hi ea eb
  exact pointwise i a b (subDomain i hi) ((raEdges i a).mp ea).2 ((rbEdges i b).mp eb).2

/-- Pointwise addition of finitely supported graphs adds their sums. -/
theorem coefficientSum_add (model : Models E ZF)
    {w carrier square op zero domain ga gb gc sa sb sc : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (mapA : Realize E ![ga, domain, carrier] (mapsTo 0 1 2))
    (mapB : Realize E ![gb, domain, carrier] (mapsTo 0 1 2))
    (mapC : Realize E ![gc, domain, carrier] (mapsTo 0 1 2))
    (pointwise : ∀ i a b c, E i domain → EdgeSpec E ga i a → EdgeSpec E gb i b → EdgeSpec E gc i c → StepValue E op a b c)
    (sumA : CoefficientSum E w carrier op zero domain ga sa)
    (sumB : CoefficientSum E w carrier op zero domain gb sb)
    (sumC : CoefficientSum E w carrier op zero domain gc sc)
    (finiteA : ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero ga support)
    (finiteB : ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero gb support)
    (finiteC : ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero gc support) :
    StepValue E op sa sb sc := by
  obtain ⟨a, af, aspec⟩ := finiteA
  obtain ⟨b, bf, bspec⟩ := finiteB
  obtain ⟨c, cf, cspec⟩ := finiteC
  obtain ⟨ab, abSpec⟩ := exists_binaryUnion E model a b
  obtain ⟨large, largeSpec⟩ := exists_binaryUnion E model ab c
  have finite := finite_union E model (finite_union E model af bf abSpec) cf largeSpec
  have sub (i : M) (hi : E i large) : E i domain := by
    rcases (largeSpec i).mp hi with hab | hc
    · rcases (abSpec i).mp hab with ha | hb
      · exact ((aspec i).mp ha).1
      · exact ((bspec i).mp hb).1
    · exact ((cspec i).mp hc).1
  have contains (support : M)
      (h : SupportSpec E domain zero ga support ∨ SupportSpec E domain zero gb support ∨ SupportSpec E domain zero gc support)
      (i : M) (hi : E i support) : E i large := by
    rcases h with ha | hb | hc
    · exact (largeSpec i).mpr (.inl ((abSpec i).mpr (.inl ((aspec i).mpr ((ha i).mp hi)))))
    · exact (largeSpec i).mpr (.inl ((abSpec i).mpr (.inr ((bspec i).mpr ((hb i).mp hi)))))
    · exact (largeSpec i).mpr (.inr ((cspec i).mpr ((hc i).mp hi)))
  exact coefficientSum_add_on_finite_superset E model omegaSpec group comm mapA mapB mapC pointwise sumA sumB sumC finite sub contains

/-- Pointwise scalar multiplication of finitely supported graphs scales
their sums. -/
theorem coefficientSum_scale (model : Models E ZF)
    {w scalars square add mul zero one domain ga gb sa sb scalar : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (laws : ScalarLaws E scalars square add mul zero one) (scalarIn : E scalar scalars)
    (mapA : Realize E ![ga, domain, scalars] (mapsTo 0 1 2))
    (mapB : Realize E ![gb, domain, scalars] (mapsTo 0 1 2))
    (pointwise : ∀ i a b, E i domain → EdgeSpec E ga i a → EdgeSpec E gb i b → StepValue E mul scalar a b)
    (sumA : CoefficientSum E w scalars add zero domain ga sa)
    (sumB : CoefficientSum E w scalars add zero domain gb sb)
    (finiteA : ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero ga support)
    (finiteB : ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero gb support) :
    StepValue E mul scalar sa sb := by
  obtain ⟨a, af, aspec⟩ := finiteA
  obtain ⟨b, bf, bspec⟩ := finiteB
  obtain ⟨large, largeSpec⟩ := exists_binaryUnion E model a b
  have finite := finite_union E model af bf largeSpec
  have sub (i : M) (hi : E i large) : E i domain := by
    rcases (largeSpec i).mp hi with ha | hb
    · exact ((aspec i).mp ha).1
    · exact ((bspec i).mp hb).1
  have contains (support : M) (h : SupportSpec E domain zero ga support ∨ SupportSpec E domain zero gb support)
      (i : M) (hi : E i support) : E i large := by
    rcases h with ha | hb
    · exact (largeSpec i).mpr (.inl ((aspec i).mpr ((ha i).mp hi)))
    · exact (largeSpec i).mpr (.inr ((bspec i).mpr ((hb i).mp hi)))
  exact coefficientSum_scale_on_finite_superset E model omegaSpec laws scalarIn mapA mapB pointwise sumA sumB finite sub contains

#print axioms coefficientSum_add
#print axioms coefficientSum_scale
#print axioms coefficientSum_scale_on_finite_superset
#print axioms coefficientSum_add_on_finite_superset
#print axioms indexedFold_restrict

end OAI.PartitionConsistency.InternalCoefficientSumLinearity
