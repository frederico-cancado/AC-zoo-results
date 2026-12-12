import InternalFiniteLinearSortedSupports

/-! Finite subsets of a linearly ordered set inject into its finite words. -/

namespace OAI.PartitionConsistency.InternalLinearSortedSupportInjection

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFiniteLinearOrder InternalFiniteLinearSortedSupports InternalSortedFiniteSubsets
open InternalWordCodes

variable {M : Type*} (E : M → M → Prop)

/-- Uniformly encode a family of finite subsets of a linearly ordered set
by their increasing finite words. The ambient order need not be a well-order. -/
theorem exists_linearSortedSupportInjection (model : Models E ZF)
    {w carrier relation family : M}
    (omegaSpec : Realize E ![w] (omega 0)) (linear : LinearOn E relation carrier)
    (familySpec : ∀ s, E s family → Realize E ![s] finiteFormula ∧ ∀ x, E x s → E x carrier) :
    ∃ words codes, (∀ code, E code words ↔ Realize E ![w, carrier, code] (wordCode 0 1 2)) ∧
      Realize E ![codes, family, words] (injection 0 1 2) ∧
      ∀ s code, EdgeSpec E codes s code ↔ E s family ∧ SortedCode E w relation s code := by
  obtain ⟨words, wordsSpec⟩ := exists_wordCodes E model w carrier
  obtain ⟨codes, on, edges⟩ := exists_linearSortedSupportCodes E model omegaSpec linear familySpec
  have maps : Realize E ![codes, family, words] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![codes, family, words] 0 1 2).mpr ⟨on, ?_⟩
    intro s code hs edge
    obtain ⟨_, n, forward, inverse, hn, pres, invInj, _, _, codePair⟩ := (edges s code).mp edge
    have invMap := (realize_mapsTo E ![inverse, n, s] 0 1 2).mp
      ((realize_injection E ![inverse, n, s] 0 1 2).mp invInj).1
    have carrierMap : Realize E ![inverse, n, carrier] (mapsTo 0 1 2) :=
      (realize_mapsTo E ![inverse, n, carrier] 0 1 2).mpr
        ⟨invMap.1, fun i x hi e => (familySpec s hs).2 x (invMap.2 i x hi e)⟩
    exact (wordsSpec code).mpr ((realize_wordCode E ![w, carrier, code] 0 1 2).mpr
      ⟨n, hn, inverse, carrierMap, codePair⟩)
  have inj : Realize E ![codes, family, words] (injection 0 1 2) := by
    refine (realize_injection E ![codes, family, words] 0 1 2).mpr ⟨maps, ?_⟩
    intro s t code hs ht es et
    obtain ⟨_, n, f, g, hn, hp, gi, gs, gedges, sp⟩ := (edges s code).mp es
    obtain ⟨_, n', f', g', hn', hp', gi', gs', gedges', tp⟩ := (edges t code).mp et
    obtain ⟨sameN, sameG⟩ := orderedPair_injective E sp tp
    subst n'; subst g'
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
  exact ⟨words, codes, wordsSpec, inj, edges⟩

#print axioms exists_linearSortedSupportInjection

end OAI.PartitionConsistency.InternalLinearSortedSupportInjection
