import InternalCountableHistories

/-! Hartogs label bounds from embeddings into the character set. -/

namespace OAI.PartitionConsistency.InternalCharacterHartogsStages

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteSets InternalCardinalMinima InternalHartogs InternalHartogsInitial
open InternalCountableHistories InternalCountableWellOrders InternalOmegaSquareCountable

variable {M : Type*} (E : M → M → Prop)

/-- A history embedding into the character set has its label product
embedding into the product defining the proposal Hartogs ordinal. -/
theorem labels_inject_of_history_inject (model : Models E ZF)
    {characters characterFinite w target history finiteSets labels : M}
    (characterFiniteSpec : ∀ s, E s characterFinite ↔
      (∀ x, E x s → E x characters) ∧ Realize E ![s] finiteFormula)
    (product : Realize E ![target, characterFinite, w] (cartesian 0 1 2))
    (historyIntoCharacters : Injects E history characters)
    (finiteSpec : ∀ s, E s finiteSets ↔ (∀ x, E x s → E x history) ∧ Realize E ![s] finiteFormula)
    (cart : Realize E ![labels, finiteSets, w] (cartesian 0 1 2)) : Injects E labels target := by
  obtain ⟨f, fInj⟩ := historyIntoCharacters
  obtain ⟨g, gInj⟩ := finiteSubsets_inject_of_inject E model finiteSpec characterFiniteSpec fInj
  obtain ⟨swappedLabels, swappedLabelsCart⟩ := exists_cartesian E model w finiteSets
  obtain ⟨swappedTarget, swappedTargetCart⟩ := exists_cartesian E model w characterFinite
  exact injects_trans E model (product_injects_swapped E model cart swappedLabelsCart)
    (injects_trans E model (product_injects_of_right E model gInj swappedLabelsCart swappedTargetCart)
      (product_injects_swapped E model swappedTargetCart product))

/-- The proposal nonembedding holds at every history embedding into the
character set, including histories that need not be countable. -/
theorem characterBoundedHistory_nonembedding (model : Models E ZF)
    {characters characterFinite w target theta history : M}
    (characterFiniteSpec : ∀ s, E s characterFinite ↔
      (∀ x, E x s → E x characters) ∧ Realize E ![s] finiteFormula)
    (product : Realize E ![target, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (historyIntoCharacters : Injects E history characters) :
    ∀ finiteSets labels,
      (∀ s, E s finiteSets ↔ (∀ x, E x s → E x history) ∧ Realize E ![s] finiteFormula) →
      Realize E ![labels, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, labels] (injection 0 1 2) := by
  intro finiteSets labels finiteSpec cart injection
  exact hartogs_not_injects E model hartogs
    (injects_trans E model injection
      (labels_inject_of_history_inject E model characterFiniteSpec product historyIntoCharacters finiteSpec cart))

/-- Every stage below the Hartogs ordinal of the character set satisfies
the proposal nonembedding for the larger finite-subset Hartogs target. -/
theorem characterHartogs_all_nonembedding (model : Models E ZF)
    {characters characterFinite w target theta bound : M}
    (characterFiniteSpec : ∀ s, E s characterFinite ↔
      (∀ x, E x s → E x characters) ∧ Realize E ![s] finiteFormula)
    (product : Realize E ![target, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (characterHartogs : Realize E ![characters, bound] (hartogsFor 0 1)) :
    ∀ previous, E previous bound → ∀ finiteSets labels,
      (∀ s, E s finiteSets ↔ (∀ x, E x s → E x previous) ∧ Realize E ![s] finiteFormula) →
      Realize E ![labels, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, labels] (injection 0 1 2) := by
  intro previous hp
  have into := ((realize_hartogsFor E ![characters, bound] 0 1).mp characterHartogs).2 previous |>.mp hp
  exact characterBoundedHistory_nonembedding E model characterFiniteSpec product hartogs into.2

#print axioms labels_inject_of_history_inject
#print axioms characterBoundedHistory_nonembedding
#print axioms characterHartogs_all_nonembedding

end OAI.PartitionConsistency.InternalCharacterHartogsStages
