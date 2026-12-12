import InternalOmegaSquareCountable
import InternalPowerSets

/-! The proposal obstruction at all internally countable histories. -/

namespace OAI.PartitionConsistency.InternalCountableHistories

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteSets InternalFiniteRanges InternalPowerSets
open InternalCardinalMinima InternalHartogsInitial InternalHartogs
open InternalCountableWellOrders InternalOmegaSquareCountable
open InternalOwnerHartogs
open InternalOrdinalOrder

variable {M : Type*} (E : M → M → Prop)

/-- An internal injection carries finite subsets injectively to finite subsets. -/
theorem finiteSubsets_inject_of_inject (model : Models E ZF)
    {a b finiteA finiteB f : M}
    (aSpec : ∀ s, E s finiteA ↔ (∀ x, E x s → E x a) ∧ Realize E ![s] finiteFormula)
    (bSpec : ∀ s, E s finiteB ↔ (∀ x, E x s → E x b) ∧ Realize E ![s] finiteFormula)
    (injection : Realize E ![f, a, b] (injection 0 1 2)) : Injects E finiteA finiteB := by
  obtain ⟨pa, paSpec⟩ := exists_powerSet E model a
  obtain ⟨pb, pbSpec⟩ := exists_powerSet E model b
  obtain ⟨g, gInj, image⟩ := powerSet_imageInjection E model paSpec pbSpec injection
  have gi := (realize_injection E ![g, pa, pb] 0 1 2).mp gInj
  have gm := (realize_mapsTo E ![g, pa, pb] 0 1 2).mp gi.1
  have fm := (realize_mapsTo E ![f, a, b] 0 1 2).mp
    ((realize_injection E ![f, a, b] 0 1 2).mp injection).1
  have sub (s : M) (hs : E s finiteA) : E s pa := (paSpec s).mpr ((aSpec s).mp hs).1
  obtain ⟨h, hOn, hEdge⟩ := exists_graphRestriction E model gm.1 sub
  have into : Realize E ![h, finiteA, finiteB] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![h, finiteA, finiteB] 0 1 2).mpr ⟨hOn, ?_⟩
    intro s t hs edge
    have ge := ((hEdge s t).mp edge).2
    have imageSpec := image s t ge
    have sSub := ((aSpec s).mp hs).1
    obtain ⟨restricted, restrictedOn, restrictedEdge⟩ := exists_graphRestriction E model fm.1 sSub
    have tFinite : Realize E ![t] finiteFormula :=
      finite_image_of_finite_domain E model restrictedOn ((aSpec s).mp hs).2
        (fun y => (imageSpec y).trans ⟨
          fun ⟨x, hx, e⟩ => ⟨x, hx, (restrictedEdge x y).mpr ⟨hx, e⟩⟩,
          fun ⟨x, hx, e⟩ => ⟨x, hx, ((restrictedEdge x y).mp e).2⟩⟩)
    apply (bSpec t).mpr
    refine ⟨?_, tFinite⟩
    intro y hy
    obtain ⟨x, hx, fxy⟩ := (imageSpec y).mp hy
    exact fm.2 x y (sSub x hx) fxy
  refine ⟨h, (realize_injection E ![h, finiteA, finiteB] 0 1 2).mpr ⟨into, ?_⟩⟩
  intro s t v hs ht es et
  exact gi.2 s t v (sub s hs) (sub t ht) ((hEdge s v).mp es).2 ((hEdge t v).mp et).2

/-- The label set of any countable internal history is countable. -/
theorem countableHistory_labels_inject_omega (model : Models E ZF)
    {w history finiteSets labels : M} (hw : Realize E ![w] (omega 0))
    (countable : Injects E history w)
    (finiteSpec : ∀ s, E s finiteSets ↔ (∀ x, E x s → E x history) ∧ Realize E ![s] finiteFormula)
    (cart : Realize E ![labels, finiteSets, w] (cartesian 0 1 2)) : Injects E labels w := by
  obtain ⟨omegaFinite, omegaFiniteSpec⟩ := exists_finiteSubsetSet E model w
  obtain ⟨f, inj⟩ := countable
  obtain ⟨g, gInj⟩ := finiteSubsets_inject_of_inject E model finiteSpec omegaFiniteSpec inj
  obtain ⟨swapped, swappedCart⟩ := exists_cartesian E model w finiteSets
  obtain ⟨omegaLabels, omegaLabelsCart⟩ := exists_cartesian E model w omegaFinite
  obtain ⟨square, squareCart⟩ := exists_cartesian E model w w
  obtain ⟨h, hInj⟩ := finiteSubsets_omega_injects_omega E model hw omegaFiniteSpec
  exact injects_trans E model (product_injects_swapped E model cart swappedCart)
    (injects_trans E model (product_injects_of_right E model gInj swappedCart omegaLabelsCart)
      (injects_trans E model (product_injects_of_right E model hInj omegaLabelsCart squareCart)
        (omegaSquare_injects_omega E model hw squareCart)))

/-- The Hartogs label-product obstruction holds at every countable history. -/
theorem countableHistory_nonembedding (model : Models E ZF)
    {characters characterFinite w target theta history : M}
    (characterFiniteSpec : ∀ a, E a characterFinite ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hw : Realize E ![w] (omega 0))
    (product : Realize E ![target, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (countable : Injects E history w) :
    ∀ finiteSets labels,
      (∀ s, E s finiteSets ↔ (∀ x, E x s → E x history) ∧ Realize E ![s] finiteFormula) →
      Realize E ![labels, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, labels] (injection 0 1 2) := by
  intro finiteSets labels finiteSpec cart
  exact finiteSubsetHartogs_not_injects_countable E model characterFiniteSpec hw product hartogs
    (countableHistory_labels_inject_omega E model hw countable finiteSpec cart)

/-- Every stage below a countable ordinal satisfies the proposal obstruction. -/
theorem countableOrdinal_all_nonembedding (model : Models E ZF)
    {characters characterFinite w target theta bound : M}
    (characterFiniteSpec : ∀ a, E a characterFinite ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hw : Realize E ![w] (omega 0))
    (product : Realize E ![target, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (ordinalBound : Realize E ![bound] (ordinal 0)) (countable : Injects E bound w) :
    ∀ previous, E previous bound → ∀ finiteSets labels,
      (∀ s, E s finiteSets ↔ (∀ x, E x s → E x previous) ∧ Realize E ![s] finiteFormula) →
      Realize E ![labels, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, labels] (injection 0 1 2) := by
  intro previous hp
  have previousIntoBound : Injects E previous bound :=
    exists_inclusion_injection E model (fun x hx => ordinal_transitive E ordinalBound hp hx)
  exact countableHistory_nonembedding E model characterFiniteSpec hw product hartogs
    (injects_trans E model previousIntoBound countable)

/-- An ordinal whose members are countable has the proposal obstruction at
every stage, even if the ordinal itself is uncountable. -/
theorem countableStages_all_nonembedding (model : Models E ZF)
    {characters characterFinite w target theta bound : M}
    (characterFiniteSpec : ∀ a, E a characterFinite ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hw : Realize E ![w] (omega 0))
    (product : Realize E ![target, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (countableStages : ∀ previous, E previous bound → Injects E previous w) :
    ∀ previous, E previous bound → ∀ finiteSets labels,
      (∀ s, E s finiteSets ↔ (∀ x, E x s → E x previous) ∧ Realize E ![s] finiteFormula) →
      Realize E ![labels, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, labels] (injection 0 1 2) := by
  intro previous hp
  exact countableHistory_nonembedding E model characterFiniteSpec hw product hartogs (countableStages previous hp)

#print axioms finiteSubsets_inject_of_inject
#print axioms countableHistory_labels_inject_omega
#print axioms countableHistory_nonembedding
#print axioms countableOrdinal_all_nonembedding
#print axioms countableStages_all_nonembedding

end OAI.PartitionConsistency.InternalCountableHistories
