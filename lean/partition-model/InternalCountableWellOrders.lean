import InternalFiniteProducts
import InternalFiniteOrdinalTypes
import InternalWellOrderedProducts
import InternalLeastDependentSubset
import InternalWellOrderFromEmbedding

/-! Countability of internal well-orders with finite initial segments. -/

namespace OAI.PartitionConsistency.InternalCountableWellOrders

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWellOrderCodes InternalFiberOrdinalRanks InternalFiniteOrdinalTypes InternalCardinalMinima
open InternalHartogsInitial InternalHartogs InternalFiniteSets
open InternalSetOperations InternalFiniteRanges InternalFiniteProducts InternalFinitePastDependence
open InternalWellOrderedProducts InternalLeastDependentSubset InternalOmegaBounds
open InternalWellOrderFromEmbedding InternalOrdinalBounds InternalEmbeddingOrdinals

variable {M : Type*} (E : M → M → Prop)

/-- A well-order whose proper initial segments are internally finite embeds
into the model's omega. The finite predecessor sets are supplied explicitly. -/
theorem injects_omega_of_finite_initialSegments (model : Models E ZF)
    {w domain relation : M} (hw : Realize E ![w] (omega 0))
    (order : WellOrderCode E domain relation)
    (finiteInitial : ∀ x, E x domain → ∃ initial,
      Realize E ![initial] finiteFormula ∧
      ∀ y, E y initial ↔ E y domain ∧ EdgeSpec E relation y x) :
    Injects E domain w := by
  obtain ⟨o, f, presentation⟩ := exists_ordinalPresentation E model order
  have inj := (realize_injection E ![f, domain, o] 0 1 2).mp presentation.injection
  have maps := (realize_mapsTo E ![f, domain, o] 0 1 2).mp inj.1
  have toOmega : Realize E ![f, domain, w] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![f, domain, w] 0 1 2).mpr ⟨maps.1, ?_⟩
    intro x u hx edge
    obtain ⟨initial, finite, spec⟩ := finiteInitial x hx
    obtain ⟨g, initialPresentation⟩ := ordinalPresentation_initialSegment E model presentation hx edge spec
    exact finiteOrderType_mem_omega E model hw finite initialPresentation
  exact ⟨f, (realize_injection E ![f, domain, w] 0 1 2).mpr ⟨toOmega, inj.2⟩⟩

/-- A finite-subset Hartogs ordinal cannot inject into a set with such an
order. This leaves construction of the order as an explicit hypothesis. -/
theorem hartogs_nonembedding_of_finite_initialSegments (model : Models E ZF)
    {characters characterFinite w target theta domain relation : M}
    (finiteSpec : ∀ a, E a characterFinite ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hw : Realize E ![w] (omega 0))
    (product : Realize E ![target, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (order : WellOrderCode E domain relation)
    (finiteInitial : ∀ x, E x domain → ∃ initial,
      Realize E ![initial] finiteFormula ∧
      ∀ y, E y initial ↔ E y domain ∧ EdgeSpec E relation y x) :
    ¬ Injects E theta domain :=
  finiteSubsetHartogs_not_injects_countable E model finiteSpec hw product hartogs
    (injects_omega_of_finite_initialSegments E model hw order finiteInitial)

/-- An internal product of omega with a finite well-ordered set embeds into
omega, by the lexicographic order with the omega coordinate first. -/
theorem omega_times_finite_injects_omega (model : Models E ZF)
    {w finite carrierOrder product : M} (hw : Realize E ![w] (omega 0))
    (finiteCarrier : Realize E ![finite] finiteFormula)
    (orderCarrier : WellOrderCode E finite carrierOrder)
    (cart : Realize E ![product, w, finite] (cartesian 0 1 2)) :
    Injects E product w := by
  obtain ⟨omegaOrder, omegaWellOrder, omegaEdges⟩ :=
    exists_ordinalMembershipWellOrder E model (omega_is_ordinal E model hw)
  obtain ⟨relation, order, edges⟩ := exists_lexProductWellOrder E model omegaWellOrder orderCarrier cart
  apply injects_omega_of_finite_initialSegments E model hw order
  intro x hx
  let pred : Formula 3 := edge 0 2 1
  obtain ⟨initial, initialSpec⟩ := (realize_separation E pred).mp
    (model _ (IsZFAxiom.separation pred)) ![relation, x] product
  have spec (y : M) : E y initial ↔ E y product ∧ EdgeSpec E relation y x :=
    (initialSpec y).trans (and_congr_right fun _ => realize_edge E _ 0 2 1)
  obtain ⟨n, a, hn, ha, pairX⟩ := ((realize_cartesian E ![product, w, finite] 0 1 2).mp cart x).mp hx
  obtain ⟨succ, succIn, succSpec⟩ := ((realize_omega E ![w] 0).mp hw).1.2 n hn
  obtain ⟨rectangle, rectangleCart⟩ := exists_cartesian E model succ finite
  have rectangleFinite := finite_cartesian E model (omega_member_is_finite E model hw succIn) finiteCarrier rectangleCart
  refine ⟨initial, finite_of_subset E model rectangleFinite ?_, spec⟩
  intro y hy
  obtain ⟨hyProd, before⟩ := (spec y).mp hy
  obtain ⟨m, b, hm, hb, pairY⟩ := ((realize_cartesian E ![product, w, finite] 0 1 2).mp cart y).mp hyProd
  obtain ⟨m', b', n', a', pairY', pairX', comparison⟩ := (edges y x hyProd hx).mp before
  obtain ⟨em, eb⟩ := orderedPair_injective E pairY' pairY
  obtain ⟨en, ea⟩ := orderedPair_injective E pairX' pairX
  rw [em, eb, en, ea] at comparison
  have mSucc : E m succ := by
    rcases comparison with less | ⟨same, _⟩
    · exact (succSpec m).mpr (.inl ((omegaEdges m n).mp less).2.2)
    · exact (succSpec m).mpr (.inr same)
  exact ((realize_cartesian E ![rectangle, succ, finite] 0 1 2).mp rectangleCart y).mpr
    ⟨m, b, mSucc, hb, pairY⟩

private def reversePair : Formula 2 :=
  .ex (.ex ((orderedPair 0 2 3).conj (orderedPair 1 3 2)))

private theorem realize_reversePair (x y : M) :
    Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) reversePair ↔
      ∃ a b, OrderedPairSpec E x a b ∧ OrderedPairSpec E y b a := by
  simp [reversePair, Realize, realize_orderedPair, Fin.snoc, Fin.castPred, Fin.castLT]

/-- Reversing ordered-pair coordinates injects a Cartesian product into the
product with the factors exchanged. -/
theorem product_injects_swapped (model : Models E ZF) {a b product swapped : M}
    (cart : Realize E ![product, a, b] (cartesian 0 1 2))
    (swappedCart : Realize E ![swapped, b, a] (cartesian 0 1 2)) :
    Injects E product swapped := by
  have total (x : M) (hx : E x product) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) reversePair := by
    obtain ⟨u, v, _, _, pair⟩ := ((realize_cartesian E ![product, a, b] 0 1 2).mp cart x).mp hx
    obtain ⟨y, yp⟩ := orderedPair_exists E model v u
    refine ⟨y, (realize_reversePair E x y).mpr ⟨u, v, pair, yp⟩, ?_⟩
    intro z hz
    obtain ⟨u', v', xp, zp⟩ := (realize_reversePair E x z).mp hz
    obtain ⟨eu, ev⟩ := orderedPair_injective E xp pair
    rw [eu, ev] at zp
    exact orderedPair_unique E model zp yp
  obtain ⟨f, on, edges⟩ := exists_functionGraph E model reversePair Fin.elim0 product total
  have value (x y : M) (edge : EdgeSpec E f x y) :
      ∃ u v, OrderedPairSpec E x u v ∧ OrderedPairSpec E y v u :=
    (realize_reversePair E x y).mp (((edges x y).mp ((realize_edge E ![f, x, y] 0 1 2).mpr edge)).2)
  refine ⟨f, (realize_injection E ![f, product, swapped] 0 1 2).mpr ⟨?_, ?_⟩⟩
  · refine (realize_mapsTo E ![f, product, swapped] 0 1 2).mpr ⟨on, ?_⟩
    intro x y hx edge
    obtain ⟨u, v, xp, yp⟩ := value x y edge
    obtain ⟨u', v', hu, hv, xp'⟩ := ((realize_cartesian E ![product, a, b] 0 1 2).mp cart x).mp hx
    obtain ⟨eu, ev⟩ := orderedPair_injective E xp' xp
    rw [eu] at hu
    rw [ev] at hv
    exact ((realize_cartesian E ![swapped, b, a] 0 1 2).mp swappedCart y).mpr ⟨v, u, hv, hu, yp⟩
  · intro x z y _ _ ex ez
    obtain ⟨a, b, xp, yp⟩ := value x y ex
    obtain ⟨c, d, zp, yp'⟩ := value z y ez
    obtain ⟨eb, ea⟩ := orderedPair_injective E yp' yp
    rw [eb, ea] at zp
    exact orderedPair_unique E model xp zp

/-- A finite set times omega is countable in any model of ZF. -/
theorem finite_times_omega_injects_omega (model : Models E ZF)
    {w finite product : M} (hw : Realize E ![w] (omega 0))
    (finiteCarrier : Realize E ![finite] finiteFormula)
    (cart : Realize E ![product, finite, w] (cartesian 0 1 2)) :
    Injects E product w := by
  obtain ⟨w', hw', n, hn, f, inj, surj⟩ := (realize_finiteFormula E finite).mp finiteCarrier
  have ordN := ordinal_of_mem E model (omega_is_ordinal E model hw') hn
  obtain ⟨inverse, inverseInj, _, _⟩ := exists_inverse_bijection E model inj surj
  have wo : Realize E ![finite] (wellorderable 0) :=
    (realize_wellorderable E ![finite] 0).mpr ⟨n, ordN, inverse, inverseInj⟩
  obtain ⟨relation, order⟩ := exists_wellOrder_of_wellorderable E model wo
  obtain ⟨swapped, swappedCart⟩ := exists_cartesian E model w finite
  exact injects_trans E model (product_injects_swapped E model cart swappedCart)
    (omega_times_finite_injects_omega E model hw finiteCarrier order swappedCart)

/-- The nonembedding required by the proposal recursion holds for every
internally finite history, directly from the Hartogs construction. -/
theorem finiteHistory_nonembedding (model : Models E ZF)
    {characters characterFinite w target theta history : M}
    (characterFiniteSpec : ∀ a, E a characterFinite ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hw : Realize E ![w] (omega 0))
    (product : Realize E ![target, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (historyFinite : Realize E ![history] finiteFormula) :
    ∀ finiteSets stageTarget,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i history) ∧ Realize E ![a] finiteFormula) →
      Realize E ![stageTarget, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, stageTarget] (injection 0 1 2) := by
  intro finiteSets stageTarget finiteSpec stageProduct
  have finiteSetsFinite := finite_subsets_of_finite E model historyFinite
    (fun s hs => ((finiteSpec s).mp hs).1)
  exact finiteSubsetHartogs_not_injects_countable E model characterFiniteSpec hw product hartogs
    (finite_times_omega_injects_omega E model hw finiteSetsFinite stageProduct)

#print axioms injects_omega_of_finite_initialSegments
#print axioms hartogs_nonembedding_of_finite_initialSegments
#print axioms omega_times_finite_injects_omega
#print axioms product_injects_swapped
#print axioms finite_times_omega_injects_omega
#print axioms finiteHistory_nonembedding

end OAI.PartitionConsistency.InternalCountableWellOrders
