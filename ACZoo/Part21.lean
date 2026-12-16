module

public import ACZoo.Part01
public import ACZoo.Part02
public import ACZoo.Part03
public import ACZoo.Part04
public import ACZoo.Part06
public import ACZoo.Part07
public import ACZoo.Part09
public import ACZoo.Part10
public import ACZoo.Part11
public import ACZoo.Part16
public import ACZoo.Part17
public import ACZoo.Part18
public import ACZoo.Part19
public import ACZoo.Part20

@[expose] public section

/- InternalCountableWellOrders · Frederico Cançado, CC BY 4.0. -/
section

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

def reversePair : Formula 2 :=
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








end OAI.PartitionConsistency.InternalCountableWellOrders

end

/- InternalOmegaSquareCountable · Frederico Cançado, CC BY 4.0. -/
section

/-! Countability of the internal Cartesian square of omega. -/

namespace OAI.PartitionConsistency.InternalOmegaSquareCountable

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteSets InternalFiniteRanges InternalFiniteProducts
open InternalFinitePastDependence InternalOmegaBounds InternalOrdinalBounds InternalOrdinalOrder
open InternalWellOrderCodes InternalWellOrderedProducts InternalWellOrderedStageFibers
open InternalCountableWellOrders InternalLeastDependentSubset InternalCardinalMinima
open InternalFiniteSubsetSizeOrder
open InternalCardinalOperations InternalHartogsInitial InternalHartogs

variable {M : Type*} (E : M → M → Prop)

def pairMaximum : Formula 2 := .ex (.ex ((orderedPair 0 2 3).conj
  (((Formula.equal 1 2).conj ((Formula.mem 3 2).disj (Formula.equal 3 2))).disj
   ((Formula.equal 1 3).conj ((Formula.mem 2 3).disj (Formula.equal 2 3))))))

private theorem realize_pairMaximum (p n : M) :
    Realize E (Fin.snoc (Fin.snoc Fin.elim0 p) n) pairMaximum ↔
      ∃ a b, OrderedPairSpec E p a b ∧
        ((n = a ∧ (E b a ∨ b = a)) ∨ (n = b ∧ (E a b ∨ a = b))) := by
  simp [pairMaximum, Realize, realize_orderedPair, Fin.snoc, Fin.castPred, Fin.castLT]

/-- The coordinate maximum is a first-order definable function on omega squared. -/
theorem exists_omegaSquareMaximum (model : Models E ZF) {w square : M}
    (hw : Realize E ![w] (omega 0))
    (cart : Realize E ![square, w, w] (cartesian 0 1 2)) :
    ∃ stages, Realize E ![stages, square, w] (mapsTo 0 1 2) ∧
      ∀ p n, EdgeSpec E stages p n ↔ E p square ∧ ∃ a b,
        OrderedPairSpec E p a b ∧
          ((n = a ∧ (E b a ∨ b = a)) ∨ (n = b ∧ (E a b ∨ a = b))) := by
  have ord := omega_is_ordinal E model hw
  have total (p : M) (hp : E p square) :
      ∃! n, Realize E (Fin.snoc (Fin.snoc Fin.elim0 p) n) pairMaximum := by
    obtain ⟨a, b, ha, hb, pair⟩ := ((realize_cartesian E ![square, w, w] 0 1 2).mp cart p).mp hp
    have candidate : ∃ n, (n = a ∧ (E b a ∨ b = a)) ∨ (n = b ∧ (E a b ∨ a = b)) := by
      rcases (realize_membershipLinear E ![w] 0).mp ord.2.1 |>.2.2 a b ha hb with eq | lt | gt
      · exact ⟨a, .inl ⟨rfl, .inr eq.symm⟩⟩
      · exact ⟨b, .inr ⟨rfl, .inl lt⟩⟩
      · exact ⟨a, .inl ⟨rfl, .inl gt⟩⟩
    obtain ⟨n, hn⟩ := candidate
    refine ⟨n, (realize_pairMaximum E p n).mpr ⟨a, b, pair, hn⟩, ?_⟩
    intro m hm
    obtain ⟨a', b', pair', hm⟩ := (realize_pairMaximum E p m).mp hm
    obtain ⟨ea, eb⟩ := orderedPair_injective E pair' pair
    rw [ea, eb] at hm
    rcases hm with ⟨ma, hba⟩ | ⟨mb, hab⟩ <;>
      rcases hn with ⟨na, hba'⟩ | ⟨nb, hab'⟩
    · exact ma.trans na.symm
    · rcases hba with hba | eq
      · rcases hab' with hab | eq
        · exact (mem_irrefl E model a (ordinal_transitive E (ordinal_of_mem E model ord ha) hba hab)).elim
        · exact ma.trans (eq.trans nb.symm)
      · exact ma.trans (eq.symm.trans nb.symm)
    · rcases hab with hab | eq
      · rcases hba' with hba | eq
        · exact (mem_irrefl E model a (ordinal_transitive E (ordinal_of_mem E model ord ha) hba hab)).elim
        · exact mb.trans (eq.trans na.symm)
      · exact mb.trans (eq.symm.trans na.symm)
    · exact mb.trans nb.symm
  obtain ⟨stages, on, edges⟩ := exists_functionGraph E model pairMaximum Fin.elim0 square total
  have spec (p n : M) : EdgeSpec E stages p n ↔ E p square ∧ ∃ a b,
      OrderedPairSpec E p a b ∧
        ((n = a ∧ (E b a ∨ b = a)) ∨ (n = b ∧ (E a b ∨ a = b))) :=
    (realize_edge E ![stages, p, n] 0 1 2).symm.trans
      ((edges p n).trans (and_congr_right fun _ => realize_pairMaximum E p n))
  refine ⟨stages, (realize_mapsTo E ![stages, square, w] 0 1 2).mpr ⟨on, ?_⟩, spec⟩
  intro p n hp edge
  obtain ⟨_, a, b, pair, max⟩ := (spec p n).mp edge
  obtain ⟨a', b', ha, hb, pair'⟩ := ((realize_cartesian E ![square, w, w] 0 1 2).mp cart p).mp hp
  obtain ⟨ea, eb⟩ := orderedPair_injective E pair pair'
  rcases max with ⟨eq, _⟩ | ⟨eq, _⟩
  · exact eq.symm ▸ ea.symm ▸ ha
  · exact eq.symm ▸ eb.symm ▸ hb

/-- The Cartesian square of an internal omega injects into that omega. -/
theorem omegaSquare_injects_omega (model : Models E ZF) {w square : M}
    (hw : Realize E ![w] (omega 0))
    (cart : Realize E ![square, w, w] (cartesian 0 1 2)) :
    Injects E square w := by
  have ordinalW := omega_is_ordinal E model hw
  obtain ⟨omegaOrder, omegaWellOrder, _⟩ := exists_ordinalMembershipWellOrder E model ordinalW
  obtain ⟨tie, tieOrder, _⟩ := exists_lexProductWellOrder E model omegaWellOrder omegaWellOrder cart
  obtain ⟨stages, stageMap, stageSpec⟩ := exists_omegaSquareMaximum E model hw cart
  let fiberFormula : Formula 3 := edge 0 2 1
  have fibers (n : M) (_ : E n w) : ∃ fiber,
      (∀ x, E x fiber ↔ E x square ∧ EdgeSpec E stages x n) ∧ WellOrderCode E fiber tie := by
    obtain ⟨fiber, raw⟩ := (realize_separation E fiberFormula).mp
      (model _ (IsZFAxiom.separation fiberFormula)) ![stages, n] square
    have spec (x : M) : E x fiber ↔ E x square ∧ EdgeSpec E stages x n := by
      simpa [fiberFormula, realize_edge] using raw x
    have sub (x : M) (hx : E x fiber) : E x square := ((spec x).mp hx).1
    exact ⟨fiber, spec, ⟨fun x hx => tieOrder.irrefl x (sub x hx),
      fun x y z hx hy hz => tieOrder.trans x y z (sub x hx) (sub y hy) (sub z hz),
      fun x y hx hy => tieOrder.total x y (sub x hx) (sub y hy),
      fun a ha inhabited => tieOrder.minimum a (fun x hx => sub x (ha x hx)) inhabited⟩⟩
  obtain ⟨priority, order, prioritySpec⟩ :=
    exists_wellOrder_of_wellOrderedStageFibers E model ordinalW stageMap fibers
  apply injects_omega_of_finite_initialSegments E model hw order
  intro x hx
  let pred : Formula 3 := edge 0 2 1
  obtain ⟨initial, raw⟩ := (realize_separation E pred).mp
    (model _ (IsZFAxiom.separation pred)) ![priority, x] square
  have initialSpec (y : M) : E y initial ↔ E y square ∧ EdgeSpec E priority y x := by
    simpa [pred, realize_edge] using raw y
  have stageInfo := (realize_mapsTo E ![stages, square, w] 0 1 2).mp stageMap
  obtain ⟨n, nx, _⟩ := ((realize_functionOn E ![stages, square] 0 1).mp stageInfo.1).2 x hx
  have hn := stageInfo.2 x n hx nx
  obtain ⟨successor, hs, succSpec⟩ := ((realize_omega E ![w] 0).mp hw).1.2 n hn
  obtain ⟨rectangle, rectangleCart⟩ := exists_cartesian E model successor successor
  have rectFinite := omega_rectangle_finite E model hw hs hs rectangleCart
  refine ⟨initial, finite_of_subset E model rectFinite ?_, initialSpec⟩
  intro y hy
  obtain ⟨hySquare, before⟩ := (initialSpec y).mp hy
  obtain ⟨m, n', ym, xn', compared⟩ := (prioritySpec y x hySquare hx).mp before
  have uniqueN := ((realize_functionOn E ![stages, square] 0 1).mp stageInfo.1).2 x hx
  have sameN : n' = n := (uniqueN.choose_spec.2 n' xn').trans (uniqueN.choose_spec.2 n nx).symm
  rw [sameN] at compared
  have mLe : E m n ∨ m = n := compared.elim Or.inl (fun h => .inr h.1)
  obtain ⟨_, a, b, pair, max⟩ := (stageSpec y m).mp ym
  have ordN := ordinal_of_mem E model ordinalW hn
  have below (z : M) (hz : E z m ∨ z = m) : E z successor := by
    apply (succSpec z).mpr
    rcases mLe with mlt | meq
    · exact .inl (hz.elim (fun h => ordinal_transitive E ordN mlt h) (fun h => h.symm ▸ mlt))
    · exact hz.elim (fun h => .inl (meq ▸ h)) (fun h => .inr (h.trans meq))
  have coordinates : (E a m ∨ a = m) ∧ (E b m ∨ b = m) := by
    rcases max with ⟨ma, ba⟩ | ⟨mb, ab⟩
    · exact ⟨.inr ma.symm, ba.elim (fun h => .inl (ma.symm ▸ h)) (fun h => .inr (h.trans ma.symm))⟩
    · exact ⟨ab.elim (fun h => .inl (mb.symm ▸ h)) (fun h => .inr (h.trans mb.symm)), .inr mb.symm⟩
  exact ((realize_cartesian E ![rectangle, successor, successor] 0 1 2).mp rectangleCart y).mpr
    ⟨a, b, below a coordinates.1, below b coordinates.2, pair⟩

/-- Each internally finite set of natural numbers is bounded by a natural number. -/
theorem finite_subset_omega_bounded (model : Models E ZF) {w s : M}
    (hw : Realize E ![w] (omega 0)) (finite : Realize E ![s] finiteFormula)
    (sub : ∀ x, E x s → E x w) : ∃ bound, E bound w ∧ ∀ x, E x s → E x bound := by
  obtain ⟨w', hw', n, hn, f, _, surj⟩ := (realize_finiteFormula E s).mp finite
  have same := InternalFiniteOrdinalTypes.omega_unique E model hw' hw
  subst w'
  have onto := (realize_surjection E ![f, n, s] 0 1 2).mp surj
  have fm := (realize_mapsTo E ![f, n, s] 0 1 2).mp onto.1
  have mapW : Realize E ![f, n, w] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![f, n, w] 0 1 2).mpr ⟨fm.1, fun x y hx edge => sub y (fm.2 x y hx edge)⟩
  obtain ⟨bound, hb, bounds⟩ := exists_bound_for_omegaMap E model hw hn mapW
  exact ⟨bound, hb, fun x hx => by
    obtain ⟨i, hi, edge⟩ := onto.2 x hx
    exact bounds i x hi edge⟩

def leastBound : Formula 2 := (ordinal 1).conj ((subset 0 1).conj
  (.all ((Formula.mem 2 1).imp ((subset 0 2).neg))))

private theorem realize_leastBound (s n : M) :
    Realize E (Fin.snoc (Fin.snoc Fin.elim0 s) n) leastBound ↔
      Realize E ![n] (ordinal 0) ∧ (∀ x, E x s → E x n) ∧
        ∀ k, E k n → ¬ (∀ x, E x s → E x k) := by
  simp [leastBound, Realize, realize_subset, ordinal, transitiveSet, membershipLinear,
    membershipWellFounded, realize_rename, realize_nonempty, Fin.snoc, Fin.castPred, Fin.castLT]

/-- Finite subsets of omega have a uniquely determined least ordinal bound,
which is itself a natural number. -/
theorem finite_subset_omega_leastBound (model : Models E ZF) {w s : M}
    (hw : Realize E ![w] (omega 0)) (finite : Realize E ![s] finiteFormula)
    (sub : ∀ x, E x s → E x w) : ∃! n,
      E n w ∧ Realize E (Fin.snoc (Fin.snoc Fin.elim0 s) n) leastBound := by
  obtain ⟨bound, hb, hbound⟩ := finite_subset_omega_bounded E model hw finite sub
  have ordW := omega_is_ordinal E model hw
  have ordBound := ordinal_of_mem E model ordW hb
  let φ : Formula 2 := subset 0 1
  have meaning (n : M) : Realize E (Fin.snoc ![s] n) φ ↔ ∀ x, E x s → E x n :=
    realize_subset E _ 0 1
  obtain ⟨n, ⟨ordN, nbound, least⟩, unique⟩ :=
    existsUnique_leastOrdinal E model φ ![s] ⟨bound, ordBound, (meaning bound).mpr hbound⟩
  have nIn : E n w := by
    rcases ordinal_trichotomy E model ordN ordBound with eq | lt | gt
    · exact eq.symm ▸ hb
    · exact ordinal_transitive E ordW hb lt
    · exact (least bound ordBound ((meaning bound).mpr hbound) gt).elim
  have nSpec : Realize E (Fin.snoc (Fin.snoc Fin.elim0 s) n) leastBound := by
    apply (realize_leastBound E s n).mpr
    refine ⟨ordN, (meaning n).mp nbound, ?_⟩
    intro k kn kb
    exact least k (ordinal_of_mem E model ordN kn) ((meaning k).mpr kb) kn
  refine ⟨n, ⟨nIn, nSpec⟩, ?_⟩
  intro other ⟨_, otherSpec⟩
  obtain ⟨otherOrd, otherBound, otherLeast⟩ := (realize_leastBound E s other).mp otherSpec
  apply unique other
  refine ⟨otherOrd, (meaning other).mpr otherBound, ?_⟩
  intro k _ hk ko
  exact otherLeast k ko ((meaning k).mp hk)

def leastNaturalBound : Formula 3 :=
  (Formula.mem 2 0).conj (rename ![1, 2] leastBound)

private theorem realize_leastNaturalBound (w s n : M) :
    Realize E (Fin.snoc (Fin.snoc ![w] s) n) leastNaturalBound ↔
      E n w ∧ Realize E (Fin.snoc (Fin.snoc Fin.elim0 s) n) leastBound := by
  have env : (Fin.snoc (Fin.snoc ![w] s) n) ∘ ![(1 : Fin 3), 2] =
      Fin.snoc (Fin.snoc Fin.elim0 s) n := by
    funext i; fin_cases i <;> rfl
  simp only [leastNaturalBound, Realize, realize_rename, env]
  rfl

/-- The internal family of finite subsets of omega injects into omega. -/
theorem finiteSubsets_omega_injects_omega (model : Models E ZF) {w finiteSets : M}
    (hw : Realize E ![w] (omega 0))
    (finiteSpec : ∀ s, E s finiteSets ↔ (∀ x, E x s → E x w) ∧ Realize E ![s] finiteFormula) :
    Injects E finiteSets w := by
  have ordW := omega_is_ordinal E model hw
  obtain ⟨omegaOrder, omegaWO, _⟩ := exists_ordinalMembershipWellOrder E model ordW
  obtain ⟨otherSets, words, sorted, lengths, sizes, tie, otherSpec, _, _, _, _, _, _, _, tieOrder, _⟩ :=
    exists_sizeFirstFiniteSubsetOrder E model hw omegaWO
  have same : otherSets = finiteSets := model_extensionality E model fun s =>
    (otherSpec s).trans (finiteSpec s).symm
  subst otherSets
  have total (s : M) (hs : E s finiteSets) :
      ∃! n, Realize E (Fin.snoc (Fin.snoc ![w] s) n) leastNaturalBound := by
    have hs' := (finiteSpec s).mp hs
    obtain ⟨n, hn, unique⟩ := finite_subset_omega_leastBound E model hw hs'.2 hs'.1
    exact ⟨n, (realize_leastNaturalBound E w s n).mpr hn,
      fun other h => unique other ((realize_leastNaturalBound E w s other).mp h)⟩
  obtain ⟨stages, on, edges⟩ := exists_functionGraph E model leastNaturalBound ![w] finiteSets total
  have stageSpec (s n : M) : EdgeSpec E stages s n ↔ E s finiteSets ∧ E n w ∧
      Realize E (Fin.snoc (Fin.snoc Fin.elim0 s) n) leastBound :=
    (realize_edge E ![stages, s, n] 0 1 2).symm.trans
      ((edges s n).trans (and_congr_right fun _ => realize_leastNaturalBound E w s n))
  have stageMap : Realize E ![stages, finiteSets, w] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![stages, finiteSets, w] 0 1 2).mpr
      ⟨on, fun s n _ edge => ((stageSpec s n).mp edge).2.1⟩
  let fiberFormula : Formula 3 := edge 0 2 1
  have fibers (n : M) (_ : E n w) : ∃ fiber,
      (∀ s, E s fiber ↔ E s finiteSets ∧ EdgeSpec E stages s n) ∧ WellOrderCode E fiber tie := by
    obtain ⟨fiber, raw⟩ := (realize_separation E fiberFormula).mp
      (model _ (IsZFAxiom.separation fiberFormula)) ![stages, n] finiteSets
    have spec (s : M) : E s fiber ↔ E s finiteSets ∧ EdgeSpec E stages s n := by
      simpa [fiberFormula, realize_edge] using raw s
    have sub (s : M) (hs : E s fiber) : E s finiteSets := ((spec s).mp hs).1
    exact ⟨fiber, spec, ⟨fun s hs => tieOrder.irrefl s (sub s hs),
      fun x y z hx hy hz => tieOrder.trans x y z (sub x hx) (sub y hy) (sub z hz),
      fun x y hx hy => tieOrder.total x y (sub x hx) (sub y hy),
      fun a ha inhabited => tieOrder.minimum a (fun s hs => sub s (ha s hs)) inhabited⟩⟩
  obtain ⟨priority, order, prioritySpec⟩ :=
    exists_wellOrder_of_wellOrderedStageFibers E model ordW stageMap fibers
  apply injects_omega_of_finite_initialSegments E model hw order
  intro s hs
  let pred : Formula 3 := edge 0 2 1
  obtain ⟨initial, raw⟩ := (realize_separation E pred).mp
    (model _ (IsZFAxiom.separation pred)) ![priority, s] finiteSets
  have initialSpec (t : M) : E t initial ↔ E t finiteSets ∧ EdgeSpec E priority t s := by
    simpa [pred, realize_edge] using raw t
  obtain ⟨n, sn, uniqueN⟩ := ((realize_functionOn E ![stages, finiteSets] 0 1).mp on).2 s hs
  have hn := ((stageSpec s n).mp sn).2.1
  obtain ⟨successor, hsuc, succSpec⟩ := ((realize_omega E ![w] 0).mp hw).1.2 n hn
  have finiteSuc := omega_member_is_finite E model hw hsuc
  refine ⟨initial, finite_subsets_of_finite E model finiteSuc ?_, initialSpec⟩
  intro t ht x hx
  obtain ⟨htSet, before⟩ := (initialSpec t).mp ht
  obtain ⟨m, n', tm, sn', compared⟩ := (prioritySpec t s htSet hs).mp before
  have sameN : n' = n := (uniqueN n' sn').trans (uniqueN n sn).symm
  rw [sameN] at compared
  have mLe : E m n ∨ m = n := compared.elim Or.inl (fun h => .inr h.1)
  have xInM := ((realize_leastBound E t m).mp ((stageSpec t m).mp tm).2.2).2.1 x hx
  apply (succSpec x).mpr
  rcases mLe with lt | eq
  · exact .inl (ordinal_transitive E (ordinal_of_mem E model ordW hn) lt xInM)
  · exact .inl (eq ▸ xInM)

/-- An injection on the right factor induces an injection on products. -/
theorem product_injects_of_right (model : Models E ZF) {f a b c left right : M}
    (inject : Realize E ![f, b, c] (injection 0 1 2))
    (leftCart : Realize E ![left, a, b] (cartesian 0 1 2))
    (rightCart : Realize E ![right, a, c] (cartesian 0 1 2)) : Injects E left right := by
  have l := (realize_cartesian E ![left, a, b] 0 1 2).mp leftCart
  have r := (realize_cartesian E ![right, a, c] 0 1 2).mp rightCart
  have inj := (realize_injection E ![f, b, c] 0 1 2).mp inject
  have maps := (realize_mapsTo E ![f, b, c] 0 1 2).mp inj.1
  have values := ((realize_functionOn E ![f, b] 0 1).mp maps.1).2
  have coords (p u x : M) (hp : E p left) (pair : OrderedPairSpec E p u x) : E u a ∧ E x b := by
    obtain ⟨v, y, hv, hy, pair'⟩ := (l p).mp hp
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair' pair
    exact ⟨hv, hy⟩
  have total (p : M) (hp : E p left) : ∃! q,
      Realize E (Fin.snoc (Fin.snoc ![f] p) q) productValue := by
    obtain ⟨u, x, _, hx, pair⟩ := (l p).mp hp
    obtain ⟨y, edge, unique⟩ := values x hx
    obtain ⟨q, pairQ⟩ := orderedPair_exists E model u y
    refine ⟨q, (realize_productValue E f p q).mpr ⟨u, x, y, pair, pairQ, edge⟩, ?_⟩
    intro q' hq
    obtain ⟨u', x', y', pair', qpair', edge'⟩ := (realize_productValue E f p q').mp hq
    obtain ⟨eu, ex⟩ := orderedPair_injective E pair' pair
    subst u'; subst x'
    exact orderedPair_unique E model ((unique y' edge') ▸ qpair') pairQ
  obtain ⟨g, on, edges⟩ := exists_functionGraph E model productValue ![f] left total
  have spec (p q : M) : EdgeSpec E g p q ↔ E p left ∧
      ∃ u x y, OrderedPairSpec E p u x ∧ OrderedPairSpec E q u y ∧ EdgeSpec E f x y :=
    (realize_edge E ![g, p, q] 0 1 2).symm.trans
      ((edges p q).trans (and_congr_right fun _ => realize_productValue E f p q))
  have into : Realize E ![g, left, right] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![g, left, right] 0 1 2).mpr ⟨on, ?_⟩
    intro p q hp edge
    obtain ⟨_, u, x, y, pair, pairQ, fxy⟩ := (spec p q).mp edge
    obtain ⟨hu, hx⟩ := coords p u x hp pair
    exact (r q).mpr ⟨u, y, hu, maps.2 x y hx fxy, pairQ⟩
  refine ⟨g, (realize_injection E ![g, left, right] 0 1 2).mpr ⟨into, ?_⟩⟩
  intro p p' q hp hp' edge edge'
  obtain ⟨_, u, x, y, pair, qpair, fxy⟩ := (spec p q).mp edge
  obtain ⟨_, u', x', y', pair', qpair', fxy'⟩ := (spec p' q).mp edge'
  obtain ⟨eu, ey⟩ := orderedPair_injective E qpair' qpair
  subst u'; subst y'
  have ex := inj.2 x x' y (coords p u x hp pair).2 (coords p' u x' hp' pair').2 fxy fxy'
  exact orderedPair_unique E model (ex ▸ pair) pair'

/-- At the omega history, the finite-subset label product is countable. -/
theorem omegaHistory_labels_inject_omega (model : Models E ZF) {w finiteSets labels : M}
    (hw : Realize E ![w] (omega 0))
    (finiteSpec : ∀ s, E s finiteSets ↔ (∀ x, E x s → E x w) ∧ Realize E ![s] finiteFormula)
    (cart : Realize E ![labels, finiteSets, w] (cartesian 0 1 2)) : Injects E labels w := by
  obtain ⟨f, fInj⟩ := finiteSubsets_omega_injects_omega E model hw finiteSpec
  obtain ⟨swapped, swappedCart⟩ := exists_cartesian E model w finiteSets
  obtain ⟨square, squareCart⟩ := exists_cartesian E model w w
  exact injects_trans E model (product_injects_swapped E model cart swappedCart)
    (injects_trans E model (product_injects_of_right E model fInj swappedCart squareCart)
      (omegaSquare_injects_omega E model hw squareCart))

/-- The proposal recursion's label-product nonembedding holds at omega. -/
theorem omegaHistory_nonembedding (model : Models E ZF)
    {characters characterFinite w target theta : M}
    (characterFiniteSpec : ∀ a, E a characterFinite ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hw : Realize E ![w] (omega 0))
    (product : Realize E ![target, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1)) :
    ∀ finiteSets labels,
      (∀ s, E s finiteSets ↔ (∀ x, E x s → E x w) ∧ Realize E ![s] finiteFormula) →
      Realize E ![labels, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, labels] (injection 0 1 2) := by
  intro finiteSets labels finiteSpec cart
  exact finiteSubsetHartogs_not_injects_countable E model characterFiniteSpec hw product hartogs
    (omegaHistory_labels_inject_omega E model hw finiteSpec cart)

/-- The nonembedding hypothesis of the proposal recursion holds throughout
the successor of omega, including its first infinite stage. -/
theorem omegaSuccessor_all_nonembedding (model : Models E ZF)
    {characters characterFinite w target theta successor : M}
    (characterFiniteSpec : ∀ a, E a characterFinite ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hw : Realize E ![w] (omega 0))
    (product : Realize E ![target, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (succ : SuccessorSpec E successor w) :
    ∀ previous, E previous successor → ∀ finiteSets labels,
      (∀ s, E s finiteSets ↔ (∀ x, E x s → E x previous) ∧ Realize E ![s] finiteFormula) →
      Realize E ![labels, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, labels] (injection 0 1 2) := by
  intro previous hp
  rcases (succ previous).mp hp with finiteStage | equal
  · exact finiteHistory_nonembedding E model characterFiniteSpec hw product hartogs
      (omega_member_is_finite E model hw finiteStage)
  · subst previous
    exact omegaHistory_nonembedding E model characterFiniteSpec hw product hartogs











end OAI.PartitionConsistency.InternalOmegaSquareCountable

end

/- InternalCountableHistories · Frederico Cançado, CC BY 4.0. -/
section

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







end OAI.PartitionConsistency.InternalCountableHistories

end

/- InternalCharacterHartogsStages · Frederico Cançado, CC BY 4.0. -/
section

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





end OAI.PartitionConsistency.InternalCharacterHartogsStages

end

/- InternalCharacterHartogsRecursion · Frederico Cançado, CC BY 4.0. -/
section

/-! A verified proposal run through the character Hartogs ordinal without the nonembedding hypothesis. -/

namespace OAI.PartitionConsistency.InternalCharacterHartogsRecursion

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionSpaces InternalBasisCoordinates InternalWellOrderCodes InternalOrdinalRecursion
open InternalFunctionVectorSpace InternalLinearBasis InternalIndependentSubsets InternalProjectionLinearity
open InternalSortedFiniteSubsets InternalPointReachabilitySystem InternalCompressedCharacters InternalPowerSets
open InternalHartogs InternalHartogsInitial InternalOmegaBounds InternalFinitePastDependence InternalProposalRecursion
open InternalCharacterHartogsStages

variable {M : Type*} (E : M → M → Prop)

theorem exists_characterHartogs_goodProposalRecursion (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta original fullGenerating indices family character
      finiteSpace coefficientMap supports pairSpace transitions characters subsets characterGraph powers stages eligibles
      carrierOrder finiteSets sorted sizes priority fallback characterFinite hartogsTarget bound : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (fullSpec : ∀ v, E v fullGenerating ↔ ∃ i, E i theta ∧ EdgeSpec E original i v)
    (fullIndependent : Independent E w scalars vectors fullGenerating scalarZero zero alphabet eval)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (finiteIndexSpec : ∀ s, E s finiteSets ↔ (∀ i, E i s → E i theta) ∧ Realize E ![s] finiteFormula)
    (sortedSpec : ∀ s code, EdgeSpec E sorted s code ↔ E s finiteSets ∧ SortedCode E w carrierOrder s code)
    (sizesMap : Realize E ![sizes, finiteSets, w] (mapsTo 0 1 2))
    (sizeSpec : ∀ s n, EdgeSpec E sizes s n ↔ E s finiteSets ∧ ∃ code graph,
      EdgeSpec E sorted s code ∧ OrderedPairSpec E code n graph)
    (order : WellOrderCode E finiteSets priority)
    (sizeFirst : ∀ s t m n, E s finiteSets → E t finiteSets → EdgeSpec E sizes s m →
      EdgeSpec E sizes t n → E m n → EdgeSpec E priority s t)
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (eigenGenerators : ∀ i op b, E i indices → EdgeSpec E family i op → E b fullGenerating →
      (E i character → EdgeSpec E op b b) ∧ (¬ E i character → EdgeSpec E op b zero))
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ s, Realize E ![s] finiteFormula ∧ SupportSpec E basis scalarZero g s)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (supportsOn : Realize E ![supports, vectors] (functionOn 0 1))
    (supportsSpec : ∀ vector s, EdgeSpec E supports vector s ↔ E vector vectors ∧ ∃ graph,
      EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph s)
    (pairCart : Realize E ![pairSpace, indices, basis] (cartesian 0 1 2))
    (transitionSpec : ∀ pair s, EdgeSpec E transitions pair s ↔ E pair pairSpace ∧ ∃ i b op vector,
      OrderedPairSpec E pair i b ∧ EdgeSpec E family i op ∧ EdgeSpec E op b vector ∧ EdgeSpec E supports vector s)
    (system : PointReachabilitySystem E w indices basis transitions)
    (subsetsSpec : ∀ d, E d subsets ↔ (∀ b, E b d → E b basis) ∧ Realize E ![d] finiteFormula)
    (characterOn : Realize E ![characterGraph, subsets] (functionOn 0 1))
    (characterSpec : ∀ d result, EdgeSpec E characterGraph d result ↔ E d subsets ∧ ∀ c,
      E c result ↔ E c characters ∧ CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d c)
    (powersOn : Realize E ![powers, system.pointInputs] (functionOn 0 1))
    (powersSpec : ∀ pair p, EdgeSpec E powers pair p ↔ E pair system.pointInputs ∧ ∃ reached,
      EdgeSpec E system.pointReach pair reached ∧ PowerSetSpec E reached p)
    (stagesOn : Realize E ![stages, system.pointInputs] (functionOn 0 1))
    (stagesSpec : ∀ pair stage, EdgeSpec E stages pair stage ↔ E pair system.pointInputs ∧ ∃ p,
      EdgeSpec E powers pair p ∧ ∀ c, E c stage ↔
        ∃ d values, E d p ∧ EdgeSpec E characterGraph d values ∧ E c values)
    (eligibleOn : Realize E ![eligibles, basis] (functionOn 0 1))
    (eligibleSpec : ∀ point eligible, EdgeSpec E eligibles point eligible ↔ E point basis ∧ ∀ c,
      E c eligible ↔ E c characters ∧ ∃ parameter pair stage,
        E parameter system.wordFamilies ∧ OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair stage ∧ E c stage)
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (characterIn : E character characters) (defaultBlock : M)
    (characterFiniteSpec : ∀ a, E a characterFinite ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hartogsProduct : Realize E ![hartogsTarget, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![hartogsTarget, theta] (hartogsFor 0 1))
    (ordinalBound : Realize E ![bound] (ordinal 0)) (characterHartogs : Realize E ![characters, bound] (hartogsFor 0 1)) :
    ∃ graph, Run E proposalStep
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] graph bound ∧
      ∀ i block, E i bound → EdgeSpec E graph i block →
        Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
        (∀ b, E b block → E b basis ∧ ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible) ∧
        ∀ j old b, E j i → EdgeSpec E graph j old → E b old → ¬ E b block := by
  have allObstruction (previous : M) (hi : E previous bound) :=
    Or.inl (b := Realize E ![previous] finiteFormula ∧ ¬ Realize E ![theta] finiteFormula)
      (characterHartogs_all_nonembedding E model characterFiniteSpec hartogsProduct hartogs characterHartogs previous hi)
  exact exists_goodProposalRecursion E model omegaSpec field space setup basisSpec originalInj fullSpec fullIndependent
    ordinalTheta allObstruction finiteIndexSpec sortedSpec sizesMap sizeSpec order sizeFirst familyLinear eigenGenerators
    finiteSpec coeffMap coeffSpec supportsOn supportsSpec pairCart transitionSpec system subsetsSpec characterOn characterSpec
    powersOn powersSpec stagesOn stagesSpec eligibleOn eligibleSpec coeffInj characterIn defaultBlock
    ordinalBound



end OAI.PartitionConsistency.InternalCharacterHartogsRecursion

end

/- InternalUniformCharacterHartogsProposals · Frederico Cançado, CC BY 4.0. -/
section

/-! Uniform proposal runs through the character Hartogs ordinal. -/

namespace OAI.PartitionConsistency.InternalUniformCharacterHartogsProposals

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionSpaces InternalBasisCoordinates InternalWellOrderCodes InternalOrdinalRecursion
open InternalProposalRecursion InternalUniformProposalRuns InternalCharacterHartogsRecursion InternalCardinalMinima
open InternalUniformOrdinalRecursion
open InternalFunctionVectorSpace InternalLinearBasis InternalIndependentSubsets InternalProjectionLinearity
open InternalSortedFiniteSubsets InternalPointReachabilitySystem InternalCompressedCharacters InternalPowerSets InternalHartogs

variable {M : Type*} (E : M → M → Prop)

theorem exists_uniformCharacterHartogsGoodProposalRuns (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta slices indices family
      finiteSpace coefficientMap supports pairSpace transitions characters subsets characterGraph powers stages eligibles
      carrierOrder finiteSets sorted sizes priority fallback characterFinite hartogsTarget bound : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (ordinalBound : Realize E ![bound] (ordinal 0))
    (characterHartogs : Realize E ![characters, bound] (hartogsFor 0 1))
    (finiteIndexSpec : ∀ s, E s finiteSets ↔ (∀ i, E i s → E i theta) ∧ Realize E ![s] finiteFormula)
    (sortedSpec : ∀ s code, EdgeSpec E sorted s code ↔ E s finiteSets ∧ SortedCode E w carrierOrder s code)
    (sizesMap : Realize E ![sizes, finiteSets, w] (mapsTo 0 1 2))
    (sizeSpec : ∀ s n, EdgeSpec E sizes s n ↔ E s finiteSets ∧ ∃ code graph,
      EdgeSpec E sorted s code ∧ OrderedPairSpec E code n graph)
    (order : WellOrderCode E finiteSets priority)
    (sizeFirst : ∀ s t m n, E s finiteSets → E t finiteSets → EdgeSpec E sizes s m →
      EdgeSpec E sizes t n → E m n → EdgeSpec E priority s t)
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ s, Realize E ![s] finiteFormula ∧ SupportSpec E basis scalarZero g s)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (supportsOn : Realize E ![supports, vectors] (functionOn 0 1))
    (supportsSpec : ∀ vector s, EdgeSpec E supports vector s ↔ E vector vectors ∧ ∃ graph,
      EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph s)
    (pairCart : Realize E ![pairSpace, indices, basis] (cartesian 0 1 2))
    (transitionSpec : ∀ pair s, EdgeSpec E transitions pair s ↔ E pair pairSpace ∧ ∃ i b op vector,
      OrderedPairSpec E pair i b ∧ EdgeSpec E family i op ∧ EdgeSpec E op b vector ∧ EdgeSpec E supports vector s)
    (system : PointReachabilitySystem E w indices basis transitions)
    (subsetsSpec : ∀ d, E d subsets ↔ (∀ b, E b d → E b basis) ∧ Realize E ![d] finiteFormula)
    (characterOn : Realize E ![characterGraph, subsets] (functionOn 0 1))
    (characterSpec : ∀ d result, EdgeSpec E characterGraph d result ↔ E d subsets ∧ ∀ c,
      E c result ↔ E c characters ∧ CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d c)
    (powersOn : Realize E ![powers, system.pointInputs] (functionOn 0 1))
    (powersSpec : ∀ pair p, EdgeSpec E powers pair p ↔ E pair system.pointInputs ∧ ∃ reached,
      EdgeSpec E system.pointReach pair reached ∧ PowerSetSpec E reached p)
    (stagesOn : Realize E ![stages, system.pointInputs] (functionOn 0 1))
    (stagesSpec : ∀ pair stage, EdgeSpec E stages pair stage ↔ E pair system.pointInputs ∧ ∃ p,
      EdgeSpec E powers pair p ∧ ∀ c, E c stage ↔
        ∃ d values, E d p ∧ EdgeSpec E characterGraph d values ∧ E c values)
    (eligibleOn : Realize E ![eligibles, basis] (functionOn 0 1))
    (eligibleSpec : ∀ point eligible, EdgeSpec E eligibles point eligible ↔ E point basis ∧ ∀ c,
      E c eligible ↔ E c characters ∧ ∃ parameter pair stage,
        E parameter system.wordFamilies ∧ OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair stage ∧ E c stage)
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (defaultBlock : M)
    (characterFiniteSpec : ∀ a, E a characterFinite ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hartogsProduct : Realize E ![hartogsTarget, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![hartogsTarget, theta] (hartogsFor 0 1))
    (slicesOn : Realize E ![slices, characters] (functionOn 0 1))
    (sliceData : ∀ character slice, E character characters → EdgeSpec E slices character slice →
      ∃ fullGenerating, Realize E ![slice, theta, vectors] (injection 0 1 2) ∧
        (∀ v, E v fullGenerating ↔ ∃ i, E i theta ∧ EdgeSpec E slice i v) ∧
        Independent E w scalars vectors fullGenerating scalarZero zero alphabet eval ∧
        ∀ i op b, E i indices → EdgeSpec E family i op → E b fullGenerating →
          (E i character → EdgeSpec E op b b) ∧ (¬ E i character → EdgeSpec E op b zero)) :
    ∃ runs, Realize E ![runs, characters] (functionOn 0 1) ∧
      (∀ character graph, EdgeSpec E runs character graph ↔ E character characters ∧
        ∃ slice, EdgeSpec E slices character slice ∧ Run E proposalStep
          ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, slice, coefficientMap,
            finiteSets, priority, fallback, indices, transitions, defaultBlock] graph bound) ∧
      ∀ character graph i block, E character characters → EdgeSpec E runs character graph → E i bound → EdgeSpec E graph i block →
        Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
        (∀ b, E b block → E b basis ∧ ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible) ∧
        ∀ j old b, E j i → EdgeSpec E graph j old → E b old → ¬ E b block := by
  have sliceOn (character slice : M) (hc : E character characters) (edge : EdgeSpec E slices character slice) :
      Realize E ![slice, theta] (functionOn 0 1) := by
    obtain ⟨_, inj, _⟩ := sliceData character slice hc edge
    exact ((realize_mapsTo E ![slice, theta, vectors] 0 1 2).mp
      ((realize_injection E ![slice, theta, vectors] 0 1 2).mp inj).1).1
  have finiteMaps (g : M) (hg : E g finiteSpace) : Realize E ![g, basis, scalars] (mapsTo 0 1 2) :=
    ((finiteSpec g).mp hg).1
  obtain ⟨runs, runsOn, runsSpec⟩ := exists_uniformProposalRuns E model ordinalTheta slicesOn sliceOn
    coeffInj finiteMaps coeffSpec order defaultBlock ordinalBound
  refine ⟨runs, runsOn, runsSpec, ?_⟩
  intro character graph i block hc graphEdge hi blockEdge
  obtain ⟨_, slice, sliceEdge, graphRun⟩ := (runsSpec character graph).mp graphEdge
  obtain ⟨fullGenerating, originalInj, fullSpec, fullIndependent, eigenGenerators⟩ := sliceData character slice hc sliceEdge
  obtain ⟨canonical, canonicalRun, good⟩ := exists_characterHartogs_goodProposalRecursion E model omegaSpec field space setup basisSpec
    originalInj fullSpec fullIndependent ordinalTheta finiteIndexSpec sortedSpec sizesMap sizeSpec order sizeFirst familyLinear
    eigenGenerators finiteSpec coeffMap coeffSpec supportsOn supportsSpec pairCart transitionSpec system subsetsSpec characterOn
    characterSpec powersOn powersSpec stagesOn stagesSpec eligibleOn eligibleSpec coeffInj hc defaultBlock characterFiniteSpec
    hartogsProduct hartogs ordinalBound characterHartogs
  have same : graph = canonical := run_unique E model proposalStep
    ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, slice, coefficientMap,
      finiteSets, priority, fallback, indices, transitions, defaultBlock]
    (fun k h => existsUnique_proposalStep E model ordinalTheta (sliceOn character slice hc sliceEdge)
      coeffInj finiteMaps coeffSpec order defaultBlock k h) ordinalBound graphRun canonicalRun
  subst graph
  exact good i block hi blockEdge



end OAI.PartitionConsistency.InternalUniformCharacterHartogsProposals

end

/- InternalUniformCharacterEigenfamilies · Frederico Cançado, CC BY 4.0. -/
section

/-! Uniform coordinate-unit eigenfamilies on an internal product. -/

namespace OAI.PartitionConsistency.InternalUniformCharacterEigenfamilies

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalCharacterSlice InternalUniformCharacterSlices InternalWordOperations InternalWordFold
open InternalSetOperations InternalIndependentSubsets InternalLinearBasis InternalFields InternalPointwiseLaws
open InternalScalarActionLaws InternalCoordinateIndependence InternalCoordinateFamily InternalProjectionLinearity
open InternalFunctionVectorSpace InternalBasisNonzero InternalPointwiseOperations
open InternalCoordinateTags

variable {M : Type*} (E : M → M → Prop)

/-- The canonical slice graph has an independent image whose elements have
exactly the character's bit eigenvalues. -/
theorem exists_uniformCharacterEigenfamilies (model : Models E ZF)
    {w domain characters slots indices scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square vectorAdd
      vectorZero action product alphabet evalProduct eval units subsets family : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square vectorAdd vectorZero product action)
    (coordinateProduct : Realize E ![domain, characters, slots] (cartesian 0 1 2))
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors scalarAdd vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors scalarMul action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroGraph : Realize E ![vectorZero, domain] (functionOn 0 1))
    (zeroValues : ∀ x y, EdgeSpec E vectorZero x y ↔ E x domain ∧ y = scalarZero)
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit ↔ E coordinate domain ∧
      Realize E ![unit, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = scalarZero)))
    (subsetValues : ∀ index selected, EdgeSpec E subsets index selected ↔ E index indices ∧
      ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
        ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character)
    (familyValues : ∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
      ∃ selected, EdgeSpec E subsets index selected ∧
        Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
        MaskSpec E domain scalarZero selected vectors projection) :
    ∃ slices, Realize E ![slices, characters] (functionOn 0 1) ∧
      (∀ character slice, EdgeSpec E slices character slice ↔ E character characters ∧
        Realize E ![units, slots, character, slice] characterSliceValue) ∧
      ∀ character slice, E character characters → EdgeSpec E slices character slice →
        ∃ image, Realize E ![slice, slots, vectors] (injection 0 1 2) ∧
          (∀ unit, E unit image ↔ ∃ slot, E slot slots ∧ EdgeSpec E slice slot unit) ∧
          Independent E w scalars vectors image scalarZero vectorZero alphabet eval ∧
          ∀ i op b, E i indices → EdgeSpec E family i op → E b image →
            (E i character → EdgeSpec E op b b) ∧ (¬ E i character → EdgeSpec E op b vectorZero) := by
  obtain ⟨unitImage, _, imageSpec, _, _⟩ := exists_injectionImageInverse E model unitInj
  have unitIndependent : Independent E w scalars vectors unitImage scalarZero vectorZero alphabet eval := by
    refine ⟨?_, ?_⟩
    · intro unit h
      obtain ⟨coordinate, hc, edge⟩ := (imageSpec unit).mp h
      have maps := ((realize_injection E ![units, domain, vectors] 0 1 2).mp unitInj).1
      exact ((realize_mapsTo E ![units, domain, vectors] 0 1 2).mp maps).2 coordinate unit hc edge
    · intro code coefficients combination fold
      exact coordinate_units_independent E model omegaSpec field (fun f hf => (full f).mp hf) space.productCart space.actionMap addSpec actionSpec
        setup space.additiveGroup.1 zeroValues unitInj (fun coordinate unit edge => ((unitValues coordinate unit).mp edge).2.2)
        imageSpec combination fold
  obtain ⟨slices, slicesOn, slicesSpec⟩ := exists_uniformCharacterSlices E model coordinateProduct unitInj
  refine ⟨slices, slicesOn, slicesSpec, ?_⟩
  intro character slice characterIn sliceEdge
  obtain ⟨sliceOn, sliceSpec⟩ := (realize_characterSliceValue E units slots character slice).mp ((slicesSpec character slice).mp sliceEdge).2
  obtain ⟨otherSlice, image, otherInj, otherSpec, imageSpec'⟩ := exists_characterSlice E model coordinateProduct unitInj characterIn
  have otherOn := ((realize_mapsTo E ![otherSlice, slots, vectors] 0 1 2).mp
    ((realize_injection E ![otherSlice, slots, vectors] 0 1 2).mp otherInj).1).1
  have same : otherSlice = slice := functionGraph_ext E model otherOn sliceOn fun slot unit =>
    (otherSpec slot unit).trans (sliceSpec slot unit).symm
  subst otherSlice
  have independent := characterSlice_independent E unitIndependent imageSpec sliceSpec imageSpec' coordinateProduct characterIn
  refine ⟨image, otherInj, imageSpec', independent, ?_⟩
  intro i op b _ opEdge bImage
  obtain ⟨slot, _, unitEdge⟩ := (imageSpec' b).mp bImage
  obtain ⟨_, coordinate, pair, coordinateEdge⟩ := (sliceSpec slot b).mp unitEdge
  obtain ⟨result, oneResult, zeroResult, resultEdge, oneStep, zeroStep, _, oneEq, zeroEq⟩ :=
    coordinateFamily_eigenvector E model field space.productCart space.actionMap actionSpec space.additiveGroup.1
      zeroGraph zeroValues unitInj unitValues subsetValues familyValues opEdge pair coordinateEdge
  have bIn := independent.1 b bImage
  have oneResultEq := space.actionUnit b oneResult bIn oneStep
  have zeroResultEq := zeroScalar_action E model field space bIn zeroStep
  constructor
  · intro inCharacter
    have equal := (oneEq inCharacter).trans oneResultEq
    exact equal ▸ resultEdge
  · intro notInCharacter
    have equal := (zeroEq notInCharacter).trans zeroResultEq
    exact equal ▸ resultEdge



end OAI.PartitionConsistency.InternalUniformCharacterEigenfamilies

end

/- InternalUniformCharacterHartogsProductProposals · Frederico Cançado, CC BY 4.0. -/
section

/-! Uniform character-Hartogs-stage proposals derived from product coordinate units. -/

namespace OAI.PartitionConsistency.InternalUniformCharacterHartogsProductProposals

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionSpaces InternalBasisCoordinates InternalWellOrderCodes InternalOrdinalRecursion
open InternalFunctionVectorSpace InternalLinearBasis InternalIndependentSubsets InternalProjectionLinearity
open InternalSortedFiniteSubsets InternalPointReachabilitySystem InternalCompressedCharacters InternalPowerSets
open InternalHartogs InternalPointwiseLaws InternalScalarActionLaws
open InternalUniformCharacterSlices InternalUniformCharacterEigenfamilies InternalUniformCharacterHartogsProposals InternalProposalRecursion InternalCardinalMinima

variable {M : Type*} (E : M → M → Prop)

theorem exists_productUniformCharacterHartogsProposals (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta domain units coordinateSubsets indices family
      finiteSpace coefficientMap supports pairSpace transitions characters subsets characterGraph powers stages eligibles
      carrierOrder finiteSets sorted sizes priority fallback characterFinite hartogsTarget bound : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (ordinalBound : Realize E ![bound] (ordinal 0))
    (characterHartogs : Realize E ![characters, bound] (hartogsFor 0 1))
    (finiteIndexSpec : ∀ s, E s finiteSets ↔ (∀ i, E i s → E i theta) ∧ Realize E ![s] finiteFormula)
    (sortedSpec : ∀ s code, EdgeSpec E sorted s code ↔ E s finiteSets ∧ SortedCode E w carrierOrder s code)
    (sizesMap : Realize E ![sizes, finiteSets, w] (mapsTo 0 1 2))
    (sizeSpec : ∀ s n, EdgeSpec E sizes s n ↔ E s finiteSets ∧ ∃ code graph,
      EdgeSpec E sorted s code ∧ OrderedPairSpec E code n graph)
    (order : WellOrderCode E finiteSets priority)
    (sizeFirst : ∀ s t m n, E s finiteSets → E t finiteSets → EdgeSpec E sizes s m →
      EdgeSpec E sizes t n → E m n → EdgeSpec E priority s t)
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ s, Realize E ![s] finiteFormula ∧ SupportSpec E basis scalarZero g s)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (supportsOn : Realize E ![supports, vectors] (functionOn 0 1))
    (supportsSpec : ∀ vector s, EdgeSpec E supports vector s ↔ E vector vectors ∧ ∃ graph,
      EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph s)
    (pairCart : Realize E ![pairSpace, indices, basis] (cartesian 0 1 2))
    (transitionSpec : ∀ pair s, EdgeSpec E transitions pair s ↔ E pair pairSpace ∧ ∃ i b op vector,
      OrderedPairSpec E pair i b ∧ EdgeSpec E family i op ∧ EdgeSpec E op b vector ∧ EdgeSpec E supports vector s)
    (system : PointReachabilitySystem E w indices basis transitions)
    (subsetsSpec : ∀ d, E d subsets ↔ (∀ b, E b d → E b basis) ∧ Realize E ![d] finiteFormula)
    (characterOn : Realize E ![characterGraph, subsets] (functionOn 0 1))
    (characterSpec : ∀ d result, EdgeSpec E characterGraph d result ↔ E d subsets ∧ ∀ c,
      E c result ↔ E c characters ∧ CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d c)
    (powersOn : Realize E ![powers, system.pointInputs] (functionOn 0 1))
    (powersSpec : ∀ pair p, EdgeSpec E powers pair p ↔ E pair system.pointInputs ∧ ∃ reached,
      EdgeSpec E system.pointReach pair reached ∧ PowerSetSpec E reached p)
    (stagesOn : Realize E ![stages, system.pointInputs] (functionOn 0 1))
    (stagesSpec : ∀ pair stage, EdgeSpec E stages pair stage ↔ E pair system.pointInputs ∧ ∃ p,
      EdgeSpec E powers pair p ∧ ∀ c, E c stage ↔
        ∃ d values, E d p ∧ EdgeSpec E characterGraph d values ∧ E c values)
    (eligibleOn : Realize E ![eligibles, basis] (functionOn 0 1))
    (eligibleSpec : ∀ point eligible, EdgeSpec E eligibles point eligible ↔ E point basis ∧ ∀ c,
      E c eligible ↔ E c characters ∧ ∃ parameter pair stage,
        E parameter system.wordFamilies ∧ OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair stage ∧ E c stage)
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (defaultBlock : M)
    (characterFiniteSpec : ∀ a, E a characterFinite ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hartogsProduct : Realize E ![hartogsTarget, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![hartogsTarget, theta] (hartogsFor 0 1))
    (coordinateProduct : Realize E ![domain, characters, theta] (cartesian 0 1 2))
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors scalarAdd add)
    (actionSpec : ActionSpec E domain scalars vectors scalarMul action)
    (zeroGraph : Realize E ![zero, domain] (functionOn 0 1))
    (zeroValues : ∀ x y, EdgeSpec E zero x y ↔ E x domain ∧ y = scalarZero)
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit ↔ E coordinate domain ∧
      Realize E ![unit, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = scalarZero)))
    (coordinateSubsetValues : ∀ index selected, EdgeSpec E coordinateSubsets index selected ↔ E index indices ∧
      ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
        ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character)
    (familyValues : ∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
      ∃ selected, EdgeSpec E coordinateSubsets index selected ∧
        Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
        MaskSpec E domain scalarZero selected vectors projection) :
    ∃ slices runs, Realize E ![slices, characters] (functionOn 0 1) ∧
      Realize E ![runs, characters] (functionOn 0 1) ∧
      (∀ character slice, EdgeSpec E slices character slice ↔ E character characters ∧
        Realize E ![units, theta, character, slice] characterSliceValue) ∧
      (∀ character graph, EdgeSpec E runs character graph ↔ E character characters ∧
        ∃ slice, EdgeSpec E slices character slice ∧ Run E proposalStep
          ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, slice, coefficientMap,
            finiteSets, priority, fallback, indices, transitions, defaultBlock] graph bound) ∧
      ∀ character graph i block, E character characters → EdgeSpec E runs character graph → E i bound → EdgeSpec E graph i block →
        Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
        (∀ b, E b block → E b basis ∧ ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible) ∧
        ∀ j old b, E j i → EdgeSpec E graph j old → E b old → ¬ E b block := by
  obtain ⟨slices, slicesOn, sliceSpec, sliceData⟩ := exists_uniformCharacterEigenfamilies E model omegaSpec field space
    coordinateProduct full addSpec actionSpec setup zeroGraph zeroValues unitInj unitValues coordinateSubsetValues familyValues
  obtain ⟨runs, runsOn, runsSpec, good⟩ := exists_uniformCharacterHartogsGoodProposalRuns E model omegaSpec field space setup basisSpec
    ordinalTheta ordinalBound characterHartogs finiteIndexSpec sortedSpec sizesMap sizeSpec order sizeFirst familyLinear finiteSpec coeffMap coeffSpec supportsOn
    supportsSpec pairCart transitionSpec system subsetsSpec characterOn characterSpec powersOn powersSpec stagesOn stagesSpec
    eligibleOn eligibleSpec coeffInj defaultBlock characterFiniteSpec hartogsProduct hartogs slicesOn sliceData
  exact ⟨slices, runs, slicesOn, runsOn, sliceSpec, runsSpec, good⟩



end OAI.PartitionConsistency.InternalUniformCharacterHartogsProductProposals

end

/- InternalFiniteWordFamilyOrder · Frederico Cançado, CC BY 4.0. -/
section

/-! Reduce the finite-word-family order to finite-word well-orderability. -/

namespace OAI.PartitionConsistency.InternalFiniteWordFamilyOrder

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalWordCodes InternalWellOrderCodes InternalSortedFiniteSubsets
open InternalWellOrderFromEmbedding InternalEmbeddingOrdinals InternalPointReachabilitySystem

variable {M : Type*} (E : M → M → Prop)

/-- The finite-word well-orderability principle, restricted to this internal
omega, supplies a well-order of the finite word families in a reachability system. -/
theorem exists_wordFamilyOrder_of_finiteWords (model : Models E ZF)
    {w labels points transitions : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (labelsWO : Realize E ![labels] (wellorderable 0))
    (finiteWordsWO : ∀ alphabet words, Realize E ![alphabet] (wellorderable 0) →
      Realize E ![words, w, alphabet] (wordCodesSet 0 1 2) → Realize E ![words] (wellorderable 0))
    (system : PointReachabilitySystem E w labels points transitions) :
    ∃ order, WellOrderCode E system.wordFamilies order := by
  have wordWO := finiteWordsWO labels system.words labelsWO system.wordsSpec
  obtain ⟨wordOrder, wordOrderSpec⟩ := exists_wellOrder_of_wellorderable E model wordWO
  obtain ⟨wordWords, wordWordsMeaning⟩ := exists_wordCodes E model w system.words
  have wordWordsSpec : Realize E ![wordWords, w, system.words] (wordCodesSet 0 1 2) :=
    (realize_wordCodesSet E ![wordWords, w, system.words] 0 1 2).mpr wordWordsMeaning
  have wordWordsWO := finiteWordsWO system.words wordWords wordWO wordWordsSpec
  have familyWO := finiteSubsets_wellorderable_of_words E model omegaSpec wordOrderSpec system.wordFamilySpec
    wordWordsSpec wordWordsWO
  exact exists_wellOrder_of_wellorderable E model familyWO



end OAI.PartitionConsistency.InternalFiniteWordFamilyOrder

end

/- InternalConstructedCharacterHartogsProposals · Frederico Cançado, CC BY 4.0. -/
section

/-! Construct the auxiliary graphs for the uniform character-Hartogs proposal system. -/

namespace OAI.PartitionConsistency.InternalConstructedCharacterHartogsProposals

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionSpaces InternalBasisCoordinates InternalWellOrderCodes InternalOrdinalRecursion
open InternalFunctionVectorSpace InternalLinearBasis InternalProjectionLinearity InternalSortedFiniteSubsets
open InternalPointwiseLaws InternalScalarActionLaws InternalHartogs InternalPointReachabilitySystem
open InternalUniformCharacterHartogsProductProposals InternalUniformCharacterSlices InternalProposalRecursion
open InternalFiniteCoefficientRealization InternalBasisReachability InternalUniformStagePriorityComplete
open InternalFiniteWordFamilyOrder InternalFiniteWordsWellorderable InternalEmbeddingOrdinals InternalCardinalMinima
open InternalFiniteSubsetSizeOrder InternalLeastDependentSubset InternalPowerSets InternalWordOperations
open InternalOwnerHartogs InternalCoordinateFamily InternalFixedFieldBasis InternalFiniteOrdinalTypes
open InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

/-- From a product with basis and coordinate-unit tables, ZF constructs the
auxiliary graphs and uniformly gives each character a character-Hartogs-length list of eligible,
finite nonempty, pairwise disjoint blocks. -/
theorem exists_constructedUniformCharacterHartogsProposals (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta domain units coordinateSubsets indices family characters
      characterFinite hartogsTarget bound : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (ordinalBound : Realize E ![bound] (ordinal 0))
    (characterHartogs : Realize E ![characters, bound] (hartogsFor 0 1))
    (ordinalIndices : Realize E ![indices] (ordinal 0))
    (charactersSub : ∀ c, E c characters → ∀ i, E i c → E i indices)
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (characterFiniteSpec : ∀ a, E a characterFinite ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hartogsProduct : Realize E ![hartogsTarget, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![hartogsTarget, theta] (hartogsFor 0 1))
    (coordinateProduct : Realize E ![domain, characters, theta] (cartesian 0 1 2))
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors scalarAdd add)
    (actionSpec : ActionSpec E domain scalars vectors scalarMul action)
    (zeroGraph : Realize E ![zero, domain] (functionOn 0 1))
    (zeroValues : ∀ x y, EdgeSpec E zero x y ↔ E x domain ∧ y = scalarZero)
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit ↔ E coordinate domain ∧
      Realize E ![unit, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = scalarZero)))
    (coordinateSubsetValues : ∀ index selected, EdgeSpec E coordinateSubsets index selected ↔ E index indices ∧
      ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
        ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character)
    (familyValues : ∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
      ∃ selected, EdgeSpec E coordinateSubsets index selected ∧
        Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
        MaskSpec E domain scalarZero selected vectors projection) (defaultBlock : M) :
    ∃ eligibles priorities runs,
      Realize E ![eligibles, basis] (functionOn 0 1) ∧
      Realize E ![priorities, basis] (functionOn 0 1) ∧
      Realize E ![runs, characters] (functionOn 0 1) ∧
      (∀ point eligible priority, EdgeSpec E eligibles point eligible → EdgeSpec E priorities point priority →
        WellOrderCode E eligible priority) ∧
      ∀ character graph, E character characters → EdgeSpec E runs character graph →
        Realize E ![graph, bound] (functionOn 0 1) ∧
        ∀ i block, E i bound → EdgeSpec E graph i block →
          Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
          (∀ b, E b block → E b basis ∧ ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible) ∧
          ∀ j old b, E j i → EdgeSpec E graph j old → E b old → ¬ E b block := by
  have operatorMap (i op : M) (edge : EdgeSpec E family i op) : Realize E ![op, vectors, vectors] (mapsTo 0 1 2) :=
    ((familyValues i op).mp edge).2.choose_spec.2.1
  obtain ⟨coefficientMap, supports, pairSpace, transitions, coeffOn, supportsOn, coeffSpec, supportsSpec,
    pairCart, transitionsOn, transitionSpec, transitionFinite, ⟨system⟩⟩ :=
    exists_basisReachability E model omegaSpec field space setup basisSpec familyOn operatorMap
  obtain ⟨finiteSpace, canonical, finiteSpec, coeffInj, _, canonicalSpec⟩ :=
    exists_basisCoefficientBijection E model omegaSpec field space setup basisSpec
  have canonicalOn := ((realize_mapsTo E ![canonical, vectors, finiteSpace] 0 1 2).mp
    ((realize_injection E ![canonical, vectors, finiteSpace] 0 1 2).mp coeffInj).1).1
  have sameCoeff : canonical = coefficientMap := functionGraph_ext E model canonicalOn coeffOn fun v g =>
    (canonicalSpec v g).trans (coeffSpec v g).symm
  subst canonical
  have coeffMap := ((realize_injection E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffInj).1
  have indicesWO : Realize E ![indices] (wellorderable 0) :=
    (realize_wellorderable E ![indices] 0).mpr ⟨indices, ordinalIndices, injects_refl E model indices⟩
  obtain ⟨wordOrder, wordOrderSpec⟩ := exists_wordFamilyOrder_of_finiteWords E model omegaSpec indicesWO
    (fun _ _ alphabetWO wordsSpec => finiteWords_wellorderable E model omegaSpec alphabetWO wordsSpec) system
  obtain ⟨subsets, characterGraph, powers, stages, eligibles, priorities, subsetsSpec, characterOn, characterSpec,
    powersOn, powersSpec, stagesOn, stagesSpec, stagesFinite, eligibleOn, prioritiesOn, eligibleSpec, prioritySpec⟩ :=
    exists_uniformCompressedCharacterPriority E model omegaSpec field space setup basisSpec coeffOn coeffSpec familyOn
      familyLinear ordinalIndices charactersSub system wordOrderSpec
  obtain ⟨carrierOrder, carrierOrderSpec, _⟩ := exists_ordinalMembershipWellOrder E model ordinalTheta
  obtain ⟨finiteSets, words, sorted, lengths, sizes, priority, finiteIndexSpec, _, sortedInj, sortedSpec,
    _, lengthSpec, sizesMap, sizesSpec, order, sizeFirst⟩ :=
    exists_sizeFirstFiniteSubsetOrder E model omegaSpec carrierOrderSpec
  have sortedMap := ((realize_injection E ![sorted, finiteSets, words] 0 1 2).mp sortedInj).1
  have sizeMeaning (s n : M) : EdgeSpec E sizes s n ↔ E s finiteSets ∧ ∃ code graph,
      EdgeSpec E sorted s code ∧ OrderedPairSpec E code n graph := by
    rw [sizesSpec s n]
    constructor
    · rintro ⟨hs, code, sortedEdge, lengthEdge⟩
      obtain ⟨_, graph, pair⟩ := (lengthSpec code n).mp lengthEdge
      exact ⟨hs, code, graph, sortedEdge, pair⟩
    · rintro ⟨hs, code, graph, sortedEdge, pair⟩
      have codeIn := ((realize_mapsTo E ![sorted, finiteSets, words] 0 1 2).mp sortedMap).2 s code hs sortedEdge
      exact ⟨hs, code, sortedEdge, (lengthSpec code n).mpr ⟨codeIn, graph, pair⟩⟩
  obtain ⟨slices, runs, slicesOn, runsOn, sliceSpec, runsSpec, good⟩ :=
    exists_productUniformCharacterHartogsProposals E model (fallback := defaultBlock) omegaSpec field space setup basisSpec ordinalTheta ordinalBound characterHartogs finiteIndexSpec sortedSpec
      sizesMap sizeMeaning order sizeFirst familyLinear finiteSpec coeffMap coeffSpec supportsOn supportsSpec pairCart transitionSpec
      system subsetsSpec characterOn characterSpec powersOn powersSpec stagesOn stagesSpec eligibleOn eligibleSpec coeffInj defaultBlock
      characterFiniteSpec hartogsProduct hartogs coordinateProduct full addSpec actionSpec zeroGraph zeroValues unitInj unitValues
      coordinateSubsetValues familyValues
  refine ⟨eligibles, priorities, runs, eligibleOn, prioritiesOn, runsOn, prioritySpec, ?_⟩
  intro character graph hc edge
  obtain ⟨_, slice, sliceEdge, graphRun⟩ := (runsSpec character graph).mp edge
  exact ⟨graphRun.1, fun i block hi blockEdge => good character graph i block hc edge hi blockEdge⟩

/-- Under the encoded basis principle, construct the product and all
auxiliary graphs needed for the uniform character-Hartogs proposal family. -/
theorem bases_construct_uniformCharacterHartogsProposals (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one indices characters : M}
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (ordinalIndices : Realize E ![indices] (ordinal 0))
    (charactersSub : ∀ c, E c characters → ∀ i, E i c → E i indices) :
    ∃ w theta characterFinite hartogsTarget bound basis eligibles priorities runs,
      (∀ a, E a characterFinite ↔ (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula) ∧
      Realize E ![w] (omega 0) ∧
      Realize E ![hartogsTarget, characterFinite, w] (cartesian 0 1 2) ∧
      Realize E ![hartogsTarget, theta] (hartogsFor 0 1) ∧
      Realize E ![characters, bound] (hartogsFor 0 1) ∧
      Realize E ![eligibles, basis] (functionOn 0 1) ∧
      Realize E ![priorities, basis] (functionOn 0 1) ∧
      Realize E ![runs, characters] (functionOn 0 1) ∧
      (∀ point eligible priority, EdgeSpec E eligibles point eligible → EdgeSpec E priorities point priority →
        WellOrderCode E eligible priority) ∧
      ∀ character graph, E character characters → EdgeSpec E runs character graph →
        Realize E ![graph, bound] (functionOn 0 1) ∧
        ∀ i block, E i bound → EdgeSpec E graph i block →
          Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
          (∀ b, E b block → E b basis ∧ ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible) ∧
          ∀ j old b, E j i → EdgeSpec E graph j old → E b old → ¬ E b block := by
  obtain ⟨characterFinite, w, hartogsTarget, theta, characterFiniteSpec, omegaSpec, hartogsProduct, hartogs⟩ :=
    exists_finiteSubsetHartogsSetup E model characters
  have ordinalTheta := ((realize_hartogsFor E ![hartogsTarget, theta] 0 1).mp hartogs).1
  obtain ⟨bound, boundSpec, _⟩ := existsUnique_hartogs E model characters
  have characterHartogs := (realize_hartogsFor E ![characters, bound] 0 1).mpr boundSpec
  have ordinalBound := boundSpec.1
  obtain ⟨domain, coordinateProduct⟩ := exists_cartesian E model characters theta
  obtain ⟨vectors, square, add, zero, product, action, alphabet, evalProduct, eval, otherW, basis,
    coordinateSubsets, family, zeroVector, units, space, full, addSpec, actionSpec, otherOmega, setup,
    basisSpec, familyOn, coordinateSubsetValues, familyValues, familyLinear, zeroIn, sameZero, zeroValues, unitInj, unitValues⟩ :=
      exists_characterProductWithUnits E model (domain := domain) (indices := indices) field bases
  have sameW := omega_unique E model otherOmega omegaSpec
  subst otherW
  subst zeroVector
  have zeroGraph := ((realize_mapsTo E ![zero, domain, scalars] 0 1 2).mp ((full zero).mp zeroIn)).1
  obtain ⟨eligibles, priorities, runs, eligibleOn, prioritiesOn, runsOn, prioritySpec, good⟩ :=
    exists_constructedUniformCharacterHartogsProposals E model omegaSpec field space setup basisSpec ordinalTheta ordinalBound characterHartogs ordinalIndices charactersSub
      familyOn (fun i op _ edge => familyLinear i op edge) characterFiniteSpec hartogsProduct hartogs coordinateProduct full
      addSpec actionSpec zeroGraph zeroValues unitInj unitValues coordinateSubsetValues familyValues scalarZero
  exact ⟨w, theta, characterFinite, hartogsTarget, bound, basis, eligibles, priorities, runs, characterFiniteSpec, omegaSpec,
    hartogsProduct, hartogs, characterHartogs, eligibleOn, prioritiesOn, runsOn, prioritySpec, good⟩




end OAI.PartitionConsistency.InternalConstructedCharacterHartogsProposals

end

/- InternalConstructedProductData · Frederico Cançado, CC BY 4.0. -/
section

/-! Retain the product-space basis alongside the uniform proposal construction. -/

namespace OAI.PartitionConsistency.InternalConstructedProductData

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionSpaces InternalBasisCoordinates InternalWellOrderCodes InternalOrdinalRecursion
open InternalFunctionVectorSpace InternalLinearBasis InternalProjectionLinearity InternalSortedFiniteSubsets
open InternalPointwiseLaws InternalScalarActionLaws InternalHartogs InternalPointReachabilitySystem
open InternalConstructedCharacterHartogsProposals InternalEmbeddingOrdinals InternalCardinalMinima
open InternalOwnerHartogs InternalCoordinateFamily InternalFixedFieldBasis InternalFiniteOrdinalTypes
open InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

theorem bases_construct_uniformCharacterHartogs_withProductData (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one indices characters : M}
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (ordinalIndices : Realize E ![indices] (ordinal 0))
    (charactersSub : ∀ c, E c characters → ∀ i, E i c → E i indices) :
    ∃ w theta characterFinite hartogsTarget bound basis eligibles priorities runs
      domain vectors square add zero product action alphabet evalProduct eval,
      (∀ a, E a characterFinite ↔ (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula) ∧
      Realize E ![w] (omega 0) ∧
      Realize E ![hartogsTarget, characterFinite, w] (cartesian 0 1 2) ∧
      Realize E ![hartogsTarget, theta] (hartogsFor 0 1) ∧
      Realize E ![characters, bound] (hartogsFor 0 1) ∧
      Realize E ![domain, characters, theta] (cartesian 0 1 2) ∧
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action ∧
      CombinationSetup E scalars vectors add action alphabet evalProduct eval ∧
      BasisSpec E w scalars vectors basis scalarZero zero alphabet eval ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
      PointwiseSpec E domain scalars vectors scalarAdd add ∧
      ActionSpec E domain scalars vectors scalarMul action ∧
      Realize E ![eligibles, basis] (functionOn 0 1) ∧
      Realize E ![priorities, basis] (functionOn 0 1) ∧
      Realize E ![runs, characters] (functionOn 0 1) ∧
      (∀ point eligible priority, EdgeSpec E eligibles point eligible → EdgeSpec E priorities point priority →
        WellOrderCode E eligible priority) ∧
      ∀ character graph, E character characters → EdgeSpec E runs character graph →
        Realize E ![graph, bound] (functionOn 0 1) ∧
        ∀ i block, E i bound → EdgeSpec E graph i block →
          Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
          (∀ b, E b block → E b basis ∧ ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible) ∧
          ∀ j old b, E j i → EdgeSpec E graph j old → E b old → ¬ E b block := by
  obtain ⟨characterFinite, w, hartogsTarget, theta, characterFiniteSpec, omegaSpec, hartogsProduct, hartogs⟩ :=
    exists_finiteSubsetHartogsSetup E model characters
  have ordinalTheta := ((realize_hartogsFor E ![hartogsTarget, theta] 0 1).mp hartogs).1
  obtain ⟨bound, boundSpec, _⟩ := existsUnique_hartogs E model characters
  have characterHartogs := (realize_hartogsFor E ![characters, bound] 0 1).mpr boundSpec
  have ordinalBound := boundSpec.1
  obtain ⟨domain, coordinateProduct⟩ := exists_cartesian E model characters theta
  obtain ⟨vectors, square, add, zero, product, action, alphabet, evalProduct, eval, otherW, basis,
    coordinateSubsets, family, zeroVector, units, space, full, addSpec, actionSpec, otherOmega, setup,
    basisSpec, familyOn, coordinateSubsetValues, familyValues, familyLinear, zeroIn, sameZero, zeroValues, unitInj, unitValues⟩ :=
      exists_characterProductWithUnits E model (domain := domain) (indices := indices) field bases
  have sameW := omega_unique E model otherOmega omegaSpec
  subst otherW
  subst zeroVector
  have zeroGraph := ((realize_mapsTo E ![zero, domain, scalars] 0 1 2).mp ((full zero).mp zeroIn)).1
  obtain ⟨eligibles, priorities, runs, eligibleOn, prioritiesOn, runsOn, prioritySpec, good⟩ :=
    exists_constructedUniformCharacterHartogsProposals E model omegaSpec field space setup basisSpec ordinalTheta ordinalBound characterHartogs ordinalIndices charactersSub
      familyOn (fun i op _ edge => familyLinear i op edge) characterFiniteSpec hartogsProduct hartogs coordinateProduct full
      addSpec actionSpec zeroGraph zeroValues unitInj unitValues coordinateSubsetValues familyValues scalarZero
  exact ⟨w, theta, characterFinite, hartogsTarget, bound, basis, eligibles, priorities, runs,
    domain, vectors, square, add, zero, product, action, alphabet, evalProduct, eval, characterFiniteSpec, omegaSpec,
    hartogsProduct, hartogs, characterHartogs, coordinateProduct, space, setup, basisSpec, full, addSpec, actionSpec,
    eligibleOn, prioritiesOn, runsOn, prioritySpec, good⟩




end OAI.PartitionConsistency.InternalConstructedProductData

end

/- InternalWinningOffers · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Winning offers

This constructs, inside a model of ZF, the family of elements won by each
proposal at a rejection fixed point. A winning offer contains the element and
has no strictly better competing offer. Existence and uniqueness of owners
require the separate well-order and proposal hypotheses.
-/

namespace OAI.PartitionConsistency.InternalWinningOffers

open Formula SetLanguage InternalGraphs InternalAntichains InternalSetOperations
open InternalOrdinalChoice InternalRejectionFixedPoint

variable {M : Type*} (E : M → M → Prop)

def winning {n : ℕ} (earlier block : Formula (n + 2)) (better : Formula (n + 3)) :
    Formula (n + 4) :=
  let x : Fin (n + 5) := (Fin.last (n + 2)).castSucc.castSucc
  let c : Fin (n + 5) := (Fin.last (n + 3)).castSucc
  let y : Fin (n + 5) := Fin.last (n + 4)
  (rename (fun j : Fin (n + 3) => j.castSucc) (offer earlier)).conj
    ((relation block (fun j => j.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (n + 2)).castSucc (Fin.last (n + 3))).conj
      (.all ((rename (Fin.lastCases y (fun j : Fin (n + 2) => j.castSucc.castSucc.castSucc))
          (offer earlier)).imp
        (relation3 better (fun j => j.castSucc.castSucc.castSucc.castSucc.castSucc) x c y).neg)))

theorem realize_winning {n : ℕ} (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r x c : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c)
      (winning earlier block better) ↔
    (E x s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v x) z) earlier → E z r) ∧
      Realize E (Fin.snoc (Fin.snoc v x) c) block ∧
      ∀ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) →
        ¬ Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better := by
  have env4 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c ∘
      (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc) = v := by
    funext j; simp
  have env5 (y : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c) y ∘
      (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc.castSucc) = v := by
    funext j; simp
  have offerEnv (y : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c) y ∘
        Fin.lastCases (Fin.last (n + 4)) (fun j : Fin (n + 2) => j.castSucc.castSucc.castSucc) =
      Fin.snoc (Fin.snoc (Fin.snoc v s) r) y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  have ownEnv : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c ∘
      (fun j : Fin (n + 3) => j.castSucc) = Fin.snoc (Fin.snoc (Fin.snoc v s) r) x := by
    funext j; simp
  simp only [winning, Realize, realize_relation, realize_relation3, realize_rename,
    Fin.snoc_castSucc, Fin.snoc_last, env4, env5, offerEnv, ownEnv, realize_offer]

/-- Internal Replacement assembles the won subsets of a supplied carrier for
all proposals. The fixed-point and priority hypotheses are not needed to
construct this graph. -/
theorem exists_winningBlockGraph {n : ℕ} (model : Models E ZF)
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r carrier : M) :
    ∃ f, Realize E ![f, s] (functionOn 0 1) ∧
      ∀ x set, EdgeSpec E f x set ↔ E x s ∧ ∀ c, E c set ↔ E c carrier ∧
        (E x s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v x) z) earlier → E z r) ∧
        Realize E (Fin.snoc (Fin.snoc v x) c) block ∧
        ∀ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) →
          ¬ Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better := by
  let params : Fin (n + 2) → M := Fin.snoc (Fin.snoc v s) r
  let p := winning earlier block better
  let spec := boundedCandidates p
  have meaning (x set : M) :
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc params carrier) x) set) spec ↔
        ∀ c, E c set ↔ E c carrier ∧ Realize E (Fin.snoc (Fin.snoc params x) c) p :=
    realize_boundedCandidates E p params carrier x set
  have total (x : M) (_ : E x s) :
      ∃! set, Realize E (Fin.snoc (Fin.snoc (Fin.snoc params carrier) x) set) spec := by
    obtain ⟨set, hs⟩ := (realize_separation E p).mp
      (model _ (IsZFAxiom.separation p)) (Fin.snoc params x) carrier
    have hset := (meaning x set).mpr hs
    exact ⟨set, hset, fun other ho => model_extensionality E model fun c =>
      ((meaning x other).mp ho c).trans (hs c).symm⟩
  obtain ⟨f, graph, edges⟩ := exists_functionGraph E model spec (Fin.snoc params carrier) s total
  refine ⟨f, graph, ?_⟩
  intro x set
  have edgeMeaning : EdgeSpec E f x set ↔
      E x s ∧ Realize E (Fin.snoc (Fin.snoc (Fin.snoc params carrier) x) set) spec := by
    simpa using (realize_edge E ![f, x, set] 0 1 2).symm.trans (edges x set)
  rw [edgeMeaning]
  apply and_congr_right
  intro _
  rw [meaning]
  exact forall_congr' fun c => iff_congr Iff.rfl
    (and_congr_right fun _ => realize_winning E earlier block better v s r x c)

/-- An offered proposal outside a rejection fixed point has an element in its
block for which there is no better offer. This is the local nonemptiness step;
it does not assert that every character has such a proposal. -/
theorem exists_winner_of_offered_not_rejected {n : ℕ}
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r x : M)
    (fixed : ∀ x, E x r ↔ E x s ∧
      ∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block →
        ∃ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) ∧
          Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better)
    (offered : E x s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v x) z) earlier → E z r)
    (notRejected : ¬ E x r) :
    ∃ c, Realize E (Fin.snoc (Fin.snoc v x) c) block ∧
      ∀ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) →
        ¬ Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better := by
  classical
  by_contra noWinner
  apply notRejected
  apply (fixed x).mpr
  refine ⟨offered.1, ?_⟩
  intro c hc
  by_contra noBetter
  apply noWinner
  refine ⟨c, hc, ?_⟩
  intro y hy betterY
  exact noBetter ⟨y, hy, betterY⟩

/-- For each proposal, the graph value stays within its proposed block. -/
theorem winningBlock_subset {n : ℕ}
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r carrier f x set : M)
    (edges : ∀ x set, EdgeSpec E f x set ↔ E x s ∧ ∀ c, E c set ↔ E c carrier ∧
      (E x s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v x) z) earlier → E z r) ∧
      Realize E (Fin.snoc (Fin.snoc v x) c) block ∧
      ∀ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) →
        ¬ Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better)
    (edge : EdgeSpec E f x set) :
    ∀ c, E c set → Realize E (Fin.snoc (Fin.snoc v x) c) block := by
  intro c hc
  exact (((edges x set).mp edge).2 c).mp hc |>.2.2.1

/-- If competing offered proposals belonging to different characters are
comparable by priority, two winning proposals for one element belong to the
same character. The relation `sameCharacter` is supplied by the application. -/
theorem winners_same_character {n : ℕ}
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r x y c : M) (sameCharacter : M → M → Prop)
    (compares : ¬ sameCharacter x y →
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better ∨
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc v y) c) x) better)
    (winX : Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c)
      (winning earlier block better))
    (winY : Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) y) c)
      (winning earlier block better)) : sameCharacter x y := by
  classical
  obtain ⟨offX, _, bestX⟩ := (realize_winning E earlier block better v s r x c).mp winX
  obtain ⟨offY, _, bestY⟩ := (realize_winning E earlier block better v s r y c).mp winY
  by_contra different
  rcases compares different with prior | prior
  · exact bestX y offY prior
  · exact bestY x offX prior

/-- Once a character has a least unrejected proposal, every element won by
any proposal of that character lies in its terminal block. The hypotheses
express the leastness and total order of that character's proposals; they are
not yet derived here from the ordinal-indexed construction. -/
theorem winning_of_character_in_terminal_block {n : ℕ}
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r terminal : M) (sameCharacter : M → M → Prop)
    (fixed : ∀ x, E x r ↔ E x s ∧
      ∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block →
        ∃ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) ∧
          Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better)
    (terminalNotRejected : ¬ E terminal r)
    (earlierRejected : ∀ y, sameCharacter y terminal →
      Realize E (Fin.snoc (Fin.snoc v terminal) y) earlier → E y r)
    (compares : ∀ y, sameCharacter y terminal →
      Realize E (Fin.snoc (Fin.snoc v terminal) y) earlier ∨ y = terminal ∨
      Realize E (Fin.snoc (Fin.snoc v y) terminal) earlier)
    (y c : M) (same : sameCharacter y terminal)
    (win : Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) y) c)
      (winning earlier block better)) :
    Realize E (Fin.snoc (Fin.snoc v terminal) c) block := by
  obtain ⟨offered, member, best⟩ := (realize_winning E earlier block better v s r y c).mp win
  rcases compares y same with before | equal | after
  · have rejected := earlierRejected y same before
    obtain ⟨other, otherOffered, betterOther⟩ := ((fixed y).mp rejected).2 c member
    exact (best other otherOffered betterOther).elim
  · exact equal ▸ member
  · exact (terminalNotRejected (offered.2 terminal after)).elim

/-- A character whose proposals are all rejected has no winning offer. -/
theorem no_winner_of_all_rejected {n : ℕ}
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r : M)
    (fixed : ∀ x, E x r ↔ E x s ∧
      ∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block →
        ∃ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) ∧
          Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better)
    (x c : M) (rejected : E x r) :
    ¬ Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c)
      (winning earlier block better) := by
  intro win
  obtain ⟨_, member, best⟩ := (realize_winning E earlier block better v s r x c).mp win
  obtain ⟨other, offered, prior⟩ := ((fixed x).mp rejected).2 c member
  exact best other offered prior

end OAI.PartitionConsistency.InternalWinningOffers

end

/- InternalTerminalProposal · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Least unrejected ordinal-indexed proposal

Given a graph of proposals indexed by an internal ordinal, Separation and the
internal ordinal order locate the first unrejected proposal whenever one exists.
This supplies the leastness hypothesis of the terminal-block argument. It does
not prove that an unrejected proposal exists for every character.
-/

namespace OAI.PartitionConsistency.InternalTerminalProposal

open Formula SetLanguage InternalGraphs InternalAntichains InternalOrdinalOrder InternalOrdinalBounds
open InternalWinningOffers

variable {M : Type*} (E : M → M → Prop)

def unrejectedIndex : Formula 4 :=
  (Formula.mem 3 2).conj (.ex ((edge 0 3 4).conj (Formula.mem 4 1).neg))

private theorem realize_unrejectedIndex (f r theta i : M) :
    Realize E (Fin.snoc ![f, r, theta] i) unrejectedIndex ↔
      E i theta ∧ ∃ x, EdgeSpec E f i x ∧ ¬ E x r := by
  simp [unrejectedIndex, Realize, realize_edge]

/-- The first index with an unrejected proposal exists inside any model of ZF,
and every earlier proposal is rejected. -/
theorem exists_first_unrejected (model : Models E ZF) {f r theta : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (existsUnrejected : ∃ i x, E i theta ∧ EdgeSpec E f i x ∧ ¬ E x r) :
    ∃ i x, E i theta ∧ EdgeSpec E f i x ∧ ¬ E x r ∧
      ∀ j y, E j i → EdgeSpec E f j y → E y r := by
  classical
  obtain ⟨i, x, hi, edge, notRejected⟩ := existsUnrejected
  have witness : ∃ i, Realize E ![i] (ordinal 0) ∧
      Realize E (Fin.snoc ![f, r, theta] i) unrejectedIndex :=
    ⟨i, ordinal_of_mem E model ordinalTheta hi,
      (realize_unrejectedIndex E f r theta i).mpr ⟨hi, x, edge, notRejected⟩⟩
  obtain ⟨first, ⟨ordFirst, firstCandidate, minimal⟩, _⟩ :=
    existsUnique_leastOrdinal E model unrejectedIndex ![f, r, theta] witness
  obtain ⟨firstIn, proposal, proposalEdge, proposalNotRejected⟩ :=
    (realize_unrejectedIndex E f r theta first).mp firstCandidate
  refine ⟨first, proposal, firstIn, proposalEdge, proposalNotRejected, ?_⟩
  intro j y before jy
  by_contra notJ
  have jTheta := ordinal_transitive E ordinalTheta firstIn before
  have ordJ := ordinal_of_mem E model ordFirst before
  have candidate := (realize_unrejectedIndex E f r theta j).mpr ⟨jTheta, y, jy, notJ⟩
  exact minimal j ordJ candidate before

/-- For an ordinal-indexed graph of proposals, the first unrejected proposal
wins an element and contains every element won by this character. The
assumptions identify the abstract earlier-proposal formula with the graph's
ordinal indexing. Existence of an unrejected proposal remains an assumption. -/
theorem terminal_block_of_unrejected {n : ℕ} (model : Models E ZF)
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r theta f : M)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (function : Realize E ![f, theta] (functionOn 0 1))
    (proposalMember : ∀ i x, E i theta → EdgeSpec E f i x → E x s)
    (earlierSpec : ∀ i x y, E i theta → EdgeSpec E f i x →
      (Realize E (Fin.snoc (Fin.snoc v x) y) earlier ↔
        ∃ j, E j i ∧ EdgeSpec E f j y))
    (fixed : ∀ x, E x r ↔ E x s ∧
      ∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block →
        ∃ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) ∧
          Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better)
    (existsUnrejected : ∃ i x, E i theta ∧ EdgeSpec E f i x ∧ ¬ E x r) :
    ∃ i terminal, E i theta ∧ EdgeSpec E f i terminal ∧ ¬ E terminal r ∧
      (∃ c, Realize E (Fin.snoc (Fin.snoc v terminal) c) block ∧
        ∀ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) →
          ¬ Realize E (Fin.snoc (Fin.snoc (Fin.snoc v terminal) c) y) better) ∧
      ∀ y c, (∃ j, E j theta ∧ EdgeSpec E f j y) →
        Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) y) c)
          (winning earlier block better) →
        Realize E (Fin.snoc (Fin.snoc v terminal) c) block := by
  obtain ⟨i, terminal, hi, edge, notRejected, previous⟩ :=
    exists_first_unrejected E model ordinalTheta existsUnrejected
  have offered : E terminal s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v terminal) z) earlier → E z r := by
    refine ⟨proposalMember i terminal hi edge, ?_⟩
    intro z hz
    obtain ⟨j, hji, jz⟩ := (earlierSpec i terminal z hi edge).mp hz
    exact previous j z hji jz
  have winner := exists_winner_of_offered_not_rejected E earlier block better v s r terminal fixed offered notRejected
  refine ⟨i, terminal, hi, edge, notRejected, winner, ?_⟩
  intro y c same win
  let sameCharacter : M → M → Prop := fun y _ => ∃ j, E j theta ∧ EdgeSpec E f j y
  have previousRejected : ∀ y, sameCharacter y terminal →
      Realize E (Fin.snoc (Fin.snoc v terminal) y) earlier → E y r := by
    intro y _ hy
    obtain ⟨j, hji, jy⟩ := (earlierSpec i terminal y hi edge).mp hy
    exact previous j y hji jy
  have comparable : ∀ y, sameCharacter y terminal →
      Realize E (Fin.snoc (Fin.snoc v terminal) y) earlier ∨ y = terminal ∨
      Realize E (Fin.snoc (Fin.snoc v y) terminal) earlier := by
    intro y ⟨j, hj, jy⟩
    have ordI := ordinal_of_mem E model ordinalTheta hi
    have ordJ := ordinal_of_mem E model ordinalTheta hj
    rcases ordinal_trichotomy E model ordJ ordI with eq | before | after
    · subst j
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![f, theta] 0 1).mp function).2 i hi
      exact .inr (.inl ((unique y jy).trans (unique terminal edge).symm))
    · exact .inl ((earlierSpec i terminal y hi edge).mpr ⟨j, before, jy⟩)
    · exact .inr (.inr ((earlierSpec j y terminal hj jy).mpr ⟨i, after, edge⟩))
  exact winning_of_character_in_terminal_block E earlier block better v s r terminal sameCharacter
    fixed notRejected previousRejected comparable y c same win

end OAI.PartitionConsistency.InternalTerminalProposal

end

/- InternalOwnerGraph · Frederico Cançado, CC BY 4.0. -/
section

/-!
# The internal owner graph

Given a graph assigning a character to each proposal, a unique winning
character at each point can be assembled by Replacement into one internal
function graph. Existence of winners and uniqueness of their characters are
explicit hypotheses, not consequences asserted by this construction.
-/

namespace OAI.PartitionConsistency.InternalOwnerGraph

open Formula SetLanguage InternalGraphs InternalAntichains InternalWinningOffers
open InternalGraphOperations InternalWellOrderCodes InternalRejectionFixedPoint

variable {M : Type*} (E : M → M → Prop)

def offersPoint {n : ℕ} (earlier block : Formula (n + 2)) : Formula (n + 4) :=
  let point : Fin (n + 4) := (Fin.last (n + 2)).castSucc
  let proposal : Fin (n + 4) := Fin.last (n + 3)
  (rename (Fin.lastCases proposal (fun j : Fin (n + 2) => j.castSucc.castSucc))
    (offer earlier)).conj
    (relation block (fun j => j.castSucc.castSucc.castSucc.castSucc) proposal point)

theorem realize_offersPoint {n : ℕ} (earlier block : Formula (n + 2))
    (v : Fin n → M) (s r point proposal : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) proposal)
      (offersPoint earlier block) ↔
      (E proposal s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v proposal) z) earlier → E z r) ∧
        Realize E (Fin.snoc (Fin.snoc v proposal) point) block := by
  have offerEnv : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) proposal ∘
      Fin.lastCases (Fin.last (n + 3)) (fun j : Fin (n + 2) => j.castSucc.castSucc) =
      Fin.snoc (Fin.snoc (Fin.snoc v s) r) proposal := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  have params : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) proposal ∘
      (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc) = v := by
    funext j; simp
  simp only [offersPoint, Realize, realize_rename, realize_relation, Fin.snoc_castSucc,
    Fin.snoc_last, offerEnv, params, realize_offer]

/-- A point with an offer has a winning proposal when its candidate characters
lie in a supplied internal well-order and the better-offer formula respects
that order. The candidate set is constructed inside the model. -/
theorem exists_winning_of_wellordered_candidates {n : ℕ} (model : Models E ZF)
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r projection point eligible priority : M)
    (projectionGraph : Realize E ![projection, s] (functionOn 0 1))
    (priorityOrder : WellOrderCode E eligible priority)
    (candidateEligible : ∀ x a,
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) x) (offersPoint earlier block) →
      EdgeSpec E projection x a → E a eligible)
    (betterRespects : ∀ x y a b,
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) x) (offersPoint earlier block) →
      (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) →
      EdgeSpec E projection x a → EdgeSpec E projection y b →
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) point) y) better →
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) y) (offersPoint earlier block) ∧
        EdgeSpec E priority b a)
    (hasOffer : ∃ x, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) x)
      (offersPoint earlier block)) :
    ∃ x, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) point)
      (winning earlier block better) := by
  let params : Fin (n + 3) → M := Fin.snoc (Fin.snoc (Fin.snoc v s) r) point
  let p := offersPoint earlier block
  obtain ⟨offered, ho⟩ := (realize_separation E p).mp
    (model _ (IsZFAxiom.separation p)) params s
  have offeredSpec (x : M) : E x offered ↔ E x s ∧
      Realize E (Fin.snoc params x) p := ho x
  obtain ⟨candidates, image⟩ := exists_image E model projectionGraph
    (fun x hx => ((offeredSpec x).mp hx).1)
  have candidateSub (a : M) (ha : E a candidates) : E a eligible := by
    obtain ⟨x, hx, edge⟩ := (image a).mp ha
    exact candidateEligible x a ((offeredSpec x).mp hx).2 edge
  obtain ⟨x, hx⟩ := hasOffer
  have xIn : E x s := ((realize_offersPoint E earlier block v s r point x).mp hx).1.1
  obtain ⟨a, edge, _⟩ := ((realize_functionOn E ![projection, s] 0 1).mp projectionGraph).2 x xIn
  have inhabited : ∃ a, E a candidates :=
    ⟨a, (image a).mpr ⟨x, (offeredSpec x).mpr ⟨xIn, hx⟩, edge⟩⟩
  obtain ⟨first, firstIn, minimal⟩ := priorityOrder.minimum candidates candidateSub inhabited
  obtain ⟨proposal, proposalIn, projectionEdge⟩ := (image first).mp firstIn
  have proposalCandidate := ((offeredSpec proposal).mp proposalIn).2
  obtain ⟨proposalOffered, proposalBlock⟩ :=
    (realize_offersPoint E earlier block v s r point proposal).mp proposalCandidate
  refine ⟨proposal, (realize_winning E earlier block better v s r proposal point).mpr ?_⟩
  refine ⟨proposalOffered, proposalBlock, ?_⟩
  intro y yOff betterY
  obtain ⟨b, byEdge, _⟩ := ((realize_functionOn E ![projection, s] 0 1).mp projectionGraph).2 y yOff.1
  obtain ⟨candidateY, prior⟩ := betterRespects proposal y first b proposalCandidate yOff projectionEdge byEdge betterY
  have bIn : E b candidates := (image b).mpr ⟨y, (offeredSpec y).mpr ⟨yOff.1, candidateY⟩, byEdge⟩
  exact minimal b bIn prior

/-- Two winning proposals have the same projected character when their
candidate characters lie in a supplied well-order and its strict comparisons
are represented by the better-offer formula. -/
theorem winning_characters_unique {n : ℕ}
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r projection point eligible priority x y a b : M)
    (priorityOrder : WellOrderCode E eligible priority)
    (eligibleOf : ∀ x a,
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) x) (offersPoint earlier block) →
      EdgeSpec E projection x a → E a eligible)
    (betterOf : ∀ x y a b,
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) x) (offersPoint earlier block) →
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) y) (offersPoint earlier block) →
      EdgeSpec E projection x a → EdgeSpec E projection y b → EdgeSpec E priority b a →
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) point) y) better)
    (winX : Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) point)
      (winning earlier block better))
    (winY : Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) y) point)
      (winning earlier block better))
    (edgeX : EdgeSpec E projection x a) (edgeY : EdgeSpec E projection y b) : a = b := by
  obtain ⟨offX, blockX, bestX⟩ := (realize_winning E earlier block better v s r x point).mp winX
  obtain ⟨offY, blockY, bestY⟩ := (realize_winning E earlier block better v s r y point).mp winY
  have candX := (realize_offersPoint E earlier block v s r point x).mpr ⟨offX, blockX⟩
  have candY := (realize_offersPoint E earlier block v s r point y).mpr ⟨offY, blockY⟩
  rcases priorityOrder.total a b (eligibleOf x a candX edgeX) (eligibleOf y b candY edgeY) with eq | before | after
  · exact eq
  · exact (bestY x offX (betterOf y x b a candY candX edgeY edgeX before)).elim
  · exact (bestX y offY (betterOf x y a b candX candY edgeX edgeY after)).elim

def ownerValue {n : ℕ} (earlier block : Formula (n + 2)) (better : Formula (n + 3)) :
    Formula (n + 5) :=
  let projection : Fin (n + 6) := (Fin.last (n + 2)).castSucc.castSucc.castSucc
  let point : Fin (n + 6) := (Fin.last (n + 3)).castSucc.castSucc
  let character : Fin (n + 6) := (Fin.last (n + 4)).castSucc
  let proposal : Fin (n + 6) := Fin.last (n + 5)
  .ex ((rename (Fin.lastCases point (Fin.lastCases proposal
      (fun j : Fin (n + 2) => j.castSucc.castSucc.castSucc.castSucc)))
      (winning earlier block better)).conj (edge projection proposal character))

theorem realize_ownerValue {n : ℕ} (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r projection point character : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) projection) point) character)
      (ownerValue earlier block better) ↔
    ∃ proposal, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) proposal) point)
      (winning earlier block better) ∧ EdgeSpec E projection proposal character := by
  have env (x : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) projection) point) character) x ∘
        Fin.lastCases (Fin.last (n + 3)).castSucc.castSucc
          (Fin.lastCases (Fin.last (n + 5))
            (fun j : Fin (n + 2) => j.castSucc.castSucc.castSucc.castSucc)) =
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) point := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
  simp only [ownerValue, Realize, realize_rename, realize_edge, Fin.snoc_castSucc,
    Fin.snoc_last, env]

/-- Replacement turns uniquely determined winning characters into a function
on the supplied set of points. -/
theorem exists_ownerGraph {n : ℕ} (model : Models E ZF)
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r projection points : M)
    (projectionGraph : Realize E ![projection, s] (functionOn 0 1))
    (hasWinner : ∀ point, E point points → ∃ proposal,
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) proposal) point)
        (winning earlier block better))
    (uniqueCharacter : ∀ point x y a b, E point points →
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) point) (winning earlier block better) →
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) y) point) (winning earlier block better) →
      EdgeSpec E projection x a → EdgeSpec E projection y b → a = b) :
    ∃ owner, Realize E ![owner, points] (functionOn 0 1) ∧
      ∀ point character, EdgeSpec E owner point character ↔ E point points ∧
        ∃ proposal, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) proposal) point)
          (winning earlier block better) ∧ EdgeSpec E projection proposal character := by
  let params : Fin (n + 3) → M := Fin.snoc (Fin.snoc (Fin.snoc v s) r) projection
  let p := ownerValue earlier block better
  have meaning (point character : M) :
      Realize E (Fin.snoc (Fin.snoc params point) character) p ↔
        ∃ proposal, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) proposal) point)
          (winning earlier block better) ∧ EdgeSpec E projection proposal character :=
    realize_ownerValue E earlier block better v s r projection point character
  have total (point : M) (hp : E point points) :
      ∃! character, Realize E (Fin.snoc (Fin.snoc params point) character) p := by
    obtain ⟨proposal, winner⟩ := hasWinner point hp
    have member := ((realize_winning E earlier block better v s r proposal point).mp winner).1.1
    obtain ⟨a, ha, _⟩ := ((realize_functionOn E ![projection, s] 0 1).mp projectionGraph).2 proposal member
    refine ⟨a, (meaning point a).mpr ⟨proposal, winner, ha⟩, ?_⟩
    intro b hb
    obtain ⟨other, hOther, hEdge⟩ := (meaning point b).mp hb
    exact uniqueCharacter point other proposal b a hp hOther winner hEdge ha
  obtain ⟨owner, graph, edges⟩ := exists_functionGraph E model p params points total
  refine ⟨owner, graph, ?_⟩
  intro point character
  simpa using (realize_edge E ![owner, point, character] 0 1 2).symm.trans
    ((edges point character).trans (and_congr_right fun _ => meaning point character))

/-- The per-point hypotheses used to select and compare offered characters. -/
structure PriorityAt {n : ℕ} (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r projection point eligible priority : M) : Prop where
  order : WellOrderCode E eligible priority
  eligibleOf : ∀ x a,
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) x) (offersPoint earlier block) →
    EdgeSpec E projection x a → E a eligible
  betterRespects : ∀ x y a b,
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) x) (offersPoint earlier block) →
    (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) →
    EdgeSpec E projection x a → EdgeSpec E projection y b →
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) point) y) better →
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) y) (offersPoint earlier block) ∧
      EdgeSpec E priority b a
  betterOf : ∀ x y a b,
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) x) (offersPoint earlier block) →
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) y) (offersPoint earlier block) →
    EdgeSpec E projection x a → EdgeSpec E projection y b → EdgeSpec E priority b a →
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) point) y) better

/-- Internal well-orders on candidate characters yield a single internal
owner graph on any supplied set of points each receiving an offer. -/
theorem exists_ownerGraph_from_wellorders {n : ℕ} (model : Models E ZF)
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r projection points : M)
    (projectionGraph : Realize E ![projection, s] (functionOn 0 1))
    (priorities : ∀ point, E point points → ∃ eligible priority,
      PriorityAt E earlier block better v s r projection point eligible priority)
    (hasOffer : ∀ point, E point points → ∃ x,
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) x) (offersPoint earlier block)) :
    ∃ owner, Realize E ![owner, points] (functionOn 0 1) ∧
      ∀ point character, EdgeSpec E owner point character ↔ E point points ∧
        ∃ proposal, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) proposal) point)
          (winning earlier block better) ∧ EdgeSpec E projection proposal character := by
  apply exists_ownerGraph E model earlier block better v s r projection points projectionGraph
  · intro point hp
    obtain ⟨eligible, priority, h⟩ := priorities point hp
    exact exists_winning_of_wellordered_candidates E model earlier block better v s r projection point
      eligible priority projectionGraph h.order h.eligibleOf h.betterRespects (hasOffer point hp)
  · intro point x y a b hp winX winY edgeX edgeY
    obtain ⟨eligible, priority, h⟩ := priorities point hp
    exact winning_characters_unique E earlier block better v s r projection point eligible priority x y a b
      h.order h.eligibleOf h.betterOf winX winY edgeX edgeY

end OAI.PartitionConsistency.InternalOwnerGraph

end

/- InternalOwnerHoldings · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Finite holdings from terminal proposals

For one character, a winning owner graph and ordinal-indexed proposals give
an internal finite set containing all owned points. If an unrejected proposal
exists, its terminal block contains the holdings; otherwise there are no
owned points. The graph correspondences are explicit hypotheses.
-/

namespace OAI.PartitionConsistency.InternalOwnerHoldings

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteRanges InternalTerminalProposal InternalWinningOffers InternalWordInduction
open InternalOwnerHartogs InternalHartogs

variable {M : Type*} (E : M → M → Prop)

def holdingMember : Formula 3 := edge 0 2 1

/-- A character's holdings form an internal finite set, under the stated
ordinal-proposal and owner-graph specifications. -/
theorem exists_finiteHoldings {n : ℕ} (model : Models E ZF)
    (earlier block : Formula (n + 2)) (better : Formula (n + 3)) (v : Fin n → M)
    (s r theta proposals blocks projection owner points character : M)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (proposalGraph : Realize E ![proposals, theta] (functionOn 0 1))
    (blockGraph : Realize E ![blocks, theta] (functionOn 0 1))
    (ownerGraph : Realize E ![owner, points] (functionOn 0 1))
    (proposalMember : ∀ i x, E i theta → EdgeSpec E proposals i x → E x s)
    (proposalIndex : ∀ x, E x s → EdgeSpec E projection x character →
      ∃ i, E i theta ∧ EdgeSpec E proposals i x)
    (earlierSpec : ∀ i x y, E i theta → EdgeSpec E proposals i x →
      (Realize E (Fin.snoc (Fin.snoc v x) y) earlier ↔ ∃ j, E j i ∧ EdgeSpec E proposals j y))
    (blockSpec : ∀ i x set, E i theta → EdgeSpec E proposals i x → EdgeSpec E blocks i set →
      ∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block ↔ E c set)
    (blockFinite : ∀ i set, E i theta → EdgeSpec E blocks i set → Realize E ![set] finiteFormula)
    (ownerSound : ∀ c, EdgeSpec E owner c character → ∃ x,
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c) (winning earlier block better) ∧
      EdgeSpec E projection x character)
    (fixed : ∀ x, E x r ↔ E x s ∧
      ∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block →
        ∃ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) ∧
          Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better) :
    ∃ holdings, Realize E ![holdings] finiteFormula ∧
      ∀ c, EdgeSpec E owner c character → E c holdings := by
  classical
  obtain ⟨holdings, hHoldings⟩ := (realize_separation E holdingMember).mp
    (model _ (IsZFAxiom.separation holdingMember)) ![owner, character] points
  have spec (c : M) : E c holdings ↔ E c points ∧ EdgeSpec E owner c character := by
    simpa [holdingMember, realize_edge] using hHoldings c
  have contains (c : M) (edge : EdgeSpec E owner c character) : E c holdings :=
    (spec c).mpr ⟨edge_mem_domain E ownerGraph edge, edge⟩
  refine ⟨holdings, ?_, contains⟩
  by_cases has : ∃ i x, E i theta ∧ EdgeSpec E proposals i x ∧ ¬ E x r
  · obtain ⟨i, terminal, hi, terminalEdge, _, _, allWon⟩ :=
      terminal_block_of_unrejected E model earlier block better v s r theta proposals
        ordinalTheta proposalGraph proposalMember earlierSpec fixed has
    obtain ⟨set, setEdge, _⟩ := ((realize_functionOn E ![blocks, theta] 0 1).mp blockGraph).2 i hi
    apply finite_of_subset E model (blockFinite i set hi setEdge)
    intro c hc
    obtain ⟨x, win, proj⟩ := ownerSound c ((spec c).mp hc).2
    have xIn := ((realize_winning E earlier block better v s r x c).mp win).1.1
    have xIndex := proposalIndex x xIn proj
    exact (blockSpec i terminal set hi terminalEdge setEdge c).mp (allWon x c xIndex win)
  · apply empty_is_finite E model
    intro c hc
    obtain ⟨x, win, proj⟩ := ownerSound c ((spec c).mp hc).2
    have xIn := ((realize_winning E earlier block better v s r x c).mp win).1.1
    obtain ⟨i, hi, edge⟩ := proposalIndex x xIn proj
    have rejected : E x r := by
      by_contra notRejected
      exact has ⟨i, x, hi, edge, notRejected⟩
    exact no_winner_of_all_rejected E earlier block better v s r fixed x c rejected win

/-- If all of a character's blocks would be covered by an owner map with
finite holdings, the Hartogs bound forces at least one proposal to escape
rejection. The coverage and block data are supplied explicitly. -/
theorem exists_unrejected_of_ownerCoverage (model : Models E ZF)
    {theta proposals blocks owner points characters finiteSets w target r : M}
    (hw : Realize E ![w] (omega 0))
    (finiteSpec : ∀ a, E a finiteSets ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (product : Realize E ![target, finiteSets, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (blockGraph : Realize E ![blocks, theta] (functionOn 0 1))
    (ownerMap : Realize E ![owner, points, characters] (mapsTo 0 1 2))
    (coverage : (∀ i x, E i theta → EdgeSpec E proposals i x → E x r) →
      ∀ i set, E i theta → EdgeSpec E blocks i set → ∀ c, E c set → E c points)
    (blockFinite : ∀ i set, E i theta → EdgeSpec E blocks i set → Realize E ![set] finiteFormula)
    (blockNonempty : ∀ i set, E i theta → EdgeSpec E blocks i set → ∃ c, E c set)
    (finiteHoldings : ∀ b, E b characters → ∃ holdings, Realize E ![holdings] finiteFormula ∧
      ∀ c, EdgeSpec E owner c b → E c holdings)
    (disjoint : ∀ i j bi bj c, E i theta → E j theta →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j) :
    ∃ i x, E i theta ∧ EdgeSpec E proposals i x ∧ ¬ E x r := by
  classical
  by_contra none
  have allRejected : ∀ i x, E i theta → EdgeSpec E proposals i x → E x r := by
    intro i x hi edge
    by_contra notRejected
    exact none ⟨i, x, hi, edge, notRejected⟩
  exact no_disjoint_blocks_at_finiteSubsetHartogs E model hw finiteSpec product hartogs blockGraph ownerMap
    (coverage allRejected) blockFinite blockNonempty finiteHoldings disjoint

end OAI.PartitionConsistency.InternalOwnerHoldings

end

/- InternalOfferedPoints · Frederico Cançado, CC BY 4.0. -/
section

/-!
# The internal set of offered points

Separation collects points receiving at least one offer. If every proposal in
an ordinal-indexed character list is rejected, all earlier proposals are
rejected and every block in that list is covered by this set.
-/

namespace OAI.PartitionConsistency.InternalOfferedPoints

open Formula SetLanguage InternalGraphs InternalAntichains InternalOwnerGraph

variable {M : Type*} (E : M → M → Prop)

def hasOfferAt {n : ℕ} (earlier block : Formula (n + 2)) : Formula (n + 3) :=
  .ex (offersPoint earlier block)

theorem realize_hasOfferAt {n : ℕ} (earlier block : Formula (n + 2))
    (v : Fin n → M) (s r c : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc v s) r) c) (hasOfferAt earlier block) ↔
      ∃ x, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) c) x)
        (offersPoint earlier block) := by
  rfl

/-- The offered points in any supplied carrier form a set of the model. -/
theorem exists_offeredPoints {n : ℕ} (model : Models E ZF)
    (earlier block : Formula (n + 2)) (v : Fin n → M) (s r carrier : M) :
    ∃ points, ∀ c, E c points ↔ E c carrier ∧
      ∃ x, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) c) x)
        (offersPoint earlier block) := by
  let params : Fin (n + 2) → M := Fin.snoc (Fin.snoc v s) r
  obtain ⟨points, hp⟩ := (realize_separation E (hasOfferAt earlier block)).mp
    (model _ (IsZFAxiom.separation (hasOfferAt earlier block))) params carrier
  exact ⟨points, fun c => (hp c).trans (and_congr_right fun _ => realize_hasOfferAt E earlier block v s r c)⟩

/-- If all proposals in one character's ordinal list are rejected, their
blocks are contained in the offered-point set. -/
theorem blocks_offered_of_all_rejected {n : ℕ}
    (earlier block : Formula (n + 2)) (v : Fin n → M)
    (s r theta proposals blocks carrier points : M)
    (proposalMember : ∀ i x, E i theta → EdgeSpec E proposals i x → E x s)
    (earlierSpec : ∀ i x y, E i theta → EdgeSpec E proposals i x →
      (Realize E (Fin.snoc (Fin.snoc v x) y) earlier ↔ ∃ j, E j i ∧ EdgeSpec E proposals j y))
    (earlierInTheta : ∀ i j, E i theta → E j i → E j theta)
    (blockSpec : ∀ i x set, E i theta → EdgeSpec E proposals i x → EdgeSpec E blocks i set →
      ∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block ↔ E c set)
    (blockSub : ∀ i set, E i theta → EdgeSpec E blocks i set → ∀ c, E c set → E c carrier)
    (proposalTotal : ∀ i, E i theta → ∃ x, EdgeSpec E proposals i x)
    (pointSpec : ∀ c, E c points ↔ E c carrier ∧
      ∃ x, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) c) x)
        (offersPoint earlier block))
    (allRejected : ∀ i x, E i theta → EdgeSpec E proposals i x → E x r) :
    ∀ i set, E i theta → EdgeSpec E blocks i set → ∀ c, E c set → E c points := by
  intro i set hi setEdge c hc
  obtain ⟨x, edge⟩ := proposalTotal i hi
  apply (pointSpec c).mpr
  refine ⟨blockSub i set hi setEdge c hc, x, (realize_offersPoint E earlier block v s r c x).mpr ?_⟩
  refine ⟨⟨proposalMember i x hi edge, ?_⟩, (blockSpec i x set hi edge setEdge c).mpr hc⟩
  intro y before
  obtain ⟨j, ji, jy⟩ := (earlierSpec i x y hi edge).mp before
  exact allRejected j y (earlierInTheta i j hi ji) jy

end OAI.PartitionConsistency.InternalOfferedPoints

end

/- InternalBlockAllocation · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal allocation from proposal and priority data

This assembles the rejection fixed point, the offered-point and owner graphs,
finite holdings, and the Hartogs argument. The ordinal proposal graphs and
per-point priority well-orders are supplied hypotheses; constructing them from
the product basis is not established here.
-/

namespace OAI.PartitionConsistency.InternalBlockAllocation

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalOrdinalBounds InternalOrdinalOrder InternalOrdinalChoice InternalFiniteRanges
open InternalHartogs InternalRejectionFixedPoint InternalWinningOffers InternalOwnerGraph
open InternalOfferedPoints InternalOwnerHoldings InternalTerminalProposal

variable {M : Type*} (E : M → M → Prop)

/-- One character's ordinal proposal and block graphs and their compatibility
with the common proposal language. -/
structure CharacterProposals {n : ℕ} (earlier block : Formula (n + 2)) (v : Fin n → M)
    (s theta projection carrier character proposals blocks : M) : Prop where
  proposalGraph : Realize E ![proposals, theta] (functionOn 0 1)
  blockGraph : Realize E ![blocks, theta] (functionOn 0 1)
  member : ∀ i x, E i theta → EdgeSpec E proposals i x → E x s
  characterOf : ∀ i x, E i theta → EdgeSpec E proposals i x → EdgeSpec E projection x character
  indexOf : ∀ x, E x s → EdgeSpec E projection x character → ∃ i, E i theta ∧ EdgeSpec E proposals i x
  earlierSpec : ∀ i x y, E i theta → EdgeSpec E proposals i x →
    (Realize E (Fin.snoc (Fin.snoc v x) y) earlier ↔ ∃ j, E j i ∧ EdgeSpec E proposals j y)
  blockSpec : ∀ i x set, E i theta → EdgeSpec E proposals i x → EdgeSpec E blocks i set →
    ∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block ↔ E c set
  blockSub : ∀ i set, E i theta → EdgeSpec E blocks i set → ∀ c, E c set → E c carrier
  finite : ∀ i set, E i theta → EdgeSpec E blocks i set → Realize E ![set] finiteFormula
  nonempty : ∀ i set, E i theta → EdgeSpec E blocks i set → ∃ c, E c set
  disjoint : ∀ i j bi bj c, E i theta → E j theta →
    EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j

def ownerMember : Formula 3 := edge 0 2 1

/-- Given all proposal lists and per-point priorities, the model contains one
graph assigning each character a nonempty finite set, with different
characters assigned disjoint sets. -/
theorem exists_allocatedBlocks {n : ℕ} (model : Models E ZF)
    (earlier block : Formula (n + 2)) (better : Formula (n + 3)) (v : Fin n → M)
    (s theta projection carrier characters finiteSets w target : M)
    (hw : Realize E ![w] (omega 0))
    (finiteSpec : ∀ a, E a finiteSets ↔ (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (product : Realize E ![target, finiteSets, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (projectionMap : Realize E ![projection, s, characters] (mapsTo 0 1 2))
    (lists : ∀ a, E a characters → ∃ proposals blocks,
      CharacterProposals E earlier block v s theta projection carrier a proposals blocks)
    (priorities : ∀ r c, E c carrier →
      (∃ x, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) c) x) (offersPoint earlier block)) →
      ∃ eligible priority, PriorityAt E earlier block better v s r projection c eligible priority) :
    ∃ allocation, Realize E ![allocation, characters] (functionOn 0 1) ∧
      (∀ a set, E a characters → EdgeSpec E allocation a set →
        Realize E ![set] finiteFormula ∧ (∃ c, E c set) ∧ ∀ c, E c set → E c carrier) ∧
      ∀ a b as bs c, E a characters → E b characters →
        EdgeSpec E allocation a as → EdgeSpec E allocation b bs → E c as → E c bs → a = b := by
  have ordTheta := ((realize_hartogsFor E ![target, theta] 0 1).mp hartogs).1
  have projectionInfo := (realize_mapsTo E ![projection, s, characters] 0 1 2).mp projectionMap
  obtain ⟨r, _, fixed, _⟩ := exists_leastRejectionFixedPoint E model earlier block better v s
  obtain ⟨points, pointSpec⟩ := exists_offeredPoints E model earlier block v s r carrier
  have offerAt (c : M) (hc : E c points) := ((pointSpec c).mp hc).2
  obtain ⟨owner, ownerGraph, ownerSpec⟩ := exists_ownerGraph_from_wellorders E model earlier block better
    v s r projection points projectionInfo.1
    (fun c hc => priorities r c ((pointSpec c).mp hc).1 (offerAt c hc)) offerAt
  have ownerMap : Realize E ![owner, points, characters] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![owner, points, characters] 0 1 2).mpr ⟨ownerGraph, ?_⟩
    intro c a hc edge
    obtain ⟨_, x, win, proj⟩ := (ownerSpec c a).mp edge
    have inS := ((realize_winning E earlier block better v s r x c).mp win).1.1
    exact projectionInfo.2 x a inS proj
  have finiteHoldings (a : M) (ha : E a characters) :
      ∃ holdings, Realize E ![holdings] finiteFormula ∧ ∀ c, EdgeSpec E owner c a → E c holdings := by
    obtain ⟨proposals, blocks, d⟩ := lists a ha
    apply exists_finiteHoldings E model earlier block better v s r theta proposals blocks projection owner points a
      ordTheta d.proposalGraph d.blockGraph ownerGraph d.member d.indexOf d.earlierSpec d.blockSpec d.finite
    · intro c edge
      exact ((ownerSpec c a).mp edge).2
    · exact fixed
  have unrejected (a : M) (ha : E a characters) (proposals blocks : M)
      (d : CharacterProposals E earlier block v s theta projection carrier a proposals blocks) :
      ∃ i x, E i theta ∧ EdgeSpec E proposals i x ∧ ¬ E x r := by
    apply exists_unrejected_of_ownerCoverage E model hw finiteSpec product hartogs d.blockGraph ownerMap
    · intro allRejected
      apply blocks_offered_of_all_rejected E earlier block v s r theta proposals blocks carrier points
        d.member d.earlierSpec (fun i j hi hji => ordinal_transitive E ordTheta hi hji)
        d.blockSpec d.blockSub
      · intro i hi
        obtain ⟨x, edge, _⟩ := ((realize_functionOn E ![proposals, theta] 0 1).mp d.proposalGraph).2 i hi
        exact ⟨x, edge⟩
      · exact pointSpec
      · exact allRejected
    · exact d.finite
    · exact d.nonempty
    · exact finiteHoldings
    · exact d.disjoint
  have inhabited (a : M) (ha : E a characters) : ∃ c, E c points ∧ EdgeSpec E owner c a := by
    obtain ⟨proposals, blocks, d⟩ := lists a ha
    obtain ⟨i, x, hi, hx, hNot, previous⟩ :=
      exists_first_unrejected E model ordTheta (unrejected a ha proposals blocks d)
    have offered : E x s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v x) z) earlier → E z r := by
      refine ⟨d.member i x hi hx, ?_⟩
      intro z before
      obtain ⟨j, ji, jz⟩ := (d.earlierSpec i x z hi hx).mp before
      exact previous j z ji jz
    obtain ⟨c, hc, best⟩ := exists_winner_of_offered_not_rejected E earlier block better v s r x fixed offered hNot
    have win := (realize_winning E earlier block better v s r x c).mpr ⟨offered, hc, best⟩
    obtain ⟨set, setEdge, _⟩ := ((realize_functionOn E ![blocks, theta] 0 1).mp d.blockGraph).2 i hi
    have cSet := (d.blockSpec i x set hi hx setEdge c).mp hc
    have cPoints : E c points := (pointSpec c).mpr ⟨d.blockSub i set hi setEdge c cSet, x,
      (realize_offersPoint E earlier block v s r c x).mpr ⟨offered, hc⟩⟩
    exact ⟨c, cPoints, (ownerSpec c a).mpr ⟨cPoints, x, win, d.characterOf i x hi hx⟩⟩
  let p : Formula 4 := boundedCandidates (n := 1) ownerMember
  have meaning (a set : M) : Realize E (Fin.snoc (Fin.snoc ![owner, points] a) set) p ↔
      ∀ c, E c set ↔ E c points ∧ EdgeSpec E owner c a := by
    have h := realize_boundedCandidates E (n := 1) ownerMember ![owner] points a set
    simpa [p, ownerMember, realize_edge] using h
  have total (a : M) (_ : E a characters) : ∃! set,
      Realize E (Fin.snoc (Fin.snoc ![owner, points] a) set) p := by
    obtain ⟨set, h⟩ := (realize_separation E ownerMember).mp
      (model _ (IsZFAxiom.separation ownerMember)) ![owner, a] points
    have spec (c : M) : E c set ↔ E c points ∧ EdgeSpec E owner c a := by
      simpa [ownerMember, realize_edge] using h c
    exact ⟨set, (meaning a set).mpr spec, fun other ho => model_extensionality E model fun c =>
      ((meaning a other).mp ho c).trans (spec c).symm⟩
  obtain ⟨allocation, allocGraph, edges⟩ := exists_functionGraph E model p ![owner, points] characters total
  have allocSpec (a set : M) : EdgeSpec E allocation a set ↔ E a characters ∧
      ∀ c, E c set ↔ E c points ∧ EdgeSpec E owner c a := by
    simpa using (realize_edge E ![allocation, a, set] 0 1 2).symm.trans
      ((edges a set).trans (and_congr_right fun _ => meaning a set))
  refine ⟨allocation, allocGraph, ?_, ?_⟩
  · intro a set ha edge
    obtain ⟨holdings, finite, contains⟩ := finiteHoldings a ha
    refine ⟨finite_of_subset E model finite (fun c hc => contains c (((allocSpec a set).mp edge).2 c |>.mp hc |>.2)), ?_, ?_⟩
    · obtain ⟨c, cp, own⟩ := inhabited a ha
      exact ⟨c, (((allocSpec a set).mp edge).2 c).mpr ⟨cp, own⟩⟩
    · intro c hc
      exact ((pointSpec c).mp ((((allocSpec a set).mp edge).2 c).mp hc).1).1
  · intro a b as bs c ha hb ea eb ca cb
    have ownA := (((allocSpec a as).mp ea).2 c |>.mp ca).2
    have ownB := (((allocSpec b bs).mp eb).2 c |>.mp cb).2
    have cPoints := (((allocSpec a as).mp ea).2 c |>.mp ca).1
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![owner, points] 0 1).mp ownerGraph).2 c cPoints
    exact (unique a ownA).trans (unique b ownB).symm

end OAI.PartitionConsistency.InternalBlockAllocation

end

/- InternalLeastOwnerHartogs · Frederico Cançado, CC BY 4.0. -/
section

/-! A smaller owner bound when the characters are linearly ordered. -/

namespace OAI.PartitionConsistency.InternalLeastOwnerHartogs

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteSets InternalFiniteRanges InternalFiniteLinearOrder
open InternalFiniteOwnerSets InternalOwnerHartogs InternalFiniteOrdinalTypes InternalHartogs
open InternalSubsetLexOrder

variable {M : Type*} (E : M → M → Prop)

/-- Any internal family of subsets of an ordinal has a definable linear order. -/
theorem ordinalCharacters_linearOrder (model : Models E ZF) {indices characters : M}
    (ordinalIndices : Realize E ![indices] (ordinal 0))
    (subsets : ∀ a, E a characters → ∀ i, E i a → E i indices) :
    ∃ relation, LinearOn E relation characters := by
  obtain ⟨power, hp⟩ := exists_powerSet E model indices
  obtain ⟨relation, order, _⟩ := exists_subsetLexOrder E model ordinalIndices hp
  have inPower (a : M) (ha : E a characters) : E a power := (hp a).mpr (subsets a ha)
  exact ⟨relation, fun x hx => order.1 x (inPower x hx),
    fun x y z hx hy hz => order.2.1 x y z (inPower x hx) (inPower y hy) (inPower z hz),
    fun x y hx hy => order.2.2 x y (inPower x hx) (inPower y hy)⟩

def leastOwner : Formula 4 := .ex ((edge 0 2 4).conj (least 1 4 3))

private theorem realize_leastOwner (labels relation i a : M) :
    Realize E (Fin.snoc (Fin.snoc ![labels, relation] i) a) leastOwner ↔
      ∃ owners, EdgeSpec E labels i owners ∧ Least E relation owners a := by
  simp [leastOwner, Realize, realize_edge, realize_least]

/-- A definable linear order canonically selects one owner from each finite
nonempty block's owner set. -/
theorem exists_leastOwnerMap (model : Models E ZF)
    {indices points characters finiteSets blocks owner relation : M}
    (finiteSpec : ∀ a, E a finiteSets ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (ownerMap : Realize E ![owner, points, characters] (mapsTo 0 1 2))
    (blockSub : ∀ i block, E i indices → EdgeSpec E blocks i block → ∀ c, E c block → E c points)
    (blockFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockNonempty : ∀ i block, E i indices → EdgeSpec E blocks i block → ∃ c, E c block)
    (order : LinearOn E relation characters) :
    ∃ selected, Realize E ![selected, indices, characters] (mapsTo 0 1 2) ∧
      ∀ i a, E i indices → EdgeSpec E selected i a →
        ∃ block c, EdgeSpec E blocks i block ∧ E c block ∧ EdgeSpec E owner c a := by
  obtain ⟨labels, labelMap, labelSpec, nonempty⟩ :=
    exists_finiteOwnerLabelMap E model finiteSpec blocksGraph ownerMap blockSub blockFinite blockNonempty
  have lm := (realize_mapsTo E ![labels, indices, finiteSets] 0 1 2).mp labelMap
  have values := ((realize_functionOn E ![labels, indices] 0 1).mp lm.1).2
  have total (i : M) (hi : E i indices) :
      ∃! a, Realize E (Fin.snoc (Fin.snoc ![labels, relation] i) a) leastOwner := by
    obtain ⟨owners, edge, uniqueOwners⟩ := values i hi
    have ownersIn := lm.2 i owners hi edge
    obtain ⟨a, leastA, uniqueA⟩ := finite_set_has_unique_least E model
      ((finiteSpec owners).mp ownersIn).2 ((finiteSpec owners).mp ownersIn).1 order
      (nonempty i owners hi edge)
    refine ⟨a, (realize_leastOwner E labels relation i a).mpr ⟨owners, edge, leastA⟩, ?_⟩
    intro b hb
    obtain ⟨other, edgeOther, leastB⟩ := (realize_leastOwner E labels relation i b).mp hb
    have same := (uniqueOwners other edgeOther).trans (uniqueOwners owners edge).symm
    subst other
    exact uniqueA b leastB
  obtain ⟨selected, on, edges⟩ := exists_functionGraph E model leastOwner ![labels, relation] indices total
  have spec (i a : M) (edge : EdgeSpec E selected i a) : E i indices ∧
      ∃ owners, EdgeSpec E labels i owners ∧ Least E relation owners a :=
    ((edges i a).mp ((realize_edge E ![selected, i, a] 0 1 2).mpr edge)).imp_right
      ((realize_leastOwner E labels relation i a).mp)
  have chosen (i a : M) (hi : E i indices) (edge : EdgeSpec E selected i a) :
      E a characters ∧ ∃ block c, EdgeSpec E blocks i block ∧ E c block ∧ EdgeSpec E owner c a := by
    obtain ⟨_, owners, eo, leastA⟩ := spec i a edge
    have ownersIn := lm.2 i owners hi eo
    obtain ⟨_, block, blockEdge, ownerImage⟩ := (labelSpec i owners).mp eo
    obtain ⟨c, hc, ownerEdge⟩ := (ownerImage a).mp leastA.1
    exact ⟨((finiteSpec owners).mp ownersIn).1 a leastA.1, block, c, blockEdge, hc, ownerEdge⟩
  exact ⟨selected, (realize_mapsTo E ![selected, indices, characters] 0 1 2).mpr
    ⟨on, fun i a hi edge => (chosen i a hi edge).1⟩, fun i a hi edge => (chosen i a hi edge).2⟩

def fiberMember : Formula 3 := edge 0 2 1

/-- For linearly ordered characters, disjoint blocks covered by finite owner
holdings cannot be indexed by the Hartogs ordinal of characters times omega. -/
theorem no_disjoint_blocks_at_ownerProductHartogs (model : Models E ZF)
    {theta points characters finiteSets w target blocks owner relation : M}
    (hw : Realize E ![w] (omega 0))
    (finiteSpec : ∀ a, E a finiteSets ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (product : Realize E ![target, characters, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (blocksGraph : Realize E ![blocks, theta] (functionOn 0 1))
    (ownerMap : Realize E ![owner, points, characters] (mapsTo 0 1 2))
    (blockSub : ∀ i block, E i theta → EdgeSpec E blocks i block → ∀ c, E c block → E c points)
    (blockFinite : ∀ i block, E i theta → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockNonempty : ∀ i block, E i theta → EdgeSpec E blocks i block → ∃ c, E c block)
    (finiteHoldings : ∀ b, E b characters → ∃ holdings, Realize E ![holdings] finiteFormula ∧
      ∀ c, EdgeSpec E owner c b → E c holdings)
    (disjoint : ∀ i j bi bj c, E i theta → E j theta →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (order : LinearOn E relation characters) : False := by
  obtain ⟨selected, selectedMap, selectedSpec⟩ :=
    exists_leastOwnerMap E model finiteSpec blocksGraph ownerMap blockSub blockFinite blockNonempty order
  apply no_finiteFiberMap_at_hartogs E model hw hartogs selectedMap product
  intro a ha
  obtain ⟨holdings, finiteHoldingsA, contains⟩ := finiteHoldings a ha
  obtain ⟨met, finiteMet, metSpec⟩ := finite_indices_meeting_finite_set E model finiteHoldingsA disjoint
  obtain ⟨fiber, raw⟩ := (realize_separation E fiberMember).mp
    (model _ (IsZFAxiom.separation fiberMember)) ![selected, a] theta
  have spec (i : M) : E i fiber ↔ E i theta ∧ EdgeSpec E selected i a := by
    simpa [fiberMember, realize_edge] using raw i
  refine ⟨fiber, finite_of_subset E model finiteMet ?_, spec⟩
  intro i hi
  obtain ⟨inTheta, edge⟩ := (spec i).mp hi
  obtain ⟨block, c, blockEdge, inBlock, owned⟩ := selectedSpec i a inTheta edge
  exact (metSpec i).mpr ⟨inTheta, block, c, blockEdge, inBlock, contains c owned⟩

/-- Under the smaller owner-product Hartogs bound, some proposal escapes
rejection whenever rejection would make all its blocks owner-covered. -/
theorem exists_unrejected_of_orderedOwnerCoverage (model : Models E ZF)
    {theta proposals blocks owner points characters finiteSets w target r relation : M}
    (hw : Realize E ![w] (omega 0))
    (finiteSpec : ∀ a, E a finiteSets ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (product : Realize E ![target, characters, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (blockGraph : Realize E ![blocks, theta] (functionOn 0 1))
    (ownerMap : Realize E ![owner, points, characters] (mapsTo 0 1 2))
    (coverage : (∀ i x, E i theta → EdgeSpec E proposals i x → E x r) →
      ∀ i set, E i theta → EdgeSpec E blocks i set → ∀ c, E c set → E c points)
    (blockFinite : ∀ i set, E i theta → EdgeSpec E blocks i set → Realize E ![set] finiteFormula)
    (blockNonempty : ∀ i set, E i theta → EdgeSpec E blocks i set → ∃ c, E c set)
    (finiteHoldings : ∀ b, E b characters → ∃ holdings, Realize E ![holdings] finiteFormula ∧
      ∀ c, EdgeSpec E owner c b → E c holdings)
    (disjoint : ∀ i j bi bj c, E i theta → E j theta →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (order : LinearOn E relation characters) :
    ∃ i x, E i theta ∧ EdgeSpec E proposals i x ∧ ¬ E x r := by
  classical
  by_contra none
  have allRejected : ∀ i x, E i theta → EdgeSpec E proposals i x → E x r := by
    intro i x hi edge
    by_contra notRejected
    exact none ⟨i, x, hi, edge, notRejected⟩
  exact no_disjoint_blocks_at_ownerProductHartogs E model hw finiteSpec product hartogs blockGraph ownerMap
    (coverage allRejected) blockFinite blockNonempty finiteHoldings disjoint order






end OAI.PartitionConsistency.InternalLeastOwnerHartogs

end
