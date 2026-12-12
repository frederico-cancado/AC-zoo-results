import InternalCountableWellOrders
import InternalWellOrderedStageFibers
import InternalFiniteSubsetSizeOrder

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

private def pairMaximum : Formula 2 := .ex (.ex ((orderedPair 0 2 3).conj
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

private def leastBound : Formula 2 := (ordinal 1).conj ((subset 0 1).conj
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

private def leastNaturalBound : Formula 3 :=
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

#print axioms exists_omegaSquareMaximum
#print axioms omegaSquare_injects_omega
#print axioms finite_subset_omega_bounded
#print axioms finite_subset_omega_leastBound
#print axioms finiteSubsets_omega_injects_omega
#print axioms product_injects_of_right
#print axioms omegaHistory_labels_inject_omega
#print axioms omegaHistory_nonembedding
#print axioms omegaSuccessor_all_nonembedding

end OAI.PartitionConsistency.InternalOmegaSquareCountable
