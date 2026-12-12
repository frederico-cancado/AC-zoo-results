import InternalOmegaSquareCountable
import InternalProposalAllocationLanguage

/-! Reassociation of internal Cartesian products and omega absorption. -/

namespace OAI.PartitionConsistency.InternalProductAssociativity

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalCardinalMinima InternalOmegaSquareCountable
open InternalCountableWellOrders
open InternalFiniteOrdinalTypes InternalFixedFieldBasis InternalProposalAllocationLanguage

variable {M : Type*} (E : M → M → Prop)

private def reassociate : Formula 2 := .ex (.ex (.ex (.ex (.ex
  ((orderedPair 0 5 4).conj ((orderedPair 5 2 3).conj
    ((orderedPair 6 3 4).conj (orderedPair 1 2 6))))))))

private theorem realize_reassociate (x y : M) :
    Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) reassociate ↔
      ∃ a b c left right, OrderedPairSpec E x left c ∧ OrderedPairSpec E left a b ∧
        OrderedPairSpec E right b c ∧ OrderedPairSpec E y a right := by
  simp [reassociate, Realize, realize_orderedPair, Fin.snoc, Fin.castPred, Fin.castLT]

/-- Reassociation is an internal injection from `(A × B) × C` to
`A × (B × C)`, without any choice assumption on the factors. -/
theorem product_reassociate_injection (model : Models E ZF) {a b c ab bc left right : M}
    (abCart : Realize E ![ab, a, b] (cartesian 0 1 2))
    (bcCart : Realize E ![bc, b, c] (cartesian 0 1 2))
    (leftCart : Realize E ![left, ab, c] (cartesian 0 1 2))
    (rightCart : Realize E ![right, a, bc] (cartesian 0 1 2)) : Injects E left right := by
  have total (x : M) (hx : E x left) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) reassociate := by
    obtain ⟨p, c', hp, _, xp⟩ := ((realize_cartesian E ![left, ab, c] 0 1 2).mp leftCart x).mp hx
    obtain ⟨a', b', _, _, pp⟩ := ((realize_cartesian E ![ab, a, b] 0 1 2).mp abCart p).mp hp
    obtain ⟨q, qp⟩ := orderedPair_exists E model b' c'
    obtain ⟨y, yp⟩ := orderedPair_exists E model a' q
    refine ⟨y, (realize_reassociate E x y).mpr ⟨a', b', c', p, q, xp, pp, qp, yp⟩, ?_⟩
    intro z hz
    obtain ⟨u, v, w, p', q', xp', pp', qp', zp⟩ := (realize_reassociate E x z).mp hz
    obtain ⟨ep, ec⟩ := orderedPair_injective E xp' xp
    subst p'; subst w
    obtain ⟨ea, eb⟩ := orderedPair_injective E pp' pp
    subst u; subst v
    have eqQ := orderedPair_unique E model qp' qp
    subst q'
    exact orderedPair_unique E model zp yp
  obtain ⟨f, on, edges⟩ := exists_functionGraph E model reassociate Fin.elim0 left total
  have spec (x y : M) : EdgeSpec E f x y ↔ E x left ∧
      ∃ a b c l r, OrderedPairSpec E x l c ∧ OrderedPairSpec E l a b ∧
        OrderedPairSpec E r b c ∧ OrderedPairSpec E y a r :=
    (realize_edge E ![f, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_reassociate E x y))
  have coords (x a' b' c' p : M) (hx : E x left)
      (xp : OrderedPairSpec E x p c') (pp : OrderedPairSpec E p a' b') :
      E a' a ∧ E b' b ∧ E c' c := by
    obtain ⟨p', c'', hp', hc, xp'⟩ := ((realize_cartesian E ![left, ab, c] 0 1 2).mp leftCart x).mp hx
    obtain ⟨ep, ec⟩ := orderedPair_injective E xp' xp
    subst p'; subst c''
    obtain ⟨a'', b'', ha, hb, pp'⟩ := ((realize_cartesian E ![ab, a, b] 0 1 2).mp abCart p).mp hp'
    obtain ⟨ea, eb⟩ := orderedPair_injective E pp' pp
    exact ⟨ea ▸ ha, eb ▸ hb, hc⟩
  refine ⟨f, (realize_injection E ![f, left, right] 0 1 2).mpr ⟨?_, ?_⟩⟩
  · refine (realize_mapsTo E ![f, left, right] 0 1 2).mpr ⟨on, ?_⟩
    intro x y hx edge
    obtain ⟨_, a', b', c', p, q, xp, pp, qp, yp⟩ := (spec x y).mp edge
    obtain ⟨ha, hb, hc⟩ := coords x a' b' c' p hx xp pp
    have hq := ((realize_cartesian E ![bc, b, c] 0 1 2).mp bcCart q).mpr ⟨b', c', hb, hc, qp⟩
    exact ((realize_cartesian E ![right, a, bc] 0 1 2).mp rightCart y).mpr ⟨a', q, ha, hq, yp⟩
  · intro x z y _ _ ex ez
    obtain ⟨_, a', b', c', p, q, xp, pp, qp, yp⟩ := (spec x y).mp ex
    obtain ⟨_, a'', b'', c'', p', q', zp, pp', qp', yp'⟩ := (spec z y).mp ez
    obtain ⟨ea, eq⟩ := orderedPair_injective E yp' yp
    subst a''; subst q'
    obtain ⟨eb, ec⟩ := orderedPair_injective E qp' qp
    subst b''; subst c''
    have ep := orderedPair_unique E model pp' pp
    subst p'
    exact orderedPair_unique E model xp zp

/-- For every internal set A, `(A × omega) × omega` injects into `A × omega`. -/
theorem omegaProduct_absorbs_omega (model : Models E ZF) {w a aw outer : M}
    (hw : Realize E ![w] (omega 0))
    (awCart : Realize E ![aw, a, w] (cartesian 0 1 2))
    (outerCart : Realize E ![outer, aw, w] (cartesian 0 1 2)) : Injects E outer aw := by
  obtain ⟨square, squareCart⟩ := exists_cartesian E model w w
  obtain ⟨reassociated, reassociatedCart⟩ := exists_cartesian E model a square
  obtain ⟨q, qInj⟩ := omegaSquare_injects_omega E model hw squareCart
  exact injects_trans E model
    (product_reassociate_injection E model awCart squareCart outerCart reassociatedCart)
    (product_injects_of_right E model qInj reassociatedCart awCart)

/-- Absorption of a product with omega is preserved under internal bijection. -/
theorem absorption_of_bijection (model : Models E ZF) {w a b f aw bw : M}
    (inject : Realize E ![f, a, b] (injection 0 1 2))
    (surject : Realize E ![f, a, b] (surjection 0 1 2))
    (awCart : Realize E ![aw, a, w] (cartesian 0 1 2))
    (bwCart : Realize E ![bw, b, w] (cartesian 0 1 2))
    (absorbsA : Injects E aw a) : Injects E bw b := by
  obtain ⟨inverse, inverseInj, _, _⟩ := exists_inverse_bijection E model inject surject
  obtain ⟨wb, wbCart⟩ := exists_cartesian E model w b
  obtain ⟨wa, waCart⟩ := exists_cartesian E model w a
  exact injects_trans E model (product_injects_swapped E model bwCart wbCart)
    (injects_trans E model (product_injects_of_right E model inverseInj wbCart waCart)
      (injects_trans E model (product_injects_swapped E model waCart awCart)
        (injects_trans E model absorbsA ⟨f, inject⟩)))

/-- Restrict a disjoint finite nonempty allocation along an internal
injection of index sets. -/
theorem allocation_pullback (model : Models E ZF)
    {a b carrier f allocation : M}
    (inject : Realize E ![f, a, b] (injection 0 1 2))
    (allocationOn : Realize E ![allocation, b] (functionOn 0 1))
    (properties : ∀ x s, E x b → EdgeSpec E allocation x s →
      Realize E ![s] finiteFormula ∧ (∃ c, E c s) ∧ ∀ c, E c s → E c carrier)
    (disjoint : ∀ x y xs ys c, E x b → E y b →
      EdgeSpec E allocation x xs → EdgeSpec E allocation y ys → E c xs → E c ys → x = y) :
    ∃ pullback, Realize E ![pullback, a] (functionOn 0 1) ∧
      (∀ x s, E x a → EdgeSpec E pullback x s →
        Realize E ![s] finiteFormula ∧ (∃ c, E c s) ∧ ∀ c, E c s → E c carrier) ∧
      ∀ x y xs ys c, E x a → E y a → EdgeSpec E pullback x xs → EdgeSpec E pullback y ys →
        E c xs → E c ys → x = y := by
  have fi := (realize_injection E ![f, a, b] 0 1 2).mp inject
  obtain ⟨range, rangeSpec⟩ := exists_image E model allocationOn (fun x hx => hx)
  have allocationMap : Realize E ![allocation, b, range] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![allocation, b, range] 0 1 2).mpr
      ⟨allocationOn, fun x y hx edge => (rangeSpec y).mpr ⟨x, hx, edge⟩⟩
  obtain ⟨pullback, composed, edgeSpec⟩ := exists_composition E model fi.1 allocationMap
  have on := ((realize_mapsTo E ![pullback, a, range] 0 1 2).mp composed).1
  have fMap := (realize_mapsTo E ![f, a, b] 0 1 2).mp fi.1
  refine ⟨pullback, on, ?_, ?_⟩
  · intro x s hx edge
    obtain ⟨_, y, fy, ay⟩ := (edgeSpec x s).mp edge
    exact properties y s (fMap.2 x y hx fy) ay
  · intro x y xs ys c hx hy ex ey cx cy
    obtain ⟨_, u, fu, au⟩ := (edgeSpec x xs).mp ex
    obtain ⟨_, v, fv, av⟩ := (edgeSpec y ys).mp ey
    have eq := disjoint u v xs ys c (fMap.2 x u hx fu) (fMap.2 y v hy fv) au av cx cy
    exact fi.2 x y u hx hy fu (eq.symm ▸ fv)

/-- A coded copy of `characters × omega` removes the absorption hypothesis:
the resulting allocation pulls back to the original character set. -/
theorem bases_allocate_of_coded_padding (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one w characters padded codes indices f : M}
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (hw : Realize E ![w] (omega 0))
    (paddedCart : Realize E ![padded, characters, w] (cartesian 0 1 2))
    (ordinalIndices : Realize E ![indices] (ordinal 0))
    (codesSub : ∀ code, E code codes → ∀ i, E i code → E i indices)
    (codeInj : Realize E ![f, padded, codes] (injection 0 1 2))
    (codeSurj : Realize E ![f, padded, codes] (surjection 0 1 2)) :
    ∃ basis allocation, Realize E ![allocation, characters] (functionOn 0 1) ∧
      (∀ c set, E c characters → EdgeSpec E allocation c set →
        Realize E ![set] finiteFormula ∧ (∃ b, E b set) ∧ ∀ b, E b set → E b basis) ∧
      ∀ a b as bs x, E a characters → E b characters →
        EdgeSpec E allocation a as → EdgeSpec E allocation b bs → E x as → E x bs → a = b := by
  have absorption (otherW target : M) (otherOmega : Realize E ![otherW] (omega 0))
      (targetCart : Realize E ![target, codes, otherW] (cartesian 0 1 2)) : Injects E target codes := by
    have sameW := omega_unique E model otherOmega hw
    subst otherW
    obtain ⟨outer, outerCart⟩ := exists_cartesian E model padded w
    have absorbsPadded := omegaProduct_absorbs_omega E model hw paddedCart outerCart
    exact absorption_of_bijection E model codeInj codeSurj outerCart targetCart absorbsPadded
  obtain ⟨basis, allocation, allocOn, props, disjoint⟩ :=
    bases_allocate_of_character_absorption E model field bases ordinalIndices codesSub absorption
  obtain ⟨zero, zeroIn, _⟩ := ((realize_omega E ![w] 0).mp hw).1.1
  obtain ⟨swapped, swappedCart⟩ := exists_cartesian E model w characters
  have intoPadded : Injects E characters padded :=
    injects_trans E model (InternalHartogsInitial.injects_right_factor E model swappedCart zeroIn)
      (product_injects_swapped E model swappedCart paddedCart)
  obtain ⟨g, gInj⟩ := injects_trans E model intoPadded ⟨f, codeInj⟩
  obtain ⟨pulled, pulledOn, pulledProps, pulledDisjoint⟩ :=
    allocation_pullback E model gInj allocOn props disjoint
  exact ⟨basis, pulled, pulledOn, pulledProps, pulledDisjoint⟩

#print axioms product_reassociate_injection
#print axioms omegaProduct_absorbs_omega
#print axioms absorption_of_bijection
#print axioms allocation_pullback
#print axioms bases_allocate_of_coded_padding

end OAI.PartitionConsistency.InternalProductAssociativity
