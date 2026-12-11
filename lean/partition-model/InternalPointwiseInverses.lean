import InternalPointwiseLaws

/-!
# Pointwise inverses in internal function spaces

The inverse of each scalar is uniquely determined, so Replacement constructs
all coordinate inverses at once without an internal choice principle.
-/

namespace OAI.PartitionConsistency.InternalPointwiseInverses

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFiniteRanges
open InternalPointwiseLaws InternalPointwiseOperations InternalFiniteSupportOperations

variable {M : Type*} (E : M → M → Prop)

theorem scalar_inverse_unique {scalars square op zero a b c : M}
    (group : GroupTable E scalars square op zero)
    (ha : E a scalars) (hb : E b scalars) (hc : E c scalars)
    (ab : StepValue E op a b zero) (ca : StepValue E op c a zero) : b = c := by
  have ub := (group.2.2.2.2.1 b hb).1
  have uc := (group.2.2.2.2.1 c hc).2
  exact group.2.2.2.1 c a b zero zero b c hc ha hb ca ab ub uc

private def inverseValue : Formula 6 :=
  (Formula.mem 5 3).conj (.ex ((edge 0 4 6).conj
    ((stepValue 1 6 5 2).conj (stepValue 1 5 6 2))))

private theorem realize_inverseValue (f op zero scalars x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, op, zero, scalars] x) y) inverseValue ↔
      E y scalars ∧ ∃ a, EdgeSpec E f x a ∧ StepValue E op a y zero ∧ StepValue E op y a zero := by
  simp only [inverseValue, Realize, realize_edge, realize_stepValue]
  rfl

/-- Every internal function into a group has an internal pointwise inverse. -/
theorem exists_productInverse (model : Models E ZF)
    {domain scalars square scalarOp zero f : M}
    (group : GroupTable E scalars square scalarOp zero)
    (fm : Realize E ![f, domain, scalars] (mapsTo 0 1 2)) :
    ∃ inverse, Realize E ![inverse, domain, scalars] (mapsTo 0 1 2) ∧
      ∀ x y, EdgeSpec E inverse x y ↔ E x domain ∧ E y scalars ∧
        ∃ a, EdgeSpec E f x a ∧ StepValue E scalarOp a y zero ∧ StepValue E scalarOp y a zero := by
  classical
  have fMap := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp fm
  have fValues := ((realize_functionOn E ![f, domain] 0 1).mp fMap.1).2
  have total (x : M) (hx : E x domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![f, scalarOp, zero, scalars] x) y) inverseValue := by
    obtain ⟨a, fa, uniqueA⟩ := fValues x hx
    have ha := fMap.2 x a hx fa
    obtain ⟨y, hy, ay, ya⟩ := group.2.2.2.2.2 a ha
    refine ⟨y, (realize_inverseValue E f scalarOp zero scalars x y).mpr ⟨hy, a, fa, ay, ya⟩, ?_⟩
    intro y' hy'
    obtain ⟨hy', a', fa', ay', _⟩ := (realize_inverseValue E f scalarOp zero scalars x y').mp hy'
    have eq := uniqueA a' fa'
    subst a'
    exact scalar_inverse_unique E group ha hy' hy ay' ya
  obtain ⟨inverse, graph, edges⟩ :=
    exists_functionGraph E model inverseValue ![f, scalarOp, zero, scalars] domain total
  have value (x y : M) : EdgeSpec E inverse x y ↔ E x domain ∧ E y scalars ∧
      ∃ a, EdgeSpec E f x a ∧ StepValue E scalarOp a y zero ∧ StepValue E scalarOp y a zero :=
    (realize_edge E ![inverse, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_inverseValue E f scalarOp zero scalars x y))
  have maps : Realize E ![inverse, domain, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![inverse, domain, scalars] 0 1 2).mpr
      ⟨graph, fun x y _ edge => ((value x y).mp edge).2.1⟩
  exact ⟨inverse, maps, value⟩

/-- Each finitely supported function has a pointwise inverse function, also
finitely supported, with scalar inverse equations at every coordinate. -/
theorem exists_pointwiseInverse (model : Models E ZF)
    {domain scalars square scalarOp zero f support : M}
    (group : GroupTable E scalars square scalarOp zero)
    (fm : Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (finiteSupport : Realize E ![support] finiteFormula)
    (supportSpec : SupportSpec E domain zero f support) :
    ∃ inverse, Realize E ![inverse, domain, scalars] (mapsTo 0 1 2) ∧
      (∀ x y, EdgeSpec E inverse x y ↔ E x domain ∧ E y scalars ∧
        ∃ a, EdgeSpec E f x a ∧ StepValue E scalarOp a y zero ∧ StepValue E scalarOp y a zero) ∧
      ∃ inverseSupport, Realize E ![inverseSupport] finiteFormula ∧
        SupportSpec E domain zero inverse inverseSupport := by
  classical
  obtain ⟨inverse, maps, value⟩ := exists_productInverse E model group fm
  obtain ⟨invSupport, invSpec⟩ := InternalVectorSupports.exists_vectorSupport E model inverse zero domain
  have invFinite : Realize E ![invSupport] finiteFormula := by
    apply finite_of_subset E model finiteSupport
    intro x hx
    obtain ⟨hd, y, iy, yn⟩ := (invSpec x).mp hx
    obtain ⟨_, hy, a, fa, ay, _⟩ := (value x y).mp iy
    have an : a ≠ zero := by
      intro eq
      subst a
      have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
        (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
          ((realize_cartesian E ![square, scalars] 0 1 1).mp group.2.1)
      obtain ⟨v, _, unique⟩ := existsUnique_stepValue E model cart group.2.2.1 group.1 hy
      have yz : y = zero := (unique y ⟨hy, (group.2.2.2.2.1 y hy).1⟩).trans
        (unique zero ⟨group.1, ay⟩).symm
      exact yn yz
    exact (supportSpec x).mpr ⟨hd, a, fa, an⟩
  exact ⟨inverse, maps, value, invSupport, invFinite, invSpec⟩

/-- A pointwise inverse function is a two-sided inverse of its input. -/
theorem pointwise_inverse_equations (model : Models E ZF)
    {domain scalars square scalarOp zero carrier op z f inv : M}
    (group : GroupTable E scalars square scalarOp zero)
    (spec : PointwiseSpec E domain scalars carrier scalarOp op)
    (hz : E z carrier) (hf : E f carrier) (hi : E inv carrier)
    (zValues : ∀ x y, EdgeSpec E z x y ↔ E x domain ∧ y = zero)
    (invValues : ∀ x y, EdgeSpec E inv x y ↔ E x domain ∧ E y scalars ∧
      ∃ a, EdgeSpec E f x a ∧ StepValue E scalarOp a y zero ∧ StepValue E scalarOp y a zero) :
    StepValue E op f inv z ∧ StepValue E op inv f z := by
  have fm := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp (spec.1 f hf)
  have im := (realize_mapsTo E ![inv, domain, scalars] 0 1 2).mp (spec.1 inv hi)
  have zm := (realize_mapsTo E ![z, domain, scalars] 0 1 2).mp (spec.1 z hz)
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp group.2.1)
  have scalarOutput (a b y : M) (ha : E a scalars) (hb : E b scalars)
      (step : StepValue E scalarOp a b y) : E y scalars := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![square, scalars, scalars] 0 1 2).mp cart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![scalarOp, square, scalars] 0 1 2).mp group.2.2.1).2 pair y hp edge
  have coordinate (x : M) (hx : E x domain) :
      ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E inv x b ∧
        StepValue E scalarOp a b zero ∧ StepValue E scalarOp b a zero := by
    obtain ⟨b, ib, _⟩ := ((realize_functionOn E ![inv, domain] 0 1).mp im.1).2 x hx
    obtain ⟨_, _, a, fa, ab, ba⟩ := (invValues x b).mp ib
    exact ⟨a, b, fa, ib, ab, ba⟩
  have matchF (x a a' : M) (hx : E x domain) (fa : EdgeSpec E f x a) (fa' : EdgeSpec E f x a') : a = a' := by
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fm.1).2 x hx
    exact (unique a fa).trans (unique a' fa').symm
  constructor
  · apply (spec.2 f inv z hf hi).mpr
    refine ⟨zm.1, fun x y => ⟨?_, ?_⟩⟩
    · intro zy
      obtain ⟨hx, eq⟩ := (zValues x y).mp zy
      obtain ⟨a, b, fa, ib, ab, _⟩ := coordinate x hx
      exact ⟨hx, a, b, fa, ib, eq.symm ▸ ab⟩
    · rintro ⟨hx, a, b, fa, ib, step⟩
      obtain ⟨_, hb, a', fa', ab, _⟩ := (invValues x b).mp ib
      have eq := matchF x a' a hx fa' fa
      subst a'
      have ha := fm.2 x a hx fa
      have hy := scalarOutput a b y ha hb step
      obtain ⟨v, _, unique⟩ := existsUnique_stepValue E model cart group.2.2.1 ha hb
      exact (zValues x y).mpr ⟨hx, (unique y ⟨hy, step⟩).trans (unique zero ⟨group.1, ab⟩).symm⟩
  · apply (spec.2 inv f z hi hf).mpr
    refine ⟨zm.1, fun x y => ⟨?_, ?_⟩⟩
    · intro zy
      obtain ⟨hx, eq⟩ := (zValues x y).mp zy
      obtain ⟨a, b, fa, ib, _, ba⟩ := coordinate x hx
      exact ⟨hx, b, a, ib, fa, eq.symm ▸ ba⟩
    · rintro ⟨hx, b, a, ib, fa, step⟩
      obtain ⟨_, hb, a', fa', _, ba⟩ := (invValues x b).mp ib
      have eq := matchF x a' a hx fa' fa
      subst a'
      have ha := fm.2 x a hx fa
      have hy := scalarOutput b a y hb ha step
      obtain ⟨v, _, unique⟩ := existsUnique_stepValue E model cart group.2.2.1 hb ha
      exact (zValues x y).mpr ⟨hx, (unique y ⟨hy, step⟩).trans (unique zero ⟨group.1, ba⟩).symm⟩

/-- Every internal scalar group induces a group on the internally finitely
supported functions, without using choice inside the model. -/
theorem exists_finiteSupportGroup (model : Models E ZF)
    {domain scalars scalarSquare scalarOp zero : M}
    (scalarGroup : GroupTable E scalars scalarSquare scalarOp zero) :
    ∃ vectors square op z,
      GroupTable E vectors square op z ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) ∧
      (∀ x y, EdgeSpec E z x y ↔ E x domain ∧ y = zero) ∧
      PointwiseSpec E domain scalars vectors scalarOp op := by
  obtain ⟨fullSpace, full⟩ := exists_functionSpace E model domain scalars
  obtain ⟨vectors, finite⟩ := exists_finitelySupportedSpace E model domain scalars zero
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have zeroZero := (scalarGroup.2.2.2.2.1 zero scalarGroup.1).1
  obtain ⟨square, op, cart, maps, values⟩ :=
    exists_finiteSupportOperation E model scalarGroup.1 scalarCart scalarGroup.2.2.1 zeroZero full finite
  have spec : PointwiseSpec E domain scalars vectors scalarOp op :=
    ⟨fun f hf => ((finite f).mp hf).1, values⟩
  obtain ⟨z, hz, zValues⟩ := exists_zeroVector E model scalarGroup.1 finite
  have cart' : Realize E ![square, vectors] (cartesian 0 1 1) :=
    (realize_cartesian E ![square, vectors] 0 1 1).mpr
      ((realize_cartesian E ![square, vectors, vectors] 0 1 2).mp cart)
  have group : GroupTable E vectors square op z := by
    refine ⟨hz, cart', maps, ?_, pointwise_unit E model scalarGroup spec hz zValues, ?_⟩
    · intro f g h fg gh l r hf hg hh hfg hgh hl hr
      exact pointwise_assoc E model cart maps spec scalarGroup.2.2.2.1 hf hg hh hfg hgh hl hr
    · intro f hf
      obtain ⟨fm, s, fs, ss⟩ := (finite f).mp hf
      obtain ⟨inv, im, iv, si, fi, siSpec⟩ := exists_pointwiseInverse E model scalarGroup fm fs ss
      have hi : E inv vectors := (finite inv).mpr ⟨im, si, fi, siSpec⟩
      have inverse := pointwise_inverse_equations E model scalarGroup spec hz hf hi zValues iv
      exact ⟨inv, hi, inverse⟩
  exact ⟨vectors, square, op, z, group, finite, zValues, spec⟩

end OAI.PartitionConsistency.InternalPointwiseInverses
