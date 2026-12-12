import InternalLeadingCoordinateMap

/-! Jointly injective internal functions give an injection into a product. -/

namespace OAI.PartitionConsistency.InternalJointMapInjection

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains InternalSetOperations
open InternalWordFold InternalLinearBasis InternalFunctionVectorSpace InternalFunctionSpaces InternalFiniteLinearOrder
open InternalFields InternalScalarActionLaws InternalPointwiseLaws InternalCanonicalSpanRows InternalLeadingCoordinateMap

variable {M : Type*} (E : M → M → Prop)

private def pairValues : Formula 4 :=
  .ex (.ex ((edge 0 2 4).conj ((edge 1 2 5).conj (orderedPair 3 4 5))))

private theorem realize_pairValues (f g x pair : M) :
    Realize E ![f, g, x, pair] pairValues ↔
      ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ OrderedPairSpec E pair a b := by
  simp [pairValues, Realize, realize_edge, realize_orderedPair]

/-- Two internal maps with jointly injective values define an internal
injection into the Cartesian product of their targets. -/
theorem exists_jointMapInjection (model : Models E ZF)
    {source left right f g : M}
    (fMap : Realize E ![f, source, left] (mapsTo 0 1 2))
    (gMap : Realize E ![g, source, right] (mapsTo 0 1 2))
    (separates : ∀ x y a b, E x source → E y source →
      EdgeSpec E f x a → EdgeSpec E f y a → EdgeSpec E g x b → EdgeSpec E g y b → x = y) :
    ∃ product pairMap, Realize E ![product, left, right] (cartesian 0 1 2) ∧
      Realize E ![pairMap, source, product] (injection 0 1 2) ∧
      ∀ x pair, EdgeSpec E pairMap x pair ↔ E x source ∧
        ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ OrderedPairSpec E pair a b := by
  obtain ⟨product, cart⟩ := exists_cartesian E model left right
  have fm := (realize_mapsTo E ![f, source, left] 0 1 2).mp fMap
  have gm := (realize_mapsTo E ![g, source, right] 0 1 2).mp gMap
  have env (x pair : M) : Fin.snoc (Fin.snoc ![f, g] x) pair = ![f, g, x, pair] := by
    funext i; fin_cases i <;> rfl
  have total (x : M) (hx : E x source) :
      ∃! pair, Realize E (Fin.snoc (Fin.snoc ![f, g] x) pair) pairValues := by
    obtain ⟨a, fa, ua⟩ := ((realize_functionOn E ![f, source] 0 1).mp fm.1).2 x hx
    obtain ⟨b, gb, ub⟩ := ((realize_functionOn E ![g, source] 0 1).mp gm.1).2 x hx
    obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model a b
    refine ⟨pair, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc ![f, g] x) pair) pairValues
      rw [env]
      exact (realize_pairValues E f g x pair).mpr ⟨a, b, fa, gb, pairSpec⟩
    · intro other otherSpec
      rw [env] at otherSpec
      obtain ⟨a', b', fa', gb', otherPair⟩ := (realize_pairValues E f g x other).mp otherSpec
      have aa := (ua a' fa').trans (ua a fa).symm
      have bb := (ub b' gb').trans (ub b gb).symm
      subst a'; subst b'
      exact orderedPair_unique E model otherPair pairSpec
  obtain ⟨pairMap, on, raw⟩ := exists_functionGraph E model pairValues ![f, g] source total
  have edges (x pair : M) : EdgeSpec E pairMap x pair ↔ E x source ∧
      ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ OrderedPairSpec E pair a b := by
    have h := raw x pair
    rw [env] at h
    exact (realize_edge E ![pairMap, x, pair] 0 1 2).symm.trans
      (h.trans (and_congr_right fun _ => realize_pairValues E f g x pair))
  have pairMaps : Realize E ![pairMap, source, product] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![pairMap, source, product] 0 1 2).mpr ⟨on, ?_⟩
    intro x pair hx edge
    obtain ⟨_, a, b, fa, gb, pairSpec⟩ := (edges x pair).mp edge
    exact ((realize_cartesian E ![product, left, right] 0 1 2).mp cart pair).mpr
      ⟨a, b, fm.2 x a hx fa, gm.2 x b hx gb, pairSpec⟩
  have inj : Realize E ![pairMap, source, product] (injection 0 1 2) := by
    refine (realize_injection E ![pairMap, source, product] 0 1 2).mpr ⟨pairMaps, ?_⟩
    intro x y pair hx hy ex ey
    obtain ⟨_, a, b, fxa, gxb, pairX⟩ := (edges x pair).mp ex
    obtain ⟨_, c, d, fyc, gyd, pairY⟩ := (edges y pair).mp ey
    obtain ⟨ac, bd⟩ := orderedPair_injective E pairY pairX
    subst c; subst d
    exact separates x y a b hx hy fxa fyc gxb gyd
  exact ⟨product, pairMap, cart, inj, edges⟩

/-- The support and leading-coordinate maps jointly inject canonical rows
into the product of support indices and coordinates. -/
theorem canonical_rows_inject_into_supports_times_domain (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval supports groups relation replacements unionRows supportMap leading : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ a b, EdgeSpec E zeroVector a b ↔ E a domain ∧ b = zero)
    (linear : LinearOn E relation domain)
    (groupsOn : Realize E ![groups, supports] (functionOn 0 1))
    (replacementsOn : Realize E ![replacements, supports] (functionOn 0 1))
    (groupSub : ∀ d group, E d supports → EdgeSpec E groups d group → ∀ v, E v group → E v vectors)
    (supportFinite : ∀ d, E d supports → Realize E ![d] finiteFormula)
    (groupBound : ∀ d group, E d supports → EdgeSpec E groups d group →
      ∀ v q a, E v group → EdgeSpec E v q a → a ≠ zero → E q d)
    (rowsCanonical : ∀ d group rows, E d supports → EdgeSpec E groups d group → EdgeSpec E replacements d rows →
      CanonicalSpanRows E w scalars vectors group zero zeroVector alphabet eval domain relation one rows)
    (supportMaps : Realize E ![supportMap, unionRows, supports] (mapsTo 0 1 2))
    (supportEdges : ∀ row d, EdgeSpec E supportMap row d ↔ E row unionRows ∧ E d supports ∧
      ∃ rows, EdgeSpec E replacements d rows ∧ E row rows)
    (leadingMaps : Realize E ![leading, unionRows, domain] (mapsTo 0 1 2))
    (leadingEdges : ∀ row p, EdgeSpec E leading row p ↔ E row unionRows ∧ LeadingCoordinate E domain zero relation row p) :
    ∃ product pairMap, Realize E ![product, supports, domain] (cartesian 0 1 2) ∧
      Realize E ![pairMap, unionRows, product] (injection 0 1 2) ∧
      ∀ row pair, EdgeSpec E pairMap row pair ↔ E row unionRows ∧ ∃ d p,
        EdgeSpec E supportMap row d ∧ EdgeSpec E leading row p ∧ OrderedPairSpec E pair d p := by
  apply exists_jointMapInjection E model supportMaps leadingMaps
  intro x y d p _ _ xs ys xp yp
  exact canonical_rows_separated_by_support_and_leading E model omegaSpec field space finite actionSpec pointwise setup
    zeroValues linear groupsOn replacementsOn groupSub supportFinite groupBound rowsCanonical supportEdges xs ys
    ((leadingEdges x p).mp xp).2 ((leadingEdges y p).mp yp).2

#print axioms canonical_rows_inject_into_supports_times_domain

#print axioms exists_jointMapInjection

end OAI.PartitionConsistency.InternalJointMapInjection
