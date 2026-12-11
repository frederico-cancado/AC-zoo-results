import InternalPointwiseInverses

/-!
# Internal scalar actions on finitely supported functions

A scalar operation acts coordinatewise. Replacement constructs the resulting
coefficient graph, and an absorbing zero keeps its support finite.
-/

namespace OAI.PartitionConsistency.InternalScalarActions

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalWordFold InternalPointwiseOperations InternalFiniteRanges
open InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

private def scaleValue : Formula 5 :=
  .ex ((edge 0 3 5).conj (stepValue 2 1 5 4))

private theorem realize_scaleValue (f scalar op x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, scalar, op] x) y) scaleValue ↔
      ∃ a, EdgeSpec E f x a ∧ StepValue E op scalar a y := by
  simp only [scaleValue, Realize, realize_edge, realize_stepValue]
  rfl

/-- Construct a coordinatewise scalar multiple as an internal function. -/
theorem exists_scaledFunction (model : Models E ZF)
    {domain scalars square op scalar f : M}
    (cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2))
    (operation : Realize E ![op, square, scalars] (mapsTo 0 1 2))
    (scalarIn : E scalar scalars)
    (fm : Realize E ![f, domain, scalars] (mapsTo 0 1 2)) :
    ∃ result, Realize E ![result, domain, scalars] (mapsTo 0 1 2) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ∃ a, EdgeSpec E f x a ∧ StepValue E op scalar a y := by
  have fMap := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp fm
  have fValues := ((realize_functionOn E ![f, domain] 0 1).mp fMap.1).2
  have opMap := (realize_mapsTo E ![op, square, scalars] 0 1 2).mp operation
  have output (a y : M) (ha : E a scalars) (h : StepValue E op scalar a y) : E y scalars := by
    obtain ⟨pair, ordered, edge⟩ := h
    have hp := ((realize_cartesian E ![square, scalars, scalars] 0 1 2).mp cart pair).mpr
      ⟨scalar, a, scalarIn, ha, ordered⟩
    exact opMap.2 pair y hp edge
  have total (x : M) (hx : E x domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![f, scalar, op] x) y) scaleValue := by
    obtain ⟨a, fa, uniqueA⟩ := fValues x hx
    have ha := fMap.2 x a hx fa
    obtain ⟨y, ⟨_, step⟩, uniqueY⟩ := existsUnique_stepValue E model cart operation scalarIn ha
    refine ⟨y, (realize_scaleValue E f scalar op x y).mpr ⟨a, fa, step⟩, ?_⟩
    intro y' hy'
    obtain ⟨a', fa', step'⟩ := (realize_scaleValue E f scalar op x y').mp hy'
    have eq := uniqueA a' fa'
    subst a'
    exact uniqueY y' ⟨output a y' ha step', step'⟩
  obtain ⟨result, graph, edges⟩ := exists_functionGraph E model scaleValue ![f, scalar, op] domain total
  have values (x y : M) : EdgeSpec E result x y ↔ E x domain ∧
      ∃ a, EdgeSpec E f x a ∧ StepValue E op scalar a y :=
    (realize_edge E ![result, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_scaleValue E f scalar op x y))
  refine ⟨result, (realize_mapsTo E ![result, domain, scalars] 0 1 2).mpr ⟨graph, ?_⟩, values⟩
  intro x y hx hy
  obtain ⟨_, a, fa, h⟩ := (values x y).mp hy
  exact output a y (fMap.2 x a hx fa) h

/-- If multiplication by zero gives zero, scalar multiplication preserves
finite support. -/
theorem scaled_finiteSupport (model : Models E ZF)
    {domain scalars square op scalar zero f result support : M}
    (cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2))
    (operation : Realize E ![op, square, scalars] (mapsTo 0 1 2))
    (scalarIn : E scalar scalars) (zeroIn : E zero scalars)
    (absorbs : StepValue E op scalar zero zero)
    (rm : Realize E ![result, domain, scalars] (mapsTo 0 1 2))
    (values : ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
      ∃ a, EdgeSpec E f x a ∧ StepValue E op scalar a y)
    (finite : Realize E ![support] finiteFormula) (supportSpec : SupportSpec E domain zero f support) :
    ∃ resultSupport, Realize E ![resultSupport] finiteFormula ∧
      SupportSpec E domain zero result resultSupport := by
  classical
  obtain ⟨r, hr⟩ := InternalVectorSupports.exists_vectorSupport E model result zero domain
  refine ⟨r, finite_of_subset E model finite ?_, hr⟩
  intro x hx
  obtain ⟨xd, y, ry, nonzero⟩ := (hr x).mp hx
  obtain ⟨_, a, fa, step⟩ := (values x y).mp ry
  have an : a ≠ zero := by
    intro eq
    subst a
    have yin := ((realize_mapsTo E ![result, domain, scalars] 0 1 2).mp rm).2 x y xd ry
    obtain ⟨v, _, unique⟩ := existsUnique_stepValue E model cart operation scalarIn zeroIn
    exact nonzero ((unique y ⟨yin, step⟩).trans (unique zero ⟨zeroIn, absorbs⟩).symm)
  exact (supportSpec x).mpr ⟨xd, a, fa, an⟩

private def scalePair : Formula 4 :=
  .ex (.ex ((orderedPair 2 4 5).conj ((functionOn 3 0).conj
    (.all (.all ((edge 3 6 7).iff
      ((Formula.mem 6 0).conj (rename ![5, 4, 1, 6, 7] scaleValue))))))))

private theorem realize_scalePair (domain op pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain, op] pair) result) scalePair ↔
      ∃ scalar f, OrderedPairSpec E pair scalar f ∧ Realize E ![result, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
          ∃ a, EdgeSpec E f x a ∧ StepValue E op scalar a y := by
  simp [scalePair, scaleValue, Realize, realize_orderedPair, realize_functionOn, realize_edge,
    realize_stepValue, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]
  constructor
  · rintro ⟨scalar, f, hp, hf, h⟩
    exact ⟨scalar, f, hp, hf, fun x y => ⟨(h x y).1, fun ⟨hx, a, ha, hb⟩ =>
      (h x y).2 hx a ha hb⟩⟩
  · rintro ⟨scalar, f, hp, hf, h⟩
    exact ⟨scalar, f, hp, hf, fun x y => ⟨(h x y).mp, fun hx a ha hb =>
      (h x y).mpr ⟨hx, a, ha, hb⟩⟩⟩

/-- The pointwise action table on a full internal function product. -/
theorem exists_functionAction (model : Models E ZF)
    {domain scalars scalarSquare scalarOp vectors : M}
    (cart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2))
    (operation : Realize E ![scalarOp, scalarSquare, scalars] (mapsTo 0 1 2))
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) :
    ∃ product action,
      Realize E ![product, scalars, vectors] (cartesian 0 1 2) ∧
      Realize E ![action, product, vectors] (mapsTo 0 1 2) ∧
      ∀ scalar f result, E scalar scalars → E f vectors →
        (StepValue E action scalar f result ↔
          Realize E ![result, domain] (functionOn 0 1) ∧
          ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
            ∃ a, EdgeSpec E f x a ∧ StepValue E scalarOp scalar a y) := by
  obtain ⟨product, productSpec⟩ := exists_cartesian E model scalars vectors
  have total (pair : M) (hp : E pair product) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc ![domain, scalarOp] pair) result) scalePair := by
    obtain ⟨scalar, f, hs, hf, ordered⟩ :=
      ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp productSpec pair).mp hp
    obtain ⟨result, maps, edges⟩ := exists_scaledFunction E model cart operation hs ((full f).mp hf)
    have graph := ((realize_mapsTo E ![result, domain, scalars] 0 1 2).mp maps).1
    refine ⟨result, (realize_scalePair E domain scalarOp pair result).mpr ⟨scalar, f, ordered, graph, edges⟩, ?_⟩
    intro other otherSpec
    obtain ⟨scalar', f', ordered', otherGraph, otherEdges⟩ :=
      (realize_scalePair E domain scalarOp pair other).mp otherSpec
    obtain ⟨eqS, eqF⟩ := orderedPair_injective E ordered' ordered
    subst scalar'
    subst f'
    exact graph_eq_of_edges E model otherGraph graph fun x y => (otherEdges x y).trans (edges x y).symm
  obtain ⟨action, actionGraph, actionEdges⟩ :=
    exists_functionGraph E model scalePair ![domain, scalarOp] product total
  have spec (pair result : M) : EdgeSpec E action pair result ↔ E pair product ∧
      ∃ scalar f, OrderedPairSpec E pair scalar f ∧ Realize E ![result, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
          ∃ a, EdgeSpec E f x a ∧ StepValue E scalarOp scalar a y :=
    (realize_edge E ![action, pair, result] 0 1 2).symm.trans
      ((actionEdges pair result).trans (and_congr_right fun _ => realize_scalePair E domain scalarOp pair result))
  have actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![action, product, vectors] 0 1 2).mpr ⟨actionGraph, ?_⟩
    intro pair result hp edge
    obtain ⟨scalar, f, hs, hf, ordered⟩ :=
      ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp productSpec pair).mp hp
    obtain ⟨_, scalar', f', ordered', graph, values⟩ := (spec pair result).mp edge
    obtain ⟨eqS, eqF⟩ := orderedPair_injective E ordered' ordered
    subst scalar'
    subst f'
    obtain ⟨canonical, canonicalMap, canonicalValues⟩ :=
      exists_scaledFunction E model cart operation hs ((full f).mp hf)
    have eq := graph_eq_of_edges E model graph
      ((realize_mapsTo E ![canonical, domain, scalars] 0 1 2).mp canonicalMap).1
      (fun x y => (values x y).trans (canonicalValues x y).symm)
    have resultMap : Realize E ![result, domain, scalars] (mapsTo 0 1 2) := eq.symm ▸ canonicalMap
    exact (full result).mpr resultMap
  refine ⟨product, action, productSpec, actionMap, ?_⟩
  intro scalar f result hs hf
  constructor
  · rintro ⟨pair, ordered, edge⟩
    obtain ⟨_, scalar', f', ordered', graph, values⟩ := (spec pair result).mp edge
    obtain ⟨eqS, eqF⟩ := orderedPair_injective E ordered' ordered
    subst scalar'
    subst f'
    exact ⟨graph, values⟩
  · rintro ⟨graph, values⟩
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model scalar f
    have hp := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp productSpec pair).mpr
      ⟨scalar, f, hs, hf, ordered⟩
    exact ⟨pair, ordered, (spec pair result).mpr ⟨hp, scalar, f, ordered, graph, values⟩⟩


/-- Construct one internal scalar-action graph on finitely supported vectors. -/
theorem exists_finiteSupportAction (model : Models E ZF)
    {domain scalars zero scalarSquare scalarOp vectors : M}
    (zeroIn : E zero scalars)
    (cart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2))
    (operation : Realize E ![scalarOp, scalarSquare, scalars] (mapsTo 0 1 2))
    (absorbs : ∀ scalar, E scalar scalars → StepValue E scalarOp scalar zero zero)
    (finite : ∀ f, E f vectors ↔
      Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) :
    ∃ product action,
      Realize E ![product, scalars, vectors] (cartesian 0 1 2) ∧
      Realize E ![action, product, vectors] (mapsTo 0 1 2) ∧
      ∀ scalar f result, E scalar scalars → E f vectors →
        (StepValue E action scalar f result ↔
          Realize E ![result, domain] (functionOn 0 1) ∧
          ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
            ∃ a, EdgeSpec E f x a ∧ StepValue E scalarOp scalar a y) := by
  obtain ⟨product, productSpec⟩ := exists_cartesian E model scalars vectors
  have total (pair : M) (hp : E pair product) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc ![domain, scalarOp] pair) result) scalePair := by
    obtain ⟨scalar, f, hs, hf, ordered⟩ :=
      ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp productSpec pair).mp hp
    obtain ⟨result, maps, edges⟩ := exists_scaledFunction E model cart operation hs ((finite f).mp hf).1
    have graph := ((realize_mapsTo E ![result, domain, scalars] 0 1 2).mp maps).1
    refine ⟨result, (realize_scalePair E domain scalarOp pair result).mpr ⟨scalar, f, ordered, graph, edges⟩, ?_⟩
    intro other otherSpec
    obtain ⟨scalar', f', ordered', otherGraph, otherEdges⟩ :=
      (realize_scalePair E domain scalarOp pair other).mp otherSpec
    obtain ⟨eqS, eqF⟩ := orderedPair_injective E ordered' ordered
    subst scalar'
    subst f'
    exact graph_eq_of_edges E model otherGraph graph fun x y => (otherEdges x y).trans (edges x y).symm
  obtain ⟨action, actionGraph, actionEdges⟩ :=
    exists_functionGraph E model scalePair ![domain, scalarOp] product total
  have spec (pair result : M) : EdgeSpec E action pair result ↔ E pair product ∧
      ∃ scalar f, OrderedPairSpec E pair scalar f ∧ Realize E ![result, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
          ∃ a, EdgeSpec E f x a ∧ StepValue E scalarOp scalar a y :=
    (realize_edge E ![action, pair, result] 0 1 2).symm.trans
      ((actionEdges pair result).trans (and_congr_right fun _ => realize_scalePair E domain scalarOp pair result))
  have actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![action, product, vectors] 0 1 2).mpr ⟨actionGraph, ?_⟩
    intro pair result hp edge
    obtain ⟨scalar, f, hs, hf, ordered⟩ :=
      ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp productSpec pair).mp hp
    obtain ⟨_, scalar', f', ordered', graph, values⟩ := (spec pair result).mp edge
    obtain ⟨eqS, eqF⟩ := orderedPair_injective E ordered' ordered
    subst scalar'
    subst f'
    obtain ⟨canonical, canonicalMap, canonicalValues⟩ :=
      exists_scaledFunction E model cart operation hs ((finite f).mp hf).1
    have eq := graph_eq_of_edges E model graph
      ((realize_mapsTo E ![canonical, domain, scalars] 0 1 2).mp canonicalMap).1
      (fun x y => (values x y).trans (canonicalValues x y).symm)
    have resultMap : Realize E ![result, domain, scalars] (mapsTo 0 1 2) := eq.symm ▸ canonicalMap
    obtain ⟨_, s, fs, ss⟩ := (finite f).mp hf
    exact (finite result).mpr ⟨resultMap,
      scaled_finiteSupport E model cart operation hs zeroIn (absorbs scalar hs) resultMap values fs ss⟩
  refine ⟨product, action, productSpec, actionMap, ?_⟩
  intro scalar f result hs hf
  constructor
  · rintro ⟨pair, ordered, edge⟩
    obtain ⟨_, scalar', f', ordered', graph, values⟩ := (spec pair result).mp edge
    obtain ⟨eqS, eqF⟩ := orderedPair_injective E ordered' ordered
    subst scalar'
    subst f'
    exact ⟨graph, values⟩
  · rintro ⟨graph, values⟩
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model scalar f
    have hp := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp productSpec pair).mpr
      ⟨scalar, f, hs, hf, ordered⟩
    exact ⟨pair, ordered, (spec pair result).mpr ⟨hp, scalar, f, ordered, graph, values⟩⟩

end OAI.PartitionConsistency.InternalScalarActions
