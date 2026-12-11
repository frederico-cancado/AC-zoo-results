import InternalFiniteUnions
import InternalPointwiseOperations

/-!
# Closure of finitely supported functions under pointwise operations

A binary scalar operation that sends `(0, 0)` to `0` maps two finitely
supported coefficient functions to another. The argument uses internal
finite unions and does not assume that the scalar set is well-orderable.
-/

namespace OAI.PartitionConsistency.InternalFiniteSupportOperations

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalSetOperations InternalFiniteRanges InternalFiniteUnions InternalFunctionSpaces
open InternalWordFold InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

/-- Pointwise operations preserving zero preserve finite support. -/
theorem pointwise_finiteSupport (model : Models E ZF)
    {domain scalars zero scalarSquare op f g result sf sg : M}
    (zeroIn : E zero scalars)
    (cart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2))
    (operation : Realize E ![op, scalarSquare, scalars] (mapsTo 0 1 2))
    (zeroZero : StepValue E op zero zero zero)
    (hr : Realize E ![result, domain, scalars] (mapsTo 0 1 2))
    (edges : ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
      ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ StepValue E op a b y)
    (finiteF : Realize E ![sf] finiteFormula) (supportF : SupportSpec E domain zero f sf)
    (finiteG : Realize E ![sg] finiteFormula) (supportG : SupportSpec E domain zero g sg) :
    ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero result support := by
  classical
  obtain ⟨u, union⟩ := exists_binaryUnion E model sf sg
  have finiteU := finite_union E model finiteF finiteG union
  obtain ⟨support, hs⟩ := InternalVectorSupports.exists_vectorSupport E model result zero domain
  have supportSpec : SupportSpec E domain zero result support := hs
  refine ⟨support, finite_of_subset E model finiteU ?_, supportSpec⟩
  intro x hx
  obtain ⟨xd, y, value, nonzero⟩ := (supportSpec x).mp hx
  obtain ⟨_, a, b, av, bv, step⟩ := (edges x y).mp value
  by_contra notIn
  have noF : ¬ E x sf := fun h => notIn ((union x).mpr (.inl h))
  have noG : ¬ E x sg := fun h => notIn ((union x).mpr (.inr h))
  have az : a = zero := by
    by_contra ne
    exact noF ((supportF x).mpr ⟨xd, a, av, ne⟩)
  have bz : b = zero := by
    by_contra ne
    exact noG ((supportG x).mpr ⟨xd, b, bv, ne⟩)
  subst a
  subst b
  have yIn := ((realize_mapsTo E ![result, domain, scalars] 0 1 2).mp hr).2 x y xd value
  obtain ⟨v, _, unique⟩ := existsUnique_stepValue E model cart operation zeroIn zeroIn
  have yz : y = zero := (unique y ⟨yIn, step⟩).trans (unique zero ⟨zeroIn, zeroZero⟩).symm
  exact nonzero yz

/-- Restrict a pointwise operation on the full product to the internally
constructed space of finitely supported functions. -/
theorem exists_finiteSupportOperation (model : Models E ZF)
    {domain scalars zero scalarSquare op fullSpace finiteSpace : M}
    (zeroIn : E zero scalars)
    (cart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2))
    (operation : Realize E ![op, scalarSquare, scalars] (mapsTo 0 1 2))
    (zeroZero : StepValue E op zero zero zero)
    (full : ∀ f, E f fullSpace ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (finite : ∀ f, E f finiteSpace ↔
      Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) :
    ∃ finiteSquare finiteOp,
      Realize E ![finiteSquare, finiteSpace, finiteSpace] (cartesian 0 1 2) ∧
      Realize E ![finiteOp, finiteSquare, finiteSpace] (mapsTo 0 1 2) ∧
      ∀ f g result, E f finiteSpace → E g finiteSpace →
        (StepValue E finiteOp f g result ↔
          Realize E ![result, domain] (functionOn 0 1) ∧
          ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
            ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ StepValue E op a b y) := by
  obtain ⟨fullSquare, fullOp, fullCart, fullMap, fullValues⟩ :=
    exists_pointwiseOperation E model cart operation full
  obtain ⟨finiteSquare, finiteCart⟩ := exists_cartesian E model finiteSpace finiteSpace
  have sub (pair : M) (hp : E pair finiteSquare) : E pair fullSquare := by
    obtain ⟨f, g, hf, hg, ordered⟩ :=
      ((realize_cartesian E ![finiteSquare, finiteSpace, finiteSpace] 0 1 2).mp finiteCart pair).mp hp
    exact ((realize_cartesian E ![fullSquare, fullSpace, fullSpace] 0 1 2).mp fullCart pair).mpr
      ⟨f, g, (full f).mpr ((finite f).mp hf).1, (full g).mpr ((finite g).mp hg).1, ordered⟩
  have fullGraph := ((realize_mapsTo E ![fullOp, fullSquare, fullSpace] 0 1 2).mp fullMap).1
  obtain ⟨finiteOp, finiteGraph, restriction⟩ := exists_graphRestriction E model fullGraph sub
  have values (f g result : M) (hf : E f finiteSpace) (hg : E g finiteSpace) :
      StepValue E finiteOp f g result ↔ StepValue E fullOp f g result := by
    constructor
    · rintro ⟨pair, ordered, edge⟩
      exact ⟨pair, ordered, ((restriction pair result).mp edge).2⟩
    · rintro ⟨pair, ordered, edge⟩
      have hp := ((realize_cartesian E ![finiteSquare, finiteSpace, finiteSpace] 0 1 2).mp finiteCart pair).mpr
        ⟨f, g, hf, hg, ordered⟩
      exact ⟨pair, ordered, (restriction pair result).mpr ⟨hp, edge⟩⟩
  have finiteMap : Realize E ![finiteOp, finiteSquare, finiteSpace] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![finiteOp, finiteSquare, finiteSpace] 0 1 2).mpr ⟨finiteGraph, ?_⟩
    intro pair result hp edge
    obtain ⟨f, g, hf, hg, ordered⟩ :=
      ((realize_cartesian E ![finiteSquare, finiteSpace, finiteSpace] 0 1 2).mp finiteCart pair).mp hp
    have resultFull : E result fullSpace :=
      ((realize_mapsTo E ![fullOp, fullSquare, fullSpace] 0 1 2).mp fullMap).2
        pair result (sub pair hp) ((restriction pair result).mp edge).2
    have fullStep : StepValue E fullOp f g result := ⟨pair, ordered, ((restriction pair result).mp edge).2⟩
    have fv := (finite f).mp hf
    have gv := (finite g).mp hg
    have edgeResult := (fullValues f g result ((full f).mpr fv.1) ((full g).mpr gv.1)).mp fullStep
    obtain ⟨sf, finiteF, supportF⟩ := fv.2
    obtain ⟨sg, finiteG, supportG⟩ := gv.2
    exact (finite result).mpr ⟨(full result).mp resultFull,
      pointwise_finiteSupport E model zeroIn cart operation zeroZero ((full result).mp resultFull)
        edgeResult.2 finiteF supportF finiteG supportG⟩
  refine ⟨finiteSquare, finiteOp, finiteCart, finiteMap, ?_⟩
  intro f g result hf hg
  exact (values f g result hf hg).trans
    (fullValues f g result ((full f).mpr ((finite f).mp hf).1) ((full g).mpr ((finite g).mp hg).1))

end OAI.PartitionConsistency.InternalFiniteSupportOperations
