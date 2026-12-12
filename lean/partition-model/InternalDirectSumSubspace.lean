import InternalVectorValuedDirectSum
import InternalSubspaceCosets

/-! Internal finitely supported functions into a subspace form a subspace. -/

namespace OAI.PartitionConsistency.InternalDirectSumSubspace

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalWordFold InternalGroupTable InternalPointwiseLaws
open InternalPointwiseInverses InternalFunctionVectorSpace InternalSubspaceCosets
open InternalHeterogeneousActionLaws

variable {M : Type*} (E : M → M → Prop)

/-- Construct the direct sum over an internal subspace, retaining the full
pointwise characterization and the subspace closure operations. -/
theorem exists_directSumSubspace (model : Models E ZF)
    {domain scalars scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction subspace
      vectors square addOp z product action : M}
    (baseSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction)
    (sub : SubspaceClosure E scalars base baseAdd baseZero baseAction subspace)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      vectors square addOp z product action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, base] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain baseZero f support)
    (zeroValues : ∀ x y, EdgeSpec E z x y ↔ E x domain ∧ y = baseZero)
    (addSpec : PointwiseSpec E domain base vectors baseAdd addOp)
    (actionSpec : HeterogeneousActionSpec E domain scalars base vectors baseAction action) :
    ∃ directSubspace,
      SubspaceClosure E scalars vectors addOp z action directSubspace ∧
      ∀ f, E f directSubspace ↔ Realize E ![f, domain, subspace] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain baseZero f support := by
  obtain ⟨directSubspace, ds⟩ := exists_finitelySupportedSpace E model domain subspace baseZero
  have subsetMap (f : M) (fm : Realize E ![f, domain, subspace] (mapsTo 0 1 2)) :
      Realize E ![f, domain, base] (mapsTo 0 1 2) := by
    have info := (realize_mapsTo E ![f, domain, subspace] 0 1 2).mp fm
    exact (realize_mapsTo E ![f, domain, base] 0 1 2).mpr
      ⟨info.1, fun x y hx edge => sub.subset y (info.2 x y hx edge)⟩
  have subset (f : M) (hf : E f directSubspace) : E f vectors := by
    obtain ⟨fm, support⟩ := (ds f).mp hf
    exact (finite f).mpr ⟨subsetMap f fm, support⟩
  have mem_of_values (f : M) (hf : E f vectors)
      (values : ∀ x y, E x domain → EdgeSpec E f x y → E y subspace) : E f directSubspace := by
    obtain ⟨fm, support⟩ := (finite f).mp hf
    exact (ds f).mpr ⟨(realize_mapsTo E ![f, domain, subspace] 0 1 2).mpr
      ⟨((realize_mapsTo E ![f, domain, base] 0 1 2).mp fm).1, values⟩, support⟩
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  have addOutput (f g result : M) (hf : E f vectors) (hg : E g vectors)
      (step : StepValue E addOp f g result) : E result vectors := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![square, vectors, vectors] 0 1 2).mp addCart pair).mpr
      ⟨f, g, hf, hg, ordered⟩
    exact ((realize_mapsTo E ![addOp, square, vectors] 0 1 2).mp space.additiveGroup.2.2.1).2 pair result hp edge
  have actionOutput (a f result : M) (ha : E a scalars) (hf : E f vectors)
      (step : StepValue E action a f result) : E result vectors := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
      ⟨a, f, ha, hf, ordered⟩
    exact ((realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap).2 pair result hp edge
  refine ⟨directSubspace, ?_, ds⟩
  refine ⟨subset, ?_, ?_, ?_, ?_⟩
  · apply mem_of_values z space.additiveGroup.1
    intro x y hx edge
    have eq := ((zeroValues x y).mp edge).2
    exact eq.symm ▸ sub.zeroIn
  · intro f g result hf hg step
    have fv := subset f hf
    have gv := subset g hg
    apply mem_of_values result (addOutput f g result fv gv step)
    intro x y hx edge
    obtain ⟨_, a, b, fa, gb, baseStep⟩ := ((addSpec.2 f g result fv gv).mp step).2 x y |>.mp edge
    have fm := (realize_mapsTo E ![f, domain, subspace] 0 1 2).mp ((ds f).mp hf).1
    have gm := (realize_mapsTo E ![g, domain, subspace] 0 1 2).mp ((ds g).mp hg).1
    exact sub.addClosed a b y (fm.2 x a hx fa) (gm.2 x b hx gb) baseStep
  · intro f hf
    obtain ⟨fm, support, fs, ss⟩ := (ds f).mp hf
    obtain ⟨inv, im, iv, isupport, ifinite, ispec⟩ :=
      exists_pointwiseInverse E model baseSpace.additiveGroup (subsetMap f fm) fs ss
    have invV : E inv vectors := (finite inv).mpr ⟨im, isupport, ifinite, ispec⟩
    have invSub : E inv directSubspace := by
      apply mem_of_values inv invV
      intro x y hx edge
      obtain ⟨_, hy, a, fa, ay, _⟩ := (iv x y).mp edge
      have fm' := (realize_mapsTo E ![f, domain, subspace] 0 1 2).mp fm
      have haSub := fm'.2 x a hx fa
      obtain ⟨b, hbSub, _, ba⟩ := sub.inverseClosed a haSub
      have eq := scalar_inverse_unique E baseSpace.additiveGroup (sub.subset a haSub)
        hy (sub.subset b hbSub) ay ba
      exact eq.symm ▸ hbSub
    have equations := pointwise_inverse_equations E model baseSpace.additiveGroup addSpec
      space.additiveGroup.1 (subset f hf) invV zeroValues iv
    exact ⟨inv, invSub, equations⟩
  · intro a f result ha hf step
    have fv := subset f hf
    apply mem_of_values result (actionOutput a f result ha fv step)
    intro x y hx edge
    obtain ⟨_, b, fb, baseStep⟩ := ((actionSpec.2 a f result ha fv).mp step).2 x y |>.mp edge
    have fm := (realize_mapsTo E ![f, domain, subspace] 0 1 2).mp ((ds f).mp hf).1
    exact sub.scaleClosed a b y ha (fm.2 x b hx fb) baseStep

end OAI.PartitionConsistency.InternalDirectSumSubspace
