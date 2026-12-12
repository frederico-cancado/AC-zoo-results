import InternalFiniteCoefficientRealization
import InternalBasisCoordinateAddition
import InternalBasisCoordinateScaling
import InternalWeightedBlockAdditivity

/-! The basis coefficient bijection is linear for pointwise finite-support operations. -/

namespace OAI.PartitionConsistency.InternalBasisCoordinateIsomorphism

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionSpaces InternalFunctionVectorSpace InternalLinearBasis InternalBasisCoordinates
open InternalBasisCoordinateAddition InternalBasisCoordinateScaling InternalFiniteCoefficientRealization
open InternalPointwiseLaws InternalPointwiseOperations InternalScalarActionLaws InternalWeightedBlockAdditivity
open InternalWordFold

variable {M : Type*} (E : M → M → Prop)

private theorem step_unique (model : Models E ZF) {carrier square op a b x y : M}
    (cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2))
    (maps : Realize E ![op, square, carrier] (mapsTo 0 1 2))
    (ha : E a carrier) (hb : E b carrier)
    (hx : StepValue E op a b x) (hy : StepValue E op a b y) : x = y := by
  obtain ⟨p, pp, ep⟩ := hx
  obtain ⟨q, qp, eq⟩ := hy
  have same := orderedPair_unique E model qp pp
  subst q
  have pin := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp cart p).mpr ⟨a, b, ha, hb, pp⟩
  have on := ((realize_mapsTo E ![op, square, carrier] 0 1 2).mp maps).1
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![op, square] 0 1).mp on).2 p pin
  exact (unique x ep).trans (unique y eq).symm

private theorem function_eq_of_values (model : Models E ZF) {domain f g : M}
    (fOn : Realize E ![f, domain] (functionOn 0 1)) (gOn : Realize E ![g, domain] (functionOn 0 1))
    (same : ∀ x a b, E x domain → EdgeSpec E f x a → EdgeSpec E g x b → a = b) : f = g := by
  apply graph_eq_of_edges E model fOn gOn
  intro x y
  constructor <;> intro edge
  · obtain ⟨pair, hp, p⟩ := edge
    obtain ⟨x', hx, z, q⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fOn).1 pair hp
    have xx := (orderedPair_injective E p q).1
    have xIn : E x domain := xx.symm ▸ hx
    obtain ⟨b, gb, _⟩ := ((realize_functionOn E ![g, domain] 0 1).mp gOn).2 x xIn
    have eq := same x y b xIn ⟨pair, hp, p⟩ gb
    exact eq.symm ▸ gb
  · obtain ⟨pair, hp, p⟩ := edge
    obtain ⟨x', hx, z, q⟩ := ((realize_functionOn E ![g, domain] 0 1).mp gOn).1 pair hp
    have xx := (orderedPair_injective E p q).1
    have xIn : E x domain := xx.symm ▸ hx
    obtain ⟨a, fa, _⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fOn).2 x xIn
    have eq := same x a y xIn fa ⟨pair, hp, p⟩
    exact eq ▸ fa

/-- The canonical basis-coefficient bijection is a linear map into any
pointwise finite-support presentation on the same basis. -/
theorem basisCoefficientMap_linear (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace finiteAdd finiteAction coefficientMap : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ f, E f finiteSpace ↔ Realize E ![f, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero f support)
    (finiteAddSpec : PointwiseSpec E basis scalars finiteSpace scalarAdd finiteAdd)
    (finiteActionSpec : ActionSpec E basis scalars finiteSpace scalarMul finiteAction)
    (coeffMaps : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g) :
    LinearBetween E scalars vectors finiteSpace add finiteAdd action finiteAction coefficientMap := by
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have coeffMap := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMaps
  have graphMap (v g : M) (edge : EdgeSpec E coefficientMap v g) :
      Realize E ![g, basis, scalars] (mapsTo 0 1 2) := by
    have vIn := ((coeffSpec v g).mp edge).1
    exact ((finiteSpec g).mp (coeffMap.2 v g vIn edge)).1
  have graphOn (v g : M) (edge : EdgeSpec E coefficientMap v g) : Realize E ![g, basis] (functionOn 0 1) :=
    ((realize_mapsTo E ![g, basis, scalars] 0 1 2).mp (graphMap v g edge)).1
  have values (v g x : M) (edge : EdgeSpec E coefficientMap v g) (hx : E x basis) :
      ∃ a, EdgeSpec E g x a ∧ E a scalars := by
    obtain ⟨a, ea, _⟩ := ((realize_functionOn E ![g, basis] 0 1).mp (graphOn v g edge)).2 x hx
    exact ⟨a, ea, ((realize_mapsTo E ![g, basis, scalars] 0 1 2).mp (graphMap v g edge)).2 x a hx ea⟩
  refine ⟨coeffMaps, ?_, ?_⟩
  · intro x y z gx gy gz sum hx hy vectorSum ex ey ez finiteSum
    have gxIn := coeffMap.2 x gx hx ex
    have gyIn := coeffMap.2 y gy hy ey
    have sumOn := ((finiteAddSpec.2 gx gy sum gxIn gyIn).mp finiteSum).1
    apply function_eq_of_values E model (graphOn z gz ez) sumOn
    intro b c d hb ec ed
    obtain ⟨a, ea, ha⟩ := values x gx b ex hb
    obtain ⟨a', ea', ha'⟩ := values y gy b ey hb
    have lhs := basisCoefficientGraph_add E model omegaSpec field space setup basisSpec
      ((coeffSpec x gx).mp ex).2 ((coeffSpec y gy).mp ey).2 ((coeffSpec z gz).mp ez).2 vectorSum hb ea ea' ec
    have rhs := pointwise_value E finiteAddSpec gxIn gyIn finiteSum hb ea ea' ed
    exact step_unique E model scalarCart field.scalarLaws.addGroup.2.2.1 ha ha' lhs rhs
  · intro scalar x sx gx gs scaled hs hx vectorScale ex es finiteScale
    have gxIn := coeffMap.2 x gx hx ex
    have scaledOn := ((finiteActionSpec.2 scalar gx scaled hs gxIn).mp finiteScale).1
    apply function_eq_of_values E model (graphOn sx gs es) scaledOn
    intro b c d hb ec ed
    obtain ⟨a, ea, ha⟩ := values x gx b ex hb
    have lhs := basisCoefficientGraph_scale E model omegaSpec field space setup basisSpec hs hb
      ((coeffSpec x gx).mp ex).2 ((coeffSpec sx gs).mp es).2 vectorScale ea ec
    have rhs := action_value E finiteActionSpec hs gxIn finiteScale hb ea ed
    exact step_unique E model scalarCart field.scalarLaws.mulMap hs ha lhs rhs

private theorem step_mem {left right product carrier op a b result : M}
    (cart : Realize E ![product, left, right] (cartesian 0 1 2))
    (maps : Realize E ![op, product, carrier] (mapsTo 0 1 2))
    (ha : E a left) (hb : E b right) (step : StepValue E op a b result) : E result carrier := by
  obtain ⟨p, pair, edge⟩ := step
  exact ((realize_mapsTo E ![op, product, carrier] 0 1 2).mp maps).2 p result
    (((realize_cartesian E ![product, left, right] 0 1 2).mp cart p).mpr ⟨a, b, ha, hb, pair⟩) edge

/-- The inverse of a bijective internal linear map is linear. -/
theorem linearInverse_of_bijection (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one x xSquare xAdd xZero xProduct xAction
      y yAdd yAction f : M}
    (xSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one x xSquare xAdd xZero xProduct xAction)
    (linear : LinearBetween E scalars x y xAdd yAdd xAction yAction f)
    (inject : Realize E ![f, x, y] (injection 0 1 2))
    (surject : Realize E ![f, x, y] (surjection 0 1 2)) :
    ∃ inverse, Realize E ![inverse, y, x] (injection 0 1 2) ∧
      Realize E ![inverse, y, x] (surjection 0 1 2) ∧
      LinearBetween E scalars y x yAdd xAdd yAction xAction inverse ∧
      ∀ a b, EdgeSpec E inverse a b ↔ E a y ∧ E b x ∧ EdgeSpec E f b a := by
  obtain ⟨inverse, invInj, invSurj, inverseSpec⟩ := exists_inverse_bijection E model inject surject
  have invMaps := ((realize_injection E ![inverse, y, x] 0 1 2).mp invInj).1
  have fInj := (realize_injection E ![f, x, y] 0 1 2).mp inject
  have fOn := ((realize_mapsTo E ![f, x, y] 0 1 2).mp fInj.1).1
  have xAddCart : Realize E ![xSquare, x, x] (cartesian 0 1 2) :=
    (realize_cartesian E ![xSquare, x, x] 0 1 2).mpr
      ((realize_cartesian E ![xSquare, x] 0 1 1).mp xSpace.additiveGroup.2.1)
  have invLinear : LinearBetween E scalars y x yAdd xAdd yAction xAction inverse := by
    refine ⟨invMaps, ?_, ?_⟩
    · intro a b ab ua ub uab sum ha hb step ea eb eab xSum
      have uaIn := ((inverseSpec a ua).mp ea).2.1
      have ubIn := ((inverseSpec b ub).mp eb).2.1
      have uabIn := ((inverseSpec ab uab).mp eab).2.1
      have sumIn := step_mem E xAddCart xSpace.additiveGroup.2.2.1 uaIn ubIn xSum
      obtain ⟨out, fSum, _⟩ := ((realize_functionOn E ![f, x] 0 1).mp fOn).2 sum sumIn
      have outEq := linear.2.1 ua ub sum a b out ab uaIn ubIn xSum
        ((inverseSpec a ua).mp ea).2.2 ((inverseSpec b ub).mp eb).2.2 fSum step
      have fSum' : EdgeSpec E f sum ab := outEq ▸ fSum
      exact fInj.2 uab sum ab uabIn sumIn ((inverseSpec ab uab).mp eab).2.2 fSum'
    · intro scalar a sa ua usa scaled hs ha step ea esa xScale
      have uaIn := ((inverseSpec a ua).mp ea).2.1
      have usaIn := ((inverseSpec sa usa).mp esa).2.1
      have scaledIn := step_mem E xSpace.productCart xSpace.actionMap hs uaIn xScale
      obtain ⟨out, fScaled, _⟩ := ((realize_functionOn E ![f, x] 0 1).mp fOn).2 scaled scaledIn
      have outEq := linear.2.2 scalar ua scaled a out sa hs uaIn xScale
        ((inverseSpec a ua).mp ea).2.2 fScaled step
      have fScaled' : EdgeSpec E f scaled sa := outEq ▸ fScaled
      exact fInj.2 usa scaled sa usaIn scaledIn ((inverseSpec sa usa).mp esa).2.2 fScaled'
  exact ⟨inverse, invInj, invSurj, invLinear, inverseSpec⟩

/-- An encoded basis gives an internal linear isomorphism from the vector
space to its pointwise finite-support coordinate space. -/
theorem exists_basisCoordinateLinearIsomorphism (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace finiteAdd finiteAction : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ f, E f finiteSpace ↔ Realize E ![f, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero f support)
    (finiteAddSpec : PointwiseSpec E basis scalars finiteSpace scalarAdd finiteAdd)
    (finiteActionSpec : ActionSpec E basis scalars finiteSpace scalarMul finiteAction) :
    ∃ coordinate inverse,
      Realize E ![coordinate, vectors, finiteSpace] (injection 0 1 2) ∧
      Realize E ![coordinate, vectors, finiteSpace] (surjection 0 1 2) ∧
      Realize E ![inverse, finiteSpace, vectors] (injection 0 1 2) ∧
      Realize E ![inverse, finiteSpace, vectors] (surjection 0 1 2) ∧
      LinearBetween E scalars vectors finiteSpace add finiteAdd action finiteAction coordinate ∧
      LinearBetween E scalars finiteSpace vectors finiteAdd add finiteAction action inverse ∧
      (∀ vector graph, EdgeSpec E coordinate vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
      ∀ graph vector, EdgeSpec E inverse graph vector ↔ E graph finiteSpace ∧ E vector vectors ∧
        EdgeSpec E coordinate vector graph := by
  obtain ⟨otherSpace, coordinate, otherSpec, inject, surject, coeffSpec⟩ :=
    exists_basisCoefficientBijection E model omegaSpec field space setup basisSpec
  have same : otherSpace = finiteSpace := model_extensionality E model fun f => (otherSpec f).trans (finiteSpec f).symm
  subst otherSpace
  have map := ((realize_injection E ![coordinate, vectors, finiteSpace] 0 1 2).mp inject).1
  have linear := basisCoefficientMap_linear E model omegaSpec field space setup basisSpec finiteSpec
    finiteAddSpec finiteActionSpec map coeffSpec
  obtain ⟨inverse, inverseInj, inverseSurj, inverseLinear, inverseSpec⟩ :=
    linearInverse_of_bijection E model space linear inject surject
  exact ⟨coordinate, inverse, inject, surject, inverseInj, inverseSurj, linear, inverseLinear, coeffSpec, inverseSpec⟩

/-- Composition of linear maps between internal vector spaces is linear. -/
theorem linearBetween_compose (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one x xAdd xAction
      y ySquare yAdd yZero yProduct yAction z zAdd zAction f g : M}
    (middle : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one y ySquare yAdd yZero yProduct yAction)
    (first : LinearBetween E scalars x y xAdd yAdd xAction yAction f)
    (second : LinearBetween E scalars y z yAdd zAdd yAction zAction g) :
    ∃ composite, LinearBetween E scalars x z xAdd zAdd xAction zAction composite ∧
      ∀ a c, EdgeSpec E composite a c ↔ E a x ∧ ∃ b, EdgeSpec E f a b ∧ EdgeSpec E g b c := by
  obtain ⟨composite, maps, edges⟩ := exists_composition E model first.1 second.1
  have fm := (realize_mapsTo E ![f, x, y] 0 1 2).mp first.1
  have yCart : Realize E ![ySquare, y, y] (cartesian 0 1 2) :=
    (realize_cartesian E ![ySquare, y, y] 0 1 2).mpr
      ((realize_cartesian E ![ySquare, y] 0 1 1).mp middle.additiveGroup.2.1)
  refine ⟨composite, ⟨maps, ?_, ?_⟩, edges⟩
  · intro a b ab za zb zab zsum ha hb xSum ea eb eab zSum
    obtain ⟨_, ya, fa, ga⟩ := (edges a za).mp ea
    obtain ⟨_, yb, fb, gb⟩ := (edges b zb).mp eb
    obtain ⟨hab, yab, fab, gab⟩ := (edges ab zab).mp eab
    have yaIn := fm.2 a ya ha fa
    have ybIn := fm.2 b yb hb fb
    obtain ⟨ysum, ⟨_, ySum⟩, _⟩ := existsUnique_stepValue E model yCart middle.additiveGroup.2.2.1 yaIn ybIn
    have eqY := first.2.1 a b ab ya yb yab ysum ha hb xSum fa fb fab ySum
    subst yab
    exact second.2.1 ya yb ysum za zb zab zsum yaIn ybIn ySum ga gb gab zSum
  · intro scalar a sa za zsa zscaled hs ha xScale ea esa zScale
    obtain ⟨_, ya, fa, ga⟩ := (edges a za).mp ea
    obtain ⟨_, ysa, fsa, gsa⟩ := (edges sa zsa).mp esa
    have yaIn := fm.2 a ya ha fa
    obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model scalar ya
    have pairIn := ((realize_cartesian E ![yProduct, scalars, y] 0 1 2).mp middle.productCart pair).mpr
      ⟨scalar, ya, hs, yaIn, pairSpec⟩
    have actionOn := ((realize_mapsTo E ![yAction, yProduct, y] 0 1 2).mp middle.actionMap).1
    obtain ⟨yscaled, actionEdge, _⟩ := ((realize_functionOn E ![yAction, yProduct] 0 1).mp actionOn).2 pair pairIn
    have yScale : StepValue E yAction scalar ya yscaled := ⟨pair, pairSpec, actionEdge⟩
    have eqY := first.2.2 scalar a sa ya ysa yscaled hs ha xScale fa fsa yScale
    subst ysa
    exact second.2.2 scalar ya yscaled za zsa zscaled hs yaIn yScale ga gsa zScale

#print axioms basisCoefficientMap_linear
#print axioms linearInverse_of_bijection
#print axioms exists_basisCoordinateLinearIsomorphism
#print axioms linearBetween_compose

end OAI.PartitionConsistency.InternalBasisCoordinateIsomorphism
