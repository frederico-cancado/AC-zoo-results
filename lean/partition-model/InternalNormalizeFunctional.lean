import InternalBasisCoordinateScaling
import InternalFiniteFoldScaling
import InternalFixedFieldBasis
import InternalFunctionalDecomposition

/-! Normalize an internal linear functional at a nonzero value. -/

namespace OAI.PartitionConsistency.InternalNormalizeFunctional

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionVectorSpace InternalFields InternalAdditiveFunctional
open InternalFiniteFoldScaling InternalBasisCoordinateScaling InternalFixedFieldBasis
open InternalFunctionalDecomposition InternalLinearBasis InternalSubspaceCosets

variable {M : Type*} (E : M → M → Prop)

/-- Scaling the values of an internal linear functional by a field element
produces another internal linear functional. -/
theorem exists_scaledScalarFunctional (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action hom factor : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (_space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (functional : AdditiveFunctional E vectors scalars add scalarAdd hom)
    (scalePreserves : ∀ scalar x y a b, E scalar scalars → E x vectors → StepValue E action scalar x y →
      EdgeSpec E hom x a → EdgeSpec E hom y b → StepValue E scalarMul scalar a b)
    (factorIn : E factor scalars) :
    ∃ scaled, AdditiveFunctional E vectors scalars add scalarAdd scaled ∧
      (∀ scalar x y a b, E scalar scalars → E x vectors → StepValue E action scalar x y →
        EdgeSpec E scaled x a → EdgeSpec E scaled y b → StepValue E scalarMul scalar a b) ∧
      (∀ x b, EdgeSpec E scaled x b ↔ E x vectors ∧ ∃ a, EdgeSpec E hom x a ∧ StepValue E scalarMul factor a b) := by
  obtain ⟨multiplier, multiplierFunctional, multiplierEdges⟩ :=
    exists_scalarMultiplier E model field.scalarLaws factorIn
  obtain ⟨scaled, scaledMap, scaledEdges⟩ := exists_composition E model functional.1 multiplierFunctional.1
  have homInfo := (realize_mapsTo E ![hom, vectors, scalars] 0 1 2).mp functional.1
  have multiplierInfo := (realize_mapsTo E ![multiplier, scalars, scalars] 0 1 2).mp multiplierFunctional.1
  have scaledInfo := (realize_mapsTo E ![scaled, vectors, scalars] 0 1 2).mp scaledMap
  have valueSpec (x b : M) : EdgeSpec E scaled x b ↔ E x vectors ∧
      ∃ a, EdgeSpec E hom x a ∧ StepValue E scalarMul factor a b := by
    rw [scaledEdges x b]
    constructor
    · rintro ⟨hx, a, ha, image⟩
      exact ⟨hx, a, ha, ((multiplierEdges a b).mp image).2⟩
    · rintro ⟨hx, a, ha, step⟩
      exact ⟨hx, a, ha, (multiplierEdges a b).mpr ⟨homInfo.2 x a hx ha, step⟩⟩
  have scalarGroup := field.scalarLaws.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have outMem (x y out : M) (hx : E x scalars) (hy : E y scalars) (step : StepValue E scalarAdd x y out) : E out scalars := by
    obtain ⟨p, pair, edge⟩ := step
    have hp := ((realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mp scalarCart p).mpr ⟨x, y, hx, hy, pair⟩
    exact ((realize_mapsTo E ![scalarAdd, scalarSquare, scalars] 0 1 2).mp scalarGroup.2.2.1).2 p out hp edge
  have addProof : AdditiveFunctional E vectors scalars add scalarAdd scaled := by
    refine ⟨scaledMap, ?_⟩
    intro x y z ax ay az s hx hy addXY ex ey ez addImages
    obtain ⟨_, fx, hfx, max⟩ := (scaledEdges x ax).mp ex
    obtain ⟨_, fy, hfy, may⟩ := (scaledEdges y ay).mp ey
    obtain ⟨hz, fz, hfz, maz⟩ := (scaledEdges z az).mp ez
    have fxIn := homInfo.2 x fx hx hfx
    have fyIn := homInfo.2 y fy hy hfy
    obtain ⟨sum, ⟨sumIn, sumStep⟩, _⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 fxIn fyIn
    have eqF := functional.2 x y z fx fy fz sum hx hy addXY hfx hfy hfz sumStep
    subst fz
    exact multiplierFunctional.2 fx fy sum ax ay az s fxIn fyIn sumStep max may maz addImages
  refine ⟨scaled, addProof, ?_, valueSpec⟩
  intro scalar x y a b scalarIn xIn actionStep ex ey
  obtain ⟨_, fx, hfx, factorFx⟩ := (valueSpec x a).mp ex
  obtain ⟨yIn, fy, hfy, factorFy⟩ := (valueSpec y b).mp ey
  have fxIn := homInfo.2 x fx xIn hfx
  have fyIn := homInfo.2 y fy yIn hfy
  have aIn := scaledInfo.2 x a xIn ex
  have bIn := scaledInfo.2 y b yIn ey
  have scalarFx := scalePreserves scalar x y fx fy scalarIn xIn actionStep hfx hfy
  obtain ⟨sf, ⟨sfIn, sfStep⟩, _⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap scalarIn factorIn
  obtain ⟨fs, ⟨fsIn, fsStep⟩, _⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap factorIn scalarIn
  have eqSF := field.mulComm scalar factor sf fs scalarIn factorIn sfStep fsStep
  subst fs
  obtain ⟨middle, ⟨middleIn, middleStep⟩, _⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap sfIn fxIn
  obtain ⟨result, ⟨resultIn, resultStep⟩, _⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap scalarIn aIn
  have leftAssoc := field.scalarLaws.mulAssoc scalar factor fx sf a middle result scalarIn factorIn fxIn sfStep factorFx middleStep resultStep
  have rightAssoc := field.scalarLaws.mulAssoc factor scalar fx sf fy middle b factorIn scalarIn fxIn fsStep scalarFx middleStep factorFy
  have eq := leftAssoc.symm.trans rightAssoc
  exact eq ▸ resultStep

/-- An encoded basis yields a normalized linear separator for each
nonzero vector. -/
theorem basis_normalized_point_separation (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval point : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : InternalLinearBasis.CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : InternalLinearBasis.BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (pointIn : E point vectors) (nonzero : point ≠ zero) :
    ∃ separator, AdditiveFunctional E vectors scalars add scalarAdd separator ∧
      (∀ scalar x y a b, E scalar scalars → E x vectors → StepValue E action scalar x y →
        EdgeSpec E separator x a → EdgeSpec E separator y b → StepValue E scalarMul scalar a b) ∧
      EdgeSpec E separator point one := by
  obtain ⟨functional, value, additive, scalarPreserves, edge, ne⟩ :=
    basis_linear_nonzero_separation E model omegaSpec field space setup basisSpec pointIn nonzero
  have info := (realize_mapsTo E ![functional, vectors, scalars] 0 1 2).mp additive.1
  have valueIn := info.2 point value pointIn edge
  obtain ⟨inverse, inverseIn, valueInverse⟩ := field.inverse value valueIn ne
  have group := field.scalarLaws.addGroup
  have cart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp group.2.1)
  obtain ⟨reversed, ⟨_, inverseValue⟩, _⟩ :=
    existsUnique_stepValue E model cart field.scalarLaws.mulMap inverseIn valueIn
  have eq := field.mulComm value inverse one reversed valueIn inverseIn valueInverse inverseValue
  have inverseOne : StepValue E scalarMul inverse value one := eq.symm ▸ inverseValue
  obtain ⟨separator, separatorAdd, separatorScale, separatorEdges⟩ :=
    exists_scaledScalarFunctional E model field space additive scalarPreserves inverseIn
  have separatorOne := (separatorEdges point one).mpr ⟨pointIn, value, edge, inverseOne⟩
  exact ⟨separator, separatorAdd, separatorScale, separatorOne⟩

/-- The fixed-field basis hypothesis supplies a normalized separator
for every nonzero vector of every internal vector space over the field. -/
theorem bases_normalized_point_separation (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action point : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (pointIn : E point vectors) (nonzero : point ≠ zero) :
    ∃ separator, AdditiveFunctional E vectors scalars add scalarAdd separator ∧
      (∀ scalar x y a b, E scalar scalars → E x vectors → StepValue E action scalar x y →
        EdgeSpec E separator x a → EdgeSpec E separator y b → StepValue E scalarMul scalar a b) ∧
      EdgeSpec E separator point one := by
  obtain ⟨w, wInd, wLeast⟩ := exists_omega E model
  have omegaSpec : Realize E ![w] (omega 0) := (realize_omega E ![w] 0).mpr ⟨wInd, wLeast⟩
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨alphabet, evalProduct, eval, setup⟩ := exists_combinationSetup E model
    space.productCart space.actionMap addCart space.additiveGroup.2.2.1
  obtain ⟨basis, basisSpec⟩ := bases vectors square add zero product action alphabet evalProduct eval w omegaSpec space setup
  exact basis_normalized_point_separation E model omegaSpec field space setup basisSpec pointIn nonzero

/-- Under the fixed-field basis hypothesis every scalar linear functional
on an internal subspace extends to the ambient vector space. -/
theorem scalarFunctional_extension_of_bases (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action subspace hom : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (functional : AdditiveFunctional E subspace scalars add scalarAdd hom)
    (scalePreserves : ∀ scalar x z value result, E scalar scalars → E x subspace →
      StepValue E action scalar x z → EdgeSpec E hom x value → EdgeSpec E hom z result → StepValue E scalarMul scalar value result) :
    ∃ extension, AdditiveFunctional E vectors scalars add scalarAdd extension ∧
      (∀ scalar x z value result, E scalar scalars → E x vectors → StepValue E action scalar x z →
        EdgeSpec E extension x value → EdgeSpec E extension z result → StepValue E scalarMul scalar value result) ∧
      ∀ x value, E x subspace → EdgeSpec E hom x value → EdgeSpec E extension x value := by
  apply scalarFunctional_extension_of_point_separation E model field space sub functional scalePreserves
  intro quotient qSquare qAdd qZero qProduct qAction point qSpace pointIn nonzero
  exact bases_normalized_point_separation E model field bases qSpace pointIn nonzero

#print axioms scalarFunctional_extension_of_bases
#print axioms bases_normalized_point_separation

#print axioms basis_normalized_point_separation

#print axioms exists_scaledScalarFunctional

end OAI.PartitionConsistency.InternalNormalizeFunctional
