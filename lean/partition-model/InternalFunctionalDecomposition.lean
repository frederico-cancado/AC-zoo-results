import InternalFunctionalKernel

/-! Decomposition relative to a normalized internal functional. -/

namespace OAI.PartitionConsistency.InternalFunctionalDecomposition

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionVectorSpace InternalFields
open InternalSubspaceCosets InternalAdditiveFunctional InternalFunctionalKernel InternalQuotientModuleLaws

variable {M : Type*} (E : M → M → Prop)

/-- If a functional sends `witness` to one, every vector in its domain is
the sum of a kernel vector and its functional value times `witness`. -/
theorem functional_decomposition (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action subspace hom witness x value : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (functional : AdditiveFunctional E subspace scalars add scalarAdd hom)
    (scalePreserves : ∀ scalar x z value result, E scalar scalars → E x subspace →
      StepValue E action scalar x z → EdgeSpec E hom x value → EdgeSpec E hom z result →
      StepValue E scalarMul scalar value result)
    (witnessIn : E witness subspace) (witnessOne : EdgeSpec E hom witness one)
    (xIn : E x subspace) (xValue : EdgeSpec E hom x value) :
    ∃ scaled difference, E scaled subspace ∧ E difference subspace ∧
      StepValue E action value witness scaled ∧ StepValue E add difference scaled x ∧
      EdgeSpec E hom difference scalarZero := by
  obtain ⟨kernel, kernelSpec, kernelClosed⟩ := exists_functionalKernel E model field space sub functional scalePreserves
  have zeroEdge := ((kernelSpec zero).mp kernelClosed.zeroIn).2
  have scalarGroup := field.scalarLaws.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have vectorCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  have hm := (realize_mapsTo E ![hom, subspace, scalars] 0 1 2).mp functional.1
  have valueIn := hm.2 x value xIn xValue
  have homValue (z : M) (hz : E z subspace) : ∃ image, E image scalars ∧ EdgeSpec E hom z image := by
    obtain ⟨image, edge, _⟩ := ((realize_functionOn E ![hom, subspace] 0 1).mp hm.1).2 z hz
    exact ⟨image, hm.2 z image hz edge, edge⟩
  obtain ⟨pair, ordered⟩ := orderedPair_exists E model value witness
  have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
    ⟨value, witness, valueIn, sub.subset witness witnessIn, ordered⟩
  have am := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  obtain ⟨scaled, scaleEdge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp am.1).2 pair pairIn
  have scaleStep : StepValue E action value witness scaled := ⟨pair, ordered, scaleEdge⟩
  have scaledW := sub.scaleClosed value witness scaled valueIn witnessIn scaleStep
  obtain ⟨scaledImage, scaledImageIn, scaledImageEdge⟩ := homValue scaled scaledW
  have scaledScalar := scalePreserves value witness scaled one scaledImage valueIn witnessIn scaleStep witnessOne scaledImageEdge
  have scaledEq := field.mulComm value one scaledImage value valueIn field.scalarLaws.oneIn
    scaledScalar (field.scalarLaws.mulUnit value valueIn)
  have scaledValue : EdgeSpec E hom scaled value := scaledEq ▸ scaledImageEdge
  obtain ⟨inverse, inverseW, scaledInv, invScaled⟩ := sub.inverseClosed scaled scaledW
  have inverseIn := sub.subset inverse inverseW
  obtain ⟨inverseImage, inverseImageIn, inverseImageEdge⟩ := homValue inverse inverseW
  obtain ⟨sum, ⟨_, sumStep⟩, _⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 inverseImageIn valueIn
  have sumZero := functional.2 inverse scaled zero inverseImage value scalarZero sum inverseW scaledW
    invScaled inverseImageEdge scaledValue zeroEdge sumStep
  have sumStepZero : StepValue E scalarAdd inverseImage value scalarZero := sumZero.symm ▸ sumStep
  obtain ⟨sum', ⟨_, sumStep'⟩, _⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 valueIn inverseImageIn
  have commEq := field.scalarLaws.addComm inverseImage value scalarZero sum' inverseImageIn valueIn sumStepZero sumStep'
  have reverseZero : StepValue E scalarAdd value inverseImage scalarZero := commEq.symm ▸ sumStep'
  obtain ⟨difference, ⟨differenceIn, diffStep⟩, _⟩ :=
    existsUnique_stepValue E model vectorCart space.additiveGroup.2.2.1 (sub.subset x xIn) inverseIn
  have differenceW := sub.addClosed x inverse difference xIn inverseW diffStep
  obtain ⟨differenceImage, _, differenceEdge⟩ := homValue difference differenceW
  have differenceZero := functional.2 x inverse difference value inverseImage differenceImage scalarZero xIn inverseW
    diffStep xValue inverseImageEdge differenceEdge reverseZero
  have diffZeroEdge : EdgeSpec E hom difference scalarZero := differenceZero ▸ differenceEdge
  obtain ⟨out, ⟨_, outStep⟩, _⟩ :=
    existsUnique_stepValue E model vectorCart space.additiveGroup.2.2.1 differenceIn (sub.subset scaled scaledW)
  have outEq := space.additiveGroup.2.2.2.1 x inverse scaled difference zero out x
    (sub.subset x xIn) inverseIn (sub.subset scaled scaledW) diffStep invScaled outStep
    (space.additiveGroup.2.2.2.2.1 x (sub.subset x xIn)).2
  exact ⟨scaled, difference, scaledW, differenceW, scaleStep, outEq ▸ outStep, diffZeroEdge⟩

/-- In the quotient by the kernel, the image of a subspace vector is its
functional value times the image of a normalized witness. -/
theorem functional_quotient_relation (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action subspace hom witness
      quotient projection qSquare qAdd qZero qProduct qAction qWitness : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (functional : AdditiveFunctional E subspace scalars add scalarAdd hom)
    (scalePreserves : ∀ scalar x z value result, E scalar scalars → E x subspace →
      StepValue E action scalar x z → EdgeSpec E hom x value → EdgeSpec E hom z result →
      StepValue E scalarMul scalar value result)
    (qSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one quotient qSquare qAdd qZero qProduct qAction)
    (projectionMap : Realize E ![projection, vectors, quotient] (mapsTo 0 1 2))
    (zeroClass : ∀ x cx, E x vectors → EdgeSpec E projection x cx →
      (cx = qZero ↔ E x subspace ∧ EdgeSpec E hom x scalarZero))
    (addPreserves : ∀ x y z cx cy cz, E x vectors → E y vectors → EdgeSpec E projection x cx → EdgeSpec E projection y cy →
      EdgeSpec E projection z cz → StepValue E add x y z → StepValue E qAdd cx cy cz)
    (actionPreserves : ∀ scalar x z cx cz, E scalar scalars → E x vectors → EdgeSpec E projection x cx → EdgeSpec E projection z cz →
      StepValue E action scalar x z → StepValue E qAction scalar cx cz)
    (witnessIn : E witness subspace) (witnessOne : EdgeSpec E hom witness one)
    (witnessEdge : EdgeSpec E projection witness qWitness) :
    qWitness ≠ qZero ∧ ∀ x value qx, E x subspace → EdgeSpec E hom x value → EdgeSpec E projection x qx →
      StepValue E qAction value qWitness qx := by
  have pm := (realize_mapsTo E ![projection, vectors, quotient] 0 1 2).mp projectionMap
  have hm := (realize_mapsTo E ![hom, subspace, scalars] 0 1 2).mp functional.1
  have witnessV := sub.subset witness witnessIn
  have qWitnessIn := pm.2 witness qWitness witnessV witnessEdge
  constructor
  · intro equal
    have witnessZero := ((zeroClass witness qWitness witnessV witnessEdge).mp equal).2
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![hom, subspace] 0 1).mp hm.1).2 witness witnessIn
    have oneEq := (unique one witnessOne).trans (unique scalarZero witnessZero).symm
    exact field.distinct oneEq.symm
  · intro x value qx xIn xValue qxEdge
    obtain ⟨scaled, difference, scaledW, differenceW, scaleStep, diffScaled, diffZero⟩ :=
      functional_decomposition E model field space sub functional scalePreserves witnessIn witnessOne xIn xValue
    have scaledIn := sub.subset scaled scaledW
    have differenceIn := sub.subset difference differenceW
    obtain ⟨qScaled, qScaledEdge, _⟩ := ((realize_functionOn E ![projection, vectors] 0 1).mp pm.1).2 scaled scaledIn
    obtain ⟨qDifference, qDifferenceEdge, _⟩ := ((realize_functionOn E ![projection, vectors] 0 1).mp pm.1).2 difference differenceIn
    have qScaledIn := pm.2 scaled qScaled scaledIn qScaledEdge
    have qDifferenceZero := (zeroClass difference qDifference differenceIn qDifferenceEdge).mpr ⟨differenceW, diffZero⟩
    subst qDifference
    have qSum := addPreserves difference scaled x qZero qScaled qx differenceIn scaledIn qDifferenceEdge qScaledEdge qxEdge diffScaled
    have qUnit := (qSpace.additiveGroup.2.2.2.2.1 qScaled qScaledIn).1
    have qAddGraph := ((realize_mapsTo E ![qAdd, qSquare, quotient] 0 1 2).mp qSpace.additiveGroup.2.2.1).1
    have equal : qx = qScaled := operation_value_unique E model qAddGraph qSum qUnit
    have valueIn := hm.2 x value xIn xValue
    have qScale := actionPreserves value witness scaled qWitness qScaled valueIn witnessV witnessEdge qScaledEdge scaleStep
    exact equal.symm ▸ qScale

/-- A normalized scalar functional on the kernel quotient composes with the
projection to extend the original functional. -/
theorem functional_extends_of_quotient_separator (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action subspace hom witness
      quotient projection qSquare qAdd qZero qProduct qAction qWitness separator : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (functional : AdditiveFunctional E subspace scalars add scalarAdd hom)
    (scalePreserves : ∀ scalar x z value result, E scalar scalars → E x subspace →
      StepValue E action scalar x z → EdgeSpec E hom x value → EdgeSpec E hom z result → StepValue E scalarMul scalar value result)
    (qSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one quotient qSquare qAdd qZero qProduct qAction)
    (projectionMap : Realize E ![projection, vectors, quotient] (mapsTo 0 1 2))
    (zeroClass : ∀ x cx, E x vectors → EdgeSpec E projection x cx →
      (cx = qZero ↔ E x subspace ∧ EdgeSpec E hom x scalarZero))
    (addPreserves : ∀ x y z cx cy cz, E x vectors → E y vectors → EdgeSpec E projection x cx → EdgeSpec E projection y cy →
      EdgeSpec E projection z cz → StepValue E add x y z → StepValue E qAdd cx cy cz)
    (actionPreserves : ∀ scalar x z cx cz, E scalar scalars → E x vectors → EdgeSpec E projection x cx → EdgeSpec E projection z cz →
      StepValue E action scalar x z → StepValue E qAction scalar cx cz)
    (witnessIn : E witness subspace) (witnessOne : EdgeSpec E hom witness one)
    (witnessEdge : EdgeSpec E projection witness qWitness)
    (separatorAdd : AdditiveFunctional E quotient scalars qAdd scalarAdd separator)
    (separatorScale : ∀ scalar x z value result, E scalar scalars → E x quotient →
      StepValue E qAction scalar x z → EdgeSpec E separator x value → EdgeSpec E separator z result →
      StepValue E scalarMul scalar value result)
    (separatorOne : EdgeSpec E separator qWitness one) :
    ∃ extension, AdditiveFunctional E vectors scalars add scalarAdd extension ∧
      (∀ scalar x z value result, E scalar scalars → E x vectors → StepValue E action scalar x z →
        EdgeSpec E extension x value → EdgeSpec E extension z result → StepValue E scalarMul scalar value result) ∧
      ∀ x value, E x subspace → EdgeSpec E hom x value → EdgeSpec E extension x value := by
  obtain ⟨extension, extensionMap, extensionEdges⟩ := exists_composition E model projectionMap separatorAdd.1
  have pm := (realize_mapsTo E ![projection, vectors, quotient] 0 1 2).mp projectionMap
  have sm := (realize_mapsTo E ![separator, quotient, scalars] 0 1 2).mp separatorAdd.1
  have qRelation := (functional_quotient_relation E model field space sub functional scalePreserves qSpace projectionMap
    zeroClass addPreserves actionPreserves witnessIn witnessOne witnessEdge).2
  have addLaw : AdditiveFunctional E vectors scalars add scalarAdd extension := by
    refine ⟨extensionMap, ?_⟩
    intro x y z vx vy vz sum hx hy sourceStep ex ey ez scalarStep
    obtain ⟨_, qx, px, sx⟩ := (extensionEdges x vx).mp ex
    obtain ⟨_, qy, py, sy⟩ := (extensionEdges y vy).mp ey
    obtain ⟨hz, qz, pz, sz⟩ := (extensionEdges z vz).mp ez
    have qxIn := pm.2 x qx hx px
    have qyIn := pm.2 y qy hy py
    have qStep := addPreserves x y z qx qy qz hx hy px py pz sourceStep
    exact separatorAdd.2 qx qy qz vx vy vz sum qxIn qyIn qStep sx sy sz scalarStep
  have scaleLaw : ∀ scalar x z value result, E scalar scalars → E x vectors → StepValue E action scalar x z →
      EdgeSpec E extension x value → EdgeSpec E extension z result → StepValue E scalarMul scalar value result := by
    intro scalar x z value result hs hx sourceStep ex ez
    obtain ⟨_, qx, px, sx⟩ := (extensionEdges x value).mp ex
    obtain ⟨_, qz, pz, sz⟩ := (extensionEdges z result).mp ez
    have qxIn := pm.2 x qx hx px
    exact separatorScale scalar qx qz value result hs qxIn
      (actionPreserves scalar x z qx qz hs hx px pz sourceStep) sx sz
  refine ⟨extension, addLaw, scaleLaw, ?_⟩
  intro x value hx edge
  have xV := sub.subset x hx
  obtain ⟨qx, qxEdge, _⟩ := ((realize_functionOn E ![projection, vectors] 0 1).mp pm.1).2 x xV
  have qxIn := pm.2 x qx xV qxEdge
  obtain ⟨result, resultEdge, _⟩ := ((realize_functionOn E ![separator, quotient] 0 1).mp sm.1).2 qx qxIn
  have resultIn := sm.2 qx result qxIn resultEdge
  have hm := (realize_mapsTo E ![hom, subspace, scalars] 0 1 2).mp functional.1
  have valueIn := hm.2 x value hx edge
  have qWitnessIn := pm.2 witness qWitness (sub.subset witness witnessIn) witnessEdge
  have scalarStep := separatorScale value qWitness qx one result valueIn qWitnessIn
    (qRelation x value qx hx edge qxEdge) separatorOne resultEdge
  have same := field.mulComm value one result value valueIn field.scalarLaws.oneIn
    scalarStep (field.scalarLaws.mulUnit value valueIn)
  have separatorValue : EdgeSpec E separator qx value := same ▸ resultEdge
  exact (extensionEdges x value).mpr ⟨xV, qx, qxEdge, separatorValue⟩

/-- Point separation on internal vector spaces extends a normalized scalar
functional from a closed subspace to the ambient space. -/
theorem functional_extends_of_point_separation (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action subspace hom witness : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (functional : AdditiveFunctional E subspace scalars add scalarAdd hom)
    (scalePreserves : ∀ scalar x z value result, E scalar scalars → E x subspace →
      StepValue E action scalar x z → EdgeSpec E hom x value → EdgeSpec E hom z result → StepValue E scalarMul scalar value result)
    (witnessIn : E witness subspace) (witnessOne : EdgeSpec E hom witness one)
    (separates : ∀ quotient qSquare qAdd qZero qProduct qAction point,
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one quotient qSquare qAdd qZero qProduct qAction →
      E point quotient → point ≠ qZero → ∃ separator,
        AdditiveFunctional E quotient scalars qAdd scalarAdd separator ∧
        (∀ scalar x z value result, E scalar scalars → E x quotient → StepValue E qAction scalar x z →
          EdgeSpec E separator x value → EdgeSpec E separator z result → StepValue E scalarMul scalar value result) ∧
        EdgeSpec E separator point one) :
    ∃ extension, AdditiveFunctional E vectors scalars add scalarAdd extension ∧
      (∀ scalar x z value result, E scalar scalars → E x vectors → StepValue E action scalar x z →
        EdgeSpec E extension x value → EdgeSpec E extension z result → StepValue E scalarMul scalar value result) ∧
      ∀ x value, E x subspace → EdgeSpec E hom x value → EdgeSpec E extension x value := by
  obtain ⟨kernel, quotient, projection, qSquare, qAdd, qZero, qProduct, qAction, _, surj, qSpace, _,
    zeroClass, addPreserves, actionPreserves⟩ :=
      exists_functionalKernelQuotient E model field space sub functional scalePreserves
  have projectionMap := ((realize_surjection E ![projection, vectors, quotient] 0 1 2).mp surj).1
  have pm := (realize_mapsTo E ![projection, vectors, quotient] 0 1 2).mp projectionMap
  have witnessV := sub.subset witness witnessIn
  obtain ⟨qWitness, witnessEdge, _⟩ := ((realize_functionOn E ![projection, vectors] 0 1).mp pm.1).2 witness witnessV
  have qWitnessIn := pm.2 witness qWitness witnessV witnessEdge
  have qWitnessNonzero := (functional_quotient_relation E model field space sub functional scalePreserves qSpace projectionMap
    zeroClass addPreserves actionPreserves witnessIn witnessOne witnessEdge).1
  obtain ⟨separator, separatorAdd, separatorScale, separatorOne⟩ :=
    separates quotient qSquare qAdd qZero qProduct qAction qWitness qSpace qWitnessIn qWitnessNonzero
  exact functional_extends_of_quotient_separator E model field space sub functional scalePreserves qSpace projectionMap
    zeroClass addPreserves actionPreserves witnessIn witnessOne witnessEdge separatorAdd separatorScale separatorOne

/-- A nonzero scalar value can be normalized to one inside the subspace. -/
theorem functional_normalized_witness (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action subspace hom x value : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (functional : AdditiveFunctional E subspace scalars add scalarAdd hom)
    (scalePreserves : ∀ scalar x z value result, E scalar scalars → E x subspace →
      StepValue E action scalar x z → EdgeSpec E hom x value → EdgeSpec E hom z result → StepValue E scalarMul scalar value result)
    (hx : E x subspace) (edge : EdgeSpec E hom x value) (nonzero : value ≠ scalarZero) :
    ∃ witness, E witness subspace ∧ EdgeSpec E hom witness one := by
  have hm := (realize_mapsTo E ![hom, subspace, scalars] 0 1 2).mp functional.1
  have valueIn := hm.2 x value hx edge
  obtain ⟨inverse, inverseIn, mulStep⟩ := field.inverse value valueIn nonzero
  obtain ⟨pair, ordered⟩ := orderedPair_exists E model inverse x
  have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
    ⟨inverse, x, inverseIn, sub.subset x hx, ordered⟩
  have actionMap := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  obtain ⟨witness, actionEdge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionMap.1).2 pair pairIn
  have actionStep : StepValue E action inverse x witness := ⟨pair, ordered, actionEdge⟩
  have witnessIn := sub.scaleClosed inverse x witness inverseIn hx actionStep
  obtain ⟨image, imageEdge, _⟩ := ((realize_functionOn E ![hom, subspace] 0 1).mp hm.1).2 witness witnessIn
  have scalarStep := scalePreserves inverse x witness value image inverseIn hx actionStep edge imageEdge
  have eq := field.mulComm inverse value image one inverseIn valueIn scalarStep mulStep
  exact ⟨witness, witnessIn, eq ▸ imageEdge⟩

/-- A zero scalar functional exists on every internal vector carrier. -/
theorem exists_zeroScalarFunctional (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors add action : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one) :
    ∃ hom, AdditiveFunctional E vectors scalars add scalarAdd hom ∧
      (∀ scalar x z value result, E scalar scalars → E x vectors → StepValue E action scalar x z →
        EdgeSpec E hom x value → EdgeSpec E hom z result → StepValue E scalarMul scalar value result) ∧
      ∀ x value, EdgeSpec E hom x value ↔ E x vectors ∧ value = scalarZero := by
  let p : Formula 3 := Formula.equal 2 0
  have meaning (x y : M) : Realize E (Fin.snoc (Fin.snoc ![scalarZero] x) y) p ↔ y = scalarZero := by rfl
  have total (x : M) (_ : E x vectors) : ∃! y, Realize E (Fin.snoc (Fin.snoc ![scalarZero] x) y) p :=
    ⟨scalarZero, (meaning x scalarZero).mpr rfl, fun y h => (meaning x y).mp h⟩
  obtain ⟨hom, graph, edges⟩ := exists_functionGraph E model p ![scalarZero] vectors total
  have spec (x value : M) : EdgeSpec E hom x value ↔ E x vectors ∧ value = scalarZero :=
    (realize_edge E ![hom, x, value] 0 1 2).symm.trans
      ((edges x value).trans (and_congr_right fun _ => meaning x value))
  have maps : Realize E ![hom, vectors, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![hom, vectors, scalars] 0 1 2).mpr ⟨graph, fun x value _ edge =>
      ((spec x value).mp edge).2.symm ▸ field.scalarLaws.addGroup.1⟩
  have cart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have addLaw : AdditiveFunctional E vectors scalars add scalarAdd hom := by
    refine ⟨maps, ?_⟩
    intro x y z vx vy vz sum _ _ _ ex ey ez scalarStep
    have eqX := ((spec x vx).mp ex).2
    have eqY := ((spec y vy).mp ey).2
    have eqZ := ((spec z vz).mp ez).2
    subst vx; subst vy; subst vz
    have zeroStep := (field.scalarLaws.addGroup.2.2.2.2.1 scalarZero field.scalarLaws.addGroup.1).1
    exact operation_value_unique E model
      ((realize_mapsTo E ![scalarAdd, scalarSquare, scalars] 0 1 2).mp field.scalarLaws.addGroup.2.2.1).1 zeroStep scalarStep
  refine ⟨hom, addLaw, ?_, spec⟩
  intro scalar x z value result hs _ _ ex ez
  have eqX := ((spec x value).mp ex).2
  have eqZ := ((spec z result).mp ez).2
  subst value; subst result
  exact field.scalarLaws.zeroAbsorbs scalar hs

/-- Point separation for internal vector spaces implies extension of every
scalar linear functional from a closed internal subspace. -/
theorem scalarFunctional_extension_of_point_separation (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action subspace hom : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (functional : AdditiveFunctional E subspace scalars add scalarAdd hom)
    (scalePreserves : ∀ scalar x z value result, E scalar scalars → E x subspace →
      StepValue E action scalar x z → EdgeSpec E hom x value → EdgeSpec E hom z result → StepValue E scalarMul scalar value result)
    (separates : ∀ quotient qSquare qAdd qZero qProduct qAction point,
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one quotient qSquare qAdd qZero qProduct qAction →
      E point quotient → point ≠ qZero → ∃ separator,
        AdditiveFunctional E quotient scalars qAdd scalarAdd separator ∧
        (∀ scalar x z value result, E scalar scalars → E x quotient → StepValue E qAction scalar x z →
          EdgeSpec E separator x value → EdgeSpec E separator z result → StepValue E scalarMul scalar value result) ∧
        EdgeSpec E separator point one) :
    ∃ extension, AdditiveFunctional E vectors scalars add scalarAdd extension ∧
      (∀ scalar x z value result, E scalar scalars → E x vectors → StepValue E action scalar x z →
        EdgeSpec E extension x value → EdgeSpec E extension z result → StepValue E scalarMul scalar value result) ∧
      ∀ x value, E x subspace → EdgeSpec E hom x value → EdgeSpec E extension x value := by
  classical
  by_cases nonzero : ∃ x value, E x subspace ∧ EdgeSpec E hom x value ∧ value ≠ scalarZero
  · obtain ⟨x, value, hx, edge, ne⟩ := nonzero
    obtain ⟨witness, witnessIn, witnessOne⟩ :=
      functional_normalized_witness E model field space sub functional scalePreserves hx edge ne
    exact functional_extends_of_point_separation E model field space sub functional scalePreserves witnessIn witnessOne separates
  · obtain ⟨extension, extAdd, extScale, extSpec⟩ := exists_zeroScalarFunctional E model field (vectors := vectors) (add := add) (action := action)
    refine ⟨extension, extAdd, extScale, ?_⟩
    intro x value hx edge
    have zero : value = scalarZero := by
      by_contra ne
      exact nonzero ⟨x, value, hx, edge, ne⟩
    exact (extSpec x value).mpr ⟨sub.subset x hx, zero⟩

#print axioms scalarFunctional_extension_of_point_separation

#print axioms functional_normalized_witness
#print axioms exists_zeroScalarFunctional

#print axioms functional_extends_of_point_separation

#print axioms functional_extends_of_quotient_separator

#print axioms functional_quotient_relation

#print axioms functional_decomposition

end OAI.PartitionConsistency.InternalFunctionalDecomposition
