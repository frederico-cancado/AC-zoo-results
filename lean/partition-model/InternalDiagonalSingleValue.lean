import InternalDiagonalFunctionalComplete
import InternalSingleValueSum

/-! Evaluation of the diagonal-sum map on one-coordinate vectors. -/

namespace OAI.PartitionConsistency.InternalDiagonalSingleValue

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFiniteCoefficientSum
open InternalDiagonalCoefficientGraph InternalDiagonalSumMap InternalSingleValueSum

variable {M : Type*} (E : M → M → Prop)

/-- The diagonal sum of a vector supported at one coordinate equals the
corresponding coordinate of the original product-valued map. -/
theorem diagonalSumMap_singleValue (model : Models E ZF)
    {w domain values baseZero scalars scalarSquare scalarAdd scalarZero products hom inputs sumMap
      selected vector v image value : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E scalars scalarSquare scalarAdd scalarZero)
    (comm : ∀ a b ab ba, E a scalars → E b scalars →
      StepValue E scalarAdd a b ab → StepValue E scalarAdd b a ba → ab = ba)
    (homMap : Realize E ![hom, values, products] (mapsTo 0 1 2))
    (productMaps : ∀ g, E g products → Realize E ![g, domain, scalars] (mapsTo 0 1 2))
    (zeroImage : ∀ g x y, EdgeSpec E hom baseZero g → E x domain → EdgeSpec E g x y → y = scalarZero)
    (inputsSpec : ∀ f, E f inputs → Realize E ![f, domain, values] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain baseZero f support)
    (sumMapSpec : ∀ f result, EdgeSpec E sumMap f result ↔ E f inputs ∧
      ∃ graph, DiagonalGraph E domain f hom graph ∧
        CoefficientSum E w scalars scalarAdd scalarZero domain graph result)
    (selectedIn : E selected domain) (vectorIn : E vector inputs)
    (vectorValues : ∀ x y, EdgeSpec E vector x y ↔ E x domain ∧
      ((x = selected ∧ y = v) ∨ (x ≠ selected ∧ y = baseZero)))
    (imageEdge : EdgeSpec E hom v image) (valueEdge : EdgeSpec E image selected value) :
    EdgeSpec E sumMap vector value := by
  have input := inputsSpec vector vectorIn
  obtain ⟨support, fs, ss⟩ := input.2
  obtain ⟨diagonal, dm, de, dsupport, df, ds⟩ :=
    exists_finiteDiagonalGraph E model homMap productMaps zeroImage input.1 fs ss
  have vectorInfo := (realize_mapsTo E ![vector, domain, values] 0 1 2).mp input.1
  have vIn := vectorInfo.2 selected v selectedIn
    ((vectorValues selected v).mpr ⟨selectedIn, .inl ⟨rfl, rfl⟩⟩)
  have homInfo := (realize_mapsTo E ![hom, values, products] 0 1 2).mp homMap
  have imageIn := homInfo.2 v image vIn imageEdge
  have imageInfo := (realize_mapsTo E ![image, domain, scalars] 0 1 2).mp (productMaps image imageIn)
  have valueIn := imageInfo.2 selected value selectedIn valueEdge
  have classify (x y : M) (edge : EdgeSpec E diagonal x y) :
      E x domain ∧ ((x = selected ∧ y = value) ∨ (x ≠ selected ∧ y = scalarZero)) := by
    obtain ⟨hx, a, g, fa, hg, gy⟩ := (de x y).mp edge
    rcases ((vectorValues x a).mp fa).2 with ⟨xs, av⟩ | ⟨xs, az⟩
    · subst x
      subst a
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![hom, values] 0 1).mp homInfo.1).2 v vIn
      have eq := (unique g hg).trans (unique image imageEdge).symm
      subst g
      obtain ⟨_, _, uniqueValue⟩ := ((realize_functionOn E ![image, domain] 0 1).mp imageInfo.1).2 selected selectedIn
      exact ⟨hx, .inl ⟨rfl, (uniqueValue y gy).trans (uniqueValue value valueEdge).symm⟩⟩
    · subst a
      exact ⟨hx, .inr ⟨xs, zeroImage g x y hg hx gy⟩⟩
  have diagonalValues (x y : M) : EdgeSpec E diagonal x y ↔ E x domain ∧
      ((x = selected ∧ y = value) ∨ (x ≠ selected ∧ y = scalarZero)) := by
    constructor
    · exact classify x y
    · rintro ⟨hx, desired⟩
      have info := (realize_mapsTo E ![diagonal, domain, scalars] 0 1 2).mp dm
      obtain ⟨other, edge, _⟩ := ((realize_functionOn E ![diagonal, domain] 0 1).mp info.1).2 x hx
      rcases (classify x other edge).2 with ⟨eq, eo⟩ | ⟨ne, eo⟩
      · rcases desired with ⟨_, ey⟩ | ⟨n, _⟩
        · exact (ey.trans eo.symm) ▸ edge
        · exact (n eq).elim
      · rcases desired with ⟨e, _⟩ | ⟨_, ey⟩
        · exact (ne e).elim
        · exact (ey.trans eo.symm) ▸ edge
  have sum := singleValue_coefficientSum E model omegaSpec group comm valueIn selectedIn dm diagonalValues df ds
  exact (sumMapSpec vector value).mpr ⟨vectorIn, diagonal,
    ⟨((realize_mapsTo E ![diagonal, domain, scalars] 0 1 2).mp dm).1, de⟩, sum⟩

end OAI.PartitionConsistency.InternalDiagonalSingleValue
