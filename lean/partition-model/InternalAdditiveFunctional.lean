import InternalAlignedWordFolds

/-! Internal additive functionals preserve zero and transport finite sums. -/

namespace OAI.PartitionConsistency.InternalAdditiveFunctional

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFiniteIndexedFold InternalAlignedWordFolds

variable {M : Type*} (E : M → M → Prop)

def AdditiveFunctional (vectors scalars addV addS hom : M) : Prop :=
  Realize E ![hom, vectors, scalars] (mapsTo 0 1 2) ∧
  ∀ x y z hx hy hz sum, E x vectors → E y vectors →
    StepValue E addV x y z → EdgeSpec E hom x hx → EdgeSpec E hom y hy → EdgeSpec E hom z hz →
    StepValue E addS hx hy sum → hz = sum

def additiveFunctional {n : ℕ} (vectors scalars addV addS hom : Fin n) : Formula n :=
  let addLaw : Formula 12 := (mem 5 0).imp ((mem 6 0).imp
    ((stepValue 2 5 6 7).imp ((edge 4 5 8).imp ((edge 4 6 9).imp
    ((edge 4 7 10).imp ((stepValue 3 8 9 11).imp (Formula.equal 10 11)))))))
  rename ![vectors, scalars, addV, addS, hom]
    ((mapsTo 4 0 1).conj (.all (.all (.all (.all (.all (.all (.all addLaw))))))))

theorem realize_additiveFunctional {n : ℕ} (v : Fin n → M) (vectors scalars addV addS hom : Fin n) :
    Realize E v (additiveFunctional vectors scalars addV addS hom) ↔
      AdditiveFunctional E (v vectors) (v scalars) (v addV) (v addS) (v hom) := by
  simp [additiveFunctional, AdditiveFunctional, Realize, realize_mapsTo, realize_edge, realize_stepValue,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- An internal additive functional takes the group identity to the identity. -/
theorem additiveFunctional_zero (model : Models E ZF)
    {vectors vectorSquare addV zeroV scalars scalarSquare addS zeroS hom : M}
    (vectorGroup : GroupTable E vectors vectorSquare addV zeroV)
    (scalarGroup : GroupTable E scalars scalarSquare addS zeroS)
    (functional : AdditiveFunctional E vectors scalars addV addS hom) : EdgeSpec E hom zeroV zeroS := by
  have hm := (realize_mapsTo E ![hom, vectors, scalars] 0 1 2).mp functional.1
  obtain ⟨a, edge, unique⟩ := ((realize_functionOn E ![hom, vectors] 0 1).mp hm.1).2 zeroV vectorGroup.1
  have aIn := hm.2 zeroV a vectorGroup.1 edge
  have cart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  obtain ⟨sum, ⟨_, sumStep⟩, _⟩ := existsUnique_stepValue E model cart scalarGroup.2.2.1 aIn aIn
  have same := functional.2 zeroV zeroV zeroV a a a sum vectorGroup.1 vectorGroup.1
    (vectorGroup.2.2.2.2.1 zeroV vectorGroup.1).1 edge edge edge sumStep
  subst sum
  obtain ⟨b, bIn, inverse, _⟩ := scalarGroup.2.2.2.2.2 a aIn
  have equal := scalarGroup.2.2.2.1 a a b a zeroS zeroS a aIn aIn bIn sumStep inverse inverse
    (scalarGroup.2.2.2.2.1 a aIn).2
  exact equal ▸ edge

/-- Additivity yields the step compatibility required by aligned-fold
simulation, without adding an extra homomorphism assumption. -/
theorem additiveFunctional_operationImage
    {vectors vectorSquare addV zeroV scalars addS hom x y x' y' z z' : M}
    (vectorGroup : GroupTable E vectors vectorSquare addV zeroV)
    (functional : AdditiveFunctional E vectors scalars addV addS hom)
    (hx : E x vectors) (hy : E y vectors)
    (ex : EdgeSpec E hom x x') (ey : EdgeSpec E hom y y')
    (sumV : StepValue E addV x y z) (sumS : StepValue E addS x' y' z') : EdgeSpec E hom z z' := by
  have vectorCart : Realize E ![vectorSquare, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![vectorSquare, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![vectorSquare, vectors] 0 1 1).mp vectorGroup.2.1)
  obtain ⟨pair, pairSpec, edge⟩ := sumV
  have pairIn := ((realize_cartesian E ![vectorSquare, vectors, vectors] 0 1 2).mp vectorCart pair).mpr
    ⟨x, y, hx, hy, pairSpec⟩
  have zIn := ((realize_mapsTo E ![addV, vectorSquare, vectors] 0 1 2).mp vectorGroup.2.2.1).2 pair z pairIn edge
  have hm := (realize_mapsTo E ![hom, vectors, scalars] 0 1 2).mp functional.1
  obtain ⟨image, imageEdge, _⟩ := ((realize_functionOn E ![hom, vectors] 0 1).mp hm.1).2 z zIn
  have eq := functional.2 x y z x' y' image z' hx hy ⟨pair, pairSpec, edge⟩ ex ey imageEdge sumS
  exact eq ▸ imageEdge

/-- The values of an additive functional on a finite family form a
normalized scalar fold whenever the functional maps their vector sum to one. -/
theorem additiveFunctional_normalizes_fold (model : Models E ZF)
    {w vectors vectorSquare addV zeroV scalars scalarSquare addS zeroS one indexSet units vectorSum hom : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (vectorGroup : GroupTable E vectors vectorSquare addV zeroV)
    (scalarGroup : GroupTable E scalars scalarSquare addS zeroS)
    (functional : AdditiveFunctional E vectors scalars addV addS hom)
    (unitsMap : Realize E ![units, indexSet, vectors] (mapsTo 0 1 2))
    (vectorFold : FiniteIndexedFold E w vectors addV zeroV indexSet units vectorSum)
    (sumImage : EdgeSpec E hom vectorSum one) :
    ∃ weights, Realize E ![weights, indexSet, scalars] (mapsTo 0 1 2) ∧
      (∀ c a, EdgeSpec E weights c a ↔ E c indexSet ∧ ∃ vector,
        EdgeSpec E units c vector ∧ EdgeSpec E hom vector a) ∧
      FiniteIndexedFold E w scalars addS zeroS indexSet weights one := by
  apply exists_normalizedImageFold E model omegaSpec scalarGroup unitsMap functional.1 vectorFold
    (additiveFunctional_zero E model vectorGroup scalarGroup functional) sumImage
  intro x y x' y' z z' hx hy _ _ ex ey sumV sumS
  exact additiveFunctional_operationImage E vectorGroup functional hx hy ex ey sumV sumS

#print axioms additiveFunctional_normalizes_fold

#print axioms additiveFunctional_zero
#print axioms additiveFunctional_operationImage

end OAI.PartitionConsistency.InternalAdditiveFunctional
