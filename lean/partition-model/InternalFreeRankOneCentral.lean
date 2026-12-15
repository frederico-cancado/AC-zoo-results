import InternalFreeRankOne
import InternalGroupInnerHom

/-! The distinguished generator of an internal rank-one free group is central. -/

namespace OAI.PartitionConsistency.InternalFreeRankOneCentral

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalGroupBridge InternalGroupConjugation InternalGroupInnerHom
  InternalEvaluationHomomorphism InternalFreeUniversalProperty

variable {M : Type*} (E : M → M → Prop)

/-- The identity on an internal group is an internal group homomorphism. -/
theorem exists_identityHom (model : Models E ZF) {carrier square op unit : M}
    (group : GroupTable E carrier square op unit) :
    ∃ identity, GroupHomomorphism E carrier carrier op op unit unit identity ∧
      ∀ x y, EdgeSpec E identity x y ↔ E x carrier ∧ y = x := by
  let identityFormula : Formula 2 := Formula.equal 1 0
  have total (x : M) (_ : E x carrier) : ∃! y,
      Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) identityFormula :=
    ⟨x, rfl, fun y h => h⟩
  obtain ⟨identity, on, edges⟩ := exists_functionGraph E model identityFormula Fin.elim0 carrier total
  have spec (x y : M) : EdgeSpec E identity x y ↔ E x carrier ∧ y = x := by
    exact (realize_edge E ![identity, x, y] 0 1 2).symm.trans (edges x y)
  have maps : Realize E ![identity, carrier, carrier] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![identity, carrier, carrier] 0 1 2).mpr
      ⟨on, fun x y hx edge => ((spec x y).mp edge).2.symm ▸ hx⟩
  refine ⟨identity, ⟨maps, (spec unit unit).mpr ⟨group.1, rfl⟩, ?_⟩, spec⟩
  intro x y z a b c step ex ey ez
  have ea := ((spec x a).mp ex).2
  have eb := ((spec y b).mp ey).2
  have ec := ((spec z c).mp ez).2
  subst a
  subst b
  subst c
  exact step

/-- The image of the only generator is central in every internally presented
free group on a singleton. -/
theorem rankOne_generator_central (model : Models E ZF)
    {singleton generator carrier square op unit genMap weight : M}
    (single : ∀ x, E x singleton ↔ x = generator)
    (group : GroupTable E carrier square op unit)
    (genInj : Realize E ![genMap, singleton, carrier] (injection 0 1 2))
    (universal : ∀ target targetSquare targetOp targetOne assignment,
      Realize E ![target, targetSquare, targetOp, targetOne] (groupTable 0 1 2 3) →
      Realize E ![assignment, singleton, target] (mapsTo 0 1 2) →
      ∃! hom, GroupHomomorphism E carrier target op targetOp unit targetOne hom ∧
        ExtendsGeneratorMap E genMap assignment hom)
    (weightEdge : EdgeSpec E genMap generator weight) (weightIn : E weight carrier) :
    ∀ x left right, E x carrier → StepValue E op weight x left →
      StepValue E op x weight right → left = right := by
  let := groupStructure E model group
  let weight' : Carrier E (carrier := carrier) := ⟨weight, weightIn⟩
  have generatorIn := (single generator).mpr rfl
  have genMaps := ((realize_injection E ![genMap, singleton, carrier] 0 1 2).mp genInj).1
  have genOn := ((realize_mapsTo E ![genMap, singleton, carrier] 0 1 2).mp genMaps).1
  obtain ⟨identity, identityHom, identitySpec⟩ := exists_identityHom E model group
  obtain ⟨inner, innerHom, innerSpec⟩ := exists_innerHom E model group weightIn
  have extId : ExtendsGeneratorMap E genMap genMap identity := by
    intro a x y ex ey
    have ha := ((realize_functionOn E ![genMap, singleton] 0 1).mp genOn).1
    have aIn : E a singleton := InternalWordInduction.edge_mem_domain E genOn ex
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![genMap, singleton] 0 1).mp genOn).2 a aIn
    have eq := (unique x ex).trans (unique y ey).symm
    have xIn := ((realize_mapsTo E ![genMap, singleton, carrier] 0 1 2).mp genMaps).2 a x aIn ex
    exact (identitySpec x y).mpr ⟨xIn, eq.symm⟩
  have extInner : ExtendsGeneratorMap E genMap genMap inner := by
    intro a x y ex ey
    have aIn : E a singleton := InternalWordInduction.edge_mem_domain E genOn ex
    have aEq := (single a).mp aIn
    subst a
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![genMap, singleton] 0 1).mp genOn).2 generator generatorIn
    have xEq := (unique x ex).trans (unique weight weightEdge).symm
    have yEq := (unique y ey).trans (unique weight weightEdge).symm
    subst x
    subst y
    apply (innerSpec weight weight).mpr
    refine ⟨weightIn, ?_⟩
    apply (conjugates_iff_group E model group weight' weight' weight').mpr
    simp [mul_assoc]
  have groupFormula := (realize_groupTable E ![carrier, square, op, unit] 0 1 2 3).mpr group
  obtain ⟨chosen, _, unique⟩ := universal carrier square op unit genMap groupFormula genMaps
  have same : inner = identity := (unique inner ⟨innerHom, extInner⟩).trans
    (unique identity ⟨identityHom, extId⟩).symm
  intro x left right hx hLeft hRight
  have xEdge : EdgeSpec E inner x x := same.symm ▸ (identitySpec x x).mpr ⟨hx, rfl⟩
  let x' : Carrier E (carrier := carrier) := ⟨x, hx⟩
  have conjEq : x' = weight' * x' * weight'⁻¹ :=
    (conjugates_iff_group E model group weight' x' x').mp ((innerSpec x x).mp xEdge).2
  have comm : weight' * x' = x' * weight' := by
    have eq := congrArg (fun z : Carrier E (carrier := carrier) => z * weight') conjEq
    simpa [mul_assoc] using eq.symm
  have resultIn {a b c : M} (ha : E a carrier) (hb : E b carrier) (step : StepValue E op a b c) :
      E c carrier := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp (cart E group) pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![op, square, carrier] 0 1 2).mp group.2.2.1).2 pair c hp edge
  let left' : Carrier E (carrier := carrier) := ⟨left, resultIn weightIn hx hLeft⟩
  let right' : Carrier E (carrier := carrier) := ⟨right, resultIn hx weightIn hRight⟩
  have lEq := (group_mul_spec E model group weight' x' left').mp hLeft
  have rEq := (group_mul_spec E model group x' weight' right').mp hRight
  exact congrArg Subtype.val (lEq.symm.trans (comm.trans rEq))

/-- An internal free group on a singleton is commutative. -/
theorem rankOneGroup_commutative (model : Models E ZF)
    {singleton generator carrier square op unit genMap weight : M}
    (single : ∀ x, E x singleton ↔ x = generator)
    (group : GroupTable E carrier square op unit)
    (genInj : Realize E ![genMap, singleton, carrier] (injection 0 1 2))
    (universal : ∀ target targetSquare targetOp targetOne assignment,
      Realize E ![target, targetSquare, targetOp, targetOne] (groupTable 0 1 2 3) →
      Realize E ![assignment, singleton, target] (mapsTo 0 1 2) →
      ∃! hom, GroupHomomorphism E carrier target op targetOp unit targetOne hom ∧
        ExtendsGeneratorMap E genMap assignment hom)
    (weightEdge : EdgeSpec E genMap generator weight) (weightIn : E weight carrier) :
    ∀ x y left right, E x carrier → E y carrier → StepValue E op x y left →
      StepValue E op y x right → left = right := by
  let := groupStructure E model group
  let weight' : Carrier E (carrier := carrier) := ⟨weight, weightIn⟩
  have generatorIn := (single generator).mpr rfl
  have genMaps := ((realize_injection E ![genMap, singleton, carrier] 0 1 2).mp genInj).1
  have genInfo := (realize_mapsTo E ![genMap, singleton, carrier] 0 1 2).mp genMaps
  have genOn := genInfo.1
  obtain ⟨identity, identityHom, identitySpec⟩ := exists_identityHom E model group
  have extId : ExtendsGeneratorMap E genMap genMap identity := by
    intro a x y ex ey
    have aIn := InternalWordInduction.edge_mem_domain E genOn ex
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![genMap, singleton] 0 1).mp genOn).2 a aIn
    have eq := (unique x ex).trans (unique y ey).symm
    exact (identitySpec x y).mpr ⟨genInfo.2 a x aIn ex, eq.symm⟩
  have groupFormula := (realize_groupTable E ![carrier, square, op, unit] 0 1 2 3).mpr group
  obtain ⟨chosen, _, unique⟩ := universal carrier square op unit genMap groupFormula genMaps
  have identityEq := unique identity ⟨identityHom, extId⟩
  intro x y left right hx hy hLeft hRight
  let x' : Carrier E (carrier := carrier) := ⟨x, hx⟩
  let y' : Carrier E (carrier := carrier) := ⟨y, hy⟩
  have centralWeight : weight' * x' = x' * weight' := by
    apply Subtype.ext
    exact rankOne_generator_central E model single group genInj universal weightEdge weightIn x _ _ hx
      (mul_spec E model group weight' x') (mul_spec E model group x' weight')
  obtain ⟨inner, innerHom, innerSpec⟩ := exists_innerHom E model group hx
  have extInner : ExtendsGeneratorMap E genMap genMap inner := by
    intro a u v eu ev
    have aIn := InternalWordInduction.edge_mem_domain E genOn eu
    have aEq := (single a).mp aIn
    subst a
    obtain ⟨_, _, genUnique⟩ := ((realize_functionOn E ![genMap, singleton] 0 1).mp genOn).2 generator generatorIn
    have uEq := (genUnique u eu).trans (genUnique weight weightEdge).symm
    have vEq := (genUnique v ev).trans (genUnique weight weightEdge).symm
    subst u
    subst v
    apply (innerSpec weight weight).mpr
    refine ⟨weightIn, ?_⟩
    apply (conjugates_iff_group E model group x' weight' weight').mpr
    calc
      weight' = weight' * (x' * x'⁻¹) := by simp
      _ = (weight' * x') * x'⁻¹ := by rw [mul_assoc]
      _ = (x' * weight') * x'⁻¹ := by rw [centralWeight]
  have same : inner = identity := (unique inner ⟨innerHom, extInner⟩).trans identityEq.symm
  have yEdge : EdgeSpec E inner y y := same.symm ▸ (identitySpec y y).mpr ⟨hy, rfl⟩
  have conjEq : y' = x' * y' * x'⁻¹ :=
    (conjugates_iff_group E model group x' y' y').mp ((innerSpec y y).mp yEdge).2
  have comm : x' * y' = y' * x' := by
    have eq := congrArg (fun z : Carrier E (carrier := carrier) => z * x') conjEq
    simpa [mul_assoc] using eq.symm
  have resultIn {a b c : M} (ha : E a carrier) (hb : E b carrier) (step : StepValue E op a b c) :
      E c carrier := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp (cart E group) pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![op, square, carrier] 0 1 2).mp group.2.2.1).2 pair c hp edge
  let left' : Carrier E (carrier := carrier) := ⟨left, resultIn hx hy hLeft⟩
  let right' : Carrier E (carrier := carrier) := ⟨right, resultIn hy hx hRight⟩
  have lEq := (group_mul_spec E model group x' y' left').mp hLeft
  have rEq := (group_mul_spec E model group y' x' right').mp hRight
  exact congrArg Subtype.val (lEq.symm.trans (comm.trans rEq))

end OAI.PartitionConsistency.InternalFreeRankOneCentral
