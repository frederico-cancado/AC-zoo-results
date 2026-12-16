module

public import ACZoo.Part01
public import ACZoo.Part03
public import ACZoo.Part04
public import ACZoo.Part05
public import ACZoo.Part13
public import ACZoo.Part22
public import ACZoo.Part24

@[expose] public section

/- InternalFreeRankOneCentral · Frederico Cançado, CC BY 4.0. -/
section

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

end

/- InternalGroupHomComposition · Frederico Cançado, CC BY 4.0. -/
section

/-! Composition and rank-one extensionality for internal group homomorphisms. -/

namespace OAI.PartitionConsistency.InternalGroupHomComposition

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalEvaluationHomomorphism InternalFreeUniversalProperty
  InternalFreeRankOneCentral

variable {M : Type*} (E : M → M → Prop)

/-- Internal group homomorphisms compose, with no choice of values required. -/
theorem exists_composedGroupHom (model : Models E ZF)
    {source sourceOp sourceOne middle middleOp middleOne target targetOp targetOne first second : M}
    (hFirst : GroupHomomorphism E source middle sourceOp middleOp sourceOne middleOne first)
    (hSecond : GroupHomomorphism E middle target middleOp targetOp middleOne targetOne second) :
    ∃ composite, GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne composite ∧
      ∀ x z, EdgeSpec E composite x z ↔ E x source ∧ ∃ y, EdgeSpec E first x y ∧ EdgeSpec E second y z := by
  obtain ⟨composite, maps, edges⟩ := exists_composition E model hFirst.1 hSecond.1
  refine ⟨composite, ⟨maps, (edges sourceOne targetOne).mpr ⟨?_, middleOne, hFirst.2.1, hSecond.2.1⟩, ?_⟩, edges⟩
  · exact InternalWordInduction.edge_mem_domain E
      ((realize_mapsTo E ![first, source, middle] 0 1 2).mp hFirst.1).1 hFirst.2.1
  · intro x y z a b c step ex ey ez
    obtain ⟨_, xa, exa, eaa⟩ := (edges x a).mp ex
    obtain ⟨_, yb, eyb, ebb⟩ := (edges y b).mp ey
    obtain ⟨_, zc, ezc, ecc⟩ := (edges z c).mp ez
    exact hSecond.2.2 xa yb zc a b c (hFirst.2.2 x y z xa yb zc step exa eyb ezc) eaa ebb ecc

/-- Two internal homomorphisms out of a free rank-one group are equal if
they agree on its distinguished generator. -/
theorem rankOne_hom_ext (model : Models E ZF)
    {singleton generator source sourceOp sourceOne genMap weight target targetSquare targetOp targetOne first second value : M}
    (single : ∀ x, E x singleton ↔ x = generator)
    (genMaps : Realize E ![genMap, singleton, source] (mapsTo 0 1 2))
    (genEdge : EdgeSpec E genMap generator weight)
    (universal : ∀ carrier square op unit assignment,
      Realize E ![carrier, square, op, unit] (groupTable 0 1 2 3) →
      Realize E ![assignment, singleton, carrier] (mapsTo 0 1 2) →
      ∃! hom, GroupHomomorphism E source carrier sourceOp op sourceOne unit hom ∧
        ExtendsGeneratorMap E genMap assignment hom)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (hFirst : GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne first)
    (hSecond : GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne second)
    (firstValue : EdgeSpec E first weight value) (secondValue : EdgeSpec E second weight value) :
    first = second := by
  obtain ⟨assignment, maps, edges⟩ := exists_composition E model genMaps hFirst.1
  have extFirst : ExtendsGeneratorMap E genMap assignment first := by
    intro x u v genUV assignV
    obtain ⟨_, u', genUV', firstUV⟩ := (edges x v).mp assignV
    have xIn := InternalWordInduction.edge_mem_domain E
      ((realize_mapsTo E ![genMap, singleton, source] 0 1 2).mp genMaps).1 genUV
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![genMap, singleton] 0 1).mp
      ((realize_mapsTo E ![genMap, singleton, source] 0 1 2).mp genMaps).1).2 x xIn
    have same := (unique u' genUV').trans (unique u genUV).symm
    exact same ▸ firstUV
  have extSecond : ExtendsGeneratorMap E genMap assignment second := by
    intro x u v genUV assignV
    have xIn := InternalWordInduction.edge_mem_domain E
      ((realize_mapsTo E ![genMap, singleton, source] 0 1 2).mp genMaps).1 genUV
    have xEq := (single x).mp xIn
    subst x
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![genMap, singleton] 0 1).mp
      ((realize_mapsTo E ![genMap, singleton, source] 0 1 2).mp genMaps).1).2 generator xIn
    have uEq := (unique u genUV).trans (unique weight genEdge).symm
    subst u
    have firstAt := extFirst generator weight v genEdge assignV
    have firstOn := ((realize_mapsTo E ![first, source, target] 0 1 2).mp hFirst.1).1
    have weightIn := InternalWordInduction.edge_mem_domain E firstOn firstValue
    obtain ⟨_, _, valueUnique⟩ := ((realize_functionOn E ![first, source] 0 1).mp firstOn).2 weight weightIn
    have vEq := (valueUnique v firstAt).trans (valueUnique value firstValue).symm
    exact vEq.symm ▸ secondValue
  have targetFormula := (realize_groupTable E ![target, targetSquare, targetOp, targetOne] 0 1 2 3).mpr targetGroup
  obtain ⟨chosen, _, unique⟩ := universal target targetSquare targetOp targetOne assignment targetFormula maps
  exact (unique first ⟨hFirst, extFirst⟩).trans (unique second ⟨hSecond, extSecond⟩).symm

/-- The constant identity map between internal groups is a homomorphism. -/
theorem exists_constantGroupHom (model : Models E ZF)
    {source sourceSquare sourceOp sourceOne target targetSquare targetOp targetOne : M}
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne) :
    ∃ constant, GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne constant ∧
      ∀ x y, EdgeSpec E constant x y ↔ E x source ∧ y = targetOne := by
  let p : Formula 3 := Formula.equal 2 0
  have total (x : M) (_ : E x source) : ∃! y, Realize E (Fin.snoc (Fin.snoc ![targetOne] x) y) p :=
    ⟨targetOne, rfl, fun y h => h⟩
  obtain ⟨constant, on, edges⟩ := exists_functionGraph E model p ![targetOne] source total
  have spec (x y : M) : EdgeSpec E constant x y ↔ E x source ∧ y = targetOne :=
    (realize_edge E ![constant, x, y] 0 1 2).symm.trans (edges x y)
  have maps : Realize E ![constant, source, target] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![constant, source, target] 0 1 2).mpr
      ⟨on, fun x y _ edge => ((spec x y).mp edge).2.symm ▸ targetGroup.1⟩
  refine ⟨constant, ⟨maps, (spec sourceOne targetOne).mpr ⟨sourceGroup.1, rfl⟩, ?_⟩, spec⟩
  intro x y z a b c step ex ey ez
  have ea := ((spec x a).mp ex).2
  have eb := ((spec y b).mp ey).2
  have ec := ((spec z c).mp ez).2
  subst a
  subst b
  subst c
  exact (targetGroup.2.2.2.2.1 targetOne targetGroup.1).1

/-- A homomorphism from a free rank-one group that kills its generator is
the constant identity homomorphism. -/
theorem rankOne_hom_trivial_of_generator (model : Models E ZF)
    {singleton generator source sourceSquare sourceOp sourceOne genMap weight
      target targetSquare targetOp targetOne hom : M}
    (single : ∀ x, E x singleton ↔ x = generator)
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (genMaps : Realize E ![genMap, singleton, source] (mapsTo 0 1 2))
    (genEdge : EdgeSpec E genMap generator weight)
    (universal : ∀ carrier square op unit assignment,
      Realize E ![carrier, square, op, unit] (groupTable 0 1 2 3) →
      Realize E ![assignment, singleton, carrier] (mapsTo 0 1 2) →
      ∃! f, GroupHomomorphism E source carrier sourceOp op sourceOne unit f ∧
        ExtendsGeneratorMap E genMap assignment f)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (hHom : GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom)
    (zeroGenerator : EdgeSpec E hom weight targetOne) :
    ∀ x, E x source → EdgeSpec E hom x targetOne := by
  obtain ⟨constant, constantHom, constantSpec⟩ := exists_constantGroupHom E model sourceGroup targetGroup
  have weightIn := InternalWordInduction.edge_mem_domain E
    ((realize_mapsTo E ![hom, source, target] 0 1 2).mp hHom.1).1 zeroGenerator
  have eq := rankOne_hom_ext E model single genMaps genEdge universal targetGroup hHom constantHom
    zeroGenerator ((constantSpec weight targetOne).mpr ⟨weightIn, rfl⟩)
  intro x hx
  exact eq.symm ▸ (constantSpec x targetOne).mpr ⟨hx, rfl⟩

/-- An endomorphism of a free rank-one group fixing its generator is the
identity homomorphism. -/
theorem rankOne_hom_identity_of_generator (model : Models E ZF)
    {singleton generator source sourceSquare sourceOp sourceOne genMap weight hom : M}
    (single : ∀ x, E x singleton ↔ x = generator)
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (genMaps : Realize E ![genMap, singleton, source] (mapsTo 0 1 2))
    (genEdge : EdgeSpec E genMap generator weight)
    (universal : ∀ carrier square op unit assignment,
      Realize E ![carrier, square, op, unit] (groupTable 0 1 2 3) →
      Realize E ![assignment, singleton, carrier] (mapsTo 0 1 2) →
      ∃! f, GroupHomomorphism E source carrier sourceOp op sourceOne unit f ∧
        ExtendsGeneratorMap E genMap assignment f)
    (hHom : GroupHomomorphism E source source sourceOp sourceOp sourceOne sourceOne hom)
    (fixGenerator : EdgeSpec E hom weight weight) :
    ∀ x, E x source → EdgeSpec E hom x x := by
  obtain ⟨identity, identityHom, identitySpec⟩ := exists_identityHom E model sourceGroup
  have weightIn := InternalWordInduction.edge_mem_domain E
    ((realize_mapsTo E ![hom, source, source] 0 1 2).mp hHom.1).1 fixGenerator
  have eq := rankOne_hom_ext E model single genMaps genEdge universal sourceGroup hHom identityHom
    fixGenerator ((identitySpec weight weight).mpr ⟨weightIn, rfl⟩)
  intro x hx
  exact eq.symm ▸ (identitySpec x x).mpr ⟨hx, rfl⟩

end OAI.PartitionConsistency.InternalGroupHomComposition

end

/- InternalNSPrinciples · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Nielsen–Schreier in the membership language

A basis is an internal injection with the universal mapping property for
all internal group tables and assignments. The subgroup multiplication
table is required to agree with the ambient one on its entire domain.
Both sentences quantify over sets of the model, including all map graphs.
-/

namespace OAI.PartitionConsistency.InternalNSPrinciples

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalGroupTable InternalWordFold InternalEvaluationHomomorphism InternalFreeUniversalProperty

variable {M : Type*} (E : M → M → Prop)

def FreeOn (B G m e gen : M) : Prop :=
  Realize E ![gen, B, G] (injection 0 1 2) ∧
    ∀ D ds n d input, GroupTable E D ds n d →
      Realize E ![input, B, D] (mapsTo 0 1 2) →
      ∃! f, GroupHomomorphism E G D m n e d f ∧ ExtendsGeneratorMap E gen input f

def Free (G m e : M) : Prop := ∃ B gen, FreeOn E B G m e gen

def Subgroup (G m H n : M) : Prop :=
  (∀ x, E x H → E x G) ∧ ∀ x y z, StepValue E n x y z → StepValue E m x y z

def Normal (G m e H : M) : Prop :=
  ∀ g i k a b, E g G → E i G → E k H → StepValue E m g i e →
    StepValue E m g k a → StepValue E m a i b → E b H

def NielsenSchreier : Prop :=
  ∀ G gs m e H hs n, GroupTable E G gs m e → Free E G m e →
    GroupTable E H hs n e → Subgroup E G m H n → Free E H n e

def NormalNielsenSchreier : Prop :=
  ∀ G gs m e H hs n, GroupTable E G gs m e → Free E G m e →
    GroupTable E H hs n e → Subgroup E G m H n → Normal E G m e H → Free E H n e

theorem normal_of_ns (h : NielsenSchreier E) : NormalNielsenSchreier E :=
  fun G gs m e H hs n group free subgroup sub _ => h G gs m e H hs n group free subgroup sub

theorem exists_free (model : Models E ZF) (B : M) :
    ∃ G gs m e gen, GroupTable E G gs m e ∧ FreeOn E B G m e gen := by
  obtain ⟨G, gs, m, e, gen, group, inj, univ⟩ := exists_freeGroup_in_model E model B
  exact ⟨G, gs, m, e, gen, (realize_groupTable E ![G, gs, m, e] 0 1 2 3).mp group,
    inj, fun D ds n d input target => univ D ds n d input
      ((realize_groupTable E ![D, ds, n, d] 0 1 2 3).mpr target)⟩

theorem FreeOn.maps {B G m e gen : M} (h : FreeOn E B G m e gen) :
    Realize E ![gen, B, G] (mapsTo 0 1 2) :=
  ((realize_injection E ![gen, B, G] 0 1 2).mp h.1).1

def extension {n : ℕ} (G D m op e d gen input f : Fin n) : Formula n :=
  (groupHomomorphism G D m op e d f).conj (extendsGeneratorMap gen input f)

def freeOn {n : ℕ} (B G m e gen : Fin n) : Formula n :=
  let unique : Formula 10 := .ex ((extension 1 5 2 7 3 8 4 9 10).conj
    (.all ((extension 1 5 2 7 3 8 4 9 11).imp (Formula.equal 11 10))))
  let body : Formula 5 := (injection 4 0 1).conj (.all (.all (.all (.all (.all
    ((groupTable 5 6 7 8).imp ((mapsTo 9 0 5).imp unique)))))))
  rename ![B, G, m, e, gen] body

theorem realize_freeOn {n : ℕ} (v : Fin n → M) (B G m e gen : Fin n) :
    Realize E v (freeOn B G m e gen) ↔ FreeOn E (v B) (v G) (v m) (v e) (v gen) := by
  simp only [freeOn, extension, FreeOn, realize_rename, Realize, realize_injection,
    realize_groupTable, realize_groupHomomorphism, realize_extendsGeneratorMap, ExistsUnique,
    realize_mapsTo]
  rfl

def freeGroup {n : ℕ} (G m e : Fin n) : Formula n :=
  rename ![G, m, e] (.ex (.ex (freeOn 3 0 1 2 4)) : Formula 3)

theorem realize_freeGroup {n : ℕ} (v : Fin n → M) (G m e : Fin n) :
    Realize E v (freeGroup G m e) ↔ Free E (v G) (v m) (v e) := by
  simp only [freeGroup, Free, realize_rename, Realize, realize_freeOn]
  rfl

def subgroupTable {n : ℕ} (G m H op : Fin n) : Formula n :=
  rename ![G, m, H, op] ((.all ((Formula.mem 4 2).imp (Formula.mem 4 0)) : Formula 4).conj
    (.all (.all (.all ((stepValue 3 4 5 6).imp (stepValue 1 4 5 6))))))

theorem realize_subgroupTable {n : ℕ} (v : Fin n → M) (G m H op : Fin n) :
    Realize E v (subgroupTable G m H op) ↔ Subgroup E (v G) (v m) (v H) (v op) := by
  simp only [subgroupTable, Subgroup, realize_rename, Realize, realize_stepValue]
  rfl

def normalTable {n : ℕ} (G m e H : Fin n) : Formula n :=
  let body : Formula 9 := (Formula.mem 4 0).imp ((Formula.mem 5 0).imp ((Formula.mem 6 3).imp
    ((stepValue 1 4 5 2).imp ((stepValue 1 4 6 7).imp ((stepValue 1 7 5 8).imp (Formula.mem 8 3))))))
  rename ![G, m, e, H] (.all (.all (.all (.all (.all body)))))

theorem realize_normalTable {n : ℕ} (v : Fin n → M) (G m e H : Fin n) :
    Realize E v (normalTable G m e H) ↔ Normal E (v G) (v m) (v e) (v H) := by
  simp only [normalTable, Normal, realize_rename, Realize, realize_stepValue]
  rfl

def forSubgroups (conclusion : Formula 7) : Sentence :=
  let body : Formula 7 := (groupTable 0 1 2 3).imp ((freeGroup 0 2 3).imp
    ((groupTable 4 5 6 3).imp ((subgroupTable 0 2 4 6).imp conclusion)))
  .all (.all (.all (.all (.all (.all (.all body))))))

def nielsenSchreier : Sentence := forSubgroups (freeGroup 4 6 3)
def normalNielsenSchreier : Sentence := forSubgroups ((normalTable 0 2 3 4).imp (freeGroup 4 6 3))

theorem realize_nielsenSchreier : Realize E Fin.elim0 nielsenSchreier ↔ NielsenSchreier E := by
  simp only [nielsenSchreier, forSubgroups, NielsenSchreier, Realize, realize_groupTable,
    realize_freeGroup, realize_subgroupTable]
  rfl

theorem realize_normalNielsenSchreier :
    Realize E Fin.elim0 normalNielsenSchreier ↔ NormalNielsenSchreier E := by
  simp only [normalNielsenSchreier, forSubgroups, NormalNielsenSchreier, Realize, realize_groupTable,
    realize_freeGroup, realize_subgroupTable, realize_normalTable]
  rfl

end OAI.PartitionConsistency.InternalNSPrinciples

end

/- InternalNSGeneration · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Generation from the internal universal property

For any internal subgroup containing the generators, the map into the
subgroup induced by the basis must be the identity after inclusion.
The right-translation form of generation follows by taking the subgroup
of translations preserving an internal set.
-/

namespace OAI.PartitionConsistency.InternalNSGeneration

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalGroupBridge InternalEvaluationHomomorphism
  InternalFreeUniversalProperty InternalFreeRankOneCentral InternalNSPrinciples
  InternalSubspaceVectorSpace

variable {M : Type*} (E : M → M → Prop)

theorem dom {f A B x y : M} (h : Realize E ![f, A, B] (mapsTo 0 1 2))
    (edge : EdgeSpec E f x y) : E x A :=
  InternalWordInduction.edge_mem_domain E ((realize_mapsTo E ![f, A, B] 0 1 2).mp h).1 edge

theorem ran {f A B x y : M} (h : Realize E ![f, A, B] (mapsTo 0 1 2))
    (edge : EdgeSpec E f x y) : E y B :=
  ((realize_mapsTo E ![f, A, B] 0 1 2).mp h).2 x y (dom E h edge) edge

theorem val {f A B x : M} (h : Realize E ![f, A, B] (mapsTo 0 1 2)) (hx : E x A) :
    ∃ y, EdgeSpec E f x y := by
  obtain ⟨y, hy, _⟩ := ((realize_functionOn E ![f, A] 0 1).mp
    ((realize_mapsTo E ![f, A, B] 0 1 2).mp h).1).2 x hx
  exact ⟨y, hy⟩

theorem single {f A B x y z : M} (h : Realize E ![f, A, B] (mapsTo 0 1 2))
    (hy : EdgeSpec E f x y) (hz : EdgeSpec E f x z) : y = z := by
  obtain ⟨_, _, u⟩ := ((realize_functionOn E ![f, A] 0 1).mp
    ((realize_mapsTo E ![f, A, B] 0 1 2).mp h).1).2 x (dom E h hy)
  exact (u y hy).trans (u z hz).symm

theorem resize {f A B D : M} (h : Realize E ![f, A, B] (mapsTo 0 1 2))
    (inD : ∀ x y, EdgeSpec E f x y → E y D) : Realize E ![f, A, D] (mapsTo 0 1 2) :=
  (realize_mapsTo E ![f, A, D] 0 1 2).mpr
    ⟨((realize_mapsTo E ![f, A, B] 0 1 2).mp h).1, fun x y _ => inD x y⟩

theorem prod_mem {G gs m e x y z : M} (grp : GroupTable E G gs m e)
    (step : StepValue E m x y z) : E x G ∧ E y G ∧ E z G := by
  obtain ⟨p, hp, edge⟩ := step
  obtain ⟨a, b, ha, hb, pair⟩ :=
    ((realize_cartesian E ![gs, G] 0 1 1).mp grp.2.1 p).mp (dom E grp.2.2.1 edge)
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hp pair
  exact ⟨ha, hb, ran E grp.2.2.1 edge⟩

theorem prod_eq (model : Models E ZF) {G gs m e x y z t : M} (grp : GroupTable E G gs m e)
    (hz : StepValue E m x y z) (ht : StepValue E m x y t) : z = t := by
  obtain ⟨p, hp, edge⟩ := hz
  obtain ⟨q, hq, edge'⟩ := ht
  obtain rfl := orderedPair_unique E model hp hq
  exact single E grp.2.2.1 edge edge'

theorem prod_exists (model : Models E ZF) {G gs m e x y : M} (grp : GroupTable E G gs m e)
    (hx : E x G) (hy : E y G) : ∃ z, E z G ∧ StepValue E m x y z :=
  (existsUnique_stepValue E model (cart E grp) grp.2.2.1 hx hy).exists

theorem hom_ext (model : Models E ZF) {B G m e gen D ds n d f g : M}
    (free : FreeOn E B G m e gen) (target : GroupTable E D ds n d)
    (first : GroupHomomorphism E G D m n e d f) (second : GroupHomomorphism E G D m n e d g)
    (agree : ∀ a x y, EdgeSpec E gen a x → EdgeSpec E f x y → EdgeSpec E g x y) :
    f = g := by
  obtain ⟨input, maps, spec⟩ := exists_composition E model (free.maps E) first.1
  have ext : ExtendsGeneratorMap E gen input f := by
    intro a x y hx hy
    obtain ⟨_, z, hz, h⟩ := (spec a y).mp hy
    exact single E (free.maps E) hz hx ▸ h
  exact (free.2 D ds n d input target maps).unique ⟨first, ext⟩
    ⟨second, fun a x y hx hy => agree a x y hx (ext a x y hx hy)⟩

theorem generated (model : Models E ZF) {B G gs m e gen J : M}
    (grp : GroupTable E G gs m e) (free : FreeOn E B G m e gen)
    (sub : ∀ x, E x J → E x G) (unit : E e J)
    (closed : ∀ x y z, E x J → E y J → StepValue E m x y z → E z J)
    (inv : ∀ x y, E x J → E y G → StepValue E m x y e → StepValue E m y x e → E y J)
    (letters : ∀ a x, EdgeSpec E gen a x → E x J) : ∀ x, E x G → E x J := by
  obtain ⟨js, n, sq, maps, up, down⟩ :=
    exists_restrictedBinaryOperation E model (cart E grp) grp.2.2.1 sub sub closed
  have group : GroupTable E J js n e := by
    refine ⟨unit, (realize_cartesian E ![js, J] 0 1 1).mpr
      ((realize_cartesian E ![js, J, J] 0 1 2).mp sq), maps, ?_, ?_, ?_⟩
    · intro a b c ab bc x y ha hb hc hab hbc hx hy
      exact grp.2.2.2.1 a b c ab bc x y (sub a ha) (sub b hb) (sub c hc)
        (up a b ab hab) (up b c bc hbc) (up ab c x hx) (up a bc y hy)
    · intro a ha
      have h := grp.2.2.2.2.1 a (sub a ha)
      exact ⟨down e a a unit ha h.1, down a e a ha unit h.2⟩
    · intro a ha
      obtain ⟨b, hb, ab, ba⟩ := grp.2.2.2.2.2 a (sub a ha)
      have inJ := inv a b ha hb ab ba
      exact ⟨b, inJ, down a b e ha inJ ab, down b a e inJ ha ba⟩
  obtain ⟨f, ⟨hom, ext⟩, _⟩ := free.2 J js n e gen group (resize E (free.maps E) letters)
  have self : GroupHomomorphism E G G m m e e f :=
    ⟨resize E hom.1 (fun _ y h => sub y (ran E hom.1 h)), hom.2.1,
      fun a b c x y z h ha hb hc => up x y z (hom.2.2 a b c x y z h ha hb hc)⟩
  obtain ⟨ident, idHom, spec⟩ := exists_identityHom E model grp
  have idExt : ExtendsGeneratorMap E gen gen ident := by
    intro a x y hx hy
    exact (spec x y).mpr ⟨ran E (free.maps E) hx, single E (free.maps E) hy hx⟩
  have eq := (free.2 G gs m e gen grp (free.maps E)).unique ⟨self, ext⟩ ⟨idHom, idExt⟩
  subst f
  exact fun x hx => ran E hom.1 ((spec x x).mpr ⟨hx, rfl⟩)

def Preserves (G m J g : M) : Prop :=
  ∀ x y, E x G → E y G → StepValue E m x g y → (E x J ↔ E y J)

def preserves : Formula 4 :=
  .all (.all ((Formula.mem 4 0).imp ((Formula.mem 5 0).imp
    ((stepValue 1 4 3 5).imp ((Formula.mem 4 2).iff (Formula.mem 5 2))))))

private theorem realize_preserves (G m J g : M) :
    Realize E (Fin.snoc ![G, m, J] g) preserves ↔ Preserves E G m J g := by
  simp only [preserves, Preserves, Realize, realize_stepValue]
  exact forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
    imp_congr_right fun _ => imp_congr_right fun _ => iff_def.symm

/-- An internal set containing the identity and invariant under generator
edges in both directions contains the whole group. -/
theorem generated_right (model : Models E ZF) {B G gs m e gen : M}
    (grp : GroupTable E G gs m e) (free : FreeOn E B G m e gen) (J : M) (unit : E e J)
    (closed : ∀ a g x y, EdgeSpec E gen a g → E x G → E y G →
      StepValue E m x g y → (E x J ↔ E y J)) : ∀ x, E x G → E x J := by
  obtain ⟨K, raw⟩ := (realize_separation E preserves).mp
    (model _ (IsZFAxiom.separation preserves)) ![G, m, J] G
  have spec (a : M) : E a K ↔ E a G ∧ Preserves E G m J a :=
    (raw a).trans (and_congr Iff.rfl (realize_preserves E G m J a))
  have hunit : E e K := by
    refine (spec e).mpr ⟨grp.1, ?_⟩
    intro a b ha _ step
    rw [prod_eq E model grp step (grp.2.2.2.2.1 a ha).2]
  have mul (a b c : M) (ha : E a K) (hb : E b K) (ab : StepValue E m a b c) : E c K := by
    obtain ⟨aG, pa⟩ := (spec a).mp ha
    obtain ⟨bG, pb⟩ := (spec b).mp hb
    refine (spec c).mpr ⟨(prod_mem E grp ab).2.2, ?_⟩
    intro x y hx hy xy
    obtain ⟨u, hu, xu⟩ := prod_exists E model grp hx aG
    obtain ⟨v, hv, uv⟩ := prod_exists E model grp hu bG
    obtain rfl := grp.2.2.2.1 x a b u c v y hx aG bG xu ab uv xy
    exact (pa x u hx hu xu).trans (pb u v hu hv uv)
  have inv (a b : M) (ha : E a K) (hb : E b G) (_ : StepValue E m a b e)
      (ba : StepValue E m b a e) : E b K := by
    obtain ⟨aG, pa⟩ := (spec a).mp ha
    refine (spec b).mpr ⟨hb, ?_⟩
    intro x y hx hy xy
    obtain ⟨z, _, yz⟩ := prod_exists E model grp hy aG
    have eq := grp.2.2.2.1 x b a y e z x hx hb aG xy ba yz (grp.2.2.2.2.1 x hx).2
    subst z
    exact (pa y x hy hx yz).symm
  have full := generated E model grp free (fun x h => ((spec x).mp h).1) hunit mul inv
    (fun a g h => (spec g).mpr ⟨ran E (free.maps E) h, fun x y => closed a g x y h⟩)
  intro x hx
  exact (((spec x).mp (full x hx)).2 e x grp.1 hx (grp.2.2.2.2.1 x hx).1).mp unit

theorem cancel_right (model : Models E ZF) {D ds n d a b c t : M}
    (grp : GroupTable E D ds n d) (ac : StepValue E n a c t) (bc : StepValue E n b c t) :
    a = b := by
  obtain ⟨ha, hc, ht⟩ := prod_mem E grp ac
  have hb := (prod_mem E grp bc).1
  obtain ⟨i, hi, ci, _⟩ := grp.2.2.2.2.2 c hc
  obtain ⟨s, _, ts⟩ := prod_exists E model grp ht hi
  have sa := grp.2.2.2.1 a c i t d s a ha hc hi ac ci ts (grp.2.2.2.2.1 a ha).2
  have sb := grp.2.2.2.1 b c i t d s b hb hc hi bc ci ts (grp.2.2.2.2.1 b hb).2
  exact sa.symm.trans sb

end OAI.PartitionConsistency.InternalNSGeneration

end

/- InternalNSDetectorEndpoints · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Evaluating marker conjugates with the finite detector

The assignment to ambient generators takes a special marker to T, a
selected set S to A and all other generators to the identity. On any
subgroup annihilated by the parity of S its last coordinate is an internal
homomorphism. We evaluate it on both kinds of generator conjugates.
-/

namespace OAI.PartitionConsistency.InternalNSDetectorEndpoints

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalEvaluationHomomorphism InternalWordInduction
  InternalNSDetector InternalNSPrinciples InternalGroupHomComposition InternalGroupConjugation
  InternalSignedLetterValues InternalFreeUniversalProperty InternalNSGeneration

variable {M : Type*} (E : M → M → Prop)

abbrev Map (f X Y : M) := Realize E ![f, X, Y] (mapsTo 0 1 2)

def assignmentFormula : Formula 7 :=
  ((Formula.equal 5 0).imp (Formula.equal 6 2)).conj
    ((Formula.equal 5 0).neg.imp (((Formula.mem 5 1).imp (Formula.equal 6 3)).conj
      ((Formula.mem 5 1).neg.imp (Formula.equal 6 4))))

theorem exists_assignment (model : Models E ZF) {D d T A : M}
    (A0 marker S : M) (dIn : E d D) (tIn : E T D) (aIn : E A D) :
    ∃ f, Map E f A0 D ∧ (E marker A0 → EdgeSpec E f marker T) ∧
      ∀ x, E x A0 → x ≠ marker → (E x S → EdgeSpec E f x A) ∧
        (¬ E x S → EdgeSpec E f x d) := by
  classical
  let val (x : M) := if x = marker then T else if E x S then A else d
  let params := ![marker, S, T, A, d]
  have spec (x y : M) : Realize E (Fin.snoc (Fin.snoc params x) y) assignmentFormula ↔ y = val x := by
    simp only [assignmentFormula, Realize]
    change ((x = marker → y = T) ∧
      (x ≠ marker → (E x S → y = A) ∧ (¬ E x S → y = d))) ↔ y = val x
    by_cases h : x = marker
    · simp [h, val]
    · by_cases hx : E x S <;> simp [h, hx, val]
  obtain ⟨f, on, edges⟩ := exists_functionGraph E model assignmentFormula params A0
    (fun x _ => ⟨val x, (spec _ _).mpr rfl, fun y h => (spec _ _).mp h⟩)
  have edge (x y : M) : EdgeSpec E f x y ↔ E x A0 ∧ y = val x :=
    (realize_edge E ![f, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => spec x y))
  refine ⟨f, (realize_mapsTo E ![f, A0, D] 0 1 2).mpr ⟨on, ?_⟩,
    fun hx => (edge _ _).mpr ⟨hx, by simp [val]⟩, ?_⟩
  · intro x y _ h
    rw [((edge _ _).mp h).2]
    unfold val
    split
    · exact tIn
    · split
      · exact aIn
      · exact dIn
  · intro x hx ne
    exact ⟨fun h => (edge _ _).mpr ⟨hx, by simp [val, ne, h]⟩,
      fun h => (edge _ _).mpr ⟨hx, by simp [val, ne, h]⟩⟩

/-- Images of conjugates can be evaluated when the conjugator maps to an
involution in the target. This includes the identity. -/
private theorem image_conjugate (model : Models E ZF)
    {G gs m e D ds op d h t g q T a b c : M}
    (grp : GroupTable E G gs m e) (target : GroupTable E D ds op d)
    (hom : GroupHomomorphism E G D m op e d h)
    (marker : EdgeSpec E h t T) (gen : EdgeSpec E h g a) (aIn : E a D)
    (aa : StepValue E op a a d) (aT : StepValue E op a T b) (ba : StepValue E op b a c)
    (conj : Conjugates E G m e t g q) : EdgeSpec E h q c := by
  obtain ⟨i, j, hi, gi, _, gt, ji⟩ := conj
  obtain ⟨v, iv⟩ := val E hom.1 hi
  have hv := ran E hom.1 iv
  have eq := groupInverse_unique E target aIn aIn hv aa (hom.2.2 g i e a v d gi gen iv hom.2.1)
  subst v
  obtain ⟨u, ju⟩ := val E hom.1 (prod_mem E grp gt).2.2
  have eq := prod_eq E model target (hom.2.2 g t j a T u gt gen marker ju) aT
  subst u
  obtain ⟨w, qw⟩ := val E hom.1 (prod_mem E grp ji).2.2
  have eq := prod_eq E model target (hom.2.2 j i q b a w ji ju iv qw) ba
  exact eq ▸ qw

/-- Restrict an ambient homomorphism to an internal subgroup before reading
the last coordinate. All values of the resulting map are described using
the original ambient homomorphism. -/
theorem exists_zHom_on_subgroup (model : Models E ZF)
    {G m e H hs n C add zero one D square op d proj z A T AT Q h : M}
    (sub : Subgroup E G m H n) (hgrp : GroupTable E H hs n e)
    (det : Detector E C add zero one D square op d proj z A T AT Q)
    (hom : GroupHomomorphism E G D m op e d h)
    (zeroImage : ∀ x y, E x H → EdgeSpec E h x y → EdgeSpec E proj y zero) :
    ∃ k, GroupHomomorphism E H C n add e zero k ∧
      ∀ x v, EdgeSpec E k x v ↔ E x H ∧ ∃ y, EdgeSpec E h x y ∧ EdgeSpec E z y v := by
  have maps := (realize_mapsTo E ![h, G, D] 0 1 2).mp hom.1
  obtain ⟨f, on, edge⟩ := exists_graphRestriction E model maps.1 sub.1
  have restrict : GroupHomomorphism E H D n op e d f := by
    refine ⟨(realize_mapsTo E ![f, H, D] 0 1 2).mpr ⟨on, ?_⟩,
      (edge _ _).mpr ⟨hgrp.1, hom.2.1⟩, ?_⟩
    · exact fun _ _ _ hx => ran E hom.1 ((edge _ _).mp hx).2
    · intro a b c x y w step ha hb hc
      exact hom.2.2 a b c x y w (sub.2 a b c step) ((edge _ _).mp ha).2
        ((edge _ _).mp hb).2 ((edge _ _).mp hc).2
  obtain ⟨k, hk, spec⟩ := det.exists_zHom E model restrict
    (fun x y hxy => (edge x y).mp hxy |>.elim (zeroImage x y))
  refine ⟨k, hk, fun x v => (spec x v).trans (and_congr_right fun hx => ?_)⟩
  exact exists_congr fun y => and_congr_left fun _ => (edge x y).trans (and_iff_right hx)

/-- For a block S and its ambient parity map, obtain an internal
homomorphism on H distinguishing conjugates by letters in S from those by
other non-marker letters. With S empty the same construction gives the
constant-zero endpoint on those conjugates. -/
theorem exists_endpoints (model : Models E ZF)
    {G gs m e A0 gen H hs n C cs add zero one D square op d proj z A T AT Q marker t S p : M}
    (grp : GroupTable E G gs m e) (free : FreeOn E A0 G m e gen)
    (sub : Subgroup E G m H n) (hgrp : GroupTable E H hs n e)
    (bits : GroupTable E C cs add zero)
    (det : Detector E C add zero one D square op d proj z A T AT Q)
    (markerEdge : EdgeSpec E gen marker t) (avoid : ¬ E marker S)
    (parity : GroupHomomorphism E G C m add e zero p)
    (parityGen : ∀ a x, EdgeSpec E gen a x →
      (E a S → EdgeSpec E p x one) ∧ (¬ E a S → EdgeSpec E p x zero))
    (parityH : ∀ x, E x H → EdgeSpec E p x zero) :
    ∃ h k, GroupHomomorphism E G D m op e d h ∧ GroupHomomorphism E H C n add e zero k ∧
      EdgeSpec E h t T ∧ (∀ a x, EdgeSpec E gen a x → a ≠ marker →
        (E a S → EdgeSpec E h x A) ∧ (¬ E a S → EdgeSpec E h x d)) ∧
      (∀ x v, EdgeSpec E k x v ↔ E x H ∧ ∃ y, EdgeSpec E h x y ∧ EdgeSpec E z y v) ∧
      ∀ a g q, EdgeSpec E gen a g → a ≠ marker → E q H → Conjugates E G m e t g q →
        (E a S → EdgeSpec E k q one) ∧ (¬ E a S → EdgeSpec E k q zero) := by
  obtain ⟨input, inputMaps, mark, others⟩ :=
    exists_assignment E model A0 marker S det.group.1 det.tMem det.aMem
  obtain ⟨h, ⟨hom, ext⟩, _⟩ := free.2 D square op d input det.group inputMaps
  have markerVal := ext marker t T markerEdge (mark (dom E (free.maps E) markerEdge))
  have genVal (a x : M) (hx : EdgeSpec E gen a x) (ne : a ≠ marker) :
      (E a S → EdgeSpec E h x A) ∧ (¬ E a S → EdgeSpec E h x d) := by
    have vals := others a (dom E (free.maps E) hx) ne
    exact ⟨fun ha => ext a x A hx (vals.1 ha), fun ha => ext a x d hx (vals.2 ha)⟩
  obtain ⟨p', comp, compEdges⟩ := exists_composedGroupHom E model hom det.projHom
  have same : p = p' := by
    apply hom_ext E model free bits parity comp
    intro a x y hx hy
    refine (compEdges _ _).mpr ⟨ran E (free.maps E) hx, ?_⟩
    by_cases ha : E a S
    · have ne : a ≠ marker := fun h => avoid (h ▸ ha)
      have eq := single E parity.1 hy ((parityGen _ _ hx).1 ha)
      subst y
      exact ⟨A, (genVal _ _ hx ne).1 ha, det.projA⟩
    · have eq := single E parity.1 hy ((parityGen _ _ hx).2 ha)
      subst y
      by_cases ne : a = marker
      · subst a
        have eq := single E (free.maps E) hx markerEdge
        subst x
        exact ⟨T, markerVal, det.projT⟩
      · exact ⟨d, (genVal _ _ hx ne).2 ha, det.projHom.2.1⟩
  have zeroImage (x y : M) (hx : E x H) (hy : EdgeSpec E h x y) : EdgeSpec E proj y zero := by
    obtain ⟨_, y', hy', hz⟩ := (compEdges x zero).mp (same ▸ parityH x hx)
    exact single E hom.1 hy' hy ▸ hz
  obtain ⟨k, hk, kEdges⟩ := exists_zHom_on_subgroup E model sub hgrp det hom zeroImage
  refine ⟨h, k, hom, hk, markerVal, genVal, kEdges, ?_⟩
  intro a g q hg ne hq conj
  constructor
  · intro ha
    have hQ := image_conjugate E model grp det.group hom markerVal ((genVal _ _ hg ne).1 ha)
      det.aMem det.aa det.atStep det.ata conj
    exact (kEdges _ _).mpr ⟨hq, Q, hQ, det.zQ⟩
  · intro ha
    have unit := det.group.2.2.2.2.1
    have hT := image_conjugate E model grp det.group hom markerVal ((genVal _ _ hg ne).2 ha)
      det.group.1 (unit d det.group.1).1 (unit T det.tMem).1 (unit T det.tMem).2 conj
    exact (kEdges _ _).mpr ⟨hq, T, hT, det.zT⟩

end OAI.PartitionConsistency.InternalNSDetectorEndpoints

end

/- InternalNSDependence · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Finite determination of families of evaluations

The parameters of the family are sets. Agreement of two parameters on
an internally finite set determines the value of their homomorphisms
on a given element. The determining set may depend on the element, and
no simultaneous selection of such sets is made.
-/

namespace OAI.PartitionConsistency.InternalNSDependence

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalEvaluationHomomorphism InternalSignedLetterValues
  InternalNSPrinciples InternalNSGeneration InternalSetOperations InternalFiniteSets
  InternalFiniteRanges InternalFiniteUnions

variable {M : Type*} (E : M → M → Prop)

def Agree (F S T : M) : Prop := ∀ a, E a F → (E a S ↔ E a T)

def Determined (family x : M) : Prop :=
  ∃ F, Realize E ![F] finiteFormula ∧
    ∀ S T f g y, EdgeSpec E family S f → EdgeSpec E family T g →
      Agree E F S T → EdgeSpec E f x y → EdgeSpec E g x y

def agree {n : ℕ} (F S T : Fin n) : Formula n :=
  rename ![F, S, T] (.all ((Formula.mem 3 0).imp
    ((Formula.mem 3 1).iff (Formula.mem 3 2))) : Formula 3)

private theorem realize_agree {n : ℕ} (v : Fin n → M) (F S T : Fin n) :
    Realize E v (agree F S T) ↔ Agree E (v F) (v S) (v T) := by
  simp only [agree, Agree, realize_rename, Realize]
  exact forall_congr' fun _ => imp_congr_right fun _ => iff_def.symm

def determined : Formula 2 :=
  let body : Formula 8 := (edge 0 3 5).imp ((edge 0 4 6).imp
    ((agree 2 3 4).imp ((edge 5 1 7).imp (edge 6 1 7))))
  .ex ((finiteSet 2).conj (.all (.all (.all (.all (.all body))))))

private theorem realize_determined (family x : M) :
    Realize E (Fin.snoc ![family] x) determined ↔ Determined E family x := by
  simp only [determined, Determined, Realize, realize_finiteSet, realize_edge, realize_agree]
  rfl

theorem determined_single (model : Models E ZF) {family x : M} (a : M)
    (dep : ∀ S T f g y, EdgeSpec E family S f → EdgeSpec E family T g →
      (E a S ↔ E a T) → EdgeSpec E f x y → EdgeSpec E g x y) : Determined E family x := by
  obtain ⟨z, hz⟩ := model emptySet IsZFAxiom.emptySet
  have empty : EmptySpec E z := hz
  obtain ⟨F, spec⟩ := exists_adjoin E model z a
  exact ⟨F, adjoin_is_finite E model (empty_is_finite E model empty) (empty a) spec,
    fun S T f g y hf hg same => dep S T f g y hf hg (same a ((spec a).mpr (.inr rfl)))⟩

/-- Finite determination is inherited from arbitrary generators of an
internal free group by all elements, even in a nonstandard model. -/
theorem determined_all (model : Models E ZF) {B G gs m e gen D ds n d family : M}
    (grp : GroupTable E G gs m e) (free : FreeOn E B G m e gen)
    (target : GroupTable E D ds n d)
    (homs : ∀ S f, EdgeSpec E family S f → GroupHomomorphism E G D m n e d f)
    (letters : ∀ a x, EdgeSpec E gen a x → Determined E family x) :
    ∀ x, E x G → Determined E family x := by
  obtain ⟨J, raw⟩ := (realize_separation E determined).mp
    (model _ (IsZFAxiom.separation determined)) ![family] G
  have spec (x : M) : E x J ↔ E x G ∧ Determined E family x :=
    (raw x).trans (and_congr Iff.rfl (realize_determined E family x))
  have unit : E e J := by
    obtain ⟨z, hz⟩ := model emptySet IsZFAxiom.emptySet
    refine (spec e).mpr ⟨grp.1, z, empty_is_finite E model hz, ?_⟩
    intro S T f g y hf hg _ ey
    have h := homs S f hf
    exact (single E h.1 h.2.1 ey) ▸ (homs T g hg).2.1
  have mul (x y z : M) (hx : E x J) (hy : E y J) (step : StepValue E m x y z) : E z J := by
    obtain ⟨xG, F, finF, dx⟩ := (spec x).mp hx
    obtain ⟨yG, K, finK, dy⟩ := (spec y).mp hy
    obtain ⟨U, un⟩ := exists_binaryUnion E model F K
    have zG := (prod_mem E grp step).2.2
    refine (spec z).mpr ⟨zG, U, finite_union E model finF finK un, ?_⟩
    intro S T f g c hf hg same zc
    have h := homs S f hf
    have k := homs T g hg
    obtain ⟨a, xa⟩ := val E h.1 xG
    obtain ⟨b, yb⟩ := val E h.1 yG
    obtain ⟨c', zc'⟩ := val E k.1 zG
    have xa' := dx S T f g a hf hg (fun i hi => same i ((un i).mpr (.inl hi))) xa
    have yb' := dy S T f g b hf hg (fun i hi => same i ((un i).mpr (.inr hi))) yb
    have eq := prod_eq E model target (k.2.2 x y z a b c' step xa' yb' zc')
      (h.2.2 x y z a b c step xa yb zc)
    exact eq ▸ zc'
  have inv (x y : M) (hx : E x J) (hy : E y G)
      (xy : StepValue E m x y e) (yx : StepValue E m y x e) : E y J := by
    obtain ⟨xG, F, finF, dx⟩ := (spec x).mp hx
    refine (spec y).mpr ⟨hy, F, finF, ?_⟩
    intro S T f g b hf hg same yb
    have h := homs S f hf
    have k := homs T g hg
    obtain ⟨a, xa⟩ := val E h.1 xG
    obtain ⟨c, yc⟩ := val E k.1 hy
    have xa' := dx S T f g a hf hg same xa
    have eq := groupInverse_unique E target (ran E h.1 xa) (ran E k.1 yc) (ran E h.1 yb)
      (k.2.2 y x e c a d yx yc xa' k.2.1) (h.2.2 x y e a b d xy xa yb h.2.1)
    exact eq ▸ yc
  have full := generated E model grp free (fun x hx => ((spec x).mp hx).1) unit mul inv
    (fun a x hx => (spec x).mpr ⟨ran E (free.maps E) hx, letters a x hx⟩)
  exact fun x hx => ((spec x).mp (full x hx)).2

end OAI.PartitionConsistency.InternalNSDependence

end

/- InternalNSAmbientFamily · Frederico Cançado, CC BY 4.0. -/
section

/-!
# The family of ambient detector maps

Every selected set S gives a unique map from the ambient free group to
the finite detector. Replacement collects these maps. A single letter
depends only on its own membership in S, hence each group element depends
on an internally finite set of membership decisions.
-/

namespace OAI.PartitionConsistency.InternalNSAmbientFamily

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalGroupTable InternalEvaluationHomomorphism InternalNSPrinciples InternalNSGeneration
  InternalNSDetector InternalNSDetectorEndpoints InternalNSDependence

variable {M : Type*} (E : M → M → Prop)

def Ambient (G D m op e d gen marker t T A S h : M) : Prop :=
  GroupHomomorphism E G D m op e d h ∧ EdgeSpec E h t T ∧
    ∀ a x, EdgeSpec E gen a x → a ≠ marker →
      (E a S → EdgeSpec E h x A) ∧ (¬ E a S → EdgeSpec E h x d)

def ambientFormula : Formula 13 :=
  let other : Formula 15 := (edge 6 13 14).imp ((Formula.equal 13 7).neg.imp
    (((Formula.mem 13 11).imp (edge 12 14 10)).conj ((Formula.mem 13 11).neg.imp (edge 12 14 5))))
  (groupHomomorphism 0 1 2 3 4 5 12).conj ((edge 12 8 9).conj (.all (.all other)))

private theorem realize_ambientFormula (G D m op e d gen marker t T A S h : M) :
    Realize E (Fin.snoc (Fin.snoc ![G, D, m, op, e, d, gen, marker, t, T, A] S) h) ambientFormula ↔
      Ambient E G D m op e d gen marker t T A S h := by
  simp only [ambientFormula, Ambient, Realize, realize_groupHomomorphism, realize_edge]
  rfl

private theorem letter_agreement
    {A0 G D m op e d gen marker t T A S R h k a x y : M}
    (free : FreeOn E A0 G m e gen) (markerEdge : EdgeSpec E gen marker t)
    (first : Ambient E G D m op e d gen marker t T A S h)
    (second : Ambient E G D m op e d gen marker t T A R k)
    (hx : EdgeSpec E gen a x) (agree : E a S ↔ E a R) (hy : EdgeSpec E h x y) :
    EdgeSpec E k x y := by
  by_cases ne : a = marker
  · subst a
    have eq := single E (free.maps E) hx markerEdge
    subst x
    exact single E first.1.1 first.2.1 hy ▸ second.2.1
  · have left := first.2.2 a x hx ne
    have right := second.2.2 a x hx ne
    by_cases ha : E a S
    · exact single E first.1.1 (left.1 ha) hy ▸ right.1 (agree.mp ha)
    · exact single E first.1.1 (left.2 ha) hy ▸ right.2 (mt agree.mpr ha)

/-- The detector family exists internally for any parameter set P, in
particular the model's full powerset of the non-marker letters. -/
theorem exists_ambient_family (model : Models E ZF)
    {G gs m e A0 gen C add zero one D square op d proj z A T AT Q marker t : M}
    (grp : GroupTable E G gs m e) (free : FreeOn E A0 G m e gen)
    (det : Detector E C add zero one D square op d proj z A T AT Q)
    (markerEdge : EdgeSpec E gen marker t) (P : M) :
    ∃ family, Realize E ![family, P] (functionOn 0 1) ∧
      (∀ S h, EdgeSpec E family S h ↔ E S P ∧ GroupHomomorphism E G D m op e d h ∧
        EdgeSpec E h t T ∧ ∀ a x, EdgeSpec E gen a x → a ≠ marker →
          (E a S → EdgeSpec E h x A) ∧ (¬ E a S → EdgeSpec E h x d)) ∧
      ∀ x, E x G → Determined E family x := by
  let params := ![G, D, m, op, e, d, gen, marker, t, T, A]
  have spec := realize_ambientFormula E G D m op e d gen marker t T A
  have total (S : M) (_ : E S P) : ∃! h, Realize E (Fin.snoc (Fin.snoc params S) h) ambientFormula := by
    obtain ⟨input, maps, mark, others⟩ :=
      exists_assignment E model A0 marker S det.group.1 det.tMem det.aMem
    obtain ⟨h, ⟨hom, ext⟩, _⟩ := free.2 D square op d input det.group maps
    have ambient : Ambient E G D m op e d gen marker t T A S h := by
      refine ⟨hom, ext marker t T markerEdge (mark (dom E (free.maps E) markerEdge)), ?_⟩
      intro a x hx ne
      have cond := others a (dom E (free.maps E) hx) ne
      exact ⟨fun ha => ext a x A hx (cond.1 ha), fun ha => ext a x d hx (cond.2 ha)⟩
    refine ⟨h, (spec _ _).mpr ambient, ?_⟩
    intro k hk
    have other := (spec _ _).mp hk
    exact hom_ext E model free det.group other.1 hom
      (fun _ _ _ hx => letter_agreement E free markerEdge other ambient hx Iff.rfl)
  obtain ⟨family, on, edges⟩ := exists_functionGraph E model ambientFormula params P total
  have edge (S h : M) : EdgeSpec E family S h ↔ E S P ∧ Ambient E G D m op e d gen marker t T A S h :=
    (realize_edge E ![family, S, h] 0 1 2).symm.trans
      ((edges S h).trans (and_congr_right fun _ => spec S h))
  refine ⟨family, on, edge, determined_all E model grp free det.group
    (fun _ _ h => ((edge _ _).mp h).2.1) ?_⟩
  intro a x hx
  apply determined_single E model a
  intro S R h k y hs hr
  exact letter_agreement E free markerEdge ((edge _ _).mp hs).2 ((edge _ _).mp hr).2 hx

end OAI.PartitionConsistency.InternalNSAmbientFamily

end

/- InternalNSBasisFamily · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Transporting finite determination through a subgroup basis

For each parameter S, restrict the ambient evaluation to the basis of
the subgroup, read a coordinate, and extend the resulting assignment
freely. The coordinate need not be a homomorphism on the whole group.
Its values on the basis suffice to determine the second family.
-/

namespace OAI.PartitionConsistency.InternalNSBasisFamily

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalGroupTable InternalEvaluationHomomorphism InternalFreeUniversalProperty
  InternalNSPrinciples InternalNSGeneration InternalNSDependence

variable {M : Type*} (E : M → M → Prop)

/-- Agreement with the coordinate of the ambient map on basis values. -/
def Reads (basis z h k : M) : Prop :=
  ∀ a x y v, EdgeSpec E basis a x → EdgeSpec E h x y → EdgeSpec E z y v → EdgeSpec E k x v

def readsCoord {n : ℕ} (basis z h k : Fin n) : Formula n :=
  let body : Formula 8 := (edge 0 4 5).imp ((edge 2 5 6).imp ((edge 1 6 7).imp (edge 3 5 7)))
  rename ![basis, z, h, k] (.all (.all (.all (.all body))))

private theorem realize_readsCoord {n : ℕ} (v : Fin n → M) (basis z h k : Fin n) :
    Realize E v (readsCoord basis z h k) ↔ Reads E (v basis) (v z) (v h) (v k) := by
  simp only [readsCoord, Reads, realize_rename, Realize, realize_edge]
  rfl

def liftFormula : Formula 11 :=
  (groupHomomorphism 0 1 2 3 4 5 10).conj
    (.ex ((edge 8 9 11).conj (readsCoord 6 7 11 10)))

private theorem realize_liftFormula (H C n add e zero basis z ambient S k : M) :
    Realize E (Fin.snoc (Fin.snoc ![H, C, n, add, e, zero, basis, z, ambient] S) k)
      liftFormula ↔ GroupHomomorphism E H C n add e zero k ∧
        ∃ h, EdgeSpec E ambient S h ∧ Reads E basis z h k := by
  simp only [liftFormula, Realize, realize_groupHomomorphism, realize_edge, realize_readsCoord]
  rfl

theorem exists_basis_family (model : Models E ZF)
    {G m e D op d H hs n B basis C cs add zero z ambient P : M}
    (sub : Subgroup E G m H n) (hgrp : GroupTable E H hs n e)
    (hfree : FreeOn E B H n e basis) (bits : GroupTable E C cs add zero)
    (coord : Realize E ![z, D, C] (mapsTo 0 1 2))
    (on : Realize E ![ambient, P] (functionOn 0 1))
    (homs : ∀ S h, EdgeSpec E ambient S h → GroupHomomorphism E G D m op e d h)
    (dep : ∀ x, E x G → Determined E ambient x) :
    ∃ family, Realize E ![family, P] (functionOn 0 1) ∧
      (∀ S k, EdgeSpec E family S k ↔ E S P ∧ GroupHomomorphism E H C n add e zero k ∧
        ∃ h, EdgeSpec E ambient S h ∧ Reads E basis z h k) ∧
      ∀ q, E q H → Determined E family q := by
  have genMaps := hfree.maps E
  have intoG := resize E genMaps (fun _ x hx => sub.1 x (ran E genMaps hx))
  let params := ![H, C, n, add, e, zero, basis, z, ambient]
  have total (S : M) (hS : E S P) :
      ∃! k, Realize E (Fin.snoc (Fin.snoc params S) k) liftFormula := by
    obtain ⟨h, hh, unique⟩ := ((realize_functionOn E ![ambient, P] 0 1).mp on).2 S hS
    have hom := homs S h hh
    obtain ⟨track, tm, ts⟩ := exists_composition E model intoG hom.1
    obtain ⟨input, im, ispec⟩ := exists_composition E model tm coord
    obtain ⟨k, ⟨hk, ext⟩, _⟩ := hfree.2 C cs add zero input bits im
    have read : Reads E basis z h k := by
      intro a x y v ax xy yv
      have ha := dom E genMaps ax
      exact ext a x v ax ((ispec a v).mpr ⟨ha, y, (ts a y).mpr ⟨ha, x, ax, xy⟩, yv⟩)
    refine ⟨k, (realize_liftFormula E H C n add e zero basis z ambient S k).mpr
      ⟨hk, h, hh, read⟩, ?_⟩
    intro l hl
    obtain ⟨kl, g, hg, read'⟩ :=
      (realize_liftFormula E H C n add e zero basis z ambient S l).mp hl
    have eq := unique g hg
    subst g
    apply hom_ext E model hfree bits kl hk
    intro a x v ax xv
    obtain ⟨y, xy⟩ := val E hom.1 (ran E intoG ax)
    obtain ⟨w, yw⟩ := val E coord (ran E hom.1 xy)
    exact single E kl.1 (read' a x y w ax xy yw) xv ▸ read a x y w ax xy yw
  obtain ⟨family, func, raw⟩ := exists_functionGraph E model liftFormula params P total
  have spec (S k : M) : EdgeSpec E family S k ↔ E S P ∧ GroupHomomorphism E H C n add e zero k ∧
      ∃ h, EdgeSpec E ambient S h ∧ Reads E basis z h k :=
    (realize_edge E ![family, S, k] 0 1 2).symm.trans ((raw S k).trans (and_congr Iff.rfl
      (realize_liftFormula E H C n add e zero basis z ambient S k)))
  refine ⟨family, func, spec, determined_all E model hgrp hfree bits
    (fun S k h => ((spec S k).mp h).2.1) ?_⟩
  intro a x ax
  have xG := ran E intoG ax
  obtain ⟨F, fin, dx⟩ := dep x xG
  refine ⟨F, fin, ?_⟩
  intro S T k l v sk tl same xv
  obtain ⟨_, hk, h, sh, rh⟩ := (spec S k).mp sk
  obtain ⟨_, _, g, tg, rg⟩ := (spec T l).mp tl
  have hom := homs S h sh
  obtain ⟨y, xy⟩ := val E hom.1 xG
  obtain ⟨w, yw⟩ := val E coord (ran E hom.1 xy)
  have eq := single E hk.1 (rh a x y w ax xy yw) xv
  exact eq ▸ rg a x y w ax (dx S T h g y sh tg same xy) yw

end OAI.PartitionConsistency.InternalNSBasisFamily

end

/- InternalNSEssential · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Extracting canonical finite supports without choice

An input is essential if some single-coordinate change changes the output.
Every determining set contains all essential inputs. If the output at the
empty set differs from that at a particular fiber, at least one input in
that fiber is essential. The last step uses induction in the model's omega.
-/

namespace OAI.PartitionConsistency.InternalNSEssential

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalNSGeneration InternalSetOperations InternalFiniteSets InternalFiniteRanges
  InternalOmegaInduction InternalNSDependence InternalCodedFiniteSupports

variable {M : Type*} (E : M → M → Prop)

def closedRanges : Formula 3 :=
  let rangeEq : Formula 5 := .all ((Formula.mem 5 4).iff (rangeAt 3 2 5))
  .all ((functionOn 3 2).imp (.all ((subset 4 0).imp (rangeEq.imp (Formula.mem 4 1)))))

private theorem realize_closedRanges (U good n : M) :
    Realize E (Fin.snoc ![U, good] n) closedRanges ↔
      ∀ f, Realize E ![f, n] (functionOn 0 1) → ∀ s,
        (∀ x, E x s → E x U) → (∀ x, E x s ↔ RangeAt E f n x) → E s good := by
  simp only [closedRanges, Realize, realize_functionOn, realize_subset, realize_rangeAt]
  exact forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun _ =>
    imp_congr_right fun _ => imp_congr (forall_congr' fun _ => iff_def.symm) Iff.rfl

/-- Internal induction over finite subsets of a fixed carrier. -/
theorem finite_adjoin_induction (model : Models E ZF) {U good s : M}
    (base : ∀ z, EmptySpec E z → E z good)
    (step : ∀ a b x, E a good → E x U → (∀ y, E y b ↔ E y a ∨ y = x) → E b good)
    (finite : Realize E ![s] finiteFormula) (sub : ∀ x, E x s → E x U) : E s good := by
  obtain ⟨w, hw, n, hn, f, _, onto⟩ := (realize_finiteFormula E s).mp finite
  have surj := (realize_surjection E ![f, n, s] 0 1 2).mp onto
  have maps := (realize_mapsTo E ![f, n, s] 0 1 2).mp surj.1
  have claim : ∀ k, E k w → Realize E (Fin.snoc ![U, good] k) closedRanges :=
    omega_induction E model hw closedRanges ![U, good] (by
      intro z _ empty
      apply (realize_closedRanges E U good z).mpr
      intro h _ r _ spec
      apply base
      intro x hx
      obtain ⟨i, hi, _⟩ := (spec x).mp hx
      exact empty i hi) (by
      intro i j _ _ succ ih
      apply (realize_closedRanges E U good j).mpr
      intro h graph r inU spec
      obtain ⟨g, a, onG, added⟩ := exists_succRangeRestriction E model graph succ
      obtain ⟨old, oldSpec⟩ := exists_image E model onG (fun _ hx => hx)
      have ins (x : M) : E x r ↔ E x old ∨ x = a :=
        (spec x).trans ((added x).trans (or_congr (oldSpec x).symm Iff.rfl))
      have oldGood := (realize_closedRanges E U good i).mp ih g onG old
        (fun x hx => inU x ((ins x).mpr (.inl hx))) oldSpec
      exact step old r a oldGood (inU a ((ins a).mpr (.inr rfl))) ins)
  apply (realize_closedRanges E U good n).mp (claim n hn) f maps.1 s sub
  exact fun x => ⟨fun hx => surj.2 x hx, fun ⟨i, hi, e⟩ => maps.2 i x hi e⟩

def Essential (family q a : M) : Prop :=
  ∃ S T f g v, EdgeSpec E family S f ∧ EdgeSpec E family T g ∧
    (∀ b, b ≠ a → (E b S ↔ E b T)) ∧ EdgeSpec E f q v ∧ ¬ EdgeSpec E g q v

def off {n : ℕ} (S T a : Fin n) : Formula n :=
  rename ![S, T, a] (.all ((Formula.equal 3 2).neg.imp
    ((Formula.mem 3 0).iff (Formula.mem 3 1))) : Formula 3)

private theorem realize_off {n : ℕ} (v : Fin n → M) (S T a : Fin n) :
    Realize E v (off S T a) ↔ ∀ b, b ≠ v a → (E b (v S) ↔ E b (v T)) := by
  simp only [off, Realize, realize_rename]
  exact forall_congr' fun _ => imp_congr_right fun _ => iff_def.symm

def essential {n : ℕ} (family q a : Fin n) : Formula n :=
  let body : Formula 8 := (edge 0 3 5).conj ((edge 0 4 6).conj ((off 3 4 2).conj
    ((edge 5 1 7).conj (edge 6 1 7).neg)))
  rename ![family, q, a] (.ex (.ex (.ex (.ex (.ex body)))))

theorem realize_essential {n : ℕ} (v : Fin n → M) (family q a : Fin n) :
    Realize E v (essential family q a) ↔ Essential E (v family) (v q) (v a) := by
  simp only [essential, Essential, realize_rename, Realize, realize_edge, realize_off]
  rfl

theorem essential_finite (model : Models E ZF) {family q s : M}
    (dep : Determined E family q) (sub : ∀ a, E a s → Essential E family q a) :
    Realize E ![s] finiteFormula := by
  obtain ⟨F, fin, determines⟩ := dep
  apply finite_of_subset E model fin
  intro a ha
  obtain ⟨S, T, f, g, v, hf, hg, same, hv, ne⟩ := sub a ha
  by_contra h
  exact ne (determines S T f g v hf hg (fun b hb => same b (fun eq => h (eq ▸ hb))) hv)

def goodFormula : Formula 4 := .ex ((edge 0 3 4).conj (edge 4 1 2))

theorem essential_meets (model : Models E ZF) {X P family q U z v f g : M}
    (power : ∀ S, E S P ↔ ∀ a, E a S → E a X)
    (total : ∀ S, E S P → ∃ k, EdgeSpec E family S k)
    (dep : Determined E family q) (sub : ∀ x, E x U → E x X)
    (empty : EmptySpec E z) (start : EdgeSpec E family z f) (finish : EdgeSpec E family U g)
    (yes : EdgeSpec E f q v) (no : ¬ EdgeSpec E g q v) :
    ∃ a, E a U ∧ Essential E family q a := by
  classical
  by_contra none
  obtain ⟨F, finite, determines⟩ := dep
  obtain ⟨R, cut⟩ := (realize_separation E (Formula.mem 1 0 : Formula 2)).mp
    (model _ (IsZFAxiom.separation _)) ![U] F
  have inter (x : M) : E x R ↔ E x F ∧ E x U := cut x
  have finR := finite_of_subset E model finite (fun x hx => ((inter x).mp hx).1)
  obtain ⟨good, raw⟩ := (realize_separation E goodFormula).mp
    (model _ (IsZFAxiom.separation goodFormula)) ![family, q, v] P
  have spec (S : M) : E S good ↔ E S P ∧ ∃ k, EdgeSpec E family S k ∧ EdgeSpec E k q v := by
    simp only [goodFormula, Realize, realize_edge] at raw
    exact raw S
  have base (b : M) (hb : EmptySpec E b) : E b good := by
    have eq : b = z := model_extensionality E model fun x =>
      ⟨fun hx => (hb x hx).elim, fun hx => (empty x hx).elim⟩
    subst b
    exact (spec z).mpr ⟨(power z).mpr (fun a ha => (empty a ha).elim), f, start, yes⟩
  have step (S T a : M) (hS : E S good) (ha : E a U)
      (ins : ∀ y, E y T ↔ E y S ∨ y = a) : E T good := by
    obtain ⟨sp, k, hk, kv⟩ := (spec S).mp hS
    have tp : E T P := (power T).mpr fun b hb =>
      ((ins b).mp hb).elim ((power S).mp sp b) (fun eq => eq.symm ▸ sub a ha)
    obtain ⟨l, hl⟩ := total T tp
    refine (spec T).mpr ⟨tp, l, hl, ?_⟩
    by_contra bad
    exact none ⟨a, ha, S, T, k, l, v, hk, hl,
      fun b ne => by rw [ins b, or_iff_left ne], kv, bad⟩
  have goodR := finite_adjoin_induction E model base step finR (fun x hx => ((inter x).mp hx).2)
  obtain ⟨_, k, hk, kv⟩ := (spec R).mp goodR
  exact no (determines R U k g v hk finish (fun a ha => (inter a).trans (and_iff_right ha)) kv)

def Selected (r conj family i a : M) : Prop :=
  ∃ b q, EdgeSpec E r b i ∧ EdgeSpec E conj b q ∧ Essential E family q a

def selected {n : ℕ} (r conj family i a : Fin n) : Formula n :=
  rename ![r, conj, family, i, a] (.ex (.ex ((edge 0 5 3).conj
    ((edge 1 5 6).conj (essential 2 6 4)))) : Formula 5)

private theorem realize_selected {n : ℕ} (v : Fin n → M) (r conj family i a : Fin n) :
    Realize E v (selected r conj family i a) ↔
      Selected E (v r) (v conj) (v family) (v i) (v a) := by
  simp only [selected, Selected, Realize, realize_rename, realize_edge, realize_essential]
  rfl

def supportFormula : Formula 6 :=
  .all ((Formula.mem 6 5).iff ((Formula.mem 6 0).conj (selected 1 2 3 4 6)))

private theorem realize_supportFormula (X r conj family i s : M) :
    Realize E (Fin.snoc (Fin.snoc ![X, r, conj, family] i) s) supportFormula ↔
      ∀ a, E a s ↔ E a X ∧ Selected E r conj family i a := by
  simp only [supportFormula, Realize, realize_selected]
  exact forall_congr' fun _ => iff_def.symm

/-- Assemble the canonical sets by Replacement. Existence of a representative
is used one fiber at a time to verify finiteness and nonemptiness. -/
theorem exists_supports (model : Models E ZF) {X Y r H conj family : M}
    (surj : Realize E ![r, X, Y] (surjection 0 1 2))
    (maps : Realize E ![conj, X, H] (mapsTo 0 1 2))
    (dep : ∀ q, E q H → Determined E family q)
    (same : ∀ a b i q p S k v, EdgeSpec E r a i → EdgeSpec E r b i →
      EdgeSpec E conj a q → EdgeSpec E conj b p → EdgeSpec E family S k →
      EdgeSpec E k q v → EdgeSpec E k p v)
    (meets : ∀ a i q, EdgeSpec E r a i → EdgeSpec E conj a q →
      ∃ b, EdgeSpec E r b i ∧ Essential E family q b) :
    ∃ supports, FiniteSupportWitness E X Y r supports := by
  have onto := (realize_surjection E ![r, X, Y] 0 1 2).mp surj
  let params := ![X, r, conj, family]
  have total (i : M) (_ : E i Y) :
      ∃! s, Realize E (Fin.snoc (Fin.snoc params i) s) supportFormula := by
    obtain ⟨s, raw⟩ := (realize_separation E (selected 0 1 2 3 4 : Formula 5)).mp
      (model _ (IsZFAxiom.separation _)) ![r, conj, family, i] X
    have spec (a : M) : E a s ↔ E a X ∧ Selected E r conj family i a :=
      (raw a).trans (and_congr Iff.rfl (realize_selected E _ 0 1 2 3 4))
    refine ⟨s, (realize_supportFormula E X r conj family i s).mpr spec, ?_⟩
    intro t ht
    have ht' := (realize_supportFormula E X r conj family i t).mp ht
    exact model_extensionality E model fun a => (ht' a).trans (spec a).symm
  obtain ⟨supports, on, edges⟩ := exists_functionGraph E model supportFormula params Y total
  have spec (i s : M) (edge : EdgeSpec E supports i s) :
      ∀ a, E a s ↔ E a X ∧ Selected E r conj family i a :=
    (realize_supportFormula E X r conj family i s).mp
      (((edges i s).mp ((realize_edge E ![supports, i, s] 0 1 2).mpr edge)).2)
  refine ⟨supports, on, ?_, ?_⟩
  · intro i s hi edge
    obtain ⟨a, ha, ai⟩ := onto.2 i hi
    obtain ⟨q, aq⟩ := val E maps ha
    refine ⟨essential_finite E model (dep q (ran E maps aq)) ?_,
      fun x hx => ((spec i s edge x).mp hx).1⟩
    intro x hx
    obtain ⟨_, b, p, bi, bp, S, T, f, g, v, hf, hg, agree, yes, no⟩ :=
      (spec i s edge x).mp hx
    exact ⟨S, T, f, g, v, hf, hg, agree, same b a i p q S f v bi ai bp aq hf yes,
      fun h => no (same a b i q p T g v ai bi aq bp hg h)⟩
  · intro i s hi edge
    obtain ⟨a, ha, ai⟩ := onto.2 i hi
    obtain ⟨q, aq⟩ := val E maps ha
    obtain ⟨b, bi, sensitive⟩ := meets a i q ai aq
    exact ⟨b, (spec i s edge b).mpr ⟨dom E onto.1 bi, a, q, ai, aq, sensitive⟩, bi⟩

end OAI.PartitionConsistency.InternalNSEssential

end

/- InternalFreeBlockKernels · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Free-group kernels of block-coordinate assignments

This constructs the common kernel for block indicator homomorphisms in any
model of ZF, without choosing elements from the blocks. It supplies the group
and marker setup, not the free-kernel-basis or choice-extraction argument.
-/

namespace OAI.PartitionConsistency.InternalFreeBlockKernels

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalEvaluationHomomorphism InternalFreeUniversalProperty
  InternalGroupHomKernel InternalBlockIndicators InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

/-- All indicator functions for an internal set of blocks can be assembled in
one internal family, without choosing a point from any block. -/
theorem exists_blockAssignments (model : Models E ZF)
    {generators blocks target targetOne weight : M}
    (oneIn : E targetOne target) (weightIn : E weight target) :
    ∃ byBlock assignments,
      Realize E ![byBlock, blocks] (functionOn 0 1) ∧
      (∀ block assignment, EdgeSpec E byBlock block assignment ↔ E block blocks ∧
        IndicatorSpec E generators targetOne weight block assignment) ∧
      (∀ assignment, E assignment assignments ↔
        ∃ block, E block blocks ∧ EdgeSpec E byBlock block assignment) ∧
      ∀ assignment, E assignment assignments → Realize E ![assignment, generators, target] (mapsTo 0 1 2) := by
  have total (block : M) (_ : E block blocks) :
      ∃! assignment, Realize E (Fin.snoc (Fin.snoc ![generators, targetOne, weight] block) assignment) indicatorSpec := by
    obtain ⟨assignment, _, spec⟩ := exists_indicator E model oneIn weightIn
      (domain := generators) (selected := block)
    refine ⟨assignment, (realize_indicatorSpec E generators targetOne weight block assignment).mpr spec, ?_⟩
    intro other h
    have otherSpec := (realize_indicatorSpec E generators targetOne weight block other).mp h
    exact graph_eq_of_edges E model otherSpec.1 spec.1 fun x y => (otherSpec.2 x y).trans (spec.2 x y).symm
  obtain ⟨byBlock, on, edges⟩ := exists_functionGraph E model indicatorSpec ![generators, targetOne, weight] blocks total
  have blockSpec (block assignment : M) : EdgeSpec E byBlock block assignment ↔
      E block blocks ∧ IndicatorSpec E generators targetOne weight block assignment :=
    (realize_edge E ![byBlock, block, assignment] 0 1 2).symm.trans
      ((edges block assignment).trans (and_congr_right fun _ =>
        realize_indicatorSpec E generators targetOne weight block assignment))
  obtain ⟨assignments, familySpec⟩ := exists_image E model on (fun _ h => h)
  refine ⟨byBlock, assignments, on, blockSpec, familySpec, ?_⟩
  intro assignment h
  obtain ⟨block, _, edge⟩ := (familySpec assignment).mp h
  have indicator := ((blockSpec block assignment).mp edge).2
  apply (realize_mapsTo E ![assignment, generators, target] 0 1 2).mpr
  refine ⟨indicator.1, ?_⟩
  intro x y _ val
  rcases ((indicator.2 x y).mp val).2 with ⟨_, eq⟩ | ⟨_, eq⟩
  · exact eq.symm ▸ weightIn
  · exact eq.symm ▸ oneIn

/-- Block-coordinate homomorphisms on an internal free group have a common
internal normal kernel. A generator outside every block lies in the kernel;
a generator in a block lies outside it when the target value is nonidentity. -/
theorem exists_freeBlockKernel (model : Models E ZF)
    {generators blocks target targetSquare targetOp targetOne weight : M}
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (weightIn : E weight target) (weightDistinct : weight ≠ targetOne) :
    ∃ source sourceSquare sourceOp sourceOne genMap kernel kernelSquare kernelOp,
      GroupTable E source sourceSquare sourceOp sourceOne ∧
      Realize E ![genMap, generators, source] (injection 0 1 2) ∧
      (∀ carrier targetSquare' targetOp' unit assignment,
        Realize E ![carrier, targetSquare', targetOp', unit] (groupTable 0 1 2 3) →
        Realize E ![assignment, generators, carrier] (mapsTo 0 1 2) →
        ∃! hom, GroupHomomorphism E source carrier sourceOp targetOp' sourceOne unit hom ∧
          ExtendsGeneratorMap E genMap assignment hom) ∧
      GroupTable E kernel kernelSquare kernelOp sourceOne ∧
      (∀ x, E x kernel → E x source) ∧
      (∃ byBlock assignments homGraph homFamily,
        Realize E ![byBlock, blocks] (functionOn 0 1) ∧
        (∀ block assignment, EdgeSpec E byBlock block assignment ↔ E block blocks ∧
          IndicatorSpec E generators targetOne weight block assignment) ∧
        (∀ assignment, E assignment assignments ↔
          ∃ block, E block blocks ∧ EdgeSpec E byBlock block assignment) ∧
        Realize E ![homGraph, assignments] (functionOn 0 1) ∧
        (∀ assignment hom, EdgeSpec E homGraph assignment hom ↔ E assignment assignments ∧
          GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom ∧
            ExtendsGeneratorMap E genMap assignment hom) ∧
        (∀ hom, E hom homFamily ↔
          ∃ assignment, E assignment assignments ∧ EdgeSpec E homGraph assignment hom) ∧
        ∀ x, E x kernel ↔ E x source ∧ ∀ hom, E hom homFamily → EdgeSpec E hom x targetOne) ∧
      (∀ a b c, StepValue E kernelOp a b c → StepValue E sourceOp a b c) ∧
      (∀ a b c, E a kernel → E b kernel → StepValue E sourceOp a b c → StepValue E kernelOp a b c) ∧
      (∀ g inv k intermediate conjugate, E g source → E inv source → E k kernel →
        StepValue E sourceOp g inv sourceOne → StepValue E sourceOp g k intermediate →
        StepValue E sourceOp intermediate inv conjugate → E conjugate kernel) ∧
      (∀ marker word, E marker generators → (∀ block, E block blocks → ¬ E marker block) →
        EdgeSpec E genMap marker word → E word kernel) ∧
      ∀ block generator word, E block blocks → E generator generators → E generator block →
        EdgeSpec E genMap generator word → ¬ E word kernel := by
  obtain ⟨byBlock, assignments, byBlockOn, blockSpec, assignmentSpec, maps⟩ :=
    exists_blockAssignments E model targetGroup.1 weightIn (generators := generators) (blocks := blocks)
  obtain ⟨source, sourceSquare, sourceOp, sourceOne, genMap, homGraph, homFamily, kernel, kernelSquare,
    kernelOp, sourceGroup, genInj, universal, homOn, homSpec, homFamilySpec, kernelSpec, kernelGroup, forward,
    backward, normal⟩ := freeGroup_commonKernel_of_assignments E model targetGroup maps
  refine ⟨source, sourceSquare, sourceOp, sourceOne, genMap, kernel, kernelSquare, kernelOp,
    sourceGroup, genInj, universal, kernelGroup, (fun x hx => ((kernelSpec x).mp hx).1),
    ⟨byBlock, assignments, homGraph, homFamily, byBlockOn, blockSpec, assignmentSpec, homOn, homSpec,
      homFamilySpec, kernelSpec⟩, forward, backward, normal, ?_, ?_⟩
  · intro marker word markerIn outside genEdge
    have genMaps := ((realize_injection E ![genMap, generators, source] 0 1 2).mp genInj).1
    have wordIn := ((realize_mapsTo E ![genMap, generators, source] 0 1 2).mp genMaps).2
      marker word markerIn genEdge
    apply (kernelSpec word).mpr
    refine ⟨wordIn, ?_⟩
    intro hom homIn
    obtain ⟨assignment, assignmentIn, homEdge⟩ := (homFamilySpec hom).mp homIn
    obtain ⟨block, blockIn, blockEdge⟩ := (assignmentSpec assignment).mp assignmentIn
    have indicator := ((blockSpec block assignment).mp blockEdge).2
    have assigned := (indicator.2 marker targetOne).mpr ⟨markerIn, .inr ⟨outside block blockIn, rfl⟩⟩
    exact ((homSpec assignment hom).mp homEdge).2.2 marker word targetOne genEdge assigned
  · intro block generator word blockIn generatorIn inBlock genEdge wordKernel
    obtain ⟨assignment, assignmentEdge, _⟩ :=
      ((realize_functionOn E ![byBlock, blocks] 0 1).mp byBlockOn).2 block blockIn
    have indicator := ((blockSpec block assignment).mp assignmentEdge).2
    have assignmentIn := (assignmentSpec assignment).mpr ⟨block, blockIn, assignmentEdge⟩
    obtain ⟨hom, homEdge, _⟩ := ((realize_functionOn E ![homGraph, assignments] 0 1).mp homOn).2
      assignment assignmentIn
    have homIn := (homFamilySpec hom).mpr ⟨assignment, assignmentIn, homEdge⟩
    have homData := ((homSpec assignment hom).mp homEdge).2
    have assigned := (indicator.2 generator weight).mpr ⟨generatorIn, .inl ⟨inBlock, rfl⟩⟩
    have imageWeight := homData.2 generator word weight genEdge assigned
    have imageOne := ((kernelSpec word).mp wordKernel).2 hom homIn
    have on := ((realize_mapsTo E ![hom, source, target] 0 1 2).mp homData.1.1).1
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![hom, source] 0 1).mp on).2 word ((kernelSpec word).mp wordKernel).1
    exact weightDistinct ((unique weight imageWeight).trans (unique targetOne imageOne).symm)

end OAI.PartitionConsistency.InternalFreeBlockKernels

end

/- InternalConjugateWeight · Frederico Cançado, CC BY 4.0. -/
section

/-! Homomorphisms preserve the value of a conjugated element whose image is central. -/

namespace OAI.PartitionConsistency.InternalConjugateWeight

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalWordFold
  InternalGroupTable InternalGroupBridge InternalGroupConjugation InternalEvaluationHomomorphism

variable {M : Type*} (E : M → M → Prop)

/-- If the image of a marker is central, its conjugates have that same image. -/
theorem hom_conjugates_have_central_value (model : Models E ZF)
    {source sourceSquare sourceOp sourceOne target targetSquare targetOp targetOne hom marker weight : M}
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (homSpec : GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom)
    (markerIn : E marker source) (weightIn : E weight target) (markerValue : EdgeSpec E hom marker weight)
    (central : ∀ x left right, E x target → StepValue E targetOp weight x left →
      StepValue E targetOp x weight right → left = right)
    {g result : M} (gIn : E g source) (conjugate : Conjugates E source sourceOp sourceOne marker g result) :
    EdgeSpec E hom result weight := by
  let := groupStructure E model targetGroup
  let weight' : Carrier E (carrier := target) := ⟨weight, weightIn⟩
  have sourceCart : Realize E ![sourceSquare, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![sourceSquare, source, source] 0 1 2).mpr
      ((realize_cartesian E ![sourceSquare, source] 0 1 1).mp sourceGroup.2.1)
  have sourceResult {a b c : M} (ha : E a source) (hb : E b source)
      (step : StepValue E sourceOp a b c) : E c source := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![sourceSquare, source, source] 0 1 2).mp sourceCart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![sourceOp, sourceSquare, source] 0 1 2).mp sourceGroup.2.2.1).2 pair c hp edge
  obtain ⟨inv, mid, invIn, gi, _, gm, last⟩ := conjugate
  have midIn := sourceResult gIn markerIn gm
  have resultIn := sourceResult midIn invIn last
  have info := (realize_mapsTo E ![hom, source, target] 0 1 2).mp homSpec.1
  have on := (realize_functionOn E ![hom, source] 0 1).mp info.1
  obtain ⟨gv, gEdge, _⟩ := on.2 g gIn
  obtain ⟨iv, iEdge, _⟩ := on.2 inv invIn
  obtain ⟨mv, mEdge, _⟩ := on.2 mid midIn
  obtain ⟨rv, rEdge, _⟩ := on.2 result resultIn
  let gv' : Carrier E (carrier := target) := ⟨gv, info.2 g gv gIn gEdge⟩
  let iv' : Carrier E (carrier := target) := ⟨iv, info.2 inv iv invIn iEdge⟩
  let mv' : Carrier E (carrier := target) := ⟨mv, info.2 mid mv midIn mEdge⟩
  let rv' : Carrier E (carrier := target) := ⟨rv, info.2 result rv resultIn rEdge⟩
  have inverseStep := homSpec.2.2 g inv sourceOne gv iv targetOne gi gEdge iEdge homSpec.2.1
  have firstStep := homSpec.2.2 g marker mid gv weight mv gm gEdge markerValue mEdge
  have finalStep := homSpec.2.2 mid inv result mv iv rv last mEdge iEdge rEdge
  have invEq : gv' * iv' = 1 := (group_mul_spec E model targetGroup gv' iv' (unitEl E targetGroup)).mp inverseStep
  have firstEq : gv' * weight' = mv' := (group_mul_spec E model targetGroup gv' weight' mv').mp firstStep
  have finalEq : mv' * iv' = rv' := (group_mul_spec E model targetGroup mv' iv' rv').mp finalStep
  have comm : weight' * gv' = gv' * weight' := by
    apply Subtype.ext
    exact central gv _ _ gv'.property (mul_spec E model targetGroup weight' gv')
      (mul_spec E model targetGroup gv' weight')
  have rvEq : rv' = weight' := by
    calc
      rv' = mv' * iv' := finalEq.symm
      _ = (gv' * weight') * iv' := by rw [firstEq]
      _ = (weight' * gv') * iv' := by rw [comm]
      _ = weight' * (gv' * iv') := by rw [mul_assoc]
      _ = weight' := by rw [invEq, mul_one]
  have eq : rv = weight := congrArg Subtype.val rvEq
  exact eq ▸ rEdge

end OAI.PartitionConsistency.InternalConjugateWeight

end

/- InternalNSKernel · Frederico Cançado, CC BY 4.0. -/
section

/-!
# The parity kernel attached to a surjection

For a map r from X onto Y we freely generate on X with one extra marker.
The subgroup H is the common kernel of the two-valued homomorphisms for
the fibers of r. The marker conjugates indexed by X belong to H. Within a
fiber they are conjugate in H, so every homomorphism from H to the
two-element group gives them a common value.
-/

namespace OAI.PartitionConsistency.InternalNSKernel

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalEvaluationHomomorphism InternalNSGeneration
  InternalNSPrinciples InternalGroupConjugation InternalGroupBridge InternalGroupInnerHom
  InternalFiniteSets InternalFreeBlockKernels InternalConjugateWeight InternalSignedLetterValues

variable {M : Type*} (E : M → M → Prop)

/-- Data for the parity-kernel construction, including constancy of every
two-valued character on the generator conjugates of each fiber. -/
structure Kernel (r X Y A0 C add zero one G gs m e gen H hs n t conj : M) : Prop where
  group : GroupTable E G gs m e
  free : FreeOn E A0 G m e gen
  hgroup : GroupTable E H hs n e
  sub : Subgroup E G m H n
  normal : Normal E G m e H
  markerEdge : EdgeSpec E gen X t
  conjMaps : Realize E ![conj, X, H] (mapsTo 0 1 2)
  conjSpec : ∀ a q, EdgeSpec E conj a q →
    ∃ g, EdgeSpec E gen a g ∧ Conjugates E G m e t g q
  parity : ∀ i, E i Y → ∃ p, GroupHomomorphism E G C m add e zero p ∧
    (∀ a x, EdgeSpec E gen a x →
      (EdgeSpec E r a i → EdgeSpec E p x one) ∧ (¬ EdgeSpec E r a i → EdgeSpec E p x zero)) ∧
    ∀ x, E x H → EdgeSpec E p x zero
  same : ∀ a a' i q q' k v, EdgeSpec E r a i → EdgeSpec E r a' i →
    EdgeSpec E conj a q → EdgeSpec E conj a' q' → GroupHomomorphism E H C n add e zero k →
    EdgeSpec E k q v → EdgeSpec E k q' v

/-- Separation builds a fiber and Replacement collects the fibers as a set.
The domain condition is redundant for edges of an internal map. -/
theorem exists_fibers (model : Models E ZF) {r X Y : M}
    (maps : Realize E ![r, X, Y] (mapsTo 0 1 2)) :
    ∃ blocks, (∀ i, E i Y → ∃ S, E S blocks ∧ ∀ a, E a S ↔ EdgeSpec E r a i) ∧
      ∀ S, E S blocks → ∃ i, E i Y ∧ ∀ a, E a S ↔ EdgeSpec E r a i := by
  let φ : Formula 3 := .all ((Formula.mem 3 2).iff (edge 0 3 1))
  have spec (i S : M) : Realize E (Fin.snoc (Fin.snoc ![r] i) S) φ ↔
      ∀ a, E a S ↔ EdgeSpec E r a i := by
    simp only [φ, Realize, realize_edge]
    exact forall_congr' fun _ => iff_def.symm
  let ψ : Formula 3 := edge 0 2 1
  have total (i : M) (_ : E i Y) : ∃! S, Realize E (Fin.snoc (Fin.snoc ![r] i) S) φ := by
    obtain ⟨S, hS⟩ := (realize_separation E ψ).mp (model _ (IsZFAxiom.separation ψ)) ![r, i] X
    have hs (a : M) : E a S ↔ EdgeSpec E r a i := by
      have h : E a S ↔ E a X ∧ EdgeSpec E r a i :=
        (hS a).trans (and_congr_right fun _ => realize_edge E _ 0 2 1)
      exact h.trans ⟨And.right, fun he => ⟨dom E maps he, he⟩⟩
    refine ⟨S, (spec _ _).mpr hs, fun u hu => model_extensionality E model fun a => ?_⟩
    exact (((spec _ _).mp hu) a).trans (hs a).symm
  obtain ⟨blocks, hBlocks⟩ := (realize_replacement E φ).mp
    (model _ (IsZFAxiom.replacement φ)) ![r] Y total
  refine ⟨blocks, ?_, ?_⟩
  · intro i hi
    obtain ⟨S, hs, _⟩ := total i hi
    exact ⟨S, (hBlocks _).mpr ⟨i, hi, hs⟩, (spec _ _).mp hs⟩
  · intro S hS
    obtain ⟨i, hi, hs⟩ := (hBlocks _).mp hS
    exact ⟨i, hi, (spec _ _).mp hs⟩

/-- Ambient conjugacy by a subgroup element gives conjugacy for the
inherited operation. -/
private theorem conjugates_in_subgroup (model : Models E ZF)
    {G gs m e H hs n q u q' : M}
    (grp : GroupTable E G gs m e) (hgrp : GroupTable E H hs n e)
    (sub : Subgroup E G m H n) (hq : E q H) (hu : E u H)
    (hc : Conjugates E G m e q u q') : Conjugates E H n e q u q' := by
  obtain ⟨v, hv, uv, vu⟩ := hgrp.2.2.2.2.2 u hu
  obtain ⟨v', w, hv', uv', _, uw, wv'⟩ := hc
  have eq := groupInverse_unique E grp (sub.1 u hu) (sub.1 v hv) hv' (sub.2 _ _ _ vu) uv'
  subst v'
  obtain ⟨w', hw', uw'⟩ := prod_exists E model hgrp hu hq
  have eq := prod_eq E model grp (sub.2 _ _ _ uw') uw
  subst w
  obtain ⟨out, _, step⟩ := prod_exists E model hgrp hw' hv
  have eq := prod_eq E model grp (sub.2 _ _ _ step) wv'
  exact ⟨v, w', hv, uv, vu, uw', eq ▸ step⟩

/-- The two ambient conjugators have identical values under every
homomorphism in the family, so their quotient belongs to the common kernel. -/
private theorem common_kernel_conjugacy (model : Models E ZF)
    {G gs m e H hs n C cs add zero family t g r q s : M}
    (grp : GroupTable E G gs m e) (hgrp : GroupTable E H hs n e)
    (sub : Subgroup E G m H n) (bits : GroupTable E C cs add zero)
    (kernel : ∀ x, E x H ↔ E x G ∧ ∀ p, E p family → EdgeSpec E p x zero)
    (agree : ∀ p, E p family → GroupHomomorphism E G C m add e zero p ∧
      ∃ v, EdgeSpec E p g v ∧ EdgeSpec E p r v)
    (ht : E t G) (hg : E g G) (hr : E r G) (hq : E q H) (hs' : E s H)
    (cg : Conjugates E G m e t g q) (cr : Conjugates E G m e t r s) :
    ∃ u, E u H ∧ Conjugates E H n e q u s := by
  let := groupStructure E model grp
  let a : Carrier E (carrier := G) := ⟨g, hg⟩
  let b : Carrier E (carrier := G) := ⟨r, hr⟩
  let t' : Carrier E (carrier := G) := ⟨t, ht⟩
  let q' : Carrier E (carrier := G) := ⟨q, sub.1 q hq⟩
  let s' : Carrier E (carrier := G) := ⟨s, sub.1 s hs'⟩
  let inv := a⁻¹
  let u := b * a⁻¹
  have mem : E (u : M) H := by
    refine (kernel _).mpr ⟨u.property, ?_⟩
    intro p hp
    obtain ⟨hom, v, gv, rv⟩ := agree p hp
    obtain ⟨w, iw⟩ := val E hom.1 (a⁻¹).property
    obtain ⟨z, uz⟩ := val E hom.1 u.property
    have vw := hom.2.2 g inv e v w zero (group_inv_spec E model grp a).2 gv iw hom.2.1
    have vz := hom.2.2 r inv u v w z (mul_spec E model grp b a⁻¹) rv iw uz
    exact prod_eq E model bits vz vw ▸ uz
  refine ⟨u, mem, conjugates_in_subgroup E model grp hgrp sub hq mem ?_⟩
  have eqG := (conjugates_iff_group E model grp a t' q').mp cg
  have eqR := (conjugates_iff_group E model grp b t' s').mp cr
  apply (conjugates_iff_group E model grp u q' s').mpr
  rw [eqG, eqR]
  dsimp [u]
  group

private theorem comm (model : Models E ZF) {C cs add zero one v : M}
    (bits : GroupTable E C cs add zero) (pair : PairSpec E C zero one) (hv : E v C) :
    ∀ x l r, E x C → StepValue E add v x l → StepValue E add x v r → l = r := by
  intro x l r hx hl hr
  have unit := bits.2.2.2.2.1
  rcases (pair v).mp hv with h | h
  · subst v
    exact (prod_eq E model bits hl (unit x hx).1).trans (prod_eq E model bits (unit x hx).2 hr)
  · subst v
    rcases (pair x).mp hx with h | h
    · subst x
      exact (prod_eq E model bits hl (unit one hv).2).trans (prod_eq E model bits (unit one hv).1 hr)
    · subst x
      exact prod_eq E model bits hl hr

/-- Construct the free group, its normal parity kernel, the conjugate graph
and the blockwise parity homomorphisms, without choosing a point of any fiber. -/
theorem exists_kernel (model : Models E ZF) {r X Y A0 C cs add zero one : M}
    (surj : Realize E ![r, X, Y] (surjection 0 1 2))
    (letters : ∀ x, E x A0 ↔ E x X ∨ x = X)
    (bits : GroupTable E C cs add zero) (hne : zero ≠ one) (pair : PairSpec E C zero one) :
    ∃ G gs m e gen H hs n t conj, Kernel E r X Y A0 C add zero one G gs m e gen H hs n t conj := by
  have maps := ((realize_surjection E ![r, X, Y] 0 1 2).mp surj).1
  obtain ⟨blocks, getBlock, blockFiber⟩ := exists_fibers E model maps
  have oneIn : E one C := (pair _).mpr (.inr rfl)
  obtain ⟨G, gs, m, e, gen, H, hs, n, grp, inj, universal, hgrp, hsub,
    ⟨byBlock, inputs, homGraph, family, on, indSpec, inputsSpec, homOn, homSpec, famSpec, kernel⟩,
    inherited, _, normal, marker, _⟩ :=
    exists_freeBlockKernel E model bits oneIn hne.symm (generators := A0) (blocks := blocks)
  have free : FreeOn E A0 G m e gen :=
    ⟨inj, fun D ds op d input target => universal D ds op d input
      ((realize_groupTable E ![D, ds, op, d] 0 1 2 3).mpr target)⟩
  have sub : Subgroup E G m H n := ⟨hsub, inherited⟩
  have xIn := (letters X).mpr (.inr rfl)
  have avoid (S : M) (hS : E S blocks) : ¬ E X S := by
    obtain ⟨i, _, fiber⟩ := blockFiber S hS
    exact fun h => mem_irrefl E model X (dom E maps ((fiber _).mp h))
  obtain ⟨t, markerEdge⟩ := val E (free.maps E) xIn
  have ht := marker X t xIn avoid markerEdge
  obtain ⟨full, fullMaps, fullEdges⟩ := exists_conjugationGraph E model grp ht hsub normal
  obtain ⟨all, allMaps, allEdges⟩ := exists_composition E model (free.maps E) fullMaps
  have allInfo := (realize_mapsTo E ![all, A0, H] 0 1 2).mp allMaps
  have subset (a : M) (ha : E a X) := (letters a).mpr (Or.inl ha)
  obtain ⟨conj, conjOn, conjEdges⟩ := exists_graphRestriction E model allInfo.1 subset
  have conjMaps : Realize E ![conj, X, H] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![conj, X, H] 0 1 2).mpr
      ⟨conjOn, fun _ _ _ h => ran E allMaps ((conjEdges _ _).mp h).2⟩
  have conjSpec (a q : M) (h : EdgeSpec E conj a q) :
      ∃ g, EdgeSpec E gen a g ∧ Conjugates E G m e t g q := by
    obtain ⟨_, g, hg, gq⟩ := (allEdges _ _).mp ((conjEdges _ _).mp h).2
    exact ⟨g, hg, ((fullEdges _ _).mp gq).2⟩
  refine ⟨G, gs, m, e, gen, H, hs, n, t, conj,
    ⟨grp, free, hgrp, sub, normal, markerEdge, conjMaps, conjSpec, ?_, ?_⟩⟩
  · intro i hi
    obtain ⟨S, hS, fiber⟩ := getBlock i hi
    obtain ⟨input, edge, _⟩ := ((realize_functionOn E ![byBlock, blocks] 0 1).mp on).2 S hS
    have hInput := (inputsSpec _).mpr ⟨S, hS, edge⟩
    have ind := ((indSpec _ _).mp edge).2
    obtain ⟨p, hEdge, _⟩ := ((realize_functionOn E ![homGraph, inputs] 0 1).mp homOn).2 input hInput
    obtain ⟨_, hom, ext⟩ := (homSpec _ _).mp hEdge
    have hp := (famSpec _).mpr ⟨input, hInput, hEdge⟩
    refine ⟨p, hom, ?_, fun x hx => ((kernel _).mp hx).2 _ hp⟩
    intro a x hx
    have ha := dom E (free.maps E) hx
    exact ⟨fun h => ext a x one hx ((ind.2 _ _).mpr ⟨ha, .inl ⟨(fiber _).mpr h, rfl⟩⟩),
      fun h => ext a x zero hx ((ind.2 _ _).mpr ⟨ha, .inr ⟨mt (fiber _).mp h, rfl⟩⟩)⟩
  · intro a b i q s k v ai bi aq bs hom qv
    obtain ⟨g, ag, cg⟩ := conjSpec a q aq
    obtain ⟨g', bg, cr⟩ := conjSpec b s bs
    have agree (p : M) (hp : E p family) :
        GroupHomomorphism E G C m add e zero p ∧ ∃ w, EdgeSpec E p g w ∧ EdgeSpec E p g' w := by
      obtain ⟨input, hInput, hEdge⟩ := (famSpec _).mp hp
      obtain ⟨S, hS, edge⟩ := (inputsSpec _).mp hInput
      obtain ⟨j, _, fiber⟩ := blockFiber S hS
      have ind := ((indSpec _ _).mp edge).2
      obtain ⟨_, hp', ext⟩ := (homSpec _ _).mp hEdge
      have ha := dom E (free.maps E) ag
      have hb := dom E (free.maps E) bg
      refine ⟨hp', ?_⟩
      by_cases h : i = j
      · subst j
        exact ⟨one, ext _ _ _ ag ((ind.2 _ _).mpr ⟨ha, .inl ⟨(fiber _).mpr ai, rfl⟩⟩),
          ext _ _ _ bg ((ind.2 _ _).mpr ⟨hb, .inl ⟨(fiber _).mpr bi, rfl⟩⟩)⟩
      · have na : ¬ E a S := fun hS => h (single E maps ai ((fiber _).mp hS))
        have nb : ¬ E b S := fun hS => h (single E maps bi ((fiber _).mp hS))
        exact ⟨zero, ext _ _ _ ag ((ind.2 _ _).mpr ⟨ha, .inr ⟨na, rfl⟩⟩),
          ext _ _ _ bg ((ind.2 _ _).mpr ⟨hb, .inr ⟨nb, rfl⟩⟩)⟩
    have hq := ran E conjMaps aq
    obtain ⟨u, hu, hc⟩ := common_kernel_conjugacy E model grp hgrp sub bits kernel agree
      (hsub _ ht) (ran E (free.maps E) ag) (ran E (free.maps E) bg) hq (ran E conjMaps bs) cg cr
    have hv := ran E hom.1 qv
    exact hom_conjugates_have_central_value E model hgrp bits hom hq hv qv
      (comm E model bits pair hv) hu hc

end OAI.PartitionConsistency.InternalNSKernel

end

/- InternalNSChoice · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Choice from the normal-subgroup form of Nielsen–Schreier

For a surjection, add a marker and take the common kernel of the parity
characters of the fibers. Given a basis of this normal subgroup, each
subset of the domain produces a two-valued character by evaluating the
basis in a finite group and reading a coordinate.

On a marker conjugate, the character is independent of the representative
within its fiber. It changes from zero to one between the empty parameter
and that fiber. Its essential inputs form a canonical finite set meeting
the fiber. This supplies the finite supports needed for Choice in ZF.
-/

namespace OAI.PartitionConsistency.InternalNSChoice

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalSetOperations InternalFiniteSets InternalGroupTable InternalEvaluationHomomorphism
  InternalGroupHomComposition InternalNSPrinciples InternalNSGeneration InternalNSDetector
  InternalNSDetectorEndpoints InternalNSKernel InternalNSDependence InternalNSAmbientFamily
  InternalNSBasisFamily InternalNSEssential InternalCodedFiniteSupports

variable {M : Type*} (E : M → M → Prop)

/-- A basis for the parity kernel suffices to obtain finite sets meeting
all the fibers of this particular surjection. -/
theorem supports_of_kernel_basis (model : Models E ZF)
    {r X Y A0 C cs add zero one G gs m e gen H hs n t conj B basis
      D square op d proj z A T AT Q : M}
    (surj : Realize E ![r, X, Y] (surjection 0 1 2))
    (bits : GroupTable E C cs add zero) (hne : zero ≠ one)
    (det : Detector E C add zero one D square op d proj z A T AT Q)
    (ker : Kernel E r X Y A0 C add zero one G gs m e gen H hs n t conj)
    (free : FreeOn E B H n e basis) :
    ∃ supports, FiniteSupportWitness E X Y r supports := by
  have maps := ((realize_surjection E ![r, X, Y] 0 1 2).mp surj).1
  obtain ⟨P, power⟩ := exists_powerSet E model X
  obtain ⟨ambient, on, amb, adep⟩ :=
    exists_ambient_family E model ker.group ker.free det ker.markerEdge P
  obtain ⟨family, func, spec, dep⟩ :=
    exists_basis_family E model ker.sub ker.hgroup free bits det.zMaps on
      (fun S h sh => ((amb S h).mp sh).2.1) adep
  have total (S : M) (hS : E S P) : ∃ k, EdgeSpec E family S k :=
    (((realize_functionOn E ![family, P] 0 1).mp func).2 S hS).exists
  have endpoint (S p : M) (hS : E S P)
      (hom : GroupHomomorphism E G C m add e zero p)
      (letters : ∀ a x, EdgeSpec E gen a x →
        (E a S → EdgeSpec E p x one) ∧ (¬ E a S → EdgeSpec E p x zero))
      (vanish : ∀ x, E x H → EdgeSpec E p x zero) :
      ∃ k, EdgeSpec E family S k ∧
        ∀ a q, EdgeSpec E conj a q →
          (E a S → EdgeSpec E k q one) ∧ (¬ E a S → EdgeSpec E k q zero) := by
    have outside : ¬ E X S := fun h => mem_irrefl E model X ((power S).mp hS X h)
    obtain ⟨h, k, hh, hk, mark, others, read, value⟩ :=
      exists_endpoints E model ker.group ker.free ker.sub ker.hgroup bits det ker.markerEdge
        outside hom letters vanish
    have sh := (amb S h).mpr ⟨hS, hh, mark, others⟩
    have compat : Reads E basis z h k := fun _ x y v ax xy yv =>
      (read x v).mpr ⟨ran E (free.maps E) ax, y, xy, yv⟩
    refine ⟨k, (spec S k).mpr ⟨hS, hk, h, sh, compat⟩, ?_⟩
    intro a q aq
    obtain ⟨g, ag, cg⟩ := ker.conjSpec a q aq
    have ne : a ≠ X := by
      have ha := dom E ker.conjMaps aq
      intro eq
      subst a
      exact mem_irrefl E model X ha
    exact value a g q ag ne (ran E ker.conjMaps aq) cg
  obtain ⟨empty, emptySpec⟩ := model emptySet IsZFAxiom.emptySet
  have emp : EmptySpec E empty := emptySpec
  obtain ⟨const, hc, edges⟩ := exists_constantGroupHom E model ker.group bits
  obtain ⟨start, hstart, startVal⟩ := endpoint empty const
    ((power empty).mpr (fun x hx => (emp x hx).elim)) hc
    (fun a x ax => ⟨fun h => (emp a h).elim,
      fun _ => (edges x zero).mpr ⟨ran E (ker.free.maps E) ax, rfl⟩⟩)
    (fun x hx => (edges x zero).mpr ⟨ker.sub.1 x hx, rfl⟩)
  obtain ⟨_, fiber, _⟩ := exists_fibers E model maps
  apply exists_supports E model surj ker.conjMaps dep
  · intro a b i q u S k v ai bi aq bu sk
    exact ker.same a b i q u k v ai bi aq bu ((spec S k).mp sk).2.1
  intro a i q ai aq
  have hi := ran E maps ai
  obtain ⟨U, _, fibers⟩ := fiber i hi
  have subU (x : M) (hx : E x U) : E x X := dom E maps ((fibers x).mp hx)
  obtain ⟨p, hp, letters, vanish⟩ := ker.parity i hi
  obtain ⟨finish, hfinish, endVal⟩ := endpoint U p ((power U).mpr subU) hp (by
    intro b x bx
    rw [fibers b]
    exact letters b x bx) vanish
  have yes := (startVal a q aq).2 (emp a)
  have no : ¬ EdgeSpec E finish q zero := fun he =>
    hne (single E ((spec U finish).mp hfinish).2.1.1 he
      ((endVal a q aq).1 ((fibers a).mpr ai)))
  obtain ⟨b, hb, sensitive⟩ := essential_meets E model power total (dep q (ran E ker.conjMaps aq))
    subU emp hstart hfinish yes no
  exact ⟨b, (fibers b).mp hb, sensitive⟩

/-- Normal Nielsen–Schreier supplies a finite-support witness for every
internal surjection, without a coding or ordering hypothesis. -/
theorem finite_supports_of_normal_ns (model : Models E ZF) (ns : NormalNielsenSchreier E)
    {r X Y : M} (surj : Realize E ![r, X, Y] (surjection 0 1 2)) :
    ∃ supports, FiniteSupportWitness E X Y r supports := by
  obtain ⟨C, cs, add, zero, one, bits, ne, pair, xor⟩ := exists_xorGroup E model
  obtain ⟨D, ds, op, d, proj, z, A, T, AT, Q, det⟩ := exists_detector E model ne pair xor
  obtain ⟨A0, letters⟩ := exists_adjoin E model X X
  obtain ⟨G, gs, m, e, gen, H, hs, n, t, conj, ker⟩ :=
    exists_kernel E model surj letters bits ne pair
  obtain ⟨B, basis, free⟩ := ns G gs m e H hs n ker.group ⟨A0, gen, ker.free⟩
    ker.hgroup ker.sub ker.normal
  exact supports_of_kernel_basis E model surj bits ne det ker free

/-- The reverse implication works even for the normal-subgroup restriction. -/
theorem ac_of_normal_ns (model : Models E ZF) (ns : NormalNielsenSchreier E) :
    Realize E Fin.elim0 AC :=
  AC_of_codedFiniteSupports E model fun _ _ _ surj _ => finite_supports_of_normal_ns E model ns surj

theorem ac_of_ns (model : Models E ZF) (ns : NielsenSchreier E) : Realize E Fin.elim0 AC :=
  ac_of_normal_ns E model (normal_of_ns E ns)

end OAI.PartitionConsistency.InternalNSChoice

end

/- InternalNSTree · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Connected partial transversals in a model of ZF with Choice

Starting at the root, add an adjacent vertex in an unrepresented class.
One internal choice function on the nonempty subsets of the carrier makes
the recursion deterministic. Hartogs' theorem supplies a stage where the
construction stops. Induction below this stage uses the model's own
well-order property, so external well-foundedness is unnecessary.
-/

namespace OAI.PartitionConsistency.InternalNSTree

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalSetOperations InternalOrdinalRecursion InternalCardinalMinima InternalHartogs
open InternalOrdinalOrder InternalOrdinalBounds InternalLexicographicOrder InternalFullChoiceGraphs

variable {M : Type*} (E : M → M → Prop)

/-- A possible next representative, using the root and the range of the history. -/
def Candidate (root rel adj history y : M) : Prop :=
  (EdgeSpec E adj root y ∨ ∃ i x, EdgeSpec E history i x ∧ EdgeSpec E adj x y) ∧
    ¬ EdgeSpec E rel y root ∧ ∀ i x, EdgeSpec E history i x → ¬ EdgeSpec E rel y x

def candidate {n : ℕ} (root rel adj history y : Fin n) : Formula n :=
  rename ![root, rel, adj, history, y]
    (((edge 2 0 4).disj (.ex (.ex ((edge 3 5 6).conj (edge 2 6 4))))).conj
      ((edge 1 4 0).neg.conj (.all (.all ((edge 3 5 6).imp (edge 1 4 6).neg)))) : Formula 5)

private theorem realize_candidate {n : ℕ} (v : Fin n → M) (root rel adj history y : Fin n) :
    Realize E v (candidate root rel adj history y) ↔
      Candidate E (v root) (v rel) (v adj) (v history) (v y) := by
  simp only [candidate, Candidate, realize_rename, Realize, realize_edge]
  rfl

def Step (carrier root rel adj selector history y : M) : Prop :=
  ∃ options, (∀ x, E x options ↔ E x carrier ∧ Candidate E root rel adj history x) ∧
    (((∃ x, E x options) ∧ EdgeSpec E selector options y) ∨
      ((¬ ∃ x, E x options) ∧ y = root))

def step : Formula 8 :=
  .ex ((.all ((Formula.mem 9 8).iff ((Formula.mem 9 0).conj (candidate 1 2 3 6 9))) : Formula 9).conj
    (((nonempty 8).conj (edge 4 8 7)).disj
      ((nonempty 8).neg.conj (Formula.equal 7 1))))

private theorem realize_step (carrier root rel adj selector i history y : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc ![carrier, root, rel, adj, selector] i) history) y) step ↔
      Step E carrier root rel adj selector history y := by
  simp only [step, Step, Realize, realize_candidate, realize_nonempty, realize_edge]
  exact exists_congr fun _ => and_congr (forall_congr' fun _ => iff_def.symm) Iff.rfl

def Selector (carrier selector : M) : Prop :=
  ∀ s, (∀ x, E x s → E x carrier) → (∃ x, E x s) →
    ∃ y, E y s ∧ EdgeSpec E selector s y ∧ ∀ z, EdgeSpec E selector s z → z = y

private theorem exists_selector (model : Models E ZF) (choice : Realize E Fin.elim0 AC)
    (carrier : M) : ∃ selector, Selector E carrier selector := by
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model carrier
  let p : Formula 1 := nonempty 0
  obtain ⟨family, familyRaw⟩ := (realize_separation E p).mp
    (model _ (IsZFAxiom.separation p)) Fin.elim0 power
  have familySpec (a : M) : E a family ↔ (∀ x, E x a → E x carrier) ∧ ∃ x, E x a := by
    rw [familyRaw a, powerSpec a, realize_nonempty]
    rfl
  obtain ⟨selector, graph, select⟩ := (realize_AC_model E).mp choice family
    (fun a ha => ((familySpec a).mp ha).2)
  refine ⟨selector, fun s hsub hne => ?_⟩
  have hs := (familySpec s).mpr ⟨hsub, hne⟩
  obtain ⟨y, hy, mem⟩ := select s hs
  obtain ⟨_, _, uniq⟩ := graph.2 s hs
  exact ⟨y, mem, hy, fun z hz => (uniq z hz).trans (uniq y hy).symm⟩

private theorem step_total (model : Models E ZF) {carrier selector : M}
    (select : Selector E carrier selector) (root rel adj history : M) :
    ∃! y, Step E carrier root rel adj selector history y := by
  let p : Formula 5 := candidate 0 1 2 3 4
  obtain ⟨options, raw⟩ := (realize_separation E p).mp
    (model _ (IsZFAxiom.separation p)) ![root, rel, adj, history] carrier
  have spec (x : M) : E x options ↔ E x carrier ∧ Candidate E root rel adj history x :=
    (raw x).trans (and_congr_right fun _ => realize_candidate E _ 0 1 2 3 4)
  have fixed (z : M) (hz : Step E carrier root rel adj selector history z) :
      ((∃ x, E x options) ∧ EdgeSpec E selector options z) ∨
      ((¬ ∃ x, E x options) ∧ z = root) := by
    obtain ⟨other, otherSpec, out⟩ := hz
    have same := model_extensionality E model (fun x => (otherSpec x).trans (spec x).symm)
    exact same ▸ out
  by_cases h : ∃ x, E x options
  · obtain ⟨y, _, edgeY, uniq⟩ := select options (fun x hx => ((spec x).mp hx).1) h
    refine ⟨y, ⟨options, spec, .inl ⟨h, edgeY⟩⟩, fun z hz => ?_⟩
    exact (fixed z hz).elim (fun out => uniq z out.2) (fun out => (out.1 h).elim)
  · refine ⟨root, ⟨options, spec, .inr ⟨h, rfl⟩⟩, fun z hz => ?_⟩
    exact (fixed z hz).elim (fun out => (h out.1).elim) And.right

/-- The recursion either adds a fresh neighbor or signals exhaustion with the root. -/
private theorem exists_run (model : Models E ZF) (choice : Realize E Fin.elim0 AC)
    (carrier root rel adj bound : M) (ord : Realize E ![bound] (ordinal 0)) :
    ∃ graph, Realize E ![graph, bound] (functionOn 0 1) ∧
      ∀ i y, E i bound → EdgeSpec E graph i y → ∃ history, History E graph i history ∧
        ((E y carrier ∧ Candidate E root rel adj history y) ∨
          (y = root ∧ ∀ z, E z carrier → ¬ Candidate E root rel adj history z)) := by
  obtain ⟨selector, select⟩ := exists_selector E model choice carrier
  obtain ⟨graph, run⟩ := exists_ordinalRecursion E model step ![carrier, root, rel, adj, selector]
    (fun i history => by
      obtain ⟨y, hy, uniq⟩ := step_total E model select root rel adj history
      exact ⟨y, (realize_step E carrier root rel adj selector i history y).mpr hy,
        fun z hz => uniq z ((realize_step E carrier root rel adj selector i history z).mp hz)⟩) ord
  refine ⟨graph, run.1, fun i y hi hy => ?_⟩
  obtain ⟨history, hh, hstep⟩ := run.2 i y hi hy
  obtain ⟨options, spec, out⟩ := (realize_step E carrier root rel adj selector i history y).mp hstep
  refine ⟨history, hh, ?_⟩
  rcases out with ⟨hne, edgeY⟩ | ⟨hempty, same⟩
  · obtain ⟨z, hz, _, uniq⟩ := select options (fun x hx => ((spec x).mp hx).1) hne
    exact .inl ((spec y).mp ((uniq y edgeY).symm ▸ hz))
  · exact .inr ⟨same, fun z hz h => hempty ⟨z, (spec z).mpr ⟨hz, h⟩⟩⟩

/-- The history at the first stop, with all earlier choices fresh. -/
private theorem stopped_run (model : Models E ZF) (choice : Realize E Fin.elim0 AC)
    (carrier root rel adj : M) (rootIn : E root carrier)
    (refl : ∀ x, E x carrier → EdgeSpec E rel x x) :
    ∃ cutoff graph, Realize E ![cutoff] (ordinal 0) ∧
      Realize E ![graph, cutoff] (functionOn 0 1) ∧
      (∀ y, E y carrier → ¬ Candidate E root rel adj graph y) ∧
      ∀ i y, E i cutoff → EdgeSpec E graph i y → E y carrier ∧
        ∃ prior, History E graph i prior ∧ Candidate E root rel adj prior y := by
  obtain ⟨bound, ord, noInj, _⟩ := exists_least_nonembedding_ordinal E model carrier
  obtain ⟨run, onBound, rule⟩ := exists_run E model choice carrier root rel adj bound ord
  have nonroot (i y : M) (hi : E i bound) (edgeY : EdgeSpec E run i y) (diff : y ≠ root) :
      E y carrier ∧ ∃ prior, History E run i prior ∧ Candidate E root rel adj prior y := by
    obtain ⟨prior, hp, good⟩ := rule i y hi edgeY
    obtain ⟨hy, cand⟩ := good.resolve_right (fun bad => diff bad.1)
    exact ⟨hy, prior, hp, cand⟩
  have reached : ∃ i, E i bound ∧ EdgeSpec E run i root := by
    by_contra none
    have valid (i y : M) (hi : E i bound) (hy : EdgeSpec E run i y) :=
      nonroot i y hi hy (fun eq => none ⟨i, hi, eq ▸ hy⟩)
    have fresh (i j y : M) (hj : E j bound) (lt : E i j)
        (ei : EdgeSpec E run i y) (ej : EdgeSpec E run j y) : False := by
      obtain ⟨hy, prior, hp, cand⟩ := valid j y hj ej
      exact cand.2.2 i y ((hp.2 i y).mpr ⟨lt, ei⟩) (refl y hy)
    apply noInj
    refine ⟨run, (realize_injection E ![run, bound, carrier] 0 1 2).mpr ⟨?_, ?_⟩⟩
    · exact (realize_mapsTo E ![run, bound, carrier] 0 1 2).mpr
        ⟨onBound, fun i y hi hy => (valid i y hi hy).1⟩
    · intro i j y hi hj ei ej
      rcases ordinal_comparable E ![bound] 0 ord hi hj with same | lt | gt
      · exact same
      · exact (fresh i j y hj lt ei ej).elim
      · exact (fresh j i y hi gt ej ei).elim
  let p : Formula 3 := edge 0 2 1
  obtain ⟨stops, raw⟩ := (realize_separation E p).mp
    (model _ (IsZFAxiom.separation p)) ![run, root] bound
  have stopped (i : M) : E i stops ↔ E i bound ∧ EdgeSpec E run i root :=
    (raw i).trans (and_congr_right fun _ => realize_edge E _ 0 2 1)
  obtain ⟨i, hi⟩ := reached
  obtain ⟨cutoff, hcutoff, least⟩ := foundation_minimal E model ⟨i, (stopped i).mpr hi⟩
  obtain ⟨hc, atRoot⟩ := (stopped cutoff).mp hcutoff
  obtain ⟨graph, history, result⟩ := rule cutoff root hc atRoot
  have exhausted := result.resolve_left (fun good => good.2.2.1 (refl root rootIn))
  have cutOrd := ordinal_of_mem E model ord hc
  refine ⟨cutoff, graph, cutOrd, history.1, exhausted.2, fun j y hj edgeY => ?_⟩
  have hj' := ordinal_transitive E ord hc hj
  have ey := ((history.2 j y).mp edgeY).2
  obtain ⟨hy, prior, hp, cand⟩ := nonroot j y hj' ey
    (fun eq => least j ((stopped j).mpr ⟨hj', eq ▸ ey⟩) hj)
  refine ⟨hy, prior, ⟨hp.1, fun k x => ?_⟩, cand⟩
  rw [hp.2, history.2]
  exact ⟨fun h => ⟨h.1, ordinal_transitive E cutOrd hj h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- A maximal connected partial transversal. Each neighbor of a representative is
already represented. Connectivity means induction for every internal subset. -/
theorem exists_tree (model : Models E ZF) (choice : Realize E Fin.elim0 AC)
    (carrier root rel adj : M) (rootIn : E root carrier)
    (refl : ∀ x, E x carrier → EdgeSpec E rel x x)
    (symm : ∀ x y, E x carrier → E y carrier → EdgeSpec E rel x y → EdgeSpec E rel y x) :
    ∃ reps, (∀ x, E x reps → E x carrier) ∧ E root reps ∧
      (∀ x y, E x reps → E y reps → EdgeSpec E rel x y → x = y) ∧
      (∀ x y, E x reps → E y carrier → EdgeSpec E adj x y →
        ∃ r, E r reps ∧ EdgeSpec E rel y r) ∧
      (∀ S, E root S →
        (∀ x y, E x reps → E y reps → E x S → EdgeSpec E adj x y → E y S) →
        ∀ x, E x reps → E x S) := by
  obtain ⟨cutoff, graph, ord, onCutoff, exhausted, valid⟩ :=
    stopped_run E model choice carrier root rel adj rootIn refl
  let p : Formula 3 := (Formula.equal 2 0).disj (.ex (edge 1 3 2))
  obtain ⟨reps, raw⟩ := (realize_separation E p).mp
    (model _ (IsZFAxiom.separation p)) ![root, graph] carrier
  have spec (x : M) : E x reps ↔ E x carrier ∧ (x = root ∨ ∃ i, EdgeSpec E graph i x) := by
    rw [raw x]
    simp only [p, Realize, realize_edge]
    rfl
  have sub (x : M) (hx : E x reps) : E x carrier := ((spec x).mp hx).1
  have base : E root reps := (spec root).mpr ⟨rootIn, .inl rfl⟩
  have domain {i x : M} (h : EdgeSpec E graph i x) :=
    InternalWordInduction.edge_mem_domain E onCutoff h
  have mem (i x : M) (h : EdgeSpec E graph i x) : E x reps :=
    (spec x).mpr ⟨(valid i x (domain h) h).1, .inr ⟨i, h⟩⟩
  have notRoot (i x : M) (h : EdgeSpec E graph i x) : ¬ EdgeSpec E rel x root := by
    obtain ⟨_, _, _, cand⟩ := valid i x (domain h) h
    exact cand.2.1
  have fresh (i j x y : M) (ex : EdgeSpec E graph i x) (ey : EdgeSpec E graph j y)
      (lt : E i j) : ¬ EdgeSpec E rel y x := by
    obtain ⟨_, _, prior, cand⟩ := valid j y (domain ey) ey
    exact cand.2.2 i x ((prior.2 i x).mpr ⟨lt, ex⟩)
  refine ⟨reps, sub, base, ?_, ?_, ?_⟩
  · intro x y hx hy same
    have flip := symm x y (sub x hx) (sub y hy) same
    rcases ((spec x).mp hx).2 with rfl | ⟨i, ex⟩ <;>
      rcases ((spec y).mp hy).2 with rfl | ⟨j, ey⟩
    · rfl
    · exact (notRoot j y ey flip).elim
    · exact (notRoot i x ex same).elim
    · rcases ordinal_comparable E ![cutoff] 0 ord (domain ex) (domain ey) with eq | lt | gt
      · subst j
        obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![graph, cutoff] 0 1).mp onCutoff).2 i (domain ex)
        exact (unique x ex).trans (unique y ey).symm
      · exact (fresh i j x y ex ey lt flip).elim
      · exact (fresh j i y x ey ex gt same).elim
  · intro x y hx hy adjXY
    by_contra none
    apply exhausted y hy
    refine ⟨?_, fun h => none ⟨root, base, h⟩, fun i r hr h => none ⟨r, mem i r hr, h⟩⟩
    rcases ((spec x).mp hx).2 with eq | ⟨i, hi⟩
    · exact .inl (eq ▸ adjXY)
    · exact .inr ⟨i, x, hi, adjXY⟩
  · intro S hroot closed
    let q : Formula 3 := .all ((edge 0 2 3).imp (Formula.mem 3 1))
    have meaning (i : M) : Realize E (Fin.snoc ![graph, S] i) q ↔
        ∀ x, EdgeSpec E graph i x → E x S := by
      simp only [q, Realize, realize_edge]
      rfl
    have minimum := (realize_membershipWellFounded E ![cutoff] 0).mp ord.2.2
    have all := internal_wellOrder_induction E model minimum q ![graph, S] (by
      intro i hi ih
      apply (meaning i).mpr
      intro y ey
      obtain ⟨_, _, prior, cand⟩ := valid i y hi ey
      rcases cand.1 with direct | ⟨j, x, ex, stepXY⟩
      · exact closed root y base (mem i y ey) hroot direct
      · obtain ⟨lt, edgeX⟩ := (prior.2 j x).mp ex
        exact closed x y (mem j x edgeX) (mem i y ey)
          ((meaning j).mp (ih j (domain edgeX) lt) x edgeX) stepXY)
    intro x hx
    rcases ((spec x).mp hx).2 with eq | ⟨i, ex⟩
    · exact eq.symm ▸ hroot
    · exact (meaning i).mp (all i (domain ex)) x ex

end OAI.PartitionConsistency.InternalNSTree

end

/- InternalNSTreeCosets · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Right cosets and connected representatives

The equivalence graph and the undirected generator graph are subsets of the
internal Cartesian square. Left translations preserve generator edges, so
the union of the represented right cosets is closed under generator steps
in both directions.
-/

namespace OAI.PartitionConsistency.InternalNSTree

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
open InternalWordFold InternalWordInduction InternalGroupTable InternalNSPrinciples

variable {M : Type*} (E : M → M → Prop)

/-- Equality of right cosets, written as a left translation by a subgroup element. -/
def InCoset (m H x y : M) : Prop := ∃ h, E h H ∧ StepValue E m h y x

/-- Adjacency in the undirected Cayley graph. -/
def Adjacent (m genMap x y : M) : Prop :=
  ∃ a g, EdgeSpec E genMap a g ∧ (StepValue E m x g y ∨ StepValue E m y g x)

private theorem exists_relation (model : Models E ZF) {G sq : M}
    (cart : Realize E ![sq, G, G] (cartesian 0 1 2))
    (a b : M) (p : Formula 4) (P : M → M → Prop)
    (meaning : ∀ x y, Realize E ![a, b, x, y] p ↔ P x y) :
    ∃ rel, ∀ x y, E x G → E y G → (EdgeSpec E rel x y ↔ P x y) := by
  let q : Formula 3 := .ex (.ex ((orderedPair 2 3 4).conj (rename ![0, 1, 3, 4] p)))
  have interp (pair : M) : Realize E (Fin.snoc ![a, b] pair) q ↔
      ∃ x y, OrderedPairSpec E pair x y ∧ P x y := by
    simp only [q, Realize, realize_orderedPair, realize_rename]
    refine exists_congr fun x => exists_congr fun y => and_congr Iff.rfl ?_
    have same : (Fin.snoc (Fin.snoc (Fin.snoc ![a, b] pair) x) y ∘ ![0, 1, 3, 4]) =
        ![a, b, x, y] := by
      funext k
      fin_cases k <;> rfl
    rw [same, meaning]
  obtain ⟨rel, spec⟩ := (realize_separation E q).mp
    (model _ (IsZFAxiom.separation q)) ![a, b] sq
  refine ⟨rel, fun x y hx hy => ⟨?_, ?_⟩⟩
  · rintro ⟨pair, inRel, ordered⟩
    obtain ⟨u, v, other, property⟩ := (interp pair).mp ((spec pair).mp inRel).2
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E other ordered
    exact property
  · intro property
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model x y
    have inside := ((realize_cartesian E ![sq, G, G] 0 1 2).mp cart pair).mpr ⟨x, y, hx, hy, ordered⟩
    exact ⟨pair, (spec pair).mpr ⟨inside, (interp pair).mpr ⟨x, y, ordered, property⟩⟩, ordered⟩

variable {G sq m e H hs n B genMap : M}

theorem coset_refl (grp : GroupTable E G sq m e) (grpH : GroupTable E H hs n e)
    {x : M} (hx : E x G) : InCoset E m H x x :=
  ⟨e, grpH.1, (grp.2.2.2.2.1 x hx).1⟩

theorem coset_symm (model : Models E ZF)
    (grp : GroupTable E G sq m e) (grpH : GroupTable E H hs n e) (sub : Subgroup E G m H n)
    {x y : M} (hx : E x G) (hy : E y G) (same : InCoset E m H x y) : InCoset E m H y x := by
  obtain ⟨h, hh, prod⟩ := same
  obtain ⟨k, hk, _, inv⟩ := grpH.2.2.2.2.2 h hh
  obtain ⟨z, ⟨_, hz⟩, _⟩ := existsUnique_stepValue E model (InternalGroupBridge.cart E grp)
    grp.2.2.1 (sub.1 k hk) hx
  have eq := grp.2.2.2.1 k h y e x y z (sub.1 k hk) (sub.1 h hh) hy
    (sub.2 k h e inv) prod (grp.2.2.2.2.1 y hy).1 hz
  exact ⟨k, hk, eq.symm ▸ hz⟩

theorem coset_trans (model : Models E ZF)
    (grp : GroupTable E G sq m e) (grpH : GroupTable E H hs n e) (sub : Subgroup E G m H n)
    {x y z : M} (_hx : E x G) (_hy : E y G) (hz : E z G)
    (hxy : InCoset E m H x y) (hyz : InCoset E m H y z) : InCoset E m H x z := by
  obtain ⟨a, ha, ax⟩ := hxy
  obtain ⟨b, hb, byz⟩ := hyz
  obtain ⟨h, ⟨hh, hab⟩, _⟩ := existsUnique_stepValue E model (InternalGroupBridge.cart E grpH)
    grpH.2.2.1 ha hb
  obtain ⟨v, ⟨_, hv⟩, _⟩ := existsUnique_stepValue E model (InternalGroupBridge.cart E grp)
    grp.2.2.1 (sub.1 h hh) hz
  have eq := grp.2.2.2.1 a b z h y v x (sub.1 a ha) (sub.1 b hb) hz
    (sub.2 a b h hab) byz hv ax
  exact ⟨h, hh, eq ▸ hv⟩

theorem coset_mul (model : Models E ZF)
    (grp : GroupTable E G sq m e) (sub : Subgroup E G m H n)
    {x y g u v : M} (_hx : E x G) (hy : E y G) (hg : E g G) (_hu : E u G) (hv : E v G)
    (hxy : InCoset E m H x y) (xg : StepValue E m x g u) (yg : StepValue E m y g v) :
    InCoset E m H u v := by
  obtain ⟨h, hh, hhx⟩ := hxy
  obtain ⟨z, ⟨_, hz⟩, _⟩ := existsUnique_stepValue E model (InternalGroupBridge.cart E grp)
    grp.2.2.1 (sub.1 h hh) hv
  have eq := grp.2.2.2.1 h y g x v u z (sub.1 h hh) hy hg hhx yg xg hz
  exact ⟨h, hh, eq.symm ▸ hz⟩

private theorem translated_step (model : Models E ZF) (grp : GroupTable E G sq m e)
    {h x y g r t : M} (hh : E h G) (hx : E x G) (hg : E g G) (hr : E r G)
    (xr : StepValue E m h x r) (yt : StepValue E m h y t) (xy : StepValue E m x g y) :
    StepValue E m r g t := by
  obtain ⟨z, ⟨_, hz⟩, _⟩ := existsUnique_stepValue E model (InternalGroupBridge.cart E grp)
    grp.2.2.1 hr hg
  have eq := grp.2.2.2.1 h x g r y z t hh hx hg xr xy hz yt
  exact eq ▸ hz

/-- The internal set of represented elements is closed under all generator edges. -/
theorem exists_partial_transversal (model : Models E ZF) (choice : Realize E Fin.elim0 AC)
    (grp : GroupTable E G sq m e) (grpH : GroupTable E H hs n e) (sub : Subgroup E G m H n)
    (free : FreeOn E B G m e genMap) :
    ∃ reps J, (∀ x, E x reps → E x G) ∧ E e reps ∧
      (∀ x y, E x reps → E y reps → InCoset E m H x y → x = y) ∧
      (∀ S, E e S →
        (∀ a g x y, EdgeSpec E genMap a g → E x reps → E y reps →
          StepValue E m x g y → (E x S ↔ E y S)) →
        ∀ x, E x reps → E x S) ∧
      (∀ x, E x J ↔ E x G ∧ ∃ r, E r reps ∧ InCoset E m H x r) ∧ E e J ∧
      (∀ a g x y, EdgeSpec E genMap a g → E x G → E y G → StepValue E m x g y →
        (E x J ↔ E y J)) := by
  have cart := InternalGroupBridge.cart E grp
  let p : Formula 4 := .ex ((Formula.mem 4 1).conj (stepValue 0 4 3 2))
  obtain ⟨rel, relSpec⟩ := exists_relation E model cart m H p (InCoset E m H) (by
    intro x y
    simp only [p, Realize, InCoset, realize_stepValue]
    rfl)
  let q : Formula 4 := .ex (.ex ((edge 1 4 5).conj
    ((stepValue 0 2 5 3).disj (stepValue 0 3 5 2))))
  obtain ⟨adj, adjSpec⟩ := exists_relation E model cart m genMap q (Adjacent E m genMap) (by
    intro x y
    simp only [q, Realize, Adjacent, realize_edge, realize_stepValue]
    rfl)
  obtain ⟨reps, incl, unit, unique, neighbors, connected⟩ := exists_tree E model choice G e rel adj
    grp.1 (fun x hx => (relSpec x x hx hx).mpr (coset_refl E grp grpH hx))
    (fun x y hx hy h => (relSpec y x hy hx).mpr
      (coset_symm E model grp grpH sub hx hy ((relSpec x y hx hy).mp h)))
  let covered : Formula 3 := .ex ((Formula.mem 3 0).conj (edge 1 2 3))
  obtain ⟨J, raw⟩ := (realize_separation E covered).mp
    (model _ (IsZFAxiom.separation covered)) ![reps, rel] G
  have member (x : M) : E x J ↔ E x G ∧ ∃ r, E r reps ∧ InCoset E m H x r := by
    have meaning : Realize E (Fin.snoc ![reps, rel] x) covered ↔
        ∃ r, E r reps ∧ EdgeSpec E rel x r := by
      simp only [covered, Realize, realize_edge]
      rfl
    rw [raw x, meaning]
    exact and_congr_right fun hx => exists_congr fun r =>
      and_congr_right fun hr => relSpec x r hx (incl r hr)
  have genSpec := (realize_mapsTo E ![genMap, B, G] 0 1 2).mp (FreeOn.maps E free)
  have closed (x y : M) (hx : E x G) (hy : E y G) (adjacent : Adjacent E m genMap x y)
      (hxJ : E x J) : E y J := by
    obtain ⟨a, g, edgeG, stepXY⟩ := adjacent
    have hg := genSpec.2 a g (edge_mem_domain E genSpec.1 edgeG) edgeG
    obtain ⟨r, hr, xr⟩ := ((member x).mp hxJ).2
    have hrG := incl r hr
    obtain ⟨h, hh, hxToR⟩ := coset_symm E model grp grpH sub hx hrG xr
    obtain ⟨t, ⟨ht, hyToT⟩, _⟩ := existsUnique_stepValue E model cart grp.2.2.1 (sub.1 h hh) hy
    have rt : EdgeSpec E adj r t := by
      apply (adjSpec r t hrG ht).mpr
      refine ⟨a, g, edgeG, ?_⟩
      exact stepXY.imp
        (translated_step E model grp (sub.1 h hh) hx hg hrG hxToR hyToT)
        (translated_step E model grp (sub.1 h hh) hy hg ht hyToT hxToR)
    obtain ⟨s, hs, ts⟩ := neighbors r t hr ht rt
    have hsG := incl s hs
    exact (member y).mpr ⟨hy, s, hs, coset_trans E model grp grpH sub hy ht hsG
      (coset_symm E model grp grpH sub ht hy ⟨h, hh, hyToT⟩) ((relSpec t s ht hsG).mp ts)⟩
  refine ⟨reps, J, incl, unit, ?_, ?_, member,
    (member e).mpr ⟨grp.1, e, unit, coset_refl E grp grpH grp.1⟩, ?_⟩
  · exact fun x y hx hy same =>
      unique x y hx hy ((relSpec x y (incl x hx) (incl y hy)).mpr same)
  · intro S he steps
    apply connected S he
    intro x y hx hy hxs adjacent
    obtain ⟨a, g, edgeG, xy⟩ := (adjSpec x y (incl x hx) (incl y hy)).mp adjacent
    exact xy.elim (fun h => (steps a g x y edgeG hx hy h).mp hxs)
      (fun h => (steps a g y x edgeG hy hx h).mpr hxs)
  · intro a g x y edgeG hx hy xy
    exact ⟨closed x y hx hy ⟨a, g, edgeG, .inl xy⟩, closed y x hy hx ⟨a, g, edgeG, .inr xy⟩⟩

end OAI.PartitionConsistency.InternalNSTree

end

/- InternalNSTreeTransversal · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal Schreier transversals

A free generating family reaches the whole group. Thus every right coset
meets the connected partial transversal. Replacement gives an internal
function selecting its unique representative.
-/

namespace OAI.PartitionConsistency.InternalNSTree

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
open InternalWordFold InternalGroupTable InternalNSPrinciples InternalNSGeneration

variable {M : Type*} (E : M → M → Prop)

/-- The transversal together with the nontrivial Schreier generators.
The label of a generator is a pair of a representative and a basis index.
The generator itself is determined by the equation `h * s(r * g) = r * g`. -/
structure SchreierData (G m e H B genMap reps s L u : M) : Prop where
  basisMaps : Realize E ![genMap, B, G] (mapsTo 0 1 2)
  incl : ∀ x, E x reps → E x G
  unit : E e reps
  maps : Realize E ![s, G, reps] (mapsTo 0 1 2)
  rep : ∀ x y, EdgeSpec E s x y ↔ E x G ∧ E y reps ∧ InCoset E m H x y
  connected : ∀ S, E e S →
    (∀ a g x y, EdgeSpec E genMap a g → E x reps → E y reps →
      StepValue E m x g y → (E x S ↔ E y S)) →
    ∀ x, E x reps → E x S
  mem : ∀ p, E p L ↔ ∃ r a g y, OrderedPairSpec E p r a ∧ E r reps ∧
    EdgeSpec E genMap a g ∧ StepValue E m r g y ∧ ¬ E y reps
  genMaps : Realize E ![u, L, H] (mapsTo 0 1 2)
  gen : ∀ p h, EdgeSpec E u p h ↔ E p L ∧ E h H ∧ ∃ r a g y t,
    OrderedPairSpec E p r a ∧ EdgeSpec E genMap a g ∧ StepValue E m r g y ∧
      EdgeSpec E s y t ∧ StepValue E m h t y

theorem exists_transversal (model : Models E ZF) (choice : Realize E Fin.elim0 AC)
    {G sq m e H hs n B genMap : M} (grp : GroupTable E G sq m e)
    (grpH : GroupTable E H hs n e) (sub : Subgroup E G m H n) (free : FreeOn E B G m e genMap) :
    ∃ reps s, (∀ x, E x reps → E x G) ∧ E e reps ∧
      Realize E ![s, G, reps] (mapsTo 0 1 2) ∧
      (∀ x y, EdgeSpec E s x y ↔ E x G ∧ E y reps ∧ ∃ h, E h H ∧ StepValue E m h y x) ∧
      (∀ S, E e S →
        (∀ a g x y, EdgeSpec E genMap a g → E x reps → E y reps →
          StepValue E m x g y → (E x S ↔ E y S)) →
        ∀ x, E x reps → E x S) := by
  obtain ⟨reps, J, incl, unit, unique, connected, member, base, closed⟩ :=
    exists_partial_transversal E model choice grp grpH sub free
  have cover := generated_right E model grp free J base closed
  let p : Formula 5 := (Formula.mem 4 0).conj
    (.ex ((Formula.mem 5 1).conj (stepValue 2 5 4 3)))
  have meaning (x y : M) : Realize E (Fin.snoc (Fin.snoc ![reps, H, m] x) y) p ↔
      E y reps ∧ InCoset E m H x y := by
    simp only [p, Realize, InCoset, realize_stepValue]
    rfl
  have total (x : M) (hx : E x G) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![reps, H, m] x) y) p := by
    obtain ⟨y, hy, xy⟩ := ((member x).mp (cover x hx)).2
    refine ⟨y, (meaning x y).mpr ⟨hy, xy⟩, fun z hz => ?_⟩
    obtain ⟨hz', xz⟩ := (meaning x z).mp hz
    exact unique z y hz' hy (coset_trans E model grp grpH sub (incl z hz') hx (incl y hy)
      (coset_symm E model grp grpH sub hx (incl z hz') xz) xy)
  obtain ⟨s, graph, raw⟩ := exists_functionGraph E model p ![reps, H, m] G total
  have spec (x y : M) : EdgeSpec E s x y ↔ E x G ∧ E y reps ∧ InCoset E m H x y :=
    (realize_edge E ![s, x, y] 0 1 2).symm.trans ((raw x y).trans (and_congr Iff.rfl (meaning x y)))
  exact ⟨reps, s, incl, unit, (realize_mapsTo E ![s, G, reps] 0 1 2).mpr
    ⟨graph, fun x y _ h => ((spec x y).mp h).2.1⟩, spec, connected⟩

end OAI.PartitionConsistency.InternalNSTree

end

/- InternalNSTreeGenerators · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Constructing the internal Schreier generators

The index set is separated from the product of the transversal and the
basis. Right cancellation makes the generator associated with each
retained pair unique, so Replacement gives its graph.
-/

namespace OAI.PartitionConsistency.InternalNSTree

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalSetOperations
open InternalWordFold InternalGroupTable InternalNSPrinciples InternalNSGeneration

variable {M : Type*} (E : M → M → Prop)

def label : Formula 4 :=
  .ex (.ex (.ex (.ex ((orderedPair 3 4 5).conj ((Formula.mem 4 0).conj
    ((edge 1 5 6).conj ((stepValue 2 4 6 7).conj (Formula.mem 7 0).neg)))))))

private theorem realize_label (reps genMap m p : M) :
    Realize E (Fin.snoc ![reps, genMap, m] p) label ↔
      ∃ r a g y, OrderedPairSpec E p r a ∧ E r reps ∧
        EdgeSpec E genMap a g ∧ StepValue E m r g y ∧ ¬ E y reps := by
  simp only [label, Realize, realize_orderedPair, realize_edge, realize_stepValue]
  rfl

def generator : Formula 6 :=
  (Formula.mem 5 0).conj (.ex (.ex (.ex (.ex (.ex ((orderedPair 4 6 7).conj
    ((edge 1 7 8).conj ((stepValue 2 6 8 9).conj
      ((edge 3 9 10).conj (stepValue 2 5 10 9))))))))))

private theorem realize_generator (H genMap m s p h : M) :
    Realize E (Fin.snoc (Fin.snoc ![H, genMap, m, s] p) h) generator ↔
      E h H ∧ ∃ r a g y t, OrderedPairSpec E p r a ∧ EdgeSpec E genMap a g ∧
        StepValue E m r g y ∧ EdgeSpec E s y t ∧ StepValue E m h t y := by
  simp only [generator, Realize, realize_orderedPair, realize_edge, realize_stepValue]
  rfl

theorem exists_schreier_data (model : Models E ZF) (choice : Realize E Fin.elim0 AC)
    {G sq m e H hs n B genMap : M} (grp : GroupTable E G sq m e)
    (grpH : GroupTable E H hs n e) (sub : Subgroup E G m H n) (free : FreeOn E B G m e genMap) :
    ∃ reps s L u, SchreierData E G m e H B genMap reps s L u := by
  obtain ⟨reps, s, incl, unit, maps, rep, connected⟩ :=
    exists_transversal E model choice grp grpH sub free
  obtain ⟨product, cart⟩ := exists_cartesian E model reps B
  obtain ⟨L, rawL⟩ := (realize_separation E label).mp
    (model _ (IsZFAxiom.separation label)) ![reps, genMap, m] product
  have labels (p : M) : E p L ↔ ∃ r a g y, OrderedPairSpec E p r a ∧ E r reps ∧
      EdgeSpec E genMap a g ∧ StepValue E m r g y ∧ ¬ E y reps := by
    rw [rawL p, realize_label]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨r, a, g, _, pair, hr, ag, _, _⟩ := h
    exact ((realize_cartesian E ![product, reps, B] 0 1 2).mp cart p).mpr
      ⟨r, a, hr, dom E (free.maps E) ag, pair⟩
  have total (p : M) (hp : E p L) :
      ∃! h, Realize E (Fin.snoc (Fin.snoc ![H, genMap, m, s] p) h) generator := by
    obtain ⟨r, a, g, y, pair, _, ag, ry, _⟩ := (labels p).mp hp
    obtain ⟨t, yt⟩ := val E maps (prod_mem E grp ry).2.2
    obtain ⟨h, hh, ht⟩ := ((rep y t).mp yt).2.2
    refine ⟨h, (realize_generator E H genMap m s p h).mpr ⟨hh, r, a, g, y, t, pair, ag, ry, yt, ht⟩,
      fun k hk => ?_⟩
    obtain ⟨_, r', a', g', y', t', pair', ag', ry', yt', kt⟩ :=
      (realize_generator E H genMap m s p k).mp hk
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair' pair
    obtain rfl := single E (free.maps E) ag' ag
    obtain rfl := prod_eq E model grp ry' ry
    obtain rfl := single E maps yt' yt
    exact cancel_right E model grp kt ht
  obtain ⟨u, onL, rawU⟩ := exists_functionGraph E model generator ![H, genMap, m, s] L total
  have spec (p h : M) : EdgeSpec E u p h ↔ E p L ∧ E h H ∧ ∃ r a g y t,
      OrderedPairSpec E p r a ∧ EdgeSpec E genMap a g ∧ StepValue E m r g y ∧
        EdgeSpec E s y t ∧ StepValue E m h t y :=
    (realize_edge E ![u, p, h] 0 1 2).symm.trans
      ((rawU p h).trans (and_congr Iff.rfl (realize_generator E H genMap m s p h)))
  have genMaps : Realize E ![u, L, H] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![u, L, H] 0 1 2).mpr ⟨onL, fun p h _ hu => ((spec p h).mp hu).2.1⟩
  exact ⟨reps, s, L, u, free.maps E, incl, unit, maps, rep, connected, labels, genMaps, spec⟩

end OAI.PartitionConsistency.InternalNSTree

end

/- InternalNSTreeUniqueness · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Uniqueness of extension from Schreier generators

For two extensions, separate the set of group elements `x = h * s(x)` on
whose subgroup coordinate `h` they agree. Multiplication by a basis element
changes that coordinate by a Schreier generator or the identity. Hence the
set is invariant under each generator, and generation makes it all of G.
-/

namespace OAI.PartitionConsistency.InternalNSTree

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalWordOperations
open InternalWordFold InternalGroupTable InternalNSPrinciples InternalNSGeneration
open InternalEvaluationHomomorphism InternalFreeUniversalProperty

variable {M : Type*} (E : M → M → Prop)

def Agree (f q h : M) : Prop := ∃ d, EdgeSpec E f h d ∧ EdgeSpec E q h d

/-- Agreement is preserved and reflected by multiplication on the right by
an element on which the maps already agree. -/
private theorem agree_mul (model : Models E ZF) {H hs n e D ds t d f q h k l : M}
    (grpH : GroupTable E H hs n e) (target : GroupTable E D ds t d)
    (φ : GroupHomomorphism E H D n t e d f) (ψ : GroupHomomorphism E H D n t e d q)
    (mul : StepValue E n h l k) (agreeL : Agree E f q l) :
    Agree E f q h ↔ Agree E f q k := by
  obtain ⟨hh, _, hk⟩ := prod_mem E grpH mul
  obtain ⟨z, fz, qz⟩ := agreeL
  constructor
  · rintro ⟨a, fa, qa⟩
    obtain ⟨b, fb⟩ := val E φ.1 hk
    obtain ⟨c, qc⟩ := val E ψ.1 hk
    have eq := prod_eq E model target (φ.2.2 h l k a z b mul fa fz fb)
      (ψ.2.2 h l k a z c mul qa qz qc)
    exact ⟨b, fb, eq.symm ▸ qc⟩
  · rintro ⟨b, fb, qb⟩
    obtain ⟨a, fa⟩ := val E φ.1 hh
    obtain ⟨c, qc⟩ := val E ψ.1 hh
    have eq := cancel_right E model target (φ.2.2 h l k a z b mul fa fz fb)
      (ψ.2.2 h l k c z b mul qc qz qb)
    exact ⟨a, fa, eq.symm ▸ qc⟩

def goodMember : Formula 6 :=
  .ex (.ex ((Formula.mem 6 0).conj ((edge 1 5 7).conj ((stepValue 2 6 7 5).conj
    (.ex ((edge 3 6 8).conj (edge 4 6 8)))))))

private theorem realize_goodMember (H s m f q x : M) :
    Realize E (Fin.snoc ![H, s, m, f, q] x) goodMember ↔
      ∃ h r, E h H ∧ EdgeSpec E s x r ∧ StepValue E m h r x ∧ Agree E f q h := by
  simp only [goodMember, Agree, Realize, realize_edge, realize_stepValue]
  rfl

variable {G sq m e H hs n B genMap reps s L u D ds t d input f q : M}

private theorem agree_factor (model : Models E ZF) (grp : GroupTable E G sq m e)
    (data : SchreierData E G m e H B genMap reps s L u)
    (inputMap : Realize E ![input, L, D] (mapsTo 0 1 2))
    (φ : GroupHomomorphism E H D n t e d f) (ψ : GroupHomomorphism E H D n t e d q)
    (ef : ExtendsGeneratorMap E u input f) (eq : ExtendsGeneratorMap E u input q)
    {r a g w v l : M} (hr : E r reps) (gen : EdgeSpec E genMap a g)
    (rw : StepValue E m r g w) (wv : EdgeSpec E s w v)
    (hl : E l H) (lw : StepValue E m l v w) : Agree E f q l := by
  by_cases hw : E w reps
  · have hwG := data.incl w hw
    have ww := (data.rep w w).mpr
      ⟨hwG, hw, e, dom E φ.1 φ.2.1, (grp.2.2.2.2.1 w hwG).1⟩
    have same := single E data.maps wv ww
    subst v
    have le := cancel_right E model grp lw (grp.2.2.2.2.1 w hwG).1
    exact le.symm ▸ (show Agree E f q e from ⟨d, φ.2.1, ψ.2.1⟩)
  · obtain ⟨p, pair⟩ := orderedPair_exists E model r a
    have hp := (data.mem p).mpr ⟨r, a, g, w, pair, hr, gen, rw, hw⟩
    have pu := (data.gen p l).mpr ⟨hp, hl, r, a, g, w, v, pair, gen, rw, wv, lw⟩
    obtain ⟨z, pz⟩ := val E inputMap hp
    exact ⟨z, ef p l z pu pz, eq p l z pu pz⟩

/-- Two internal homomorphisms agreeing on the prescribed labels agree everywhere. -/
theorem extension_unique (model : Models E ZF)
    (grp : GroupTable E G sq m e) (grpH : GroupTable E H hs n e) (sub : Subgroup E G m H n)
    (free : FreeOn E B G m e genMap) (data : SchreierData E G m e H B genMap reps s L u)
    (target : GroupTable E D ds t d) (inputMap : Realize E ![input, L, D] (mapsTo 0 1 2))
    (φ : GroupHomomorphism E H D n t e d f) (ψ : GroupHomomorphism E H D n t e d q)
    (ef : ExtendsGeneratorMap E u input f) (eq : ExtendsGeneratorMap E u input q) : f = q := by
  obtain ⟨J, raw⟩ := (realize_separation E goodMember).mp
    (model _ (IsZFAxiom.separation goodMember)) ![H, s, m, f, q] G
  have member (x : M) : E x J ↔ E x G ∧ ∃ h r, E h H ∧ EdgeSpec E s x r ∧
      StepValue E m h r x ∧ Agree E f q h :=
    (raw x).trans (and_congr Iff.rfl (realize_goodMember E H s m f q x))
  have iff_agree {x h r : M} (hh : E h H) (xr : EdgeSpec E s x r) (prod : StepValue E m h r x) :
      E x J ↔ Agree E f q h := by
    constructor
    · intro hx
      obtain ⟨_, k, v, _, xv, kv, agree⟩ := (member x).mp hx
      obtain rfl := single E data.maps xv xr
      exact cancel_right E model grp kv prod ▸ agree
    · intro agree
      exact (member x).mpr ⟨dom E data.maps xr, h, r, hh, xr, prod, agree⟩
  have subgroup_agree (h : M) (hh : E h H) : E h J ↔ Agree E f q h := by
    have hg := sub.1 h hh
    have prod := (grp.2.2.2.2.1 h hg).2
    have rep := (data.rep h e).mpr ⟨hg, data.unit, h, hh, prod⟩
    exact iff_agree hh rep prod
  have base := (subgroup_agree e grpH.1).mpr ⟨d, φ.2.1, ψ.2.1⟩
  have closed (a g x y : M) (gen : EdgeSpec E genMap a g) (hx : E x G) (_hy : E y G)
      (xy : StepValue E m x g y) : E x J ↔ E y J := by
    obtain ⟨r, xr⟩ := val E data.maps hx
    obtain ⟨_, hr, h, hh, hxr⟩ := (data.rep x r).mp xr
    have hg := ran E data.basisMaps gen
    have hrG := data.incl r hr
    obtain ⟨w, hw, rw⟩ := prod_exists E model grp hrG hg
    obtain ⟨v, wv⟩ := val E data.maps hw
    obtain ⟨_, hv, l, hl, lw⟩ := (data.rep w v).mp wv
    have agreeL := agree_factor E model grp data inputMap φ ψ ef eq hr gen rw wv hl lw
    obtain ⟨k, hk, hkl⟩ := prod_exists E model grpH hh hl
    have hhG := sub.1 h hh
    obtain ⟨z, _, hz⟩ := prod_exists E model grp hhG hw
    have yz := grp.2.2.2.1 h r g x w y z hhG hrG hg hxr rw xy hz
    obtain ⟨o, _, ko⟩ := prod_exists E model grp (sub.1 k hk) (data.incl v hv)
    have oz := grp.2.2.2.1 h l v k w o z hhG (sub.1 l hl) (data.incl v hv)
      (sub.2 h l k hkl) lw ko hz
    have kv : StepValue E m k v y := oz.trans yz.symm ▸ ko
    have yv := (data.rep y v).mpr ⟨(prod_mem E grp xy).2.2, hv, k, hk, kv⟩
    exact (iff_agree hh xr hxr).trans
      ((agree_mul E model grpH target φ ψ hkl agreeL).trans (iff_agree hk yv kv).symm)
  have covered := generated_right E model grp free J base closed
  have agree (h : M) (hh : E h H) := (subgroup_agree h hh).mp (covered h (sub.1 h hh))
  apply functionGraph_ext E model ((realize_mapsTo E ![f, H, D] 0 1 2).mp φ.1).1
    ((realize_mapsTo E ![q, H, D] 0 1 2).mp ψ.1).1
  intro h z
  constructor
  · intro hz
    obtain ⟨b, fb, qb⟩ := agree h (dom E φ.1 hz)
    exact single E φ.1 fb hz ▸ qb
  · intro hz
    obtain ⟨b, fb, qb⟩ := agree h (dom E ψ.1 hz)
    exact single E ψ.1 qb hz ▸ fb

end OAI.PartitionConsistency.InternalNSTree

end
