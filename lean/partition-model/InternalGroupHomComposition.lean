import InternalFreeRankOneCentral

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
