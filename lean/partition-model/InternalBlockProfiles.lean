import InternalFreeBlockFiniteSupport
import InternalPointwiseInverses
import InternalVectorSupports

/-! Internal profiles of block-coordinate homomorphisms. -/

namespace OAI.PartitionConsistency.InternalBlockProfiles

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalFunctionSpaces InternalPointwiseOperations
  InternalPointwiseLaws InternalPointwiseInverses InternalVectorSupports InternalFiniteRanges
  InternalEvaluationHomomorphism InternalFreeUniversalProperty InternalBlockIndicators

variable {M : Type*} (E : M → M → Prop)

def profileValue : Formula 5 := .ex (.ex ((edge 0 3 5).conj ((edge 1 5 6).conj (edge 6 2 4))))

theorem realize_profileValue (byBlock homGraph code block value : M) :
    Realize E (Fin.snoc (Fin.snoc ![byBlock, homGraph, code] block) value) profileValue ↔
      ∃ assignment hom, EdgeSpec E byBlock block assignment ∧
        EdgeSpec E homGraph assignment hom ∧ EdgeSpec E hom code value := by
  simp [profileValue, Realize, realize_edge]

def ProfileSpec (blocks byBlock homGraph code profile : M) : Prop :=
  Realize E ![profile, blocks] (functionOn 0 1) ∧
  ∀ block value, EdgeSpec E profile block value ↔ E block blocks ∧
    ∃ assignment hom, EdgeSpec E byBlock block assignment ∧
      EdgeSpec E homGraph assignment hom ∧ EdgeSpec E hom code value

def profileFormula : Formula 6 := (functionOn 5 0).conj
  (.all (.all ((edge 5 6 7).iff ((Formula.mem 6 0).conj
    (rename ![1, 2, 4, 6, 7] profileValue)))))

theorem realize_profileFormula (blocks byBlock homGraph unused code profile : M) :
    Realize E (Fin.snoc (Fin.snoc ![blocks, byBlock, homGraph, unused] code) profile) profileFormula ↔
      ProfileSpec E blocks byBlock homGraph code profile := by
  have env (block value : M) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![blocks, byBlock, homGraph, unused] code) profile) block) value) ∘
        ![1, 2, 4, 6, 7] = Fin.snoc (Fin.snoc ![byBlock, homGraph, code] block) value := by
    funext i
    fin_cases i <;> rfl
  simp only [profileFormula, ProfileSpec, Realize, realize_functionOn, realize_edge, realize_rename, env,
    realize_profileValue]
  simp [Fin.snoc, Fin.castLT, Fin.castPred]
  intro _ _
  constructor
  · intro h x y
    refine ⟨(h x y).1, ?_⟩
    rintro ⟨hx, assignment, ha, hom, hh, hv⟩
    exact (h x y).2 hx assignment ha hom hh hv
  · intro h x y
    exact ⟨(h x y).mp, fun hx assignment ha hom hh hv =>
      (h x y).mpr ⟨hx, assignment, ha, hom, hh, hv⟩⟩

/-- Block-coordinate homomorphisms with finite support assemble into a
single internal function from the source group to the finite-support group. -/
theorem exists_blockProfileMap (model : Models E ZF)
    {source sourceOp sourceOne genMap blocks byBlock assignments homGraph
      target targetSquare targetOp targetOne : M}
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (byBlockOn : Realize E ![byBlock, blocks] (functionOn 0 1))
    (assignmentSpec : ∀ assignment, E assignment assignments ↔
      ∃ block, E block blocks ∧ EdgeSpec E byBlock block assignment)
    (homOn : Realize E ![homGraph, assignments] (functionOn 0 1))
    (homSpec : ∀ assignment hom, EdgeSpec E homGraph assignment hom ↔ E assignment assignments ∧
      GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom ∧
        ExtendsGeneratorMap E genMap assignment hom)
    (finiteSupport : ∀ code, E code source → ∃ touched, Realize E ![touched] finiteFormula ∧
      ∀ block assignment hom, E block blocks → ¬ E block touched →
        EdgeSpec E byBlock block assignment → EdgeSpec E homGraph assignment hom → EdgeSpec E hom code targetOne) :
    ∃ finiteSpace finiteSquare finiteOp finiteZero profiles,
      GroupTable E finiteSpace finiteSquare finiteOp finiteZero ∧
      (∀ f, E f finiteSpace ↔ Realize E ![f, blocks, target] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E blocks targetOne f support) ∧
      (∀ x y, EdgeSpec E finiteZero x y ↔ E x blocks ∧ y = targetOne) ∧
      PointwiseSpec E blocks target finiteSpace targetOp finiteOp ∧
      Realize E ![profiles, source, finiteSpace] (mapsTo 0 1 2) ∧
      ∀ code profile, EdgeSpec E profiles code profile ↔ E code source ∧
        ProfileSpec E blocks byBlock homGraph code profile := by
  obtain ⟨finiteSpace, finiteSquare, finiteOp, finiteZero, finiteGroup, finiteSpec, zeroSpec, pointwise⟩ :=
    exists_finiteSupportGroup E model (domain := blocks) targetGroup
  have byBlockData := (realize_functionOn E ![byBlock, blocks] 0 1).mp byBlockOn
  have homData := (realize_functionOn E ![homGraph, assignments] 0 1).mp homOn
  have coordinate (code : M) (codeIn : E code source) :
      ∃ profile, E profile finiteSpace ∧ ProfileSpec E blocks byBlock homGraph code profile := by
    have total (block : M) (blockIn : E block blocks) : ∃! value,
        Realize E (Fin.snoc (Fin.snoc ![byBlock, homGraph, code] block) value) profileValue := by
      obtain ⟨assignment, assignEdge, assignUnique⟩ := byBlockData.2 block blockIn
      have assignmentIn := (assignmentSpec assignment).mpr ⟨block, blockIn, assignEdge⟩
      obtain ⟨hom, homEdge, homUnique⟩ := homData.2 assignment assignmentIn
      have thisHom := ((homSpec assignment hom).mp homEdge).2.1
      have thisMap := (realize_mapsTo E ![hom, source, target] 0 1 2).mp thisHom.1
      obtain ⟨value, valEdge, valUnique⟩ := ((realize_functionOn E ![hom, source] 0 1).mp thisMap.1).2 code codeIn
      refine ⟨value, (realize_profileValue E byBlock homGraph code block value).mpr
        ⟨assignment, hom, assignEdge, homEdge, valEdge⟩, ?_⟩
      intro other otherRaw
      obtain ⟨assignment', hom', assignEdge', homEdge', valEdge'⟩ :=
        (realize_profileValue E byBlock homGraph code block other).mp otherRaw
      have assignEq := (assignUnique assignment' assignEdge').trans (assignUnique assignment assignEdge).symm
      subst assignment'
      have homEq := (homUnique hom' homEdge').trans (homUnique hom homEdge).symm
      subst hom'
      exact (valUnique other valEdge').trans (valUnique value valEdge).symm
    obtain ⟨profile, profileOn, edges⟩ := exists_functionGraph E model profileValue ![byBlock, homGraph, code] blocks total
    have profileEdges (block value : M) : EdgeSpec E profile block value ↔ E block blocks ∧
        ∃ assignment hom, EdgeSpec E byBlock block assignment ∧
          EdgeSpec E homGraph assignment hom ∧ EdgeSpec E hom code value :=
      (realize_edge E ![profile, block, value] 0 1 2).symm.trans
        ((edges block value).trans (and_congr_right fun _ => realize_profileValue E byBlock homGraph code block value))
    have profileMaps : Realize E ![profile, blocks, target] (mapsTo 0 1 2) := by
      apply (realize_mapsTo E ![profile, blocks, target] 0 1 2).mpr
      refine ⟨profileOn, ?_⟩
      intro block value blockIn edge
      obtain ⟨_, assignment, hom, _, homEdge, valueEdge⟩ := (profileEdges block value).mp edge
      have h := ((homSpec assignment hom).mp homEdge).2.1
      exact ((realize_mapsTo E ![hom, source, target] 0 1 2).mp h.1).2 code value codeIn valueEdge
    obtain ⟨support, supportSpec⟩ := exists_vectorSupport E model profile targetOne blocks
    obtain ⟨touched, touchedFinite, outside⟩ := finiteSupport code codeIn
    have supportSub : ∀ block, E block support → E block touched := by
      intro block h
      obtain ⟨blockIn, value, edge, ne⟩ := (supportSpec block).mp h
      obtain ⟨_, assignment, hom, assignEdge, homEdge, valEdge⟩ := (profileEdges block value).mp edge
      by_contra notTouched
      have identityEdge := outside block assignment hom blockIn notTouched assignEdge homEdge
      have h := ((homSpec assignment hom).mp homEdge).2.1
      have on := ((realize_mapsTo E ![hom, source, target] 0 1 2).mp h.1).1
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![hom, source] 0 1).mp on).2 code codeIn
      exact ne ((unique value valEdge).trans (unique targetOne identityEdge).symm)
    have supportFinite := finite_of_subset E model touchedFinite supportSub
    exact ⟨profile, (finiteSpec profile).mpr ⟨profileMaps, support, supportFinite, supportSpec⟩,
      profileOn, profileEdges⟩
  have total (code : M) (codeIn : E code source) : ∃! profile,
      Realize E (Fin.snoc (Fin.snoc ![blocks, byBlock, homGraph, targetOne] code) profile) profileFormula := by
    obtain ⟨profile, _, spec⟩ := coordinate code codeIn
    refine ⟨profile, (realize_profileFormula E blocks byBlock homGraph targetOne code profile).mpr spec, ?_⟩
    intro other raw
    have otherSpec := (realize_profileFormula E blocks byBlock homGraph targetOne code other).mp raw
    exact graph_eq_of_edges E model otherSpec.1 spec.1 fun x y => (otherSpec.2 x y).trans (spec.2 x y).symm
  obtain ⟨profiles, on, edges⟩ := exists_functionGraph E model profileFormula ![blocks, byBlock, homGraph, targetOne] source total
  have profileMapSpec (code profile : M) : EdgeSpec E profiles code profile ↔ E code source ∧
      ProfileSpec E blocks byBlock homGraph code profile :=
    (realize_edge E ![profiles, code, profile] 0 1 2).symm.trans
      ((edges code profile).trans (and_congr_right fun _ =>
        realize_profileFormula E blocks byBlock homGraph targetOne code profile))
  have maps : Realize E ![profiles, source, finiteSpace] (mapsTo 0 1 2) := by
    apply (realize_mapsTo E ![profiles, source, finiteSpace] 0 1 2).mpr
    refine ⟨on, ?_⟩
    intro code profile codeIn edge
    obtain ⟨canonical, canonicalIn, canonicalSpec⟩ := coordinate code codeIn
    have thisSpec := ((profileMapSpec code profile).mp edge).2
    have eq := graph_eq_of_edges E model thisSpec.1 canonicalSpec.1 fun x y =>
      (thisSpec.2 x y).trans (canonicalSpec.2 x y).symm
    exact eq.symm ▸ canonicalIn
  exact ⟨finiteSpace, finiteSquare, finiteOp, finiteZero, profiles,
    finiteGroup, finiteSpec, zeroSpec, pointwise, maps, profileMapSpec⟩

end OAI.PartitionConsistency.InternalBlockProfiles
