import InternalFiniteCompressedWitnesses
import InternalCompressedOperatorFamily
import InternalCompressedFamilyEigen
import InternalBitCharacterIndependence
import InternalCoordinateTags

/-! Independence of finitely selected compressed-character witnesses. -/

namespace OAI.PartitionConsistency.InternalFiniteCompressedIndependence

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalProjectionLinearity InternalIndependentSubsets InternalCoordinateTags
open InternalFiniteCompressedWitnesses InternalCompressedOperatorFamily InternalCompressedFamilyEigen
open InternalBitCharacterIndependence InternalCompressedCharacters InternalCompressedWitnessUnique

variable {M : Type*} (E : M → M → Prop)

/-- An internally finite injective enumeration of compressed characters has
an injectively indexed, internally independent family of witnesses. -/
theorem exists_independent_finiteCompressedWitnesses (model : Models E ZF)
    {w n scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap projection d characterSet enumeration : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (projectionLinear : LinearMapSpec E scalars vectors add action projection)
    (projectionLaw : ∀ v result original masked, EdgeSpec E projection v result →
      EdgeSpec E coefficientMap v original → EdgeSpec E coefficientMap result masked →
      ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
        ((E b d ∧ EdgeSpec E original b a) ∨ (¬ E b d ∧ a = scalarZero)))
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (enumerationInj : Realize E ![enumeration, n, characterSet] (injection 0 1 2))
    (characters : ∀ character, E character characterSet →
      CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character)
    (charSub : ∀ character, E character characterSet → ∀ i, E i character → E i indices) :
    ∃ witnesses image, Realize E ![witnesses, n, vectors] (injection 0 1 2) ∧
      (∀ v, E v image ↔ ∃ i, E i n ∧ EdgeSpec E witnesses i v) ∧
      (∀ i vector, E i n → EdgeSpec E witnesses i vector → ∃ character graph,
        EdgeSpec E enumeration i character ∧
          CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph) ∧
      Independent E w scalars vectors image scalarZero zero alphabet eval := by
  have enumMap := ((realize_injection E ![enumeration, n, characterSet] 0 1 2).mp enumerationInj).1
  have enumInfo := (realize_injection E ![enumeration, n, characterSet] 0 1 2).mp enumerationInj
  have enumMaps := (realize_mapsTo E ![enumeration, n, characterSet] 0 1 2).mp enumMap
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have coefficientMaps (v g : M) (edge : EdgeSpec E coefficientMap v g) :
      Realize E ![g, basis, scalars] (mapsTo 0 1 2) := by
    have vIn := edge_mem_domain E coeffInfo.1 edge
    exact ((finiteSpec g).mp (coeffInfo.2 v g vIn edge)).1
  have operatorMap (i op : M) (edge : EdgeSpec E family i op) : Realize E ![op, vectors, vectors] (mapsTo 0 1 2) := by
    have iIn := edge_mem_domain E familyOn edge
    exact (familyLinear i op iIn edge).1
  obtain ⟨witnesses, witnessMap, selected⟩ :=
    exists_finiteCompressedWitnesses E model omegaSpec hn enumMap characters
  have witnessInj := finiteCompressedWitnesses_injective E model omegaSpec field space setup basisSpec familyOn
    operatorMap coeffInfo.1 coeffSpec coefficientMaps charSub enumerationInj witnessMap selected
  obtain ⟨image, inverse, imageSpec, inverseInj, inverseEdges⟩ := exists_injectionImageInverse E model witnessInj
  have inverseMap := ((realize_injection E ![inverse, image, n] 0 1 2).mp inverseInj).1
  obtain ⟨labels, labelsMap, labelEdges⟩ := exists_composition E model inverseMap enumMap
  obtain ⟨compressedFamily, compressedOn, compressedEdges⟩ :=
    exists_compressedOperatorFamily E model space familyOn familyLinear projectionLinear
  have witnessInfo := (realize_mapsTo E ![witnesses, n, vectors] 0 1 2).mp witnessMap
  have inverseInfo := (realize_injection E ![inverse, image, n] 0 1 2).mp inverseInj
  have imageSub (v : M) (hv : E v image) : E v vectors := by
    obtain ⟨i, hi, edge⟩ := (imageSpec v).mp hv
    exact witnessInfo.2 i v hi edge
  have imageNonzero (v : M) (hv : E v image) : v ≠ zero := by
    obtain ⟨i, hi, edge⟩ := (imageSpec v).mp hv
    obtain ⟨_, _, _, witness⟩ := selected i v hi edge
    exact witness.2.1
  have labelSub (v label : M) (hv : E v image) (edge : EdgeSpec E labels v label) : ∀ i, E i label → E i indices := by
    obtain ⟨_, j, inverseEdge, enumEdge⟩ := (labelEdges v label).mp edge
    have jIn := ((inverseEdges v j).mp inverseEdge).2.1
    exact charSub label (enumMaps.2 j label jIn enumEdge)
  have labelInjective (u v lu lv : M) (hu : E u image) (hv : E v image)
      (eu : EdgeSpec E labels u lu) (ev : EdgeSpec E labels v lv) (same : lu = lv) : u = v := by
    obtain ⟨_, i, ui, ie⟩ := (labelEdges u lu).mp eu
    obtain ⟨_, j, vj, je⟩ := (labelEdges v lv).mp ev
    have iIn := ((inverseEdges u i).mp ui).2.1
    have jIn := ((inverseEdges v j).mp vj).2.1
    subst lv
    have sameIndex := enumInfo.2 i j lu iIn jIn ie je
    subst j
    exact inverseInfo.2 u v i hu hv ui vj
  have eigen (i op v label : M) (hi : E i indices) (edge : EdgeSpec E compressedFamily i op)
      (hv : E v image) (labelEdge : EdgeSpec E labels v label) :
      (E i label → EdgeSpec E op v v) ∧ (¬ E i label → EdgeSpec E op v zero) := by
    obtain ⟨_, j, invEdge, enumEdge⟩ := (labelEdges v label).mp labelEdge
    obtain ⟨_, jIn, witnessEdge⟩ := (inverseEdges v j).mp invEdge
    obtain ⟨character, graph, charEdge, witness⟩ := selected j v jIn witnessEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![enumeration, n] 0 1).mp enumMaps.1).2 j jIn
    have sameLabel := (unique character charEdge).trans (unique label enumEdge).symm
    subst character
    obtain ⟨_, original, originalEdge, opLinear, opEdges⟩ := (compressedEdges i op).mp edge
    exact compressedWitness_family_eigen E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
      projectionLinear.1 projectionLaw witness hi original originalEdge opLinear opEdges
  have indep := independent_of_distinct_bitCharacters E model omegaSpec field space setup imageSub imageNonzero
    compressedOn (fun i op _ edge => ((compressedEdges i op).mp edge).2.choose_spec.2.1)
    labelsMap labelSub labelInjective eigen
  exact ⟨witnesses, image, witnessInj, imageSpec, selected, indep⟩

#print axioms exists_independent_finiteCompressedWitnesses

end OAI.PartitionConsistency.InternalFiniteCompressedIndependence
