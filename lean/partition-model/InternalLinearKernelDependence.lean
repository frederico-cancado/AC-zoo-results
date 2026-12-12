import InternalPastBlockProjections
import InternalInjectiveLinearImage
import InternalProjectedEigenCompression
import InternalSourceCharacterBlock
import InternalLinearSpanAnnihilation

/-! Nontrivial kernels from dependent images of independent families. -/

namespace OAI.PartitionConsistency.InternalLinearKernelDependence

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalZeroWordFold InternalFunctionVectorSpace InternalLinearBasis InternalIndependentSubsets
open InternalLinearSpan InternalSubspaceCosets InternalProjectionLinearity InternalLinearMapZero InternalInjectiveLinearImage
open InternalCoordinateTags InternalBasisCoordinates InternalPastBlockProjections InternalGeneratorCombination
open InternalFunctionSpaces InternalProjectedEigenCompression InternalSourceCharacterBlock InternalProjectedLabelFibers
open InternalLinearMapFold InternalLinearSpanAnnihilation

variable {M : Type*} (E : M → M → Prop)

/-- A linear map with no nonzero kernel vector in a span is injective on
that span. -/
theorem linear_injectiveOnSpan_of_trivialKernel (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval operator : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (trivial : ∀ x, Spanned E w scalars vectors generating zero alphabet eval x → EdgeSpec E operator x zero → x = zero) :
    ∀ x y image, Spanned E w scalars vectors generating zero alphabet eval x →
      Spanned E w scalars vectors generating zero alphabet eval y → EdgeSpec E operator x image →
      EdgeSpec E operator y image → x = y := by
  intro x y image xSpan ySpan xEdge yEdge
  obtain ⟨span, subspace, spanSpec⟩ := exists_linearSpanSubspace E model omegaSpec field space setup generatingSub
  have xCopy := xSpan
  have yCopy := ySpan
  obtain ⟨_, _, _, xFold⟩ := xCopy
  obtain ⟨_, _, _, yFold⟩ := yCopy
  have xIn := wordFold_result_mem E xFold
  have yIn := wordFold_result_mem E yFold
  have xSub := (spanSpec x).mpr ⟨xIn, xSpan⟩
  have ySub := (spanSpec y).mpr ⟨yIn, ySpan⟩
  obtain ⟨negative, negativeSub, yNegative, negativeY⟩ := subspace.inverseClosed y ySub
  have negativeIn := subspace.subset negative negativeSub
  have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨difference, ⟨differenceIn, differenceStep⟩, _⟩ :=
    existsUnique_stepValue E model cart space.additiveGroup.2.2.1 xIn negativeIn
  have differenceSub := subspace.addClosed x negative difference xSub negativeSub differenceStep
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  have imageIn := opInfo.2 x image xIn xEdge
  obtain ⟨negativeImage, negativeEdge, _⟩ :=
    ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 negative negativeIn
  have negativeImageIn := opInfo.2 negative negativeImage negativeIn negativeEdge
  obtain ⟨differenceImage, differenceEdge, _⟩ :=
    ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 difference differenceIn
  obtain ⟨sum, ⟨_, sumStep⟩, _⟩ :=
    existsUnique_stepValue E model cart space.additiveGroup.2.2.1 imageIn negativeImageIn
  have zeroImage := linearMap_zero E model field space linear
  have sumZero := linear.2.1 y negative zero image negativeImage zero sum yIn negativeIn yNegative
    yEdge negativeEdge zeroImage sumStep
  subst sum
  have differenceZero := linear.2.1 x negative difference image negativeImage differenceImage zero xIn negativeIn
    differenceStep xEdge negativeEdge differenceEdge sumStep
  subst differenceImage
  have differenceEq := trivial difference ((spanSpec difference).mp differenceSub).2 differenceEdge
  subst difference
  have result := space.additiveGroup.2.2.2.1 x negative y zero zero y x xIn negativeIn yIn
    differenceStep negativeY (space.additiveGroup.2.2.2.2.1 y yIn).1 (space.additiveGroup.2.2.2.2.1 x xIn).2
  exact result.symm

/-- If the indexed image of an independent family fails indexed independence,
a nonzero vector in the original span lies in the linear map's kernel. -/
theorem nonzero_kernel_of_dependent_indexed_image (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval operator theta original projected family : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (generatingSpec : ∀ v, E v generating ↔ ∃ i, E i theta ∧ EdgeSpec E original i v)
    (projectedMap : Realize E ![projected, theta, vectors] (mapsTo 0 1 2))
    (projectedSpec : ∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
      EdgeSpec E original i u ∧ EdgeSpec E operator u v)
    (familySpec : ∀ v, E v family ↔ ∃ i, E i theta ∧ EdgeSpec E projected i v)
    (dependent : ¬ (Realize E ![projected, theta, vectors] (injection 0 1 2) ∧
      Independent E w scalars vectors family scalarZero zero alphabet eval)) :
    ∃ x, Spanned E w scalars vectors generating zero alphabet eval x ∧ x ≠ zero ∧ EdgeSpec E operator x zero := by
  classical
  by_contra noKernel
  have trivial (x : M) (spanned : Spanned E w scalars vectors generating zero alphabet eval x)
      (edge : EdgeSpec E operator x zero) : x = zero := by
    by_contra ne
    exact noKernel ⟨x, spanned, ne, edge⟩
  have injective := linear_injectiveOnSpan_of_trivialKernel E model omegaSpec field space setup independent.1 linear trivial
  have generatorSpan (v : M) (hv : E v generating) : Spanned E w scalars vectors generating zero alphabet eval v := by
    obtain ⟨_, ⟨code, graph, fold⟩, _, _, _⟩ :=
      generator_has_oneHotCoefficients E model omegaSpec field space setup independent.1 hv
    obtain ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, _⟩ := graph
    exact ⟨code, coefficients, ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩, fold⟩
  obtain ⟨image, imageSpec, imageIndependent⟩ :=
    independent_image_of_injective_on_span E model omegaSpec field space setup independent linear injective
  have sameImage : image = family := model_extensionality E model fun v => by
    rw [imageSpec v, familySpec v]
    constructor
    · rintro ⟨u, hu, uv⟩
      obtain ⟨i, hi, iu⟩ := (generatingSpec u).mp hu
      exact ⟨i, hi, (projectedSpec i v).mpr ⟨hi, u, iu, uv⟩⟩
    · rintro ⟨i, hi, iv⟩
      obtain ⟨_, u, iu, uv⟩ := (projectedSpec i v).mp iv
      exact ⟨u, (generatingSpec u).mpr ⟨i, hi, iu⟩, uv⟩
  have familyIndependent : Independent E w scalars vectors family scalarZero zero alphabet eval := sameImage ▸ imageIndependent
  have originalInfo := (realize_injection E ![original, theta, vectors] 0 1 2).mp originalInj
  have projectedInj : Realize E ![projected, theta, vectors] (injection 0 1 2) := by
    refine (realize_injection E ![projected, theta, vectors] 0 1 2).mpr ⟨projectedMap, ?_⟩
    intro i j value hi hj iv jv
    obtain ⟨_, u, iu, uv⟩ := (projectedSpec i value).mp iv
    obtain ⟨_, v, jv', vv⟩ := (projectedSpec j value).mp jv
    have uIn := (generatingSpec u).mpr ⟨i, hi, iu⟩
    have vIn := (generatingSpec v).mpr ⟨j, hj, jv'⟩
    have equal := injective u v value (generatorSpan u uIn) (generatorSpan v vIn) uv vv
    subst v
    exact originalInfo.2 i j u hi hj iu jv'
  exact dependent ⟨projectedInj, familyIndependent⟩

/-- A linear map fixing the generators fixes every vector in their span. -/
theorem linearMap_fixes_span (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval operator vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (fixes : ∀ b, E b generating → EdgeSpec E operator b b)
    (spanned : Spanned E w scalars vectors generating zero alphabet eval vector) :
    EdgeSpec E operator vector vector := by
  obtain ⟨code, coefficients, combination, fold⟩ := spanned
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩ := combination
  have wordOn := ((realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap).1
  have tagsMap := ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  apply linearMap_preserves_alignedFold E model omegaSpec field space setup linear pair pair fold fold
  intro i la lb hi ea eb
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![word, n] 0 1).mp wordOn).2 i hi
  have same : lb = la := (unique lb eb).trans (unique la ea).symm
  subst lb
  obtain ⟨scalar, b, letter, _, tag, termEdge, termPair⟩ := terms i hi
  have sameLetter : letter = la := (unique letter termEdge).trans (unique la ea).symm
  subst letter
  have bIn := ((realize_mapsTo E ![tags, n, generating] 0 1 2).mp tagsMap).2 i b hi tag
  exact ⟨scalar, b, b, termPair, termPair, fixes b bIn⟩

/-- A linear family acting by a fixed 0–1 character on generators acts by
the same character on their whole finite span. -/
theorem bitEigen_on_span (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval indices family character vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (eigenGenerators : ∀ i op b, E i indices → EdgeSpec E family i op → E b generating →
      (E i character → EdgeSpec E op b b) ∧ (¬ E i character → EdgeSpec E op b zero))
    (spanned : Spanned E w scalars vectors generating zero alphabet eval vector) :
    ∀ i op output, E i indices → EdgeSpec E family i op → EdgeSpec E op vector output →
      (E i character → output = vector) ∧ (¬ E i character → output = zero) := by
  intro i op output hi edge outputEdge
  have linear := familyLinear i op hi edge
  have vectorIn : E vector vectors := by
    obtain ⟨_, _, _, fold⟩ := spanned
    exact wordFold_result_mem E fold
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![op, vectors] 0 1).mp
    ((realize_mapsTo E ![op, vectors, vectors] 0 1 2).mp linear.1).1).2 vector vectorIn
  constructor
  · intro charIn
    have fixed := linearMap_fixes_span E model omegaSpec field space setup linear
      (fun b hb => (eigenGenerators i op b hi edge hb).1 charIn) spanned
    exact (unique output outputEdge).trans (unique vector fixed).symm
  · intro charOut
    exact linearMap_kills_span E model omegaSpec field space setup linear
      (fun b hb => (eigenGenerators i op b hi edge hb).2 charOut) spanned outputEdge

#print axioms linearMap_fixes_span
#print axioms bitEigen_on_span

/-- Given the ordinal nonembedding, an independent original family has a
nonzero spanned vector whose finite basis support misses every earlier block. -/
theorem exists_nonzero_vector_avoiding_pastBlocks (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta previous blocks original generating : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (blocksOn : Realize E ![blocks, previous] (functionOn 0 1))
    (blockFinite : ∀ i block, E i previous → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockSub : ∀ i block b, E i previous → EdgeSpec E blocks i block → E b block → E b basis)
    (disjoint : ∀ i j bi bj c, E i previous → E j previous →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (generatingSpec : ∀ v, E v generating ↔ ∃ i, E i theta ∧ EdgeSpec E original i v)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (obstruction : ∀ finiteSets target,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
      Realize E ![target, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2)) :
    ∃ vector graph support,
      Spanned E w scalars vectors generating zero alphabet eval vector ∧ vector ≠ zero ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph ∧
      SupportSpec E basis scalarZero graph support ∧ Realize E ![support] finiteFormula ∧
      (∃ b, E b support) ∧
      ∀ j block b, E j previous → EdgeSpec E blocks j block → E b block → ¬ E b support := by
  have originalMap := ((realize_injection E ![original, theta, vectors] 0 1 2).mp originalInj).1
  obtain ⟨selected, finiteSpace, coefficientMap, projection, projected, family, selectedSpec, finiteSpec,
    coeffMap, coeffSpec, linear, law, projectedMap, projectedSpec, familySpec, covered⟩ :=
    exists_pastBlockProjectedFamily E model omegaSpec field space setup basisSpec blocksOn originalMap
  have dependent := no_indexed_independence_of_labelRank_obstruction E model omegaSpec field space setup
    basisSpec finiteSpec coeffMap coeffSpec blocksOn blockFinite blockSub familySpec disjoint covered ordinalTheta obstruction
  obtain ⟨vector, vectorSpan, nonzero, vectorKernel⟩ :=
    nonzero_kernel_of_dependent_indexed_image E model omegaSpec field space setup independent linear originalInj
      generatingSpec projectedMap projectedSpec familySpec dependent
  have vectorIn : E vector vectors := by
    obtain ⟨_, _, _, fold⟩ := vectorSpan
    exact wordFold_result_mem E fold
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have coeffValues := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2
  obtain ⟨graph, graphEdge, _⟩ := coeffValues vector vectorIn
  obtain ⟨zeroGraph, zeroGraphEdge, _⟩ := coeffValues zero space.additiveGroup.1
  have graphSpec := ((coeffSpec vector graph).mp graphEdge).2
  have zeroGraphSpec := ((coeffSpec zero zeroGraph).mp zeroGraphEdge).2
  have graphIn := coeffInfo.2 vector graph vectorIn graphEdge
  obtain ⟨_, support, supportFinite, supportSpec⟩ := (finiteSpec graph).mp graphIn
  have supportNonempty := basisSupport_nonempty_of_nonzero E model omegaSpec field space setup basisSpec graphSpec supportSpec nonzero
  refine ⟨vector, graph, support, vectorSpan, nonzero, graphSpec, supportSpec, supportFinite, supportNonempty, ?_⟩
  intro j block b hj blockEdge inBlock inSupport
  have selectedB := (selectedSpec b).mpr ⟨j, block, hj, blockEdge, inBlock⟩
  obtain ⟨bBasis, a, coefficient, nonzeroCoefficient⟩ := (supportSpec b).mp inSupport
  have maskedEdge := (law vector zero graph zeroGraph vectorKernel graphEdge zeroGraphEdge b a).mpr
    ⟨bBasis, .inl ⟨selectedB, coefficient⟩⟩
  exact nonzeroCoefficient (zeroVector_coefficient_zero E model omegaSpec field space setup basisSpec zeroGraphSpec maskedEdge)

theorem exists_nonzero_bitEigenvector_avoiding_pastBlocks (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta previous blocks original generating indices family character : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (blocksOn : Realize E ![blocks, previous] (functionOn 0 1))
    (blockFinite : ∀ i block, E i previous → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockSub : ∀ i block b, E i previous → EdgeSpec E blocks i block → E b block → E b basis)
    (disjoint : ∀ i j bi bj c, E i previous → E j previous →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (generatingSpec : ∀ v, E v generating ↔ ∃ i, E i theta ∧ EdgeSpec E original i v)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (obstruction : ∀ finiteSets target,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
      Realize E ![target, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2))
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (eigenGenerators : ∀ i op b, E i indices → EdgeSpec E family i op → E b generating →
      (E i character → EdgeSpec E op b b) ∧ (¬ E i character → EdgeSpec E op b zero)) :
    ∃ vector graph support,
      Spanned E w scalars vectors generating zero alphabet eval vector ∧ vector ≠ zero ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph ∧
      SupportSpec E basis scalarZero graph support ∧ Realize E ![support] finiteFormula ∧
      (∃ b, E b support) ∧
      (∀ j block b, E j previous → EdgeSpec E blocks j block → E b block → ¬ E b support) ∧
      ∀ i op output, E i indices → EdgeSpec E family i op → EdgeSpec E op vector output →
        (E i character → output = vector) ∧ (¬ E i character → output = zero) := by
  obtain ⟨vector, graph, support, span, nonzero, graphSpec, supportSpec, finite, nonempty, avoids⟩ :=
    exists_nonzero_vector_avoiding_pastBlocks E model omegaSpec field space setup basisSpec blocksOn blockFinite
      blockSub disjoint originalInj generatingSpec independent ordinalTheta obstruction
  exact ⟨vector, graph, support, span, nonzero, graphSpec, supportSpec, finite, nonempty, avoids,
    bitEigen_on_span E model omegaSpec field space setup familyLinear eigenGenerators span⟩

#print axioms exists_nonzero_bitEigenvector_avoiding_pastBlocks

#print axioms exists_nonzero_vector_avoiding_pastBlocks

#print axioms nonzero_kernel_of_dependent_indexed_image

#print axioms linear_injectiveOnSpan_of_trivialKernel

end OAI.PartitionConsistency.InternalLinearKernelDependence
