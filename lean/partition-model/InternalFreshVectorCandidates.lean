import InternalFreshEligibleBlocks
import InternalFiniteRankFormula

/-! Definable sets of candidate vectors for the next proposal. -/

namespace OAI.PartitionConsistency.InternalFreshVectorCandidates

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalIndependentSubsets InternalLinearSpan InternalFiniteRankFormula
open InternalLinearKernelDependence InternalZeroWordFold InternalProjectionLinearity

variable {M : Type*} (E : M → M → Prop)

/-- The character's 0–1 eigenvalue property in the internal language. -/
def bitEigen {n : ℕ} (indices family character zero vector : Fin n) : Formula n :=
  rename ![indices, family, character, zero, vector]
    (.all (.all (.all (((Formula.mem 5 0).conj ((edge 1 5 6).conj (edge 6 4 7))).imp
      (((Formula.mem 5 2).imp (Formula.equal 7 4)).conj
        ((Formula.mem 5 2).neg.imp (Formula.equal 7 3)))))) : Formula 5)

theorem realize_bitEigen {n : ℕ} (env : Fin n → M) (indices family character zero vector : Fin n) :
    Realize E env (bitEigen indices family character zero vector) ↔
      ∀ i op output, E i (env indices) → EdgeSpec E (env family) i op → EdgeSpec E op (env vector) output →
        (E i (env character) → output = env vector) ∧ (¬ E i (env character) → output = env zero) := by
  simp [bitEigen, Realize, realize_rename, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castLT, Fin.castPred, and_imp]

/-- A support assigned by the support graph avoids every prior block. -/
def avoidsBlocks {n : ℕ} (supports blocks previous vector : Fin n) : Formula n :=
  rename ![supports, blocks, previous, vector]
    (.ex ((edge 0 3 4).conj (.all (.all (.all
      (((Formula.mem 5 2).conj ((edge 1 5 6).conj
        ((Formula.mem 7 6).conj (Formula.mem 7 4)))).neg))))) : Formula 4)

theorem realize_avoidsBlocks {n : ℕ} (env : Fin n → M) (supports blocks previous vector : Fin n) :
    Realize E env (avoidsBlocks supports blocks previous vector) ↔
      ∃ support, EdgeSpec E (env supports) (env vector) support ∧
        ∀ i block b, E i (env previous) → EdgeSpec E (env blocks) i block → E b block → ¬ E b support := by
  simp [avoidsBlocks, Realize, realize_rename, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castLT, Fin.castPred]

/-- A candidate is a nonzero common eigenvector in the independent span whose
support avoids the earlier blocks. -/
def freshVectorCandidate : Formula 14 :=
  (spannedFormula 0 1 2 3 4 5 6 13).conj <|
  (Formula.equal 13 4).neg.conj <|
  (bitEigen 7 8 9 4 13).conj <|
  avoidsBlocks 10 11 12 13

theorem realize_freshVectorCandidate (w scalars vectors generating zero alphabet eval indices family character supports blocks previous vector : M) :
    Realize E (Fin.snoc ![w, scalars, vectors, generating, zero, alphabet, eval, indices, family, character, supports, blocks, previous] vector)
      freshVectorCandidate ↔
      Spanned E w scalars vectors generating zero alphabet eval vector ∧ vector ≠ zero ∧
      (∀ i op output, E i indices → EdgeSpec E family i op → EdgeSpec E op vector output →
        (E i character → output = vector) ∧ (¬ E i character → output = zero)) ∧
      ∃ support, EdgeSpec E supports vector support ∧
        ∀ i block b, E i previous → EdgeSpec E blocks i block → E b block → ¬ E b support := by
  simp [freshVectorCandidate, Realize, realize_spannedFormula, realize_bitEigen, realize_avoidsBlocks]

/-- Separation collects all candidate vectors in a single internal set. -/
theorem exists_freshVectorCandidates (model : Models E ZF)
    (w scalars vectors generating zero alphabet eval indices family character supports blocks previous : M) :
    ∃ candidates, ∀ vector, E vector candidates ↔ E vector vectors ∧
      Spanned E w scalars vectors generating zero alphabet eval vector ∧ vector ≠ zero ∧
      (∀ i op output, E i indices → EdgeSpec E family i op → EdgeSpec E op vector output →
        (E i character → output = vector) ∧ (¬ E i character → output = zero)) ∧
      ∃ support, EdgeSpec E supports vector support ∧
        ∀ i block b, E i previous → EdgeSpec E blocks i block → E b block → ¬ E b support := by
  obtain ⟨candidates, spec⟩ := (realize_separation E freshVectorCandidate).mp
    (model _ (IsZFAxiom.separation freshVectorCandidate))
      ![w, scalars, vectors, generating, zero, alphabet, eval, indices, family, character, supports, blocks, previous] vectors
  exact ⟨candidates, fun vector => (spec vector).trans
    (and_congr_right fun _ => realize_freshVectorCandidate E w scalars vectors generating zero alphabet eval indices family character supports blocks previous vector)⟩

theorem exists_nonempty_freshVectorCandidates (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta previous blocks original generating indices family character coefficientMap supports : M}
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
      (E i character → EdgeSpec E op b b) ∧ (¬ E i character → EdgeSpec E op b zero))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (supportsSpec : ∀ vector s, EdgeSpec E supports vector s ↔ E vector vectors ∧ ∃ graph,
      EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph s) :
    ∃ candidates, (∃ vector, E vector candidates) ∧ ∀ vector, E vector candidates ↔ E vector vectors ∧
      Realize E (Fin.snoc ![w, scalars, vectors, generating, zero, alphabet, eval, indices, family, character,
        supports, blocks, previous] vector) freshVectorCandidate := by
  obtain ⟨candidates, raw⟩ := (realize_separation E freshVectorCandidate).mp
    (model _ (IsZFAxiom.separation freshVectorCandidate))
      ![w, scalars, vectors, generating, zero, alphabet, eval, indices, family, character, supports, blocks, previous] vectors
  obtain ⟨vector, graph, support, span, nonzero, graphSpec, supportSpec, _, _, avoids, eigen⟩ :=
    exists_nonzero_bitEigenvector_avoiding_pastBlocks E model omegaSpec field space setup basisSpec blocksOn blockFinite
      blockSub disjoint originalInj generatingSpec independent ordinalTheta obstruction familyLinear eigenGenerators
  have vectorIn : E vector vectors := by
    obtain ⟨_, _, _, fold⟩ := span
    exact wordFold_result_mem E fold
  have graphEdge := (coeffSpec vector graph).mpr ⟨vectorIn, graphSpec⟩
  have supportEdge := (supportsSpec vector support).mpr ⟨vectorIn, graph, graphEdge, supportSpec⟩
  have candidate := (realize_freshVectorCandidate E w scalars vectors generating zero alphabet eval indices family character
    supports blocks previous vector).mpr ⟨span, nonzero, eigen, support, supportEdge, avoids⟩
  exact ⟨candidates, ⟨vector, (raw vector).mpr ⟨vectorIn, candidate⟩⟩, raw⟩

#print axioms exists_nonempty_freshVectorCandidates

#print axioms exists_freshVectorCandidates

end OAI.PartitionConsistency.InternalFreshVectorCandidates
