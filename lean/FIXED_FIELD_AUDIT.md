# Fixed-field formalization: statement and evidence audit

This note compares the 7 December 2026 manuscript, *Bases over one fixed field and the axiom of choice*, with the checked `partition-model` declarations. It does not certify novelty, peer review, or full archive coverage.

## Headline claim

The manuscript states in pure ZF that for every commutative field `F` with `0 ≠ 1`, every vector space over `F` has a Hamel basis if and only if AC holds. The checked target now covers **both directions of the encoded equivalence**, expressed in the first-order membership language:

- [`fixedFieldBasisImpliesAC`](partition-model/InternalFixedFieldBasis.lean) quantifies over field carrier and operation tables, requires [`fieldTable`](partition-model/InternalFields.lean) and [`basesForField`](partition-model/InternalFixedFieldBasis.lean), and concludes the set-language `AC` sentence.
- [`realize_fieldTable`](partition-model/InternalFields.lean) identifies that field formula with the displayed `FieldTable` structure: the scalar laws, distinct zero and one, commutative multiplication, and inverses of nonzero scalars.
- [`realize_vectorSpaceTable`](partition-model/InternalAlgebraFormulas.lean) and [`realize_linearBasis`](partition-model/InternalLinearBasis.lean) connect the formulas to the displayed internal operation-table and finite-combination specifications. In `BasisSpec`, vector zero and scalar zero are separate parameters. A combination uses an internal natural-number length, scalar coefficients, and injective generator tags; its value is an internal word fold.
- [`realize_basesForField`](partition-model/InternalFixedFieldBasis.lean) identifies the formula with a hypothesis quantified over every internally presented vector-space table and valid combination setup over the same field. [`realize_fixedFieldBasisImpliesAC`](partition-model/InternalFixedFieldBasis.lean) exposes the final model-semantic statement.
- [`realize_fixedFieldBasisImpliesAC_of_ZF`](partition-model/InternalFixedFieldChoiceComplete.lean) proves the target in every model of the project's first-order `ZF`; [`derives_fixedFieldBasisImpliesAC`](partition-model/InternalFixedFieldChoiceComplete.lean) obtains a finite first-order derivation from that theory by completeness. This is not merely a Mathlib theorem in a choice-using ambient universe: the conclusion and hypotheses are interpreted inside each membership model.

- [`basesForField_of_AC`](partition-model/InternalFixedFieldBasisEquivalence.lean) proves the encoded converse in every model of ZF using the internal greedy basis construction. [`derives_fixedFieldBasisIffAC`](partition-model/InternalFixedFieldBasisEquivalence.lean) derives the quantified encoded equivalence from ZF by first-order completeness; its guarded audit passed 9,480 jobs.

The resulting object-language derivation is from ZF, without an AC axiom among its premises. The Lean proof uses the **standard Lean axioms** `propext`, `Classical.choice`, and `Quot.sound` in the metatheory, as recorded by guarded `#print axioms` checks in [`Audit.lean`](partition-model/Audit.lean). No `sorryAx` occurs in the audited named theorem's dependency footprint. The explicit natural-number proof-code witness is existentially obtained by completeness; the source does not publish a concrete numeral.

## Concrete field witness

[`InternalF2Witness.two_field`](partition-model/InternalF2Witness.lean) constructs an explicit two-element field table in the concrete `ZFSet` membership model, using Boolean XOR and conjunction. [`InternalF2Witness.two_field_has_finiteSupportSpace`](partition-model/InternalF2Witness.lean) applies the internal construction to give a finitely supported vector space for every internal coordinate set. Both declarations pass the guarded axiom audit with the standard Lean metatheoretic axioms. These two declarations alone do not establish the universal basis hypothesis or the converse implication; the later concrete-model witness below adds the former for this model.

## Field-table interpretation

[`InternalFieldBridge.fieldStructure`](partition-model/InternalFieldBridge.lean) constructs an ordinary Lean `Field` on the external carrier of any encoded `FieldTable` in a model of the formal ZF theory. [`field_add_spec`](partition-model/InternalFieldBridge.lean) and [`field_mul_spec`](partition-model/InternalFieldBridge.lean) identify its operations with the encoded graphs; `field_zero_val` and `field_one_val` identify its constants. This is one direction of field correspondence in the classical Lean metatheory. It does not by itself interpret bases, construct an internal basis from an external one, or prove the converse implication in ZF. The named construction and operation checks pass the guarded standard-axiom audit.

## Vector-space-table interpretation

[`InternalVectorBridge.moduleStructure`](partition-model/InternalVectorBridge.lean) constructs a Lean module over that interpreted field from any encoded `VectorSpaceTable` in a model of ZF. [`group_add_spec`](partition-model/InternalVectorBridge.lean) and [`module_smul_spec`](partition-model/InternalVectorBridge.lean) match addition and scalar action to the encoded graphs; `group_zero_val` matches vector zero. These are classical metatheoretic interpretations of the external carriers, with guarded standard-axiom checks. They do not yet show that the internal finite-word basis specification is equivalent to a Lean basis, or that an external basis is represented by a set inside an arbitrary model. Models may have nonstandard internal finite lengths, so that comparison requires additional proof; this result does not prove `AC ⇒ B(F)` in ZF.

## Basis-set representation in the concrete model

[`InternalConcreteBasisBridge.exists_set_representing_basis`](partition-model/InternalConcreteBasisBridge.lean) shows that, for any encoded field and vector-space tables in the concrete `ZFSet.{0}` model, a set in that universe contains exactly the vectors of some external Lean basis of the interpreted module. [`internal_omega_mem_standard`](partition-model/InternalConcreteBasisBridge.lean) proves that each member of any internally specified omega in this concrete model is a standard natural numeral; [`mem_omega_iff_standard`](partition-model/InternalConcreteBasisBridge.lean) proves the corresponding fact for `ZFSet.omega`. These results use the Lean metatheory, and the basis-set construction uses classical choice. These declarations alone do not establish `BasisSpec`; the concrete-model equivalence and witness below provide the subsequent step.

## Finite function graph correspondence

For standard `n` in the concrete `ZFSet.{0}` model, [`numeralEquiv`](partition-model/InternalConcreteBasisBridge.lean) identifies the elements of the encoded numeral with `Fin n`. [`decode_encode_finiteGraph`](partition-model/InternalConcreteBasisBridge.lean) and [`encode_decode_finiteGraph`](partition-model/InternalConcreteBasisBridge.lean) prove that finite functions into a model set and their internal operation graphs round-trip. [`encodeFiniteGraph_injection_iff`](partition-model/InternalConcreteBasisBridge.lean) matches internal injectivity with ordinary injectivity. These named declarations are in the guarded audit. They establish finite-function coding, not by themselves the scalar-vector combination, span, independence, or full internal basis correspondence.

## Concrete finite-word fold correspondence

[`InternalConcreteBasisBridge.wordFold_decoded`](partition-model/InternalConcreteWordBridge.lean) shows that any internal `WordFold` in the concrete `ZFSet.{0}` model has a standard finite length and agrees with an ordinary `Fin.foldl` of the decoded letters, for a compatible update function. [`wordFold_encoded`](partition-model/InternalConcreteWordBridge.lean) proves the reverse construction: an ordinary finite word and its fold admit an internal word code and fold. The results retain their stated model, operation, and update hypotheses; they do not yet establish the scalar-vector combination, span, independence, or full basis-predicate correspondence.

## Concrete scalar-vector combination correspondence

[`InternalConcreteCombinationBridge.combination_decoded`](partition-model/InternalConcreteCombinationBridge.lean) decodes an internal combination in the concrete `ZFSet.{0}` model into a finite coefficient family and an injectively indexed vector family, identifying each word letter's components. [`combination_and_sum_decoded`](partition-model/InternalConcreteCombinationBridge.lean) interprets an internal combination and its fold as an ordinary finite sum of scalar multiples, with injectively indexed vectors. In the other direction, [`combination_and_sum_encoded`](partition-model/InternalConcreteCombinationBridge.lean) represents any injectively indexed finite family of basis vectors and coefficients by an internal combination and fold with the same finite-sum value. These results use the stated internal field, vector-space, and combination-setup hypotheses and standard Lean metatheoretic axioms. The concrete-model basis equivalence below combines these steps; they do not establish the converse implication in ZF.

## Concrete basis equivalence and joint witness

[`InternalConcreteBasisBridge.basisSpec_iff_external`](partition-model/InternalConcreteBasisEquivalence.lean) proves that, in the concrete `ZFSet.{0}` model and under its displayed field, space, combination-setup, omega and subset hypotheses, `BasisSpec` is equivalent to ordinary linear independence and spanning in the interpreted Lean module. [`concrete_internal_basis_exists`](partition-model/InternalConcreteBasisEquivalence.lean) constructs such a basis for every encoded vector-space table and valid combination setup in this model. [`concrete_ZFC_joint_witness`](partition-model/InternalConcreteBasisEquivalence.lean) combines the concrete model of ZFC with a field table and the full encoded `BasesForField` hypothesis, using the explicit nontrivial two-element field. These are metatheoretic results using standard Lean axioms, including `Classical.choice`; they are not a derivation of `AC ⇒ B(F)` inside arbitrary ZF models.

## Proof correspondence and remaining checks

The source's Section 2 disjoint-block lemma has a checked alternative proof: [`basis_with_disjoint_singleton_blocks`](partition-model/InternalBasisSingletonBlocks.lean) derives Choice from the basis hypothesis and extends the coordinate units of a full product to an internal basis. It produces pairwise disjoint nonempty finite blocks for any internal index set. This theorem uses the equivalence proved independently by the coded-section route; it does not certify the manuscript's particular allocation proof.

The present formal proof uses a route through coded bases and sections. It need not formalize every line of the manuscript's product-allocation argument. Its checked path includes:

1. [`pointwiseFiniteSubspace_has_codedBasis`](partition-model/InternalCodedInheritedBasis.lean): from the encoded basis hypothesis, a closed inherited subspace of the indicated pointwise finite-support space has a basis coded by an ordinal powerset.
2. [`codedSections_of_fixedFieldBases`](partition-model/InternalFixedFieldChoiceComplete.lean): the kernel construction and coded-basis retraction yield sections of surjections whose domains embed in ordinal powersets.
3. [`AC_of_codedSections`](partition-model/InternalCodedSections.lean): the coded section principle yields internal AC.

The compiled theorem is a strong formal result about the project's explicitly encoded structures. The repository has not yet completed an independent end-to-end faithfulness audit connecting every informal set-theoretic field, vector space, Hamel basis, and finite linear combination to these encodings. The encoded converse and equivalence are now named first-order ZF results; other manuscript and archive results remain unverified. An arbitrary-model faithfulness audit and independent mathematical review remain necessary. The earlier historical notes about the forward implication being open refer to earlier checkpoints.

## Reproduction

Use the exact OpenAI source, Lean and Mathlib revisions in [`partition-model/README.md`](partition-model/README.md). With the encoded equivalence and singleton-block result, `lake build Audit` completed with 9,485 jobs; the named results were included in its guarded axiom checks. Preserve the OpenAI source attribution and Apache-2.0 notices, the repository's CC BY 4.0 terms, and the manuscript's authorship and AI-assistance disclosure when adapting material.
