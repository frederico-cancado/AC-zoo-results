# The partition-principle model in Lean

This package checks extensions and reusable lemmas for the first-order membership language of OpenAI's *The Partition Principle does not imply Choice*. The original construction and its code come from [OpenAI Math at `adc7f124`](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/SetTheory/PartitionConsistency). The October 7 AC ZOO report uses this construction as an external input.

[HomogeneousInputs.lean](HomogeneousInputs.lean) proves that the original model forces a nonempty generator whose products with ordinals surject onto all nonempty sets, and whose non-well-orderable surjective images are bijective with the generator. The consistency theorem retains the original target `ZF + PP + ACwo + ¬AC`. [InternalGraphs.lean](InternalGraphs.lean) constructs first-order definable graphs by Replacement. [InternalSlices.lean](InternalSlices.lean) builds the internal family of first-appearance slices, proves that each element has a unique first index, and constructs an internal surjection onto each nonempty slice. The homogeneous-image hypothesis yields a bijection for each non-well-orderable slice. [InternalOrdinalChoice.lean](InternalOrdinalChoice.lean) selects from a definable family with a common internal bound, and [InternalSliceCandidates.lean](InternalSliceCandidates.lean) collects the selected slice bijections in an internal graph. [InternalOrdinalOrder.lean](InternalOrdinalOrder.lean) proves comparison of internal ordinals and the existence of a unique least member of a definable nonempty class of internal ordinals. [InternalAntichains.lean](InternalAntichains.lean) derives finiteness of internal cardinal antichains from the internal finite-basis sentence in any model of ZF. [InternalHomogeneousFiniteBasis.lean](InternalHomogeneousFiniteBasis.lean) derives the finite-basis implication from first-order ZF and verifies consistency of `ZF + PP + ACwo + FB + NDS + ¬AC` together with finiteness of cardinal antichains. [InternalDescendingSequences.lean](InternalDescendingSequences.lean) derives a forward-comparable pair and excludes strictly descending sequences from the finite-basis sentence in arbitrary models of ZF.

[InternalCopiedPart.lean](InternalCopiedPart.lean) assembles the selected bijections into one bijection between the generator times the copied index set and the union of those slices. [InternalEmbeddingOrdinals.lean](InternalEmbeddingOrdinals.lean) collects the least embedding ordinals of the well-orderable slices. [InternalSliceInjections.lean](InternalSliceInjections.lean) bounds these ordinals by their union and selects the corresponding internal injections. [InternalNormalFormParts.lean](InternalNormalFormParts.lean) proves the two parts are disjoint and cover the presented set, and embeds the well-orderable part in a product of ordinals. [InternalLexicographicOrder.lean](InternalLexicographicOrder.lean) checks the internal lexicographic well-order on that product. The internal [graph operations](InternalGraphOperations.lean) also handle composition, restriction, inversion of bijections, and images.

[InternalWellOrderRecursion.lean](InternalWellOrderRecursion.lean) and [InternalOrderTypes.lean](InternalOrderTypes.lean) construct ordinal order types within the model. These give the two parameters in [the cardinal normal form](InternalHomogeneousNormalForm.lean). [InternalCardinalProfiles.lean](InternalCardinalProfiles.lean) collects the canonical least pairs, and [InternalOrdinalPairBases.lean](InternalOrdinalPairBases.lean) finds a finite coinitial subset. [InternalFiniteChoice.lean](InternalFiniteChoice.lean) proves finite selection using the model's own omega, and [InternalFiniteBasisTransfer.lean](InternalFiniteBasisTransfer.lean) applies it to recover a finite basis of the original family.

[InternalWordCodes.lean](InternalWordCodes.lean) derives from ZF the first-order sentence asserting existence of the internal finite-word set for each alphabet. [InternalWordOperations.lean](InternalWordOperations.lean) checks first-order append, and [InternalWordInduction.lean](InternalWordInduction.lean) derives induction on word codes from decomposition into prefix and final letter.

[InternalPowerSets.lean](InternalPowerSets.lean) proves strict Cantor growth and preserves injections and bijections by taking internal powersets. [InternalPowerIteration.lean](InternalPowerIteration.lean) implements the iteration in the model's own omega. [InternalPowerRootBounds.lean](InternalPowerRootBounds.lean) derives the fixed-target depth bound and terminal-root theorem from first-order ZF with finite bases as an antecedent.

[InternalCardinalDependentChoice.lean](InternalCardinalDependentChoice.lean) derives the first-order cardinal consequences from ZF, including internal Cantor–Bernstein, finitely many minimal cardinal classes represented in a family, and the well-foundedness and dependent-choice characterizations.

[InternalWordFold.lean](InternalWordFold.lean) constructs evaluation graphs, [InternalWordConcatenation.lean](InternalWordConcatenation.lean) applies them to append, and [InternalSignedWordReduction.lean](InternalSignedWordReduction.lean) constructs a signed alphabet, its involution, and the internal pop-or-push reduction function for each generator set. [InternalReducedWords.lean](InternalReducedWords.lean) proves that the output contains no adjacent inverse pair.

Run from this directory with Git and Elan installed. The package pins Lean 4.34.1 and the same Mathlib revision as the original formalization.

```sh
mkdir -p .lake
git clone --depth=1 --filter=blob:none --no-checkout https://github.com/openai/math.git .lake/openai-source
git -C .lake/openai-source sparse-checkout init --cone
git -C .lake/openai-source sparse-checkout set lean/OAI/SetTheory/PartitionConsistency
git -C .lake/openai-source fetch --depth=1 --filter=blob:none origin adc7f1241b42e322a6451854ab7e4b4c146bf78a
git -C .lake/openai-source checkout --detach adc7f1241b42e322a6451854ab7e4b4c146bf78a
lake exe cache get Mathlib
lake build
```

Use a short checkout path on Windows. The older toolchain's cache extractor can hit the Windows path-length limit on nested Mathlib artifacts. The upstream files and their license are fetched into the ignored build directory.
