# Formalization coverage

Source baseline for this register is AC-zoo-results commit [`74eb32d`](https://github.com/frederico-cancado/AC-zoo-results/tree/74eb32d5a90f63ab8896a0d6ad2cd91f6c50abaa). The [Weak Choice Atlas](https://github.com/frederico-cancado/weak-choice-atlas) is the companion catalogue. Its research entries cite these manuscripts and its standard entries cite the literature. A catalogue entry or data check does not establish a Lean proof.

## October 7 complete research report

| Source section | Status |
| --- | --- |
| [Finite bases, NDS and cardinal antichains](../reports/2026-10-07/sections/finite_basis.tex) | The OpenAI model forces the internal ordinal-product and homogeneous-image hypotheses. Lean checks the first-appearance partition, its family graph, individual slice surjections and bijections, and ordinal-indexed selection of bijections for the non-well-orderable slices. It also checks the typed normal-form assembly with supplied data, the product order argument and profile transfer, and the abstract order consequences. In arbitrary models of ZF, the internal finite-basis sentence implies that every internal cardinal antichain is finite. The consistency application still requires deriving the internal finite-basis sentence from the generator hypotheses and ordinal choice. |
| [Cardinal order and exponentiation](../reports/2026-10-07/sections/cardinals.tex) | The powerset-root bound and terminal-root argument have typed proofs under finite coinitiality. The model-specific action and absorptions, exact cardinal records and lattice, Hartogs and Lindenbaum values, exponent tables and support bounds, and choice/Ramsey consequences need formal proofs. |
| [OEP, BPI and parameters](../reports/2026-10-07/sections/bpi_variants.tex) | The evidence ZIP already contains `SixCycleAudit.lean`, checked in the October project with Lean 4.34.1. It covers the three-copy overlap and assignment compatibility. The order-extension and BPI obstructions, compactness witnesses and their extensions, parameter variants and Ramsey spectra need formal proofs. |
| [Finite-order forcing extension](../reports/2026-10-07/sections/new_model.tex) | The same ZIP contains `FiniteHeightAudit.lean`, checked in the October project with Lean 4.34.1. Its finite-height argument is one step toward the chain-condition proof. The forcing construction, chain conditions, preservation, real cardinal calculations, local fields, old-set comparisons, nonsplitting and bounds need formal proofs. |
| [Earlier permutation-model results](../reports/2026-10-07/sections/earlier_models.tex) | The group criteria, topology constraints, finite-choice obstructions, and counterexamples for specific architectures need formal proofs. The imported attempts retain their historical and conditional status. |

The original PP model, including the PP, ordinal-choice and failure-of-choice results, is [OpenAI's construction](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a). The two existing audits in the evidence ZIP were recompiled against that pinned dependency. The report's [verification section](../reports/2026-10-07/sections/verification.tex) records the earlier checks and the unresolved questions, including unrestricted PP–NDS–FB directions. The evidence ZIP and source map preserve the fuller arguments and their provenance.

## Algebraic closures

The [article](../articles/2026-10-14-algebraic-closures/algebraic_closures.tex) and [supplement](../articles/2026-10-14-algebraic-closures/algebraic_closures_supplement.tex) contain finite field theory, the BPI arguments, finite-group characterizations, choice consequences of conditional uniqueness, the ZFA and pure-ZF model constructions, and additional restricted correspondences. Lean coverage begins with the matching and finite inverse-system arguments in the [build guide](README.md). The existence/uniqueness implications as theorems of the stated base theory and the relative-consistency statements require the corresponding field and model infrastructure. Uniqueness implying existence over pure ZF is recorded as unresolved in the article.

## Nielsen–Schreier and fixed-field bases

The [build guide](README.md) maps the new Lean declarations to the relevant paper steps. Independence of the Schreier generators, remaining algebraic and ordinal constructions, and interpretation into ZF are still outstanding. In both manuscripts the equivalences over ZF are claims of the preliminary manuscripts awaiting independent review.
