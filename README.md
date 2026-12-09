# AC zoo research: choice and cardinal order

**Frederico Cançado — articles and preliminary research**

[Lean formalizations and checked coverage](lean/README.md)

## Bases over one fixed field and the axiom of choice

**Frederico Cançado · Research preprint · 7 December 2026**

Fix a field $F$. Does the existence of a Hamel basis in every vector space over $F$ imply the axiom of choice? This preprint gives a proof in pure ZF that uses the same field throughout, including when $F$ is the two-element field or the rationals. The proof was developed with AI assistance and awaits independent mathematical review.

[Read the five-page preprint](articles/2026-12-07-fixed-field-bases/fixed-field-bases.pdf) · [Manuscript source](articles/2026-12-07-fixed-field-bases/fixed-field-bases.md) · [Literature check](articles/2026-12-07-fixed-field-bases/literature-check.md) · [Weak Choice Atlas entry](https://frederico-cancado.github.io/weak-choice-atlas/#principle/vector_basis_fixed_field?theory=ZF&research=1)

## Article — 14 October 2026 (corrected 15 October 2026)

### Algebraic closures: existence without uniqueness

[Read the 14-page article](articles/2026-10-14-algebraic-closures/algebraic_closures.pdf) · [Proofs, supplement, sources and research record](articles/2026-10-14-algebraic-closures/) · [Related articles](articles/2026-10-14-algebraic-closures/RELATED_ARTICLES.md) · [Website](https://frederico-cancado.github.io/weak-choice-atlas/articles/algebraic-closures/)

Relative to Con(ZF), a pure-ZF symmetric model separates universal existence of algebraic closures from their conditional uniqueness, even with dependent choice. Under existence, uniqueness is equivalent to the stated finite-group projection and finite-torsor compactness principles; existence and uniqueness together imply choice for arbitrary families of nonempty finite sets. The reverse implication from uniqueness to existence over pure ZF remains unresolved here.

Version **2026-10-15.1** is a preliminary preprint with complete proofs, a 33-page technical supplement, and two unchanged related papers redistributed under CC BY 4.0. Internal audits used AI assistance and are not external peer review or formal verification. No worldwide novelty certification is claimed.

## Latest complete report — 7 October 2026

[Read the 40-page PDF](reports/2026-10-07/Complete_research_results.pdf) · [Report and editable sources](reports/2026-10-07/) · [Source and evidence archive](reports/2026-10-07/complete-research-source-and-evidence.zip)

Version **2026-10-07.1** consolidates the finite-basis, NDS and cardinal-antichain consequences; BPI and order-extension obstruction; explicit compactness witnesses; cardinal arithmetic and choice consequences; parameter and Ramsey spectra; a finite-order extension; and earlier permutation-model criteria and counterexamples. The source archive includes **201 supporting mathematical and verification records**.

OpenAI's partition-principle construction is the external source. The report separates cited theorems, additional audited deductions, conditional statements and open questions. General PP ⇒ NDS is not established here; PP and BPI remain unresolved in the finite-order extension. The report is preliminary and AI-assisted; separate AI audits are not independent human peer review. Full formalization and worldwide novelty certification are not claimed.

[Verification record](reports/2026-10-07/DOCUMENT_CHECK.txt) · [Citation metadata](reports/2026-10-07/CITATION.cff) · [Version history](VERSION_HISTORY.txt) · [Checksums](SHA256SUMS.txt)

For a fixed citation, use the named author, report title, version and exact GitHub commit. No DOI is assigned. The original material is under CC BY 4.0 to the extent the contributor holds rights; see [LICENSE](LICENSE). Preserve the OpenAI construction attribution and AI-assistance disclosure.

## Earlier focused note — version 0.1

The earlier PDF and LaTeX remain unchanged below. Its narrower status statements should be read in their original context; the complete report supplies the current research status.

### Finite cardinal bases in the OpenAI partition-principle model

**Version 0.1 — preliminary research note, 7 October 2026.**

[Read the paper (PDF)](Finite_cardinal_bases_v0_1.pdf) · [LaTeX source](Finite_cardinal_bases_v0_1.tex)

This note extracts a finite coinitial basis property for the injection order on cardinalities from the stronger structural hypotheses of OpenAI’s partition-principle model. The consequences include NDS (no infinite strictly decreasing sequence of cardinalities) and the absence of infinite set-sized cardinal antichains, in the same model in which the axiom of choice fails.

### Contribution and dependencies

The model construction and the resolution of the partition-principle problem belong to **OpenAI**, in *The Partition Principle does not imply Choice*. This note proves an abstract finite-basis implication from the homogeneous-image hypotheses and applies it to the cited construction. It also records further cardinal-order consequences and open research questions.

The source is pinned to [OpenAI/math commit adc7f1241b42e322a6451854ab7e4b4c146bf78a](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a). See the [source manuscript](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Partition-Principle-does-not-imply-Choice-September-24-2026/partition-principle-without-choice.pdf). No third-party manuscript or Lean source is redistributed here.

The note does **not** prove the unrestricted implications PP ⇒ NDS or PP ⇒ FB, and it does not claim an independently constructed model. The historical references and exact dependencies appear in the paper.

### Status and attribution

This is a preliminary draft for review, not a peer-reviewed publication. It was prepared with substantial OpenAI Codex assistance in proof development, checking, literature searches, and drafting. The new deductions are not Lean-formalized. A bounded search completed on 7 October 2026 found no earlier publication of the central application; this is not a certification of worldwide priority or novelty.

Author: **Frederico Cançado** ([@frederico-cancado](https://github.com/frederico-cancado)). No DOI is assigned. For a fixed version, cite the author, paper title, version, and the specific release or commit URL.

### Supporting records

- [Literature search](LITERATURE_SEARCH_2026-10-07.txt): dated search scope and limitations.
- [OpenAI source audit](OPENAI_SOURCE_AUDIT_2026-10-07.txt): pinned source and attribution checks.
- [Mathematical review](MATHEMATICAL_REVIEW_2026-10-07.txt): separate AI-assisted proof audit, not human peer review.
- [Document check](DOCUMENT_CHECK.txt): compilation and visual inspection record.
- [Version history](VERSION_HISTORY.txt) and [file checksums](SHA256SUMS.txt).

Some audit records refer to retained local working files that are not distributed in this repository. The paper itself contains the arguments and bibliography.

### Rebuilding

Compile the LaTeX source twice with pdfLaTeX to resolve references. It uses standard mathematics and document-layout packages.

### License

Except where otherwise stated, the original material in this repository, including the paper PDF, its LaTeX source, and research notes, is licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/), to the extent the contributor holds rights in it. See [LICENSE](LICENSE) for the full terms.

For attribution, credit **Frederico Cançado** (GitHub: **frederico-cancado**), identify the paper title and version, and link to [this repository](https://github.com/frederico-cancado/AC-zoo-results). Include a license link and indicate changes, as required by CC BY 4.0. This permits sharing and adaptation, including commercial reuse, under those terms.

Third-party material retains its own terms. This license concerns protected expression; it does not assert exclusive rights over mathematical ideas or results. The attribution to OpenAI's model construction and the AI-assistance disclosure above remain applicable.
