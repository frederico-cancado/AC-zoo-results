# Bases over a fixed field and the axiom of choice

Literature check, 7 December 2026.

**Finding.** I found no earlier proof of the fixed-field implication in the sources searched. Independent publications explicitly identify the question as open. The search establishes how the manuscript differs from the results below. Priority for the December manuscript remains unconfirmed.

## The statement compared

For a commutative field $F$, put $B(F):=\text{“every vector space over }F\text{ has a Hamel basis.”}$ The manuscript fixes one arbitrary $F$ and derives AC from $B(F)$ in ZF. Equivalently, over pure ZF its claim is that even $\exists F\,B(F)$ implies AC. One can therefore search for the same result under the existential formulation as well as under the fixed-field formulation.

## What earlier sources prove

| Source | What bears on the manuscript |
| --- | --- |
| [Bleicher (1964), p. 95](https://doi.org/10.4064/fm-54-1-95-107) | Introduces the basis assertion and considers restrictions to particular scalar fields. Tachtsis identifies the existential form with Howard–Rubin Form 428. |
| [Blass (1984)](https://doi.org/10.1090/conm/031/763890) | Derives multiple choice, hence AC in pure ZF, from basis existence for spaces over varying fields. The scalar field in the construction depends on the family of sets. |
| [Keremedis (1996)](https://doi.org/10.1090/S0002-9939-96-03305-9) and [Howard (2007)](https://doi.org/10.1002/malq.200610043) | Both obtain full choice from stronger hypotheses about extracting a basis from a prescribed generating set. Howard also deduces choice for well-ordered families of pairs from ordinary basis existence over the two-element field. |
| [Morillon (2009), Question 1, p. 422](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0903/moril.pdf#page=2) | Asks about the fixed-field implication, specifically for the rationals and the two-element field. The same paper proves that the existence of a nonzero linear form on every nonzero space over the two-element field implies choice for pairs. Basis existence supplies such a form. |
| [Howard and Tachtsis (2013)](https://doi.org/10.1002/malq.201200049) | Investigate the strength of basis existence for specific fields. Their questions about the existence of fields for which the reversal holds or fails are reproduced on [p. 85 of Kleppmann’s thesis](https://www.repository.cam.ac.uk/bitstream/1810/253759/1/thesis.pdf#page=85). |
| [Tachtsis (2018), pp. 288–289](https://dml.cz/bitstream/handle/10338.dmlcz/147398/CommentatMathUnivCarolRetro_59-2018-3_3.pdf#page=5) | Describes the fixed-field implication as open and discusses the existential version. The paper also gives results over ZFA, where atoms are permitted. |
| [Morillon, *Linear extenders and the Axiom of Choice*](https://arxiv.org/abs/1901.05146) | Obtains a linear extender from the existence of nonzero linear forms on nonzero spaces. Extension of scalar functionals has an established antecedent. |
| [Milnikel and Smith (May 2026), publisher’s summary](https://doi.org/10.1080/0025570X.2026.2627858) | Present an exposition deriving multiple choice from the assertion that every vector space has a basis. The published summary makes no fixed-field claim. |
| [Chieu-Minh Tran, Problem 6.1, in *Open Problems in Mathematical Logic* (August 2026)](https://arxiv.org/html/2608.26628v2#S6.Thmproblem1) | At the June Tianyuan workshop, Tran asked whether basis existence for vector spaces over a fixed field requires full choice. The question arose in a discussion of categoricity without choice. |
| [Fernandes, Mezabarba and Rodrigues (September 2026), Theorem 1.2 and §2](https://arxiv.org/html/2609.20140v2#S2) | Remove Foundation and work with every field of characteristic zero. Their proof takes bases over varying intermediate fields. The hypothesis $B(\mathbb Q)$ alone supplies only bases over $\mathbb Q$. |

A related rational-coefficient calculation appears in Proposition 2.29 of Niemiro’s preprint. Given a lift of a fiber index, the positive coefficients in that fiber pick out a finite nonempty subset. In the present manuscript, §2 and §3 construct the lifts from the basis hypothesis over the prescribed field for domains that embed in a power set of an ordinal. [Niemiro, Proposition 2.29](https://arxiv.org/html/2612.02977v1#Thmprop29).

## Search coverage

I searched under the fixed-field, existential-field, and finite-field formulations, including the rationals, the two-element field, Bleicher’s question, basis extraction, multiple choice, and Howard–Rubin Form 428. I checked recent arXiv records, Crossref title and bibliographic results, and OpenAlex forward citations to Blass, Howard, Howard–Tachtsis, Bleicher, and Tachtsis. The arXiv check covered the listed math.LO records from 1 November through 7 December and an all-date title and abstract search for basis and choice terminology. Papers can fall outside a subject listing or use different terminology.

An additional check concerned papers proving that the reals have a Hamel basis in particular models. A basis for the single space $\mathbb R$ over $\mathbb Q$ has a different logical scope from $B(\mathbb Q)$, which quantifies over every rational vector space. [*Hamel bases and well-ordering the continuum*](https://doi.org/10.1090/proc/14010).

The part of this draft to compare in a specialist review is §2. It constructs disjoint nonempty finite blocks in a single product-space basis, indexed by any subset of a power set of an ordinal. Sections 3 and 4 use that construction to build sections and recover AC. A separate internal rereading checked the index sets in the dependence argument, the treatment of parallel labels, and the final support intersection. No external assessment of the manuscript or its priority was located.
