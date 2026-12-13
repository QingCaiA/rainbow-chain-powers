# Attribution and licences

QingCaiA, *Vertex deletion for rainbow triangle chains under prescribed colour counts*, 13 December 2026. OpenAI Codex contributed to the mathematical investigation, proofs, Lean implementation, checking, literature comparisons, tests and exposition. No independent referee has validated this work.

* Code, test scripts and configuration are © 2026 QingCaiA under the [MIT licence](LICENSE). The upstream MIT notice is retained.
* The paper, README files, proof guide, literature comparison and explanatory material are © 2026 QingCaiA under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([legal text](https://creativecommons.org/licenses/by/4.0/legalcode.en)). Credit QingCaiA, link the [source](https://github.com/QingCaiA/rainbow-chain-powers) and licence, and indicate changes. The paper adapts earlier CC BY 4.0 arguments identified below, adding the protected test, scaled deletion bounds and their proof.
* Lean and the Lake dependencies are external, each under its own licence. No distribution of their checkouts, caches or binaries is included. The [manifest](lake-manifest.json) pins the revisions, including [mathlib](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). The kernel replay regards these dependencies as its base.

## Direct predecessors

1. [QingCaiA, rainbow-long-chains, 0877003](https://github.com/QingCaiA/rainbow-long-chains/tree/0877003a3e5f5ca456f42eb518d28d2305a2a0be), MIT code and CC BY 4.0 documents. [Its notice](https://github.com/QingCaiA/rainbow-long-chains/blob/0877003a3e5f5ca456f42eb518d28d2305a2a0be/NOTICE.md) records earlier work including the [four-triangle paper](https://github.com/QingCaiA/rainbow-loose-paths/tree/a0b620428e1d7535c18b69866ccc5b30df1cf04c). This is the source for counting, completion, routes, exact quotas, verification scripts and cut plans.
2. [QingCaiA, rainbow-chain-recursion, 8c17040](https://github.com/QingCaiA/rainbow-chain-recursion/tree/8c1704040448424f5b90110119cc6fc97934f4d6), MIT code and CC BY 4.0 documents. [Its notice](https://github.com/QingCaiA/rainbow-chain-recursion/blob/8c1704040448424f5b90110119cc6fc97934f4d6/NOTICE.md) covers the previous upper construction. We use the ordinary upper bound and modify its payment and trimming lemmas to allow a protected induced subgraph.
3. [QingCaiA, rainbow-triangle-ranks, ba40547](https://github.com/QingCaiA/rainbow-triangle-ranks/tree/ba405479f99763a5127a010591df27fe6e59de1a), MIT code and CC BY 4.0 documents. This already covers the ordinary paired growth and strict ratios. The ratio comparison in Spectrum draws on the real-power argument in Law92. The common multiplier and two deletion allowances extend the undilated scales appearing there. The argument assigning indices in Protection proceeds by local failure certificates.

## Source changes

[Unmodified verification inputs](verification/unmodified.tsv) are listed by SHA-256. [Five upstream checks](verification/sources.tsv) identify the exact comparisons. All source file names below refer to the Rainbow directory unless otherwise stated.

* Foundation, Problem, Reserves and Initial collect relevant portions of earlier modules. Section comments name the originals. They expose the edge allocation and orientation lemmas, remove unrelated imports and supply a direct three-cycle check. Start adapts UpperGrowth with an elementary large reserve. ReserveGroups generalizes Fund to any finite number of disjoint groups.
* Register, Scan, Compare, Direct and Dense parameterize the corresponding sample argument. RowBound, Anchor and Partners adapt Fence, Overflow, Third, Matched and Common. Run, Labels, Depth, Tiles, Window and Relay are shortened or parameterized versions of the route and port machinery. The copy predicate now records membership in the retained vertex set. Height and Protection implement the second test. Populations separates the common counting argument from its two uses.
* Indices, Ledger, Trim, Widths and Targets have reduced or redirected imports. Avoid replaces the equal-colour obstruction in Trim by the absence of a crossing edge. Hollow starts the payment induction of Batches at a nonempty reserve. Filling adapts the upper-half argument from AnyBudget to the complement of a prescribed subset of edges.
* Scales, HierarchyAll, Force, Deletion, WindowLaw, Interval, Spectrum and Contrast assemble the quantitative results. Root Audit.lean and Rainbow.lean target this library. The standalone examples script tests the arithmetic only.

Bibliographic credit is independent of priority. The preceding work on the original question is detailed in [PRIORITY.md](PRIORITY.md).
