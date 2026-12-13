# Vertex deletion for rainbow triangle chains under prescribed colour counts

[Paper and proofs in Chinese](PAPER.md) · [Lean statements](verification/statements.txt) · [Proof map](CLAIMS.md) · [Verification](verification/check.txt) · [Prior work](PRIORITY.md)

Write $T_m$ for the chain of triangles on triples $(2i,2i+1,2i+2)$ for $0\le i<m$. All edges in a copy must have distinct colours. For every ordered list of $k$ nonnegative colour counts summing to $\binom n2$, one can choose a realization on $K_n$ and then delete vertices so that no rainbow $T_m$ remains. Let $d_m(k,n)$ be the smallest budget of deleted vertices that always suffices. Counts are exact before deletion. Formally see [Possible and deletionLeast](Rainbow/Deletion.lean).

**Theorem.** Fix $r\ge2$ and set $S_r=4r+10$. For all positive integers $k,n$ with $S_r k\le n$ and $B_r n^{2r+1}\le k(S_rk)^{2r+1}$, where $B_r$ is [entry r](Rainbow/WindowLaw.lean),

$$
 d_{2r}(k,n)\asymp_r k(k/n)^r,\qquad
 d_{2r+1}(k,n)\asymp_r k(k/n)^{r+1}.
$$

[The integer inequalities](Rainbow/Interval.lean) hold throughout this interval. [One quota vector](Rainbow/Force.lean) forces both lower bounds against every realization and every permitted deletion set. For any fixed integer $M\ge0$, every sufficiently large $k$ admits a common order $n\asymp_r k^{1+1/(2r+1)}$ for which $d_{2r+1}>0$ and $M d_{2r+1}<d_{2r}$. See [criticalSplit](Rainbow/Contrast.lean).

**Mechanism.** In the lower bound, each vertex receives a height from its ability to start a chain after arbitrary small exclusions. An extra test requires that the exclusions leave a given vertex and its reserved colours available. This yields a local [assignment of only r−1 indices](Rainbow/Protection.lean) on vertices connected to the given one. It controls collisions without constructing a long path of reserved colours. The smallest group of colours supplies that vertex in the odd case. The even case can lose this group altogether. For the converse, edges incident to vertices scheduled for deletion absorb unit payments, so the nested prefixes can end at a larger minimum width. A central edge between two junctions cannot cross any allowed cut.

The ordinary least-start thresholds of the two chains have the same order. Their [paired law and infinite strict separation](Rainbow/Spectrum.lean) are proved here again as consequences. They are already covered by [rainbow-triangle-ranks](https://github.com/QingCaiA/rainbow-triangle-ranks/tree/ba405479f99763a5127a010591df27fe6e59de1a). The upper bound comes from [rainbow-chain-recursion](https://github.com/QingCaiA/rainbow-chain-recursion/tree/8c1704040448424f5b90110119cc6fc97934f4d6). No general classification of graphs of degeneracy two is asserted.

**Reproduction.** With Git, Python 3.10+ and the pinned Lean toolchain on PATH, run `lake exe cache get` followed by `python verify.py --record`. For an existing dependency cache, supply `--packages PATH` to the verifier. It checks nine dependency revisions, recompiles project sources from an empty build directory and audits and replays every project declaration against the external imports. The separate `python examples.py` regression tests do not supply any lemma to Lean.

[Contributions and licensing](NOTICE.md) · Research with OpenAI Codex · No independent peer review.
