# Bipartite cuts and edge-disjoint triangle packings in dense graphs

**Yilong Meng and Kailin Liu**  
Central South University of Forestry and Technology (CSUFT), Changsha, Hunan, China

This repository formalizes the density corollary of Theorem A in Section 7 of
[Triangle covers in split graphs via maximum exterior packings](https://github.com/swat22544/tuza-split-graphs/blob/2c916d3ff87884cf98774b6b4e8b52c2f870d869/paper/manuscript.pdf).
It contains the complete Lean proof of this corollary. The
[companion repository](https://github.com/swat22544/tuza-split-graphs/tree/2c916d3ff87884cf98774b6b4e8b52c2f870d869)
contains a wider project. The [earlier Lean proof](https://github.com/swat22544/tuza-split-graphs/blob/2c916d3ff87884cf98774b6b4e8b52c2f870d869/supplement/Lean/RootThree.lean)
uses the maximum packing number in its public statement.

## Exact claim

Let $G$ be a finite simple graph with $n$ vertices and $m$ edges. Assume
$16m^2 \ge 3n^4$. There is a two-colouring of the vertices and a family
$P$ of pairwise edge-disjoint triangles such that at most $2|P|$ edges
have endpoints of the same colour.

A colour class may be empty. The statement includes the empty graph, where
both the edge set and the packing may be empty. Triangles are three-element
cliques. For two distinct triangles, sharing an edge is equivalent to sharing
two vertices. This explains the intersection bound in the Lean statement.

Deleting the monochromatic edges makes the graph bipartite and hence
triangle-free. Thus the minimum number of edges meeting all triangles is at
most twice the maximum packing size in this density range. Conversely, a cut
meeting the bound with the maximum packing number admits a witnessing packing
because the graph is finite.

## Why study this cut?

The result connects extremal graph theory and triangle packing. In a
split graph, an optimal packing of triangles meeting the independent part
leaves a graph on the clique after the occupied bases are removed. A
two-colouring of this residual graph controls the remaining covering cost
via the reduction in [Traverso Gianini's draft](https://github.com/jtraverso/tuza-norin-sun-palomar/blob/ff6cb41ea764a0e308badfa88495d7c4a1aa6f5c/manuscript/tuza-split-draft.md).
The cut theorem itself requires no split partition.

The threshold $\sqrt{3}n^2/4$ is below $7n^2/16$ in the
[residual density argument of Casibus Perplexis](https://github.com/Ovidio1988/Erdos-167-Tuza/blob/44b710c944b04a76dced10cbf7e87af0311cdb5a/DENSE.md).
For sufficiently large orders, [Blumenthal et al., Theorem 5](https://arxiv.org/abs/1909.11371v3)
give a stronger range via their edge and triangle decomposition bound.
Here the implication has no unspecified lower cutoff on the order.
Priority is unknown. The claim covers one sufficient condition for
[Tuza's conjecture](https://doi.org/10.1007/BF01787705).
The general problem, the split-graph transfer and the other results of the
paper lie outside the Comparator target.

## Proof outline

Write $S$ for the sum of squared degrees and $T$ for the number of
triangles. For a fixed root vertex, give each neighbour weight $1-2p$
and all other vertices weight $1$, with $0\le p\le 1$. The sum of
products of endpoint weights over the edges is affine in each weight
separately. Rounding each weight to a sign can only decrease this sum
if one always selects the cheaper endpoint. With signs, the sum is
twice the number of monochromatic edges minus $m$.

Compare a minimum-cost cut with the rounded cut for every root and sum.
If $b$ denotes the minimum monochromatic edge count, the result is

$$
nb \le nm-pS+6p^2T.
$$

This generalizes the full-neighbourhood calculation in the
[proof of Sudakov's Lemma 2.3](https://arxiv.org/pdf/0706.4101#page=3).
At $p=1/\sqrt{3}$ the last term is $2T$. By Cauchy–Schwarz,
$nS\ge 4m^2$, so the density assumption gives $S\ge \sqrt{3}nm$.
It follows that $nb\le 2T$.

For $n>0$, label the vertices bijectively modulo $n$. Group the triangles
by their label sum. Two triangles of equal sum that share an edge must have
the same third vertex. A largest class $P$ therefore satisfies
$T\le n|P|$ and gives the required packing. The empty vertex set is
handled separately.

## Lean files and checks

- [Challenge.lean](Challenge.lean) states the claim independently using Mathlib.
  Its deliberate placeholder belongs only to the Comparator statement.
- [Solution.lean](Solution.lean) contains the proof, including the cut and
  packing constructions. Both modules use the declaration
  `TuzaSplit.RootThree.bipartize` and should be compiled separately.
- [comparator.json](comparator.json) selects just that theorem, with no
  unspecified definitions. The only permitted axioms are `propext`,
  `Quot.sound` and `Classical.choice`.
- [formalization.yaml](formalization.yaml) describes sources, attribution,
  automation, alignment and review.

Use elan and the pinned [toolchain](lean-toolchain) and
[manifest](lake-manifest.json).

```sh
lake exe cache get
lake build Solution
lake build Challenge
```

The Challenge placeholder warning is expected. The
[full verification workflow](.github/workflows/palomar-preflight.yml)
uses a pinned PalomarSubmission pipeline. A successful preflight alone
does not imply registry acceptance, publication or human peer review.

## Authorship, automation and licence

OpenAI Codex contributed substantially to the mathematics, Lean proof,
checks and writing. DeepSeek and local Qwen models supplied exploratory
suggestions in the broader project. Gemini reviewed selected manuscript text.
No human review of this port or independent referee report is claimed.

The Lean project uses the [Apache License 2.0](LICENSE).
[NOTICE](NOTICE) identifies adapted material. Cited articles and the
linked manuscript retain their own terms.
