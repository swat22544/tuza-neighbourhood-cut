/-
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Bipartization by a triangle packing in dense graphs

The density corollary of Theorem A in Section 7 of
*Triangle covers in split graphs via maximum exterior packings*,
Yilong Meng and Kailin Liu. This result applies to arbitrary finite
simple graphs. It does not assert Tuza's conjecture in general.

This file is the independent statement for Comparator. The proof of
the same theorem appears in Solution.
-/

public section
namespace TuzaSplit.RootThree

/-- Every finite simple graph of order n and size m with 16m² ≥ 3n⁴
admits a two-colouring with at most twice as many monochromatic edges
as triangles in some edge-disjoint triangle packing.

Here P consists of three-vertex cliques. Distinct members meet in at
most one vertex, which is precisely edge-disjointness. Deleting the
monochromatic edges leaves a bipartite graph. -/
theorem bipartize.{u} {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : 3 * Fintype.card V ^ 4 ≤ 16 * G.edgeFinset.card ^ 2) :
    ∃ (c : V → Bool) (P : Finset (Finset V)),
      P ⊆ G.cliqueFinset 3 ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → (A ∩ B).card ≤ 1) ∧
      (G.edgeFinset.filter fun e =>
        ∀ u ∈ e.toFinset, ∀ v ∈ e.toFinset, c u = c v).card ≤ 2 * P.card := by
  sorry

end TuzaSplit.RootThree
