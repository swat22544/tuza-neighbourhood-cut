/-
SPDX-License-Identifier: Apache-2.0

This is an extracted and adapted proof from the Lean supplement to
Yilong Meng and Kailin Liu, Triangle covers in split graphs via maximum
exterior packings, Section 7. See NOTICE for contributions and sources.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt

/-!
# Dense graph bipartization

The proof rounds a vertex bias separately in each coordinate, averages
over neighbourhoods, then uses a largest sum class of triangles modulo
the order of the graph as an explicit packing.
-/

@[expose] public section

/- Adapted from the SplitResidual module of Juan Pablo Traverso Gianini.
Only the elementary unordered-edge and cut constructions are used. -/
namespace TuzaSplit.SplitResidual
open Finset
open scoped Sym2
variable {K : Type*} [DecidableEq K]

def cliqueEdges [Fintype K] : Finset (Sym2 K) :=
  univ.filter fun e => ¬e.IsDiag

def pure (a b c : K) : Finset (Sym2 K) := {s(a,b), s(a,c), s(b,c)}

variable [Fintype K]

def internal (E : Finset (Sym2 K)) (cut : K → Bool) : Finset (Sym2 K) :=
  E.filter fun e => ∀ v ∈ e.toFinset, ∀ w ∈ e.toFinset, cut v = cut w

theorem mem_internal_pair {E : Finset (Sym2 K)} {cut : K → Bool} {v w : K} :
    s(v,w) ∈ internal E cut ↔ s(v,w) ∈ E ∧ cut v = cut w := by
  simp only [internal, mem_filter, Sym2.toFinset_mk_eq, mem_insert, mem_singleton]
  refine and_congr_right fun _ => ⟨fun h => h _ (Or.inl rfl) _ (Or.inr rfl), ?_⟩
  rintro h x (rfl | rfl) y (rfl | rfl)
  all_goals first | rfl | exact h | exact h.symm

end TuzaSplit.SplitResidual

/- Adapted from the ResidualGraph module of Juan Pablo Traverso Gianini.
Here we only need the edges of one three-vertex clique. -/
namespace TuzaSplit.ResidualGraph
open Finset
open scoped Sym2
variable {V : Type*} [DecidableEq V]

/-- The unordered pairs of distinct vertices of a finite vertex set. -/
def triangleEdges (T : Finset V) : Finset (Sym2 V) := T.sym2.filter (fun e => ¬e.IsDiag)

theorem triangleEdges_triple {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    triangleEdges {a,b,c} = SplitResidual.pure a b c := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [triangleEdges,mem_filter,mk_mem_sym2_iff,Sym2.mk_isDiag_iff]
    refine ⟨?_, ?_⟩
    · simp only [mem_insert, mem_singleton]
      rintro ⟨⟨(rfl | rfl | rfl), (rfl | rfl | rfl)⟩, hne⟩ <;>
        first | exact (hne rfl).elim | simp [SplitResidual.pure]
    · intro h
      have hh {x y : V} (he : s(u,v) = s(x,y))
          (hx : x ∈ ({a,b,c} : Finset V)) (hy : y ∈ ({a,b,c} : Finset V))
          (hn : x ≠ y) : (u ∈ ({a,b,c} : Finset V) ∧ v ∈ ({a,b,c} : Finset V)) ∧ u ≠ v := by
        have hu : u ∈ s(x,y) := by rw [← he]; simp
        have hv : v ∈ s(x,y) := by rw [← he]; simp
        have hn' : ¬s(u,v).IsDiag := by rwa [he, Sym2.mk_isDiag_iff]
        have f (z : V) (hz : z ∈ s(x,y)) : z ∈ ({a,b,c} : Finset V) := by
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact hx
          · exact hy
        exact ⟨⟨f u hu, f v hv⟩, (Sym2.mk_isDiag_iff.not.mp hn')⟩
      simp only [SplitResidual.pure, mem_insert, mem_singleton] at h
      rcases h with h | h | h
      · exact hh h (by simp) (by simp) hab
      · exact hh h (by simp) (by simp) hac
      · exact hh h (by simp) (by simp) hbc

end TuzaSplit.ResidualGraph

namespace TuzaSplit.ResidualCount
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Sum of squares of the vertex degrees. -/
def score (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ v, G.degree v ^ 2

omit [Fintype V] in
/-- Distinct triples with a shared edge have distinct label sums. -/
private theorem same_sum {n : ℕ} [NeZero n] (idx : V ≃ Fin n) {A B : Finset V}
    (ha : A.card = 3) (hb : B.card = 3)
    (he : ∑ x ∈ A, idx x = ∑ x ∈ B, idx x) (hne : A ≠ B) :
    (A ∩ B).card ≤ 1 := by
  by_contra! h
  have al : A ∩ B ⊆ A := inter_subset_left
  have bl : A ∩ B ⊆ B := inter_subset_right
  have lt : (A ∩ B).card < 3 := by
    by_contra! hc
    exact hne ((eq_of_subset_of_card_le al (by omega)).symm.trans
      (eq_of_subset_of_card_le bl (by omega)))
  obtain ⟨a,hA⟩ := card_eq_one.mp (show (A \ (A ∩ B)).card = 1 by
    rw [card_sdiff_of_subset al]; omega)
  obtain ⟨b,hB⟩ := card_eq_one.mp (show (B \ (A ∩ B)).card = 1 by
    rw [card_sdiff_of_subset bl]; omega)
  rw [← sum_sdiff al, ← sum_sdiff bl, hA, hB, sum_singleton, sum_singleton] at he
  have ab := idx.injective (add_right_cancel he)
  apply hne
  calc
    A = A \ (A ∩ B) ∪ (A ∩ B) := (sdiff_union_of_subset al).symm
    _ = B \ (A ∩ B) ∪ (A ∩ B) := by rw [hA,hB,ab]
    _ = B := sdiff_union_of_subset bl

/-- Choose the largest class of a cyclic triangle colouring. This counts
triangles by the sum of vertex labels, as in the residual density note
of Casibus Perplexis. -/
theorem cyclic (G : SimpleGraph V) [DecidableRel G.Adj] (hn : Fintype.card V ≠ 0) :
    ∃ P : Finset (Finset V), P ⊆ G.cliqueFinset 3 ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → (A ∩ B).card ≤ 1) ∧
      (G.cliqueFinset 3).card ≤ Fintype.card V * P.card := by
  classical
  let n := Fintype.card V
  let : NeZero n := ⟨hn⟩
  let idx : V ≃ Fin n := Fintype.equivFin V
  let tag (T : Finset V) : Fin n := ∑ x ∈ T, idx x
  let cl := G.cliqueFinset 3
  let group (z : Fin n) := cl.filter (fun T => tag T = z)
  obtain ⟨z, _, hz⟩ := exists_max_image univ (fun w => (group w).card)
    ⟨0, mem_univ _⟩
  have hall : group z ⊆ cl := filter_subset _ _
  refine ⟨group z, hall, ?_, ?_⟩
  · intro A hA B hB hne
    apply same_sum idx (mem_cliqueFinset_iff.mp (hall hA)).card_eq
      (mem_cliqueFinset_iff.mp (hall hB)).card_eq _ hne
    exact (mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm
  calc
    cl.card = ∑ w : Fin n, (group w).card :=
      card_eq_sum_card_fiberwise (f := tag) (fun _ _ => mem_univ _)
    _ ≤ ∑ _ : Fin n, (group z).card := sum_le_sum hz
    _ = _ := by simp [n]

private theorem weighted_count {α β : Type*} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [∀ a b, Decidable (R a b)] (w : β → ℕ) :
    (∑ a ∈ A, ∑ b ∈ B.filter (R a), w b) =
      ∑ b ∈ B, (A.filter (fun a => R a b)).card * w b := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_filter (fun a => R a b) (fun _ => w b), sum_const, smul_eq_mul]

/-- Count the contribution of each vertex once for every incident edge. -/
theorem score_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    score G = ∑ e ∈ G.edgeFinset, ∑ v ∈ univ.filter (fun v => v ∈ e), G.degree v := by
  rw [weighted_count G.edgeFinset univ (fun e v => v ∈ e) (fun v => G.degree v)]
  simp_rw [← G.incidenceFinset_eq_filter, G.card_incidenceFinset_eq_degree, score, sq]

omit [DecidableEq V] in
/-- Handshaking and Cauchy-Schwarz give the complementary lower bound. -/
theorem cauchy (G : SimpleGraph V) [DecidableRel G.Adj] :
    4 * G.edgeFinset.card ^ 2 ≤ Fintype.card V * score G := by
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v => G.degree v)
  rw [card_univ, Nat.cast_id, G.sum_degrees_eq_twice_card_edges, mul_pow] at h
  exact h

end TuzaSplit.ResidualCount

namespace TuzaSplit.BiasedCut
open Finset SplitResidual
open scoped Sym2
noncomputable section

variable {K : Type*}

/-- The product of the two endpoint weights. -/
def prod (f : K → ℝ) : Sym2 K → ℝ :=
  Sym2.lift ⟨fun a b => f a * f b, fun _ _ => mul_comm _ _⟩

@[simp] theorem prod_mk (f : K → ℝ) (u v : K) : prod f s(u,v) = f u * f v := rfl

variable [DecidableEq K] [Fintype K]
variable (E : Finset (Sym2 K)) (sub : E ⊆ cliqueEdges)

include sub in
private theorem round_one (f : K → ℝ) (x : K) (hx : |f x| ≤ 1) :
    ∃ z : ℝ, (z = 1 ∨ z = -1) ∧
      (∑ e ∈ E, prod (Function.update f x z) e) ≤ ∑ e ∈ E, prod f e := by
  have each (e : Sym2 K) (he : e ∈ E) :
      (1 + f x) * prod (Function.update f x 1) e +
      (1 - f x) * prod (Function.update f x (-1)) e = 2 * prod f e := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      have ne : u ≠ v := Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (sub he)).2
      by_cases hu : u = x
      · subst u
        simp only [prod_mk,Function.update_self,Function.update_of_ne ne.symm]
        ring
      by_cases hv : v = x
      · subst v
        simp only [prod_mk,Function.update_self,Function.update_of_ne hu]
        ring
      simp only [prod_mk,Function.update_of_ne hu,Function.update_of_ne hv]
      ring
  have sumEq := sum_congr rfl each
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at sumEq
  by_cases h1 : (∑ e ∈ E, prod (Function.update f x 1) e) ≤ ∑ e ∈ E, prod f e
  · exact ⟨1,Or.inl rfl,h1⟩
  refine ⟨-1,Or.inr rfl,?_⟩
  by_contra! h2
  obtain ⟨lo,hi⟩ := abs_le.mp hx
  have p := mul_le_mul_of_nonneg_left (le_of_not_ge h1) (show 0 ≤ 1 + f x by linarith)
  have q := mul_le_mul_of_nonneg_left (le_of_lt h2) (show 0 ≤ 1 - f x by linarith)
  rcases lt_or_eq_of_le hi with h | h
  · have t := mul_lt_mul_of_pos_left h2 (by linarith : 0 < 1 - f x)
    linarith only [p,t,sumEq]
  · have t := mul_lt_mul_of_pos_left (lt_of_not_ge h1) (by linarith : 0 < 1 + f x)
    linarith only [q,t,sumEq]

include sub in
private theorem round_all (U : Finset K) (f : K → ℝ) (hf : ∀ u, |f u| ≤ 1)
    (fixed : ∀ u ∉ U, f u = 1 ∨ f u = -1) :
    ∃ c : K → Bool, (∑ e ∈ E, prod (fun u => if c u then 1 else -1) e) ≤
      ∑ e ∈ E, prod f e := by
  induction U using Finset.induction_on generalizing f with
  | empty =>
    let c : K → Bool := fun u => decide (f u = 1)
    have eq : (fun u => if c u then (1:ℝ) else -1) = f := by
      funext u
      rcases fixed u (notMem_empty u) with h|h <;> norm_num [c,h]
    exact ⟨c,by rw [eq]⟩
  | @insert x U hx ih =>
    obtain ⟨z,hz,le⟩ := round_one E sub f x (hf x)
    let g := Function.update f x z
    have hg (u : K) : |g u| ≤ 1 := by
      by_cases h : u = x
      · subst u
        rcases hz with rfl|rfl <;> norm_num [g]
      simpa only [g,Function.update_of_ne h] using hf u
    have fixed' (u : K) (hu : u ∉ U) : g u = 1 ∨ g u = -1 := by
      by_cases h : u = x
      · subst u
        simpa only [g,Function.update_self] using hz
      simpa only [g,Function.update_of_ne h] using
        fixed u (by simp [h,hu])
    obtain ⟨c,hc⟩ := ih g hg fixed'
    exact ⟨c,hc.trans le⟩

theorem cut_identity (c : K → Bool) :
    2 * ((internal E c).card : ℝ) = E.card +
      ∑ e ∈ E, prod (fun u => if c u then 1 else -1) e := by
  have each (e : Sym2 K) (he : e ∈ E) :
      2 * (if e ∈ internal E c then (1:ℝ) else 0) =
        1 + prod (fun u => if c u then 1 else -1) e := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      cases hu : c u <;> cases hv : c v <;>
        norm_num [mem_internal_pair,he,hu,hv]
  have sumEq := sum_congr rfl each
  have eq : E.filter (fun e => e ∈ internal E c) = internal E c := by
    ext e
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  rw [← mul_sum, ← sum_filter,eq,sum_add_distrib] at sumEq
  simpa using sumEq

include sub in
/-- A deterministic cut costs no more than independent signs with
prescribed means in the interval [-1,1]. -/
theorem biased_cut (f : K → ℝ) (hf : ∀ u, |f u| ≤ 1) :
    ∃ c : K → Bool, 2 * ((internal E c).card : ℝ) ≤
      E.card + ∑ e ∈ E, prod f e := by
  obtain ⟨c,hc⟩ := round_all E sub univ f hf (by simp)
  exact ⟨c,by rw [cut_identity]; exact add_le_add le_rfl hc⟩

end
end TuzaSplit.BiasedCut

namespace TuzaSplit.NeighbourScore

open SimpleGraph Finset ResidualCount ResidualGraph
open scoped Sym2
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V]

def weight (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ) (v u : V) : ℝ :=
  if G.Adj v u then 1-a else 1

def edgeProduct (f : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u w => f u * f w, fun _ _ => mul_comm _ _⟩

omit [DecidableEq V] [Fintype V] in
@[simp] theorem edgeProduct_mk (f : V → ℝ) (u w : V) :
    edgeProduct f s(u,w) = f u * f w := rfl

private theorem flag_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : Finset V} (ht : T ∈ G.cliqueFinset 3) :
    (G.edgeFinset.filter (fun e => e ∈ triangleEdges T)).card = 3 := by
  have sub : triangleEdges T ⊆ G.edgeFinset := by
    obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp ht)
    rw [triangleEdges_triple hab.ne hac.ne hbc.ne]
    intro e he
    simp only [SplitResidual.pure,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact mem_edgeFinset.mpr hab
    · exact mem_edgeFinset.mpr hac
    · exact mem_edgeFinset.mpr hbc
  have eq : G.edgeFinset.filter (fun e => e ∈ triangleEdges T) = triangleEdges T := by
    ext e
    rw [mem_filter]
    exact ⟨And.right, fun he => ⟨sub he,he⟩⟩
  rw [eq]
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp ht)
  rw [triangleEdges_triple hab.ne hac.ne hbc.ne]
  have ab := hab.ne
  have ac := hac.ne
  have bc := hbc.ne
  simp [SplitResidual.pure, ab, ac, bc, Ne.symm ab, Ne.symm bc]

/-- Every triangle has exactly three flags, one per edge. -/
theorem flags_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ e ∈ G.edgeFinset, ((G.cliqueFinset 3).filter (fun T => e ∈ triangleEdges T)).card)
      = 3 * (G.cliqueFinset 3).card := by
  calc
    _ = ∑ e ∈ G.edgeFinset, ∑ T ∈ G.cliqueFinset 3,
        if e ∈ triangleEdges T then (1:ℕ) else 0 := by simp [sum_boole]
    _ = ∑ T ∈ G.cliqueFinset 3, (G.edgeFinset.filter (fun e => e ∈ triangleEdges T)).card := by
      rw [sum_comm]
      exact sum_congr rfl fun T _ => sum_boole (R := ℕ) (fun e => e ∈ triangleEdges T) _
    _ = _ := by rw [sum_congr rfl (fun _ ht => flag_edges G ht)]; simp [mul_comm]

/-- A common neighbour of the endpoints completes the edge to a triangle. -/
theorem common_count (G : SimpleGraph V) [DecidableRel G.Adj]
    {b c : V} (hbc : G.Adj b c) :
    (G.neighborFinset b ∩ G.neighborFinset c).card =
      ((G.cliqueFinset 3).filter (fun T => s(b,c) ∈ triangleEdges T)).card := by
  apply card_bij (fun v _ => ({b,c,v} : Finset V))
  · intro v hv
    obtain ⟨hb,hc⟩ := mem_inter.mp hv
    rw [mem_neighborFinset] at hb hc
    refine mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr
      ⟨hbc,hb,hc⟩),?_⟩
    simp [triangleEdges,hbc.ne]
  · intro v hv w _ h
    obtain ⟨hb,hc⟩ := mem_inter.mp hv
    rw [mem_neighborFinset] at hb hc
    have vb := hb.ne.symm
    have vc := hc.ne.symm
    have hd : v ∈ ({b,c,w} : Finset V) := by rw [← h]; simp
    simpa [vb,vc] using hd
  · intro T ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    have hc := mem_cliqueFinset_iff.mp ht
    obtain ⟨hb,hc'⟩ := mk_mem_sym2_iff.mp (mem_filter.mp he).1
    have sub : ({b,c} : Finset V) ⊆ T := insert_subset hb (singleton_subset_iff.mpr hc')
    obtain ⟨v,hv⟩ := card_eq_one.mp (show (T \ {b,c}).card = 1 by
      rw [card_sdiff_of_subset sub,hc.card_eq]; simp [hbc.ne])
    have eq : ({b,c,v} : Finset V) = T := by
      have hh := union_sdiff_of_subset sub
      rw [hv] at hh
      simpa using hh
    rw [← eq] at hc
    obtain ⟨_,h1,h2⟩ := is3Clique_triple_iff.mp hc
    exact ⟨v,mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr h1,(mem_neighborFinset _ _ _).mpr h2⟩,eq⟩

private theorem one_edge (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ)
    (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    (∑ v, edgeProduct (weight G a v) e) =
      (Fintype.card V:ℝ) - a*(∑ w ∈ univ.filter (fun w => w ∈ e), G.degree w : ℕ)
        + a^2 * ((G.cliqueFinset 3).filter (fun T => e ∈ triangleEdges T)).card := by
  induction e using Sym2.inductionOn with
  | _ b c =>
    have hbc : G.Adj b c := mem_edgeFinset.mp he
    have hf : univ.filter (fun w => w ∈ s(b,c)) = ({b,c} : Finset V) := by
      ext w
      simp [Sym2.mem_iff]
    rw [hf, sum_pair hbc.ne, ← common_count G hbc]
    let ind (A : Finset V) (v : V) : ℝ := if v ∈ A then 1 else 0
    have cnt (A : Finset V) : ∑ v, ind A v = (A.card : ℝ) := by
      unfold ind
      rw [← sum_filter]
      simp
    have expand (v : V) :
        edgeProduct (weight G a v) s(b,c) =
          1 - a*(ind (G.neighborFinset b) v + ind (G.neighborFinset c) v)
            + a^2*ind (G.neighborFinset b ∩ G.neighborFinset c) v := by
      simp only [edgeProduct_mk,weight,ind,mem_inter,mem_neighborFinset]
      simp only [G.adj_comm b v,G.adj_comm c v]
      by_cases vb : G.Adj v b <;> by_cases vc : G.Adj v c <;> simp [vb,vc]
      ring
    simp_rw [expand]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_add_distrib,cnt,cnt,cnt,
      card_neighborFinset_eq_degree,card_neighborFinset_eq_degree]
    simp

/-- Exact neighbourhood average for every real value of the parameter. -/
theorem identity (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ) :
    (∑ v, ∑ e ∈ G.edgeFinset, edgeProduct (weight G a v) e) =
      (Fintype.card V : ℝ) * G.edgeFinset.card - a * score G
        + 3 * a^2 * (G.cliqueFinset 3).card := by
  rw [sum_comm, sum_congr rfl (one_edge G a), sum_add_distrib,sum_sub_distrib,
      ← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_sum,← score_eq,flags_eq]
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.cast_mul,Nat.cast_ofNat]
  ring

end
end TuzaSplit.NeighbourScore

namespace TuzaSplit.RootThree
open Finset SimpleGraph SplitResidual ResidualCount NeighbourScore
open scoped Sym2
noncomputable section

variable {K : Type*} [DecidableEq K] [Fintype K]

/-- A one-parameter upper bound on the minimum number of internal edges. -/
theorem cut_family (G : SimpleGraph K) [DecidableRel G.Adj] (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 2) :
    ∃ c : K → Bool,
      2*(Fintype.card K:ℝ)*(internal G.edgeFinset c).card + a*score G ≤
      2*(Fintype.card K:ℝ)*G.edgeFinset.card + 3*a^2*(G.cliqueFinset 3).card := by
  classical
  have he : G.edgeFinset ⊆ cliqueEdges := fun e h =>
    mem_filter.mpr ⟨mem_univ _,G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp h)⟩
  obtain ⟨c,_,low⟩ := exists_min_image univ (fun c => (internal G.edgeFinset c).card)
    ⟨fun _ => false,mem_univ _⟩
  have each (v : K) : 2*((internal G.edgeFinset c).card:ℝ) ≤ G.edgeFinset.card +
      ∑ e ∈ G.edgeFinset, edgeProduct (weight G a v) e := by
    have hw (u : K) : |weight G a v u| ≤ 1 := by
      unfold weight
      split
      · rw [abs_le]; constructor <;> linarith
      · norm_num
    obtain ⟨d,hd⟩ := BiasedCut.biased_cut G.edgeFinset he (weight G a v) hw
    have hh : ((internal G.edgeFinset c).card:ℝ) ≤ (internal G.edgeFinset d).card :=
      Nat.cast_le.mpr (low d (mem_univ _))
    exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans hd
  have H := sum_le_sum (s:=univ) fun v _ => each v
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,
    NeighbourScore.identity] at H
  exact ⟨c,by linarith only [H]⟩

theorem cut_bound (G : SimpleGraph K) [DecidableRel G.Adj] :
    ∃ c : K → Bool, (Fintype.card K:ℝ)*(internal G.edgeFinset c).card + score G / Real.sqrt 3 ≤
      (Fintype.card K:ℝ)*G.edgeFinset.card + 2*(G.cliqueFinset 3).card := by
  have s : 1 ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have eq : 3*(2/Real.sqrt 3)^2 = 4 := by
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  obtain ⟨c,h⟩ := cut_family G (2/Real.sqrt 3) (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by linarith))
  rw [eq] at h
  rw [div_mul_eq_mul_div,mul_div_assoc] at h
  exact ⟨c,by linarith only [h]⟩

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
  classical
  by_cases hn : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    refine ⟨fun _ => false, ∅, empty_subset _, by simp, ?_⟩
    have he : G.edgeFinset = ∅ := by
      ext e
      induction e using Sym2.inductionOn with
      | _ v _ => exact isEmptyElim v
    simp [he]
  obtain ⟨P,hP,hdis,hcnt⟩ := cyclic G hn
  obtain ⟨c,hcut⟩ := cut_bound G
  refine ⟨c,P,hP,hdis,?_⟩
  have hs : 3 * Fintype.card V ^ 2 * G.edgeFinset.card ^ 2 ≤ (score G)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.pos_of_ne_zero hn) (n := 2))
    have h := Nat.pow_le_pow_left (cauchy G) 2
    nlinarith only [h, Nat.mul_le_mul_right (G.edgeFinset.card^2) hd]
  have s : (Fintype.card V:ℝ)*G.edgeFinset.card ≤ score G / Real.sqrt 3 := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    have ha : 3*(Fintype.card V:ℝ)^2*(G.edgeFinset.card:ℝ)^2 ≤ (score G:ℝ)^2 := by
      exact_mod_cast hs
    linarith only [ha]
  have t : ((G.cliqueFinset 3).card:ℝ) ≤ (Fintype.card V:ℝ)*P.card := by
    exact_mod_cast hcnt
  have b : ((internal G.edgeFinset c).card:ℝ) ≤ 2*P.card := by
    apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card V:ℝ) by positivity)
    linarith only [t,s,hcut]
  change (internal G.edgeFinset c).card ≤ 2*P.card
  exact_mod_cast b

end
end TuzaSplit.RootThree
