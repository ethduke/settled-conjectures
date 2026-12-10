import Mathlib

/-!
Odd integers that are infinitely realizable by the Mostar index

Source: A. Alizadeh, N. Basic, I. Damnjanovic, T. Doslic, T. Pisanski, D. Stevanovic, K. Xu,
Solving the Mostar index inverse problem, J. Math. Chem. 62 (2024) 1079-1093, arXiv 2312.13083.

Setting (Section 2 of the arXiv LaTeX, verbatim):
  All graphs considered in this paper are finite, simple and, unless stated
  otherwise, also connected.
  $$Mo(G)=\sum\limits_{uv\in E(G)}|n_u-n_v|,$$
  where $n_u$ is the number of vertices in $G$ closer to $u$ than to $v$
  and $n_v$ is defined analogously.

Definition (Section 5, Infinite realizability, verbatim):
  A nonnegative integer $p$ is {\em infinitely realizable} by a graph-theoretical
  invariant $I$ if there are infinitely many graphs $G$ such that $I(G) = p$.

Problem 1 (Section 5, verbatim):
  {\bf Problem 1} Are there any odd integers greater than one infinitely
  realizable by the Mostar index? Are all of them infinitely realizable?
  If not all, which ones are?

This file answers all three questions: every odd integer p > 1 is infinitely realizable
(`main_all`); the first example is p = 9 (`main`). Together with the paper's own results that
every even nonnegative integer is infinitely realizable (Proposition 9, Section 5 of arXiv v1)
and that 1 is not a Mostar index (Proposition 7), which are not formalized here, every
nonnegative integer except 1 is infinitely realizable.

Prior work. The paper itself uses layered graphs: a three-layer graph on 3p vertices with
Mo = p for each odd p (one graph per p), and cyclic level graphs with clique levels for the
even case. Alex and Das (Symmetry 17 (2025) 291) list the odd case as open. The families
here are cyclic level graphs with a few defects (a swap of two level sizes, extra size
defects, or independent levels), found by computer search and then proved for every size.

Formal setting. A graph is a `SimpleGraph` on a `Fintype` with decidable adjacency;
`G.dist` is the shortest-path distance of Mathlib. For vertices u, v the number
n(u, v) = `closer G u v` counts the vertices w with `G.dist u w < G.dist v w`, and
`mostar G` is the sum over `G.edgeFinset` of |n(u, v) - n(v, u)|.
Infinitely many graphs are given as connected graphs on `Fin n` for infinitely many
orders n; graphs of different orders are not isomorphic, and `mostar` is invariant
under graph isomorphism (`mostar_iso`).

Cyclic level graphs: L cyclically ordered levels 0, ..., L-1; level i has s_i vertices
and is a clique or an independent set; two distinct vertices are adjacent iff they lie in
the same clique level or in cyclically consecutive levels.
The family F9(k), k >= 1: L = 4k+2 levels, all cliques; level i has 1 vertex for even i
and 2 vertices for odd i, except that level 2k has 2 vertices and level 2k+1 has 1 vertex.
It has 6k+3 vertices.

Results:
* `levelGraph_dist`: in a cyclic level graph with nonempty levels, the distance of two
  distinct vertices is 1 inside a clique level, 2 inside an independent level, and the
  cyclic level distance otherwise.
* `levelGraph_mostar`: for L >= 3 levels, Mo = sum over i of s_i s_(i+1) |W_i + e_(i+1) - e_i|,
  where W_i = `levelDiff` is the signed count of the vertices closer to level i than to
  level i+1 and e_i = `levelExc` is s_i - 1 for an independent level, 0 for a clique;
  `levelDiff_window` gives W_i as a difference of two windows of L/2 - 1 levels.
* `card_F9`, `F9_connected`, `F9_levelDiff`, `F9_mostar` (Mo(F9 k) = 9 for every k >= 1),
  `F9_degree_le` (maximum degree at most 4).
* `main`: there is an odd p > 1 (namely 9) such that for infinitely many n there is a
  connected simple graph on n vertices with Mostar index p.
* `F9holes_mostar_3`, `F9holes_mostar_9` (F9(k) with independent odd levels: Mo = 4j+3 and
  4j+9), `Q3_mostar` (Mo = 3, n = 10k+9), `Q5_mostar` (Mo = 5, n = 8t+6), and `main_all`:
  every odd p > 1 is infinitely realizable.
-/

open Finset

namespace MostarOdd

-- BEGIN GROUP M

section MostarDef

variable {V : Type*} [Fintype V]

/-- n_G(u, v): the number of vertices w with d(u, w) < d(v, w), that is, the vertices
strictly closer to u than to v (`SimpleGraph.dist` is the shortest-path distance). -/
noncomputable def closer (G : SimpleGraph V) (u v : V) : ℕ :=
  (univ.filter (fun w => G.dist u w < G.dist v w)).card

/-- |n_G(u, v) - n_G(v, u)|, the contribution of an edge uv to the Mostar index. -/
noncomputable def contrib (G : SimpleGraph V) (u v : V) : ℕ :=
  ((closer G u v : ℤ) - (closer G v u : ℤ)).natAbs

theorem contrib_comm (G : SimpleGraph V) (u v : V) : contrib G u v = contrib G v u := by
  unfold contrib
  rw [← Int.natAbs_neg, neg_sub]

/-- The Mostar index Mo(G): the sum over all edges uv of G of |n_u - n_v|, where n_u is
the number of vertices closer to u than to v. The edge term is symmetric in u and v, so it
is a function on `Sym2 V`. -/
noncomputable def mostar (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨contrib G, contrib_comm G⟩ e

variable [DecidableEq V]

/-- Twice the Mostar index is the sum over ordered adjacent pairs. -/
theorem two_mul_mostar (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * mostar G = ∑ u, ∑ v, if G.Adj u v then contrib G u v else 0 := by
  have hmap : (univ : Finset G.Dart).map ⟨SimpleGraph.Dart.toProd,
      SimpleGraph.Dart.toProd_injective⟩ = univ.filter (fun p : V × V => G.Adj p.1 p.2) := by
    ext p
    simp only [mem_map, mem_univ, true_and, mem_filter, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨d, rfl⟩; exact d.adj
    · intro h; exact ⟨⟨p, h⟩, rfl⟩
  have h1 : (∑ u, ∑ v, if G.Adj u v then contrib G u v else 0) =
      ∑ d : G.Dart, contrib G d.fst d.snd := by
    rw [← Fintype.sum_prod_type' (f := fun u v => if G.Adj u v then contrib G u v else 0)]
    rw [← Finset.sum_filter, ← hmap, Finset.sum_map]
    rfl
  have h2 : ∑ d : G.Dart, contrib G d.fst d.snd =
      ∑ e ∈ G.edgeFinset, 2 * Sym2.lift ⟨contrib G, contrib_comm G⟩ e := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := G.edgeFinset)
      (g := SimpleGraph.Dart.edge) (fun d _ => by simp)]
    refine Finset.sum_congr rfl (fun e he => ?_)
    have : ∀ d ∈ univ.filter (fun d : G.Dart => d.edge = e),
        contrib G d.fst d.snd = Sym2.lift ⟨contrib G, contrib_comm G⟩ e := by
      intro d hd
      rw [← (Finset.mem_filter.mp hd).2]
      rfl
    rw [Finset.sum_congr rfl this, Finset.sum_const,
      G.dart_edge_fiber_card e (by simpa using he), smul_eq_mul]
  rw [h1, h2, mostar, Finset.mul_sum]

end MostarDef

/-- Graph isomorphisms preserve distances. -/
theorem dist_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (u v : V) : H.dist (φ u) (φ v) = G.dist u v := by
  by_cases hr : G.Reachable u v
  · have hr' : H.Reachable (φ u) (φ v) := SimpleGraph.Iso.reachable_iff.mpr hr
    apply le_antisymm
    · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      have := SimpleGraph.dist_le (p.map φ.toHom)
      rw [SimpleGraph.Walk.length_map] at this
      exact hp ▸ this
    · obtain ⟨q, hq⟩ := hr'.exists_walk_length_eq_dist
      have := SimpleGraph.dist_le (q.map φ.symm.toHom)
      rw [SimpleGraph.Walk.length_map] at this
      simpa [hq] using this
  · have hr' : ¬ H.Reachable (φ u) (φ v) := fun h => hr (SimpleGraph.Iso.reachable_iff.mp h)
    rw [SimpleGraph.dist_eq_zero_of_not_reachable hr,
      SimpleGraph.dist_eq_zero_of_not_reachable hr']

theorem closer_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (u v : V) :
    closer H (φ u) (φ v) = closer G u v := by
  unfold closer
  rw [Finset.card_filter, Finset.card_filter]
  refine (Fintype.sum_equiv φ.toEquiv _ _ (fun w => ?_)).symm
  simp only [RelIso.coe_fn_toEquiv, dist_iso]

/-- The Mostar index is invariant under graph isomorphism. -/
theorem mostar_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) : mostar H = mostar G := by
  have h1 := two_mul_mostar H
  have h2 := two_mul_mostar G
  have h3 : (∑ a, ∑ b, if H.Adj a b then contrib H a b else 0) =
      ∑ u, ∑ v, if G.Adj u v then contrib G u v else 0 := by
    refine (Fintype.sum_equiv φ.toEquiv _ _ (fun u => ?_)).symm
    refine Fintype.sum_equiv φ.toEquiv _ _ (fun v => ?_)
    simp only [RelIso.coe_fn_toEquiv, SimpleGraph.Iso.map_adj_iff, contrib, closer_iso]
  omega

-- END GROUP M

-- BEGIN GROUP A

/-- Forward offset from level i to level j among L cyclically ordered levels 0, ..., L-1
(for i, j < L): the number of steps i -> i+1 -> ... (mod L) needed to reach j. -/
def fwd (L i j : ℕ) : ℕ := if i ≤ j then j - i else j + L - i

/-- Cyclic distance between the levels i and j (for i, j < L). -/
def cdist (L i j : ℕ) : ℕ := min (fwd L i j) (fwd L j i)

theorem add_mod_eq_ite {L a b : ℕ} (ha : a < L) (hb : b ≤ L) :
    (a + b) % L = if a + b < L then a + b else a + b - L := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem cdist_comm (L i j : ℕ) : cdist L i j = cdist L j i := by
  unfold cdist; exact min_comm _ _

theorem cdist_eq_zero_iff {L i j : ℕ} (hi : i < L) (hj : j < L) : cdist L i j = 0 ↔ i = j := by
  unfold cdist fwd; split_ifs <;> omega

theorem cdist_le_one {L a b : ℕ} (ha : a < L) (hb : b < L)
    (h : (a + 1) % L = b ∨ (b + 1) % L = a) : cdist L a b ≤ 1 := by
  rw [add_mod_eq_ite ha (by omega), add_mod_eq_ite hb (by omega)] at h
  unfold cdist fwd; split_ifs at * <;> omega

theorem cdist_lip {L a b c : ℕ} (ha : a < L) (hb : b < L) (hc : c < L)
    (h : (b + 1) % L = c ∨ (c + 1) % L = b) : cdist L a c ≤ cdist L a b + 1 := by
  rw [add_mod_eq_ite hb (by omega), add_mod_eq_ite hc (by omega)] at h
  unfold cdist fwd; split_ifs at * <;> omega

theorem cdist_parent {L a c : ℕ} (ha : a < L) (hc : c < L) (h : 2 ≤ cdist L a c) :
    ∃ b, b < L ∧ cdist L a b + 1 = cdist L a c ∧ ((b + 1) % L = c ∨ (c + 1) % L = b) := by
  by_cases hd : fwd L a c ≤ fwd L c a
  · refine ⟨if c = 0 then L - 1 else c - 1, by split_ifs <;> omega, ?_, Or.inl ?_⟩
    · unfold cdist fwd at *; split_ifs at * <;> omega
    · rw [add_mod_eq_ite (by split_ifs <;> omega) (by omega)]; split_ifs <;> omega
  · refine ⟨if c + 1 = L then 0 else c + 1, by split_ifs <;> omega, ?_, Or.inr ?_⟩
    · unfold cdist fwd at *; split_ifs at * <;> omega
    · rw [add_mod_eq_ite hc (by omega)]; split_ifs <;> omega

theorem cons_of_cdist_le_one {L a b : ℕ} (ha : a < L) (hb : b < L) (h : cdist L a b ≤ 1) :
    a = b ∨ (a + 1) % L = b ∨ (b + 1) % L = a := by
  rw [add_mod_eq_ite ha (by omega), add_mod_eq_ite hb (by omega)]
  unfold cdist fwd at h; split_ifs at h ⊢ <;> omega

theorem succ_mod_ne {L a : ℕ} (hL : 2 ≤ L) (ha : a < L) : (a + 1) % L ≠ a := by
  rw [add_mod_eq_ite ha (by omega)]; split_ifs <;> omega

theorem cdist_succ {L a : ℕ} (hL : 2 ≤ L) (ha : a < L) : cdist L a ((a + 1) % L) = 1 := by
  rw [add_mod_eq_ite ha (by omega)]
  unfold cdist fwd; split_ifs <;> omega

theorem fwd_lt {L i j : ℕ} (hi : i < L) (hj : j < L) : fwd L i j < L := by
  unfold fwd; split_ifs <;> omega

theorem fwd_eq_zero_iff {L i j : ℕ} (hi : i < L) (_hj : j < L) : fwd L i j = 0 ↔ i = j := by
  unfold fwd; split_ifs <;> omega

theorem fwd_swap {L i j : ℕ} (hi : i < L) (hj : j < L) :
    fwd L j i = if fwd L i j = 0 then 0 else L - fwd L i j := by
  unfold fwd; split_ifs <;> omega

theorem fwd_succ_left {L i j : ℕ} (hL : 2 ≤ L) (hi : i < L) (hj : j < L) :
    fwd L ((i + 1) % L) j = if fwd L i j = 0 then L - 1 else fwd L i j - 1 := by
  rw [add_mod_eq_ite hi (by omega)]; unfold fwd; split_ifs <;> omega

theorem fwd_succ_right {L i j : ℕ} (hL : 2 ≤ L) (hi : i < L) (hj : j < L) :
    fwd L j ((i + 1) % L) =
      if fwd L i j = 0 then 1 else if fwd L i j = 1 then 0 else L + 1 - fwd L i j := by
  rw [add_mod_eq_ite hi (by omega)]; unfold fwd; split_ifs <;> omega

theorem succ_eq_iff {L i j : ℕ} (hL : 2 ≤ L) (hi : i < L) (hj : j < L) :
    j = (i + 1) % L ↔ fwd L i j = 1 := by
  rw [add_mod_eq_ite hi (by omega)]; unfold fwd; split_ifs <;> omega

-- END GROUP A

-- BEGIN GROUP D

/-- The cyclic level graph with levels `Fin L`, where level i has `s i` vertices and is a clique
if `c i = true` and an independent set if `c i = false`: two distinct vertices are adjacent iff
they lie in the same clique level or their levels are cyclically consecutive. -/
def levelGraph (L : ℕ) (s : Fin L → ℕ) (c : Fin L → Bool) :
    SimpleGraph (Σ i : Fin L, Fin (s i)) where
  Adj x y := x ≠ y ∧ ((x.1 = y.1 ∧ c x.1 = true) ∨ (x.1.val + 1) % L = y.1.val ∨
    (y.1.val + 1) % L = x.1.val)
  symm := ⟨fun x y h => ⟨Ne.symm h.1, by
    rcases h.2 with h2 | h2 | h2
    exacts [Or.inl ⟨h2.1.symm, h2.1 ▸ h2.2⟩, Or.inr (Or.inr h2), Or.inr (Or.inl h2)]⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

instance levelGraph_decAdj (L : ℕ) (s : Fin L → ℕ) (c : Fin L → Bool) :
    DecidableRel (levelGraph L s c).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ ((x.1 = y.1 ∧ c x.1 = true) ∨
    (x.1.val + 1) % L = y.1.val ∨ (y.1.val + 1) % L = x.1.val)))

/-- Distance certificate: a function D with D u = 0 that grows by at most 1 along edges and
such that every other vertex has a neighbour with D one smaller is the distance from u. -/
theorem dist_eq_of_certificate {V : Type*} (G : SimpleGraph V) (u : V) (D : V → ℕ)
    (h0 : D u = 0) (hlip : ∀ v w, G.Adj v w → D w ≤ D v + 1)
    (hpar : ∀ w, w ≠ u → ∃ v, G.Adj v w ∧ D v + 1 = D w) (w : V) :
    G.Reachable u w ∧ G.dist u w = D w := by
  have hlow : ∀ (a b : V) (p : G.Walk a b), D b ≤ D a + p.length := by
    intro a b p
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [SimpleGraph.Walk.length_cons]
      have := hlip _ _ h
      omega
  have hex : ∀ n, ∀ w, D w = n → ∃ p : G.Walk u w, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro w hw
      by_cases h : w = u
      · subst h; exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · obtain ⟨v, -, hv⟩ := hpar w h
        omega
    | succ n ih =>
      intro w hw
      have hne : w ≠ u := by rintro rfl; omega
      obtain ⟨v, hvw, hv⟩ := hpar w hne
      obtain ⟨p, hp⟩ := ih v (by omega)
      exact ⟨p.concat hvw, by rw [SimpleGraph.Walk.length_concat, hp]⟩
  obtain ⟨p, hp⟩ := hex (D w) w rfl
  refine ⟨⟨p⟩, le_antisymm (hp ▸ SimpleGraph.dist_le p) ?_⟩
  obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (⟨p⟩ : G.Reachable u w)
  have := hlow u w q
  omega

/-- Distances in a cyclic level graph with at least 2 levels, all nonempty: 1 inside a clique
level, 2 inside an independent level, and the cyclic level distance between levels. -/
theorem levelGraph_dist {L : ℕ} {s : Fin L → ℕ} {c : Fin L → Bool} (hL : 2 ≤ L)
    (hs : ∀ i, 0 < s i) (x y : Σ i : Fin L, Fin (s i)) :
    (levelGraph L s c).dist x y =
      if x = y then 0 else if x.1 = y.1 then (if c x.1 then 1 else 2)
      else cdist L x.1.val y.1.val := by
  have hx := x.1.isLt
  refine (dist_eq_of_certificate (levelGraph L s c) x
    (fun w => if x = w then 0 else if x.1 = w.1 then (if c x.1 then 1 else 2)
      else cdist L x.1.val w.1.val)
    (by simp) ?_ ?_ y).2
  · intro v w hvw
    obtain ⟨hvw0, hlev⟩ := hvw
    have hv := v.1.isLt
    have hw := w.1.isLt
    show (if x = w then 0 else if x.1 = w.1 then (if c x.1 then 1 else 2)
        else cdist L x.1.val w.1.val) ≤
      (if x = v then 0 else if x.1 = v.1 then (if c x.1 then 1 else 2)
        else cdist L x.1.val v.1.val) + 1
    by_cases hxw : x = w
    · rw [if_pos hxw]; omega
    rw [if_neg hxw]
    by_cases hxv : x = v
    · subst hxv
      rw [if_pos rfl]
      by_cases hxw1 : x.1 = w.1
      · rw [if_pos hxw1]
        rcases hlev with h | h | h
        · rw [if_pos h.2]
        · exact absurd (hxw1 ▸ h) (succ_mod_ne hL hx)
        · exact absurd (hxw1 ▸ h) (succ_mod_ne hL hx)
      · rw [if_neg hxw1]
        rcases hlev with h | h | h
        · exact absurd h.1 hxw1
        · have := cdist_le_one hx hw (Or.inl h); omega
        · have := cdist_le_one hx hw (Or.inr h); omega
    rw [if_neg hxv]
    have hDv : 1 ≤ (if x.1 = v.1 then (if c x.1 then 1 else 2) else cdist L x.1.val v.1.val) := by
      split_ifs with h1 h2
      · omega
      · omega
      · have := (cdist_eq_zero_iff hx hv).not.mpr (fun h => h1 (Fin.ext h)); omega
    by_cases hxw1 : x.1 = w.1
    · rw [if_pos hxw1]
      have : (if c x.1 then 1 else 2) ≤ 2 := by split_ifs <;> omega
      omega
    rw [if_neg hxw1]
    have hxw1' : x.1.val ≠ w.1.val := fun h => hxw1 (Fin.ext h)
    by_cases hxv1 : x.1 = v.1
    · rw [if_pos hxv1]
      have hxv1' : x.1.val = v.1.val := congrArg Fin.val hxv1
      have hc : cdist L x.1.val w.1.val ≤ 1 := by
        rw [hxv1']
        rcases hlev with h | h | h
        · exact absurd (hxv1.trans h.1) hxw1
        · exact cdist_le_one hv hw (Or.inl h)
        · exact cdist_le_one hv hw (Or.inr h)
      split_ifs <;> omega
    rw [if_neg hxv1]
    rcases hlev with h | h | h
    · rw [← h.1]; omega
    · have := cdist_lip hx hv hw (Or.inl h); omega
    · have := cdist_lip hx hv hw (Or.inr h); omega
  · intro w hwx
    have hw := w.1.isLt
    have hxw : x ≠ w := Ne.symm hwx
    by_cases hlev : x.1 = w.1
    · by_cases hc : c x.1 = true
      · refine ⟨x, ⟨hxw, Or.inl ⟨hlev, hc⟩⟩, ?_⟩
        show (if x = x then 0 else if x.1 = x.1 then (if c x.1 then 1 else 2)
            else cdist L x.1.val x.1.val) + 1 =
          (if x = w then 0 else if x.1 = w.1 then (if c x.1 then 1 else 2)
            else cdist L x.1.val w.1.val)
        rw [if_pos rfl, if_neg hxw, if_pos hlev, if_pos hc]
      · have hb := Nat.mod_lt (x.1.val + 1) (show 0 < L by omega)
        have hne := succ_mod_ne hL hx
        refine ⟨⟨⟨(x.1.val + 1) % L, hb⟩, ⟨0, hs _⟩⟩, ⟨?_, Or.inr (Or.inr ?_)⟩, ?_⟩
        · intro h
          have := congrArg (fun z => z.1.val) h
          simp only at this
          rw [← hlev] at this
          exact hne this
        · show (w.1.val + 1) % L = (x.1.val + 1) % L
          rw [hlev]
        · show (if x = ⟨⟨(x.1.val + 1) % L, hb⟩, ⟨0, hs _⟩⟩ then 0
              else if x.1 = ⟨(x.1.val + 1) % L, hb⟩ then (if c x.1 then 1 else 2)
              else cdist L x.1.val ((x.1.val + 1) % L)) + 1 =
            (if x = w then 0 else if x.1 = w.1 then (if c x.1 then 1 else 2)
              else cdist L x.1.val w.1.val)
          have e1 : x ≠ ⟨⟨(x.1.val + 1) % L, hb⟩, ⟨0, hs _⟩⟩ :=
            fun h => hne (congrArg (fun z => z.1.val) h).symm
          have e2 : x.1 ≠ ⟨(x.1.val + 1) % L, hb⟩ := fun h => hne (congrArg Fin.val h).symm
          rw [if_neg e1, if_neg e2, if_neg hxw, if_pos hlev, if_neg hc, cdist_succ hL hx]
    by_cases h1 : cdist L x.1.val w.1.val ≤ 1
    · have hlev' : x.1.val ≠ w.1.val := fun h => hlev (Fin.ext h)
      refine ⟨x, ⟨hxw, ?_⟩, ?_⟩
      · rcases cons_of_cdist_le_one hx hw h1 with h | h | h
        · exact absurd h hlev'
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · show (if x = x then 0 else if x.1 = x.1 then (if c x.1 then 1 else 2)
            else cdist L x.1.val x.1.val) + 1 =
          (if x = w then 0 else if x.1 = w.1 then (if c x.1 then 1 else 2)
            else cdist L x.1.val w.1.val)
        rw [if_pos rfl, if_neg hxw, if_neg hlev]
        have := (cdist_eq_zero_iff hx hw).not.mpr hlev'
        omega
    · obtain ⟨b, hb, hbd, hbc⟩ := cdist_parent hx hw (by omega)
      have hbx : x.1.val ≠ b := by
        intro h; subst h
        have := (cdist_eq_zero_iff hx hx).mpr rfl
        omega
      have hbw : b ≠ w.1.val := by
        intro h; subst h; omega
      refine ⟨⟨⟨b, hb⟩, ⟨0, hs _⟩⟩, ⟨fun h => hbw (congrArg (fun z => z.1.val) h), Or.inr hbc⟩, ?_⟩
      show (if x = ⟨⟨b, hb⟩, ⟨0, hs _⟩⟩ then 0 else if x.1 = ⟨b, hb⟩ then
          (if c x.1 then 1 else 2) else cdist L x.1.val b) + 1 =
          (if x = w then 0 else if x.1 = w.1 then (if c x.1 then 1 else 2)
            else cdist L x.1.val w.1.val)
      have e1 : x ≠ ⟨⟨b, hb⟩, ⟨0, hs _⟩⟩ := fun h => hbx (congrArg (fun z => z.1.val) h)
      have e2 : x.1 ≠ ⟨b, hb⟩ := fun h => hbx (congrArg Fin.val h)
      rw [if_neg e1, if_neg e2, if_neg hxw, if_neg hlev, hbd]

theorem levelGraph_connected {L : ℕ} {s : Fin L → ℕ} {c : Fin L → Bool} (hL : 2 ≤ L)
    (hs : ∀ i, 0 < s i) : (levelGraph L s c).Connected := by
  have : Nonempty (Σ i : Fin L, Fin (s i)) := ⟨⟨⟨0, by omega⟩, ⟨0, hs _⟩⟩⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨fun x y => ?_, this⟩
  by_cases hxy : x = y
  · subst hxy; rfl
  apply SimpleGraph.Reachable.of_dist_ne_zero
  rw [levelGraph_dist hL hs, if_neg hxy]
  by_cases h1 : x.1 = y.1
  · rw [if_pos h1]; split_ifs <;> omega
  · rw [if_neg h1]
    exact (cdist_eq_zero_iff x.1.isLt y.1.isLt).not.mpr (fun h => h1 (Fin.ext h))

-- END GROUP D

-- BEGIN GROUP C

/-- For x in level i and y in level i': +1 if level j is strictly closer to level i than to
level i', -1 if strictly closer to level i', 0 on ties and for j = i, j = i'. -/
def sideSign (L i i' j : ℕ) : ℤ :=
  if j = i ∨ j = i' then 0 else if cdist L i j < cdist L i' j then 1
  else if cdist L i' j < cdist L i j then -1 else 0

/-- The window difference W_i: the signed count of the vertices outside the levels i, i+1
(mod L) that are closer to level i (+) or to level i+1 (-). -/
def levelDiff (L : ℕ) (s : Fin L → ℕ) (i : ℕ) : ℤ :=
  ∑ j : Fin L, sideSign L i ((i + 1) % L) j.val * (s j : ℤ)

/-- e_i: s_i - 1 for an independent level i, 0 for a clique level. -/
def levelExc {L : ℕ} (s : Fin L → ℕ) (c : Fin L → Bool) (i : Fin L) : ℤ :=
  if c i then 0 else (s i : ℤ) - 1

/-- The next level i+1 (mod L). -/
def levelSucc {L : ℕ} (i : Fin L) : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ i.pos⟩

/-- Two vertices of the same level are twins: n(x, y) = n(y, x). -/
theorem levelGraph_closer_twin {L : ℕ} {s : Fin L → ℕ} {c : Fin L → Bool} (hL : 2 ≤ L)
    (hs : ∀ i, 0 < s i) (x y : Σ i : Fin L, Fin (s i)) (h : x.1 = y.1) :
    closer (levelGraph L s c) x y = closer (levelGraph L s c) y x := by
  by_cases hxy : x = y
  · rw [hxy]
  have key : ∀ a b : Σ i : Fin L, Fin (s i), a ≠ b → a.1 = b.1 →
      closer (levelGraph L s c) a b = 1 := by
    intro a b hab hab1
    unfold closer
    rw [Finset.card_eq_one]
    refine ⟨a, ?_⟩
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    rw [levelGraph_dist hL hs, levelGraph_dist hL hs, ← hab1]
    constructor
    · intro hw
      by_contra hwa
      have hwa' : a ≠ w := fun e => hwa e.symm
      rw [if_neg hwa'] at hw
      by_cases hbw : b = w
      · rw [if_pos hbw] at hw; omega
      · rw [if_neg hbw] at hw; omega
    · rintro rfl
      rw [if_pos (rfl : w = w), if_neg (Ne.symm hab), if_pos (rfl : w.1 = w.1)]
      split_ifs <;> omega
  rw [key x y hxy h, key y x (Ne.symm hxy) h.symm]

/-- n(x, y) for vertices x, y in two cyclically consecutive levels. -/
theorem levelGraph_closer {L : ℕ} {s : Fin L → ℕ} {c : Fin L → Bool} (hL : 2 ≤ L)
    (hs : ∀ i, 0 < s i) (x y : Σ i : Fin L, Fin (s i)) (hne : x.1 ≠ y.1)
    (h1 : cdist L x.1.val y.1.val = 1) :
    closer (levelGraph L s c) x y = 1 + (if c y.1 then 0 else s y.1 - 1) +
      ∑ j : Fin L, if j = x.1 ∨ j = y.1 then 0
        else if cdist L x.1.val j.val < cdist L y.1.val j.val then s j else 0 := by
  obtain ⟨i, a0⟩ := x
  obtain ⟨i', b0⟩ := y
  simp only at hne h1 ⊢
  unfold closer
  rw [Finset.card_filter, Fintype.sum_sigma]
  have hlev : ∀ j : Fin L, (∑ a : Fin (s j),
      if (levelGraph L s c).dist ⟨i, a0⟩ ⟨j, a⟩ < (levelGraph L s c).dist ⟨i', b0⟩ ⟨j, a⟩
      then 1 else 0) =
      (if j = i then 1 else 0) + (if j = i' then (if c i' then 0 else s i' - 1) else 0) +
      (if j = i ∨ j = i' then 0
        else if cdist L i.val j.val < cdist L i'.val j.val then s j else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji
      have hji' : j ≠ i' := hne
      have e2 : i' ≠ j := fun h => hji' h.symm
      have e3 : cdist L i'.val j.val = 1 := by rw [cdist_comm]; exact h1
      have hpt : ∀ a : Fin (s j), (if (levelGraph L s c).dist ⟨j, a0⟩ ⟨j, a⟩ <
          (levelGraph L s c).dist ⟨i', b0⟩ ⟨j, a⟩ then 1 else 0) = if a0 = a then 1 else 0 := by
        intro a
        have e1 : (⟨i', b0⟩ : Σ i : Fin L, Fin (s i)) ≠ ⟨j, a⟩ :=
          fun h => hji' (congrArg Sigma.fst h).symm
        rw [levelGraph_dist hL hs, levelGraph_dist hL hs]
        simp only [e1, e2, e3, if_false, if_true]
        by_cases ha : a0 = a
        · subst ha; simp
        · have e4 : (⟨j, a0⟩ : Σ i : Fin L, Fin (s i)) ≠ ⟨j, a⟩ := by
            intro h; exact ha (eq_of_heq (Sigma.mk.inj h).2)
          simp only [e4, ha, if_false]
          split_ifs <;> omega
      rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_ite_eq]
      simp [hji']
    by_cases hji' : j = i'
    · subst hji'
      have hij : i ≠ j := fun h => hji h.symm
      have hpt : ∀ a : Fin (s j), (if (levelGraph L s c).dist ⟨i, a0⟩ ⟨j, a⟩ <
          (levelGraph L s c).dist ⟨j, b0⟩ ⟨j, a⟩ then 1 else 0) =
          if c j = false ∧ ¬ b0 = a then 1 else 0 := by
        intro a
        have e1 : (⟨i, a0⟩ : Σ i : Fin L, Fin (s i)) ≠ ⟨j, a⟩ :=
          fun h => hij (congrArg Sigma.fst h)
        rw [levelGraph_dist hL hs, levelGraph_dist hL hs]
        simp only [e1, hij, h1, if_false, if_true]
        by_cases hb : b0 = a
        · subst hb; simp
        · have e4 : (⟨j, b0⟩ : Σ i : Fin L, Fin (s i)) ≠ ⟨j, a⟩ := by
            intro h; exact hb (eq_of_heq (Sigma.mk.inj h).2)
          simp only [e4, if_false]
          cases c j <;> simp [hb]
      rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_boole]
      simp only [hji, if_false, if_true, or_true, zero_add, add_zero]
      cases hcj : c j
      · simp only [true_and, Bool.false_eq_true, if_false]
        rw [Finset.filter_ne, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
          Fintype.card_fin]
        simp
      · simp
    have hij : i ≠ j := fun h => hji h.symm
    have hi'j : i' ≠ j := fun h => hji' h.symm
    have hpt : ∀ a : Fin (s j), (if (levelGraph L s c).dist ⟨i, a0⟩ ⟨j, a⟩ <
        (levelGraph L s c).dist ⟨i', b0⟩ ⟨j, a⟩ then 1 else 0) =
        if cdist L i.val j.val < cdist L i'.val j.val then 1 else 0 := by
      intro a
      have e1 : (⟨i, a0⟩ : Σ i : Fin L, Fin (s i)) ≠ ⟨j, a⟩ :=
        fun h => hij (congrArg Sigma.fst h)
      have e2 : (⟨i', b0⟩ : Σ i : Fin L, Fin (s i)) ≠ ⟨j, a⟩ :=
        fun h => hi'j (congrArg Sigma.fst h)
      rw [levelGraph_dist hL hs, levelGraph_dist hL hs]
      simp only [e1, hij, e2, hi'j, if_false]
    rw [Finset.sum_congr rfl (fun a _ => hpt a)]
    simp only [hji, hji', or_self, if_false, zero_add]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun j _ => hlev j), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [mem_univ, if_true]

/-- n(x, y) - n(y, x) = W_i + e_(i+1) - e_i for x in level i and y in level i+1. -/
theorem levelGraph_closer_sub {L : ℕ} {s : Fin L → ℕ} {c : Fin L → Bool} (hL : 3 ≤ L)
    (hs : ∀ i, 0 < s i) (x y : Σ i : Fin L, Fin (s i)) (hxy : (x.1.val + 1) % L = y.1.val) :
    (closer (levelGraph L s c) x y : ℤ) - closer (levelGraph L s c) y x =
      levelDiff L s x.1.val + levelExc s c y.1 - levelExc s c x.1 := by
  have hx := x.1.isLt
  have hne : x.1 ≠ y.1 := fun h => succ_mod_ne (by omega) hx (hxy.trans (congrArg Fin.val h).symm)
  have h1 : cdist L x.1.val y.1.val = 1 := hxy ▸ cdist_succ (by omega) hx
  rw [levelGraph_closer (by omega) hs x y hne h1,
    levelGraph_closer (by omega) hs y x (Ne.symm hne) (by rw [cdist_comm]; exact h1)]
  have hsum : ((∑ j : Fin L, (if j = x.1 ∨ j = y.1 then 0
      else if cdist L x.1.val j.val < cdist L y.1.val j.val then s j else 0) : ℕ) : ℤ) -
      ((∑ j : Fin L, (if j = y.1 ∨ j = x.1 then 0
      else if cdist L y.1.val j.val < cdist L x.1.val j.val then s j else 0) : ℕ) : ℤ) =
      levelDiff L s x.1.val := by
    unfold levelDiff
    rw [hxy, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold sideSign
    have e1 : j = x.1 ↔ j.val = x.1.val := Fin.ext_iff
    have e2 : j = y.1 ↔ j.val = y.1.val := Fin.ext_iff
    simp only [e1, e2]
    split_ifs <;> push_cast <;> omega
  have hE : ∀ z : Fin L, (((if c z then 0 else s z - 1 : ℕ)) : ℤ) = levelExc s c z := by
    intro z
    have := hs z
    unfold levelExc
    split_ifs <;> push_cast <;> omega
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, ← hE y.1, ← hE x.1]
  linarith

/-- The Mostar index of a cyclic level graph with at least 3 nonempty levels:
Mo = sum over i of s_i s_(i+1) |W_i + e_(i+1) - e_i|. -/
theorem levelGraph_mostar {L : ℕ} {s : Fin L → ℕ} {c : Fin L → Bool} (hL : 3 ≤ L)
    (hs : ∀ i, 0 < s i) :
    mostar (levelGraph L s c) = ∑ i : Fin L, s i * s (levelSucc i) *
      (levelDiff L s i.val + levelExc s c (levelSucc i) - levelExc s c i).natAbs := by
  have h2 := two_mul_mostar (levelGraph L s c)
  let D : Fin L → ℕ := fun i =>
    (levelDiff L s i.val + levelExc s c (levelSucc i) - levelExc s c i).natAbs
  let ψ : (Σ i : Fin L, Fin (s i)) → (Σ i : Fin L, Fin (s i)) → ℕ :=
    fun x y => if (x.1.val + 1) % L = y.1.val then D x.1 else 0
  have hpt : ∀ x y, (if (levelGraph L s c).Adj x y then contrib (levelGraph L s c) x y else 0)
      = ψ x y + ψ y x := by
    intro x y
    have hx := x.1.isLt
    have hy := y.1.isLt
    have hno : ¬ ((x.1.val + 1) % L = y.1.val ∧ (y.1.val + 1) % L = x.1.val) := by
      rintro ⟨h1, h2⟩
      rw [add_mod_eq_ite hx (by omega)] at h1
      rw [add_mod_eq_ite hy (by omega)] at h2
      split_ifs at h1 h2 <;> omega
    by_cases h1 : (x.1.val + 1) % L = y.1.val
    · have hxy : x ≠ y := by rintro rfl; exact succ_mod_ne (by omega) hx h1
      have hadj : (levelGraph L s c).Adj x y := ⟨hxy, Or.inr (Or.inl h1)⟩
      have h2 : ¬ (y.1.val + 1) % L = x.1.val := fun h2 => hno ⟨h1, h2⟩
      have hsucc : levelSucc x.1 = y.1 := Fin.ext h1
      simp only [ψ, D, if_pos hadj, if_pos h1, if_neg h2, add_zero, contrib, hsucc]
      rw [levelGraph_closer_sub hL hs x y h1]
    · by_cases h2 : (y.1.val + 1) % L = x.1.val
      · have hxy : y ≠ x := by rintro rfl; exact succ_mod_ne (by omega) hy h2
        have hadj : (levelGraph L s c).Adj x y := ⟨Ne.symm hxy, Or.inr (Or.inr h2)⟩
        have hsucc : levelSucc y.1 = x.1 := Fin.ext h2
        simp only [ψ, D, if_pos hadj, if_pos h2, if_neg h1, zero_add, hsucc]
        rw [contrib_comm]
        unfold contrib
        rw [levelGraph_closer_sub hL hs y x h2]
      · simp only [ψ, if_neg h1, if_neg h2, add_zero]
        split_ifs with hadj
        · obtain ⟨_, hlev⟩ := hadj
          rcases hlev with hl | hl | hl
          · unfold contrib
            rw [levelGraph_closer_twin (by omega) hs x y hl.1]
            simp
          · exact absurd hl h1
          · exact absurd hl h2
        · rfl
  have hsym : ∑ x, ∑ y, ψ y x = ∑ x, ∑ y, ψ x y := Finset.sum_comm
  have hψ' : ∀ x y, ψ x y = if y.1 = levelSucc x.1 then D x.1 else 0 := by
    intro x y
    show (if (x.1.val + 1) % L = y.1.val then D x.1 else 0) = _
    by_cases h : y.1 = levelSucc x.1
    · rw [if_pos h, h]
      exact if_pos rfl
    · rw [if_neg h, if_neg (fun h' => h (Fin.ext h'.symm))]
  have inner : ∀ x : Σ i : Fin L, Fin (s i), ∑ y, ψ x y = s (levelSucc x.1) * D x.1 := by
    intro x
    simp only [hψ']
    rw [Fintype.sum_sigma, Finset.sum_eq_single (levelSucc x.1)]
    · simp only [if_true]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro b _ hb; simp [hb]
    · simp
  have hψ : ∑ x, ∑ y, ψ x y = ∑ i : Fin L, s i * s (levelSucc i) * D i := by
    simp only [inner]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [mul_assoc]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hpt x y))] at h2
  simp only [Finset.sum_add_distrib] at h2
  rw [hsym, hψ] at h2
  show mostar _ = ∑ i : Fin L, s i * s (levelSucc i) * D i
  omega

/-- The sign of level j for the levels i, i+1, by the forward offset f of j from i:
0 for f <= 1, -1 for 2f <= L, 0 for 2f = L+1, +1 for 2f >= L+2. -/
theorem sideSign_succ {L i j : ℕ} (hL : 2 ≤ L) (hi : i < L) (hj : j < L) :
    sideSign L i ((i + 1) % L) j = if fwd L i j ≤ 1 then 0 else if 2 * fwd L i j ≤ L then -1
      else if 2 * fwd L i j = L + 1 then 0 else 1 := by
  have hf := fwd_lt hi hj
  have e0 : j = i ↔ fwd L i j = 0 := by rw [fwd_eq_zero_iff hi hj]; exact eq_comm
  unfold sideSign cdist
  rw [fwd_swap hi hj, fwd_succ_left hL hi hj, fwd_succ_right hL hi hj]
  simp only [e0, succ_eq_iff hL hi hj]
  generalize fwd L i j = f at hf ⊢
  split_ifs <;> omega

/-- Window form of W_i: with h = L/2, the h-1 levels i+2, ..., i+h count negatively and the
h-1 levels i-1, ..., i-h+1 count positively. -/
theorem levelDiff_window {L : ℕ} (s : Fin L → ℕ) (hL : 2 ≤ L) {i : ℕ} (hi : i < L) :
    levelDiff L s i = ∑ j : Fin L, (if fwd L i j.val ≤ 1 then 0
      else if 2 * fwd L i j.val ≤ L then -(s j : ℤ)
      else if 2 * fwd L i j.val = L + 1 then 0 else (s j : ℤ)) := by
  unfold levelDiff
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [sideSign_succ hL hi j.isLt]
  split_ifs <;> simp

-- END GROUP C

-- BEGIN GROUP F

/-- Level sizes of F9(k): 1 for even i and 2 for odd i, except 2 at level 2k and 1 at level 2k+1. -/
def levelSize (k : ℕ) (i : Fin (4 * k + 2)) : ℕ :=
  if i.val = 2 * k then 2 else if i.val = 2 * k + 1 then 1 else if i.val % 2 = 0 then 1 else 2

/-- The graph F9(k) on the levels `Fin (4k+2)`, all levels cliques. -/
abbrev F9 (k : ℕ) : SimpleGraph (Σ i : Fin (4 * k + 2), Fin (levelSize k i)) :=
  levelGraph (4 * k + 2) (levelSize k) (fun _ => true)

theorem levelSize_pos (k : ℕ) (i : Fin (4 * k + 2)) : 0 < levelSize k i := by
  unfold levelSize; split_ifs <;> omega

theorem card_F9 (k : ℕ) : Fintype.card (Σ i : Fin (4 * k + 2), Fin (levelSize k i)) = 6 * k + 3 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have ht : ∀ m, ∑ p ∈ range (2 * m), (if p % 2 = 0 then 1 else 2) = 3 * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih]
      rw [if_pos (by omega : (2 * m) % 2 = 0), if_neg (by omega : ¬ (2 * m + 1) % 2 = 0)]
      omega
  have key : ∀ p ∈ range (4 * k + 2), (if p = 2 * k then 2 else if p = 2 * k + 1 then 1
      else if p % 2 = 0 then 1 else 2) + (if p = 2 * k + 1 then 1 else 0) =
      (if p % 2 = 0 then 1 else 2) + (if p = 2 * k then 1 else 0) := by
    intro p _
    split_ifs <;> omega
  have hsum := Finset.sum_congr rfl key
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (mem_range.mpr (by omega)), if_pos (mem_range.mpr (by omega)),
    show 4 * k + 2 = 2 * (2 * k + 1) by ring, ht] at hsum
  have e : ∑ i : Fin (4 * k + 2), levelSize k i = ∑ p ∈ range (4 * k + 2),
      (if p = 2 * k then 2 else if p = 2 * k + 1 then 1 else if p % 2 = 0 then 1 else 2) :=
    Fin.sum_univ_eq_sum_range (fun p => if p = 2 * k then 2 else if p = 2 * k + 1 then 1
      else if p % 2 = 0 then 1 else 2) (4 * k + 2)
  rw [e, show 4 * k + 2 = 2 * (2 * k + 1) by ring]
  omega

theorem F9_connected (k : ℕ) : (F9 k).Connected := by
  exact levelGraph_connected (by omega) (levelSize_pos k)

/-- Window lemma for F9(k): W_i is nonzero only for i = 2k-1, 2k+1 and 4k+1. -/
theorem F9_levelDiff {k : ℕ} (hk : 1 ≤ k) {i : ℕ} (hi : i < 4 * k + 2) :
    levelDiff (4 * k + 2) (levelSize k) i =
      (if i = 2 * k - 1 then 1 else 0) + (if i = 2 * k + 1 then 1 else 0)
        - (if i = 4 * k + 1 then 2 else 0) := by
  rw [levelDiff_window (levelSize k) (by omega) hi]
  let w : ℕ → ℤ := fun p => if fwd (4 * k + 2) i p ≤ 1 then 0
    else if 2 * fwd (4 * k + 2) i p ≤ 4 * k + 2 then -1
    else if 2 * fwd (4 * k + 2) i p = 4 * k + 2 + 1 then 0 else 1
  let t : ℕ → ℤ := fun p => if p % 2 = 0 then 1 else 2
  have hpt : ∀ j : Fin (4 * k + 2), (if fwd (4 * k + 2) i j.val ≤ 1 then 0
      else if 2 * fwd (4 * k + 2) i j.val ≤ 4 * k + 2 then -(levelSize k j : ℤ)
      else if 2 * fwd (4 * k + 2) i j.val = 4 * k + 2 + 1 then 0 else (levelSize k j : ℤ)) =
      w j.val * t j.val + ((if j.val = 2 * k then w j.val else 0) -
        (if j.val = 2 * k + 1 then w j.val else 0)) := by
    intro j
    simp only [w, t, levelSize]
    split_ifs <;> omega
  have hval : ∀ (F : ℕ → ℤ) (a : ℕ), a < 4 * k + 2 →
      ∑ j : Fin (4 * k + 2), (if j.val = a then F j.val else 0) = F a := by
    intro F a ha
    rw [Fin.sum_univ_eq_sum_range (fun p => if p = a then F p else 0) (4 * k + 2),
      Finset.sum_ite_eq', if_pos (mem_range.mpr ha)]
  have hzero : ∑ j : Fin (4 * k + 2), w j.val * t j.val = 0 := by
    let P : Fin (4 * k + 2) → ℤ := fun j =>
      if 4 * k + 4 ≤ 2 * fwd (4 * k + 2) i j.val then t j.val else 0
    let N : Fin (4 * k + 2) → ℤ := fun j =>
      if 2 ≤ fwd (4 * k + 2) i j.val ∧ 2 * fwd (4 * k + 2) i j.val ≤ 4 * k + 2 then t j.val
      else 0
    have h1 : ∀ j : Fin (4 * k + 2), w j.val * t j.val = P j - N j := by
      intro j
      simp only [w, t, P, N]
      split_ifs <;> omega
    let σ : Fin (4 * k + 2) → Fin (4 * k + 2) := fun j =>
      ⟨(j.val + 2 * k) % (4 * k + 2), Nat.mod_lt _ (by omega)⟩
    have hσ : Function.Bijective σ := by
      rw [← Finite.injective_iff_bijective]
      intro a b hab
      have := congrArg Fin.val hab
      simp only [σ] at this
      rw [add_mod_eq_ite a.isLt (by omega), add_mod_eq_ite b.isLt (by omega)] at this
      apply Fin.ext
      split_ifs at this <;> omega
    have h2 : ∑ j, N j = ∑ j, P j := by
      refine Fintype.sum_bijective σ hσ N P (fun j => ?_)
      have hj := j.isLt
      have e : (σ j).val = if j.val + 2 * k < 4 * k + 2 then j.val + 2 * k
          else j.val + 2 * k - (4 * k + 2) := add_mod_eq_ite hj (by omega)
      simp only [N, P, t]
      rw [e]
      unfold fwd
      split_ifs <;> omega
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_sub_distrib, h2, sub_self]
  rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hval w (2 * k) (by omega), hval w (2 * k + 1) (by omega), hzero, zero_add]
  simp only [w]
  unfold fwd
  split_ifs <;> omega

/-- Mo(F9(k)) = 9 for every k >= 1. -/
theorem F9_mostar {k : ℕ} (hk : 1 ≤ k) : mostar (F9 k) = 9 := by
  show mostar (levelGraph (4 * k + 2) (levelSize k) (fun _ => true)) = 9
  rw [levelGraph_mostar (by omega) (levelSize_pos k)]
  simp only [levelExc, if_true, sub_zero, add_zero]
  have hpt : ∀ i : Fin (4 * k + 2), levelSize k i * levelSize k (levelSucc i) *
      (levelDiff (4 * k + 2) (levelSize k) i.val).natAbs =
      (fun p => (if p = 2 * k - 1 then 4 else 0) + (if p = 2 * k + 1 then 1 else 0) +
        (if p = 4 * k + 1 then 4 else 0)) i.val := by
    intro i
    have hi := i.isLt
    rw [F9_levelDiff hk hi]
    have e : (levelSucc i).val = if i.val + 1 < 4 * k + 2 then i.val + 1
        else i.val + 1 - (4 * k + 2) := add_mod_eq_ite hi (by omega)
    simp only [levelSize]
    rw [e]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun i _ => hpt i), Fin.sum_univ_eq_sum_range (fun p =>
    (if p = 2 * k - 1 then 4 else 0) + (if p = 2 * k + 1 then 1 else 0) +
      (if p = 4 * k + 1 then 4 else 0)) (4 * k + 2)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    Finset.sum_ite_eq', if_pos (mem_range.mpr (by omega)), if_pos (mem_range.mpr (by omega)),
    if_pos (mem_range.mpr (by omega))]

theorem F9_size_sum_aux {k : ℕ} (hk : 1 ≤ k) {a b c : ℕ} (ha : a < 4 * k + 2)
    (hb : b = if a + 1 < 4 * k + 2 then a + 1 else a + 1 - (4 * k + 2))
    (hc : c = if a = 0 then 4 * k + 1 else a - 1) :
    (if a = 2 * k then 2 else if a = 2 * k + 1 then 1 else if a % 2 = 0 then 1 else 2) - 1 +
    (if b = 2 * k then 2 else if b = 2 * k + 1 then 1 else if b % 2 = 0 then 1 else 2) +
    (if c = 2 * k then 2 else if c = 2 * k + 1 then 1 else if c % 2 = 0 then 1 else 2) ≤ 4 := by
  subst hb hc
  split_ifs <;> omega

/-- F9(k) is a chemical graph: every vertex has degree at most 4. -/
theorem F9_degree_le {k : ℕ} (hk : 1 ≤ k) (v : Σ i : Fin (4 * k + 2), Fin (levelSize k i)) :
    (F9 k).degree v ≤ 4 := by
  obtain ⟨a, x⟩ := v
  have ha := a.isLt
  let b : Fin (4 * k + 2) := levelSucc a
  let c : Fin (4 * k + 2) := ⟨if a.val = 0 then 4 * k + 1 else a.val - 1, by split_ifs <;> omega⟩
  have hbv : b.val = if a.val + 1 < 4 * k + 2 then a.val + 1
      else a.val + 1 - (4 * k + 2) := add_mod_eq_ite ha (by omega)
  have hcv : c.val = if a.val = 0 then 4 * k + 1 else a.val - 1 := rfl
  have hcb : (c.val + 1) % (4 * k + 2) = a.val := by
    rw [add_mod_eq_ite c.isLt (by omega)]
    split_ifs at hcv ⊢ <;> omega
  let emb : ∀ j : Fin (4 * k + 2), Fin (levelSize k j) ↪ (Σ i : Fin (4 * k + 2), Fin (levelSize k i)) :=
    fun j => ⟨fun y => (⟨j, y⟩ : Σ i : Fin (4 * k + 2), Fin (levelSize k i)),
      fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
  have hsub : (F9 k).neighborFinset ⟨a, x⟩ ⊆
      (((Finset.univ : Finset (Fin (levelSize k a))).map (emb a)).erase ⟨a, x⟩ ∪
        (Finset.univ : Finset (Fin (levelSize k b))).map (emb b)) ∪
        (Finset.univ : Finset (Fin (levelSize k c))).map (emb c) := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    obtain ⟨w1, w2⟩ := w
    obtain ⟨hne, h⟩ := hw
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_map, Finset.mem_univ, true_and]
    rcases h with ⟨h1, -⟩ | h | h
    · left; left
      refine ⟨hne.symm, ?_⟩
      simp only at h1
      subst h1
      exact ⟨w2, rfl⟩
    · left; right
      have : w1 = b := Fin.ext (by simp only at h; exact h.symm)
      subst this
      exact ⟨w2, rfl⟩
    · right
      have : w1 = c := by
        apply Fin.ext
        simp only at h
        rw [add_mod_eq_ite w1.isLt (by omega)] at h
        rw [add_mod_eq_ite c.isLt (by omega)] at hcb
        have := w1.isLt
        have := c.isLt
        split_ifs at h hcb <;> omega
      subst this
      exact ⟨w2, rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hA : (((Finset.univ : Finset (Fin (levelSize k a))).map (emb a)).erase ⟨a, x⟩).card =
      levelSize k a - 1 := by
    have hm : (⟨a, x⟩ : Σ i : Fin (4 * k + 2), Fin (levelSize k i)) ∈
        (Finset.univ : Finset (Fin (levelSize k a))).map (emb a) :=
      Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩
    rw [Finset.card_erase_of_mem hm]
    simp
  have hB : ((Finset.univ : Finset (Fin (levelSize k b))).map (emb b)).card = levelSize k b := by
    simp
  have hC : ((Finset.univ : Finset (Fin (levelSize k c))).map (emb c)).card = levelSize k c := by
    simp
  have u1 := Finset.card_union_le (((Finset.univ : Finset (Fin (levelSize k a))).map (emb a)).erase ⟨a, x⟩)
    ((Finset.univ : Finset (Fin (levelSize k b))).map (emb b))
  have u2 := Finset.card_union_le ((((Finset.univ : Finset (Fin (levelSize k a))).map (emb a)).erase ⟨a, x⟩) ∪
    (Finset.univ : Finset (Fin (levelSize k b))).map (emb b))
    ((Finset.univ : Finset (Fin (levelSize k c))).map (emb c))
  have u3 := Finset.card_le_card hsub
  have key : levelSize k a - 1 + levelSize k b + levelSize k c ≤ 4 :=
    F9_size_sum_aux hk ha hbv hcv
  omega

-- END GROUP F

-- BEGIN GROUP W

/-- The sum of the sizes sN((i + f) mod L) over the offsets a <= f < b (a cyclic window). -/
def cycWindow (L : ℕ) (sN : ℕ → ℕ) (i a b : ℕ) : ℤ :=
  ∑ f ∈ Ico a b, (sN ((i + f) % L) : ℤ)

/-- The prefix sum sN 0 + ... + sN (p-1). -/
def prefixSum (sN : ℕ → ℕ) (p : ℕ) : ℤ := ∑ q ∈ range p, (sN q : ℤ)

/-- e_p for level data on ℕ: sN p - 1 for an independent level, 0 for a clique level. -/
def excN (sN : ℕ → ℕ) (cN : ℕ → Bool) (p : ℕ) : ℤ := if cN p then 0 else (sN p : ℤ) - 1

/-- W_i as a difference of two cyclic windows: the offsets (L+3)/2, ..., L-1 count positively,
the offsets 2, ..., L/2 negatively. -/
theorem levelDiff_offsets {L : ℕ} (sN : ℕ → ℕ) (hL : 2 ≤ L) {i : ℕ} (hi : i < L) :
    levelDiff L (fun j => sN j.val) i =
      cycWindow L sN i ((L + 3) / 2) L - cycWindow L sN i 2 (L / 2 + 1) := by
  let g : ℕ → ℤ := fun p => sideSign L i ((i + 1) % L) p * (sN p : ℤ)
  have hfw : ∀ f, f < L → fwd L i ((i + f) % L) = f := by
    intro f hf
    rw [add_mod_eq_ite hi hf.le]; unfold fwd; split_ifs <;> omega
  have hinv : ∀ p, p < L → (i + fwd L i p) % L = p := by
    intro p hp
    rw [add_mod_eq_ite hi (fwd_lt hi hp).le]; unfold fwd; split_ifs <;> omega
  have e1 : levelDiff L (fun j => sN j.val) i = ∑ p ∈ range L, g p :=
    Fin.sum_univ_eq_sum_range g L
  have e2 : ∑ p ∈ range L, g p = ∑ f ∈ range L, g ((i + f) % L) := by
    refine Finset.sum_nbij' (fun p => fwd L i p) (fun f => (i + f) % L) ?_ ?_ ?_ ?_ ?_
    · intro p hp; exact mem_range.mpr (fwd_lt hi (mem_range.mp hp))
    · intro f _; exact mem_range.mpr (Nat.mod_lt _ (by omega))
    · intro p hp; exact hinv p (mem_range.mp hp)
    · intro f hf; exact hfw f (mem_range.mp hf)
    · intro p hp
      show g p = g ((i + fwd L i p) % L)
      rw [hinv p (mem_range.mp hp)]
  have e3 : ∀ f ∈ range L, g ((i + f) % L) =
      (if (L + 3) / 2 ≤ f ∧ f < L then (sN ((i + f) % L) : ℤ) else 0) -
      (if 2 ≤ f ∧ f < L / 2 + 1 then (sN ((i + f) % L) : ℤ) else 0) := by
    intro f hf
    have hf' := mem_range.mp hf
    show sideSign L i ((i + 1) % L) ((i + f) % L) * (sN ((i + f) % L) : ℤ) = _
    rw [sideSign_succ hL hi (Nat.mod_lt _ (by omega)), hfw f hf']
    split_ifs <;> omega
  have hA : ∀ a b, b ≤ L → (∑ f ∈ range L,
      if a ≤ f ∧ f < b then (sN ((i + f) % L) : ℤ) else 0) = cycWindow L sN i a b := by
    intro a b hb
    rw [← Finset.sum_filter]
    unfold cycWindow
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext f
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [e1, e2, Finset.sum_congr rfl e3, Finset.sum_sub_distrib, hA _ _ le_rfl, hA _ _ (by omega)]

/-- A cyclic window as a difference of prefix sums. -/
theorem cycWindow_prefix {L : ℕ} (sN : ℕ → ℕ) {i a b : ℕ} (hi : i < L) (hab : a ≤ b)
    (hb : b ≤ L) :
    cycWindow L sN i a b =
      if i + b ≤ L then prefixSum sN (i + b) - prefixSum sN (i + a)
      else if L ≤ i + a then prefixSum sN (i + b - L) - prefixSum sN (i + a - L)
      else prefixSum sN L - prefixSum sN (i + a) + prefixSum sN (i + b - L) := by
  have hT : ∀ x, x ≤ 2 * L → ∑ q ∈ range x, (sN (q % L) : ℤ) =
      if x ≤ L then prefixSum sN x else prefixSum sN L + prefixSum sN (x - L) := by
    intro x hx
    split_ifs with h
    · unfold prefixSum
      refine Finset.sum_congr rfl (fun q hq => ?_)
      rw [Nat.mod_eq_of_lt (by have := mem_range.mp hq; omega)]
    · obtain ⟨m, rfl⟩ : ∃ m, x = L + m := ⟨x - L, by omega⟩
      rw [Finset.sum_range_add, show L + m - L = m by omega]
      unfold prefixSum
      congr 1
      · refine Finset.sum_congr rfl (fun q hq => ?_)
        rw [Nat.mod_eq_of_lt (mem_range.mp hq)]
      · refine Finset.sum_congr rfl (fun q hq => ?_)
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by have := mem_range.mp hq; omega)]
  have hsh : ∑ f ∈ Ico a b, (sN ((i + f) % L) : ℤ) =
      ∑ q ∈ Ico (a + i) (b + i), (sN (q % L) : ℤ) :=
    Finset.sum_Ico_add (fun q => (sN (q % L) : ℤ)) a b i
  have hW : cycWindow L sN i a b = ∑ q ∈ range (i + b), (sN (q % L) : ℤ) -
      ∑ q ∈ range (i + a), (sN (q % L) : ℤ) := by
    unfold cycWindow
    rw [hsh, Finset.sum_Ico_eq_sub _ (by omega), add_comm a i, add_comm b i]
  have hP0 : prefixSum sN 0 = 0 := by simp [prefixSum]
  rw [hW, hT (i + b) (by omega), hT (i + a) (by omega)]
  by_cases h1 : i + b ≤ L
  · have h2 : i + a ≤ L := by omega
    simp only [if_pos h1, if_pos h2]
  · by_cases h3 : L ≤ i + a
    · by_cases h4 : i + a ≤ L
      · have e1 : i + a = L := by omega
        have e2 : i + a - L = 0 := by omega
        simp only [if_neg h1, if_pos h3, if_pos h4]
        rw [e2, e1, hP0]
        ring
      · simp only [if_neg h1, if_pos h3, if_neg h4]
        ring
    · have h4 : i + a ≤ L := by omega
      simp only [if_neg h1, if_neg h3, if_pos h4]
      ring

/-- The Mostar formula for level data given by functions on ℕ, summed over `range L`. -/
theorem levelGraph_mostar_nat {L : ℕ} (sN : ℕ → ℕ) (cN : ℕ → Bool) (hL : 3 ≤ L)
    (hs : ∀ p, p < L → 0 < sN p) :
    mostar (levelGraph L (fun j => sN j.val) (fun j => cN j.val)) =
      ∑ p ∈ range L, sN p * sN ((p + 1) % L) *
        (levelDiff L (fun j => sN j.val) p + excN sN cN ((p + 1) % L) - excN sN cN p).natAbs := by
  rw [levelGraph_mostar hL (fun i => hs i.val i.isLt)]
  exact Fin.sum_univ_eq_sum_range (fun p => sN p * sN ((p + 1) % L) *
    (levelDiff L (fun j => sN j.val) p + excN sN cN ((p + 1) % L) - excN sN cN p).natAbs) L

-- END GROUP W

-- BEGIN GROUP H

/-- Level types of F9(k) with holes: the odd levels p with lo <= p <= hi are independent. -/
def holeType (lo hi p : ℕ) : Bool := if p % 2 = 1 ∧ lo ≤ p ∧ p ≤ hi then false else true

/-- F9(k) with the odd levels lo, ..., hi turned into independent sets (holes). -/
abbrev F9holes (k lo hi : ℕ) : SimpleGraph (Σ i : Fin (4 * k + 2), Fin (levelSize k i)) :=
  levelGraph (4 * k + 2) (levelSize k) (fun i => holeType lo hi i.val)

theorem F9holes_connected (k lo hi : ℕ) : (F9holes k lo hi).Connected := by
  exact levelGraph_connected (by omega) (levelSize_pos k)

/-- Counting lemma: the p < n of parity r in the window [a, a + 2m) number m. -/
theorem count_parity_window (r a n : ℕ) (hr : a % 2 = r) (_hr2 : r < 2) :
    ∀ m : ℕ, a + 2 * m ≤ n →
      ∑ p ∈ range n, (if p % 2 = r ∧ a ≤ p ∧ p < a + 2 * m then 1 else 0) = m := by
  intro m
  induction m with
  | zero =>
    intro _
    simp
  | succ m ih =>
    intro h
    have h1 := ih (by omega)
    have e : ∀ p ∈ range n, (if p % 2 = r ∧ a ≤ p ∧ p < a + 2 * (m + 1) then 1 else 0) =
        (if p % 2 = r ∧ a ≤ p ∧ p < a + 2 * m then 1 else 0) + (if p = a + 2 * m then 1 else 0) := by
      intro p _
      split_ifs <;> omega
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, h1, Finset.sum_ite_eq',
      if_pos (mem_range.mpr (by omega))]

theorem levelExc_hole {k lo hi : ℕ} (hhi : hi < 2 * k) (i : Fin (4 * k + 2)) :
    levelExc (levelSize k) (fun i => holeType lo hi i.val) i =
      if i.val % 2 = 1 ∧ lo ≤ i.val ∧ i.val ≤ hi then 1 else 0 := by
  unfold levelExc holeType levelSize
  by_cases h : i.val % 2 = 1 ∧ lo ≤ i.val ∧ i.val ≤ hi
  · have h1 : i.val ≠ 2 * k := by omega
    have h2 : i.val ≠ 2 * k + 1 := by omega
    have h3 : ¬ i.val % 2 = 0 := by omega
    simp [h, h1, h2]
  · simp [h]

theorem levelExc_hole_succ {k lo hi : ℕ} (hhi : hi < 2 * k) (i : Fin (4 * k + 2)) :
    levelExc (levelSize k) (fun i => holeType lo hi i.val) (levelSucc i) =
      if (i.val + 1) % 2 = 1 ∧ lo ≤ i.val + 1 ∧ i.val + 1 ≤ hi then 1 else 0 := by
  rw [levelExc_hole hhi]
  have hi' := i.isLt
  have e : (levelSucc i).val = if i.val + 1 < 4 * k + 2 then i.val + 1
      else i.val + 1 - (4 * k + 2) := add_mod_eq_ite hi' (by omega)
  by_cases h : i.val + 1 < 4 * k + 2
  · rw [if_pos h] at e
    simp only [e]
  · rw [if_neg h] at e
    have : i.val + 1 = 4 * k + 2 := by omega
    simp only [e, this]
    split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem pt3 {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
  ∀ i : Fin (4 * k + 2), levelSize k i * levelSize k (levelSucc i) *
      (levelDiff (4 * k + 2) (levelSize k) i.val +
        levelExc (levelSize k) (fun i => holeType (2 * k - 2 * j + 1) (2 * k - 1) i.val)
          (levelSucc i) -
        levelExc (levelSize k) (fun i => holeType (2 * k - 2 * j + 1) (2 * k - 1) i.val) i).natAbs
      = (fun p : ℕ => (if p = 2 * k + 1 then 1 else 0) + (if p = 4 * k + 1 then 4 else 0) +
    (if (p + 1) % 2 = 1 ∧ 2 * k - 2 * j + 1 ≤ p + 1 ∧ p + 1 ≤ 2 * k - 1 then 2 else 0) +
    (if p % 2 = 1 ∧ 2 * k - 2 * j + 1 ≤ p ∧ p ≤ 2 * k - 1 then
      (if p = 2 * k - 1 then 0 else 2) else 0)) i.val  := by
  have hk : 1 ≤ k := by omega
  intro i
  have hi := i.isLt
  rw [F9_levelDiff hk hi]
  have e : (levelSucc i).val = if i.val + 1 < 4 * k + 2 then i.val + 1
      else i.val + 1 - (4 * k + 2) := add_mod_eq_ite hi (by omega)
  rw [levelExc_hole_succ (by omega), levelExc_hole (by omega)]
  simp only [levelSize]
  rw [e]
  split_ifs <;> omega

/-- Holes at the odd levels 2k-2j+1, ..., 2k-1: Mo = 4j+3 (p = 7, 11, 15, ...). -/
theorem F9holes_mostar_3 {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    mostar (F9holes k (2 * k - 2 * j + 1) (2 * k - 1)) = 4 * j + 3 := by
  have hk : 1 ≤ k := by omega
  show mostar (levelGraph (4 * k + 2) (levelSize k)
    (fun i => holeType (2 * k - 2 * j + 1) (2 * k - 1) i.val)) = 4 * j + 3
  rw [levelGraph_mostar (by omega) (levelSize_pos k)]
  let G : ℕ → ℕ := fun p => (if p = 2 * k + 1 then 1 else 0) + (if p = 4 * k + 1 then 4 else 0) +
    (if (p + 1) % 2 = 1 ∧ 2 * k - 2 * j + 1 ≤ p + 1 ∧ p + 1 ≤ 2 * k - 1 then 2 else 0) +
    (if p % 2 = 1 ∧ 2 * k - 2 * j + 1 ≤ p ∧ p ≤ 2 * k - 1 then
      (if p = 2 * k - 1 then 0 else 2) else 0)
  have hpt := pt3 (k := k) (j := j) hj hjk
  have hG : ∀ p ∈ range (4 * k + 2), G p =
      (if p = 2 * k + 1 then 1 else 0) + (if p = 4 * k + 1 then 4 else 0) +
      2 * (if p % 2 = 0 ∧ 2 * k - 2 * j ≤ p ∧ p < 2 * k - 2 * j + 2 * j then 1 else 0) +
      2 * (if p % 2 = 1 ∧ 2 * k - 2 * j + 1 ≤ p ∧ p < 2 * k - 2 * j + 1 + 2 * (j - 1)
        then 1 else 0) := by
    intro p _
    simp only [G]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun i _ => hpt i), Fin.sum_univ_eq_sum_range G (4 * k + 2),
    Finset.sum_congr rfl hG]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (mem_range.mpr (by omega)), if_pos (mem_range.mpr (by omega)),
    count_parity_window 0 (2 * k - 2 * j) (4 * k + 2) (by omega) (by omega) j (by omega),
    count_parity_window 1 (2 * k - 2 * j + 1) (4 * k + 2) (by omega) (by omega) (j - 1) (by omega)]
  omega

set_option maxHeartbeats 4000000 in
theorem pt9 {k j : ℕ} (hjk : j + 1 ≤ k) :
  ∀ i : Fin (4 * k + 2), levelSize k i * levelSize k (levelSucc i) *
      (levelDiff (4 * k + 2) (levelSize k) i.val +
        levelExc (levelSize k) (fun i => holeType (2 * k - 2 * j - 1) (2 * k - 3) i.val)
          (levelSucc i) -
        levelExc (levelSize k) (fun i => holeType (2 * k - 2 * j - 1) (2 * k - 3) i.val) i).natAbs
      = (fun p : ℕ => (if p = 2 * k - 1 then 4 else 0) + (if p = 2 * k + 1 then 1 else 0) +
    (if p = 4 * k + 1 then 4 else 0) +
    (if (p + 1) % 2 = 1 ∧ 2 * k - 2 * j - 1 ≤ p + 1 ∧ p + 1 ≤ 2 * k - 3 then 2 else 0) +
    (if p % 2 = 1 ∧ 2 * k - 2 * j - 1 ≤ p ∧ p ≤ 2 * k - 3 then 2 else 0)) i.val  := by
  have hk : 1 ≤ k := by omega
  intro i
  have hi := i.isLt
  rw [F9_levelDiff hk hi]
  have e : (levelSucc i).val = if i.val + 1 < 4 * k + 2 then i.val + 1
      else i.val + 1 - (4 * k + 2) := add_mod_eq_ite hi (by omega)
  rw [levelExc_hole_succ (by omega), levelExc_hole (by omega)]
  simp only [levelSize]
  rw [e]
  split_ifs <;> omega

/-- Holes at the odd levels 2k-2j-1, ..., 2k-3: Mo = 4j+9 (p = 9, 13, 17, ...). -/
theorem F9holes_mostar_9 {k j : ℕ} (hjk : j + 1 ≤ k) :
    mostar (F9holes k (2 * k - 2 * j - 1) (2 * k - 3)) = 4 * j + 9 := by
  have hk : 1 ≤ k := by omega
  show mostar (levelGraph (4 * k + 2) (levelSize k)
    (fun i => holeType (2 * k - 2 * j - 1) (2 * k - 3) i.val)) = 4 * j + 9
  rw [levelGraph_mostar (by omega) (levelSize_pos k)]
  let G : ℕ → ℕ := fun p => (if p = 2 * k - 1 then 4 else 0) + (if p = 2 * k + 1 then 1 else 0) +
    (if p = 4 * k + 1 then 4 else 0) +
    (if (p + 1) % 2 = 1 ∧ 2 * k - 2 * j - 1 ≤ p + 1 ∧ p + 1 ≤ 2 * k - 3 then 2 else 0) +
    (if p % 2 = 1 ∧ 2 * k - 2 * j - 1 ≤ p ∧ p ≤ 2 * k - 3 then 2 else 0)
  have hpt := pt9 (k := k) (j := j) hjk
  have hG : ∀ p ∈ range (4 * k + 2), G p =
      (if p = 2 * k - 1 then 4 else 0) + (if p = 2 * k + 1 then 1 else 0) +
      (if p = 4 * k + 1 then 4 else 0) +
      2 * (if p % 2 = 0 ∧ 2 * k - 2 * j - 2 ≤ p ∧ p < 2 * k - 2 * j - 2 + 2 * j then 1 else 0) +
      2 * (if p % 2 = 1 ∧ 2 * k - 2 * j - 1 ≤ p ∧ p < 2 * k - 2 * j - 1 + 2 * j
        then 1 else 0) := by
    intro p _
    simp only [G]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun i _ => hpt i), Fin.sum_univ_eq_sum_range G (4 * k + 2),
    Finset.sum_congr rfl hG]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (mem_range.mpr (by omega)), if_pos (mem_range.mpr (by omega)),
    if_pos (mem_range.mpr (by omega)),
    count_parity_window 0 (2 * k - 2 * j - 2) (4 * k + 2) (by omega) (by omega) j (by omega),
    count_parity_window 1 (2 * k - 2 * j - 1) (4 * k + 2) (by omega) (by omega) j (by omega)]
  omega

-- END GROUP H

-- BEGIN GROUP Q3

/-- Level sizes of Q3(k), L = 6k+5 levels: 2, then (3,1,1) k times, then the core 2, 2, 2, 1
(levels 3k+1, ..., 3k+4), then (3,1,1) k times. -/
def q3Size (k p : ℕ) : ℕ :=
  if p = 0 then 2 else if p ≤ 3 * k then (if p % 3 = 1 then 3 else 1)
  else if p ≤ 3 * k + 3 then 2 else if p = 3 * k + 4 then 1
  else if (p - (3 * k + 5)) % 3 = 0 then 3 else 1

/-- Level types of Q3(k): the levels 3k+1 and 3k+2 are independent, all others are cliques. -/
def q3Type (k p : ℕ) : Bool := if p = 3 * k + 1 ∨ p = 3 * k + 2 then false else true

abbrev Q3 (k : ℕ) : SimpleGraph (Σ i : Fin (6 * k + 5), Fin (q3Size k i.val)) :=
  levelGraph (6 * k + 5) (fun i => q3Size k i.val) (fun i => q3Type k i.val)

theorem q3Size_pos (k p : ℕ) : 0 < q3Size k p := by
  unfold q3Size; split_ifs <;> omega

/-- Closed form of the prefix sums of the Q3 sizes. -/
theorem q3_prefix_nat (k : ℕ) : ∀ x, x ≤ 6 * k + 5 → ∑ q ∈ range x, q3Size k q =
    x + min x 1 + 2 * (min (x + 1) (3 * k) / 3) + min (x - (3 * k + 1)) 3 +
      2 * ((x - (3 * k + 3)) / 3) := by
  intro x
  induction x with
  | zero => intro _; simp
  | succ x ih =>
    intro hx
    rw [Finset.sum_range_succ, ih (by omega)]
    unfold q3Size
    split_ifs <;> omega

theorem q3_prefix_R0 {k x : ℕ} (h : x ≤ 0) : prefixSum (q3Size k) x = 0 := by
  rw [show x = 0 by omega]; simp [prefixSum]

theorem q3_prefix_R1 {k x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 3 * k + 1) :
    prefixSum (q3Size k) x = ((x + 1 + 2 * ((x + 1) / 3) : ℕ) : ℤ) := by
  unfold prefixSum
  rw [← Nat.cast_sum, q3_prefix_nat k x (by omega)]
  congr 1
  omega

theorem q3_prefix_R2 {k x : ℕ} (h1 : 3 * k + 1 ≤ x) (h2 : x ≤ 3 * k + 3) :
    prefixSum (q3Size k) x = ((2 * x - k : ℕ) : ℤ) := by
  unfold prefixSum
  rw [← Nat.cast_sum, q3_prefix_nat k x (by omega)]
  congr 1
  omega

theorem q3_prefix_R3 {k x : ℕ} (h1 : 3 * k + 4 ≤ x) (h2 : x ≤ 6 * k + 5) :
    prefixSum (q3Size k) x = ((x + 2 * k + 4 + 2 * ((x - 3 * k - 3) / 3) : ℕ) : ℤ) := by
  unfold prefixSum
  rw [← Nat.cast_sum, q3_prefix_nat k x (by omega)]
  congr 1
  omega

theorem q3_exc (k x : ℕ) :
    excN (q3Size k) (q3Type k) x = if x = 3 * k + 1 ∨ x = 3 * k + 2 then 1 else 0 := by
  unfold excN q3Type
  by_cases h : x = 3 * k + 1 ∨ x = 3 * k + 2
  · simp only [h, if_true, Bool.false_eq_true, if_false]
    unfold q3Size
    split_ifs <;> omega
  · simp only [h, if_false, if_true]

/-- W_p + e_(p+1) - e_p for Q3(k): -1 at p = 3k+3, +1 at p = 6k+3, 0 elsewhere. -/
theorem q3_D {k : ℕ} (hk : 1 ≤ k) {p : ℕ} (hp : p < 6 * k + 5) :
    levelDiff (6 * k + 5) (fun j => q3Size k j.val) p +
      excN (q3Size k) (q3Type k) ((p + 1) % (6 * k + 5)) - excN (q3Size k) (q3Type k) p =
      (if p = 3 * k + 3 then -1 else 0) + (if p = 6 * k + 3 then 1 else 0) := by
  rw [levelDiff_offsets (q3Size k) (by omega) hp, show (6 * k + 5 + 3) / 2 = 3 * k + 4 by omega,
    show (6 * k + 5) / 2 + 1 = 3 * k + 3 by omega,
    cycWindow_prefix (q3Size k) hp (by omega : 3 * k + 4 ≤ 6 * k + 5) le_rfl,
    cycWindow_prefix (q3Size k) hp (by omega : 2 ≤ 3 * k + 3) (by omega),
    add_mod_eq_ite hp (by omega), q3_exc, q3_exc]
  rcases (show p = 0 ∨ (1 ≤ p ∧ p + 1 ≤ 3 * k) ∨ p = 3 * k ∨ p = 3 * k + 1 ∨ p = 3 * k + 2 ∨
      p = 3 * k + 3 ∨ (3 * k + 4 ≤ p ∧ p ≤ 6 * k + 2) ∨ p = 6 * k + 3 ∨ p = 6 * k + 4 by omega)
    with h | h | h | h | h | h | h | h | h <;>
  simp (disch := omega) only [if_pos, if_neg, q3_prefix_R0, q3_prefix_R1, q3_prefix_R2,
    q3_prefix_R3] <;> omega

theorem card_Q3 (k : ℕ) :
    Fintype.card (Σ i : Fin (6 * k + 5), Fin (q3Size k i.val)) = 10 * k + 9 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun p => q3Size k p) (6 * k + 5), q3_prefix_nat k _ le_rfl]
  omega

theorem Q3_connected (k : ℕ) : (Q3 k).Connected := by
  exact levelGraph_connected (by omega) (fun i => by unfold q3Size; split_ifs <;> omega)

/-- Mo(Q3(k)) = 3 for every k >= 1. -/
theorem Q3_mostar {k : ℕ} (hk : 1 ≤ k) : mostar (Q3 k) = 3 := by
  show mostar (levelGraph (6 * k + 5) (fun j => q3Size k j.val) (fun j => q3Type k j.val)) = 3
  rw [levelGraph_mostar_nat (q3Size k) (q3Type k) (by omega) (fun p _ => q3Size_pos k p)]
  have hpt : ∀ p ∈ range (6 * k + 5), q3Size k p * q3Size k ((p + 1) % (6 * k + 5)) *
      (levelDiff (6 * k + 5) (fun j => q3Size k j.val) p +
        excN (q3Size k) (q3Type k) ((p + 1) % (6 * k + 5)) -
        excN (q3Size k) (q3Type k) p).natAbs =
      (if p = 3 * k + 3 then 2 else 0) + (if p = 6 * k + 3 then 1 else 0) := by
    intro p hp
    have hp' := mem_range.mp hp
    rw [q3_D hk hp']
    by_cases h1 : p = 3 * k + 3
    · have e1 : q3Size k p = 2 := by unfold q3Size; split_ifs <;> omega
      have e2 : q3Size k ((p + 1) % (6 * k + 5)) = 1 := by
        rw [add_mod_eq_ite hp' (by omega)]; unfold q3Size
        split_ifs <;> first | omega | contradiction
      rw [e1, e2]
      split_ifs <;> omega
    · by_cases h2 : p = 6 * k + 3
      · have e1 : q3Size k p = 1 := by unfold q3Size; split_ifs <;> omega
        have e2 : q3Size k ((p + 1) % (6 * k + 5)) = 1 := by
          rw [add_mod_eq_ite hp' (by omega)]; unfold q3Size
          split_ifs <;> first | omega | contradiction
        rw [e1, e2]
        split_ifs
        omega
      · simp only [if_neg h1, if_neg h2]
        simp
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (mem_range.mpr (by omega)), if_pos (mem_range.mpr (by omega))]

-- END GROUP Q3

-- BEGIN GROUP Q5

/-- Level sizes of Q5(t), L = 6t+3 levels: the period (2,1,1) with level 0 of size 3 and
level 3t+1 of size 2; in the notation of the search, (3,1,1) (2,1,1)^(t-1) (2,2,1) (2,1,1)^t. -/
def q5Size (t p : ℕ) : ℕ :=
  if p = 0 then 3 else if p = 3 * t + 1 then 2 else if p % 3 = 0 then 2 else 1

/-- Level types of Q5(t): level 3t is independent, all others are cliques. -/
def q5Type (t p : ℕ) : Bool := if p = 3 * t then false else true

abbrev Q5 (t : ℕ) : SimpleGraph (Σ i : Fin (6 * t + 3), Fin (q5Size t i.val)) :=
  levelGraph (6 * t + 3) (fun i => q5Size t i.val) (fun i => q5Type t i.val)

theorem q5Size_pos (t p : ℕ) : 0 < q5Size t p := by
  unfold q5Size; split_ifs <;> omega

theorem q5_prefix_nat (t x : ℕ) : ∑ q ∈ range x, q5Size t q =
    x + (x + 2) / 3 + (1 - (1 - x)) + (1 - (3 * t + 2 - x)) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Finset.sum_range_succ, ih]
    unfold q5Size
    split_ifs <;> omega

theorem q5_prefix (t x : ℕ) : prefixSum (q5Size t) x = (x : ℤ) + ((x : ℤ) + 2) / 3 +
    (if 1 ≤ x then 1 else 0) + (if 3 * t + 2 ≤ x then 1 else 0) := by
  unfold prefixSum
  rw [← Nat.cast_sum, q5_prefix_nat]
  split_ifs <;> omega

theorem q5_levelDiff {t p : ℕ} (ht : 1 ≤ t) (hp : p < 6 * t + 3) :
    levelDiff (6 * t + 3) (fun j => q5Size t j.val) p =
      (if p = 0 then -1 else 0) + (if p = 3 * t then 1 else 0) := by
  rw [levelDiff_offsets (q5Size t) (by omega) hp,
    show (6 * t + 3 + 3) / 2 = 3 * t + 3 by omega, show (6 * t + 3) / 2 + 1 = 3 * t + 2 by omega,
    cycWindow_prefix (q5Size t) hp (by omega) (le_refl _),
    cycWindow_prefix (q5Size t) hp (by omega) (by omega)]
  rcases (by omega : p = 0 ∨ (1 ≤ p ∧ p < 3 * t) ∨ p = 3 * t ∨ p = 3 * t + 1 ∨
    (3 * t + 2 ≤ p ∧ p ≤ 6 * t) ∨ p = 6 * t + 1 ∨ p = 6 * t + 2) with h | h | h | h | h | h | h
  all_goals simp (disch := omega) only [q5_prefix, if_pos, if_neg]
  all_goals omega

theorem q5_excN {t : ℕ} (ht : 1 ≤ t) (x : ℕ) :
    excN (q5Size t) (q5Type t) x = if x = 3 * t then 1 else 0 := by
  by_cases h : x = 3 * t
  · simp only [excN, q5Type, h, if_true, Bool.false_eq_true, if_false]
    unfold q5Size
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    norm_num
  · simp [excN, q5Type, h]

theorem q5_gap {t p : ℕ} (ht : 1 ≤ t) (hp : p < 6 * t + 3) :
    levelDiff (6 * t + 3) (fun j => q5Size t j.val) p +
      excN (q5Size t) (q5Type t) ((p + 1) % (6 * t + 3)) - excN (q5Size t) (q5Type t) p =
      (if p = 0 then -1 else 0) + (if p = 3 * t - 1 then 1 else 0) := by
  rw [q5_levelDiff ht hp, q5_excN ht, q5_excN ht, add_mod_eq_ite hp (by omega)]
  split_ifs <;> omega

theorem q5_term {t p : ℕ} (ht : 1 ≤ t) (hp : p < 6 * t + 3) :
    q5Size t p * q5Size t ((p + 1) % (6 * t + 3)) *
      (levelDiff (6 * t + 3) (fun j => q5Size t j.val) p +
        excN (q5Size t) (q5Type t) ((p + 1) % (6 * t + 3)) -
        excN (q5Size t) (q5Type t) p).natAbs =
      (if p = 0 then 3 else 0) + (if p = 3 * t - 1 then 2 else 0) := by
  rw [q5_gap ht hp]
  by_cases h0 : p = 0
  · subst h0
    rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < 6 * t + 3)]
    unfold q5Size
    split_ifs <;> (try contradiction) <;> omega
  · by_cases h1 : p = 3 * t - 1
    · subst h1
      rw [Nat.mod_eq_of_lt (by omega : 3 * t - 1 + 1 < 6 * t + 3),
        show 3 * t - 1 + 1 = 3 * t by omega]
      unfold q5Size
      split_ifs <;> (try contradiction) <;> omega
    · simp [h0, h1]

theorem q5_sum {t : ℕ} (ht : 1 ≤ t) : ∑ p ∈ range (6 * t + 3),
    q5Size t p * q5Size t ((p + 1) % (6 * t + 3)) *
      (levelDiff (6 * t + 3) (fun j => q5Size t j.val) p +
        excN (q5Size t) (q5Type t) ((p + 1) % (6 * t + 3)) -
        excN (q5Size t) (q5Type t) p).natAbs = 5 := by
  rw [Finset.sum_congr rfl (fun p hp => q5_term ht (mem_range.mp hp)), Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (mem_range.mpr (by omega)),
    if_pos (mem_range.mpr (by omega))]

theorem card_Q5 (t : ℕ) :
    Fintype.card (Σ i : Fin (6 * t + 3), Fin (q5Size t i.val)) = 8 * t + 6 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun p => q5Size t p) (6 * t + 3), q5_prefix_nat]
  omega

theorem Q5_connected (t : ℕ) : (Q5 t).Connected := by
  exact levelGraph_connected (by omega) (fun i => by unfold q5Size; split_ifs <;> omega)

/-- Mo(Q5(t)) = 5 for every t >= 1. -/
theorem Q5_mostar {t : ℕ} (ht : 1 ≤ t) : mostar (Q5 t) = 5 := by
  show mostar (levelGraph (6 * t + 3) (fun j => q5Size t j.val) (fun j => q5Type t j.val)) = 5
  rw [levelGraph_mostar_nat (q5Size t) (q5Type t) (by omega) (fun p _ => q5Size_pos t p)]
  exact q5_sum ht

-- END GROUP Q5

-- BEGIN GROUP T

/-- Answer to the first question of Problem 1: the odd integer 9 > 1 is infinitely realizable
by the Mostar index; for infinitely many n there is a connected simple graph on n vertices
whose Mostar index is 9. -/
theorem main : ∃ p : ℕ, Odd p ∧ 1 < p ∧ Set.Infinite {n : ℕ | ∃ G : SimpleGraph (Fin n),
    ∃ _ : DecidableRel G.Adj, G.Connected ∧ mostar G = p} := by
  refine ⟨9, ⟨4, by norm_num⟩, by norm_num, ?_⟩
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  have hmem : 6 * (N + 1) + 3 ∈ {n : ℕ | ∃ G : SimpleGraph (Fin n),
      ∃ _ : DecidableRel G.Adj, G.Connected ∧ mostar G = 9} := by
    let e := Fintype.equivFinOfCardEq (card_F9 (N + 1))
    refine ⟨(F9 (N + 1)).comap e.symm, inferInstance, ?_, ?_⟩
    · exact (SimpleGraph.Iso.comap e.symm (F9 (N + 1))).connected_iff.mpr (F9_connected _)
    · rw [← mostar_iso (SimpleGraph.Iso.comap e.symm (F9 (N + 1)))]
      exact F9_mostar (by omega)
  have := hN hmem
  omega

-- END GROUP T

-- BEGIN GROUP T2

/-- A connected graph on any finite type realizes its Mostar index at its order. -/
theorem realizable_of_graph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) :
    Fintype.card V ∈ {n : ℕ | ∃ G' : SimpleGraph (Fin n), ∃ _ : DecidableRel G'.Adj,
      G'.Connected ∧ mostar G' = mostar G} := by
  let e := Fintype.equivFin V
  refine ⟨G.comap e.symm, inferInstance, ?_, ?_⟩
  · exact (SimpleGraph.Iso.comap e.symm G).connected_iff.mpr hG
  · exact (mostar_iso (SimpleGraph.Iso.comap e.symm G)).symm

/-- Answer to all three questions of Problem 1: every odd integer p > 1 is infinitely
realizable by the Mostar index (p = 3 by Q3, p = 5 by Q5, p >= 7 by F9(k) with holes). -/
theorem main_all (p : ℕ) (hp : Odd p) (h1 : 1 < p) :
    Set.Infinite {n : ℕ | ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
      G.Connected ∧ mostar G = p} := by
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hp
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  have key : ∃ n, N < n ∧ n ∈ {n : ℕ | ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
      G.Connected ∧ mostar G = p} := by
    by_cases h3 : p = 3
    · subst h3
      have h := realizable_of_graph (Q3 (N + 1)) (Q3_connected _)
      rw [card_Q3, Q3_mostar (by omega)] at h
      exact ⟨_, by omega, h⟩
    by_cases h5 : p = 5
    · subst h5
      have h := realizable_of_graph (Q5 (N + 1)) (Q5_connected _)
      rw [card_Q5, Q5_mostar (by omega)] at h
      exact ⟨_, by omega, h⟩
    by_cases h4 : p % 4 = 3
    · have hpj : p = 4 * (p / 4) + 3 := by omega
      have h := realizable_of_graph (F9holes (N + p / 4) (2 * (N + p / 4) - 2 * (p / 4) + 1)
        (2 * (N + p / 4) - 1)) (F9holes_connected _ _ _)
      rw [card_F9, F9holes_mostar_3 (by omega) (by omega), ← hpj] at h
      exact ⟨_, by omega, h⟩
    · have hpj : p = 4 * (p / 4 - 2) + 9 := by omega
      have h := realizable_of_graph (F9holes (N + p / 4) (2 * (N + p / 4) - 2 * (p / 4 - 2) - 1)
        (2 * (N + p / 4) - 3)) (F9holes_connected _ _ _)
      rw [card_F9, F9holes_mostar_9 (by omega), ← hpj] at h
      exact ⟨_, by omega, h⟩
  obtain ⟨n, hn, hmem⟩ := key
  have := hN hmem
  omega

-- END GROUP T2

end MostarOdd
