import Mathlib

/-!
Mostar indices of connected bipartite graphs

Problem 6 in the restricted realizability section of arXiv:2312.13083v1
https://arxiv.org/abs/2312.13083v1

Theorem `MostarBip.main` gives the complete set of indices. The vertex type
`Fin n` represents any finite order. We use simple connected graphs as in
Section 2 of the source. Bipartiteness is Mathlib's `SimpleGraph.IsBipartite`.
For an edge uv, `closer G u v` counts vertices closer to u than to v.
The index sums the absolute differences of the two counts over unordered edges.

The proof of `no_thirteen` reduces the search to ten cases. The code proves
that each candidate has a representative in the search and that the computation
agrees with the edge sum. The kernel checks the finite cases in separate parts.
The proof of `positive` uses cyclic level graphs and seven small graphs.

The source gives the tree result for even values and rules out 1. The parity
rule and unicyclic constructions appear in Theorems 2.2 and 2.11 of
https://pjm.ppu.edu/paper/1828-inverse-problem-mostar-index-chemical-trees-and-unicyclic-graphs .
The exclusion of 9 and 13 there applies to unicyclic graphs. Here `nine`
exhibits a bipartite graph with index 9.
-/


/-!
Mostar index of a packed bipartite graph

For a connected column graph on at most eleven vertices, the evaluator computes the
edge sum in the definition of the Mostar index (`mostar_eq_moT`). Each ball is an
eleven-bit mask and each transmission fits in eight bits. The connectivity test
works for any size (`connB_iff`). Lemma `graphOK2_iff` connects the Boolean test
to the exclusion of a target value on a connected graph.

This file combines the ball, column and edge-sum proofs from the prototypes.
It uses the same packing for columns and transmissions.
-/

namespace MostarBip

open SimpleGraph Finset

section MostarDef

variable {V : Type*} [Fintype V]

noncomputable def closer (G : SimpleGraph V) (u v : V) : ℕ :=
  (univ.filter (fun w => G.dist u w < G.dist v w)).card

noncomputable def contrib (G : SimpleGraph V) (u v : V) : ℕ :=
  ((closer G u v : ℤ) - (closer G v u : ℤ)).natAbs

theorem contrib_comm (G : SimpleGraph V) (u v : V) : contrib G u v = contrib G v u := by
  unfold contrib
  rw [← Int.natAbs_neg, neg_sub]

noncomputable def mostar (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨contrib G, contrib_comm G⟩ e

variable [DecidableEq V]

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

/-! ## Balls and transmissions on finite graphs -/

theorem testBit_lor' (a b i : ℕ) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  exact Nat.testBit_or a b i

theorem testBit_one_shiftLeft (v i : ℕ) : (Nat.shiftLeft 1 v).testBit i = decide (v = i) := by
  show (1 <<< v).testBit i = _
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

/-- `N X` is the neighbourhood of the vertex set `X` (bits `< n`) in `G`. -/
def NSpec {n : ℕ} (G : SimpleGraph (Fin n)) (N : ℕ → ℕ) : Prop :=
  ∀ X w, (N X).testBit w = true ↔
    ∃ (hw : w < n) (v : Fin n), X.testBit v = true ∧ G.Adj v ⟨w, hw⟩

/-- Ball of radius `k` around `s`. -/
def ballG (N : ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => Nat.shiftLeft 1 s
  | k+1 => Nat.lor (ballG N s k) (N (ballG N s k))

theorem walk_last_step {V : Type*} {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (k : ℕ)
    (hp : p.length = k + 1) : ∃ v, G.Adj v y ∧ ∃ q : G.Walk x v, q.length = k := by
  have hr : p.reverse.length = k + 1 := by rw [Walk.length_reverse]; exact hp
  generalize p.reverse = r at hr
  cases r with
  | nil => simp at hr
  | cons h q =>
    refine ⟨_, h.symm, q.reverse, ?_⟩
    rw [Walk.length_reverse]
    rw [Walk.length_cons] at hr
    omega

theorem ballG_spec {n : ℕ} (G : SimpleGraph (Fin n)) (N : ℕ → ℕ) (hN : NSpec G N)
    (s : Fin n) : ∀ k (w : Fin n), (ballG N s k).testBit w = true ↔
      ∃ p : G.Walk s w, p.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro w
    simp only [ballG, testBit_one_shiftLeft, decide_eq_true_eq, Nat.le_zero]
    constructor
    · intro h
      have : s = w := Fin.ext h
      subst this
      exact ⟨Walk.nil, rfl⟩
    · rintro ⟨p, hp⟩
      rw [p.eq_of_length_eq_zero hp]
  | succ k ih =>
    intro w
    simp only [ballG]
    rw [testBit_lor', Bool.or_eq_true, hN]
    constructor
    · rintro (h | ⟨hw, v, hv, hadj⟩)
      · obtain ⟨p, hp⟩ := (ih w).1 h
        exact ⟨p, by omega⟩
      · obtain ⟨p, hp⟩ := (ih v).1 hv
        refine ⟨p.concat hadj, ?_⟩
        rw [Walk.length_concat]
        omega
    · rintro ⟨p, hp⟩
      by_cases hk : p.length ≤ k
      · exact Or.inl ((ih w).2 ⟨p, hk⟩)
      · right
        obtain ⟨v, hvw, q, hq⟩ := walk_last_step p k (by omega)
        exact ⟨w.isLt, v, (ih v).2 ⟨q, hq.le⟩, hvw⟩

/-- On a connected graph, the ball of radius `k` is `{w | dist s w ≤ k}`. -/
theorem ballG_dist {n : ℕ} (G : SimpleGraph (Fin n)) (N : ℕ → ℕ) (hN : NSpec G N)
    (hc : G.Connected) (s w : Fin n) (k : ℕ) :
    (ballG N s k).testBit w = true ↔ G.dist s w ≤ k := by
  rw [ballG_spec G N hN s k w]
  constructor
  · rintro ⟨p, hp⟩
    exact (SimpleGraph.dist_le p).trans hp
  · intro h
    obtain ⟨p, hp⟩ := (hc s w).exists_walk_length_eq_dist
    exact ⟨p, hp ▸ h⟩

theorem ballG_high {n : ℕ} (G : SimpleGraph (Fin n)) (N : ℕ → ℕ) (hN : NSpec G N)
    (s : Fin n) : ∀ k i, n ≤ i → (ballG N s k).testBit i = false := by
  intro k
  induction k with
  | zero =>
    intro i hi
    simp only [ballG, testBit_one_shiftLeft]
    have : (s : ℕ) ≠ i := by have := s.isLt; omega
    simp [this]
  | succ k ih =>
    intro i hi
    simp only [ballG]
    rw [testBit_lor', ih i hi, Bool.false_or]
    cases h : (N (ballG N (↑s) k)).testBit i
    · rfl
    · obtain ⟨hw, -⟩ := (hN _ i).1 h
      omega

/-- Number of set bits below `k`. -/
def popN (X : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => Nat.add (popN X k) (cond (X.testBit k) 1 0)

theorem popN_eq_sum (X : ℕ) : ∀ k, popN X k = ∑ i ∈ range k, if X.testBit i then 1 else 0 := by
  intro k
  induction k with
  | zero => simp [popN]
  | succ k ih =>
    rw [sum_range_succ, ← ih]
    simp only [popN]
    cases X.testBit k <;> rfl

theorem popN_card (X n : ℕ) :
    popN X n = (univ.filter (fun w : Fin n => X.testBit w = true)).card := by
  rw [popN_eq_sum, card_filter, Fin.sum_univ_eq_sum_range (fun i => if X.testBit i = true then 1 else 0)]

/-- `Σ_k (n - |ball_k|)` from the ball `X`, stopping when `X` is everything (`ALL`). -/
def trG (N : ℕ → ℕ) (n ALL : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, X => cond (Nat.beq X ALL) 0 (Nat.add (Nat.sub n (popN X n)) (trG N n ALL k (Nat.lor X (N X))))

theorem dist_lt_card {n : ℕ} (G : SimpleGraph (Fin n)) (hc : G.Connected) (s w : Fin n) :
    G.dist s w < n := by
  obtain ⟨p, hp, hlen⟩ := hc.exists_path_of_dist s w
  have := hp.length_lt
  rw [Fintype.card_fin] at this
  omega

/-- The transmission computed from the ball of radius `j`, with fuel `f` (`j + f ≥ n`). -/
theorem trG_spec {n : ℕ} (G : SimpleGraph (Fin n)) (N : ℕ → ℕ) (hN : NSpec G N)
    (hc : G.Connected) (s : Fin n) (ALL : ℕ) (hALL : ∀ i, ALL.testBit i = decide (i < n)) :
    ∀ f j, n ≤ j + f → trG N n ALL f (ballG N s j) = ∑ w : Fin n, (G.dist s w - j) := by
  intro f
  induction f with
  | zero =>
    intro j hj
    simp only [trG]
    symm
    apply Finset.sum_eq_zero
    intro w _
    have := dist_lt_card G hc s w
    omega
  | succ f ih =>
    intro j hj
    simp only [trG]
    cases hb : Nat.beq (ballG N s j) ALL
    · simp only [cond_false]
      have h1 := ih (j + 1) (by omega)
      simp only [ballG] at h1
      rw [h1]
      have h2 : n - popN (ballG N (↑s) j) n =
          ∑ w : Fin n, if j < G.dist s w then 1 else 0 := by
        have hpc := popN_card (ballG N (↑s) j) n
        have hsplit := Finset.card_filter_add_card_filter_not
          (s := (univ : Finset (Fin n))) (fun w : Fin n => (ballG N (↑s) j).testBit w = true)
        rw [Finset.card_univ, Fintype.card_fin] at hsplit
        rw [Finset.sum_boole, Nat.cast_id]
        have : (univ.filter (fun w : Fin n => ¬ (ballG N (↑s) j).testBit w = true)) =
            univ.filter (fun w : Fin n => j < G.dist s w) := by
          ext w
          simp only [mem_filter, mem_univ, true_and, ballG_dist G N hN hc s w j]
          omega
        rw [← this]
        omega
      show Nat.add (n - popN (ballG N (↑s) j) n) _ = _
      rw [Nat.add_eq, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      split_ifs <;> omega
    · simp only [cond_true]
      have heq := Nat.eq_of_beq_eq_true hb
      symm
      apply Finset.sum_eq_zero
      intro w _
      have hw : (ballG N (↑s) j).testBit w = true := by rw [heq, hALL]; simp
      rw [ballG_dist G N hN hc s w j] at hw
      omega

/-- The transmission `Σ_w dist s w`, computed by bitmask BFS. -/
theorem trG_transmission {n : ℕ} (G : SimpleGraph (Fin n)) (N : ℕ → ℕ) (hN : NSpec G N)
    (hc : G.Connected) (s : Fin n) (ALL : ℕ) (hALL : ∀ i, ALL.testBit i = decide (i < n)) :
    trG N n ALL n (Nat.shiftLeft 1 s) = ∑ w : Fin n, G.dist s w := by
  have := trG_spec G N hN hc s ALL hALL n 0 (by omega)
  simpa [ballG] using this

/-! ## The column graph and its two colour classes -/

def bit (t v : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight t v) 1) 1

theorem bit_eq (t v : ℕ) : bit t v = t.testBit v := by
  have h1 : Nat.land (Nat.shiftRight t v) 1 = t / 2 ^ v % 2 := by
    show (t >>> v) &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  unfold bit
  rw [h1, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (t / 2 ^ v) with h | h <;> rw [h] <;> rfl

theorem testBit_land' (a b i : ℕ) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  exact Nat.testBit_and a b i

/-- Column `j` of the packed matrix `P` (`a` bits per column). -/
def col (a P j : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight P (Nat.mul a j)) (Nat.sub (Nat.shiftLeft 1 a) 1)

theorem col_testBit_lt {a P j i : ℕ} (h : (col a P j).testBit i = true) : i < a := by
  unfold col at h
  rw [testBit_land'] at h
  have h2 : Nat.sub (Nat.shiftLeft 1 a) 1 = 2 ^ a - 1 := by
    show 1 <<< a - 1 = _
    rw [Nat.one_shiftLeft]
  rw [h2, Nat.testBit_two_pow_sub_one] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- Column graph on `Fin (a + b)`: `A = [0, a)`, B-vertex `j` is `a + j`, adjacent to the
A-vertices in column `j`. -/
def cadj (a P u v : ℕ) : Prop :=
  (u < a ∧ a ≤ v ∧ (col a P (v - a)).testBit u = true) ∨
    (v < a ∧ a ≤ u ∧ (col a P (u - a)).testBit v = true)

def colGraph (a b P : ℕ) : SimpleGraph (Fin (a + b)) where
  Adj u v := cadj a P u v
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun u h => by rcases h with h | h <;> omega⟩

instance colGraph_decAdj (a b P : ℕ) : DecidableRel (colGraph a b P).Adj :=
  fun u v => by unfold colGraph cadj; exact inferInstance

/-- Neighbourhood of the vertex set `X`, scanning the columns `j < k`. -/
def nbS (a P X : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => Nat.lor (nbS a P X j)
      (Nat.lor (cond (bit X (Nat.add a j)) (col a P j) 0)
        (cond (Nat.beq (Nat.land (col a P j) X) 0) 0 (Nat.shiftLeft 1 (Nat.add a j))))

theorem nbS_testBit (a P X : ℕ) : ∀ k w, (nbS a P X k).testBit w = true ↔
    ∃ j < k, (X.testBit (a + j) = true ∧ (col a P j).testBit w = true) ∨
      ((∃ i, (col a P j).testBit i = true ∧ X.testBit i = true) ∧ w = a + j) := by
  intro k
  induction k with
  | zero => intro w; simp [nbS]
  | succ k ih =>
    intro w
    simp only [nbS]
    rw [testBit_lor', testBit_lor', Bool.or_eq_true, Bool.or_eq_true, ih w]
    have hA : (cond (bit X (Nat.add a k)) (col a P k) 0).testBit w = true ↔
        X.testBit (a + k) = true ∧ (col a P k).testBit w = true := by
      rw [bit_eq]
      cases X.testBit (Nat.add a k) <;> simp
    have hB : (cond (Nat.beq (Nat.land (col a P k) X) 0) 0
        (Nat.shiftLeft 1 (Nat.add a k))).testBit w = true ↔
        (∃ i, (col a P k).testBit i = true ∧ X.testBit i = true) ∧ w = a + k := by
      cases hz : Nat.beq (Nat.land (col a P k) X) 0
      · simp only [cond_false, testBit_one_shiftLeft, decide_eq_true_eq]
        have hne : Nat.land (col a P k) X ≠ 0 := by
          intro h0
          rw [h0] at hz
          exact absurd hz (by decide)
        obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
        rw [testBit_land', Bool.and_eq_true] at hi
        constructor
        · intro h; exact ⟨⟨i, hi⟩, by rw [← h]; rfl⟩
        · intro h; rw [h.2]; rfl
      · simp only [cond_true, Nat.zero_testBit, Bool.false_eq_true, false_iff]
        have h0 := Nat.eq_of_beq_eq_true hz
        rintro ⟨⟨i, hi1, hi2⟩, -⟩
        have : (Nat.land (col a P k) X).testBit i = true := by
          rw [testBit_land', hi1, hi2]; rfl
        rw [h0, Nat.zero_testBit] at this
        exact absurd this (by decide)
    rw [hA, hB]
    constructor
    · rintro ((⟨j, hj, h⟩) | h | h)
      · exact ⟨j, by omega, h⟩
      · exact ⟨k, by omega, Or.inl h⟩
      · exact ⟨k, by omega, Or.inr h⟩
    · rintro ⟨j, hj, h⟩
      by_cases hjk : j = k
      · subst hjk
        rcases h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · exact Or.inl ⟨j, by omega, h⟩

/-- `nbS` computes neighbourhoods in the column graph. -/
theorem nbS_spec (a b P X w : ℕ) : (nbS a P X b).testBit w = true ↔
    ∃ (hw : w < a + b) (v : Fin (a + b)), X.testBit v = true ∧
      (colGraph a b P).Adj v ⟨w, hw⟩ := by
  rw [nbS_testBit]
  constructor
  · rintro ⟨j, hj, (⟨hX, hc⟩ | ⟨⟨i, hci, hXi⟩, hw⟩)⟩
    · have hwa := col_testBit_lt hc
      refine ⟨by omega, ⟨a + j, by omega⟩, hX, Or.inr ⟨hwa, by simp, ?_⟩⟩
      simpa using hc
    · have hia := col_testBit_lt hci
      subst hw
      refine ⟨by omega, ⟨i, by omega⟩, hXi, Or.inl ⟨hia, by simp, ?_⟩⟩
      simpa using hci
  · rintro ⟨hw, v, hXv, hadj⟩
    rcases hadj with ⟨hv, hw2, hc⟩ | ⟨hw2, hv, hc⟩
    · refine ⟨w - a, by simp at hw2 ⊢; omega, Or.inr ⟨⟨v, hc, hXv⟩, by simp at hw2 ⊢; omega⟩⟩
    · refine ⟨v - a, by have := v.isLt; omega, Or.inl ⟨?_, hc⟩⟩
      have : a + (↑v - a) = ↑v := by omega
      rw [this]
      exact hXv

/-! Transmissions in bipartite graphs. -/

/-- Across an edge of a connected bipartite graph, distances to any `w` differ by exactly 1. -/
theorem dist_adj_cases {V : Type*} {G : SimpleGraph V} (hc : G.Connected) (c : G.Coloring Bool)
    {u v : V} (h : G.Adj u v) (w : V) :
    G.dist u w + 1 = G.dist v w ∨ G.dist v w + 1 = G.dist u w := by
  have h1 : G.dist u w ≤ G.dist u v + G.dist v w := hc.dist_triangle
  have h2 : G.dist v w ≤ G.dist v u + G.dist u w := hc.dist_triangle
  have huv : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
  have hvu : G.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h.symm
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u w
  obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist v w
  have e1 := c.even_length_iff_congr p
  have e2 := c.even_length_iff_congr q
  have cv : c u ≠ c v := c.valid h
  rw [hp, Nat.even_iff] at e1
  rw [hq, Nat.even_iff] at e2
  have hpar : G.dist u w % 2 ≠ G.dist v w % 2 := by
    intro heq
    revert e1 e2 cv
    cases c u <;> cases c v <;> cases c w <;> simp <;> omega
  omega

variable {V : Type*} [Fintype V]

noncomputable def trans (G : SimpleGraph V) (u : V) : ℕ := ∑ w, G.dist u w

theorem closer_add_closer {G : SimpleGraph V} (hc : G.Connected) (c : G.Coloring Bool)
    {u v : V} (h : G.Adj u v) : closer G u v + closer G v u = Fintype.card V := by
  unfold closer
  rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not
    (s := univ) (fun w => G.dist u w < G.dist v w)]
  congr 2
  ext w
  simp only [mem_filter, mem_univ, true_and]
  rcases dist_adj_cases hc c h w with h' | h' <;> omega

/-- `n_u - n_v = Tr v - Tr u` across an edge. -/
theorem closer_sub_closer {G : SimpleGraph V} (hc : G.Connected) (c : G.Coloring Bool)
    {u v : V} (h : G.Adj u v) :
    (closer G u v : ℤ) - closer G v u = (trans G v : ℤ) - trans G u := by
  unfold closer trans
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rcases dist_adj_cases hc c h w with h' | h'
  · rw [if_pos (by omega), if_neg (by omega)]; push_cast; omega
  · rw [if_neg (by omega), if_pos (by omega)]; push_cast; omega

theorem adj_AA (a b P : ℕ) (i i' : Fin a) :
    ¬ (colGraph a b P).Adj (Fin.castAdd b i) (Fin.castAdd b i') := by
  rintro (h | h) <;> simp at h <;> omega

theorem adj_BB (a b P : ℕ) (j j' : Fin b) :
    ¬ (colGraph a b P).Adj (Fin.natAdd a j) (Fin.natAdd a j') := by
  rintro (h | h) <;> simp at h

theorem adj_AB (a b P : ℕ) (i : Fin a) (j : Fin b) :
    (colGraph a b P).Adj (Fin.castAdd b i) (Fin.natAdd a j) ↔ (col a P j).testBit i = true := by
  show cadj a P _ _ ↔ _
  unfold cadj
  simp only [Fin.val_castAdd, Fin.val_natAdd, Nat.add_sub_cancel_left]
  constructor
  · rintro (⟨-, -, h⟩ | ⟨h, -, -⟩)
    · exact h
    · omega
  · intro h; exact Or.inl ⟨i.isLt, by omega, h⟩

theorem adj_BA (a b P : ℕ) (i : Fin a) (j : Fin b) :
    (colGraph a b P).Adj (Fin.natAdd a j) (Fin.castAdd b i) ↔ (col a P j).testBit i = true := by
  rw [SimpleGraph.adj_comm, adj_AB]

/-- `Mo(colGraph) = Σ_{i < a, j < b, bit i of column j} contrib(i, a + j)`. -/
theorem mostar_colGraph (a b P : ℕ) :
    mostar (colGraph a b P) = ∑ i : Fin a, ∑ j : Fin b,
      if (col a P j).testBit i = true then
        contrib (colGraph a b P) (Fin.castAdd b i) (Fin.natAdd a j) else 0 := by
  have h2 := two_mul_mostar (colGraph a b P)
  rw [Fin.sum_univ_add] at h2
  simp only [Fin.sum_univ_add] at h2
  simp only [adj_AA, adj_BB, adj_AB, adj_BA, if_false, Finset.sum_const_zero, add_zero,
    zero_add] at h2
  have h3 : (∑ j : Fin b, ∑ i : Fin a, if (col a P j).testBit i = true then
      contrib (colGraph a b P) (Fin.natAdd a j) (Fin.castAdd b i) else 0) =
      ∑ i : Fin a, ∑ j : Fin b, if (col a P j).testBit i = true then
        contrib (colGraph a b P) (Fin.castAdd b i) (Fin.natAdd a j) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [contrib_comm]
  rw [h3] at h2
  omega

def colColoring (a b P : ℕ) : (colGraph a b P).Coloring Bool :=
  Coloring.mk (fun v => decide (v.val < a)) (by
    intro u v h
    rcases h with ⟨hu, hv, -⟩ | ⟨hv, hu, -⟩
    · simp [hu, Nat.not_lt.mpr hv]
    · simp [hv, Nat.not_lt.mpr hu])

/-! ## The evaluator used in the finite checks -/

def absDiff (x y : ℕ) : ℕ := Nat.add (Nat.sub x y) (Nat.sub y x)

/-- Entry `x` occupies four bits at offset `4 * x`. -/
def popTab : ℕ := 795320469140779202151311016850927101913255280182790525201294867422336819127175727964858858868449172298169574566281489108691357223038644778497810866952147701804589590396389770875589977451052260561034806444787142958072004597530252092896352437902799601956141859851503119091676746352746550687330292888876454918785394198835809320806346716232633807922613264593511505629312203884784484454143995808451373266902814825262898765771124733019108979145611980473187630451835696453671368350824742366435900606539841079746216341031001033329164869039865179590262928548878882530409767126429936277824215245485767127750013705132987727435552572199550454882849386408902043108137075695552079547352912612471369082129526290177380719779579939905991771751746912452105102234384968138274994599026993899725506684339066346642132891811896714239191907132136284553692341082589807273787217158375049971073684241500918136417161058307391125818667862778863944455127518023434653837008293844840411045584270209116643760070053488634269708702954610557761874411534979488403638615916831763785679227762048929608516411097360814280903933542963372288932792429872403327411718928571739939842974575316440098188305713751047737500338906702926882946870404176134607485236478058021375675767483821827507271557405875255480585410240923350553426200516368122635136630391519342006695245620025668338972754381933810142786225533326103954354199204160000795216749198654753640598362266134352054632539240812937564362260783167343080686121469945907914711416320669422358258894213020568996952713338179327322506096496727675941051007800733360738807560919339040307930712470143564401040809113158401991568777029812055436371308538123689594148197900557717862944465827940172646486562529572109792881747814136071631987888038045792628010262264786237716230660903506073284625285026447191441775671239123753083788929774911180089968233116254362469645509636691811181216062413445353272600035987569741080180492380197411646325249302164390316093937489108374937307698136899982600895299957803150987367338036420037171652704791300661986600758032854865931293789212714426402424602492990958849737660665655254663320394476514371435641176048601915585653573488237026850933905421922665211930601841700204114676254080915982836353898427864194587277656310026539173699060841882894585330622493902478470638046010078334750569453627009927105675949960040076826587879246703706152030127851377160089716319207845613707170039654471293391757644879091139796606774841231133307312667257716416784

def pop (x : ℕ) : ℕ := Nat.land (Nat.shiftRight popTab (Nat.mul 4 x)) 15

/-- `Σ_k (n - |ball_k|)` from the ball `X`, with fuel. -/
def trGo (a b P ALL : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, X => cond (Nat.beq X ALL) 0
      (Nat.add (Nat.sub (Nat.add a b) (pop X)) (trGo a b P ALL k (Nat.lor X (nbS a P X b))))

def reach (a b P : ℕ) : ℕ → ℕ → ℕ
  | 0, X => X
  | k+1, X => reach a b P k (Nat.lor X (nbS a P X b))

def allMask (n : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 n) 1

def tr (a b P s : ℕ) : ℕ := trGo a b P (allMask (Nat.add a b)) (Nat.add a b) (Nat.shiftLeft 1 s)

def trTab (a b P : ℕ) : ℕ → ℕ
  | 0 => 0
  | u+1 => Nat.lor (trTab a b P u) (Nat.shiftLeft (tr a b P u) (Nat.mul 8 u))

def getT (T u : ℕ) : ℕ := Nat.land (Nat.shiftRight T (Nat.mul 8 u)) 255

def edgeJ (a P T j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => Nat.add (edgeJ a P T j i)
      (cond (bit (col a P j) i) (absDiff (getT T i) (getT T (Nat.add a j))) 0)

def moT (a P T : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => Nat.add (moT a P T j) (edgeJ a P T j a)

def connB (a b P : ℕ) : Bool :=
  Nat.beq (reach a b P (Nat.add a b) 1) (allMask (Nat.add a b))

def graphOK2 (a b target P : ℕ) : Bool :=
  !(connB a b P) || !(Nat.beq (moT a P (trTab a b P (Nat.add a b)) b) target)

/-! ## Population counts -/

/- Split the eleven bits into two blocks to keep the kernel check shallow. -/
set_option maxHeartbeats 0 in
theorem pop_table : ∀ i : Fin 32, ∀ j : Fin 64,
    pop (64 * i.val + j.val) = popN (64 * i.val + j.val) 11 := by
  decide +kernel

theorem pop_eq_popN {X n : ℕ} (hn : n ≤ 11) (hx : X < 2 ^ n) : pop X = popN X n := by
  have h : X < 2048 := hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have ht := pop_table ⟨X / 64, by omega⟩ ⟨X % 64, by omega⟩
  simp only [Nat.div_add_mod] at ht
  rw [ht]
  suffices ∀ k, n ≤ k → popN X k = popN X n from this 11 hn
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [popN, ih, Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hk))]
    rfl

theorem allMask_spec (n i : ℕ) : (allMask n).testBit i = decide (i < n) := by
  change (1 <<< n - 1).testBit i = _
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

/-- The lookup table is exact on every ball encountered by the evaluator. -/
theorem trGo_eq_trG {a b P : ℕ} (hn : a + b ≤ 11) (s : Fin (a + b)) (M : ℕ) :
    ∀ f j, trGo a b P M f (ballG (fun X => nbS a P X b) s j) =
      trG (fun X => nbS a P X b) (a + b) M f (ballG (fun X => nbS a P X b) s j) := by
  intro f
  induction f with
  | zero => intro j; rfl
  | succ f ih =>
    intro j
    have hx := Nat.lt_pow_two_of_testBit _
      (ballG_high (colGraph a b P) (fun X => nbS a P X b) (nbS_spec a b P) s j)
    have step := ih (j + 1)
    rw [ballG] at step
    rw [trGo, trG, pop_eq_popN hn hx, step]
    rfl

theorem tr_eq_trans {a b P : ℕ} (hn : a + b ≤ 11) (hc : (colGraph a b P).Connected)
    (s : Fin (a + b)) : tr a b P s = trans (colGraph a b P) s := by
  exact (trGo_eq_trG (P := P) hn s (allMask (a + b)) (a + b) 0).trans
    (trG_transmission _ (fun X => nbS a P X b) (nbS_spec a b P) hc s _ (allMask_spec _))

/-! ## Packing the transmissions -/

/-- Pack the columns `f 0, ..., f (k-1)` (`a` bits each). -/
def pack (a : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => Nat.lor (pack a f k) (Nat.shiftLeft (f k) (Nat.mul a k))

theorem testBit_pack (a : ℕ) (f : ℕ → ℕ) (t : ℕ) : ∀ k, (pack a f k).testBit t = true ↔
    ∃ j < k, a * j ≤ t ∧ (f j).testBit (t - a * j) = true := by
  intro k
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    simp only [pack]
    rw [testBit_lor', Bool.or_eq_true, ih]
    have h2 : (Nat.shiftLeft (f k) (Nat.mul a k)).testBit t = true ↔
        a * k ≤ t ∧ (f k).testBit (t - a * k) = true := by
      show (f k <<< (a * k)).testBit t = true ↔ _
      rw [Nat.testBit_shiftLeft]
      simp
    rw [h2]
    constructor
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j, by omega, h⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      by_cases hjk : j = k
      · subst hjk; exact Or.inr h
      · exact Or.inl ⟨j, by omega, h⟩

theorem col_pack (a : ℕ) (f : ℕ → ℕ) (hf : ∀ j, f j < 2 ^ a) (k j : ℕ) (hj : j < k) :
    col a (pack a f k) j = f j := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold col
  rw [testBit_land']
  have h2 : Nat.sub (Nat.shiftLeft 1 a) 1 = 2 ^ a - 1 := by
    show 1 <<< a - 1 = _
    rw [Nat.one_shiftLeft]
  rw [h2, Nat.testBit_two_pow_sub_one]
  have h3 : (Nat.shiftRight (pack a f k) (Nat.mul a j)).testBit i =
      (pack a f k).testBit (a * j + i) := by
    show ((pack a f k) >>> (a * j)).testBit i = _
    rw [Nat.testBit_shiftRight]
  rw [h3]
  by_cases hi : i < a
  · rw [decide_eq_true hi, Bool.and_true]
    cases hb : (f j).testBit i
    · cases hp : (pack a f k).testBit (a * j + i)
      · rfl
      · obtain ⟨j', _, hle, hbit⟩ := (testBit_pack a f (a * j + i) k).1 hp
        exfalso
        rcases lt_trichotomy j' j with hlt | heq | hgt
        · have hge : a ≤ a * j + i - a * j' := by
            have : a * (j' + 1) ≤ a * j := Nat.mul_le_mul_left a hlt
            rw [Nat.mul_succ] at this
            omega
          have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf j') (Nat.pow_le_pow_right
            (by norm_num) hge))
          rw [this] at hbit
          exact absurd hbit (by decide)
        · subst heq
          rw [show a * j' + i - a * j' = i by omega, hb] at hbit
          exact absurd hbit (by decide)
        · have : a * (j + 1) ≤ a * j' := Nat.mul_le_mul_left a hgt
          rw [Nat.mul_succ] at this
          omega
    · exact (testBit_pack a f (a * j + i) k).2 ⟨j, hj, by omega, by
        rw [show a * j + i - a * j = i by omega]; exact hb⟩
  · rw [decide_eq_false hi, Bool.and_false]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf j) (Nat.pow_le_pow_right
      (by norm_num) (by omega)))).symm

theorem trGo_le (a b P M : ℕ) : ∀ f X, trGo a b P M f X ≤ f * (a + b) := by
  intro f
  induction f with
  | zero => intro X; simp [trGo]
  | succ f ih =>
    intro X
    rw [trGo, Nat.succ_mul]
    cases Nat.beq X M
    · simp only [cond_false, Nat.add_eq, Nat.sub_eq]
      have := ih (Nat.lor X (nbS a P X b))
      omega
    · exact Nat.zero_le _

/-- Even with a nonvertex as the initial bit, each run contributes at most 121. -/
theorem tr_lt {a b : ℕ} (hn : a + b ≤ 11) (P s : ℕ) : tr a b P s < 2 ^ 8 := by
  exact lt_of_le_of_lt ((trGo_le a b P (allMask (a + b)) (a + b) (Nat.shiftLeft 1 s)).trans
    (Nat.mul_le_mul hn hn)) (by decide)

theorem trTab_eq_pack (a b P k : ℕ) : trTab a b P k = pack 8 (tr a b P) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [trTab, pack, ih]

theorem getT_trTab {a b : ℕ} (hn : a + b ≤ 11) (P : ℕ) (s : Fin (a + b)) :
    getT (trTab a b P (a + b)) s = tr a b P s := by
  rw [trTab_eq_pack]
  exact col_pack 8 (tr a b P) (tr_lt hn P) (a + b) s s.isLt

/-! ## Summing the edge terms -/

theorem contrib_eq_absDiff {G : SimpleGraph V} (hc : G.Connected) (c : G.Coloring Bool)
    {u v : V} (h : G.Adj u v) :
    contrib G u v = absDiff (trans G u) (trans G v) := by
  rw [contrib, closer_sub_closer hc c h]
  change _ = (trans G u - trans G v) + (trans G v - trans G u)
  omega

theorem edgeJ_sum (a P T j k : ℕ) :
    edgeJ a P T j k = ∑ i : Fin k, if (col a P j).testBit i = true then
      absDiff (getT T i) (getT T (a + j)) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if (col a P j).testBit i = true then
    absDiff (getT T i) (getT T (a + j)) else 0)]
  induction k with
  | zero => simp [edgeJ]
  | succ k ih =>
    rw [edgeJ, sum_range_succ, ih, bit_eq]
    cases (col a P j).testBit k <;> rfl

theorem moT_sum (a P T b : ℕ) : moT a P T b = ∑ j : Fin b, edgeJ a P T j a := by
  rw [Fin.sum_univ_eq_sum_range (fun j => edgeJ a P T j a)]
  induction b with
  | zero => simp [moT]
  | succ b ih => rw [moT, sum_range_succ, ih, Nat.add_eq]

/-- The fast evaluator gives the Mostar index for every connected column graph
on at most eleven vertices. The columns need no ordering or degree restrictions. -/
theorem mostar_eq_moT {a b P : ℕ} (hn : a + b ≤ 11) (hc : (colGraph a b P).Connected) :
    mostar (colGraph a b P) = moT a P (trTab a b P (a + b)) b := by
  have hT (s : Fin (a + b)) : getT (trTab a b P (a + b)) s = trans (colGraph a b P) s :=
    (getT_trTab hn P s).trans (tr_eq_trans hn hc s)
  rw [mostar_colGraph, sum_comm, moT_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [edgeJ_sum]
  refine sum_congr rfl (fun i _ => ?_)
  split_ifs with h
  · rw [contrib_eq_absDiff hc (colColoring a b P) ((adj_AB a b P i j).2 h),
        ← hT, ← hT]
    rfl
  · rfl

/-! ## The connectivity guard in the finite checks -/

theorem reach_ball (a b P : ℕ) :
    ∀ f j, reach a b P f (ballG (fun X => nbS a P X b) 0 j) =
      ballG (fun X => nbS a P X b) 0 (j + f) := by
  intro f
  induction f with
  | zero => intro j; rfl
  | succ f ih =>
    intro j
    rw [reach, show j + (f + 1) = j + 1 + f by omega]
    exact ih (j + 1)

/-- The guard detects connectivity, including the case of an empty vertex set. -/
theorem connB_iff (a b P : ℕ) : connB a b P = true ↔ (colGraph a b P).Connected := by
  by_cases hn : 0 < a + b
  · let s : Fin (a + b) := ⟨0, hn⟩
    let N := fun X => nbS a P X b
    have hN : NSpec (colGraph a b P) N := nbS_spec a b P
    have hr : reach a b P (a + b) 1 = ballG N s (a + b) := by
      have h := reach_ball a b P (a + b) 0
      rw [zero_add] at h
      exact h
    rw [connB, Nat.beq_eq, Nat.add_eq, hr]
    constructor
    · intro h
      have hs (w : Fin (a + b)) : (colGraph a b P).Reachable s w := by
        have hw : (ballG N s (a + b)).testBit w = true := by
          rw [h, allMask_spec, decide_eq_true w.isLt]
        obtain ⟨p, -⟩ := (ballG_spec _ N hN s _ w).mp hw
        exact ⟨p⟩
      exact (connected_iff_exists_forall_reachable _).2 ⟨s, hs⟩
    · intro hc
      apply Nat.eq_of_testBit_eq
      intro i
      rw [allMask_spec]
      by_cases hi : i < a + b
      · rw [decide_eq_true hi]
        exact (ballG_dist _ N hN hc s ⟨i, hi⟩ _).mpr (dist_lt_card _ hc s ⟨i, hi⟩).le
      · rw [decide_eq_false hi]
        exact ballG_high _ N hN s _ i (by omega)
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst a b
    constructor
    · intro h
      change false = true at h
      contradiction
    · intro hc
      obtain ⟨w⟩ := hc.nonempty
      exact Fin.elim0 w

/-- A successful check on a connected graph excludes precisely the requested target. -/
theorem graphOK2_iff {a b P : ℕ} (hn : a + b ≤ 11) (hc : (colGraph a b P).Connected)
    (target : ℕ) :
    graphOK2 a b target P = true ↔ mostar (colGraph a b P) ≠ target := by
  rw [graphOK2, (connB_iff a b P).mpr hc, mostar_eq_moT hn hc]
  change (!Nat.beq (moT a P (trTab a b P (a + b)) b) target) = true ↔ _
  rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]

end MostarBip

/-!
Reduction for Problem 6 of arXiv:2312.13083v1.

An odd Mostar index forces both the order and the number of edges to be odd.
A pendant edge gives a stronger lower bound. Together with the degree sum on
each side these bounds restrict index 13 to ten cases.
-/

namespace MostarBip

open SimpleGraph Finset

section OddIndex

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

noncomputable def edgeTerm (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨contrib G, contrib_comm G⟩ e

theorem term_mod_two (hc : G.Connected) (c : G.Coloring Bool)
    (e : Sym2 V) (he : e ∈ G.edgeFinset) : edgeTerm G e % 2 = Fintype.card V % 2 := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have h : G.Adj u v := mem_edgeFinset.mp he
    have := closer_add_closer hc c h
    change contrib G u v % 2 = _
    unfold contrib
    omega

theorem mostar_mod_two (hc : G.Connected) (c : G.Coloring Bool) :
    mostar G % 2 = (#G.edgeFinset * Fintype.card V) % 2 := by
  change (∑ e ∈ G.edgeFinset, edgeTerm G e) % 2 = _
  rw [sum_nat_mod, sum_congr rfl (term_mod_two hc c), sum_const, smul_eq_mul,
    Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem term_pos (hc : G.Connected) (c : G.Coloring Bool) (hn : Fintype.card V % 2 = 1)
    (e : Sym2 V) (he : e ∈ G.edgeFinset) : 1 ≤ edgeTerm G e := by
  have := term_mod_two hc c e he
  omega

theorem edges_le_mostar (hc : G.Connected) (c : G.Coloring Bool)
    (hn : Fintype.card V % 2 = 1) : #G.edgeFinset ≤ mostar G := by
  calc
    _ = ∑ _e ∈ G.edgeFinset, 1 := by simp
    _ ≤ _ := sum_le_sum (term_pos hc c hn)

theorem odd_index_bounds (hc : G.Connected) (c : G.Coloring Bool)
    (hp : mostar G % 2 = 1) :
    Fintype.card V % 2 = 1 ∧ #G.edgeFinset % 2 = 1 ∧
      Fintype.card V ≤ #G.edgeFinset ∧ #G.edgeFinset ≤ mostar G := by
  rw [mostar_mod_two hc c, Nat.mul_mod] at hp
  have hn : Fintype.card V % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (Fintype.card V) with h | h
    · simp [h] at hp
    · exact h
  rw [hn, mul_one, Nat.mod_mod] at hp
  have h := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at h
  exact ⟨hn, hp, by omega, edges_le_mostar hc c hn⟩

/-- All shortest walks from a leaf to a different vertex begin with its unique edge. -/
theorem closer_leaf (hc : G.Connected) {u v : V} (hu : G.degree u = 1) (h : G.Adj u v) :
    closer G u v = 1 := by
  classical
  suffices univ.filter (fun w => G.dist u w < G.dist v w) = {u} by
    rw [closer, this, card_singleton]
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro hw
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u w
    cases p with
    | nil => rfl
    | @cons x y z hxy q =>
      have hy : y = v := (degree_eq_one_iff_existsUnique_adj.mp hu).unique hxy h
      subst y
      have := SimpleGraph.dist_le q
      rw [Walk.length_cons] at hp
      omega
  · rintro rfl
    rw [SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr h.symm]
    decide

theorem leaf_contrib (hc : G.Connected) (c : G.Coloring Bool) {u v : V}
    (hu : G.degree u = 1) (h : G.Adj u v) : contrib G u v = Fintype.card V - 2 := by
  have h1 := closer_leaf hc hu h
  have h2 := closer_add_closer hc c h
  have h3 := G.degree_lt_card_verts u
  unfold contrib
  omega

theorem leaf_bound (hc : G.Connected) (c : G.Coloring Bool) (hn : Fintype.card V % 2 = 1)
    {u : V} (hu : G.degree u = 1) :
    Fintype.card V + #G.edgeFinset ≤ mostar G + 3 := by
  classical
  obtain ⟨v, h, -⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
  have he : s(u, v) ∈ G.edgeFinset := mem_edgeFinset.mpr h
  have hsum : #(G.edgeFinset.erase s(u, v)) ≤
      ∑ e ∈ G.edgeFinset.erase s(u, v), edgeTerm G e := by
    simpa using sum_le_sum (s := G.edgeFinset.erase s(u, v)) (f := fun _ => 1)
      (g := edgeTerm G) (fun e he' => term_pos hc c hn e (mem_of_mem_erase he'))
  have heq := sum_erase_add _ (edgeTerm G) he
  change _ + contrib G u v = mostar G at heq
  rw [leaf_contrib hc c hu h] at heq
  rw [card_erase_of_mem he] at hsum
  omega

end OddIndex

section Sides

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

def sideA (c : G.Coloring Bool) := Fintype.card {v // c v = false}
def sideB (c : G.Coloring Bool) := Fintype.card {v // ¬ c v = false}

theorem sides_add (c : G.Coloring Bool) : sideA c + sideB c = Fintype.card V := by
  rw [sideA, sideB, Fintype.card_subtype_compl,
    Nat.add_sub_of_le (Fintype.card_subtype_le _)]

theorem orient (c : G.Coloring Bool) : ∃ d : G.Coloring Bool, sideA d ≤ sideB d := by
  by_cases h : sideA c ≤ sideB c
  · exact ⟨c, h⟩
  let d : G.Coloring Bool := Coloring.mk (fun v => !(c v)) (by
    intro v w hvw
    simpa using c.valid hvw)
  have hd : sideA d = sideB c := by
    rw [sideA, sideB, Fintype.card_subtype, Fintype.card_subtype]
    congr 1
    ext v
    change _ ∈ univ.filter (fun x => (!c x) = false) ↔ _
    simp
  have hc := sides_add c
  have hd' := sides_add d
  exact ⟨d, by omega⟩

theorem sides_bip (c : G.Coloring Bool) :
    G.IsBipartiteWith (↑(univ.filter (fun v => c v = false)))
      (↑(univ.filter (fun v => ¬ c v = false))) where
  disjoint := by
    refine Set.disjoint_left.mpr ?_
    simp
  mem_of_adj := by
    intro v w hvw
    have h := c.valid hvw
    simp only [mem_coe, mem_filter, mem_univ, true_and]
    cases hv : c v <;> cases hw : c w <;> simp_all

variable [DecidableRel G.Adj]

theorem side_bounds (c : G.Coloring Bool) {k : ℕ} (hk : ∀ v, k ≤ G.degree v) :
    k * sideA c ≤ #G.edgeFinset ∧ k * sideB c ≤ #G.edgeFinset ∧
      #G.edgeFinset ≤ sideA c * sideB c := by
  have h := sides_bip c
  rw [sideA, sideB, Fintype.card_subtype, Fintype.card_subtype]
  refine ⟨?_, ?_, ?_⟩
  · rw [← isBipartiteWith_sum_degrees_eq_card_edges h, mul_comm,
        ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun v _ => hk v)
  · rw [← isBipartiteWith_sum_degrees_eq_card_edges' h, mul_comm,
        ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun v _ => hk v)
  · rw [← isBipartiteWith_sum_degrees_eq_card_edges h,
        ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun _ hv => isBipartiteWith_degree_le h hv)

theorem two_sides_gap (c : G.Coloring Bool) (hm : #G.edgeFinset % 2 = 1)
    (hn : Fintype.card V % 2 = 1) (hd : ∀ v, 2 ≤ G.degree v) : Fintype.card V + 2 ≤ #G.edgeFinset := by
  obtain ⟨ha, hb, -⟩ := side_bounds c hd
  have := sides_add c
  omega

theorem degree_one_lower (hc : G.Connected) (hm : #G.edgeFinset % 2 = 1) :
    ∀ v, 1 ≤ G.degree v := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < #G.edgeFinset by omega)
  induction e using Sym2.inductionOn with
  | _ u v =>
    have h : G.Adj u v := mem_edgeFinset.mp he
    let _ : Nontrivial V := ⟨u, v, h.ne⟩
    exact fun w => hc.preconnected.degree_pos_of_nontrivial w

theorem degree_two_lower (hc : G.Connected) (c : G.Coloring Bool)
    (hp : mostar G % 2 = 1) (hlarge : mostar G + 3 < Fintype.card V + #G.edgeFinset) :
    ∀ v, 2 ≤ G.degree v := by
  obtain ⟨hn, hm, -, -⟩ := odd_index_bounds hc c hp
  intro v
  have hv := degree_one_lower hc hm v
  by_contra h
  exact hlarge.not_ge (leaf_bound hc c hn (u := v) (by omega))

end Sides

/-- The indices are the two side sizes, edge count and lower bound on all degrees. -/
def Cell13 (a b m lo : ℕ) : Prop :=
  (a = 5 ∧ b = 6 ∧ m = 13 ∧ lo = 2) ∨
  (a = 4 ∧ b = 5 ∧ (m = 13 ∨ m = 11) ∧ lo = 2) ∨
  (a = 3 ∧ b = 6 ∧ m = 13 ∧ lo = 2) ∨
  (a = 3 ∧ b = 4 ∧ (m = 7 ∨ m = 9 ∨ m = 11) ∧ lo = 1) ∨
  (a = 2 ∧ b = 5 ∧ (m = 7 ∨ m = 9) ∧ lo = 1) ∨
  (a = 2 ∧ b = 3 ∧ m = 5 ∧ lo = 1)

theorem Cell13.size {a b m lo : ℕ} (h : Cell13 a b m lo) : a + b ≤ 11 := by
  unfold Cell13 at h
  omega

/-- Only the smaller side needs a case split to make the product bound linear. -/
theorem cell_arithmetic {a b m : ℕ} (hab : a ≤ b) (hn : (a + b) % 2 = 1)
    (hm : m % 2 = 1) (hl : a + b ≤ m) (hu : m ≤ 13) (hprod : m ≤ a * b)
    (hleaf : 16 < a + b + m → 2 * b ≤ m) :
    Cell13 a b m (if 9 ≤ a + b then 2 else 1) := by
  have ha : a ≤ 6 := by omega
  interval_cases a <;> simp [Cell13] <;> omega

section Reduction

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The same bounds exclude the three small odd values without enumeration. -/
theorem odd_index_ge_seven (hc : G.Connected) (c : G.Coloring Bool)
    (hp : mostar G % 2 = 1) : 7 ≤ mostar G := by
  obtain ⟨d, hd⟩ := orient c
  obtain ⟨hn, hm, hl, hu⟩ := odd_index_bounds hc d hp
  have hs := sides_add d
  have hprod := (side_bounds d (degree_one_lower hc hm)).2.2
  have ha : 2 ≤ sideA d := by
    by_contra! h
    have h' := (Nat.mul_le_mul_right (sideB d) (show sideA d ≤ 1 by omega))
    rw [one_mul] at h'
    have hpos : sideA d ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hprod
      omega
    omega
  by_contra! h
  have h2 := degree_two_lower hc d hp (by omega)
  have := two_sides_gap d hm hn h2
  omega

theorem ten_cells (hc : G.Connected) (c : G.Coloring Bool) (h13 : mostar G = 13) :
    ∃ (d : G.Coloring Bool) (lo : ℕ), Cell13 (sideA d) (sideB d) #G.edgeFinset lo ∧
      ∀ v, lo ≤ G.degree v := by
  obtain ⟨d, hd⟩ := orient c
  have hp : mostar G % 2 = 1 := by rw [h13]
  obtain ⟨hn, hm, hl, hu⟩ := odd_index_bounds hc d hp
  have h1 := degree_one_lower hc hm
  have h2 := degree_two_lower hc d hp
  have hs := sides_add d
  have hprod := (side_bounds d h1).2.2
  refine ⟨d, if 9 ≤ sideA d + sideB d then 2 else 1, ?_, ?_⟩
  · apply cell_arithmetic hd (by omega) hm (by omega) (by omega) hprod
    intro h
    exact (side_bounds d (h2 (by omega))).2.1
  · split_ifs
    · exact h2 (by omega)
    · exact h1

end Reduction

/-! ## Vertex degrees of the column graph -/

def rowDeg (a P i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => Nat.add (rowDeg a P i j) (cond (bit (col a P j) i) 1 0)

def rowsLo (a b lo P : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => Nat.ble lo (rowDeg a P i b) && rowsLo a b lo P i

def okEx (a b lo P : ℕ) : Bool := !(rowsLo a b lo P a) || graphOK2 a b 13 P

theorem rowDeg_sum (a P i b : ℕ) :
    rowDeg a P i b = ∑ j : Fin b, if (col a P j).testBit i then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if (col a P j).testBit i = true then 1 else 0)]
  induction b with
  | zero => simp [rowDeg]
  | succ b ih =>
    rw [rowDeg, sum_range_succ, ih, bit_eq]
    cases (col a P b).testBit i <;> rfl

theorem degree_A (a b P : ℕ) (i : Fin a) :
    (colGraph a b P).degree (Fin.castAdd b i) = rowDeg a P i b := by
  rw [degree, neighborFinset_eq_filter, card_filter, Fin.sum_univ_add, rowDeg_sum]
  simp only [adj_AA, adj_AB, if_false, sum_const_zero, zero_add]

theorem degree_B (a b P : ℕ) (j : Fin b) :
    (colGraph a b P).degree (Fin.natAdd a j) = popN (col a P j) a := by
  rw [degree, neighborFinset_eq_filter, card_filter, Fin.sum_univ_add, popN_card, card_filter]
  simp only [adj_BA, adj_BB, if_false, sum_const_zero, add_zero]

theorem sum_degree_B (a b P : ℕ) :
    (∑ j : Fin b, (colGraph a b P).degree (Fin.natAdd a j)) = #(colGraph a b P).edgeFinset := by
  have h := (colGraph a b P).sum_degrees_eq_twice_card_edges
  rw [Fin.sum_univ_add] at h
  have he : (∑ i : Fin a, (colGraph a b P).degree (Fin.castAdd b i)) =
      ∑ j : Fin b, (colGraph a b P).degree (Fin.natAdd a j) := by
    simp only [degree_A, degree_B, rowDeg_sum, popN_card, card_filter]
    exact sum_comm
  rw [he] at h
  omega

theorem degree_B_pack {a b : ℕ} {f : ℕ → ℕ} (ha : a ≤ 11) (hf : ∀ j, f j < 2 ^ a)
    (j : Fin b) : (colGraph a b (pack a f b)).degree (Fin.natAdd a j) = pop (f j) := by
  rw [degree_B, col_pack a f hf b j j.isLt, pop_eq_popN ha (hf j)]

theorem pop_sum_pack {a b : ℕ} {f : ℕ → ℕ} (ha : a ≤ 11) (hf : ∀ j, f j < 2 ^ a) :
    (∑ j ∈ range b, pop (f j)) = #(colGraph a b (pack a f b)).edgeFinset := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => pop (f j)), ← sum_degree_B]
  exact sum_congr rfl (fun j _ => (degree_B_pack ha hf j).symm)

theorem pop_le_width {a x : ℕ} (ha : a ≤ 11) (hx : x < 2 ^ a) : pop x ≤ a := by
  rw [pop_eq_popN ha hx, popN_card]
  exact (card_filter_le _ _).trans (by simp)

theorem rowsLo_of_degree {a b P lo : ℕ} (hd : ∀ v, lo ≤ (colGraph a b P).degree v) :
    rowsLo a b lo P a = true := by
  suffices ∀ k ≤ a, rowsLo a b lo P k = true from this _ le_rfl
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have h := hd (Fin.castAdd b ⟨k, hk⟩)
    rw [degree_A] at h
    rw [rowsLo, Bool.and_eq_true, Nat.ble_eq]
    exact ⟨h, ih (by omega)⟩

/-! ## Transport along an arbitrary labelling of the two sides -/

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

/-- For any labelling by column codes, the column weights satisfy the bounds and
sum required by the enumerator. A graph with index 13 passes the degree filter
and makes the exclusion check return false. -/
theorem packed_candidate {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hc : G.Connected) (h13 : mostar G = 13) {a b lo : ℕ} (hn : a + b ≤ 11)
    (hd : ∀ v, lo ≤ G.degree v) {f : ℕ → ℕ} (hf : ∀ j, f j < 2 ^ a)
    (φ : G ≃g colGraph a b (pack a f b)) :
    (∀ j < b, lo ≤ pop (f j) ∧ pop (f j) ≤ a) ∧
    (∑ j ∈ range b, pop (f j)) = #G.edgeFinset ∧
    okEx a b lo (pack a f b) = false := by
  classical
  have ha : a ≤ 11 := by omega
  have hd' (v) : lo ≤ (colGraph a b (pack a f b)).degree v := by
    obtain ⟨x, rfl⟩ := φ.surjective v
    rw [φ.degree_eq]
    exact hd x
  refine ⟨?_, (pop_sum_pack ha hf).trans φ.card_edgeFinset_eq.symm, ?_⟩
  · intro j hj
    have h := hd' (Fin.natAdd a ⟨j, hj⟩)
    rw [degree_B_pack ha hf] at h
    exact ⟨h, pop_le_width ha (hf j)⟩
  · rw [okEx, rowsLo_of_degree hd', Bool.not_true, Bool.false_or,
      ← Bool.not_eq_true, graphOK2_iff hn (φ.connected_iff.mp hc), mostar_iso φ, h13]
    simp

end MostarBip

/-!
Label the rows before sorting columns in descending order. In the 5 by 6 case
the unique column of weight three can be assigned code 7.
-/

namespace MostarBip

open SimpleGraph Finset

/-- The bitmask of `{i < k | q i}`. -/
def codeOf (q : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => Nat.lor (codeOf q k) (cond (q k) (Nat.shiftLeft 1 k) 0)

theorem testBit_codeOf (q : ℕ → Bool) (k i : ℕ) :
    (codeOf q k).testBit i = (decide (i < k) && q i) := by
  induction k with
  | zero => simp [codeOf]
  | succ k ih =>
    simp only [codeOf, testBit_lor', ih]
    by_cases h : i = k
    · subst h
      cases hq : q i <;> simp
    · have h' : (i < k + 1) ↔ (i < k) := by omega
      have h2 : (cond (q k) (Nat.shiftLeft 1 k) 0).testBit i = false := by
        cases q k
        · simp
        · simp only [cond_true, testBit_one_shiftLeft]
          exact decide_eq_false (Ne.symm h)
      rw [h2, Bool.or_false]
      simp only [h']

theorem codeOf_lt (q : ℕ → Bool) (k : ℕ) : codeOf q k < 2 ^ k := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_codeOf]
  have : ¬ i < k := by omega
  simp [this]

/-- A prescribed row labelling leaves us free to sort the other side. -/
theorem exists_colGraph_iso {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.Coloring Bool) {a b : ℕ}
    (eA : {v // c v = false} ≃ Fin a) (eB : {v // ¬ c v = false} ≃ Fin b) :
    ∃ f : ℕ → ℕ, (∀ j, f j < 2 ^ a) ∧
      (∀ i j, i ≤ j → j < b → f j ≤ f i) ∧
      (∀ y : {v // ¬ c v = false}, ∃ j < b, ∀ x : {v // c v = false},
        (f j).testBit (eA x) = decide (G.Adj x.1 y.1)) ∧
      Nonempty (G ≃g colGraph a b (pack a f b)) := by
  let code : Fin b → ℕ := fun j => codeOf (fun i => if h : i < a then
    decide (G.Adj (eA.symm ⟨i, h⟩).1 (eB.symm j).1) else false) a
  let σ := Tuple.sort (fun j => OrderDual.toDual (code j))
  have hmono := Tuple.monotone_sort (fun j => OrderDual.toDual (code j))
  let f : ℕ → ℕ := fun j => if h : j < b then code (σ ⟨j, h⟩) else 0
  have hf : ∀ j, f j < 2 ^ a := by
    intro j
    simp only [f]
    split_ifs
    · exact codeOf_lt _ _
    · exact Nat.two_pow_pos a
  have hcol : ∀ j : Fin b, col a (pack a f b) j = code (σ j) := by
    intro j
    rw [col_pack a f hf b j j.isLt]
    simp [f, j.isLt]
  have hcode : ∀ (x : {v // c v = false}) (y : {v // ¬ c v = false}),
      (code (eB y)).testBit (eA x) = decide (G.Adj x.1 y.1) := by
    intro x y
    simp [code, testBit_codeOf]
  let φ : V ≃ Fin (a + b) := (Equiv.sumCompl (fun v => c v = false)).symm.trans
    ((Equiv.sumCongr eA (eB.trans σ.symm)).trans finSumFinEquiv)
  refine ⟨f, hf, ?_, ?_, ⟨⟨φ, ?_⟩⟩⟩
  · intro i j hij hj
    have hi : i < b := by omega
    simp only [f, dif_pos hi, dif_pos hj]
    exact hmono (show (⟨i, hi⟩ : Fin b) ≤ ⟨j, hj⟩ from hij)
  · intro y
    let j := σ.symm (eB y)
    refine ⟨j.val, j.isLt, fun x => ?_⟩
    simp only [f, dif_pos j.isLt, Fin.eta]
    rw [show σ j = eB y from σ.apply_symm_apply _]
    exact hcode x y
  · intro v w
    show cadj a (pack a f b) (φ v) (φ w) ↔ G.Adj v w
    have hφA : ∀ x (hx : c x = false), φ x = Fin.castAdd b (eA ⟨x, hx⟩) := by
      intro x hx
      have h1 : (Equiv.sumCompl (fun v => c v = false)).symm x = Sum.inl ⟨x, hx⟩ :=
        Equiv.sumCompl_symm_apply_of_pos (p := fun v => c v = false) hx
      show finSumFinEquiv (Sum.map eA (eB.trans σ.symm)
        ((Equiv.sumCompl (fun v => c v = false)).symm x)) = _
      rw [h1]
      simp
    have hφB : ∀ x (hx : ¬ c x = false), φ x = Fin.natAdd a (σ.symm (eB ⟨x, hx⟩)) := by
      intro x hx
      have h1 : (Equiv.sumCompl (fun v => c v = false)).symm x = Sum.inr ⟨x, hx⟩ :=
        Equiv.sumCompl_symm_apply_of_neg (p := fun v => c v = false) hx
      show finSumFinEquiv (Sum.map eA (eB.trans σ.symm)
        ((Equiv.sumCompl (fun v => c v = false)).symm x)) = _
      rw [h1]
      simp
    have hBcol : ∀ x (hx : ¬ c x = false),
        col a (pack a f b) ((φ x : ℕ) - a) = code (eB ⟨x, hx⟩) := by
      intro x hx
      rw [hφB x hx, Fin.val_natAdd, Nat.add_sub_cancel_left, hcol, Equiv.apply_symm_apply]
    by_cases hv : c v = false <;> by_cases hw : c w = false
    · rw [hφA v hv, hφA w hw]
      have h2 := (eA ⟨v, hv⟩).isLt
      have h3 := (eA ⟨w, hw⟩).isLt
      unfold cadj
      simp only [Fin.val_castAdd]
      constructor
      · rintro (h | h) <;> omega
      · intro hadj
        exact absurd (hv.trans hw.symm) (c.valid hadj)
    · have hb' := hBcol w hw
      have hvA := hφA v hv
      have hwB := hφB w hw
      have e1 : (φ v : ℕ) = eA ⟨v, hv⟩ := by rw [hvA]; rfl
      have e2 : (φ w : ℕ) = a + σ.symm (eB ⟨w, hw⟩) := by rw [hwB]; rfl
      have h2 := (eA ⟨v, hv⟩).isLt
      unfold cadj
      rw [hb', e1, hcode ⟨v, hv⟩ ⟨w, hw⟩]
      constructor
      · rintro (⟨-, -, h⟩ | ⟨h, -, -⟩)
        · simpa using h
        · rw [e2] at h; omega
      · intro hadj
        exact Or.inl ⟨h2, by rw [e2]; omega, by simpa using hadj⟩
    · have hb' := hBcol v hv
      have hwA := hφA w hw
      have hvB := hφB v hv
      have e1 : (φ w : ℕ) = eA ⟨w, hw⟩ := by rw [hwA]; rfl
      have e2 : (φ v : ℕ) = a + σ.symm (eB ⟨v, hv⟩) := by rw [hvB]; rfl
      have h2 := (eA ⟨w, hw⟩).isLt
      unfold cadj
      rw [hb', e1, hcode ⟨w, hw⟩ ⟨v, hv⟩, decide_eq_true_iff]
      constructor
      · rintro (⟨h, -, -⟩ | ⟨-, -, h⟩)
        · rw [e2] at h; omega
        · exact G.adj_symm h
      · intro hadj
        exact Or.inr ⟨h2, by rw [e2]; omega, G.adj_symm hadj⟩
    · have e1 : (φ v : ℕ) = a + σ.symm (eB ⟨v, hv⟩) := by rw [hφB v hv]; rfl
      have e2 : (φ w : ℕ) = a + σ.symm (eB ⟨w, hw⟩) := by rw [hφB w hw]; rfl
      unfold cadj
      rw [e1, e2]
      constructor
      · rintro (h | h) <;> omega
      · intro hadj
        have hv' : c v = true := by simpa using hv
        have hw' : c w = true := by simpa using hw
        exact absurd (hv'.trans hw'.symm) (c.valid hadj)

theorem label_three {A : Type*} [Fintype A] (ha : Fintype.card A = 5)
    (p : A → Prop) [DecidablePred p] (hp : Fintype.card {x // p x} = 3) :
    ∃ e : A ≃ Fin 5, ∀ x, p x ↔ (e x).val < 3 := by
  let e := Fintype.equivFinOfCardEq ha
  let q (x : A) := (e x).val < 3
  have hq : Fintype.card {x // q x} = 3 := by
    let g : {x // q x} ≃ {i : Fin 5 // i.val < 3} := e.subtypeEquiv (fun _ => Iff.rfl)
    rw [Fintype.card_congr g]
    decide
  let g : {x // p x} ≃ {x // q x} := Fintype.equivOfCardEq (hp.trans hq.symm)
  refine ⟨g.extendSubtype.trans e, fun x => ?_⟩
  exact ⟨g.extendSubtype_mem x, fun h => by
    by_contra h'
    exact g.extendSubtype_not_mem x h' h⟩

theorem triple_on_right {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.Coloring Bool) (hb : sideB c = 6) (hm : #G.edgeFinset = 13)
    (hd : ∀ v, 2 ≤ G.degree v) : ∃ y : {v // ¬ c v = false}, G.degree y.1 = 3 := by
  classical
  let B := univ.filter (fun v => ¬ c v = false)
  have hB : #B = 6 := by rw [sideB, Fintype.card_subtype] at hb; exact hb
  have hs : ∑ v ∈ B, G.degree v = 13 :=
    (isBipartiteWith_sum_degrees_eq_card_edges' (sides_bip c)).trans hm
  have he : ∃ y ∈ B, G.degree y ≠ 2 := by
    by_contra! h
    rw [sum_congr rfl h, sum_const, hB, smul_eq_mul] at hs
    omega
  obtain ⟨y, hy, hy2⟩ := he
  refine ⟨⟨y, (mem_filter.mp hy).2⟩, ?_⟩
  change G.degree y = 3
  have hl : ∑ v ∈ B.erase y, 2 ≤ ∑ v ∈ B.erase y, G.degree v :=
    sum_le_sum (fun v _ => hd v)
  rw [sum_const, card_erase_of_mem hy, hB, smul_eq_mul] at hl
  have hsplit := sum_erase_add B (fun v => G.degree v) hy
  have := hd y
  omega


theorem right_neighbor_card {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.Coloring Bool) (y : {v // ¬ c v = false}) :
    Fintype.card {x : {v // c v = false} // G.Adj x.val y.val} = G.degree y.val := by
  have hx (x : V) (h : G.Adj y.val x) : c x = false := by
    have hne := c.valid h
    have hy : c y.val = true := by simpa using y.property
    cases h' : c x <;> simp_all
  let e : {x : {v // c v = false} // G.Adj x.val y.val} ≃ G.neighborSet y.val :=
    { toFun := fun x => ⟨x.val.val, x.property.symm⟩
      invFun := fun x => ⟨⟨x.val, hx x.val x.property⟩, (show G.Adj y.val x.val from x.property).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (G.card_neighborSet_eq_degree _)

/-- Choose the first three row labels for the neighbours of the marked vertex. -/
theorem choose_rows {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.Coloring Bool) {a b lo : ℕ} (ha : sideA c = a) (hb : sideB c = b)
    (hcell : Cell13 a b #G.edgeFinset lo) (hd : ∀ v, lo ≤ G.degree v) :
    ∃ e : {v // c v = false} ≃ Fin a, a = 5 →
      ∃ y : {v // ¬ c v = false}, ∀ x : {v // c v = false}, G.Adj x.val y.val ↔ (e x).val < 3 := by
  by_cases h : a = 5
  · subst h
    unfold Cell13 at hcell
    obtain ⟨y, hy⟩ := triple_on_right c (by omega) (by omega)
      (by rw [show lo = 2 by omega] at hd; exact hd)
    obtain ⟨e, he⟩ := label_three (A := {v // c v = false}) ha (fun x => G.Adj x.val y.val)
      ((right_neighbor_card c y).trans hy)
    exact ⟨e, fun _ => ⟨y, he⟩⟩
  · exact ⟨Fintype.equivFinOfCardEq ha, fun h' => (h h').elim⟩


theorem other_weight {f : ℕ → ℕ} (hw : ∀ i < 6, 2 ≤ pop (f i))
    (hs : ∑ i ∈ range 6, pop (f i) = 13) {j : ℕ} (hj : j < 6) (h7 : f j = 7)
    {k : ℕ} (hk : k < 6) : pop (f k) = 2 ∨ f k = 7 := by
  by_cases h : k = j
  · exact Or.inr (h ▸ h7)
  have hj' := mem_range.mpr hj
  have hk' : k ∈ (range 6).erase j := mem_erase.mpr ⟨h, mem_range.mpr hk⟩
  rw [← sum_erase_add _ _ hj', h7, show pop 7 = 3 by decide +kernel,
    ← sum_erase_add _ _ hk'] at hs
  have hl : ∑ i ∈ ((range 6).erase j).erase k, 2 ≤
      ∑ i ∈ ((range 6).erase j).erase k, pop (f i) :=
    sum_le_sum (fun i hi => hw i (mem_range.mp (mem_of_mem_erase (mem_of_mem_erase hi))))
  rw [sum_const, card_erase_of_mem hk', card_erase_of_mem hj', card_range, smul_eq_mul] at hl
  have := hw k hk
  omega


/-- In the large case, the six codes have weights 2,2,2,2,2,3 in some order.
The row labels fix the code of the weight-three column. -/
theorem normal_form {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hc : G.Connected) (c : G.Coloring Bool) (h13 : mostar G = 13) :
    ∃ (a b lo : ℕ) (f : ℕ → ℕ), Cell13 a b #G.edgeFinset lo ∧
      (∀ j, f j < 2 ^ a) ∧ (∀ i j, i ≤ j → j < b → f j ≤ f i) ∧
      (∀ j < b, lo ≤ pop (f j) ∧ pop (f j) ≤ a) ∧
      (a = 5 → ∀ j < b, pop (f j) = 2 ∨ f j = 7) ∧
      (∑ j ∈ range b, pop (f j)) = #G.edgeFinset ∧
      okEx a b lo (pack a f b) = false := by
  obtain ⟨d, lo, hcell, hd⟩ := ten_cells hc c h13
  obtain ⟨eA, he⟩ := choose_rows d rfl rfl hcell hd
  obtain ⟨f, hf, hanti, hcols, ⟨φ⟩⟩ :=
    exists_colGraph_iso (b := sideB d) G d eA (Fintype.equivFin _)
  obtain ⟨hw, hs, hok⟩ := packed_candidate hc h13 hcell.size hd hf φ
  refine ⟨sideA d, sideB d, lo, f, hcell, hf, hanti, hw, ?_, hs, hok⟩
  intro ha
  obtain ⟨y, hy⟩ := he ha
  obtain ⟨j, hj, hjbits⟩ := hcols y
  have h7 : f j = 7 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < sideA d
    · obtain ⟨x, hx⟩ := eA.surjective ⟨i, hi⟩
      have hbit := hjbits x
      simp only [hy x, hx] at hbit
      change (f j).testBit i = (2 ^ 3 - 1 : ℕ).testBit i
      rw [Nat.testBit_two_pow_sub_one]
      exact hbit
    · rw [Nat.testBit_lt_two_pow ((hf j).trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (show 7 < 2 ^ i from lt_of_lt_of_le (by decide : 7 < 2 ^ 3)
          (Nat.pow_le_pow_right (by decide) (by omega)))]
  unfold Cell13 at hcell
  have hb : sideB d = 6 := by omega
  have hm : #G.edgeFinset = 13 := by omega
  have hlo : lo = 2 := by omega
  rw [hb, hm] at hs
  rw [hb] at hj ⊢
  rw [hb, hlo] at hw
  exact fun k hk => other_weight (fun i hi => (hw i hi).1) hs hj h7 hk

end MostarBip

/-!
Finite checks for the ten cases of index 13. For each column, the enumerator
chooses a suffix of the code list. It fills the high positions first. Hence
the packed columns are in decreasing order, with repetitions allowed.
-/

namespace MostarBip

open Finset

def forList (f : List ℕ → Bool) : List ℕ → Bool
  | [] => true
  | c :: cs => f (c :: cs) && forList f cs

theorem forList_sound (f : List ℕ → Bool) : ∀ cs, forList f cs = true →
    ∀ c l, (c :: l) <:+ cs → f (c :: l) = true := by
  intro cs
  induction cs with
  | nil => intro _ c l h; exact absurd (List.eq_nil_of_suffix_nil h) (by simp)
  | cons x xs ih =>
    intro h c l hs
    simp only [forList, Bool.and_eq_true] at h
    rcases List.suffix_cons_iff.1 hs with h1 | h1
    · rw [h1]; exact h.1
    · exact ih h.2 c l h1

/-- Choose `j` more columns from the code list (each new column from the current suffix). -/
def enumL (a lo : ℕ) (w : ℕ → ℕ) (body : ℕ → Bool) : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, rem, P => !(Nat.beq rem 0) || body P
  | j+1, cs, rem, P => forList (fun l => match l with
      | [] => true
      | c :: _ =>
        !(Nat.ble (w c) rem && Nat.ble (Nat.mul lo j) (Nat.sub rem (w c)) &&
            Nat.ble (Nat.sub rem (w c)) (Nat.mul a j)) ||
          enumL a lo w body j l (Nat.sub rem (w c)) (Nat.lor P (Nat.shiftLeft c (Nat.mul a j)))) cs

/-- In a strictly sorted list, the suffix starting at a member `c` contains every member `≥ c`. -/
theorem exists_suffix (cs : List ℕ) (hs : cs.Pairwise (· < ·)) (c : ℕ) (hc : c ∈ cs) :
    ∃ l, (c :: l) <:+ cs ∧ ∀ x ∈ cs, c ≤ x → x ∈ c :: l := by
  induction cs with
  | nil => simp at hc
  | cons y ys ih =>
    rw [List.pairwise_cons] at hs
    by_cases hcy : c = y
    · subst hcy
      exact ⟨ys, List.suffix_refl _, fun x hx _ => hx⟩
    · have hc' : c ∈ ys := by
        rcases List.mem_cons.1 hc with h | h
        · exact absurd h hcy
        · exact h
      obtain ⟨l, hl, hx⟩ := ih hs.2 hc'
      refine ⟨l, hl.trans (List.suffix_cons _ _), fun x hxm hcx => ?_⟩
      rcases List.mem_cons.1 hxm with h | h
      · subst h
        have := hs.1 c hc'
        omega
      · exact hx x h hcx

theorem enumL_sound (a lo : ℕ) (w : ℕ → ℕ) (body : ℕ → Bool) :
    ∀ k cs rem P (f : ℕ → ℕ), cs.Pairwise (· < ·) → (∀ j < k, f j ∈ cs) →
      (∀ i j, i ≤ j → j < k → f j ≤ f i) → (∀ j < k, lo ≤ w (f j) ∧ w (f j) ≤ a) →
      ∑ j ∈ range k, w (f j) = rem →
      enumL a lo w body k cs rem P = true → body (Nat.lor P (pack a f k)) = true := by
  intro k
  induction k with
  | zero =>
    intro cs rem P f _ _ _ _ hsum h
    simp only [range_zero, sum_empty] at hsum
    subst hsum
    simp only [enumL, Nat.beq_refl, Bool.not_true, Bool.false_or] at h
    simpa [pack] using h
  | succ k ih =>
    intro cs rem P f hs hmem hanti hw hsum h
    obtain ⟨l, hl, hge⟩ := exists_suffix cs hs (f k) (hmem k (by omega))
    have h1 := forList_sound _ cs h (f k) l hl
    simp only at h1
    rw [sum_range_succ] at hsum
    have hsum' : ∑ j ∈ range k, w (f j) = rem - w (f k) := by omega
    have hlo : lo * k ≤ ∑ j ∈ range k, w (f j) := by
      have : ∑ j ∈ range k, lo ≤ ∑ j ∈ range k, w (f j) :=
        sum_le_sum (fun j hj => (hw j (by simp at hj; omega)).1)
      simpa [mul_comm] using this
    have hhi : ∑ j ∈ range k, w (f j) ≤ a * k := by
      have : ∑ j ∈ range k, w (f j) ≤ ∑ j ∈ range k, a :=
        sum_le_sum (fun j hj => (hw j (by simp at hj; omega)).2)
      simpa [mul_comm] using this
    have hcond : (Nat.ble (w (f k)) rem && Nat.ble (Nat.mul lo k) (Nat.sub rem (w (f k))) &&
        Nat.ble (Nat.sub rem (w (f k))) (Nat.mul a k)) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · show lo * k ≤ rem - w (f k); omega
      · show rem - w (f k) ≤ a * k; omega
    rw [hcond, Bool.not_true, Bool.false_or] at h1
    have hs' : (f k :: l).Pairwise (· < ·) := hs.sublist hl.sublist
    have := ih (f k :: l) (Nat.sub rem (w (f k))) (Nat.lor P (Nat.shiftLeft (f k) (Nat.mul a k)))
      f hs' (fun j hj => hge _ (hmem j (by omega)) (hanti j k (by omega) (by omega)))
      (fun i j hij hj => hanti i j hij (by omega)) (fun j hj => hw j (by omega)) hsum' h1
    have hP : Nat.lor (Nat.lor P (Nat.shiftLeft (f k) (Nat.mul a k))) (pack a f k) =
        Nat.lor P (pack a f (k + 1)) := by
      simp only [pack]
      apply Nat.eq_of_testBit_eq
      intro i
      show ((P ||| f k <<< (a * k)) ||| pack a f k).testBit i =
        (P ||| (pack a f k ||| f k <<< (a * k))).testBit i
      simp only [Nat.testBit_or]
      cases P.testBit i <;> cases (pack a f k).testBit i <;> simp
    rw [← hP]
    exact this

/-- Allowed column codes for each case. -/
def codes (a _b lo : ℕ) : List ℕ :=
  if a = 5 then [3, 5, 6, 7, 9, 10, 12, 17, 18, 20, 24]
  else if a = 4 then [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15]
  else if a = 3 then (if lo = 2 then [3, 5, 6, 7] else [1, 2, 3, 4, 5, 6, 7])
  else [1, 2, 3]

/-- Split off the first available code. The first premise checks this choice
even when the bounds would have pruned it. The second checks all later choices. -/
theorem enumL_cons {a lo k rem P c : ℕ} {w : ℕ → ℕ} {body : ℕ → Bool} {cs : List ℕ}
    (head : enumL a lo w body k (c :: cs) (Nat.sub rem (w c))
      (Nat.lor P (Nat.shiftLeft c (Nat.mul a k))) = true)
    (tail : enumL a lo w body (k + 1) cs rem P = true) :
    enumL a lo w body (k + 1) (c :: cs) rem P = true := by
  rw [enumL] at tail ⊢
  rw [forList, Bool.and_eq_true]
  refine ⟨?_, tail⟩
  simp only [Bool.or_eq_true]
  exact Or.inr head

/- Store each kernel check as a separate declaration to bound the reduction cache. -/

set_option maxHeartbeats 0 in
def cell_5_6_13_first_3 : PLift (
    enumL 5 2 pop (okEx 5 6 2) 5 [3, 5, 6, 7, 9, 10, 12, 17, 18, 20, 24]
      11 (Nat.shiftLeft 3 25) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cell_5_6_13_first_5 : PLift (
    enumL 5 2 pop (okEx 5 6 2) 5 [5, 6, 7, 9, 10, 12, 17, 18, 20, 24]
      11 (Nat.shiftLeft 5 25) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cell_5_6_13_first_6 : PLift (
    enumL 5 2 pop (okEx 5 6 2) 5 [6, 7, 9, 10, 12, 17, 18, 20, 24]
      11 (Nat.shiftLeft 6 25) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cell_5_6_13_first_7 : PLift (
    enumL 5 2 pop (okEx 5 6 2) 5 [7, 9, 10, 12, 17, 18, 20, 24]
      10 (Nat.shiftLeft 7 25) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cell_5_6_13_rest : PLift (
    enumL 5 2 pop (okEx 5 6 2) 6 [9, 10, 12, 17, 18, 20, 24] 13 0 = true) :=
  ⟨by decide +kernel⟩

theorem cell_5_6_13 :
    enumL 5 2 pop (okEx 5 6 2) 6 (codes 5 6 2) 13 0 = true := by
  change enumL 5 2 pop (okEx 5 6 2) 6 [3, 5, 6, 7, 9, 10, 12, 17, 18, 20, 24] 13 0 = true
  refine enumL_cons cell_5_6_13_first_3.down ?_
  refine enumL_cons cell_5_6_13_first_5.down ?_
  refine enumL_cons cell_5_6_13_first_6.down ?_
  refine enumL_cons cell_5_6_13_first_7.down ?_
  exact cell_5_6_13_rest.down

set_option maxHeartbeats 0 in
def cell_4_5_13_first_3 : PLift (
    enumL 4 2 pop (okEx 4 5 2) 4 [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15]
      11 (Nat.shiftLeft 3 16) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cell_4_5_13_first_5 : PLift (
    enumL 4 2 pop (okEx 4 5 2) 4 [5, 6, 7, 9, 10, 11, 12, 13, 14, 15]
      11 (Nat.shiftLeft 5 16) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cell_4_5_13_first_6 : PLift (
    enumL 4 2 pop (okEx 4 5 2) 4 [6, 7, 9, 10, 11, 12, 13, 14, 15]
      11 (Nat.shiftLeft 6 16) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cell_4_5_13_first_7 : PLift (
    enumL 4 2 pop (okEx 4 5 2) 4 [7, 9, 10, 11, 12, 13, 14, 15]
      10 (Nat.shiftLeft 7 16) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cell_4_5_13_rest : PLift (
    enumL 4 2 pop (okEx 4 5 2) 5 [9, 10, 11, 12, 13, 14, 15] 13 0 = true) :=
  ⟨by decide +kernel⟩

theorem cell_4_5_13 :
    enumL 4 2 pop (okEx 4 5 2) 5 (codes 4 5 2) 13 0 = true := by
  change enumL 4 2 pop (okEx 4 5 2) 5 [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15] 13 0 = true
  refine enumL_cons cell_4_5_13_first_3.down ?_
  refine enumL_cons cell_4_5_13_first_5.down ?_
  refine enumL_cons cell_4_5_13_first_6.down ?_
  refine enumL_cons cell_4_5_13_first_7.down ?_
  exact cell_4_5_13_rest.down

set_option maxHeartbeats 0 in
def cell_4_5_11_first_3 : PLift (
    enumL 4 2 pop (okEx 4 5 2) 4 [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15]
      9 (Nat.shiftLeft 3 16) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cell_4_5_11_first_5 : PLift (
    enumL 4 2 pop (okEx 4 5 2) 4 [5, 6, 7, 9, 10, 11, 12, 13, 14, 15]
      9 (Nat.shiftLeft 5 16) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cell_4_5_11_first_6 : PLift (
    enumL 4 2 pop (okEx 4 5 2) 4 [6, 7, 9, 10, 11, 12, 13, 14, 15]
      9 (Nat.shiftLeft 6 16) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cell_4_5_11_rest : PLift (
    enumL 4 2 pop (okEx 4 5 2) 5 [7, 9, 10, 11, 12, 13, 14, 15] 11 0 = true) :=
  ⟨by decide +kernel⟩

theorem cell_4_5_11 :
    enumL 4 2 pop (okEx 4 5 2) 5 (codes 4 5 2) 11 0 = true := by
  change enumL 4 2 pop (okEx 4 5 2) 5 [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15] 11 0 = true
  refine enumL_cons cell_4_5_11_first_3.down ?_
  refine enumL_cons cell_4_5_11_first_5.down ?_
  refine enumL_cons cell_4_5_11_first_6.down ?_
  exact cell_4_5_11_rest.down

set_option maxHeartbeats 0 in
def cell_3_6_13 : PLift (
    enumL 3 2 pop (okEx 3 6 2) 6 (codes 3 6 2) 13 0 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cell_3_4_7 : PLift (
    enumL 3 1 pop (okEx 3 4 1) 4 (codes 3 4 1) 7 0 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cell_3_4_9 : PLift (
    enumL 3 1 pop (okEx 3 4 1) 4 (codes 3 4 1) 9 0 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cell_3_4_11 : PLift (
    enumL 3 1 pop (okEx 3 4 1) 4 (codes 3 4 1) 11 0 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cell_2_5_7 : PLift (
    enumL 2 1 pop (okEx 2 5 1) 5 (codes 2 5 1) 7 0 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cell_2_5_9 : PLift (
    enumL 2 1 pop (okEx 2 5 1) 5 (codes 2 5 1) 9 0 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cell_2_3_5 : PLift (
    enumL 2 1 pop (okEx 2 3 1) 3 (codes 2 3 1) 5 0 = true) :=
  ⟨by decide +kernel⟩

/-- Every case from the reduction passes the exclusion check. -/
theorem cells_ok {a b m lo : ℕ} (h : Cell13 a b m lo) :
    enumL a lo pop (okEx a b lo) b (codes a b lo) m 0 = true := by
  unfold Cell13 at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, (rfl | rfl), rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, (rfl | rfl | rfl), rfl⟩ |
    ⟨rfl, rfl, (rfl | rfl), rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact cell_5_6_13
  · exact cell_4_5_13
  · exact cell_4_5_11
  · exact cell_3_6_13.down
  · exact cell_3_4_7.down
  · exact cell_3_4_9.down
  · exact cell_3_4_11.down
  · exact cell_2_5_7.down
  · exact cell_2_5_9.down
  · exact cell_2_3_5.down

end MostarBip

namespace MostarBip

open SimpleGraph Finset

/-- In each case the list is strictly increasing and contains every permitted code. -/
theorem codes_cover {a b m lo : ℕ} (h : Cell13 a b m lo) :
    (codes a b lo).Pairwise (· < ·) ∧
    ∀ x : Fin (2 ^ a), lo ≤ pop x → (a = 5 → pop x = 2 ∨ x.val = 7) →
      x.val ∈ codes a b lo := by
  unfold Cell13 at h
  rcases h with ⟨rfl, rfl, -, rfl⟩ | ⟨rfl, rfl, -, rfl⟩ | ⟨rfl, rfl, -, rfl⟩ |
    ⟨rfl, rfl, -, rfl⟩ | ⟨rfl, rfl, -, rfl⟩ | ⟨rfl, rfl, -, rfl⟩ <;> decide +kernel

/-- No finite connected bipartite graph has Mostar index 13. -/
theorem no_thirteen {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hc : G.Connected) (c : G.Coloring Bool) : mostar G ≠ 13 := by
  intro h13
  obtain ⟨a, b, lo, f, hcell, hf, hanti, hw, h5, hs, hbad⟩ := normal_form hc c h13
  obtain ⟨hpair, hcov⟩ := codes_cover hcell
  have hmem : ∀ j < b, f j ∈ codes a b lo := fun j hj =>
    hcov ⟨f j, hf j⟩ (hw j hj).1 (fun ha => h5 ha j hj)
  have hgood := enumL_sound a lo pop (okEx a b lo) b (codes a b lo) #G.edgeFinset 0 f
    hpair hmem hanti hw hs (cells_ok hcell)
  change okEx a b lo (0 ||| pack a f b) = true at hgood
  rw [Nat.zero_or, hbad] at hgood
  contradiction

end MostarBip

/-!
Realizations for Problem 6 of arXiv:2312.13083v1.

The general cyclic level graph lemmas come from the proof of Problem 1 in
https://github.com/ethduke/settled-conjectures/tree/main/mostar-2312.13083 .
Here all levels are independent and the number of levels is even.
-/

namespace MostarBip

open Finset

/-- Realizability among finite connected graphs with a proper two-colouring. -/
def Realized (p : ℕ) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ _ : DecidableRel G.Adj,
    G.Connected ∧ Nonempty (G.Coloring Bool) ∧ mostar G = p

theorem realized_of_graph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (c : G.Coloring Bool) : Realized (mostar G) := by
  let e := Fintype.equivFin V
  refine ⟨_, G.comap e.symm, inferInstance, ?_, ⟨?_⟩, ?_⟩
  · exact (SimpleGraph.Iso.comap e.symm G).connected_iff.mpr hc
  · exact SimpleGraph.Coloring.mk (fun v => c (e.symm v)) (fun h => c.valid h)
  · exact (mostar_iso (SimpleGraph.Iso.comap e.symm G)).symm

/-! ## Cyclic level graphs -/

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
    split_ifs <;> push_cast
    all_goals omega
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

/-- The sum of the sizes sN((i + f) mod L) over the offsets a <= f < b (a cyclic window). -/
def cycWindow (L : ℕ) (sN : ℕ → ℕ) (i a b : ℕ) : ℤ :=
  ∑ f ∈ Ico a b, (sN ((i + f) % L) : ℤ)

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

/-- The Mostar formula for level data given by functions on ℕ, summed over `range L`. -/
theorem levelGraph_mostar_nat {L : ℕ} (sN : ℕ → ℕ) (cN : ℕ → Bool) (hL : 3 ≤ L)
    (hs : ∀ p, p < L → 0 < sN p) :
    mostar (levelGraph L (fun j => sN j.val) (fun j => cN j.val)) =
      ∑ p ∈ range L, sN p * sN ((p + 1) % L) *
        (levelDiff L (fun j => sN j.val) p + excN sN cN ((p + 1) % L) - excN sN cN p).natAbs := by
  rw [levelGraph_mostar hL (fun i => hs i.val i.isLt)]
  exact Fin.sum_univ_eq_sum_range (fun p => sN p * sN ((p + 1) % L) *
    (levelDiff L (fun j => sN j.val) p + excN sN cN ((p + 1) % L) - excN sN cN p).natAbs) L


/-! ## Independent levels on even cycles -/

def doubled (s : ℕ → ℕ) (j p : ℕ) : ℕ := s p + if p = j then 1 else 0

def bias (t : ℕ) (s : ℕ → ℕ) (p : ℕ) : ℤ :=
  levelDiff (2 * t) (fun i => s i.val) p +
    excN s (fun _ => false) ((p + 1) % (2 * t)) - excN s (fun _ => false) p

theorem bias_base {t p : ℕ} (ht : 2 ≤ t) (hp : p < 2 * t) :
    bias t (fun _ => 1) p = 0 := by
  rw [bias, levelDiff_offsets (fun _ => 1) (by omega) hp]
  simp [cycWindow, excN, Nat.card_Ico]
  omega

/-- Effect of one additional vertex at offset f from the first endpoint level. -/
def extra (t f : ℕ) : ℤ := if f = 1 ∨ t < f then 1 else -1

theorem bias_doubled {t p j : ℕ} (s : ℕ → ℕ) (ht : 2 ≤ t) (hp : p < 2 * t)
    (hj : j < 2 * t) :
    bias t (doubled s j) p = bias t s p + extra t (fwd (2 * t) p j) := by
  let sign := sideSign (2 * t) p ((p + 1) % (2 * t))
  have hsum : levelDiff (2 * t) (fun i => doubled s j i.val) p =
      levelDiff (2 * t) (fun i => s i.val) p + sign j := by
    have hd (i : Fin (2 * t)) : sign i.val * (doubled s j i.val : ℤ) =
        sign i.val * (s i.val : ℤ) + if i = ⟨j, hj⟩ then sign i.val else 0 := by
      simp [doubled, Fin.ext_iff, mul_add]
    unfold levelDiff
    change (∑ i : Fin (2 * t), sign i.val * (doubled s j i.val : ℤ)) = _
    simp only [hd, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    rfl
  rw [bias, hsum, bias]
  dsimp only [sign]
  rw [sideSign_succ (by omega) hp hj]
  have h0 := fwd_eq_zero_iff hp hj
  have h1 := succ_eq_iff (by omega) hp hj
  simp only [excN, Bool.false_eq_true, if_false, doubled, Nat.cast_add, extra]
  split_ifs <;> omega

def pairTotal (t : ℕ) (s : ℕ → ℕ) (p : ℕ) : ℕ :=
  s p * s ((p + 1) % (2 * t)) * (bias t s p).natAbs

theorem cycle_realized {t : ℕ} (ht : 2 ≤ t) (s : ℕ → ℕ) (hs : ∀ p, 0 < s p) :
    Realized (∑ p ∈ range (2 * t), pairTotal t s p) := by
  unfold pairTotal bias
  rw [← levelGraph_mostar_nat s (fun _ => false) (by omega) (fun p _ => hs p)]
  apply realized_of_graph _ (levelGraph_connected (by omega) (fun i => hs i.val))
  refine SimpleGraph.Coloring.mk (fun x => decide (x.1.val % 2 = 0)) ?_
  intro x y h
  have hx := x.1.isLt
  have hy := y.1.isLt
  rcases h.2 with ⟨_, h⟩ | h | h
  · contradiction
  · rw [add_mod_eq_ite hx (by omega)] at h
    simp only [ne_eq, decide_eq_decide]
    split_ifs at h <;> omega
  · rw [add_mod_eq_ite hy (by omega)] at h
    simp only [ne_eq, decide_eq_decide]
    split_ifs at h <;> omega

/-- The family E has a second vertex at level zero. -/
def evenSize : ℕ → ℕ := doubled (fun _ => 1) 0

theorem even_pair {t p : ℕ} (ht : 2 ≤ t) (hp : p < 2 * t) :
    pairTotal t evenSize p =
      1 + (if p = 0 then 1 else 0) + (if p = 2 * t - 1 then 1 else 0) := by
  have h : (bias t evenSize p).natAbs = 1 := by
    rw [evenSize, bias_doubled _ ht hp (by omega), bias_base ht hp, zero_add]
    unfold extra
    split_ifs <;> rfl
  have hz : (p + 1) % (2 * t) = 0 ↔ p = 2 * t - 1 := by
    by_cases hwrap : p + 1 < 2 * t
    · rw [Nat.mod_eq_of_lt hwrap]
      constructor <;> intro h <;> omega
    · rw [show p + 1 = 2 * t by omega, Nat.mod_self]
      constructor <;> intro h <;> omega
  rw [pairTotal, h, mul_one]
  simp only [evenSize, doubled, hz]
  by_cases h0 : p = 0
  · rw [if_pos h0, if_neg (show p ≠ 2 * t - 1 by omega)]
  · rw [if_neg h0]
    split_ifs <;> rfl

theorem even_cycle {t : ℕ} (ht : 2 ≤ t) : Realized (2 * t + 2) := by
  have h := cycle_realized ht evenSize (by intro p; simp [evenSize, doubled])
  rw [sum_congr rfl (fun p hp => even_pair ht (mem_range.mp hp))] at h
  simpa [sum_add_distrib, show 0 < 2 * t by omega, show 2 * t - 1 < 2 * t by omega] using h

/-- The family Q doubles levels zero, t and one. -/
def oddSize (t : ℕ) : ℕ → ℕ := doubled (doubled evenSize t) 1

set_option maxHeartbeats 1000000 in
theorem odd_bias {t p : ℕ} (ht : 3 ≤ t) (hp : p < 2 * t) :
    (bias t (oddSize t) p).natAbs = if p = t - 1 then 3 else 1 := by
  have ht' : 2 ≤ t := by omega
  rw [oddSize, evenSize, bias_doubled _ ht' hp (by omega), bias_doubled _ ht' hp (by omega),
    bias_doubled _ ht' hp (by omega), bias_base ht' hp]
  unfold extra fwd
  split_ifs <;> omega

theorem odd_size {t : ℕ} (ht : 3 ≤ t) (p : ℕ) :
    oddSize t p = if p = 0 ∨ p = 1 ∨ p = t then 2 else 1 := by
  unfold oddSize evenSize doubled
  split_ifs <;> first | rfl | omega

set_option maxHeartbeats 1000000 in
theorem odd_pair {t p : ℕ} (ht : 3 ≤ t) (hp : p < 2 * t) :
    pairTotal t (oddSize t) p = 1 + (if p = 0 then 3 else 0) + (if p = 1 then 1 else 0) +
      (if p = t - 1 then 5 else 0) + (if p = t then 1 else 0) +
      (if p = 2 * t - 1 then 1 else 0) := by
  have hs : ((p + 1) % (2 * t) = 0 ∨ (p + 1) % (2 * t) = 1 ∨
      (p + 1) % (2 * t) = t) ↔ p = 2 * t - 1 ∨ p = 0 ∨ p = t - 1 := by
    by_cases hwrap : p + 1 < 2 * t
    · rw [Nat.mod_eq_of_lt hwrap]
      constructor <;> intro h <;> omega
    · rw [show p + 1 = 2 * t by omega, Nat.mod_self]
      constructor <;> intro h <;> omega
  rw [pairTotal, odd_bias ht hp, odd_size ht, odd_size ht]
  simp only [hs]
  split_ifs <;> first | rfl | omega

theorem odd_cycle {t : ℕ} (ht : 3 ≤ t) : Realized (2 * t + 11) := by
  have h := cycle_realized (show 2 ≤ t by omega) (oddSize t)
    (by intro p; rw [odd_size ht]; split_ifs <;> decide)
  rw [sum_congr rfl (fun p hp => odd_pair ht (mem_range.mp hp))] at h
  simpa [sum_add_distrib, show 0 < 2 * t by omega, show 1 < 2 * t by omega,
    show t - 1 < 2 * t by omega, show t < 2 * t by omega, show 2 * t - 1 < 2 * t by omega] using h

/-! ## Small witnesses and the full positive direction -/

theorem realized_col (a b P p : ℕ) (hn : a + b ≤ 11)
    (h : connB a b P = true ∧ moT a P (trTab a b P (a + b)) b = p) : Realized p := by
  have hc := (connB_iff a b P).mp h.1
  exact ⟨a + b, colGraph a b P, inferInstance, hc, ⟨colColoring a b P⟩,
    (mostar_eq_moT hn hc).trans h.2⟩

/-- The small witnesses are paths, even cycles with a leaf, and the cube minus one vertex. -/
theorem positive (p : ℕ) (hp : p ≠ 1 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 13) : Realized p := by
  by_cases he : p % 2 = 0
  · by_cases hlarge : 6 ≤ p
    · obtain ⟨t, ht, rfl⟩ : ∃ t, 2 ≤ t ∧ p = 2 * t + 2 := ⟨p / 2 - 1, by omega, by omega⟩
      exact even_cycle ht
    rcases show p = 0 ∨ p = 2 ∨ p = 4 by omega with rfl | rfl | rfl
    · exact realized_col 1 1 1 0 (by decide) (by decide +kernel)
    · exact realized_col 1 2 3 2 (by decide) (by decide +kernel)
    · exact realized_col 2 2 7 4 (by decide) (by decide +kernel)
  · by_cases hlarge : 17 ≤ p
    · obtain ⟨t, ht, rfl⟩ : ∃ t, 3 ≤ t ∧ p = 2 * t + 11 := ⟨p / 2 - 5, by omega, by omega⟩
      exact odd_cycle ht
    rcases show p = 7 ∨ p = 9 ∨ p = 11 ∨ p = 15 by omega with rfl | rfl | rfl | rfl
    · exact realized_col 2 3 31 7 (by decide) (by decide +kernel)
    · exact realized_col 3 4 4011 9 (by decide) (by decide +kernel)
    · exact realized_col 3 4 883 11 (by decide) (by decide +kernel)
    · exact realized_col 4 5 105571 15 (by decide) (by decide +kernel)

end MostarBip

namespace MostarBip

open SimpleGraph

/-- The columns 3, 5, 6 and 7 give the cube with one vertex removed. -/
theorem nine : (colGraph 3 4 4011).Connected ∧ (colGraph 3 4 4011).IsBipartite ∧
    mostar (colGraph 3 4 4011) = 9 := by
  have hc : (colGraph 3 4 4011).Connected := (connB_iff ..).mp (by decide +kernel)
  refine ⟨hc, (colColoring 3 4 4011).colorable, ?_⟩
  rw [mostar_eq_moT (by decide) hc]
  decide +kernel

/-- Problem 6 of arXiv:2312.13083v1, with the connectedness convention of Section 2. -/
theorem main (p : ℕ) :
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ _ : DecidableRel G.Adj,
      G.Connected ∧ G.IsBipartite ∧ mostar G = p) ↔
    p ≠ 1 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 13 := by
  constructor
  · rintro ⟨n, G, inst, hc, hb, rfl⟩
    let c : G.Coloring Bool := Colorable.toColoring hb (by decide)
    have hs := odd_index_ge_seven hc c
    exact ⟨by omega, by omega, by omega, no_thirteen hc c⟩
  · intro hp
    obtain ⟨n, G, inst, hc, ⟨c⟩, h⟩ := positive p hp
    exact ⟨n, G, inst, hc, c.colorable, h⟩

end MostarBip
