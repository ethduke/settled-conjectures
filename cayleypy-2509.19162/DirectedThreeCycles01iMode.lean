import Mathlib

/-!
Directed 3-cycles (0 1 i) on the alternating group: arXiv 2509.19162 (CayleyPy Growth), Table 4,
row (01i), Mode column `n-1` (marked there as a conjecture).

The value fails at `n = 29`. The Mode column says that the most frequent distance from the identity in
the Cayley digraph of `A_n` with the generators `(0 1 i)`, `i = 2, ..., n-1`, without inverses, is
`n - 1`. The paper fits such values on its data for small `n` and gives them as conjectures for large
`n`. For `n = 29` the value is not correct (`growth_lt`, `mode_refuted`): the layer at distance `28` has
`1178261929523287556251595867655` vertices and the layer at distance `29` has
`1179481813650500948509671836100` vertices (`growth_29_28`, `growth_29_29`).

Proof. The first part is a trimmed copy of `DirectedThreeCycles01i.lean` up to the exact metric
`dist_eq_F` (the distance of an even permutation is `F` of its class data). The new part counts the
permutations with given class data. The key of a permutation (`keyOf`) is its class data with the
other cycle lengths as a multiset; it does not depend on the chosen cycle data (`keyOf_perm`).
Removing the successor of `0` (or `1`) from its cycle is a bijection that shortens an arc by one
(`cnt_arcA`, `cnt_arcB`), multiplying by the swap of `0` and `1` joins the two cycles (`cnt_join`),
and the remaining permutations are counted by Mathlib's `Equiv.Perm.card_of_cycleType`
(`cnt_formula`). Summing over all keys (`keyList`, built from the partitions `parts`) gives the
layer size as a computable sum `layerC` (`growth_eq`), which the kernel evaluates for `n = 29`.
This file proves the failure only for `n = 29`; it does not prove that `n - 1` is not the mode for all
large `n`.
-/

namespace CayleyPy01iMode

open Equiv Equiv.Perm

/-! Top-level definitions (the faithful statement) -/

/-- The generator `(0 1 x)` of `Fin n` for `2 ≤ x < n`: it sends `0` to `1`, `1` to `x` and `x` to
`0`. In CayleyPy (`three_cycles_01i(n, add_inverses=False)`) it is the array `perm` with
`perm[0] = 1`, `perm[1] = x`, `perm[x] = 0`, read as the map `j ↦ perm[j]`. -/
def gen {n : ℕ} (x : Fin n) (hx : 2 ≤ x.val) : Perm (Fin n) :=
  List.formPerm [⟨0, by have := x.isLt; omega⟩, ⟨1, by have := x.isLt; omega⟩, x]

/-- The generating set: the `n - 2` permutations `(0 1 x)`, `2 ≤ x < n`, without inverses. -/
def gens (n : ℕ) : Set (Perm (Fin n)) :=
  {τ | ∃ (x : Fin n) (hx : 2 ≤ x.val), τ = gen x hx}

/-- `w` is a word in the generators whose product is `σ`. -/
def IsWord (n : ℕ) (w : List (Perm (Fin n))) (σ : Perm (Fin n)) : Prop :=
  (∀ τ ∈ w, τ ∈ gens n) ∧ w.prod = σ

/-- The distance of `σ` from the identity in the Cayley digraph: the least number of generators
whose product is `σ`.

Left or right action does not matter. In the right Cayley digraph the edges are `τ → τ * s`, in
the left one `τ → s * τ` (`s` a generator). A path from the identity to `σ` with labels
`s_1, ..., s_k` gives `σ = s_1 * ... * s_k` (right) or `σ = s_k * ... * s_1` (left); in both
cases `σ` is a product of `k` generators, and every such product is the end of a path of length
`k`. So both digraphs have this distance from the identity. Both digraphs are vertex transitive
(`τ ↦ ρ * τ` is an automorphism of the right one, `τ ↦ τ * ρ` of the left one), so the layer
sizes seen from any vertex are those seen from the identity. CayleyPy applies a generator `s` to a
state as `new[j] = old[s[j]]`, that is `σ ↦ σ * s`. -/
noncomputable def dist (n : ℕ) (σ : Perm (Fin n)) : ℕ :=
  sInf {k | ∃ w, IsWord n w σ ∧ w.length = k}

open Classical in
/-- The growth function: the number of vertices of the Cayley digraph of `A_n` (the even
permutations, `reachable_iff`) at distance `d` from the identity. -/
noncomputable def growth (n d : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Perm (Fin n) => sign σ = 1 ∧ dist n σ = d)).card

/-! Class data and the metric (abstract: no permutations) -/

/-- Class data. `S` says whether `0` and `1` lie in one cycle. If not (`S = false`, a D-class), the
cycles of `0` and `1` have lengths `a + 1` and `b + 1`. If yes (`S = true`, an S-class), the cycle
is `(0 a_1 ... a_a 1 b_1 ... b_b)`. `J` has one job `l + 1` for each other cycle of length
`l ≥ 2`. -/
structure Cls where
  S : Bool
  a : ℕ
  b : ℕ
  J : List ℕ

/-- The base count `I`; it has the parity of the permutation (`St.sign_perm`). -/
def Cls.I (c : Cls) : ℕ := c.a + c.b + c.J.sum + (if c.S then 1 else 0)

/-- `Bal a b J`: the jobs split into two groups `JA`, `JB` with `a + sum JA = b + sum JB`. -/
def Bal (a b : ℕ) (J : List ℕ) : Prop :=
  ∃ JA JB : List ℕ, J.Perm (JA ++ JB) ∧ a + JA.sum = b + JB.sum

open Classical in
/-- The exact metric `F = I + [D-class, not balanced] - [S-class, odd-balanced]`. A D-class is
balanced if `Bal a b J`; an S-class is odd-balanced if `Bal a (b + 1) J`. -/
noncomputable def Cls.F (c : Cls) : ℕ :=
  if c.S then (if Bal c.a (c.b + 1) c.J then c.I - 1 else c.I)
  else (if Bal c.a c.b c.J then c.I else c.I + 1)

/-- Well formed: every job is at least `3` (cycles of length at least `2`). -/
def Cls.WF (c : Cls) : Prop := ∀ j ∈ c.J, 3 ≤ j

/-- The class fits in `n` points: `a + b + 2` points on the cycles of `0` and `1` plus `l` points
for each job `l + 1`. -/
def Cls.Fits (c : Cls) (n : ℕ) : Prop :=
  c.a + c.b + 2 + (c.J.map (fun j => j - 1)).sum ≤ n

/-- The position of the moved point `x` in the class: `inA k` is `x = a_k`, `inB j` is
`x = b_j`, `inO i` is `x` in the `i`-th other cycle, `fix` is `x` a fixed point. -/
inductive Pos where
  | inA (k : ℕ)
  | inB (j : ℕ)
  | inO (i : ℕ)
  | fix

/-- The positions that exist in the class `c`. -/
def Cls.PosOK (c : Cls) : Pos → Prop
  | Pos.inA k => 1 ≤ k ∧ k ≤ c.a
  | Pos.inB j => 1 ≤ j ∧ j ≤ c.b
  | Pos.inO i => i < c.J.length
  | Pos.fix => True

/-- The move table (Lemma T) on class data; the same formulas serve D- and S-classes. -/
def Cls.step (c : Cls) : Pos → Cls
  | Pos.inA k => ⟨!c.S, c.b, c.a - k, c.J ++ (if 2 ≤ k then [k + 1] else [])⟩
  | Pos.inB j => ⟨c.S, c.a + j, c.b - j, c.J⟩
  | Pos.inO i => ⟨!c.S, c.b, c.a + (c.J.getD i 0 - 1), c.J.eraseIdx i⟩
  | Pos.fix => ⟨!c.S, c.b, c.a + 1, c.J⟩


/-! Concrete cycle data (permutations of `Fin (m + 2)`) -/

/-- Concrete cycle data: the flag `S`, the arcs `A`, `B` and the other cycles `O`. -/
structure St (m : ℕ) where
  S : Bool
  A : List (Fin (m + 2))
  B : List (Fin (m + 2))
  O : List (List (Fin (m + 2)))

/-- All listed points are distinct, and every other cycle has length at least `2`. -/
def St.Valid {m : ℕ} (s : St m) : Prop :=
  (0 :: 1 :: (s.A ++ s.B ++ s.O.flatten)).Nodup ∧ ∀ c ∈ s.O, 2 ≤ c.length

/-- The permutation of cycle data: the cycle `(0 A 1 B)` if `S`, else the cycles `(0 A)` and
`(1 B)`, times the other cycles. `List.formPerm l` sends each entry of `l` to the next one and the
last to the first. -/
def St.perm {m : ℕ} (s : St m) : Perm (Fin (m + 2)) :=
  (if s.S then (0 :: (s.A ++ 1 :: s.B)).formPerm
    else (0 :: s.A).formPerm * (1 :: s.B).formPerm) * (s.O.map List.formPerm).prod

/-- The class of cycle data. -/
def St.cls {m : ℕ} (s : St m) : Cls :=
  ⟨s.S, s.A.length, s.B.length, s.O.map (fun c => c.length + 1)⟩

/-- The generator `(0 1 x)` of `Fin (m + 2)` as a product of two transpositions (see `gen_eq_g`). -/
def g {m : ℕ} (x : Fin (m + 2)) : Perm (Fin (m + 2)) := swap 0 1 * swap 1 x

/-- `ReachIn k σ τ`: `τ = σ * g x_1 * ... * g x_k` for some `2 ≤ x_i`. -/
def ReachIn {m : ℕ} : ℕ → Perm (Fin (m + 2)) → Perm (Fin (m + 2)) → Prop
  | 0, σ, τ => σ = τ
  | k + 1, σ, τ => ∃ x : Fin (m + 2), 2 ≤ x.val ∧ ReachIn k (σ * g x) τ


/-! Proved base facts -/

theorem gen_eq_g {m : ℕ} (x : Fin (m + 2)) (hx : 2 ≤ x.val) : gen x hx = g x := by
  have h0 : (⟨0, by omega⟩ : Fin (m + 2)) = 0 := Fin.ext (by simp)
  have h1 : (⟨1, by omega⟩ : Fin (m + 2)) = 1 := Fin.ext (by simp)
  simp only [gen, g, List.formPerm_cons_cons, List.formPerm_singleton, mul_one, h0, h1]

/-- Splitting a list at an inner point `b`. -/
theorem formPerm_append_cons {α : Type*} [DecidableEq α] (l v : List α) (b : α)
    (hl : l ≠ []) :
    (l ++ b :: v).formPerm = (l ++ [b]).formPerm * (b :: v).formPerm := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x t ih =>
    cases t with
    | nil => simp [List.formPerm_cons_cons]
    | cons y t =>
      simp only [List.cons_append, List.formPerm_cons_cons] at ih ⊢
      rw [ih (by simp), mul_assoc]

/-- Rotation invariance in the form `l1 ++ l2` to `l2 ++ l1`. -/
theorem formPerm_append_comm {α : Type*} [DecidableEq α] (l1 l2 : List α)
    (h : (l1 ++ l2).Nodup) : (l1 ++ l2).formPerm = (l2 ++ l1).formPerm := by
  rw [← List.rotate_append_length_eq l1 l2, List.formPerm_rotate _ h]

/-- Split: `(a l1 b l2) * (a b) = (b l1) (a l2)`. -/
theorem formPerm_split {α : Type*} [DecidableEq α] (a b : α) (l1 l2 : List α)
    (h : (a :: (l1 ++ b :: l2)).Nodup) :
    (a :: (l1 ++ b :: l2)).formPerm * swap a b = (b :: l1).formPerm * (a :: l2).formPerm := by
  have key : ∀ (a b : α) (u v : List α), (a :: (u ++ b :: v)).Nodup →
      (a :: (u ++ b :: v)).formPerm = swap b a * (a :: u).formPerm * (b :: v).formPerm := by
    intro a b u v hn
    have e1 : (a :: (u ++ b :: v)) = (a :: u) ++ b :: v := by simp
    rw [e1, formPerm_append_cons _ _ _ (by simp)]
    have hn' : ((a :: u) ++ [b]).Nodup := by
      rw [e1] at hn
      have := hn.sublist
        (List.Sublist.append_left (List.Sublist.cons_cons b (List.nil_sublist v)) _)
      simpa using this
    rw [formPerm_append_comm _ _ hn']
    simp [List.formPerm_cons_cons, mul_assoc]
  have hr : ((a :: (l1 ++ b :: l2)).reverse).formPerm =
      (a :: (l2.reverse ++ b :: l1.reverse)).formPerm := by
    have e : (a :: (l1 ++ b :: l2)).reverse = (l2.reverse ++ b :: l1.reverse) ++ [a] := by simp
    rw [e, formPerm_append_comm _ _ (by rw [← e]; exact List.nodup_reverse.2 h)]
    simp
  have hn2 : (a :: (l2.reverse ++ b :: l1.reverse)).Nodup := by
    have e : (a :: (l1 ++ b :: l2)).reverse = (l2.reverse ++ b :: l1.reverse) ++ [a] := by simp
    have h2 := List.nodup_reverse.2 h
    rw [e] at h2
    have := (List.nodup_append_comm.1 h2)
    simpa using this
  have k2 := key a b l2.reverse l1.reverse hn2
  rw [← hr, List.formPerm_reverse] at k2
  have k3 : (a :: (l1 ++ b :: l2)).formPerm * swap a b =
      ((a :: l2.reverse).formPerm * (b :: l1.reverse).formPerm)⁻¹ := by
    rw [← inv_inv (a :: (l1 ++ b :: l2)).formPerm, k2]
    simp [mul_inv_rev, mul_assoc, swap_comm]
  rw [k3, mul_inv_rev, ← List.formPerm_reverse, ← List.formPerm_reverse]
  have hb : (l1 ++ [b]).Nodup := by
    have : (l1 ++ [b]).Sublist (a :: (l1 ++ b :: l2)) :=
      List.Sublist.cons a
        (List.Sublist.append_left (List.Sublist.cons_cons b (List.nil_sublist l2)) l1)
    exact h.sublist this
  have ha : (l2 ++ [a]).Nodup := by
    have h3 : (a :: (l1 ++ b :: l2)).Nodup := h
    rw [List.nodup_cons] at h3
    rw [List.nodup_append]
    refine ⟨(h3.2.sublist (List.sublist_append_right _ _)).of_cons, by simp, ?_⟩
    intro x hx y hy
    simp at hy
    subst hy
    rintro rfl
    exact h3.1 (by simp [hx])
  simp only [List.reverse_cons, List.reverse_reverse]
  rw [formPerm_append_comm _ _ hb, formPerm_append_comm _ _ ha]
  rfl

/-- Merge: `(b l1) (a l2) * (a b) = (a l1 b l2)`. -/
theorem formPerm_merge {α : Type*} [DecidableEq α] (a b : α) (l1 l2 : List α)
    (h : (a :: (l1 ++ b :: l2)).Nodup) :
    (b :: l1).formPerm * (a :: l2).formPerm * swap a b = (a :: (l1 ++ b :: l2)).formPerm := by
  rw [← formPerm_split a b l1 l2 h, mul_assoc, swap_mul_self, mul_one]

/-! Group A: abstract arithmetic on class data (Lemmas P, R, A, W; no permutations). -/

/-- Swapping the two sides of a split. -/
theorem bal_symm {u v : ℕ} {J : List ℕ} (h : Bal u v J) : Bal v u J := by
  obtain ⟨JA, JB, hp, hs⟩ := h
  exact ⟨JB, JA, hp.trans List.perm_append_comm, hs.symm⟩

/-- Changing both offsets by the same amount. -/
theorem bal_shift {u v u' v' : ℕ} {J : List ℕ} (h : Bal u v J) (e : u' + v = u + v') :
    Bal u' v' J := by
  obtain ⟨JA, JB, hp, hs⟩ := h
  exact ⟨JA, JB, hp, by omega⟩

/-- The default value is not used inside the list. -/
theorem getD_eq {J : List ℕ} {i : ℕ} (hi : i < J.length) : J.getD i 0 = J[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Removing the job `J[i]` removes it from the sum. -/
theorem sum_eraseIdx (J : List ℕ) (i : ℕ) (hi : i < J.length) :
    J[i] + (J.eraseIdx i).sum = J.sum := by
  have := (List.getElem_cons_eraseIdx_perm hi).sum_eq
  simp only [List.sum_cons] at this
  exact this

/-- A split of `J.eraseIdx i`, with the job `J[i]` added to the second side, gives a split of
`J`. -/
theorem bal_of_eraseIdx {u v : ℕ} {J : List ℕ} (i : ℕ) (hi : i < J.length)
    (h : Bal u (v + J[i]) (J.eraseIdx i)) : Bal v u J := by
  obtain ⟨JA, JB, hp, hs⟩ := h
  refine ⟨J[i] :: JB, JA, ?_, ?_⟩
  · exact (List.getElem_cons_eraseIdx_perm hi).symm.trans
      ((hp.trans List.perm_append_comm).cons _)
  · simp only [List.sum_cons]
    omega

/-- A split of `J` with a job `x` on the first side gives a split of `J` without `x`. -/
theorem bal_eraseIdx_of_cons {u v x : ℕ} {J JA JB : List ℕ} (hp : J.Perm ((x :: JA) ++ JB))
    (hs : u + (x :: JA).sum = v + JB.sum) :
    ∃ i, ∃ hi : i < J.length, J[i] = x ∧ Bal v (u + x) (J.eraseIdx i) := by
  have hm : x ∈ J := hp.symm.subset (by simp)
  obtain ⟨i, hi, hx⟩ := List.mem_iff_getElem.1 hm
  refine ⟨i, hi, hx, JB, JA, ?_, ?_⟩
  · have h1 := (List.getElem_cons_eraseIdx_perm hi).trans hp
    rw [hx, List.cons_append] at h1
    exact (List.Perm.cons_inv h1).trans List.perm_append_comm
  · simp only [List.sum_cons] at hs
    omega

/-- Each job `j ≥ 3` has weight `j - 1 ≥ 2`, with equality only for jobs `3`. -/
theorem jobs_facts (J : List ℕ) (h : ∀ j ∈ J, 3 ≤ j) :
    J.sum = (J.map (fun j => j - 1)).sum + J.length ∧
    2 * J.length ≤ (J.map (fun j => j - 1)).sum ∧
    ((J.map (fun j => j - 1)).sum = 2 * J.length → ∀ j ∈ J, j = 3) := by
  induction J with
  | nil => simp
  | cons x t ih =>
    have hx := h x (by simp)
    obtain ⟨h1, h2, h3⟩ := ih (fun j hj => h j (by simp [hj]))
    simp only [List.sum_cons, List.map_cons, List.length_cons, List.mem_cons]
    refine ⟨by omega, by omega, fun e j hj => ?_⟩
    rcases hj with rfl | hj
    · omega
    · exact h3 (by omega) j hj

/-- A list of jobs `3` sums to three times its length. -/
theorem sum_all3 (l : List ℕ) (h : ∀ x ∈ l, x = 3) : l.sum = 3 * l.length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.sum_cons, List.length_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    ring

/-- With jobs `3` only, every split sum is a multiple of `3`. -/
theorem not_bal_all3 (u v : ℕ) (J : List ℕ) (hJ : ∀ x ∈ J, x = 3) (h : u % 3 ≠ v % 3) :
    ¬ Bal u v J := by
  rintro ⟨JA, JB, hp, hs⟩
  have hA := sum_all3 JA (fun x hx => hJ x (hp.symm.subset (List.mem_append_left _ hx)))
  have hB := sum_all3 JB (fun x hx => hJ x (hp.symm.subset (List.mem_append_right _ hx)))
  omega

/-- An even number of jobs `3` splits evenly. -/
theorem bal_all3 (J : List ℕ) (hJ : ∀ x ∈ J, x = 3) (he : Even J.length) : Bal 0 0 J := by
  obtain ⟨t, ht⟩ := he
  have e : J = List.replicate t 3 ++ List.replicate t 3 := by
    rw [List.replicate_append_replicate, ← ht]
    exact List.eq_replicate_iff.2 ⟨rfl, hJ⟩
  refine ⟨List.replicate t 3, List.replicate t 3, ?_, rfl⟩
  rw [e]

/-- Only the identity class has `F = 0`. -/
theorem F_eq_zero (c : Cls) (hc : c.WF) (h : c.F = 0) : c = ⟨false, 0, 0, []⟩ := by
  obtain ⟨S, a, b, J⟩ := c
  obtain ⟨h1, h2, -⟩ := jobs_facts J hc
  cases S
  · simp only [Cls.F, Cls.I, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with hb
    · have hN : J.length = 0 := by omega
      rw [List.length_eq_zero_iff] at hN
      subst hN
      have ha : a = 0 := by omega
      have hb' : b = 0 := by omega
      subst ha hb'
      rfl
  · simp only [Cls.F, Cls.I, ↓reduceIte] at h
    split_ifs at h with hb
    · have hN : J.length = 0 := by omega
      rw [List.length_eq_zero_iff] at hN
      subst hN
      have ha : a = 0 := by omega
      have hb' : b = 0 := by omega
      subst ha hb'
      exact absurd hb (not_bal_all3 0 (0 + 1) [] (by simp) (by norm_num))

open Classical in
/-- `F` of a D-class. -/
theorem F_D (a b : ℕ) (J : List ℕ) :
    (⟨false, a, b, J⟩ : Cls).F = if Bal a b J then a + b + J.sum else a + b + J.sum + 1 := by
  simp [Cls.F, Cls.I]

open Classical in
/-- `F` of an S-class. -/
theorem F_S (a b : ℕ) (J : List ℕ) :
    (⟨true, a, b, J⟩ : Cls).F = if Bal a (b + 1) J then a + b + J.sum else a + b + J.sum + 1 := by
  simp [Cls.F, Cls.I]

/-- The efficient move `inA 1`. -/
theorem step_inA1 (S : Bool) (a b : ℕ) (J : List ℕ) :
    (⟨S, a, b, J⟩ : Cls).step (Pos.inA 1) = ⟨!S, b, a - 1, J⟩ := by
  simp [Cls.step]

/-- The absorbing move `inO i`. -/
theorem step_inO (S : Bool) (a b : ℕ) (J : List ℕ) (i : ℕ) (hi : i < J.length) :
    (⟨S, a, b, J⟩ : Cls).step (Pos.inO i) = ⟨!S, b, a + (J[i] - 1), J.eraseIdx i⟩ := by
  simp only [Cls.step, getD_eq hi]

/-- The move `inA k` with `k ≥ 2` creates the job `k + 1`. -/
theorem step_inA2 (S : Bool) (a b : ℕ) (J : List ℕ) (k : ℕ) (hk : 2 ≤ k) :
    (⟨S, a, b, J⟩ : Cls).step (Pos.inA k) = ⟨!S, b, a - k, J ++ [k + 1]⟩ := by
  simp [Cls.step, hk]

/-- Lemma P: one move lowers `F` by at most one. -/
theorem lemmaP (c : Cls) (hc : c.WF) (p : Pos) (hp : c.PosOK p) : c.F ≤ (c.step p).F + 1 := by
  obtain ⟨S, a, b, J⟩ := c
  simp only [Cls.WF] at hc
  cases S <;> cases p <;> simp only [Cls.PosOK] at hp
  · rename_i k
    rcases Nat.lt_or_ge k 2 with hk | hk
    · obtain rfl : k = 1 := by omega
      rw [step_inA1, Bool.not_false, F_D, F_S]
      by_cases h1 : Bal a b J
      · rw [if_pos h1]
        split_ifs <;> omega
      · have h2 : ¬ Bal b (a - 1 + 1) J := fun h2 => h1 (bal_symm (bal_shift h2 (by omega)))
        rw [if_neg h1, if_neg h2]
        omega
    · rw [step_inA2 _ _ _ _ _ hk, Bool.not_false, F_D, F_S]
      simp only [List.sum_append, List.sum_cons, List.sum_nil]
      split_ifs <;> omega
  · simp only [Cls.step]
    rw [F_D, F_D]
    split_ifs <;> omega
  · rename_i i
    have hs := sum_eraseIdx J i hp
    have h3 := hc _ (List.getElem_mem hp)
    rw [step_inO _ _ _ _ _ hp, Bool.not_false, F_D, F_S]
    by_cases h1 : Bal a b J
    · rw [if_pos h1]
      split_ifs <;> omega
    · have h2 : ¬ Bal b (a + (J[i] - 1) + 1) (J.eraseIdx i) :=
        fun h2 => h1 (bal_of_eraseIdx i hp (bal_shift h2 (by omega)))
      rw [if_neg h1, if_neg h2]
      omega
  · simp only [Cls.step, Bool.not_false]
    rw [F_D, F_S]
    split_ifs <;> omega
  · rename_i k
    rcases Nat.lt_or_ge k 2 with hk | hk
    · obtain rfl : k = 1 := by omega
      rw [step_inA1, Bool.not_true, F_S, F_D]
      by_cases h1 : Bal a (b + 1) J
      · rw [if_pos h1]
        split_ifs <;> omega
      · have h2 : ¬ Bal b (a - 1) J := fun h2 => h1 (bal_shift (bal_symm h2) (by omega))
        rw [if_neg h1, if_neg h2]
        omega
    · rw [step_inA2 _ _ _ _ _ hk, Bool.not_true, F_S, F_D]
      simp only [List.sum_append, List.sum_cons, List.sum_nil]
      split_ifs <;> omega
  · simp only [Cls.step]
    rw [F_S, F_S]
    split_ifs <;> omega
  · rename_i i
    have hs := sum_eraseIdx J i hp
    have h3 := hc _ (List.getElem_mem hp)
    rw [step_inO _ _ _ _ _ hp, Bool.not_true, F_S, F_D]
    by_cases h1 : Bal a (b + 1) J
    · rw [if_pos h1]
      split_ifs <;> omega
    · have h2 : ¬ Bal b (a + (J[i] - 1)) (J.eraseIdx i) :=
        fun h2 => h1 (bal_of_eraseIdx i hp (bal_shift h2 (by omega)))
      rw [if_neg h1, if_neg h2]
      omega
  · simp only [Cls.step, Bool.not_true]
    rw [F_S, F_D]
    split_ifs <;> omega

/-- A nonempty job list has a job at index `0`. -/
theorem length_pos_of_ne_nil {J : List ℕ} (h : J ≠ []) : 0 < J.length := by
  cases J with
  | nil => exact absurd rfl h
  | cons x t => simp

/-- Lemma R: on an even class with `F > 0` some move (not a fixed point) lowers `F` by one. -/
theorem lemmaR (c : Cls) (hc : c.WF) (he : Even c.I) (h : 0 < c.F) :
    ∃ p : Pos, p ≠ Pos.fix ∧ c.PosOK p ∧ (c.step p).F + 1 = c.F := by
  obtain ⟨S, a, b, J⟩ := c
  simp only [Cls.WF] at hc
  obtain ⟨r, hr⟩ := he
  cases S
  · simp only [Cls.I, Bool.false_eq_true, ↓reduceIte] at hr
    rw [F_D] at h ⊢
    by_cases hB : Bal a b J
    · rw [if_pos hB] at h ⊢
      obtain ⟨JA, JB, hp, hs⟩ := hB
      rcases JA with _ | ⟨x, JA⟩
      · have hsum := hp.sum_eq
        simp only [List.nil_append, List.sum_nil] at hsum hs
        have ha : 1 ≤ a := by omega
        have hb2 : Bal b (a - 1 + 1) J := ⟨JB, [], by simpa using hp, by simp only [List.sum_nil]; omega⟩
        refine ⟨Pos.inA 1, by simp, by simp only [Cls.PosOK]; omega, ?_⟩
        rw [step_inA1, Bool.not_false, F_S, if_pos hb2]
        omega
      · obtain ⟨i, hi, hx, hb⟩ := bal_eraseIdx_of_cons hp hs
        have hs2 := sum_eraseIdx J i hi
        have h3 := hc _ (List.getElem_mem hi)
        refine ⟨Pos.inO i, by simp, by simp only [Cls.PosOK]; omega, ?_⟩
        rw [step_inO _ _ _ _ _ hi, Bool.not_false, F_S, if_pos (bal_shift hb (by omega))]
        omega
    · rw [if_neg hB] at h ⊢
      by_cases ha : 1 ≤ a
      · have hb2 : ¬ Bal b (a - 1 + 1) J := fun h2 => hB (bal_symm (bal_shift h2 (by omega)))
        refine ⟨Pos.inA 1, by simp, by simp only [Cls.PosOK]; omega, ?_⟩
        rw [step_inA1, Bool.not_false, F_S, if_neg hb2]
        omega
      · obtain rfl : a = 0 := by omega
        by_cases hJ : J = []
        · subst hJ
          simp only [List.sum_nil] at hr
          have hb0 : b ≠ 0 := by
            rintro rfl
            exact hB ⟨[], [], List.Perm.refl _, rfl⟩
          have hb2 : Bal (0 + b / 2) (b - b / 2) [] :=
            ⟨[], [], List.Perm.refl _, by simp only [List.sum_nil]; omega⟩
          refine ⟨Pos.inB (b / 2), by simp, by simp only [Cls.PosOK]; omega, ?_⟩
          simp only [Cls.step]
          rw [F_D, if_pos hb2]
          simp only [List.sum_nil]
          omega
        · have h0 := length_pos_of_ne_nil hJ
          have hs2 := sum_eraseIdx J 0 h0
          have h3 := hc _ (List.getElem_mem h0)
          have hb2 : ¬ Bal b (0 + (J[0] - 1) + 1) (J.eraseIdx 0) :=
            fun h2 => hB (bal_of_eraseIdx 0 h0 (bal_shift h2 (by omega)))
          refine ⟨Pos.inO 0, by simp, by simp only [Cls.PosOK]; omega, ?_⟩
          rw [step_inO _ _ _ _ _ h0, Bool.not_false, F_S, if_neg hb2]
          omega
  · simp only [Cls.I, ↓reduceIte] at hr
    rw [F_S] at h ⊢
    by_cases hB : Bal a (b + 1) J
    · rw [if_pos hB] at h ⊢
      obtain ⟨JA, JB, hp, hs⟩ := hB
      rcases JA with _ | ⟨x, JA⟩
      · have hsum := hp.sum_eq
        simp only [List.nil_append, List.sum_nil] at hsum hs
        have hb2 : Bal b (a - 1) J := ⟨JB, [], by simpa using hp, by simp only [List.sum_nil]; omega⟩
        refine ⟨Pos.inA 1, by simp, by simp only [Cls.PosOK]; omega, ?_⟩
        rw [step_inA1, Bool.not_true, F_D, if_pos hb2]
        omega
      · obtain ⟨i, hi, hx, hb⟩ := bal_eraseIdx_of_cons hp hs
        have hs2 := sum_eraseIdx J i hi
        have h3 := hc _ (List.getElem_mem hi)
        refine ⟨Pos.inO i, by simp, by simp only [Cls.PosOK]; omega, ?_⟩
        rw [step_inO _ _ _ _ _ hi, Bool.not_true, F_D, if_pos (bal_shift hb (by omega))]
        omega
    · rw [if_neg hB] at h ⊢
      by_cases ha : 1 ≤ a
      · have hb2 : ¬ Bal b (a - 1) J := fun h2 => hB (bal_shift (bal_symm h2) (by omega))
        refine ⟨Pos.inA 1, by simp, by simp only [Cls.PosOK]; omega, ?_⟩
        rw [step_inA1, Bool.not_true, F_D, if_neg hb2]
        omega
      · obtain rfl : a = 0 := by omega
        by_cases hJ : J = []
        · subst hJ
          simp only [List.sum_nil] at hr
          have hb2 : Bal (0 + (b + 1) / 2) (b - (b + 1) / 2 + 1) [] :=
            ⟨[], [], List.Perm.refl _, by simp only [List.sum_nil]; omega⟩
          refine ⟨Pos.inB ((b + 1) / 2), by simp, by simp only [Cls.PosOK]; omega, ?_⟩
          simp only [Cls.step]
          rw [F_S, if_pos hb2]
          simp only [List.sum_nil]
          omega
        · have h0 := length_pos_of_ne_nil hJ
          have hs2 := sum_eraseIdx J 0 h0
          have h3 := hc _ (List.getElem_mem h0)
          have hb2 : ¬ Bal b (0 + (J[0] - 1)) (J.eraseIdx 0) :=
            fun h2 => hB (bal_of_eraseIdx 0 h0 (bal_shift h2 (by omega)))
          refine ⟨Pos.inO 0, by simp, by simp only [Cls.PosOK]; omega, ?_⟩
          rw [step_inO _ _ _ _ _ h0, Bool.not_true, F_D, if_neg hb2]
          omega

/-! Group C: cycle toolkit, decomposition, sign, identity, realization. -/

theorem commute_formPerm {α : Type*} [DecidableEq α] (l1 l2 : List α)
    (h : ∀ x ∈ l1, x ∉ l2) :
    Commute l1.formPerm l2.formPerm := by
  apply Equiv.Perm.Disjoint.commute
  intro x
  by_cases hx : x ∈ l1
  · exact Or.inr (List.formPerm_apply_of_notMem (h x hx))
  · exact Or.inl (List.formPerm_apply_of_notMem hx)

theorem prodO_apply {α : Type*} [DecidableEq α] (O : List (List α)) (x : α)
    (h : x ∉ O.flatten) :
    (O.map List.formPerm).prod x = x := by
  induction O with
  | nil => simp
  | cons c O ih =>
    simp only [List.flatten_cons, List.mem_append, not_or] at h
    simp only [List.map_cons, List.prod_cons, Perm.mul_apply, ih h.2]
    exact List.formPerm_apply_of_notMem h.1

theorem commute_prodO {α : Type*} [DecidableEq α] (l : List α) (O : List (List α))
    (h : ∀ x ∈ l, x ∉ O.flatten) : Commute l.formPerm (O.map List.formPerm).prod := by
  induction O with
  | nil => simp
  | cons c O ih =>
    simp only [List.flatten_cons, List.mem_append, not_or] at h
    simp only [List.map_cons, List.prod_cons]
    exact Commute.mul_right (commute_formPerm l c (fun x hx => (h x hx).1))
      (ih (fun x hx => (h x hx).2))

theorem swap_mul_prodO {α : Type*} [DecidableEq α] (O : List (List α)) (x y : α)
    (hx : x ∉ O.flatten) (hy : y ∉ O.flatten) :
    (O.map List.formPerm).prod * swap x y = swap x y * (O.map List.formPerm).prod := by
  rw [Equiv.mul_swap_eq_swap_mul, prodO_apply O x hx, prodO_apply O y hy]

/-- Take the `i`-th other cycle to the front. -/
theorem prodO_eraseIdx {α : Type*} [DecidableEq α] (O : List (List α)) (h : O.flatten.Nodup)
    (i : ℕ) (hi : i < O.length) :
    (O.map List.formPerm).prod = (O[i]).formPerm * ((O.eraseIdx i).map List.formPerm).prod := by
  induction O generalizing i with
  | nil => simp at hi
  | cons c O ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [List.flatten_cons] at h
      have hO := (List.nodup_append.1 h)
      simp only [List.map_cons, List.prod_cons, List.getElem_cons_succ, List.eraseIdx_cons_succ]
      rw [ih hO.2.1 i hi, ← mul_assoc, ← mul_assoc]
      congr 1
      apply commute_formPerm
      intro x hx hx2
      exact hO.2.2 x hx x (List.mem_flatten.2 ⟨O[i], List.getElem_mem hi, hx2⟩) rfl

theorem sign_formPerm_cons {α : Type*} [DecidableEq α] [Fintype α] (x : α) (l : List α)
    (h : (x :: l).Nodup) : sign (x :: l).formPerm = (-1) ^ l.length := by
  induction l generalizing x with
  | nil => simp
  | cons y l ih =>
    rw [List.formPerm_cons_cons, Perm.sign_mul, ih y h.of_cons]
    have hxy : x ≠ y := by
      intro e; subst e; simp at h
    rw [Perm.sign_swap hxy, List.length_cons, pow_succ]
    simp

theorem sign_g {m : ℕ} (x : Fin (m + 2)) (hx : 2 ≤ x.val) : sign (g x) = 1 := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by
    intro e; have := congrArg Fin.val e; simp at this
  have h1x : (1 : Fin (m + 2)) ≠ x := by
    intro e; subst e; simp at hx
  simp [g, Perm.sign_mul, Perm.sign_swap h01, Perm.sign_swap h1x]

/-- The sign of a product of disjoint cycles of length at least `2`. -/
theorem sign_prodO {α : Type*} [DecidableEq α] [Fintype α] (O : List (List α))
    (h : O.flatten.Nodup) (hl : ∀ c ∈ O, 2 ≤ c.length) :
    sign (O.map List.formPerm).prod = (-1) ^ (O.map (fun c => c.length + 1)).sum := by
  induction O with
  | nil => simp
  | cons c O ih =>
    simp only [List.flatten_cons] at h
    have hO := List.nodup_append.1 h
    obtain ⟨x, l, rfl⟩ : ∃ x l, c = x :: l := by
      cases c with
      | nil => simp at hl
      | cons x l => exact ⟨x, l, rfl⟩
    simp only [List.map_cons, List.prod_cons, Perm.sign_mul, List.sum_cons, List.length_cons]
    rw [sign_formPerm_cons x l hO.1,
      ih hO.2.1 (fun c hc => hl c (List.mem_cons_of_mem _ hc))]
    rw [show l.length + 1 + 1 + (O.map (fun c => c.length + 1)).sum =
      l.length + (O.map (fun c => c.length + 1)).sum + 2 by omega, pow_add, pow_add]
    simp

theorem St.sign_perm {m : ℕ} (s : St m) (hs : s.Valid) : sign s.perm = (-1) ^ s.cls.I := by
  obtain ⟨S, A, B, O⟩ := s
  obtain ⟨hn, hO2⟩ := hs
  simp only at hn hO2
  have hn' := hn
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn'
  obtain ⟨⟨h01, ⟨h0A, h0B⟩, h0O⟩, ⟨⟨h1A, h1B⟩, h1O⟩, ⟨hAn, hBn, hAB⟩, hOn, hABO⟩ := hn'
  simp only [St.perm, St.cls, Cls.I]
  rw [Perm.sign_mul, sign_prodO O hOn hO2]
  cases S with
  | false =>
    have n1 : (0 :: A).Nodup := by
      simp only [List.nodup_cons]
      exact ⟨h0A, hAn⟩
    have n2 : (1 :: B).Nodup := by
      simp only [List.nodup_cons]
      exact ⟨h1B, hBn⟩
    simp only [Bool.false_eq_true, if_false]
    rw [Perm.sign_mul, sign_formPerm_cons 0 A n1, sign_formPerm_cons 1 B n2, ← pow_add, ← pow_add]
    simp
  | true =>
    have n1 : (0 :: (A ++ 1 :: B)).Nodup := by
      simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
      grind
    simp only [if_true]
    rw [sign_formPerm_cons 0 _ n1, ← pow_add]
    congr 1
    simp only [List.length_append, List.length_cons]
    omega

theorem St.cls_WF {m : ℕ} (s : St m) (hs : s.Valid) : s.cls.WF := by
  intro j hj
  simp only [St.cls, List.mem_map] at hj
  obtain ⟨c, hc, rfl⟩ := hj
  have := hs.2 c hc
  omega

theorem St.cls_fits {m : ℕ} (s : St m) (hs : s.Valid) : s.cls.Fits (m + 2) := by
  have h := hs.1.length_le_card
  simp only [Fintype.card_fin, List.length_cons, List.length_append, List.length_flatten] at h
  simp only [Cls.Fits, St.cls, List.map_map]
  have e : ((fun j => j - 1) ∘ fun c : List (Fin (m + 2)) => c.length + 1) = List.length := by
    funext c
    simp
  rw [e]
  omega

theorem St.perm_eq_one_iff {m : ℕ} (s : St m) (hs : s.Valid) :
    s.perm = 1 ↔ s.cls = ⟨false, 0, 0, []⟩ := by
  obtain ⟨S, A, B, O⟩ := s
  obtain ⟨hn, hO2⟩ := hs
  simp only at hn hO2
  have hn' := hn
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn'
  obtain ⟨⟨h01, ⟨h0A, h0B⟩, h0O⟩, ⟨⟨h1A, h1B⟩, h1O⟩, ⟨hAn, hBn, hAB⟩, hOn, hABO⟩ := hn'
  simp only [St.cls, Cls.mk.injEq, List.length_eq_zero_iff, List.map_eq_nil_iff]
  have hR0 := prodO_apply O 0 h0O
  have hR1 := prodO_apply O 1 h1O
  constructor
  · intro h
    have h0 := congrArg (fun f => f 0) h
    have h1 := congrArg (fun f => f 1) h
    simp only [St.perm, Perm.mul_apply, hR0, hR1, Perm.one_apply] at h0 h1
    cases S with
    | true =>
      exfalso
      have n1 : (0 :: (A ++ 1 :: B)).Nodup := by
        simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
        grind
      simp only [if_true] at h0
      have hne := (List.formPerm_apply_mem_ne_self_iff _ n1 0 List.mem_cons_self).2
        (by simp only [List.length_cons, List.length_append]; omega)
      exact hne h0
    | false =>
      simp only [Bool.false_eq_true, if_false, Perm.mul_apply] at h0 h1
      have n1 : (0 :: A).Nodup := by
        simp only [List.nodup_cons]
        exact ⟨h0A, hAn⟩
      have n2 : (1 :: B).Nodup := by
        simp only [List.nodup_cons]
        exact ⟨h1B, hBn⟩
      have hA : A = [] := by
        by_contra hA
        rw [List.formPerm_apply_of_notMem (x := 0) (l := 1 :: B)
          (by simp only [List.mem_cons, not_or]; exact ⟨h01, h0B⟩)] at h0
        have hne := (List.formPerm_apply_mem_ne_self_iff _ n1 0 List.mem_cons_self).2
          (by cases A with
              | nil => exact absurd rfl hA
              | cons y A => simp)
        exact hne h0
      have hB : B = [] := by
        by_contra hB
        have hm := List.formPerm_apply_mem_of_mem (l := 1 :: B) (x := 1) List.mem_cons_self
        rw [List.formPerm_apply_of_notMem (x := (1 :: B).formPerm 1) (l := 0 :: A)
          (by
            intro hx
            simp only [List.mem_cons] at hx hm
            rcases hx with hx | hx <;> rcases hm with hm | hm
            · exact h01 (hx.symm.trans hm)
            · exact h0B (hx ▸ hm)
            · exact h1A (hm ▸ hx)
            · exact hAB _ hx _ hm rfl)] at h1
        have hne := (List.formPerm_apply_mem_ne_self_iff _ n2 1 List.mem_cons_self).2
          (by cases B with
              | nil => exact absurd rfl hB
              | cons y B => simp)
        exact hne h1
      subst hA hB
      refine ⟨rfl, rfl, rfl, ?_⟩
      cases O with
      | nil => rfl
      | cons c O =>
        exfalso
        obtain ⟨x, l, rfl⟩ : ∃ x l, c = x :: l := by
          cases c with
          | nil => simp at hO2
          | cons x l => exact ⟨x, l, rfl⟩
        simp only [List.flatten_cons] at hOn
        have hc := List.nodup_append.1 hOn
        have hxO : x ∉ O.flatten := fun hx => hc.2.2 x List.mem_cons_self x hx rfl
        have hx := congrArg (fun f => f x) h
        simp only [St.perm, Bool.false_eq_true, if_false, List.formPerm_singleton, mul_one,
          List.map_cons, List.prod_cons, Perm.mul_apply, prodO_apply O x hxO,
          Perm.one_apply, one_mul] at hx
        have hne := (List.formPerm_apply_mem_ne_self_iff _ hc.1 x List.mem_cons_self).2
          (hO2 _ List.mem_cons_self)
        exact hne hx
  · rintro ⟨rfl, hA, hB, hO⟩
    subst hA hB hO
    simp [St.perm]

/-- Every permutation of a finite type is a product of disjoint cycles given by lists. -/
theorem exists_cycle_lists {α : Type*} [DecidableEq α] [Fintype α] (σ : Perm α) :
    ∃ L : List (List α), L.flatten.Nodup ∧ (∀ c ∈ L, 2 ≤ c.length) ∧
      (∀ x ∈ L.flatten, σ x ≠ x) ∧ (L.map List.formPerm).prod = σ := by
  induction σ using Equiv.Perm.cycle_induction_on with
  | base_one => exact ⟨[], by simp, by simp, by simp, by simp⟩
  | base_cycles σ hσ =>
    obtain ⟨x, hx, -⟩ := id hσ
    refine ⟨[σ.toList x], ?_, ?_, ?_, ?_⟩
    · simpa using σ.nodup_toList x
    · simp only [List.mem_singleton]
      rintro c rfl
      rw [Perm.length_toList]
      exact two_le_card_support_cycleOf_iff.2 hx
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      intro y hy
      rw [Perm.mem_toList_iff] at hy
      exact Perm.mem_support.1 (hy.1.mem_support_iff.1 hy.2)
    · simp [Perm.formPerm_toList, hσ.cycleOf_eq hx]
  | induction_disjoint σ τ hd hc ih1 ih2 =>
    obtain ⟨L1, n1, l1, m1, p1⟩ := ih1
    obtain ⟨L2, n2, l2, m2, p2⟩ := ih2
    have hd1 : ∀ x ∈ L1.flatten, τ x = x := fun x hx => (hd x).resolve_left (m1 x hx)
    have hd2 : ∀ x ∈ L2.flatten, σ x = x := fun x hx => (hd x).resolve_right (m2 x hx)
    refine ⟨L1 ++ L2, ?_, ?_, ?_, ?_⟩
    · rw [List.flatten_append, List.nodup_append]
      refine ⟨n1, n2, ?_⟩
      intro x hx y hy hxy
      subst hxy
      exact m1 x hx (hd2 x hy)
    · intro c hc
      rcases List.mem_append.1 hc with h | h
      exacts [l1 c h, l2 c h]
    · intro x hx
      rw [List.flatten_append, List.mem_append] at hx
      rcases hx with hx | hx
      · rw [Perm.mul_apply, hd1 x hx]
        exact m1 x hx
      · rw [Perm.mul_apply]
        intro h
        apply m2 x hx
        have : σ (τ x) = τ x := by
          rcases hd (τ x) with h' | h'
          · exact h'
          · exact absurd (τ.injective h') (m2 x hx)
        rw [this] at h
        exact h
    · rw [List.map_append, List.prod_append, p1, p2]

/-- Take the cycle of a listed point `x` to the front, rotated so that it starts at `x`. -/
theorem extract_cycle {α : Type*} [DecidableEq α] (L : List (List α)) (hL : L.flatten.Nodup)
    (x : α) (hx : x ∈ L.flatten) :
    ∃ (u : List α) (L' : List (List α)),
      (L.map List.formPerm).prod = (x :: u).formPerm * (L'.map List.formPerm).prod ∧
      (x :: u ++ L'.flatten).Nodup ∧ (∀ y, y ∈ x :: u ++ L'.flatten ↔ y ∈ L.flatten) ∧
      (∀ d ∈ L', d ∈ L) := by
  induction L with
  | nil => simp at hx
  | cons d L ih =>
    simp only [List.flatten_cons, List.mem_append] at hL hx
    have hn := List.nodup_append.1 hL
    by_cases hxd : x ∈ d
    · obtain ⟨d1, d2, rfl⟩ := List.append_of_mem hxd
      refine ⟨d2 ++ d1, L, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons]
        rw [formPerm_append_comm d1 (x :: d2) hn.1]
        rfl
      · have hp : (x :: (d2 ++ d1) ++ L.flatten).Perm (d1 ++ x :: d2 ++ L.flatten) :=
          List.Perm.append_right L.flatten (List.perm_append_comm (l₁ := x :: d2) (l₂ := d1))
        exact hp.nodup_iff.2 hL
      · intro y
        simp only [List.flatten_cons, List.mem_append, List.mem_cons]
        tauto
      · intro e he
        exact List.mem_cons_of_mem _ he
    · have hxL : x ∈ L.flatten := hx.resolve_left hxd
      obtain ⟨u, L', h1, h2, h3, h4⟩ := ih hn.2.1 hxL
      have hc : ∀ y ∈ x :: u, y ∈ L.flatten := fun y hy => (h3 y).1 (List.mem_append_left _ hy)
      have hc' : ∀ y ∈ L'.flatten, y ∈ L.flatten :=
        fun y hy => (h3 y).1 (List.mem_append_right _ hy)
      have h2' := List.nodup_append.1 h2
      refine ⟨u, d :: L', ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons]
        rw [h1, ← mul_assoc, ← mul_assoc]
        congr 1
        exact (commute_formPerm d (x :: u)
          (fun a ha hb => hn.2.2 a ha a (hc a hb) rfl)).eq
      · simp only [List.flatten_cons]
        rw [List.nodup_append, List.nodup_append]
        refine ⟨h2'.1, ⟨hn.1, h2'.2.1, ?_⟩, ?_⟩
        · intro a ha b hb
          exact hn.2.2 a ha b (hc' b hb)
        · intro a ha b hb
          rw [List.mem_append] at hb
          rcases hb with hb | hb
          · exact fun e => hn.2.2 b hb a (hc a ha) e.symm
          · exact h2'.2.2 a ha b hb
      · intro y
        have := h3 y
        simp only [List.flatten_cons, List.mem_append, List.mem_cons] at this ⊢
        tauto
      · intro e he
        simp only [List.mem_cons] at he ⊢
        rcases he with he | he
        · exact Or.inl he
        · exact Or.inr (h4 e he)

/-- Every permutation has cycle data. -/
theorem St.decompose {m : ℕ} (σ : Perm (Fin (m + 2))) :
    ∃ s : St m, s.Valid ∧ s.perm = σ := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by
    intro e
    have := congrArg Fin.val e
    simp at this
  obtain ⟨L, hLn, hL2, -, hLp⟩ := exists_cycle_lists σ
  by_cases h0 : (0 : Fin (m + 2)) ∈ L.flatten
  · obtain ⟨A0, L1, p1, n1, m1, s1⟩ := extract_cycle L hLn 0 h0
    by_cases h1A : (1 : Fin (m + 2)) ∈ A0
    · obtain ⟨A, B, rfl⟩ := List.append_of_mem h1A
      refine ⟨⟨true, A, B, L1⟩, ⟨?_, fun c hc => hL2 c (s1 c hc)⟩, ?_⟩
      · simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append,
          not_or] at n1 ⊢
        grind
      · simp only [St.perm, if_true]
        rw [← hLp, p1]
    · have hL1n : L1.flatten.Nodup := (List.nodup_append.1 n1).2.1
      by_cases h1L : (1 : Fin (m + 2)) ∈ L1.flatten
      · obtain ⟨B, L2, p2, n2, m2, s2⟩ := extract_cycle L1 hL1n 1 h1L
        have hB : ∀ y ∈ B, y ∈ L1.flatten := fun y hy => (m2 y).1 (by simp [hy])
        have hL2' : ∀ y ∈ L2.flatten, y ∈ L1.flatten := fun y hy => (m2 y).1 (by simp [hy])
        refine ⟨⟨false, A0, B, L2⟩, ⟨?_, fun c hc => hL2 c (s1 c (s2 c hc))⟩, ?_⟩
        · simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append,
            not_or] at n1 n2 ⊢
          grind
        · simp only [St.perm, Bool.false_eq_true, if_false]
          rw [← hLp, p1, p2, mul_assoc]
      · refine ⟨⟨false, A0, [], L1⟩, ⟨?_, fun c hc => hL2 c (s1 c hc)⟩, ?_⟩
        · simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append,
            not_or] at n1 ⊢
          grind
        · simp only [St.perm, Bool.false_eq_true, if_false, List.formPerm_singleton, mul_one]
          rw [← hLp, p1]
  · by_cases h1 : (1 : Fin (m + 2)) ∈ L.flatten
    · obtain ⟨B, L1, p1, n1, m1, s1⟩ := extract_cycle L hLn 1 h1
      have h0B : (0 : Fin (m + 2)) ∉ B := fun h => h0 ((m1 0).1 (by simp [h]))
      have h0L : (0 : Fin (m + 2)) ∉ L1.flatten := fun h => h0 ((m1 0).1 (by simp [h]))
      refine ⟨⟨false, [], B, L1⟩, ⟨?_, fun c hc => hL2 c (s1 c hc)⟩, ?_⟩
      · simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append,
          not_or] at n1 ⊢
        grind
      · simp only [St.perm, Bool.false_eq_true, if_false, List.formPerm_singleton, one_mul]
        rw [← hLp, p1]
    · refine ⟨⟨false, [], [], L⟩, ⟨?_, hL2⟩, ?_⟩
      · simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append,
          not_or]
        grind
      · simp only [St.perm, Bool.false_eq_true, if_false, List.formPerm_singleton, one_mul]
        exact hLp

/-! Group TD: the move table on D-data (`S = false`). -/

theorem list_split_at {α : Type*} (l : List α) (k : ℕ) (hk : k < l.length) :
    l = l.take k ++ l[k] :: l.drop (k + 1) := by
  rw [List.getElem_cons_drop, List.take_append_drop]

theorem coreA_D {m : ℕ} (A1 A2 B : List (Fin (m + 2))) (O : List (List (Fin (m + 2))))
    (x : Fin (m + 2))
    (hn : (0 :: 1 :: ((A1 ++ x :: A2) ++ B ++ O.flatten)).Nodup) :
    (0 :: (A1 ++ x :: A2)).formPerm * (1 :: B).formPerm * (O.map List.formPerm).prod
      * (swap 0 1 * swap 1 x) =
    (x :: A1).formPerm * (0 :: (B ++ 1 :: A2)).formPerm * (O.map List.formPerm).prod := by
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn
  obtain ⟨⟨h01, ⟨⟨h0A1, h0A2⟩, h0B⟩, h0O⟩, ⟨⟨h1A, h1B⟩, h1O⟩, ⟨hAn, hBn, hAB⟩, hOn, hABO⟩ := hn
  have n1 : (0 :: (B ++ 1 :: (A1 ++ x :: A2))).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
    grind
  have n2 : (0 :: B ++ 1 :: (A1 ++ x :: A2)).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
    grind
  have n3 : (1 :: (A1 ++ x :: (A2 ++ 0 :: B))).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
    grind
  have n4 : (1 :: A2 ++ 0 :: B).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons]
    grind
  have hxO : x ∉ O.flatten := by grind
  have h0O' : (0 : Fin (m + 2)) ∉ O.flatten := by grind
  have h1O' : (1 : Fin (m + 2)) ∉ O.flatten := by grind
  have hR := swap_mul_prodO O 0 1 h0O' h1O'
  have hR2 := swap_mul_prodO O 1 x h1O' hxO
  have hR3 : (O.map List.formPerm).prod * (swap 0 1 * swap 1 x) =
      swap 0 1 * swap 1 x * (O.map List.formPerm).prod := by
    rw [← mul_assoc, hR, mul_assoc, hR2, ← mul_assoc]
  have hP : (0 :: (A1 ++ x :: A2)).formPerm * (1 :: B).formPerm * swap 0 1 =
      (1 :: (A1 ++ x :: (A2 ++ 0 :: B))).formPerm := by
    rw [(commute_formPerm (0 :: (A1 ++ x :: A2)) (1 :: B) (by simp only [List.mem_cons]; grind)).eq]
    rw [formPerm_merge 0 1 B (A1 ++ x :: A2) n1]
    have e1 : (0 :: (B ++ 1 :: (A1 ++ x :: A2))).formPerm
        = (1 :: ((A1 ++ x :: A2) ++ 0 :: B)).formPerm := by
      simpa using formPerm_append_comm (0 :: B) (1 :: (A1 ++ x :: A2)) n2
    rw [e1]
    simp
  have hS := formPerm_split 1 x A1 (A2 ++ 0 :: B) n3
  have e2 : (1 :: (A2 ++ 0 :: B)).formPerm = (0 :: (B ++ 1 :: A2)).formPerm := by
    simpa using formPerm_append_comm (1 :: A2) (0 :: B) n4
  rw [e2] at hS
  calc _ = (0 :: (A1 ++ x :: A2)).formPerm * (1 :: B).formPerm * (swap 0 1 * swap 1 x)
        * (O.map List.formPerm).prod := by
        rw [mul_assoc _ (O.map List.formPerm).prod, hR3, ← mul_assoc]
    _ = (x :: A1).formPerm * (0 :: (B ++ 1 :: A2)).formPerm * (O.map List.formPerm).prod := by
        rw [← mul_assoc _ (swap 0 1), hP, hS]


theorem stepA_D {m : ℕ} (s : St m) (hs : s.Valid) (hS : s.S = false) (k : ℕ)
    (hk : k < s.A.length) :
    ∃ s' : St m, s'.Valid ∧ s'.perm = s.perm * g s.A[k] ∧
      s'.cls = s.cls.step (Pos.inA (k + 1)) := by
  obtain ⟨S, A, B, O⟩ := s
  simp only at hS hk ⊢
  subst hS
  obtain ⟨hn, hO2⟩ := hs
  simp only at hn hO2
  have hsplit := list_split_at A k hk
  generalize A[k] = x at hsplit ⊢
  obtain ⟨A1, A2, hsp, hlen⟩ : ∃ A1 A2, A = A1 ++ x :: A2 ∧ A1.length = k :=
    ⟨A.take k, A.drop (k + 1), hsplit, by simp; omega⟩
  subst hsp
  have core := coreA_D A1 A2 B O x hn
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn
  have hc1 : Commute (x :: A1).formPerm (0 :: (B ++ 1 :: A2)).formPerm :=
    commute_formPerm _ _ (by simp only [List.mem_cons, List.mem_append]; grind)
  have hc2 : Commute (x :: A1).formPerm (O.map List.formPerm).prod :=
    commute_prodO _ _ (by simp only [List.mem_cons]; grind)
  have key : (x :: A1).formPerm * (0 :: (B ++ 1 :: A2)).formPerm * (O.map List.formPerm).prod =
      (0 :: (B ++ 1 :: A2)).formPerm * ((O.map List.formPerm).prod * (x :: A1).formPerm) := by
    rw [hc1.eq, mul_assoc, hc2.eq]
  by_cases hA1 : A1 = []
  · subst hA1
    refine ⟨⟨true, B, A2, O⟩, ⟨?_, hO2⟩, ?_, ?_⟩
    · simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
      grind
    · simp only [St.perm, g, if_true, Bool.false_eq_true, if_false]
      rw [core]
      simp
    · simp only [List.length_nil] at hlen
      subst hlen
      simp [St.cls, Cls.step]
  · have hk1 : 1 ≤ k := by
      rcases A1 with _ | ⟨a, t⟩
      · exact absurd rfl hA1
      · simp at hlen; omega
    refine ⟨⟨true, B, A2, O ++ [x :: A1]⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or,
        List.flatten_append, List.flatten_cons, List.flatten_nil]
      grind
    · intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact hO2 c hc
      · rcases A1 with _ | ⟨a, t⟩
        · exact absurd rfl hA1
        · simp
    · simp only [St.perm, g, if_true, Bool.false_eq_true, if_false]
      rw [core]
      simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one]
      rw [key]
    · simp [St.cls, Cls.step, hlen]
      omega

theorem coreB_D {m : ℕ} (A B1 B2 : List (Fin (m + 2))) (O : List (List (Fin (m + 2))))
    (x : Fin (m + 2))
    (hn : (0 :: 1 :: (A ++ (B1 ++ x :: B2) ++ O.flatten)).Nodup) :
    (0 :: A).formPerm * (1 :: (B1 ++ x :: B2)).formPerm * (O.map List.formPerm).prod
      * (swap 0 1 * swap 1 x) =
    (0 :: (B1 ++ x :: A)).formPerm * (1 :: B2).formPerm * (O.map List.formPerm).prod := by
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn
  have n1 : (0 :: ((B1 ++ x :: B2) ++ 1 :: A)).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
    grind
  have n2 : (0 :: (B1 ++ x :: B2) ++ 1 :: A).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
    grind
  have n3 : (1 :: ((A ++ 0 :: B1) ++ x :: B2)).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
    grind
  have n4 : (x :: A ++ 0 :: B1).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons]
    grind
  have hxO : x ∉ O.flatten := by grind
  have h0O' : (0 : Fin (m + 2)) ∉ O.flatten := by grind
  have h1O' : (1 : Fin (m + 2)) ∉ O.flatten := by grind
  have hR := swap_mul_prodO O 0 1 h0O' h1O'
  have hR2 := swap_mul_prodO O 1 x h1O' hxO
  have hR3 : (O.map List.formPerm).prod * (swap 0 1 * swap 1 x) =
      swap 0 1 * swap 1 x * (O.map List.formPerm).prod := by
    rw [← mul_assoc, hR, mul_assoc, hR2, ← mul_assoc]
  have hP : (0 :: A).formPerm * (1 :: (B1 ++ x :: B2)).formPerm * swap 0 1 =
      (1 :: ((A ++ 0 :: B1) ++ x :: B2)).formPerm := by
    rw [(commute_formPerm (0 :: A) (1 :: (B1 ++ x :: B2)) (by simp only [List.mem_cons]; grind)).eq]
    rw [formPerm_merge 0 1 (B1 ++ x :: B2) A n1]
    have e1 : (0 :: ((B1 ++ x :: B2) ++ 1 :: A)).formPerm
        = (1 :: (A ++ 0 :: (B1 ++ x :: B2))).formPerm := by
      simpa using formPerm_append_comm (0 :: (B1 ++ x :: B2)) (1 :: A) n2
    rw [e1]
    simp
  have hS := formPerm_split 1 x (A ++ 0 :: B1) B2 n3
  have e2 : (x :: (A ++ 0 :: B1)).formPerm = (0 :: (B1 ++ x :: A)).formPerm := by
    simpa using formPerm_append_comm (x :: A) (0 :: B1) n4
  rw [e2] at hS
  calc _ = (0 :: A).formPerm * (1 :: (B1 ++ x :: B2)).formPerm * (swap 0 1 * swap 1 x)
        * (O.map List.formPerm).prod := by
        rw [mul_assoc _ (O.map List.formPerm).prod, hR3, ← mul_assoc]
    _ = (0 :: (B1 ++ x :: A)).formPerm * (1 :: B2).formPerm * (O.map List.formPerm).prod := by
        rw [← mul_assoc _ (swap 0 1), hP, hS]

theorem stepB_D {m : ℕ} (s : St m) (hs : s.Valid) (hS : s.S = false) (j : ℕ)
    (hj : j < s.B.length) :
    ∃ s' : St m, s'.Valid ∧ s'.perm = s.perm * g s.B[j] ∧
      s'.cls = s.cls.step (Pos.inB (j + 1)) := by
  obtain ⟨S, A, B, O⟩ := s
  simp only at hS hj ⊢
  subst hS
  obtain ⟨hn, hO2⟩ := hs
  simp only at hn hO2
  have hsplit := list_split_at B j hj
  generalize B[j] = x at hsplit ⊢
  obtain ⟨B1, B2, hsp, hlen⟩ : ∃ B1 B2, B = B1 ++ x :: B2 ∧ B1.length = j :=
    ⟨B.take j, B.drop (j + 1), hsplit, by simp; omega⟩
  subst hsp
  have core := coreB_D A B1 B2 O x (by simpa [List.append_assoc] using hn)
  refine ⟨⟨false, B1 ++ x :: A, B2, O⟩, ⟨?_, hO2⟩, ?_, ?_⟩
  · simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn ⊢
    grind
  · simp only [St.perm, g, Bool.false_eq_true, if_false]
    rw [core]
  · simp [St.cls, Cls.step, hlen]
    omega

theorem flatten_eraseIdx_perm {α : Type*} (O : List (List α)) (i : ℕ) (hi : i < O.length) :
    O.flatten.Perm (O[i] ++ (O.eraseIdx i).flatten) := by
  have h := list_split_at O i hi
  rw [List.eraseIdx_eq_take_drop_succ]
  conv_lhs => rw [h]
  simp only [List.flatten_append, List.flatten_cons]
  exact List.perm_append_comm_assoc _ _ _

theorem rotate_getElem_cons {α : Type*} (c : List α) (j : ℕ) (hj : j < c.length) :
    c.rotate j = getElem c j hj :: (c.drop (j + 1) ++ c.take j) := by
  have h1 := List.rotate_eq_drop_append_take (l := c) (n := j) hj.le
  have h2 := List.getElem_cons_drop hj
  rw [h1, ← h2]
  rfl

theorem coreO_D {m : ℕ} (A B C' : List (Fin (m + 2))) (O' : List (List (Fin (m + 2))))
    (x : Fin (m + 2))
    (hn : (0 :: 1 :: (A ++ B ++ ((x :: C') ++ O'.flatten))).Nodup) :
    (0 :: A).formPerm * (1 :: B).formPerm * ((x :: C').formPerm * (O'.map List.formPerm).prod)
      * (swap 0 1 * swap 1 x) =
    (0 :: (B ++ 1 :: (C' ++ x :: A))).formPerm * (O'.map List.formPerm).prod := by
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn
  have n1 : (0 :: (B ++ 1 :: A)).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
    grind
  have n2 : (0 :: B ++ 1 :: A).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons]
    grind
  have n3 : (1 :: (C' ++ x :: (A ++ 0 :: B))).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
    grind
  have n4 : (1 :: (C' ++ x :: A) ++ 0 :: B).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
    grind
  have hxO : x ∉ O'.flatten := by grind
  have h0O' : (0 : Fin (m + 2)) ∉ O'.flatten := by grind
  have h1O' : (1 : Fin (m + 2)) ∉ O'.flatten := by grind
  have hR := swap_mul_prodO O' 0 1 h0O' h1O'
  have hR2 := swap_mul_prodO O' 1 x h1O' hxO
  have hR3 : (O'.map List.formPerm).prod * (swap 0 1 * swap 1 x) =
      swap 0 1 * swap 1 x * (O'.map List.formPerm).prod := by
    rw [← mul_assoc, hR, mul_assoc, hR2, ← mul_assoc]
  have hz0 : (0 : Fin (m + 2)) ∉ [x :: C'].flatten := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons]
    grind
  have hz1 : (1 : Fin (m + 2)) ∉ [x :: C'].flatten := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons]
    grind
  have hc := swap_mul_prodO [x :: C'] 0 1 hz0 hz1
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hc
  have hP : (0 :: A).formPerm * (1 :: B).formPerm * swap 0 1 =
      (1 :: (A ++ 0 :: B)).formPerm := by
    rw [(commute_formPerm (0 :: A) (1 :: B) (by simp only [List.mem_cons]; grind)).eq]
    rw [formPerm_merge 0 1 B A n1]
    have e1 : (0 :: (B ++ 1 :: A)).formPerm = (1 :: (A ++ 0 :: B)).formPerm := by
      simpa using formPerm_append_comm (0 :: B) (1 :: A) n2
    rw [e1]
  have hcQ : Commute (x :: C').formPerm (1 :: (A ++ 0 :: B)).formPerm :=
    commute_formPerm _ _ (by simp only [List.mem_cons, List.mem_append]; grind)
  have hM := formPerm_merge 1 x C' (A ++ 0 :: B) n3
  have e2 : (1 :: (C' ++ x :: (A ++ 0 :: B))).formPerm
      = (0 :: (B ++ 1 :: (C' ++ x :: A))).formPerm := by
    simpa using formPerm_append_comm (1 :: (C' ++ x :: A)) (0 :: B) n4
  rw [e2] at hM
  have key : (0 :: A).formPerm * (1 :: B).formPerm * (x :: C').formPerm * (swap 0 1 * swap 1 x)
      = (0 :: (B ++ 1 :: (C' ++ x :: A))).formPerm := by
    calc _ = (0 :: A).formPerm * (1 :: B).formPerm * ((x :: C').formPerm * swap 0 1)
          * swap 1 x := by simp only [mul_assoc]
      _ = (0 :: A).formPerm * (1 :: B).formPerm * (swap 0 1 * (x :: C').formPerm)
          * swap 1 x := by rw [hc]
      _ = (1 :: (A ++ 0 :: B)).formPerm * (x :: C').formPerm * swap 1 x := by
          rw [← mul_assoc _ (swap 0 1) ((x :: C').formPerm), hP]
      _ = (x :: C').formPerm * (1 :: (A ++ 0 :: B)).formPerm * swap 1 x := by
          rw [hcQ.eq]
      _ = _ := hM
  calc _ = (0 :: A).formPerm * (1 :: B).formPerm * (x :: C').formPerm
        * ((O'.map List.formPerm).prod * (swap 0 1 * swap 1 x)) := by simp only [mul_assoc]
    _ = _ := by
        rw [hR3, ← mul_assoc _ (swap 0 1 * swap 1 x) _, key]

theorem stepO_D {m : ℕ} (s : St m) (hs : s.Valid) (hS : s.S = false) (i : ℕ)
    (hi : i < s.O.length) (j : ℕ) (hj : j < s.O[i].length) :
    ∃ s' : St m, s'.Valid ∧ s'.perm = s.perm * g s.O[i][j] ∧
      s'.cls = s.cls.step (Pos.inO i) := by
  obtain ⟨S, A, B, O⟩ := s
  simp only at hS hi hj ⊢
  subst hS
  obtain ⟨hn, hO2⟩ := hs
  simp only at hn hO2
  have hfp := flatten_eraseIdx_perm O i hi
  have hrot := rotate_getElem_cons O[i] j hj
  have hrp : (O[i].rotate j).Perm O[i] := List.rotate_perm _ _
  have hOn : O.flatten.Nodup := by
    have h := (List.nodup_cons.1 (List.nodup_cons.1 hn).2).2
    exact (List.nodup_append.1 h).2.1
  have hnc : O[i].Nodup := (List.nodup_append.1 ((hfp.nodup_iff).1 hOn)).1
  have hperm : (0 :: 1 :: (A ++ B ++ O.flatten)).Perm
      (0 :: 1 :: (A ++ B ++ (O[i].rotate j ++ (O.eraseIdx i).flatten))) :=
    List.Perm.cons _ (List.Perm.cons _ (List.Perm.append_left _
      (hfp.trans (List.Perm.append_right _ hrp.symm))))
  have hn' := hperm.nodup_iff.1 hn
  have hfl : (O.eraseIdx i).flatten.Nodup :=
    (List.nodup_append.1 ((hfp.nodup_iff).1 hOn)).2.1
  have hRe := prodO_eraseIdx O hOn i hi
  have hcc : O[i].formPerm = (O[i].rotate j).formPerm := (List.formPerm_rotate _ hnc j).symm
  generalize hx : O[i][j] = x at hrot hcc hn' ⊢
  generalize hC : (O[i].drop (j + 1) ++ O[i].take j) = C' at hrot hcc hn' ⊢
  have hlenC : C'.length + 1 = O[i].length := by
    rw [← hC]; simp; omega
  rw [hrot] at hcc hn'
  have core := coreO_D A B C' (O.eraseIdx i) x hn'
  refine ⟨⟨true, B, C' ++ x :: A, O.eraseIdx i⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · clear hn hperm hfp hrp hOn hnc hfl hRe hcc hC hrot hx core hlenC
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
      at hn' ⊢
    grind
  · intro c hc
    exact hO2 c (List.mem_of_mem_eraseIdx hc)
  · simp only [St.perm, g, if_true, Bool.false_eq_true, if_false]
    rw [hRe, hcc]
    exact core.symm
  · have hg : O[i]? = some O[i] := List.getElem?_eq_getElem hi
    simp [St.cls, Cls.step, ← List.eraseIdx_map, hg]
    omega

/-- Worked example (proved): a fixed point `x` joins the arc. The other three lemmas of TD and
all of TS follow the same pattern (see LEAN_BRIEF.md for the witnesses). -/
theorem stepF_D {m : ℕ} (s : St m) (hs : s.Valid) (hS : s.S = false) (x : Fin (m + 2))
    (hx : 2 ≤ x.val) (hA : x ∉ s.A) (hB : x ∉ s.B) (hO : x ∉ s.O.flatten) :
    ∃ s' : St m, s'.Valid ∧ s'.perm = s.perm * g x ∧ s'.cls = s.cls.step Pos.fix := by
  obtain ⟨S, A, B, O⟩ := s
  simp only at hS hA hB hO
  subst hS
  obtain ⟨hn, hO2⟩ := hs
  simp only at hn hO2
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hx1 : x ≠ 1 := by rintro rfl; simp at hx
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn
  obtain ⟨⟨h01, ⟨h0A, h0B⟩, h0O⟩, ⟨⟨h1A, h1B⟩, h1O⟩, ⟨hAn, hBn, hAB⟩, hOn, hABO⟩ :=
    hn
  have n1 : (0 :: (B ++ 1 :: A)).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons]
    grind
  have n2 : (0 :: B ++ 1 :: A).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons]
    grind
  have n3 : (1 :: ([] ++ x :: (A ++ 0 :: B))).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.nil_append]
    grind
  have n4 : (1 :: x :: A ++ 0 :: B).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, not_or]
    grind
  refine ⟨⟨true, B, x :: A, O⟩, ⟨?_, hO2⟩, ?_, ?_⟩
  · simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
    grind
  · have hR := swap_mul_prodO O 0 1 h0O h1O
    have hR2 := swap_mul_prodO O 1 x h1O hO
    simp only [St.perm, g, if_true, Bool.false_eq_true, if_false]
    rw [mul_assoc, mul_assoc, ← mul_assoc _ (swap 0 1), hR, mul_assoc, hR2]
    simp only [← mul_assoc]
    congr 1
    rw [(commute_formPerm (0 :: A) (1 :: B) (by simp only [List.mem_cons]; grind)).eq]
    rw [formPerm_merge 0 1 B A n1]
    have e1 : (0 :: (B ++ 1 :: A)).formPerm = (1 :: (A ++ 0 :: B)).formPerm := by
      simpa using formPerm_append_comm (0 :: B) (1 :: A) n2
    rw [e1]
    have e2 := formPerm_merge 1 x [] (A ++ 0 :: B) n3
    simp only [List.formPerm_singleton, one_mul, List.nil_append] at e2
    rw [e2]
    simpa using (formPerm_append_comm (1 :: x :: A) (0 :: B) n4).symm
  · simp [St.cls, Cls.step]

/-! Group TS: the move table on S-data (`S = true`). -/

/-- Split a list at an index. -/
theorem list_decomp_S {α : Type*} (l : List α) (k : ℕ) (hk : k < l.length) :
    ∃ l1 l2 : List α, l = l1 ++ l[k] :: l2 ∧ l1.length = k ∧ l.eraseIdx k = l1 ++ l2 := by
  refine ⟨l.take k, l.drop (k + 1), ?_, by simp [hk.le], ?_⟩
  · rw [List.getElem_cons_drop, List.take_append_drop]
  · rw [List.eraseIdx_eq_take_drop_succ]

/-- Moving the other cycles to the right past two commuting swaps. -/
theorem move_R_S {G : Type*} [Group G] (P R s1 s2 : G) (h1 : R * s1 = s1 * R)
    (h2 : R * s2 = s2 * R) : P * R * (s1 * s2) = P * s1 * s2 * R := by
  calc P * R * (s1 * s2) = P * (R * s1) * s2 := by simp only [mul_assoc]
    _ = P * (s1 * R) * s2 := by rw [h1]
    _ = P * s1 * (R * s2) := by simp only [mul_assoc]
    _ = P * s1 * (s2 * R) := by rw [h2]
    _ = P * s1 * s2 * R := by simp only [mul_assoc]

theorem stepA_S {m : ℕ} (s : St m) (hs : s.Valid) (hS : s.S = true) (k : ℕ)
    (hk : k < s.A.length) :
    ∃ s' : St m, s'.Valid ∧ s'.perm = s.perm * g s.A[k] ∧
      s'.cls = s.cls.step (Pos.inA (k + 1)) := by
  obtain ⟨S, A, B, O⟩ := s
  simp only at hS hk ⊢
  subst hS
  obtain ⟨hn, hO2⟩ := hs
  simp only at hn hO2
  obtain ⟨A1, A2, hAd, hl1, -⟩ := list_decomp_S A k hk
  generalize A[k] = x at hAd ⊢
  subst hAd
  have hn0 := hn
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or,] at hn0
  have n1 : (0 :: ((A1 ++ x :: A2) ++ 1 :: B)).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or,]
    grind
  have n2 : (1 :: (A1 ++ x :: A2)).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or,]
    grind
  have h0O : (0 : Fin (m + 2)) ∉ O.flatten := by grind
  have h1O : (1 : Fin (m + 2)) ∉ O.flatten := by grind
  have hxO : x ∉ O.flatten := by grind
  have hR := swap_mul_prodO O 0 1 h0O h1O
  have hR2 := swap_mul_prodO O 1 x h1O hxO
  have e1 : (0 :: ((A1 ++ x :: A2) ++ 1 :: B)).formPerm * swap 0 1
      = (1 :: (A1 ++ x :: A2)).formPerm * (0 :: B).formPerm := formPerm_split 0 1 _ _ n1
  have e2 : (1 :: (A1 ++ x :: A2)).formPerm * swap 1 x
      = (x :: A1).formPerm * (1 :: A2).formPerm := formPerm_split 1 x A1 A2 n2
  have c1 : Commute (1 :: (A1 ++ x :: A2)).formPerm (0 :: B).formPerm :=
    commute_formPerm _ _ (by
      intro y hy
      simp only [List.mem_cons, List.mem_append, not_or,] at hy ⊢
      grind)
  have c2 : Commute (x :: A1).formPerm (1 :: A2).formPerm :=
    commute_formPerm _ _ (by
      intro y hy
      simp only [List.mem_cons, not_or,] at hy ⊢
      grind)
  have c3 : Commute (x :: A1).formPerm (O.map List.formPerm).prod :=
    commute_prodO _ _ (by
      intro y hy
      simp only [List.mem_cons,] at hy
      grind)
  have hperm : (0 :: ((A1 ++ x :: A2) ++ 1 :: B)).formPerm * (O.map List.formPerm).prod
        * (swap 0 1 * swap 1 x)
      = (0 :: B).formPerm * (1 :: A2).formPerm
        * ((O.map List.formPerm).prod * (x :: A1).formPerm) := by
    rw [move_R_S _ _ _ _ hR hR2, e1]
    calc (1 :: (A1 ++ x :: A2)).formPerm * (0 :: B).formPerm * swap 1 x
          * (O.map List.formPerm).prod
        = (0 :: B).formPerm * ((1 :: (A1 ++ x :: A2)).formPerm * swap 1 x)
          * (O.map List.formPerm).prod := by rw [c1.eq]; simp only [mul_assoc]
      _ = (0 :: B).formPerm * ((x :: A1).formPerm * (1 :: A2).formPerm)
          * (O.map List.formPerm).prod := by rw [e2]
      _ = (0 :: B).formPerm * ((1 :: A2).formPerm * (x :: A1).formPerm)
          * (O.map List.formPerm).prod := by rw [c2.eq]
      _ = (0 :: B).formPerm * (1 :: A2).formPerm
          * ((x :: A1).formPerm * (O.map List.formPerm).prod) := by simp only [mul_assoc]
      _ = _ := by rw [c3.eq]
  by_cases hk0 : k = 0
  · subst hk0
    have hA1 : A1 = [] := List.length_eq_zero_iff.1 hl1
    subst hA1
    refine ⟨⟨false, B, A2, O⟩, ⟨?_, hO2⟩, ?_, ?_⟩
    · simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or,]
        at hn ⊢
      grind
    · simp only [St.perm, g, if_true, Bool.false_eq_true, if_false]
      simpa [List.formPerm_singleton] using hperm.symm
    · simp [St.cls, Cls.step]
  · refine ⟨⟨false, B, A2, O ++ [x :: A1]⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] at hn ⊢
      grind
    · intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact hO2 c hc
      · simp only [List.length_cons]
        omega
    · simp only [St.perm, g, if_true, Bool.false_eq_true, if_false]
      simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one]
      exact hperm.symm
    · simp [St.cls, Cls.step, hl1, hk0]
      omega

theorem stepB_S {m : ℕ} (s : St m) (hs : s.Valid) (hS : s.S = true) (j : ℕ)
    (hj : j < s.B.length) :
    ∃ s' : St m, s'.Valid ∧ s'.perm = s.perm * g s.B[j] ∧
      s'.cls = s.cls.step (Pos.inB (j + 1)) := by
  obtain ⟨S, A, B, O⟩ := s
  simp only at hS hj ⊢
  subst hS
  obtain ⟨hn, hO2⟩ := hs
  simp only at hn hO2
  obtain ⟨B1, B2, hBd, hl1, -⟩ := list_decomp_S B j hj
  generalize B[j] = x at hBd ⊢
  subst hBd
  have hn0 := hn
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or, or_imp,
      forall_and, forall_eq] at hn0
  have dB : ∀ a ∈ B2, ∀ b ∈ B1, a ≠ b := by
    intro a ha b hb hab
    grind
  have dA : ∀ a ∈ B1, ∀ b ∈ A, a ≠ b := by
    intro a ha b hb hab
    grind
  have n1 : (0 :: (A ++ 1 :: (B1 ++ x :: B2))).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or, or_imp,
      forall_and, forall_eq]
    grind
  have n2 : ((0 :: B1) ++ x :: B2).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, or_imp,
      forall_and, forall_eq]
    grind
  have n3 : (x :: (A ++ 1 :: (B2 ++ 0 :: B1))).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or, or_imp,
      forall_and, forall_eq]
    grind
  have n4 : ((x :: A ++ 1 :: B2) ++ 0 :: B1).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, or_imp,
      forall_and, forall_eq]
    grind
  have h0O : (0 : Fin (m + 2)) ∉ O.flatten := by grind
  have h1O : (1 : Fin (m + 2)) ∉ O.flatten := by grind
  have hxO : x ∉ O.flatten := by grind
  have hR := swap_mul_prodO O 0 1 h0O h1O
  have hR2 := swap_mul_prodO O 1 x h1O hxO
  have e1 : (0 :: (A ++ 1 :: (B1 ++ x :: B2))).formPerm * swap 0 1
      = (1 :: A).formPerm * (0 :: (B1 ++ x :: B2)).formPerm := formPerm_split 0 1 _ _ n1
  have e2 : (0 :: (B1 ++ x :: B2)).formPerm = (x :: (B2 ++ 0 :: B1)).formPerm := by
    simpa using formPerm_append_comm (0 :: B1) (x :: B2) n2
  have e3 : (1 :: A).formPerm * (x :: (B2 ++ 0 :: B1)).formPerm * swap 1 x
      = (x :: (A ++ 1 :: (B2 ++ 0 :: B1))).formPerm := by
    rw [swap_comm]
    exact formPerm_merge x 1 A (B2 ++ 0 :: B1) n3
  have e4 : (x :: (A ++ 1 :: (B2 ++ 0 :: B1))).formPerm
      = (0 :: ((B1 ++ x :: A) ++ 1 :: B2)).formPerm := by
    simpa using formPerm_append_comm (x :: A ++ 1 :: B2) (0 :: B1) n4
  refine ⟨⟨true, B1 ++ x :: A, B2, O⟩, ⟨?_, hO2⟩, ?_, ?_⟩
  · simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or, or_imp,
      forall_and, forall_eq]
      at hn ⊢
    grind
  · simp only [St.perm, g, if_true]
    rw [move_R_S _ _ _ _ hR hR2, e1, e2, e3, e4]
  · simp [St.cls, Cls.step, hl1]
    omega

set_option maxHeartbeats 1600000 in
theorem stepO_S {m : ℕ} (s : St m) (hs : s.Valid) (hS : s.S = true) (i : ℕ)
    (hi : i < s.O.length) (j : ℕ) (hj : j < s.O[i].length) :
    ∃ s' : St m, s'.Valid ∧ s'.perm = s.perm * g s.O[i][j] ∧
      s'.cls = s.cls.step (Pos.inO i) := by
  obtain ⟨S, A, B, O⟩ := s
  simp only at hS hi hj ⊢
  subst hS
  obtain ⟨hn, hO2⟩ := hs
  simp only at hn hO2
  have hflat : O.flatten.Nodup := by
    have h := hn
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or, or_imp,
      forall_and] at h
    grind
  have hP := prodO_eraseIdx O hflat i hi
  have hgd : (O.map (fun c => c.length + 1)).getD i 0 = O[i].length + 1 := by
    simp [List.getD_eq_getElem?_getD, hi]
  obtain ⟨O1, O2, hOd, hl1, hE⟩ := list_decomp_S O i hi
  generalize hxx : O[i][j] = x
  generalize O[i] = c at *
  obtain ⟨C1, C2, hcd, hl2, -⟩ := list_decomp_S c j hj
  rw [hxx] at hcd
  subst hcd
  subst hOd
  rw [hE] at hP
  have hJ : ((O1 ++ (C1 ++ x :: C2) :: O2).map (fun c => c.length + 1)).eraseIdx i
      = (O1 ++ O2).map (fun c => c.length + 1) := by
    rw [List.eraseIdx_map, hE]
  have hn0 := hn
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or,
    List.flatten_append, List.flatten_cons, or_imp, forall_and, forall_eq] at hn0
  have h0R : (0 : Fin (m + 2)) ∉ (O1 ++ O2).flatten := by
    simp only [List.flatten_append, List.mem_append, not_or]
    grind
  have h1R : (1 : Fin (m + 2)) ∉ (O1 ++ O2).flatten := by
    simp only [List.flatten_append, List.mem_append, not_or]
    grind
  have hxR : x ∉ (O1 ++ O2).flatten := by
    simp only [List.flatten_append, List.mem_append, not_or]
    grind
  have h0c : (0 : Fin (m + 2)) ∉ [C1 ++ x :: C2].flatten := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append,
      List.mem_cons, not_or]
    grind
  have h1c : (1 : Fin (m + 2)) ∉ [C1 ++ x :: C2].flatten := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append,
      List.mem_cons, not_or]
    grind
  have hR := swap_mul_prodO (O1 ++ O2) 0 1 h0R h1R
  have hR2 := swap_mul_prodO (O1 ++ O2) 1 x h1R hxR
  have hc01 : (C1 ++ x :: C2).formPerm * swap 0 1 = swap 0 1 * (C1 ++ x :: C2).formPerm := by
    simpa using swap_mul_prodO [C1 ++ x :: C2] 0 1 h0c h1c
  have nc : (C1 ++ x :: C2).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons,
      or_imp, forall_and, forall_eq] at hn0 ⊢
    grind
  have d1 : ∀ a ∈ C2, ∀ b ∈ C1, a ≠ b := by
    intro a ha b hb hab
    grind
  have d2 : ∀ a ∈ C1, ∀ b ∈ A, a ≠ b := by
    intro a ha b hb hab
    grind
  have d3 : ∀ a ∈ C2, ∀ b ∈ A, a ≠ b := by
    intro a ha b hb hab
    grind
  have d7 : ∀ a ∈ B, ∀ b ∈ A, a ≠ b := by
    intro a ha b hb hab
    grind
  have d5 : ∀ a ∈ C1, ∀ b ∈ O1.flatten, a ≠ b := by
    intro a ha b hb hab
    grind
  have d6 : ∀ a ∈ C2, ∀ b ∈ O1.flatten, a ≠ b := by
    intro a ha b hb hab
    grind
  have n1 : (0 :: (A ++ 1 :: B)).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
    grind
  have n3 : (x :: (A ++ 1 :: (C2 ++ C1))).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or,
      or_imp, forall_and, forall_eq]
    grind
  have n5 : ((x :: A) ++ 1 :: (C2 ++ C1)).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or,
      or_imp, forall_and, forall_eq]
    grind
  have e1 : (0 :: (A ++ 1 :: B)).formPerm * swap 0 1
      = (1 :: A).formPerm * (0 :: B).formPerm := formPerm_split 0 1 _ _ n1
  have e0 : (C1 ++ x :: C2).formPerm = (x :: (C2 ++ C1)).formPerm := by
    simpa using formPerm_append_comm C1 (x :: C2) nc
  have c1 : Commute (1 :: A).formPerm (0 :: B).formPerm :=
    commute_formPerm _ _ (by
      intro y hy
      simp only [List.mem_cons, not_or] at hy ⊢
      grind)
  have key : (1 :: A).formPerm * (C1 ++ x :: C2).formPerm * swap 1 x
      = (1 :: ((C2 ++ C1) ++ x :: A)).formPerm := by
    rw [e0, swap_comm, formPerm_merge x 1 A (C2 ++ C1) n3]
    simpa using formPerm_append_comm (x :: A) (1 :: (C2 ++ C1)) n5
  refine ⟨⟨false, B, (C2 ++ C1) ++ x :: A, O1 ++ O2⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or,
      List.flatten_append, List.flatten_cons, or_imp, forall_and, forall_eq] at hn ⊢
    grind
  · intro c' hc'
    apply hO2 c'
    simp only [List.mem_append, List.mem_cons] at hc' ⊢
    rcases hc' with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · simp only [St.perm, g, if_true, Bool.false_eq_true, if_false]
    rw [hP]
    symm
    have hc01' : ∀ Y : Perm (Fin (m + 2)), (C1 ++ x :: C2).formPerm * (swap 0 1 * Y)
        = swap 0 1 * ((C1 ++ x :: C2).formPerm * Y) := fun Y => by
      rw [← mul_assoc, hc01, mul_assoc]
    calc (0 :: (A ++ 1 :: B)).formPerm
          * ((C1 ++ x :: C2).formPerm * ((O1 ++ O2).map List.formPerm).prod)
          * (swap 0 1 * swap 1 x)
        = (0 :: (A ++ 1 :: B)).formPerm * (C1 ++ x :: C2).formPerm
          * (swap 0 1 * swap 1 x) * ((O1 ++ O2).map List.formPerm).prod := by
          rw [← mul_assoc _ (C1 ++ x :: C2).formPerm]
          exact move_R_S _ _ _ _ hR hR2
      _ = (0 :: (A ++ 1 :: B)).formPerm * swap 0 1 * (C1 ++ x :: C2).formPerm * swap 1 x
          * ((O1 ++ O2).map List.formPerm).prod := by
          simp only [mul_assoc]
          rw [hc01']
      _ = (0 :: B).formPerm * ((1 :: A).formPerm * (C1 ++ x :: C2).formPerm * swap 1 x)
          * ((O1 ++ O2).map List.formPerm).prod := by
          rw [e1, c1.eq]
          simp only [mul_assoc]
      _ = _ := by rw [key]
  · simp only [St.cls, Cls.step, hgd, hJ]
    simp [hl2]
    omega

theorem stepF_S {m : ℕ} (s : St m) (hs : s.Valid) (hS : s.S = true) (x : Fin (m + 2))
    (hx : 2 ≤ x.val) (hA : x ∉ s.A) (hB : x ∉ s.B) (hO : x ∉ s.O.flatten) :
    ∃ s' : St m, s'.Valid ∧ s'.perm = s.perm * g x ∧ s'.cls = s.cls.step Pos.fix := by
  obtain ⟨S, A, B, O⟩ := s
  simp only at hS hA hB hO
  subst hS
  obtain ⟨hn, hO2⟩ := hs
  simp only at hn hO2
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hx1 : x ≠ 1 := by rintro rfl; simp at hx
  have hn0 := hn
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn0
  have h0O : (0 : Fin (m + 2)) ∉ O.flatten := by grind
  have h1O : (1 : Fin (m + 2)) ∉ O.flatten := by grind
  have n1 : (0 :: (A ++ 1 :: B)).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
    grind
  have n3 : (1 :: ([] ++ x :: A)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or,
      List.nil_append]
    grind
  have hR := swap_mul_prodO O 0 1 h0O h1O
  have hR2 := swap_mul_prodO O 1 x h1O hO
  have e1 : (0 :: (A ++ 1 :: B)).formPerm * swap 0 1
      = (1 :: A).formPerm * (0 :: B).formPerm := formPerm_split 0 1 _ _ n1
  have e2 := formPerm_merge 1 x [] A n3
  simp only [List.formPerm_singleton, one_mul, List.nil_append] at e2
  have c1 : Commute (1 :: A).formPerm (0 :: B).formPerm :=
    commute_formPerm _ _ (by
      intro y hy
      simp only [List.mem_cons, not_or] at hy ⊢
      grind)
  refine ⟨⟨false, B, x :: A, O⟩, ⟨?_, hO2⟩, ?_, ?_⟩
  · simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
      at hn ⊢
    grind
  · simp only [St.perm, g, if_true, Bool.false_eq_true, if_false]
    rw [move_R_S _ _ _ _ hR hR2, e1, c1.eq, mul_assoc _ _ (swap 1 x), e2]
  · simp [St.cls, Cls.step]

/-! Group M: assembly. -/

theorem valid_ge2 {m : ℕ} (s : St m) (hs : s.Valid) (x : Fin (m + 2))
    (hx : x ∈ s.A ++ s.B ++ s.O.flatten) : 2 ≤ x.val := by
  obtain ⟨hn, _⟩ := hs
  rw [List.nodup_cons, List.nodup_cons] at hn
  have h0 : x ≠ 0 := by
    rintro rfl
    exact hn.1 (List.mem_cons_of_mem _ hx)
  have h1 : x ≠ 1 := by
    rintro rfl
    exact hn.2.1 hx
  have a0 : x.val ≠ 0 := fun h => h0 (Fin.ext (by simpa using h))
  have a1 : x.val ≠ 1 := fun h => h1 (Fin.ext (by simpa using h))
  omega

theorem stepA_all {m : ℕ} (s : St m) (hs : s.Valid) (k : ℕ) (hk : k < s.A.length) :
    ∃ s' : St m, s'.Valid ∧ s'.perm = s.perm * g s.A[k] ∧
      s'.cls = s.cls.step (Pos.inA (k + 1)) := by
  cases hS : s.S
  · exact stepA_D s hs hS k hk
  · exact stepA_S s hs hS k hk

theorem stepB_all {m : ℕ} (s : St m) (hs : s.Valid) (j : ℕ) (hj : j < s.B.length) :
    ∃ s' : St m, s'.Valid ∧ s'.perm = s.perm * g s.B[j] ∧
      s'.cls = s.cls.step (Pos.inB (j + 1)) := by
  cases hS : s.S
  · exact stepB_D s hs hS j hj
  · exact stepB_S s hs hS j hj

theorem stepO_all {m : ℕ} (s : St m) (hs : s.Valid) (i : ℕ)
    (hi : i < s.O.length) (j : ℕ) (hj : j < s.O[i].length) :
    ∃ s' : St m, s'.Valid ∧ s'.perm = s.perm * g s.O[i][j] ∧
      s'.cls = s.cls.step (Pos.inO i) := by
  cases hS : s.S
  · exact stepO_D s hs hS i hi j hj
  · exact stepO_S s hs hS i hi j hj

theorem stepF_all {m : ℕ} (s : St m) (hs : s.Valid) (x : Fin (m + 2))
    (hx : 2 ≤ x.val) (hA : x ∉ s.A) (hB : x ∉ s.B) (hO : x ∉ s.O.flatten) :
    ∃ s' : St m, s'.Valid ∧ s'.perm = s.perm * g x ∧ s'.cls = s.cls.step Pos.fix := by
  cases hS : s.S
  · exact stepF_D s hs hS x hx hA hB hO
  · exact stepF_S s hs hS x hx hA hB hO

/-- Every move has a row in the table. -/
theorem step_all {m : ℕ} (s : St m) (hs : s.Valid) (x : Fin (m + 2)) (hx : 2 ≤ x.val) :
    ∃ (s' : St m) (p : Pos), s'.Valid ∧ s.cls.PosOK p ∧ s'.perm = s.perm * g x ∧
      s'.cls = s.cls.step p := by
  by_cases hA : x ∈ s.A
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hA
    obtain ⟨s', h1, h2, h3⟩ := stepA_all s hs k hk
    refine ⟨s', _, h1, ?_, h2, h3⟩
    simp only [St.cls, Cls.PosOK]
    omega
  by_cases hB : x ∈ s.B
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hB
    obtain ⟨s', h1, h2, h3⟩ := stepB_all s hs j hj
    refine ⟨s', _, h1, ?_, h2, h3⟩
    simp only [St.cls, Cls.PosOK]
    omega
  by_cases hO : x ∈ s.O.flatten
  · obtain ⟨l, hl, hxl⟩ := List.mem_flatten.1 hO
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hxl
    obtain ⟨s', h1, h2, h3⟩ := stepO_all s hs i hi j hj
    refine ⟨s', _, h1, ?_, h2, h3⟩
    simp only [St.cls, Cls.PosOK, List.length_map]
    exact hi
  · obtain ⟨s', h1, h2, h3⟩ := stepF_all s hs x hx hA hB hO
    exact ⟨s', Pos.fix, h1, trivial, h2, h3⟩

/-- Every row of the table except `fix` is realized by a move. -/
theorem step_realize {m : ℕ} (s : St m) (hs : s.Valid) (p : Pos) (hp : p ≠ Pos.fix)
    (hok : s.cls.PosOK p) :
    ∃ (x : Fin (m + 2)) (s' : St m), 2 ≤ x.val ∧ s'.Valid ∧ s'.perm = s.perm * g x ∧
      s'.cls = s.cls.step p := by
  cases p with
  | inA k =>
    simp only [St.cls, Cls.PosOK] at hok
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk : k < s.A.length := by omega
    obtain ⟨s', h1, h2, h3⟩ := stepA_all s hs k hk
    refine ⟨_, s', valid_ge2 s hs _ ?_, h1, h2, h3⟩
    simp
  | inB j =>
    simp only [St.cls, Cls.PosOK] at hok
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hj : j < s.B.length := by omega
    obtain ⟨s', h1, h2, h3⟩ := stepB_all s hs j hj
    refine ⟨_, s', valid_ge2 s hs _ ?_, h1, h2, h3⟩
    simp
  | inO i =>
    simp only [St.cls, Cls.PosOK, List.length_map] at hok
    have h2len := hs.2 s.O[i] (List.getElem_mem hok)
    have hj : 0 < s.O[i].length := by omega
    obtain ⟨s', h1, h2, h3⟩ := stepO_all s hs i hok 0 hj
    refine ⟨_, s', valid_ge2 s hs _ ?_, h1, h2, h3⟩
    simp only [List.mem_append]
    right
    exact List.mem_flatten.2 ⟨s.O[i], List.getElem_mem hok, List.getElem_mem hj⟩
  | fix => exact absurd rfl hp

/-- Lower bound: sorting needs at least `F` moves. -/
theorem lower {m : ℕ} (k : ℕ) (s : St m) (hs : s.Valid) (h : ReachIn k s.perm 1) :
    s.cls.F ≤ k := by
  induction k generalizing s with
  | zero =>
    have h1 : s.perm = 1 := h
    have h2 := (St.perm_eq_one_iff s hs).1 h1
    have hb : Bal 0 0 [] := ⟨[], [], by simp, by simp⟩
    rw [h2]
    simp [Cls.F, Cls.I, hb]
  | succ k ih =>
    obtain ⟨x, hx, hr⟩ := h
    obtain ⟨s', p, hs', hp, h1, h2⟩ := step_all s hs x hx
    have := ih s' hs' (by rw [h1]; exact hr)
    have hP := lemmaP s.cls (St.cls_WF s hs) p hp
    rw [← h2] at hP
    omega

theorem even_I {m : ℕ} (s : St m) (hs : s.Valid) (he : sign s.perm = 1) : Even s.cls.I := by
  rw [St.sign_perm s hs] at he
  exact (neg_one_pow_eq_one_iff_even (by decide)).1 he

theorem upper_aux {m : ℕ} (n : ℕ) : ∀ s : St m, s.Valid → sign s.perm = 1 → s.cls.F = n →
    ReachIn n s.perm 1 := by
  induction n with
  | zero =>
    intro s hs he hF
    have h1 := F_eq_zero s.cls (St.cls_WF s hs) hF
    exact (St.perm_eq_one_iff s hs).2 h1
  | succ n ih =>
    intro s hs he hF
    have hE := even_I s hs he
    obtain ⟨p, hp, hok, hF'⟩ := lemmaR s.cls (St.cls_WF s hs) hE (by omega)
    obtain ⟨x, s', hx, hs', h1, h2⟩ := step_realize s hs p hp hok
    have hsg : sign s'.perm = 1 := by rw [h1, map_mul, he, sign_g x hx, mul_one]
    have hF2 : s'.cls.F = n := by rw [h2]; omega
    exact ⟨x, hx, by rw [← h1]; exact ih s' hs' hsg hF2⟩

/-- Upper bound: an even permutation is sorted in exactly `F` moves. -/
theorem upper {m : ℕ} (s : St m) (hs : s.Valid) (he : sign s.perm = 1) :
    ReachIn s.cls.F s.perm 1 :=
  upper_aux _ s hs he rfl

theorem reachIn_iff {m : ℕ} (k : ℕ) (σ τ : Perm (Fin (m + 2))) :
    ReachIn k σ τ ↔ ∃ w, IsWord (m + 2) w (σ⁻¹ * τ) ∧ w.length = k := by
  induction k generalizing σ with
  | zero =>
    constructor
    · intro h
      have h' : σ = τ := h
      subst h'
      exact ⟨[], ⟨by simp, by simp⟩, rfl⟩
    · rintro ⟨w, ⟨_, hw⟩, hl⟩
      have : w = [] := List.length_eq_zero_iff.1 hl
      subst this
      simp only [List.prod_nil] at hw
      exact inv_mul_eq_one.1 hw.symm
  | succ k ih =>
    constructor
    · rintro ⟨x, hx, hr⟩
      obtain ⟨w, ⟨hg, hp⟩, hl⟩ := (ih _).1 hr
      refine ⟨gen x hx :: w, ⟨?_, ?_⟩, by simp [hl]⟩
      · intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨x, hx, rfl⟩
        · exact hg t ht
      · rw [List.prod_cons, hp, gen_eq_g]
        group
    · rintro ⟨w, ⟨hg, hp⟩, hl⟩
      cases w with
      | nil => simp at hl
      | cons a w =>
        obtain ⟨x, hx, rfl⟩ := hg a (List.mem_cons_self)
        refine ⟨x, hx, (ih _).2 ⟨w, ⟨fun t ht => hg t (List.mem_cons_of_mem _ ht), ?_⟩,
          by simpa using hl⟩⟩
        rw [List.prod_cons, gen_eq_g] at hp
        rw [mul_inv_rev, mul_assoc, ← hp]
        group

/-- The vertices reachable from the identity are exactly the even permutations. -/
theorem reachable_iff (n : ℕ) (hn : 2 ≤ n) (σ : Perm (Fin n)) :
    (∃ w, IsWord n w σ) ↔ sign σ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  constructor
  · rintro ⟨w, hg, hp⟩
    subst hp
    induction w with
    | nil => simp
    | cons a w ih =>
      obtain ⟨x, hx, rfl⟩ := hg a (List.mem_cons_self)
      rw [List.prod_cons, map_mul, gen_eq_g, sign_g x hx, one_mul]
      exact ih (fun t ht => hg t (List.mem_cons_of_mem _ ht))
  · intro he
    obtain ⟨s, hs, hp⟩ := St.decompose σ⁻¹
    have hsg : sign s.perm = 1 := by rw [hp, map_inv, he]; simp
    obtain ⟨w, hw, _⟩ := (reachIn_iff _ _ _).1 (upper s hs hsg)
    rw [hp] at hw
    simp only [inv_inv, mul_one] at hw
    exact ⟨w, hw⟩

theorem dist_eq_F {m : ℕ} (s : St m) (hs : s.Valid) (he : sign s.perm = 1) :
    dist (m + 2) s.perm⁻¹ = s.cls.F := by
  have hr := (reachIn_iff _ _ _).1 (upper s hs he)
  apply le_antisymm
  · obtain ⟨w, hw, hl⟩ := hr
    simp only [mul_one] at hw
    exact hl ▸ Nat.sInf_le ⟨w, hw, rfl⟩
  · have hne : {k | ∃ w, IsWord (m + 2) w s.perm⁻¹ ∧ w.length = k}.Nonempty := by
      obtain ⟨w, hw, hl⟩ := hr
      simp only [mul_one] at hw
      exact ⟨_, w, hw, rfl⟩
    obtain ⟨w, hw, hl⟩ := Nat.sInf_mem hne
    apply lower _ s hs
    rw [reachIn_iff]
    refine ⟨w, ?_, hl⟩
    rw [mul_one]
    exact hw


/-! New part: counting the permutations of each class, and the layer sizes. -/

/-! Computable metric (Group B). -/

/-- The subset-sum bitmask of a job list: bit `t` is set iff some sub-list sums to `t`
(`testBit_ssum`). -/
def ssum : List ℕ → ℕ
  | [] => 1
  | j :: J => ssum J ||| (ssum J <<< j)

/-- Computable balance test (`bal_iff_balB`): `a + sum JA = b + sum JB` means
`2 * sum JA = b + sum J - a`. -/
def balB (a b : ℕ) (J : List ℕ) : Bool :=
  decide (a ≤ b + J.sum) && ((b + J.sum - a) % 2 == 0) && (ssum J).testBit ((b + J.sum - a) / 2)

/-- The metric `F` with the computable balance test (`Cls.Fc_eq`). -/
def Cls.Fc (c : Cls) : ℕ :=
  if c.S then (if balB c.a (c.b + 1) c.J then c.I - 1 else c.I)
  else (if balB c.a c.b c.J then c.I else c.I + 1)

/-- `zf l` is the product of the factorials of the multiplicities of the entries of `l`
(`zf_eq`). -/
def zf : List ℕ → ℕ
  | [] => 1
  | x :: l => (l.count x + 1) * zf l


theorem B_split {j : ℕ} {J JA JB : List ℕ} (h : (j :: J).Perm (JA ++ JB)) :
    (∃ JA', J.Perm (JA' ++ JB) ∧ JA.Perm (j :: JA')) ∨
    (∃ JB', J.Perm (JA ++ JB') ∧ JB.Perm (j :: JB')) := by
  have hm : j ∈ JA ++ JB := h.subset (List.mem_cons_self ..)
  rcases List.mem_append.1 hm with h1 | h1
  · left
    refine ⟨JA.erase j, ?_, List.perm_cons_erase h1⟩
    have h2 : (j :: J).Perm (j :: ((JA.erase j) ++ JB)) :=
      h.trans (((List.perm_cons_erase h1).append_right JB).trans (List.Perm.refl _))
    exact h2.cons_inv
  · right
    refine ⟨JB.erase j, ?_, List.perm_cons_erase h1⟩
    have h2 : (j :: J).Perm (j :: (JA ++ (JB.erase j))) :=
      h.trans (((List.perm_cons_erase h1).append_left JA).trans List.perm_middle)
    exact h2.cons_inv

/-- Bit `t` of the subset-sum bitmask. -/
theorem testBit_ssum (J : List ℕ) (t : ℕ) :
    (ssum J).testBit t = true ↔ ∃ JA JB : List ℕ, J.Perm (JA ++ JB) ∧ JA.sum = t := by
  induction J generalizing t with
  | nil =>
    simp only [ssum, List.nil_perm, List.append_eq_nil_iff]
    constructor
    · intro h
      have : t = 0 := by
        by_contra hne
        have := Nat.testBit_one_eq_true_iff_self_eq_zero.1 h
        exact hne this
      exact ⟨[], [], ⟨rfl, rfl⟩, by simp [this]⟩
    · rintro ⟨JA, JB, ⟨h1, h2⟩, h3⟩
      subst h1
      simp at h3
      subst h3
      simp
  | cons j J ih =>
    simp only [ssum, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, ih]
    constructor
    · rintro (⟨JA, JB, h1, h2⟩ | ⟨hj, JA, JB, h1, h2⟩)
      · exact ⟨JA, j :: JB, (List.Perm.cons j h1).trans List.perm_middle.symm, h2⟩
      · refine ⟨j :: JA, JB, ?_, by simp [h2]; omega⟩
        simpa using List.Perm.cons j h1
    · rintro ⟨JA, JB, h1, h2⟩
      rcases B_split h1 with ⟨JA', h3, h4⟩ | ⟨JB', h3, h4⟩
      · right
        have : JA.sum = j + JA'.sum := by rw [h4.sum_eq]; simp
        exact ⟨by omega, JA', JB, h3, by omega⟩
      · left
        exact ⟨JA, JB', h3, h2⟩

/-- The balance test. -/
theorem bal_iff_balB (a b : ℕ) (J : List ℕ) : Bal a b J ↔ balB a b J = true := by
  simp only [balB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, testBit_ssum]
  constructor
  · rintro ⟨JA, JB, h1, h2⟩
    have hs := h1.sum_eq
    rw [List.sum_append] at hs
    refine ⟨⟨by omega, by omega⟩, JA, JB, h1, by omega⟩
  · rintro ⟨⟨h1, h2⟩, JA, JB, h3, h4⟩
    have hs := h3.sum_eq
    rw [List.sum_append] at hs
    exact ⟨JA, JB, h3, by omega⟩

/-- The computable metric is the metric. -/
theorem Cls.Fc_eq (c : Cls) : c.Fc = c.F := by
  unfold Cls.Fc Cls.F
  by_cases hS : c.S = true
  · by_cases h : Bal c.a (c.b + 1) c.J
    · have h' := (bal_iff_balB _ _ _).1 h
      simp [hS, h, h']
    · have h' : ¬ balB c.a (c.b + 1) c.J = true := fun x => h ((bal_iff_balB _ _ _).2 x)
      simp [hS, h, h']
  · by_cases h : Bal c.a c.b c.J
    · have h' := (bal_iff_balB _ _ _).1 h
      simp [hS, h, h']
    · have h' : ¬ balB c.a c.b c.J = true := fun x => h ((bal_iff_balB _ _ _).2 x)
      simp [hS, h, h']

/-- `F` does not depend on the order of the jobs. -/
theorem Cls.F_perm (S : Bool) (a b : ℕ) (J J' : List ℕ) (h : J.Perm J') :
    (⟨S, a, b, J⟩ : Cls).F = (⟨S, a, b, J'⟩ : Cls).F := by
  have hb : ∀ x y : ℕ, Bal x y J ↔ Bal x y J' := fun x y =>
    ⟨fun ⟨JA, JB, h1, h2⟩ => ⟨JA, JB, h.symm.trans h1, h2⟩,
     fun ⟨JA, JB, h1, h2⟩ => ⟨JA, JB, h.trans h1, h2⟩⟩
  have hs := h.sum_eq
  unfold Cls.F Cls.I
  have e1 := hb a (b + 1)
  have e2 := hb a b
  by_cases h1 : Bal a (b + 1) J <;> by_cases h2 : Bal a b J <;>
    by_cases h3 : Bal a (b + 1) J' <;> by_cases h4 : Bal a b J' <;>
    cases S <;> simp_all

/-- `F` is `a + b + sum J` or one more, for D- and S-classes alike. -/
theorem Cls.Fc_bounds (c : Cls) :
    c.a + c.b + c.J.sum ≤ c.Fc ∧ c.Fc ≤ c.a + c.b + c.J.sum + 1 := by
  unfold Cls.Fc Cls.I
  split_ifs <;> simp

/-- `zf` is the factor of `Equiv.Perm.card_of_cycleType`. -/
theorem zf_eq (l : List ℕ) :
    zf l = ∏ n ∈ (l : Multiset ℕ).toFinset, ((l : Multiset ℕ).count n).factorial := by
  induction l with
  | nil => simp [zf]
  | cons x l ih =>
    have hc : ∀ n, ((x :: l : List ℕ) : Multiset ℕ).count n = (l : Multiset ℕ).count n + (if n = x then 1 else 0) := by
      intro n
      simp only [← Multiset.cons_coe, Multiset.count_cons]
    simp only [zf, ih]
    by_cases hx : x ∈ l
    · have hxm : x ∈ (l : Multiset ℕ).toFinset := by simpa using hx
      have : ((x :: l : List ℕ) : Multiset ℕ).toFinset = (l : Multiset ℕ).toFinset := by
        ext y; simp only [Multiset.mem_toFinset, ← Multiset.cons_coe, Multiset.mem_cons]
        constructor
        · rintro (rfl | h); exact hx; exact h
        · exact Or.inr
      rw [this, ← Finset.mul_prod_erase _ _ hxm, ← Finset.mul_prod_erase _ _ hxm, ← mul_assoc]
      have hcx := hc x
      simp only [if_true] at hcx
      rw [hcx, Nat.factorial_succ]
      have : ∏ n ∈ (l : Multiset ℕ).toFinset.erase x, (((x :: l : List ℕ) : Multiset ℕ).count n).factorial
          = ∏ n ∈ (l : Multiset ℕ).toFinset.erase x, ((l : Multiset ℕ).count n).factorial := by
        apply Finset.prod_congr rfl
        intro n hn
        rw [hc n, if_neg (Finset.ne_of_mem_erase hn)]
        rfl
      rw [this]
      simp only [Multiset.coe_count, List.count_cons_self] at *
    · have hxm : x ∉ (l : Multiset ℕ).toFinset := by simpa using hx
      have : ((x :: l : List ℕ) : Multiset ℕ).toFinset = insert x (l : Multiset ℕ).toFinset := by
        ext y; simp [← Multiset.cons_coe]
      rw [this, Finset.prod_insert hxm]
      have h0 : (l : Multiset ℕ).count x = 0 := Multiset.count_eq_zero.2 (by simpa using hx)
      have hcx := hc x
      rw [h0] at hcx
      simp only [if_true] at hcx
      rw [hcx]
      have : ∏ n ∈ (l : Multiset ℕ).toFinset, (((x :: l : List ℕ) : Multiset ℕ).count n).factorial
          = ∏ n ∈ (l : Multiset ℕ).toFinset, ((l : Multiset ℕ).count n).factorial := by
        apply Finset.prod_congr rfl
        intro n hn
        rw [hc n, if_neg (by rintro rfl; exact hxm hn)]
        rfl
      rw [this]
      simp [List.count_eq_zero_of_not_mem hx]


/-! Partitions (Group P). -/

/-- The partitions with parts in `[2, p]` and sum at most `b`, as nonincreasing lists: first the
number `k` of parts `p`, then a partition with parts at most `p - 1`. -/
def parts : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | 1, _ => [[]]
  | p + 2, b => (List.range (b / (p + 2) + 1)).flatMap
      (fun k => (parts (p + 1) (b - k * (p + 2))).map (fun r => List.replicate k (p + 2) ++ r))


/-- The lists of `parts p b` are partitions with parts in `[2, p]` and sum at most `b`. -/
theorem parts_mem (p b : ℕ) (l : List ℕ) (h : l ∈ parts p b) :
    (∀ x ∈ l, 2 ≤ x ∧ x ≤ p) ∧ l.sum ≤ b := by
  induction p generalizing b l with
  | zero => simp [parts] at h; subst h; simp
  | succ p ih =>
    cases p with
    | zero => simp [parts] at h; subst h; simp
    | succ p =>
      simp only [parts, List.mem_flatMap, List.mem_map, List.mem_range] at h
      obtain ⟨k, hk, r, hr, rfl⟩ := h
      obtain ⟨h1, h2⟩ := ih _ r hr
      have hk' : k * (p + 2) ≤ b := by
        have := Nat.lt_succ_iff.1 hk
        exact (Nat.le_div_iff_mul_le (by omega)).1 this
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · have := List.eq_of_mem_replicate hx; omega
        · have := h1 x hx; omega
      · rw [List.sum_append, List.sum_replicate]; simp; omega

/-- Every such multiset is listed. -/
theorem parts_complete (p b : ℕ) (μ : Multiset ℕ) (h1 : ∀ x ∈ μ, 2 ≤ x ∧ x ≤ p)
    (h2 : μ.sum ≤ b) : ∃ l ∈ parts p b, (l : Multiset ℕ) = μ := by
  induction p generalizing b μ with
  | zero =>
    have : μ = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]; intro x hx; have := h1 x hx; omega
    subst this; exact ⟨[], by simp [parts], rfl⟩
  | succ p ih =>
    cases p with
    | zero =>
      have : μ = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]; intro x hx; have := h1 x hx; omega
      subst this; exact ⟨[], by simp [parts], rfl⟩
    | succ p =>
      set k := μ.count (p + 2) with hkdef
      set μ' := μ.filter (· ≠ p + 2) with hμ'
      have hsplit : μ = Multiset.replicate k (p + 2) + μ' := by
        have : μ.filter (· = p + 2) = Multiset.replicate k (p + 2) := by
          rw [Multiset.filter_eq']; 
        rw [← this]; exact (Multiset.filter_add_not _ μ).symm
      have hsum : μ.sum = k * (p + 2) + μ'.sum := by
        conv_lhs => rw [hsplit]
        rw [Multiset.sum_add, Multiset.sum_replicate]; simp
      have hkb : k ≤ b / (p + 2) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      have h1' : ∀ x ∈ μ', 2 ≤ x ∧ x ≤ p + 1 := by
        intro x hx
        rw [hμ', Multiset.mem_filter] at hx
        have := h1 x hx.1; have := hx.2; omega
      obtain ⟨l, hl, hlμ⟩ := ih (b - k * (p + 2)) μ' h1' (by omega)
      refine ⟨List.replicate k (p + 2) ++ l, ?_, ?_⟩
      · simp only [parts, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨k, by omega, l, hl, rfl⟩
      · rw [← Multiset.coe_add, hlμ, Multiset.coe_replicate]; exact hsplit.symm

/-- Helper: the list of multisets, written with an explicit function type. -/
theorem P_nodup (p b : ℕ) : ((parts p b).map (fun l : List ℕ => (l : Multiset ℕ))).Nodup := by
  induction p generalizing b with
  | zero => simp [parts]
  | succ p ih =>
    cases p with
    | zero => simp [parts]
    | succ p =>
      rw [parts, List.map_flatMap]
      rw [List.nodup_flatMap]
      refine ⟨fun k _ => ?_, ?_⟩
      · have := ih (b - k * (p + 2))
        rw [List.map_map]
        have e : ((fun l : List ℕ => (l : Multiset ℕ)) ∘ fun r => List.replicate k (p + 2) ++ r)
            = (fun m => Multiset.replicate k (p + 2) + m) ∘ (fun r : List ℕ => (r : Multiset ℕ)) := by
          funext r; simp only [Function.comp]; rw [← Multiset.coe_replicate, ← Multiset.coe_add]
        rw [e, ← List.map_map]
        exact this.map (fun a b h => by simpa using h)
      · refine List.Nodup.pairwise_of_forall_ne List.nodup_range ?_
        intro a _ a' _ hne x hx hx'
        simp only [List.mem_map] at hx hx'
        obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hx
        obtain ⟨_, ⟨r', hr', e⟩, e2⟩ := hx'
        have hc : ∀ (k : ℕ) (r : List ℕ), r ∈ parts (p + 1) (b - k * (p + 2)) →
            ((List.replicate k (p + 2) ++ r : List ℕ) : Multiset ℕ).count (p + 2) = k := by
          intro k r hr
          have hm := (parts_mem _ _ _ hr).1
          rw [Multiset.coe_count, List.count_append, List.count_replicate_self,
            List.count_eq_zero_of_not_mem]
          · rfl
          · intro hh; have := (hm _ hh).2; omega
        have h1 := hc a r hr
        have h2 := hc a' r' hr'
        rw [e, e2] at h2
        omega

/-- Each multiset is listed once. -/
theorem parts_nodup (p b : ℕ) : ((parts p b).map (fun l => (l : Multiset ℕ))).Nodup := by
  have := P_nodup p b
  convert this using 1
  induction parts p b <;> simp_all


/-! The key of a permutation (proved here; Group K below). -/

/-- The key of cycle data: the flag, the arc lengths, and the multiset of the lengths of the other
cycles. -/
def St.key {m : ℕ} (s : St m) : Bool × ℕ × ℕ × Multiset ℕ :=
  (s.S, s.A.length, s.B.length, ((s.O.map List.length : List ℕ) : Multiset ℕ))

/-- The key of a permutation, read off from some cycle data of it. It does not depend on the
choice (`keyOf_perm`). -/
noncomputable def keyOf {m : ℕ} (σ : Perm (Fin (m + 2))) : Bool × ℕ × ℕ × Multiset ℕ :=
  (Classical.choose (St.decompose σ)).key

/-- The cycle type of a product of disjoint cycles. -/
theorem cycleType_prodO {α : Type*} [DecidableEq α] [Fintype α] (O : List (List α))
    (h : O.flatten.Nodup) (hl : ∀ c ∈ O, 2 ≤ c.length) :
    (O.map List.formPerm).prod.cycleType = ((O.map List.length : List ℕ) : Multiset ℕ) := by
  induction O with
  | nil => simp
  | cons c O ih =>
    simp only [List.flatten_cons] at h
    have hO := List.nodup_append.1 h
    have hc2 := hl c List.mem_cons_self
    simp only [List.map_cons, List.prod_cons]
    have hd : (c.formPerm).Disjoint (O.map List.formPerm).prod := by
      intro x
      by_cases hx : x ∈ c
      · right
        apply prodO_apply
        intro hx2
        exact hO.2.2 x hx x hx2 rfl
      · left
        exact List.formPerm_apply_of_notMem hx
    rw [hd.cycleType_mul, ih hO.2.1 (fun d hd => hl d (List.mem_cons_of_mem _ hd)),
      (List.isCycle_formPerm hO.1 hc2).cycleType, List.support_formPerm_of_nodup _ hO.1,
      List.toFinset_card_of_nodup hO.1]
    · simp
    · intro x hx
      rw [hx] at hc2
      simp at hc2
/-- Iterates agree on a list where `f` agrees with its `formPerm`. -/
theorem pow_agree {α : Type*} [DecidableEq α] (f : Perm α) (L : List α)
    (hfg : ∀ y ∈ L, f y = L.formPerm y) (x : α) (hx : x ∈ L) (k : ℕ) :
    (f ^ k) x = (L.formPerm ^ k) x ∧ (L.formPerm ^ k) x ∈ L := by
  induction k with
  | zero => simp [hx]
  | succ k ih =>
    rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih.1]
    exact ⟨hfg _ ih.2, List.formPerm_apply_mem_of_mem ih.2⟩

/-- Iterates of `0`: the arc `A`, then `1` (S-data) or `0` (D-data). -/
theorem St.iter0 {m : ℕ} (s : St m) (hs : s.Valid) :
    (∀ k (hk : k < s.A.length), (s.perm ^ (k + 1)) 0 = s.A[k]) ∧
      (s.perm ^ (s.A.length + 1)) 0 = if s.S then 1 else 0 := by
  obtain ⟨S, A, B, O⟩ := s
  obtain ⟨hn, hO2⟩ := hs
  simp only at hn hO2 ⊢
  have hn' := hn
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn'
  obtain ⟨⟨h01, ⟨h0A, h0B⟩, h0O⟩, ⟨⟨h1A, h1B⟩, h1O⟩, ⟨hAn, hBn, hAB⟩, hOn, hABO⟩ := hn'
  cases S with
  | true =>
    set L : List (Fin (m + 2)) := 0 :: (A ++ 1 :: B) with hLdef
    have hL : L.Nodup := by
      simp only [hLdef, List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
      grind
    have hagree : ∀ y ∈ L, St.perm ⟨true, A, B, O⟩ y = L.formPerm y := by
      intro y hy
      simp only [St.perm, if_true, Perm.mul_apply]
      congr 1
      apply prodO_apply
      intro hyO
      simp only [hLdef, List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | hy | rfl | hy
      · exact h0O hyO
      · exact hABO y (Or.inl hy) y hyO rfl
      · exact h1O hyO
      · exact hABO y (Or.inr hy) y hyO rfl
    have hlen : L.length = A.length + B.length + 2 := by simp [hLdef]; omega
    have key : ∀ k (hk : k < L.length), (St.perm ⟨true, A, B, O⟩ ^ k) 0 = L[k] := by
      intro k hk
      have h0 : (0 : Fin (m + 2)) = L[0] := by simp [hLdef]
      rw [(pow_agree _ L hagree 0 (by simp [hLdef]) k).1, h0,
        List.formPerm_pow_apply_getElem L hL k 0 (by simp [hLdef])]
      simp only [zero_add, Nat.mod_eq_of_lt hk]
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [key (k + 1) (by omega)]
      simp [hLdef, List.getElem_append_left hk]
    · rw [key (A.length + 1) (by omega)]
      simp [hLdef]
  | false =>
    have hL : (0 :: A).Nodup := by
      simp only [List.nodup_cons]
      exact ⟨h0A, hAn⟩
    have hagree : ∀ y ∈ (0 :: A), St.perm ⟨false, A, B, O⟩ y = (0 :: A).formPerm y := by
      intro y hy
      simp only [St.perm, Bool.false_eq_true, if_false, Perm.mul_apply]
      have hyO : y ∉ O.flatten := by
        intro hyO
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact h0O hyO
        · exact hABO y (Or.inl hy) y hyO rfl
      have hyB : y ∉ 1 :: B := by
        simp only [List.mem_cons] at hy
        simp only [List.mem_cons, not_or]
        rcases hy with rfl | hy
        · exact ⟨h01, h0B⟩
        · exact ⟨fun e => h1A (e ▸ hy), fun hb => hAB y hy y hb rfl⟩
      rw [prodO_apply O y hyO, List.formPerm_apply_of_notMem hyB]
    have key : ∀ k, (St.perm ⟨false, A, B, O⟩ ^ k) 0 =
        (0 :: A)[k % (0 :: A).length]'(Nat.mod_lt _ (Nat.zero_lt_succ _)) := by
      intro k
      rw [(pow_agree _ _ hagree 0 List.mem_cons_self k).1, List.formPerm_pow_apply_head 0 A hL k]
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [key (k + 1)]
      have : (k + 1) % (A.length + 1) = k + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [List.length_cons, this, List.getElem_cons_succ]
    · rw [key (A.length + 1)]
      simp

/-- Iterates of `1`: the arc `B`, then `0` (S-data) or `1` (D-data). -/
theorem St.iter1 {m : ℕ} (s : St m) (hs : s.Valid) :
    (∀ k (hk : k < s.B.length), (s.perm ^ (k + 1)) 1 = s.B[k]) ∧
      (s.perm ^ (s.B.length + 1)) 1 = if s.S then 0 else 1 := by
  obtain ⟨S, A, B, O⟩ := s
  obtain ⟨hn, hO2⟩ := hs
  simp only at hn hO2 ⊢
  have hn' := hn
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn'
  obtain ⟨⟨h01, ⟨h0A, h0B⟩, h0O⟩, ⟨⟨h1A, h1B⟩, h1O⟩, ⟨hAn, hBn, hAB⟩, hOn, hABO⟩ := hn'
  cases S with
  | true =>
    have hL : (1 :: (B ++ 0 :: A)).Nodup := by
      simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
      grind
    have hrot : (0 :: (A ++ 1 :: B)).formPerm = (1 :: (B ++ 0 :: A)).formPerm := by
      have h2 : (0 :: A ++ 1 :: B).Nodup := by
        simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_cons,
          List.mem_append, not_or]
        grind
      simpa using formPerm_append_comm (0 :: A) (1 :: B) h2
    have hagree : ∀ y ∈ (1 :: (B ++ 0 :: A)), St.perm ⟨true, A, B, O⟩ y =
        (1 :: (B ++ 0 :: A)).formPerm y := by
      intro y hy
      simp only [St.perm, if_true, Perm.mul_apply, hrot]
      congr 1
      apply prodO_apply
      intro hyO
      simp only [List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | hy | rfl | hy
      · exact h1O hyO
      · exact hABO y (Or.inr hy) y hyO rfl
      · exact h0O hyO
      · exact hABO y (Or.inl hy) y hyO rfl
    have key : ∀ k, (St.perm ⟨true, A, B, O⟩ ^ k) 1 =
        (1 :: (B ++ 0 :: A))[k % (1 :: (B ++ 0 :: A)).length]'(Nat.mod_lt _ (Nat.zero_lt_succ _)) := by
      intro k
      rw [(pow_agree _ _ hagree 1 List.mem_cons_self k).1,
        List.formPerm_pow_apply_head 1 _ hL k]
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [key (k + 1)]
      have : (k + 1) % (B.length + (A.length + 1) + 1) = k + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [List.length_cons, List.length_append, this, List.getElem_cons_succ]
      rw [List.getElem_append_left hk]
    · rw [key (B.length + 1)]
      have : (B.length + 1) % (B.length + (A.length + 1) + 1) = B.length + 1 :=
        Nat.mod_eq_of_lt (by omega)
      simp only [List.length_cons, List.length_append, this, List.getElem_cons_succ, if_true]
      simp
  | false =>
    have hL : (1 :: B).Nodup := by
      simp only [List.nodup_cons]
      exact ⟨h1B, hBn⟩
    have hagree : ∀ y ∈ (1 :: B), St.perm ⟨false, A, B, O⟩ y = (1 :: B).formPerm y := by
      intro y hy
      simp only [St.perm, Bool.false_eq_true, if_false, Perm.mul_apply]
      have hyO : y ∉ O.flatten := by
        intro hyO
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact h1O hyO
        · exact hABO y (Or.inr hy) y hyO rfl
      rw [prodO_apply O y hyO]
      apply List.formPerm_apply_of_notMem
      have hz := List.formPerm_apply_mem_of_mem hy
      simp only [List.mem_cons] at hz ⊢
      rintro (h | h)
      · rcases hz with hz | hz
        · rw [h] at hz; exact h01 hz
        · rw [h] at hz; exact h0B hz
      · rcases hz with hz | hz
        · rw [hz] at h; exact h1A h
        · exact hAB _ h _ hz rfl
    have key : ∀ k, (St.perm ⟨false, A, B, O⟩ ^ k) 1 =
        (1 :: B)[k % (1 :: B).length]'(Nat.mod_lt _ (Nat.zero_lt_succ _)) := by
      intro k
      rw [(pow_agree _ _ hagree 1 List.mem_cons_self k).1, List.formPerm_pow_apply_head 1 B hL k]
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [key (k + 1)]
      have : (k + 1) % (B.length + 1) = k + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [List.length_cons, this, List.getElem_cons_succ]
    · rw [key (B.length + 1)]
      simp

/-- Arc points are neither `0` nor `1`. -/
theorem U_arcA_ne {m : ℕ} (s : St m) (hs : s.Valid) (k : ℕ) (hk : k < s.A.length) :
    s.A[k] ≠ 0 ∧ s.A[k] ≠ 1 := by
  have hn := hs.1
  simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hn
  have hm : s.A[k] ∈ s.A := List.getElem_mem hk
  exact ⟨fun e => hn.1.2.1.1 (e ▸ hm), fun e => hn.2.1.1.1 (e ▸ hm)⟩

/-- Arc points are neither `0` nor `1`. -/
theorem U_arcB_ne {m : ℕ} (s : St m) (hs : s.Valid) (k : ℕ) (hk : k < s.B.length) :
    s.B[k] ≠ 0 ∧ s.B[k] ≠ 1 := by
  have hn := hs.1
  simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hn
  have hm : s.B[k] ∈ s.B := List.getElem_mem hk
  exact ⟨fun e => hn.1.2.1.2 (e ▸ hm), fun e => hn.2.1.1.2 (e ▸ hm)⟩

/-- `0 ≠ 1` in `Fin (m + 2)`. -/
theorem U_zero_ne_one {m : ℕ} : (0 : Fin (m + 2)) ≠ 1 := by
  intro e; have := congrArg Fin.val e; simp at this

/-- The arc `A` is determined by the permutation (iterates of `0`). -/
theorem U_lenA_le {m : ℕ} (s t : St m) (hs : s.Valid) (ht : t.Valid) (h : s.perm = t.perm) :
    s.A.length ≤ t.A.length := by
  by_contra hlt
  replace hlt := Nat.lt_of_not_le hlt
  have h1 := (St.iter0 t ht).2
  have h2 := (St.iter0 s hs).1 t.A.length hlt
  rw [h] at h2
  rw [h2] at h1
  obtain ⟨n0, n1⟩ := U_arcA_ne s hs _ hlt
  split_ifs at h1
  · exact n1 h1
  · exact n0 h1

/-- The arc `B` is determined by the permutation (iterates of `1`). -/
theorem U_lenB_le {m : ℕ} (s t : St m) (hs : s.Valid) (ht : t.Valid) (h : s.perm = t.perm) :
    s.B.length ≤ t.B.length := by
  by_contra hlt
  replace hlt := Nat.lt_of_not_le hlt
  have h1 := (St.iter1 t ht).2
  have h2 := (St.iter1 s hs).1 t.B.length hlt
  rw [h] at h2
  rw [h2] at h1
  obtain ⟨n0, n1⟩ := U_arcB_ne s hs _ hlt
  split_ifs at h1
  · exact n0 h1
  · exact n1 h1

/-- The flag is determined by the permutation. -/
theorem U_S_eq {m : ℕ} (s t : St m) (hs : s.Valid) (ht : t.Valid) (h : s.perm = t.perm) :
    s.S = t.S := by
  have hl : s.A.length = t.A.length :=
    le_antisymm (U_lenA_le s t hs ht h) (U_lenA_le t s ht hs h.symm)
  have h1 := (St.iter0 s hs).2
  have h2 := (St.iter0 t ht).2
  rw [h, hl, h2] at h1
  have := @U_zero_ne_one m
  cases hS : s.S <;> cases hT : t.S <;> simp_all

/-- The cycle type of one cycle given by a list. -/
theorem U_cT_cons {α : Type*} [DecidableEq α] [Fintype α] (x : α) (l : List α)
    (h : (x :: l).Nodup) :
    (x :: l).formPerm.cycleType = if l = [] then 0 else {l.length + 1} := by
  cases l with
  | nil => simp
  | cons y l =>
    have := cycleType_prodO [x :: y :: l] (by simpa using h) (by simp)
    simpa using this

/-- The cycle type of the permutation of cycle data. -/
theorem U_cT_perm {m : ℕ} (s : St m) (hs : s.Valid) :
    s.perm.cycleType = (if s.S then {s.A.length + s.B.length + 2} else
      ((if s.A = [] then 0 else {s.A.length + 1}) + (if s.B = [] then 0 else {s.B.length + 1}))) +
      ((s.O.map List.length : List ℕ) : Multiset ℕ) := by
  obtain ⟨S, A, B, O⟩ := s
  obtain ⟨hn, hO2⟩ := hs
  simp only at hn hO2 ⊢
  have hn' := hn
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn'
  obtain ⟨⟨h01, ⟨h0A, h0B⟩, h0O⟩, ⟨⟨h1A, h1B⟩, h1O⟩, ⟨hAn, hBn, hAB⟩, hOn, hABO⟩ := hn'
  have hR := cycleType_prodO O hOn hO2
  cases S with
  | true =>
    have hL : (0 :: (A ++ 1 :: B)).Nodup := by
      simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
      grind
    have hd : (0 :: (A ++ 1 :: B)).formPerm.Disjoint (O.map List.formPerm).prod := by
      intro x
      by_cases hx : x ∈ 0 :: (A ++ 1 :: B)
      · right
        apply prodO_apply
        intro hxO
        simp only [List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | hx | rfl | hx
        · exact h0O hxO
        · exact hABO x (Or.inl hx) x hxO rfl
        · exact h1O hxO
        · exact hABO x (Or.inr hx) x hxO rfl
      · left
        exact List.formPerm_apply_of_notMem hx
    simp only [St.perm, if_true]
    rw [hd.cycleType_mul, hR, U_cT_cons 0 _ hL]
    simp only [List.append_eq_nil_iff, reduceCtorEq, and_false, if_false, List.length_append,
      List.length_cons]
    congr 2
  | false =>
    have hA : (0 :: A).Nodup := List.nodup_cons.2 ⟨h0A, hAn⟩
    have hB : (1 :: B).Nodup := List.nodup_cons.2 ⟨h1B, hBn⟩
    have hd1 : (0 :: A).formPerm.Disjoint (1 :: B).formPerm := by
      intro x
      by_cases hx : x ∈ 0 :: A
      · right
        apply List.formPerm_apply_of_notMem
        simp only [List.mem_cons] at hx ⊢
        rintro (rfl | hxB)
        · rcases hx with hx | hx
          · exact h01 hx.symm
          · exact h1A hx
        · rcases hx with rfl | hx
          · exact h0B hxB
          · exact hAB x hx x hxB rfl
      · left
        exact List.formPerm_apply_of_notMem hx
    have hd2 : ((0 :: A).formPerm * (1 :: B).formPerm).Disjoint (O.map List.formPerm).prod := by
      intro x
      by_cases hx : x ∈ O.flatten
      · left
        have hxA : x ∉ 0 :: A := by
          simp only [List.mem_cons, not_or]
          exact ⟨fun e => h0O (e ▸ hx), fun ha => hABO x (Or.inl ha) x hx rfl⟩
        have hxB : x ∉ 1 :: B := by
          simp only [List.mem_cons, not_or]
          exact ⟨fun e => h1O (e ▸ hx), fun hb => hABO x (Or.inr hb) x hx rfl⟩
        rw [Perm.mul_apply, List.formPerm_apply_of_notMem hxB, List.formPerm_apply_of_notMem hxA]
      · right
        exact prodO_apply O x hx
    simp only [St.perm, Bool.false_eq_true, if_false]
    rw [hd2.cycleType_mul, hd1.cycleType_mul, hR, U_cT_cons 0 A hA, U_cT_cons 1 B hB]

/-- The key does not depend on the cycle data. -/
theorem keyOf_perm {m : ℕ} (s : St m) (hs : s.Valid) : keyOf s.perm = s.key := by
  have ht := Classical.choose_spec (St.decompose s.perm)
  have hkey : keyOf s.perm = (Classical.choose (St.decompose s.perm)).key := rfl
  rw [hkey]
  generalize Classical.choose (St.decompose s.perm) = t at ht
  obtain ⟨htv, htp⟩ := ht
  have hA : t.A.length = s.A.length :=
    le_antisymm (U_lenA_le t s htv hs htp) (U_lenA_le s t hs htv htp.symm)
  have hB : t.B.length = s.B.length :=
    le_antisymm (U_lenB_le t s htv hs htp) (U_lenB_le s t hs htv htp.symm)
  have hS : t.S = s.S := U_S_eq t s htv hs htp
  have hc := U_cT_perm t htv
  rw [htp, U_cT_perm s hs, hS, hA, hB] at hc
  have hA0 : (t.A = []) ↔ (s.A = []) := by
    rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, hA]
  have hB0 : (t.B = []) ↔ (s.B = []) := by
    rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, hB]
  simp only [hA0, hB0] at hc
  have hO := (add_right_inj _).1 hc
  simp only [St.key, hS, hA, hB, hO]


/-- Removing the successor `σ 0` of `0` shortens the arc `A`. PROVED: the template for this
group. -/
theorem key_arcA {m : ℕ} (σ : Perm (Fin (m + 2))) (S : Bool) (a b : ℕ) (μ : Multiset ℕ)
    (h : keyOf σ = (S, a + 1, b, μ)) :
    2 ≤ (σ 0).val ∧ keyOf (σ * swap 0 (σ 0)) = (S, a, b, μ) := by
  obtain ⟨s, hs, rfl⟩ := St.decompose σ
  rw [keyOf_perm s hs] at h
  obtain ⟨S', A, B, O⟩ := s
  simp only [St.key, Prod.mk.injEq] at h
  obtain ⟨rfl, hA, hB, hO⟩ := h
  obtain ⟨x, A', rfl⟩ : ∃ x A', A = x :: A' := by
    cases A with
    | nil => simp at hA
    | cons x A' => exact ⟨x, A', rfl⟩
  obtain ⟨hn, hO2⟩ := hs
  simp only at hn hO2
  have hn' := hn
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn'
  obtain ⟨⟨h01, ⟨⟨h0x, h0A⟩, h0B⟩, h0O⟩, ⟨⟨⟨h1x, h1A⟩, h1B⟩, h1O⟩, ⟨⟨hxA, hAn⟩, hBn, hAB⟩,
    hOn, hABO⟩ := hn'
  have hxO : x ∉ O.flatten := fun hx => hABO x (Or.inl (Or.inl rfl)) x hx rfl
  have hR := swap_mul_prodO O 0 x h0O hxO
  have hs' : (⟨S', A', B, O⟩ : St m).Valid := by
    refine ⟨?_, hO2⟩
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn ⊢
    grind
  have hσ0 : St.perm ⟨S', x :: A', B, O⟩ 0 = x := by
    simp only [St.perm, Perm.mul_apply, prodO_apply O 0 h0O]
    cases S'
    · simp only [Bool.false_eq_true, if_false, Perm.mul_apply]
      rw [List.formPerm_apply_of_notMem
        (show (0 : Fin (m + 2)) ∉ 1 :: B by simp only [List.mem_cons, not_or]; exact ⟨h01, h0B⟩)]
      exact List.formPerm_apply_head _ _ _ (by
        simp only [List.nodup_cons, List.mem_cons, not_or]; exact ⟨⟨h0x, h0A⟩, hxA, hAn⟩)
    · simp only [if_true]
      have hnd : (0 :: x :: (A' ++ 1 :: B)).Nodup := by
        simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
        grind
      exact List.formPerm_apply_head _ _ _ hnd
  have hp : St.perm ⟨S', x :: A', B, O⟩ * swap 0 x = St.perm ⟨S', A', B, O⟩ := by
    simp only [St.perm]
    rw [mul_assoc, hR, ← mul_assoc]
    congr 1
    cases S'
    · simp only [Bool.false_eq_true, if_false]
      have hc : (1 :: B).formPerm * swap 0 x = swap 0 x * (1 :: B).formPerm := by
        rw [Equiv.mul_swap_eq_swap_mul,
          List.formPerm_apply_of_notMem
            (show (0 : Fin (m + 2)) ∉ 1 :: B by simp only [List.mem_cons, not_or]; exact ⟨h01, h0B⟩),
          List.formPerm_apply_of_notMem (show x ∉ 1 :: B by
            simp only [List.mem_cons, not_or]
            exact ⟨fun e => h1x e.symm, fun hb => hAB x (Or.inl rfl) x hb rfl⟩)]
      rw [mul_assoc, hc, ← mul_assoc]
      congr 1
      have := formPerm_split 0 x [] A' (by
        simp only [List.nil_append, List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨h0x, h0A⟩, hxA, hAn⟩)
      simpa using this
    · simp only [if_true]
      have := formPerm_split 0 x [] (A' ++ 1 :: B) (by
        simp only [List.nil_append, List.nodup_cons, List.nodup_append, List.mem_cons,
          List.mem_append, not_or]
        grind)
      simpa using this
  refine ⟨?_, ?_⟩
  · rw [hσ0]
    exact valid_ge2 (⟨S', x :: A', B, O⟩ : St m) ⟨hn, hO2⟩ x (by simp)
  rw [hσ0, hp, keyOf_perm _ hs']
  simp only [St.key, List.length_cons] at hA ⊢
  simp only [Prod.mk.injEq, true_and]
  exact ⟨by omega, hB, hO⟩


/-- The other cycles move each of their points, and keep it among their points. -/
theorem K_prodO_moved {α : Type*} [DecidableEq α] (O : List (List α)) (h : O.flatten.Nodup)
    (hl : ∀ c ∈ O, 2 ≤ c.length) (y : α) (hy : y ∈ O.flatten) :
    (O.map List.formPerm).prod y ≠ y ∧ (O.map List.formPerm).prod y ∈ O.flatten := by
  induction O with
  | nil => simp at hy
  | cons c O ih =>
    simp only [List.flatten_cons] at h hy
    have hO := List.nodup_append.1 h
    simp only [List.map_cons, List.prod_cons, Perm.mul_apply, List.flatten_cons, List.mem_append]
    rcases List.mem_append.1 hy with hyc | hyO
    · have hyO : y ∉ O.flatten := fun h2 => hO.2.2 y hyc y h2 rfl
      rw [prodO_apply O y hyO]
      exact ⟨(List.formPerm_apply_mem_ne_self_iff _ hO.1 y hyc).2 (hl c List.mem_cons_self),
        Or.inl (List.formPerm_apply_mem_of_mem hyc)⟩
    · obtain ⟨h1, h2⟩ := ih hO.2.1 (fun d hd => hl d (List.mem_cons_of_mem _ hd)) hyO
      have hc : (O.map List.formPerm).prod y ∉ c := fun h3 => hO.2.2 _ h3 _ h2 rfl
      rw [List.formPerm_apply_of_notMem hc]
      exact ⟨h1, Or.inr h2⟩

/-- A fixed point of the permutation of valid cycle data is not listed. -/
theorem K_fixed {m : ℕ} (s : St m) (hs : s.Valid) (y : Fin (m + 2)) (hy : s.perm y = y) :
    y ∉ s.A ∧ y ∉ s.B ∧ y ∉ s.O.flatten := by
  have hc : ∀ (z : Fin (m + 2)) (k : ℕ), (s.perm ^ (k + 1)) z = y → s.perm z = z := by
    intro z k hz
    apply (s.perm ^ (k + 1)).injective
    rw [← Perm.mul_apply, ← (Commute.self_pow s.perm (k + 1)).eq, Perm.mul_apply, hz, hy]
  refine ⟨fun hyA => ?_, fun hyB => ?_, fun hyO => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hyA
    have h0 := hc 0 k ((St.iter0 s hs).1 k hk)
    have e := (St.iter0 s hs).1 0 (by omega)
    rw [zero_add, pow_one, h0] at e
    exact (U_arcA_ne s hs 0 (by omega)).1 e.symm
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hyB
    have h1 := hc 1 k ((St.iter1 s hs).1 k hk)
    have e := (St.iter1 s hs).1 0 (by omega)
    rw [zero_add, pow_one, h1] at e
    exact (U_arcB_ne s hs 0 (by omega)).2 e.symm
  · obtain ⟨S, A, B, O⟩ := s
    obtain ⟨hn, hO2⟩ := hs
    simp only at hn hO2 hyO hy
    have hn' := hn
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn'
    obtain ⟨⟨h01, ⟨h0A, h0B⟩, h0O⟩, ⟨⟨h1A, h1B⟩, h1O⟩, ⟨hAn, hBn, hAB⟩, hOn, hABO⟩ := hn'
    obtain ⟨hR1, hR2⟩ := K_prodO_moved O hOn hO2 y hyO
    generalize hz : (O.map List.formPerm).prod y = z at hR1 hR2
    have hzA : z ∉ A := fun h => hABO z (Or.inl h) z hR2 rfl
    have hzB : z ∉ B := fun h => hABO z (Or.inr h) z hR2 rfl
    have hz0 : z ≠ 0 := fun e => h0O (e ▸ hR2)
    have hz1 : z ≠ 1 := fun e => h1O (e ▸ hR2)
    have hP : St.perm ⟨S, A, B, O⟩ y = z := by
      simp only [St.perm, Perm.mul_apply, hz]
      cases S
      · simp only [Bool.false_eq_true, if_false, Perm.mul_apply]
        rw [List.formPerm_apply_of_notMem (show z ∉ 1 :: B by
            simp only [List.mem_cons, not_or]; exact ⟨hz1, hzB⟩),
          List.formPerm_apply_of_notMem (show z ∉ 0 :: A by
            simp only [List.mem_cons, not_or]; exact ⟨hz0, hzA⟩)]
      · simp only [if_true]
        exact List.formPerm_apply_of_notMem (by
          simp only [List.mem_cons, List.mem_append, not_or]; exact ⟨hz0, hzA, hz1, hzB⟩)
    exact hR1 (hP ▸ hy)

/-- Removing the head `x` of the arc `A` (the algebra of `key_arcA`). -/
theorem K_coreA {m : ℕ} (S : Bool) (x : Fin (m + 2)) (A B : List (Fin (m + 2)))
    (O : List (List (Fin (m + 2)))) (hs : (⟨S, x :: A, B, O⟩ : St m).Valid) :
    (⟨S, A, B, O⟩ : St m).Valid ∧
      St.perm ⟨S, x :: A, B, O⟩ * swap 0 x = St.perm ⟨S, A, B, O⟩ := by
  obtain ⟨hn, hO2⟩ := hs
  simp only at hn hO2
  have hn' := hn
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn'
  obtain ⟨⟨h01, ⟨⟨h0x, h0A⟩, h0B⟩, h0O⟩, ⟨⟨⟨h1x, h1A⟩, h1B⟩, h1O⟩, ⟨⟨hxA, hAn⟩, hBn, hAB⟩,
    hOn, hABO⟩ := hn'
  have hxO : x ∉ O.flatten := fun hx => hABO x (Or.inl (Or.inl rfl)) x hx rfl
  have hR := swap_mul_prodO O 0 x h0O hxO
  refine ⟨?_, ?_⟩
  · refine ⟨?_, hO2⟩
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn ⊢
    grind
  simp only [St.perm]
  rw [mul_assoc, hR, ← mul_assoc]
  congr 1
  cases S
  · simp only [Bool.false_eq_true, if_false]
    have hc : (1 :: B).formPerm * swap 0 x = swap 0 x * (1 :: B).formPerm := by
      rw [Equiv.mul_swap_eq_swap_mul,
        List.formPerm_apply_of_notMem
          (show (0 : Fin (m + 2)) ∉ 1 :: B by simp only [List.mem_cons, not_or]; exact ⟨h01, h0B⟩),
        List.formPerm_apply_of_notMem (show x ∉ 1 :: B by
          simp only [List.mem_cons, not_or]
          exact ⟨fun e => h1x e.symm, fun hb => hAB x (Or.inl rfl) x hb rfl⟩)]
    rw [mul_assoc, hc, ← mul_assoc]
    congr 1
    have := formPerm_split 0 x [] A (by
      simp only [List.nil_append, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨h0x, h0A⟩, hxA, hAn⟩)
    simpa using this
  · simp only [if_true]
    have := formPerm_split 0 x [] (A ++ 1 :: B) (by
      simp only [List.nil_append, List.nodup_cons, List.nodup_append, List.mem_cons,
        List.mem_append, not_or]
      grind)
    simpa using this

/-- Rotating the cycle `(0 A 1 B)` to start at `1`. -/
theorem K_rot {α : Type*} [DecidableEq α] (a b : α) (A B : List α)
    (h : (a :: (A ++ b :: B)).Nodup) :
    (a :: (A ++ b :: B)).formPerm = (b :: (B ++ a :: A)).formPerm := by
  have h2 : (a :: A ++ b :: B).Nodup := by simpa using h
  simpa using formPerm_append_comm (a :: A) (b :: B) h2

/-- Removing the head `y` of the arc `B`. -/
theorem K_coreB {m : ℕ} (S : Bool) (y : Fin (m + 2)) (A B : List (Fin (m + 2)))
    (O : List (List (Fin (m + 2)))) (hs : (⟨S, A, y :: B, O⟩ : St m).Valid) :
    (⟨S, A, B, O⟩ : St m).Valid ∧
      St.perm ⟨S, A, y :: B, O⟩ * swap 1 y = St.perm ⟨S, A, B, O⟩ := by
  obtain ⟨hn, hO2⟩ := hs
  simp only at hn hO2
  have hn' := hn
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn'
  have h1O : (1 : Fin (m + 2)) ∉ O.flatten := by grind
  have hyO : y ∉ O.flatten := by grind
  have hR := swap_mul_prodO O 1 y h1O hyO
  refine ⟨?_, ?_⟩
  · refine ⟨?_, hO2⟩
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn ⊢
    grind
  simp only [St.perm]
  rw [mul_assoc, hR, ← mul_assoc]
  congr 1
  cases S
  · simp only [Bool.false_eq_true, if_false]
    rw [mul_assoc]
    congr 1
    have := formPerm_split 1 y [] B (by
      simp only [List.nil_append, List.nodup_cons, List.mem_cons, not_or]
      grind)
    simpa using this
  · simp only [if_true]
    have hL : (0 :: (A ++ 1 :: y :: B)).Nodup := by
      simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
      grind
    have hL2 : (0 :: (A ++ 1 :: B)).Nodup := by
      simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or]
      grind
    rw [K_rot 0 1 A (y :: B) hL, K_rot 0 1 A B hL2]
    have := formPerm_split 1 y [] (B ++ 0 :: A) (by
      simp only [List.nil_append, List.nodup_cons, List.nodup_append, List.mem_cons,
        List.mem_append, not_or]
      grind)
    simpa using this

/-- Inserting a fixed point `x` after `0` lengthens the arc `A`. -/
theorem key_arcA_inv {m : ℕ} (σ : Perm (Fin (m + 2))) (x : Fin (m + 2)) (hx : 2 ≤ x.val)
    (hσx : σ x = x) (S : Bool) (a b : ℕ) (μ : Multiset ℕ) (h : keyOf σ = (S, a, b, μ)) :
    keyOf (σ * swap 0 x) = (S, a + 1, b, μ) := by
  have hx0 : x ≠ 0 := fun e => by subst e; simp at hx
  have hx1 : x ≠ 1 := fun e => by subst e; simp at hx
  obtain ⟨s, hs, rfl⟩ := St.decompose σ
  rw [keyOf_perm s hs] at h
  obtain ⟨hxA, hxB, hxO⟩ := K_fixed s hs x hσx
  obtain ⟨S', A, B, O⟩ := s
  simp only [St.key, Prod.mk.injEq] at h
  obtain ⟨rfl, hA, hB, hO⟩ := h
  simp only at hxA hxB hxO
  have hs2 : (⟨S', x :: A, B, O⟩ : St m).Valid := by
    obtain ⟨hn, hO2⟩ := hs
    refine ⟨?_, hO2⟩
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn ⊢
    grind
  obtain ⟨-, hp⟩ := K_coreA S' x A B O hs2
  have e : St.perm ⟨S', A, B, O⟩ * swap 0 x = St.perm ⟨S', x :: A, B, O⟩ := by
    rw [← hp, mul_assoc, swap_mul_self, mul_one]
  rw [e, keyOf_perm _ hs2]
  simp only [St.key, List.length_cons]
  rw [hA, hB, hO]

/-- Removing the successor `σ 1` of `1` shortens the arc `B`. -/
theorem key_arcB {m : ℕ} (σ : Perm (Fin (m + 2))) (S : Bool) (a b : ℕ) (μ : Multiset ℕ)
    (h : keyOf σ = (S, a, b + 1, μ)) :
    2 ≤ (σ 1).val ∧ keyOf (σ * swap 1 (σ 1)) = (S, a, b, μ) := by
  obtain ⟨s, hs, rfl⟩ := St.decompose σ
  rw [keyOf_perm s hs] at h
  obtain ⟨S', A, B, O⟩ := s
  simp only [St.key, Prod.mk.injEq] at h
  obtain ⟨rfl, hA, hB, hO⟩ := h
  obtain ⟨y, B', rfl⟩ : ∃ y B', B = y :: B' := by
    cases B with
    | nil => simp at hB
    | cons y B' => exact ⟨y, B', rfl⟩
  have hσ1 : St.perm ⟨S', A, y :: B', O⟩ 1 = y := by
    have := (St.iter1 _ hs).1 0 (by simp)
    simpa using this
  obtain ⟨hs', hp⟩ := K_coreB S' y A B' O hs
  refine ⟨?_, ?_⟩
  · rw [hσ1]
    exact valid_ge2 _ hs y (by simp)
  rw [hσ1, hp, keyOf_perm _ hs']
  simp only [St.key, List.length_cons] at hB ⊢
  simp only [Prod.mk.injEq, true_and]
  exact ⟨hA, by omega, hO⟩

/-- Inserting a fixed point `x` after `1` lengthens the arc `B`. -/
theorem key_arcB_inv {m : ℕ} (σ : Perm (Fin (m + 2))) (x : Fin (m + 2)) (hx : 2 ≤ x.val)
    (hσx : σ x = x) (S : Bool) (a b : ℕ) (μ : Multiset ℕ) (h : keyOf σ = (S, a, b, μ)) :
    keyOf (σ * swap 1 x) = (S, a, b + 1, μ) := by
  have hx0 : x ≠ 0 := fun e => by subst e; simp at hx
  have hx1 : x ≠ 1 := fun e => by subst e; simp at hx
  obtain ⟨s, hs, rfl⟩ := St.decompose σ
  rw [keyOf_perm s hs] at h
  obtain ⟨hxA, hxB, hxO⟩ := K_fixed s hs x hσx
  obtain ⟨S', A, B, O⟩ := s
  simp only [St.key, Prod.mk.injEq] at h
  obtain ⟨rfl, hA, hB, hO⟩ := h
  simp only at hxA hxB hxO
  have hs2 : (⟨S', A, x :: B, O⟩ : St m).Valid := by
    obtain ⟨hn, hO2⟩ := hs
    refine ⟨?_, hO2⟩
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn ⊢
    grind
  obtain ⟨-, hp⟩ := K_coreB S' x A B O hs2
  have e : St.perm ⟨S', A, B, O⟩ * swap 1 x = St.perm ⟨S', A, x :: B, O⟩ := by
    rw [← hp, mul_assoc, swap_mul_self, mul_one]
  rw [e, keyOf_perm _ hs2]
  simp only [St.key, List.length_cons]
  rw [hA, hB, hO]

/-- With empty arcs, multiplying by `swap 0 1` joins the fixed points `0` and `1`. -/
theorem key_join {m : ℕ} (σ : Perm (Fin (m + 2))) (μ : Multiset ℕ)
    (h : keyOf σ = (false, 0, 0, μ)) : keyOf (σ * swap 0 1) = (true, 0, 0, μ) := by
  obtain ⟨s, hs, rfl⟩ := St.decompose σ
  rw [keyOf_perm s hs] at h
  obtain ⟨S', A, B, O⟩ := s
  simp only [St.key, Prod.mk.injEq, List.length_eq_zero_iff] at h
  obtain ⟨rfl, rfl, rfl, hO⟩ := h
  have hs' : (⟨true, [], [], O⟩ : St m).Valid := hs
  have hn := hs.1
  simp only [List.nodup_cons, List.mem_cons, List.nil_append, not_or] at hn
  have e : St.perm ⟨false, [], [], O⟩ * swap 0 1 = St.perm ⟨true, [], [], O⟩ := by
    simp only [St.perm, Bool.false_eq_true, if_false, if_true, List.formPerm_singleton, mul_one,
      one_mul, List.nil_append, List.formPerm_pair]
    exact swap_mul_prodO O 0 1 hn.1.2 hn.2.1
  rw [e, keyOf_perm _ hs']
  simp [St.key, hO]

/-- With empty arcs, multiplying by `swap 0 1` splits the cycle `(0 1)`. -/
theorem key_join_inv {m : ℕ} (σ : Perm (Fin (m + 2))) (μ : Multiset ℕ)
    (h : keyOf σ = (true, 0, 0, μ)) : keyOf (σ * swap 0 1) = (false, 0, 0, μ) := by
  obtain ⟨s, hs, rfl⟩ := St.decompose σ
  rw [keyOf_perm s hs] at h
  obtain ⟨S', A, B, O⟩ := s
  simp only [St.key, Prod.mk.injEq, List.length_eq_zero_iff] at h
  obtain ⟨rfl, rfl, rfl, hO⟩ := h
  have hs' : (⟨false, [], [], O⟩ : St m).Valid := hs
  have hn := hs.1
  simp only [List.nodup_cons, List.mem_cons, List.nil_append, not_or] at hn
  have e : St.perm ⟨true, [], [], O⟩ * swap 0 1 = St.perm ⟨false, [], [], O⟩ := by
    simp only [St.perm, Bool.false_eq_true, if_false, if_true, List.formPerm_singleton, mul_one,
      one_mul, List.nil_append, List.formPerm_pair]
    rw [mul_assoc, swap_mul_prodO O 0 1 hn.1.2 hn.2.1, ← mul_assoc, swap_mul_self, one_mul]
  rw [e, keyOf_perm _ hs']
  simp [St.key, hO]

/-- The keys with empty arcs and `0`, `1` in different cycles: `0` and `1` are fixed. -/
theorem key_base {m : ℕ} (σ : Perm (Fin (m + 2))) (μ : Multiset ℕ) :
    keyOf σ = (false, 0, 0, μ) ↔ σ 0 = 0 ∧ σ 1 = 1 ∧ σ.cycleType = μ := by
  obtain ⟨s, hs, rfl⟩ := St.decompose σ
  rw [keyOf_perm s hs]
  have i0 := St.iter0 s hs
  have i1 := St.iter1 s hs
  have ct := U_cT_perm s hs
  have nA := U_arcA_ne s hs
  have nB := U_arcB_ne s hs
  obtain ⟨S, A, B, O⟩ := s
  simp only [St.key, Prod.mk.injEq] at i0 i1 ct nA nB ⊢
  constructor
  · rintro ⟨rfl, hA, hB, hO⟩
    rw [List.length_eq_zero_iff] at hA hB
    subst hA hB
    simp only [zero_add, pow_one, Bool.false_eq_true, if_false, List.length_nil] at i0 i1 ct
    refine ⟨i0.2, i1.2, ?_⟩
    rw [ct, hO]
    simp
  · rintro ⟨h0, h1, hc⟩
    have hA : A = [] := by
      by_contra hA
      have e := i0.1 0 (List.length_pos_of_ne_nil hA)
      rw [zero_add, pow_one, h0] at e
      exact (nA 0 (List.length_pos_of_ne_nil hA)).1 e.symm
    have hB : B = [] := by
      by_contra hB
      have e := i1.1 0 (List.length_pos_of_ne_nil hB)
      rw [zero_add, pow_one, h1] at e
      exact (nB 0 (List.length_pos_of_ne_nil hB)).2 e.symm
    subst hA hB
    have e := i0.2
    simp only [List.length_nil, zero_add, pow_one, h0] at e
    have hS : S = false := by
      cases S
      · rfl
      · simp only [if_true] at e
        exact absurd e U_zero_ne_one
    subst hS
    simp only [Bool.false_eq_true, if_false, List.length_nil, true_and] at ct ⊢
    rw [← hc, ct]
    simp

/-! Counting the permutations of each key (proved). -/

open Classical in
/-- The number of permutations that fix every point of `W` and have the key `k`. -/
noncomputable def cntW {m : ℕ} (W : Finset (Fin (m + 2))) (k : Bool × ℕ × ℕ × Multiset ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Perm (Fin (m + 2)) => (∀ w ∈ W, σ w = w) ∧ keyOf σ = k)).card

/-- The right side of `Equiv.Perm.card_of_cycleType` for a type with `M` elements. -/
def CTM (M : ℕ) (μ : Multiset ℕ) : ℕ :=
  if μ.sum ≤ M ∧ ∀ a ∈ μ, 2 ≤ a then
    M.factorial / ((M - μ.sum).factorial * μ.prod * ∏ n ∈ μ.toFinset, (μ.count n).factorial)
  else 0

/-- The points outside `{0, 1} ∪ W`. -/
theorem card_free {m : ℕ} (W : Finset (Fin (m + 2))) (hW : ∀ w ∈ W, 2 ≤ w.val) :
    (Finset.univ.filter (fun x : Fin (m + 2) => 2 ≤ x.val ∧ x ∉ W)).card = m - W.card := by
  have h1 : (Finset.univ.filter (fun x : Fin (m + 2) => 2 ≤ x.val)).card = m := by
    have e : Finset.univ.filter (fun x : Fin (m + 2) => 2 ≤ x.val) =
        Finset.univ \ {0, 1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · intro h
        refine ⟨fun e => ?_, fun e => ?_⟩ <;> (subst e; simp at h)
      · rintro ⟨h0, h1⟩
        have a0 : x.val ≠ 0 := fun h => h0 (Fin.ext (by simpa using h))
        have a1 : x.val ≠ 1 := fun h => h1 (Fin.ext (by simpa using h))
        omega
    have h01 : (0 : Fin (m + 2)) ≠ 1 := by
      intro e; have := congrArg Fin.val e; simp at this
    rw [e, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair h01]
    omega
  have h2 : Finset.univ.filter (fun x : Fin (m + 2) => 2 ≤ x.val ∧ x ∉ W) =
      Finset.univ.filter (fun x : Fin (m + 2) => 2 ≤ x.val) \ W := by
    ext x; simp
  rw [h2, Finset.card_sdiff_of_subset (fun w hw => by simpa using hW w hw), h1]

/-- Sorting by the successor `x = σ 0` of `0`. -/
theorem cnt_arcA {m : ℕ} (W : Finset (Fin (m + 2))) (hW : ∀ w ∈ W, 2 ≤ w.val) (S : Bool)
    (a b : ℕ) (μ : Multiset ℕ) :
    cntW W (S, a + 1, b, μ) = ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 2) => 2 ≤ x.val ∧ x ∉ W),
      cntW (insert x W) (S, a, b, μ) := by
  have hne0 : ∀ w : Fin (m + 2), 2 ≤ w.val → w ≠ 0 := by
    intro w hw e; subst e; simp at hw
  unfold cntW
  rw [Finset.card_eq_sum_card_fiberwise (f := fun σ : Perm (Fin (m + 2)) => σ 0)
    (t := Finset.univ.filter (fun x : Fin (m + 2) => 2 ≤ x.val ∧ x ∉ W))]
  · apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    apply Finset.card_bij' (fun σ _ => σ * swap 0 x) (fun σ _ => σ * swap 0 x)
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      obtain ⟨⟨hW', hk⟩, h0⟩ := hσ
      refine ⟨?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw
        · simp [Perm.mul_apply, swap_apply_right, h0]
        · have hwx : w ≠ x := fun e => hx.2 (e ▸ hw)
          rw [Perm.mul_apply, swap_apply_of_ne_of_ne (hne0 w (hW w hw)) hwx, hW' w hw]
      · have := (key_arcA σ S a b μ hk).2
        rwa [h0] at this
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      obtain ⟨hW', hk⟩ := hσ
      have hσx : σ x = x := hW' x (Finset.mem_insert_self _ _)
      refine ⟨⟨?_, key_arcA_inv σ x hx.1 hσx S a b μ hk⟩, ?_⟩
      · intro w hw
        have hwx : w ≠ x := fun e => hx.2 (e ▸ hw)
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne (hne0 w (hW w hw)) hwx,
          hW' w (Finset.mem_insert_of_mem hw)]
      · rw [Perm.mul_apply, swap_apply_left, hσx]
    · intro σ _
      simp [mul_assoc]
    · intro σ _
      simp [mul_assoc]
  · intro σ hσ
    obtain ⟨-, hW', hk⟩ := Finset.mem_filter.1 hσ
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨h2, -⟩ := key_arcA σ S a b μ hk
    refine ⟨h2, fun hw => ?_⟩
    have h := hW' _ hw
    have : σ 0 = 0 := σ.injective h
    rw [this] at h2
    simp at h2

/-- Sorting by the successor `x = σ 1` of `1`. -/
theorem cnt_arcB {m : ℕ} (W : Finset (Fin (m + 2))) (hW : ∀ w ∈ W, 2 ≤ w.val) (S : Bool)
    (a b : ℕ) (μ : Multiset ℕ) :
    cntW W (S, a, b + 1, μ) = ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 2) => 2 ≤ x.val ∧ x ∉ W),
      cntW (insert x W) (S, a, b, μ) := by
  have hne1 : ∀ w : Fin (m + 2), 2 ≤ w.val → w ≠ 1 := by
    intro w hw e; subst e; simp at hw
  unfold cntW
  rw [Finset.card_eq_sum_card_fiberwise (f := fun σ : Perm (Fin (m + 2)) => σ 1)
    (t := Finset.univ.filter (fun x : Fin (m + 2) => 2 ≤ x.val ∧ x ∉ W))]
  · apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    apply Finset.card_bij' (fun σ _ => σ * swap 1 x) (fun σ _ => σ * swap 1 x)
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      obtain ⟨⟨hW', hk⟩, h0⟩ := hσ
      refine ⟨?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw
        · simp [Perm.mul_apply, swap_apply_right, h0]
        · have hwx : w ≠ x := fun e => hx.2 (e ▸ hw)
          rw [Perm.mul_apply, swap_apply_of_ne_of_ne (hne1 w (hW w hw)) hwx, hW' w hw]
      · have := (key_arcB σ S a b μ hk).2
        rwa [h0] at this
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      obtain ⟨hW', hk⟩ := hσ
      have hσx : σ x = x := hW' x (Finset.mem_insert_self _ _)
      refine ⟨⟨?_, key_arcB_inv σ x hx.1 hσx S a b μ hk⟩, ?_⟩
      · intro w hw
        have hwx : w ≠ x := fun e => hx.2 (e ▸ hw)
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne (hne1 w (hW w hw)) hwx,
          hW' w (Finset.mem_insert_of_mem hw)]
      · rw [Perm.mul_apply, swap_apply_left, hσx]
    · intro σ _
      simp [mul_assoc]
    · intro σ _
      simp [mul_assoc]
  · intro σ hσ
    obtain ⟨-, hW', hk⟩ := Finset.mem_filter.1 hσ
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨h2, -⟩ := key_arcB σ S a b μ hk
    refine ⟨h2, fun hw => ?_⟩
    have h := hW' _ hw
    have : σ 1 = 1 := σ.injective h
    rw [this] at h2
    simp at h2

/-- Joining `0` and `1`. -/
theorem cnt_join {m : ℕ} (W : Finset (Fin (m + 2))) (hW : ∀ w ∈ W, 2 ≤ w.val)
    (μ : Multiset ℕ) : cntW W (true, 0, 0, μ) = cntW W (false, 0, 0, μ) := by
  have hne : ∀ w ∈ W, w ≠ 0 ∧ w ≠ 1 := by
    intro w hw
    have := hW w hw
    exact ⟨fun e => by subst e; simp at this, fun e => by subst e; simp at this⟩
  unfold cntW
  apply Finset.card_bij' (fun σ _ => σ * swap 0 1) (fun σ _ => σ * swap 0 1)
  case hi =>
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    obtain ⟨hW', hk⟩ := hσ
    refine ⟨?_, key_join_inv σ μ hk⟩
    intro w hw
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (hne w hw).1 (hne w hw).2, hW' w hw]
  case hj =>
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    obtain ⟨hW', hk⟩ := hσ
    refine ⟨?_, key_join σ μ hk⟩
    intro w hw
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (hne w hw).1 (hne w hw).2, hW' w hw]
  case left_inv =>
    intro σ _
    simp [mul_assoc]
  case right_inv =>
    intro σ _
    simp [mul_assoc]

/-- The base case: permutations of the points outside `{0, 1} ∪ W`. -/
theorem cnt_base {m : ℕ} (W : Finset (Fin (m + 2))) (_hW : ∀ w ∈ W, 2 ≤ w.val)
    (μ : Multiset ℕ) :
    cntW W (false, 0, 0, μ) = (Finset.univ.filter
      (fun τ : Perm {x : Fin (m + 2) // 2 ≤ x.val ∧ x ∉ W} => τ.cycleType = μ)).card := by
  unfold cntW
  symm
  apply Finset.card_bij (fun τ _ => Perm.ofSubtype τ)
  · intro τ hτ
    have hct := (Finset.mem_filter.1 hτ).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro w hw
      exact Perm.ofSubtype_apply_of_not_mem τ (fun h => h.2 hw)
    · rw [key_base]
      refine ⟨Perm.ofSubtype_apply_of_not_mem τ (by simp),
        Perm.ofSubtype_apply_of_not_mem τ (by simp), ?_⟩
      rw [Perm.cycleType_ofSubtype, hct]
  · intro τ1 _ τ2 _ h
    exact Perm.ofSubtype_injective h
  · intro σ hσ
    obtain ⟨-, hW', hk⟩ := Finset.mem_filter.1 hσ
    obtain ⟨h0, h1, hct⟩ := (key_base σ μ).1 hk
    have hfix : ∀ x : Fin (m + 2), ¬ (2 ≤ x.val ∧ x ∉ W) → σ x = x := by
      intro x hx
      by_cases hxW : x ∈ W
      · exact hW' x hxW
      · have : x.val < 2 := by
          by_contra hc
          exact hx ⟨by omega, hxW⟩
        rcases (show x.val = 0 ∨ x.val = 1 by omega) with e | e
        · have : x = 0 := Fin.ext (by simpa using e)
          rw [this]; exact h0
        · have : x = 1 := Fin.ext (by simpa using e)
          rw [this]; exact h1
    have h1' : ∀ x, (2 ≤ (σ x).val ∧ σ x ∉ W) ↔ (2 ≤ x.val ∧ x ∉ W) := by
      intro x
      constructor
      · intro hx
        by_contra hc
        have := hfix x hc
        rw [this] at hx
        exact hc hx
      · intro hx
        by_contra hc
        have := hfix (σ x) hc
        exact hc (by rw [σ.injective this]; exact hx)
    refine ⟨σ.subtypePerm h1', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have e : Perm.ofSubtype (σ.subtypePerm h1') = σ :=
        Perm.ofSubtype_subtypePerm h1' (fun x hx => by_contra fun hc => hx (hfix x hc))
      rw [← Perm.cycleType_ofSubtype, e, hct]
    · exact Perm.ofSubtype_subtypePerm h1' (fun x hx => by_contra fun hc => hx (hfix x hc))

/-- The number of permutations with a given key. -/
theorem cnt_formula {m : ℕ} (W : Finset (Fin (m + 2))) (hW : ∀ w ∈ W, 2 ≤ w.val) (S : Bool)
    (a b : ℕ) (μ : Multiset ℕ) :
    cntW W (S, a, b, μ) = (m - W.card).descFactorial (a + b) * CTM (m - W.card - (a + b)) μ := by
  induction a generalizing W with
  | succ a ih =>
    rw [cnt_arcA W hW]
    have hc : ∀ x ∈ Finset.univ.filter (fun x : Fin (m + 2) => 2 ≤ x.val ∧ x ∉ W),
        cntW (insert x W) (S, a, b, μ) =
          (m - W.card - 1).descFactorial (a + b) * CTM (m - W.card - (a + 1 + b)) μ := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hW' : ∀ w ∈ insert x W, 2 ≤ w.val := by
        intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact hx.1
        · exact hW w hw
      rw [ih _ hW', Finset.card_insert_of_notMem hx.2]
      congr 2
      omega
    rw [Finset.sum_congr rfl hc, Finset.sum_const, card_free W hW, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [show a + 1 + b = (a + b) + 1 by omega]
    rcases Nat.eq_zero_or_pos (m - W.card) with h0 | h0
    · rw [h0]; simp
    · obtain ⟨k, hk⟩ : ∃ k, m - W.card = k + 1 := ⟨m - W.card - 1, by omega⟩
      rw [hk, Nat.succ_descFactorial_succ]
      simp
  | zero =>
    induction b generalizing W with
    | succ b ih =>
      rw [cnt_arcB W hW]
      have hc : ∀ x ∈ Finset.univ.filter (fun x : Fin (m + 2) => 2 ≤ x.val ∧ x ∉ W),
          cntW (insert x W) (S, 0, b, μ) =
            (m - W.card - 1).descFactorial b * CTM (m - W.card - (b + 1)) μ := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hW' : ∀ w ∈ insert x W, 2 ≤ w.val := by
          intro w hw
          rcases Finset.mem_insert.1 hw with rfl | hw
          · exact hx.1
          · exact hW w hw
        rw [ih _ hW', Finset.card_insert_of_notMem hx.2]
        congr 2
        · omega
        · omega
      rw [Finset.sum_congr rfl hc, Finset.sum_const, card_free W hW, smul_eq_mul, ← mul_assoc]
      simp only [zero_add]
      congr 1
      rcases Nat.eq_zero_or_pos (m - W.card) with h0 | h0
      · rw [h0]; simp
      · obtain ⟨k, hk⟩ : ∃ k, m - W.card = k + 1 := ⟨m - W.card - 1, by omega⟩
        rw [hk, Nat.succ_descFactorial_succ]
        simp
    | zero =>
      have hbase : cntW W (false, 0, 0, μ) = CTM (m - W.card) μ := by
        rw [cnt_base W hW, Equiv.Perm.card_of_cycleType, CTM]
        have hc : Fintype.card {x : Fin (m + 2) // 2 ≤ x.val ∧ x ∉ W} = m - W.card := by
          rw [Fintype.card_subtype, card_free W hW]
        simp only [hc]
      cases S
      · simpa using hbase
      · rw [cnt_join W hW]; simpa using hbase

/-! The layer sizes (Group L). -/

/-- The class of a key (jobs in the order of `Multiset.toList`). -/
noncomputable def keyCls (k : Bool × ℕ × ℕ × Multiset ℕ) : Cls :=
  ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.toList.map (· + 1)⟩

/-- The keys of the even permutations at distance `d` (`growth_eq_key`). -/
def KP (d : ℕ) (k : Bool × ℕ × ℕ × Multiset ℕ) : Prop :=
  Even (keyCls k).I ∧ (keyCls k).F = d

/-- All keys of permutations of `m + 2` points (`keyOf_mem`), each once (`keyList_nodup`):
partition `l` of the other cycle lengths, `r = a + b`, `a`, and the flag `S`. -/
def keyList (m : ℕ) : List (Bool × ℕ × ℕ × Multiset ℕ) :=
  (parts m m).flatMap (fun l : List ℕ => (List.range (m - l.sum + 1)).flatMap (fun r =>
    (List.range (r + 1)).flatMap (fun a =>
      [(false, a, r - a, (l : Multiset ℕ)), (true, a, r - a, (l : Multiset ℕ))])))

/-- The permutations of `M` points with cycle type `l` (parts at least `2`). -/
def CT (M : ℕ) (l : List ℕ) : ℕ :=
  if l.sum ≤ M then M.factorial / ((M - l.sum).factorial * l.prod * zf l) else 0

/-- The permutations of `m + 2` points with arcs of total length `r` and other cycle lengths `l`
(for each split `r = a + b` and each flag). -/
def cntR (m r : ℕ) (l : List ℕ) : ℕ := m.descFactorial r * CT (m - r) l

/-- The computable test of `KP`. -/
def KPc (d : ℕ) (c : Cls) : Bool := c.I % 2 == 0 && c.Fc == d

/-- The layer size as a computable sum. Only `r` with `r + sum l + length l ∈ {d - 1, d}` can
contribute (`Cls.Fc_bounds`). -/
def layerC (m d : ℕ) : ℕ :=
  ((parts m m).map (fun l =>
    ((List.range (m - l.sum + 1)).map (fun r =>
      if r + l.sum + l.length ≤ d ∧ d ≤ r + l.sum + l.length + 1 then
        cntR m r l * ((List.range (r + 1)).map (fun a =>
          (if KPc d ⟨false, a, r - a, l.map (· + 1)⟩ then 1 else 0) +
          (if KPc d ⟨true, a, r - a, l.map (· + 1)⟩ then 1 else 0))).sum
      else 0)).sum)).sum


/-- The class of the key of cycle data has the same `F` and `I` as the class of the data. -/
theorem L_keyCls {m : ℕ} (s : St m) :
    (keyCls s.key).F = s.cls.F ∧ (keyCls s.key).I = s.cls.I := by
  have hp : (((s.O.map List.length : List ℕ) : Multiset ℕ).toList.map (· + 1)).Perm
      (s.O.map (fun c => c.length + 1)) := by
    have h1 : (((s.O.map List.length : List ℕ) : Multiset ℕ).toList).Perm
        (s.O.map List.length) := Multiset.coe_eq_coe.1 (by simp)
    have h2 := h1.map (· + 1)
    rwa [List.map_map] at h2
  refine ⟨Cls.F_perm s.S s.A.length s.B.length _ _ hp, ?_⟩
  simp only [keyCls, St.key, St.cls, Cls.I]
  rw [hp.sum_eq]
  rfl

/-- The key test of `σ` is the layer test of `σ⁻¹`. -/
theorem L_KP_iff {m : ℕ} (d : ℕ) (τ : Perm (Fin (m + 2))) :
    KP d (keyOf τ) ↔ (sign τ = 1 ∧ dist (m + 2) τ⁻¹ = d) := by
  obtain ⟨s, hs, rfl⟩ := St.decompose τ
  rw [keyOf_perm s hs]
  obtain ⟨hF, hI⟩ := L_keyCls s
  simp only [KP, hF, hI]
  constructor
  · rintro ⟨he, hd⟩
    have hsg : sign s.perm = 1 := by
      rw [St.sign_perm s hs]
      exact he.neg_one_pow
    exact ⟨hsg, by rw [dist_eq_F s hs hsg, hd]⟩
  · rintro ⟨hsg, hd⟩
    exact ⟨even_I s hs hsg, by rw [← dist_eq_F s hs hsg, hd]⟩

open Classical in
/-- The layer at distance `d` counted by keys (inverting `σ` turns `dist_eq_F` around). -/
theorem growth_eq_key (m d : ℕ) :
    growth (m + 2) d =
      (Finset.univ.filter (fun σ : Perm (Fin (m + 2)) => KP d (keyOf σ))).card := by
  unfold growth
  apply Finset.card_bij' (fun σ _ => σ⁻¹) (fun σ _ => σ⁻¹)
  case hi =>
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [L_KP_iff, map_inv, hσ.1, inv_inv]
    exact ⟨by simp, hσ.2⟩
  case hj =>
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [L_KP_iff] at hσ
    rw [map_inv, hσ.1]
    exact ⟨by simp, hσ.2⟩
  case left_inv =>
    intro σ _
    simp
  case right_inv =>
    intro σ _
    simp

/-- Every key is listed. -/
theorem keyOf_mem {m : ℕ} (σ : Perm (Fin (m + 2))) : keyOf σ ∈ keyList m := by
  obtain ⟨s, hs, rfl⟩ := St.decompose σ
  rw [keyOf_perm s hs]
  have h := hs.1.length_le_card
  simp only [Fintype.card_fin, List.length_cons, List.length_append, List.length_flatten] at h
  have hsum : (s.O.map List.length).sum ≤ m := by omega
  obtain ⟨l, hl, hle⟩ := parts_complete m m ((s.O.map List.length : List ℕ) : Multiset ℕ)
    (by
      intro x hx
      rw [Multiset.mem_coe, List.mem_map] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      refine ⟨hs.2 c hc, le_trans ?_ hsum⟩
      exact List.le_sum_of_mem (List.mem_map_of_mem hc))
    (by rw [Multiset.sum_coe]; exact hsum)
  have hls : l.sum = (s.O.map List.length).sum := by
    rw [← Multiset.sum_coe, hle, Multiset.sum_coe]
  simp only [keyList, List.mem_flatMap, List.mem_range]
  refine ⟨l, hl, s.A.length + s.B.length, by omega, s.A.length, by omega, ?_⟩
  simp only [St.key, hle, show s.A.length + s.B.length - s.A.length = s.B.length by omega]
  cases s.S <;> simp

/-- Each key is listed once. -/
theorem keyList_nodup (m : ℕ) : (keyList m).Nodup := by
  unfold keyList
  rw [List.nodup_flatMap]
  refine ⟨fun l _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun r _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun a _ => by simp, ?_⟩
      refine List.Pairwise.imp (fun {a1 a2} hne => ?_) (List.nodup_range (n := r + 1))
      intro x hx1 hx2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> simp_all
    · refine List.Pairwise.imp (fun {r1 r2} hne => ?_) (List.nodup_range (n := m - l.sum + 1))
      intro x hx1 hx2
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hx1 hx2
      obtain ⟨a1, ha1, hx1⟩ := hx1
      obtain ⟨a2, ha2, hx2⟩ := hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
        (simp only [Prod.mk.injEq] at h; omega)
  · have hP : ((parts m m).map Multiset.ofList).Nodup := by
      have := parts_nodup m m
      rw [List.map_eq_flatMap]
      simpa using this
    refine List.Pairwise.imp (fun {l1 l2} hne => ?_) (List.pairwise_map.1 hP)
    intro x hx1 hx2
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hx1 hx2
    obtain ⟨r1, hr1, a1, ha1, hx1⟩ := hx1
    obtain ⟨r2, hr2, a2, ha2, hx2⟩ := hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
      (simp only [Prod.mk.injEq] at h; exact hne h.2.2.2)


open Classical in
/-- The layer at distance `d` as a sum over keys. -/
theorem growth_eq_sum (m d : ℕ) :
    growth (m + 2) d = ((keyList m).map (fun k => if KP d k then cntW (∅ : Finset (Fin (m + 2))) k else 0)).sum := by
  rw [growth_eq_key, Finset.card_eq_sum_card_fiberwise (f := keyOf) (t := (keyList m).toFinset)
    (fun σ _ => List.mem_toFinset.2 (keyOf_mem σ)), ← List.sum_toFinset _ (keyList_nodup m)]
  apply Finset.sum_congr rfl
  intro k _
  unfold cntW
  split_ifs with hk
  · congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro h; exact ⟨h ▸ hk, h⟩
  · rw [Finset.card_eq_zero]
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    intro h1 h2
    exact hk (h2 ▸ h1)

/-- Sums over `flatMap`. -/
theorem sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map (fun x => ((f x).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- The key test on listed keys. -/
theorem KP_iff (d : ℕ) (S : Bool) (a b : ℕ) (l : List ℕ) :
    KP d (S, a, b, (l : Multiset ℕ)) ↔ KPc d ⟨S, a, b, l.map (· + 1)⟩ = true := by
  have hp : ((l : Multiset ℕ).toList.map (· + 1)).Perm (l.map (· + 1)) :=
    (Multiset.coe_eq_coe.1 (by simp)).map _
  have hF : (keyCls (S, a, b, (l : Multiset ℕ))).F = (⟨S, a, b, l.map (· + 1)⟩ : Cls).F :=
    Cls.F_perm S a b _ _ hp
  have hI : (keyCls (S, a, b, (l : Multiset ℕ))).I = (⟨S, a, b, l.map (· + 1)⟩ : Cls).I := by
    simp only [keyCls, Cls.I]
    rw [hp.sum_eq]
    rfl
  simp only [KP, KPc, hF, hI, Cls.Fc_eq, Bool.and_eq_true, beq_iff_eq, Nat.even_iff]

/-- The count of a listed key. -/
theorem cnt_listed {m : ℕ} (S : Bool) (r a : ℕ) (l : List ℕ) (hl : l ∈ parts m m) (ha : a ≤ r) :
    cntW (∅ : Finset (Fin (m + 2))) (S, a, r - a, (l : Multiset ℕ)) = cntR m r l := by
  rw [cnt_formula ∅ (by simp)]
  obtain ⟨h2, -⟩ := parts_mem m m l hl
  simp only [Finset.card_empty, Nat.sub_zero, cntR, CT, CTM, Multiset.sum_coe, Multiset.prod_coe,
    ← zf_eq]
  rw [show a + (r - a) = r by omega]
  congr 1
  have h3 : ∀ x ∈ (l : Multiset ℕ), 2 ≤ x := fun x hx => (h2 x (Multiset.mem_coe.1 hx)).1
  by_cases hs : l.sum ≤ m - r
  · rw [if_pos ⟨hs, h3⟩, if_pos hs]
  · rw [if_neg (fun h => hs h.1), if_neg hs]

open Classical in
/-- The sum over keys is the computable sum. -/
theorem sum_eq_layerC (m d : ℕ) :
    ((keyList m).map (fun k => if KP d k then cntW (∅ : Finset (Fin (m + 2))) k else 0)).sum =
      layerC m d := by
  unfold keyList layerC
  rw [sum_map_flatMap (parts m m)]
  congr 1
  apply List.map_congr_left
  intro l hl
  rw [sum_map_flatMap (List.range (m - l.sum + 1))]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [sum_map_flatMap (List.range (r + 1))]
  have hc : ∀ a ∈ List.range (r + 1),
      (([(false, a, r - a, (l : Multiset ℕ)), (true, a, r - a, (l : Multiset ℕ))].map
        (fun k => if KP d k then cntW (∅ : Finset (Fin (m + 2))) k else 0))).sum =
      cntR m r l * ((if KPc d ⟨false, a, r - a, l.map (· + 1)⟩ then 1 else 0) +
          (if KPc d ⟨true, a, r - a, l.map (· + 1)⟩ then 1 else 0)) := by
    intro a ha
    have ha' : a ≤ r := Nat.lt_succ_iff.1 (List.mem_range.1 ha)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, KP_iff,
      cnt_listed _ r a l hl ha']
    split_ifs <;> simp [mul_two]
  rw [List.map_congr_left hc]
  split_ifs with hw
  · rw [← List.sum_map_mul_left]
  · have h0 : ∀ a ∈ List.range (r + 1), cntR m r l *
        ((if KPc d ⟨false, a, r - a, l.map (· + 1)⟩ then 1 else 0) +
          (if KPc d ⟨true, a, r - a, l.map (· + 1)⟩ then 1 else 0)) = 0 := by
      intro a ha
      have ha' : a ≤ r := Nat.lt_succ_iff.1 (List.mem_range.1 ha)
      have hs : (l.map (· + 1)).sum = l.sum + l.length := by
        clear hl hr ha ha' hw hc; induction l with
        | nil => simp
        | cons x l ih => simp [ih]; omega
      have key : ∀ S : Bool, KPc d ⟨S, a, r - a, l.map (· + 1)⟩ = false := by
        intro S
        have hb := Cls.Fc_bounds ⟨S, a, r - a, l.map (· + 1)⟩
        simp only [hs] at hb
        simp only [KPc, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        right
        omega
      simp [key]
    rw [List.map_congr_left h0]
    simp

/-! The refutation (kernel computation). -/

/-- The layer formula. -/
theorem growth_eq (m d : ℕ) : growth (m + 2) d = layerC m d :=
  (growth_eq_sum m d).trans (sum_eq_layerC m d)

theorem layerC_28 : layerC 27 28 = 1178261929523287556251595867655 := by decide +kernel

theorem layerC_29 : layerC 27 29 = 1179481813650500948509671836100 := by decide +kernel

/-- The layer of `A_29` at distance `28`. -/
theorem growth_29_28 : growth 29 28 = 1178261929523287556251595867655 :=
  (growth_eq 27 28).trans layerC_28

/-- The layer of `A_29` at distance `29`. -/
theorem growth_29_29 : growth 29 29 = 1179481813650500948509671836100 :=
  (growth_eq 27 29).trans layerC_29

/-- At `n = 29` the layer at distance `29` is larger than the layer at distance `n - 1 = 28`. -/
theorem growth_lt : growth 29 28 < growth 29 29 := by
  rw [growth_29_28, growth_29_29]
  decide

/-- The Mode column `n-1` of row (01i) fails at `n = 29`: distance `n - 1 = 28` is not a most
frequent distance. -/
theorem mode_refuted : ¬ ∀ d, growth 29 d ≤ growth 29 (29 - 1) :=
  fun h => absurd (h 29) (not_le.2 growth_lt)

end CayleyPy01iMode
