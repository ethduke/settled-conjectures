import Mathlib

/-!
Directed 3-cycles (0 1 i) on the alternating group: arXiv 2509.19162 (CayleyPy Growth), Table 4,
row (01i), a conjecture of the CayleyPy project.

Statement (`conjecture`, `conjecture_formula`). For `n ≥ 3`, the Cayley digraph of the alternating
group `A_n` with the generators `(0 1 i)`, `i = 2, ..., n-1`, without inverses, has diameter
`(3n-5)/2 + (i^n + (-i)^n)/4` (`i` the imaginary unit), that is `(3n-4)/2` for `n = 0 mod 4`,
`(3n-6)/2` for `n = 2 mod 4` and `(3n-5)/2` for odd `n`.

Proof. The file proves an exact distance formula for every even permutation (`dist_eq_F`). The class
data of a permutation (`Cls`) records whether `0` and `1` lie in one cycle, the lengths of the two
arcs of the cycles of `0` and `1`, and one job `l + 1` for each other cycle of length `l ≥ 2`. The
base count `I` is the sum of the arcs and the jobs, plus `1` when `0` and `1` share a cycle. The
metric `F` (`Cls.F`) is `I`, plus `1` when `0` and `1` are in different cycles and the jobs cannot
be split into two groups that balance the arcs, minus `1` when `0` and `1` share a cycle and such a
split with an offset of `1` exists. Concrete cycle data (`St`) connects permutations and classes
(`St.decompose`, `St.realize`). One move changes the class as `Cls.step` says (Lemma T: `step_all`).
`F` drops by at most `1` in one move (`lemmaP`), and some move lowers it by exactly `1` (`lemmaR`),
so `F` is the distance. `F ≤ D n` on `A_n` (`lemmaA`), with equality at explicit permutations
(`lemmaW`). `conjecture_pairs` gives the same value for the diameter over all ordered pairs.

Prior work. This digraph is the uni-directional alternating group graph `UAG_n` of Jwo and Tuan
(J. Inf. Sci. Eng. 15 (1999) 419-427), defined there with the generators `(1 2 i)`, `3 ≤ i ≤ n`; it was
introduced by Chern, Tuan and Jwo (COCOON 1995, LNCS 959), whose full text we have not seen. Lemma 7 of the
1999 paper states the diameter, obtained from the worst case of a routing algorithm. It agrees with `D n` for
`n` not `3 mod 4`, and gives `(3n-7)/2`, one less than the true value, for `n = 3 mod 4` (for `n = 3` it gives
`1`, while the digraph is a directed triangle, with diameter `2`). The weights `l + 1` and the balanced split
also appear in that paper. Its case analysis says, with informal arguments, which of two consecutive values
occurs, except when (in its numbering) `1` and `2` lie in different nontrivial cycles, a case it leaves to the
reader; its Theorem 6 states each distance only as one of two consecutive values.
-/

namespace CayleyPy01i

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
(`τ ↦ ρ * τ` is an automorphism of the right one, `τ ↦ τ * ρ` of the left one), so the
distance from `ρ` to `σ` is `dist n (ρ⁻¹ * σ)` (right) or `dist n (σ * ρ⁻¹)` (left), and
in both cases the diameter is the largest distance from the identity. CayleyPy applies a generator
`s` to a state as `new[j] = old[s[j]]`, that is `σ ↦ σ * s`. -/
noncomputable def dist (n : ℕ) (σ : Perm (Fin n)) : ℕ :=
  sInf {k | ∃ w, IsWord n w σ ∧ w.length = k}

/-- The diameter of the Cayley digraph of `A_n`: the largest distance from the identity to an
even permutation. The vertices reachable from the identity are exactly the even permutations
(`reachable_iff`), so every distance here is attained by a word. -/
noncomputable def diam (n : ℕ) : ℕ :=
  sSup {k | ∃ σ : Perm (Fin n), sign σ = 1 ∧ dist n σ = k}

/-- The conjectured diameter `(3n-5)/2 + (i^n + (-i)^n)/4` (`i` the imaginary unit): `(3n-4)/2`
for `n = 0 mod 4`, `(3n-6)/2` for `n = 2 mod 4`, `(3n-5)/2` for odd `n`. `D_complex` checks the
printed complex form for `n ≥ 2`. -/
def D (n : ℕ) : ℕ :=
  if n % 4 = 0 then (3 * n - 4) / 2 else if n % 4 = 2 then (3 * n - 6) / 2 else (3 * n - 5) / 2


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

/-- Lemma A: on even classes that fit in `n` points, `F ≤ D n`. -/
theorem lemmaA (n : ℕ) (c : Cls) (hc : c.WF) (he : Even c.I) (hf : c.Fits n) : c.F ≤ D n := by
  obtain ⟨S, a, b, J⟩ := c
  simp only [Cls.WF] at hc
  simp only [Cls.Fits] at hf
  obtain ⟨r, hr⟩ := he
  obtain ⟨h1, h2, h3⟩ := jobs_facts J hc
  have hD : D n = if n % 4 = 0 then (3 * n - 4) / 2 else if n % 4 = 2 then (3 * n - 6) / 2
      else (3 * n - 5) / 2 := rfl
  cases S
  · simp only [Cls.I, Bool.false_eq_true, ↓reduceIte] at hr
    rw [F_D, hD]
    by_cases hB : Bal a b J
    · rw [if_pos hB]
      split_ifs <;> omega
    · rw [if_neg hB]
      have hn : ¬ (a = 0 ∧ b = 0 ∧ (J.map (fun j => j - 1)).sum = 2 * J.length ∧
          J.length % 2 = 0) := by
        rintro ⟨rfl, rfl, hP, hN⟩
        exact hB (bal_all3 J (h3 hP) (Nat.even_iff.2 hN))
      split_ifs <;> omega
  · simp only [Cls.I, ↓reduceIte] at hr
    rw [F_S, hD]
    split_ifs <;> omega

/-- Lemma W: an even class that fits in `n` points with `F = D n`. -/
theorem lemmaW (n : ℕ) (hn : 2 ≤ n) :
    ∃ c : Cls, c.WF ∧ Even c.I ∧ c.Fits n ∧ c.F = D n := by
  have hD : D n = if n % 4 = 0 then (3 * n - 4) / 2 else if n % 4 = 2 then (3 * n - 6) / 2
      else (3 * n - 5) / 2 := rfl
  have h3 : ∀ r, ∀ x ∈ List.replicate r 3, x = 3 := fun r x hx => List.eq_of_mem_replicate hx
  have hW : ∀ S a b r, (⟨S, a, b, List.replicate r 3⟩ : Cls).WF := by
    intro S a b r j hj
    rw [List.eq_of_mem_replicate hj]
  have hP : ∀ r, ((List.replicate r 3).map (fun j => j - 1)).sum = 2 * r := by
    intro r
    simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
    omega
  have hs : ∀ r, (List.replicate r 3).sum = 3 * r := by
    intro r
    simp only [List.sum_replicate, smul_eq_mul]
    omega
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
  · refine ⟨⟨true, 0, 0, List.replicate ((n - 2) / 2) 3⟩, hW _ _ _ _, ?_, ?_, ?_⟩
    · simp only [Cls.I, hs, ↓reduceIte]
      rw [Nat.even_iff]
      omega
    · simp only [Cls.Fits, hP]
      omega
    · rw [F_S, if_neg (not_bal_all3 0 (0 + 1) _ (h3 ((n - 2) / 2)) (by norm_num)), hs, hD]
      split_ifs
      omega
  · refine ⟨⟨false, 0, 1, List.replicate ((n - 3) / 2) 3⟩, hW _ _ _ _, ?_, ?_, ?_⟩
    · simp only [Cls.I, hs, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.even_iff]
      omega
    · simp only [Cls.Fits, hP]
      omega
    · rw [F_D, if_neg (not_bal_all3 0 1 _ (h3 ((n - 3) / 2)) (by norm_num)), hs, hD]
      split_ifs <;> omega
  · by_cases h2 : n = 2
    · subst h2
      refine ⟨⟨false, 0, 0, []⟩, by simp [Cls.WF], by simp [Cls.I], by simp [Cls.Fits], ?_⟩
      rw [F_D, if_pos ⟨[], [], List.Perm.refl _, rfl⟩]
      rfl
    · refine ⟨⟨true, 2, 0, List.replicate ((n - 4) / 2) 3⟩, hW _ _ _ _, ?_, ?_, ?_⟩
      · simp only [Cls.I, hs, ↓reduceIte]
        rw [Nat.even_iff]
        omega
      · simp only [Cls.Fits, hP]
        omega
      · rw [F_S, if_neg (not_bal_all3 2 (0 + 1) _ (h3 ((n - 4) / 2)) (by norm_num)), hs, hD]
        split_ifs <;> omega
  · refine ⟨⟨true, 0, 1, List.replicate ((n - 3) / 2) 3⟩, hW _ _ _ _, ?_, ?_, ?_⟩
    · simp only [Cls.I, hs, ↓reduceIte]
      rw [Nat.even_iff]
      omega
    · simp only [Cls.Fits, hP]
      omega
    · rw [F_S, if_neg (not_bal_all3 0 (1 + 1) _ (h3 ((n - 3) / 2)) (by norm_num)), hs, hD]
      split_ifs <;> omega

/-- `D n` is the printed value `(3n-5)/2 + (i^n + (-i)^n)/4`. -/
theorem D_complex (n : ℕ) (hn : 2 ≤ n) :
    (D n : ℂ) = (3 * (n : ℂ) - 5) / 2 + (Complex.I ^ n + (-Complex.I) ^ n) / 4 := by
  have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have h4' : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, h4]; norm_num
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  rw [pow_add, pow_add, pow_mul, pow_mul, h4, h4', one_pow, one_mul, one_mul]
  have hD : D (4 * q + r) = if (4 * q + r) % 4 = 0 then (3 * (4 * q + r) - 4) / 2
      else if (4 * q + r) % 4 = 2 then (3 * (4 * q + r) - 6) / 2
      else (3 * (4 * q + r) - 5) / 2 := rfl
  interval_cases r
  · obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have e : D (4 * (q + 1) + 0) = 6 * q + 4 := by rw [hD]; split_ifs <;> omega
    rw [e]
    push_cast
    ring
  · obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have e : D (4 * (q + 1) + 1) = 6 * q + 5 := by rw [hD]; split_ifs <;> omega
    rw [e]
    push_cast
    ring
  · have e : D (4 * q + 2) = 6 * q := by rw [hD]; split_ifs <;> omega
    rw [e]
    push_cast
    linear_combination (-1 / 2 : ℂ) * Complex.I_sq
  · have e : D (4 * q + 3) = 6 * q + 2 := by rw [hD]; split_ifs <;> omega
    rw [e]
    push_cast
    ring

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

/-- Consecutive blocks of natural numbers with prescribed lengths. -/
theorem exists_blocks (J : List ℕ) (s : ℕ) :
    ∃ L : List (List ℕ), L.flatten = List.range' s J.sum ∧ L.map List.length = J := by
  induction J generalizing s with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons j J ih =>
    obtain ⟨L, h1, h2⟩ := ih (s + j)
    refine ⟨List.range' s j :: L, ?_, ?_⟩
    · simp only [List.flatten_cons, h1, List.sum_cons]
      exact List.range'_append_1
    · simp [h2]

/-- Every well formed class that fits in `m + 2` points is the class of some cycle data. -/
theorem St.realize {m : ℕ} (c : Cls) (hc : c.WF) (hf : c.Fits (m + 2)) :
    ∃ s : St m, s.Valid ∧ s.cls = c := by
  obtain ⟨S, a, b, J⟩ := c
  simp only [Cls.WF] at hc
  simp only [Cls.Fits] at hf
  obtain ⟨L, hL1, hL2⟩ := exists_blocks (J.map (fun j => j - 1)) (2 + a + b)
  let f : ℕ → Fin (m + 2) := fun i => Fin.ofNat (m + 2) i
  have h0 : f 0 = 0 := Fin.ext (by simp [f])
  have h1 : f 1 = 1 := Fin.ext (by
    simp only [f, Fin.val_ofNat, Fin.val_one]
    exact Nat.mod_eq_of_lt (by omega))
  refine ⟨⟨S, (List.range' 2 a).map f, (List.range' (2 + a) b).map f, L.map (List.map f)⟩,
    ⟨?_, ?_⟩, ?_⟩
  · have r1 : List.range' 2 a ++ List.range' (2 + a) b = List.range' 2 (a + b) :=
      List.range'_append_1
    have r2 : List.range' 2 (a + b) ++ List.range' (2 + a + b) (J.map (fun j => j - 1)).sum =
        List.range' 2 (a + b + (J.map (fun j => j - 1)).sum) := by
      rw [show 2 + a + b = 2 + (a + b) by omega]
      exact List.range'_append_1
    have e : (0 : Fin (m + 2)) :: 1 :: ((List.range' 2 a).map f ++ (List.range' (2 + a) b).map f
        ++ (L.map (List.map f)).flatten) =
        (List.range' 0 (a + b + 2 + (J.map (fun j => j - 1)).sum)).map f := by
      rw [← List.map_flatten, hL1, ← List.map_append, ← List.map_append, r1, r2, ← h0, ← h1,
        ← List.map_cons, ← List.map_cons]
      congr 1
      rw [show a + b + 2 + (J.map (fun j => j - 1)).sum =
        (a + b + (J.map (fun j => j - 1)).sum) + 1 + 1 by omega, List.range'_succ,
        List.range'_succ]
    rw [e]
    apply List.Nodup.map_on _ List.nodup_range'
    intro x hx y hy hxy
    simp only [List.mem_range'_1] at hx hy
    have := congrArg Fin.val hxy
    simp only [f, Fin.val_ofNat] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  · intro d hd
    simp only [List.mem_map] at hd
    obtain ⟨d, hd, rfl⟩ := hd
    have hm : d.length ∈ L.map List.length := List.mem_map_of_mem hd
    rw [hL2, List.mem_map] at hm
    obtain ⟨j, hj, hj2⟩ := hm
    have := hc j hj
    simp only [List.length_map]
    omega
  · simp only [St.cls, List.length_map, List.length_range', List.map_map, Cls.mk.injEq,
      true_and]
    have e : ((fun c : List (Fin (m + 2)) => c.length + 1) ∘ List.map f) =
        (fun k => k + 1) ∘ List.length := by
      funext d
      simp
    rw [e, ← List.map_map, hL2, List.map_map]
    conv_rhs => rw [← List.map_id J]
    apply List.map_congr_left
    intro j hj
    have := hc j hj
    simp only [Function.comp_apply, id]
    omega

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

theorem dist_le_D (n : ℕ) (hn : 2 ≤ n) (σ : Perm (Fin n)) (h : sign σ = 1) :
    dist n σ ≤ D n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨s, hs, hp⟩ := St.decompose σ⁻¹
  have hsg : sign s.perm = 1 := by rw [hp, map_inv, h]; simp
  have := dist_eq_F s hs hsg
  rw [hp, inv_inv] at this
  rw [this]
  exact lemmaA _ s.cls (St.cls_WF s hs) (even_I s hs hsg) (St.cls_fits s hs)

theorem exists_dist_eq_D (n : ℕ) (hn : 2 ≤ n) :
    ∃ σ : Perm (Fin n), sign σ = 1 ∧ dist n σ = D n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨c, hc, he, hf, hF⟩ := lemmaW (m + 2) hn
  obtain ⟨s, hs, hcs⟩ := St.realize (m := m) c hc hf
  have hsg : sign s.perm = 1 := by
    rw [St.sign_perm s hs, hcs]
    exact (neg_one_pow_eq_one_iff_even (by decide)).2 he
  refine ⟨s.perm⁻¹, by rw [map_inv, hsg]; simp, ?_⟩
  rw [dist_eq_F s hs hsg, hcs, hF]

/-- The conjecture of row (01i): for `n ≥ 3` the diameter is `D n`. -/
theorem conjecture (n : ℕ) (hn : 3 ≤ n) : diam n = D n := by
  apply IsGreatest.csSup_eq
  refine ⟨exists_dist_eq_D n (by omega), ?_⟩
  rintro k ⟨σ, hσ, rfl⟩
  exact dist_le_D n (by omega) σ hσ

/-- The same in the printed form `(3n-5)/2 + (i^n + (-i)^n)/4`. -/
theorem conjecture_formula (n : ℕ) (hn : 3 ≤ n) :
    (diam n : ℂ) = (3 * (n : ℂ) - 5) / 2 + (Complex.I ^ n + (-Complex.I) ^ n) / 4 := by
  rw [conjecture n hn]
  exact D_complex n (by omega)

/-- The distance from `ρ` to `σ` in the right Cayley digraph (edges `τ → τ * s`, `s` a generator):
the least length of a word `w` with `ρ * w.prod = σ`. -/
noncomputable def pdist (n : ℕ) (ρ σ : Perm (Fin n)) : ℕ :=
  sInf {k | ∃ w : List (Perm (Fin n)), (∀ τ ∈ w, τ ∈ gens n) ∧ ρ * w.prod = σ ∧ w.length = k}

lemma pdist_eq (n : ℕ) (ρ σ : Perm (Fin n)) : pdist n ρ σ = dist n (ρ⁻¹ * σ) := by
  unfold pdist dist IsWord
  congr 1
  ext k
  constructor
  · rintro ⟨w, hw, hp, hl⟩
    exact ⟨w, ⟨hw, by rw [← hp]; simp⟩, hl⟩
  · rintro ⟨w, ⟨hw, hp⟩, hl⟩
    exact ⟨w, hw, by rw [hp]; simp, hl⟩

/-- The diameter over all ordered pairs of vertices of `A_n`. -/
noncomputable def pdiam (n : ℕ) : ℕ :=
  sSup {k | ∃ ρ σ : Perm (Fin n), sign ρ = 1 ∧ sign σ = 1 ∧ pdist n ρ σ = k}

/-- The conjecture with the diameter taken over all ordered pairs of vertices. -/
theorem conjecture_pairs (n : ℕ) (hn : 3 ≤ n) : pdiam n = D n := by
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨σ, hσ, hd⟩ := exists_dist_eq_D n (by omega)
    exact ⟨1, σ, by simp, hσ, by rw [pdist_eq]; simpa using hd⟩
  · rintro k ⟨ρ, σ, hρ, hσ, rfl⟩
    rw [pdist_eq]
    exact dist_le_D n (by omega) _ (by rw [map_mul, map_inv, hρ, hσ]; simp)

end CayleyPy01i
