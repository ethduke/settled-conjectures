import Mathlib

/-!
All 3-cycles on the alternating group: arXiv 2509.19162 (CayleyPy Growth), Table 4 (Summary of
properties of Cayley graphs), row 3-cyc, Mode column `D-0|1` (marked there as a CayleyPy conjecture),
where the Diameter column of the row is `D = floor(n/2)`.

The legend of the table says that a notation like `1|2` means `1` for even `n` and `2` for odd `n`.
Read this way (`PrintedReading`), the Mode entry says that the most frequent distance from the
identity is `D` for even `n` and `D - 1` for odd `n`. Some rows of the same table use the other order
(odd first), so we also state the swapped reading (`SwappedReading`): `D - 1` for even `n` and `D`
for odd `n`. Both readings are false (`both_readings_refuted`):

* the printed reading fails at `n = 4`: `A_4` has layers `1, 8, 3`, so the mode is `1`, not
  `D = 2` (`printed_fails_4`);
* the swapped reading holds for `n = 4, ..., 26` (numerically, not proved here) and fails at
  `n = 27`: the layer at distance `12`
  has `2467655415831905227698575625` vertices and the layer at distance `13 = D` has
  `2410306187667294268195593750` vertices (`swapped_fails_27`).

Proof. The distance of an even permutation is `(n - c_odd)/2` (`dist_eq_cOdd`), where `c_odd`
counts the cycles of odd length, fixed points included; equivalently it is the sum of
`floor(l/2)` over the cycle lengths `l` (`dist_eq_met`). Every 3-cycle is a conjugate of
`(0 1 2) = g 2`, and the cycle type is a conjugation invariant, so the effect of one 3-cycle is read
off the move table of `(0 1 x)` (cycle data `St`, class data `Cls`, `step_all`), copied with its
proofs from our file `DirectedThreeCycles01i.lean` (the count of permutations by cycle type is copied
from `DirectedThreeCycles01iMode.lean`): the metric changes by at most `1` per move
(lower bound), and a suitable 3-cycle lowers it by `1` (upper bound). The layers are then unions of
cycle types and are counted with Mathlib's `Equiv.Perm.card_of_cycleType` as a computable sum
over partitions (`growth_eq_layer`), which the kernel evaluates.

Prior work. The distance formula `(n - c_odd)/2` is classical: Herzog and Reid, J. Austral. Math. Soc.
Ser. A 22 (1976) 321-331; see also Proposition 3.1 of Muehle and Nadeau, Algebraic Combinatorics 2 (2019)
1285-1310. This file proves it again in Lean. The refutations are proved only for `n = 4` and `n = 27`.
-/

namespace CayleyPy3Cyc

open Equiv Equiv.Perm

/-! Top-level definitions (the faithful statement) -/

/-- The generating set: all 3-cycles of `Fin n` (Mathlib's `IsThreeCycle`: cycle type `{3}`). It
contains both orientations of each 3-cycle, so it is closed under inverses; it is also closed under
conjugation. In CayleyPy this is `PermutationGroups.three_cycles(n)`. -/
def gens (n : ℕ) : Set (Perm (Fin n)) :=
  {τ | τ.IsThreeCycle}

/-- `w` is a word in the generators whose product is `σ`. -/
def IsWord (n : ℕ) (w : List (Perm (Fin n))) (σ : Perm (Fin n)) : Prop :=
  (∀ τ ∈ w, τ ∈ gens n) ∧ w.prod = σ

/-- The distance of `σ` from the identity in the Cayley graph: the least number of generators
whose product is `σ`.

Left or right, from or to: none of these choices matters here. In the right Cayley graph the edges
are `τ → τ * s`, in the left one `τ → s * τ` (`s` a generator). A path from the identity to `σ` with
labels `s_1, ..., s_k` gives `σ = s_1 * ... * s_k` (right) or `σ = s_k * ... * s_1` (left); in both
cases `σ` is a product of `k` generators, and every such product is the end of a path of length `k`.
The generating set is closed under inverses, so a path from `σ` to the identity is a reversed path
from the identity to `σ`, and the graph is undirected. Both graphs are vertex transitive
(`τ ↦ ρ * τ` is an automorphism of the right one, `τ ↦ τ * ρ` of the left one), so the layer sizes
seen from any vertex are those seen from the identity. Since the generating set is also closed under
conjugation, the left and right graphs are even equal. CayleyPy applies a generator `s` to a state as
`new[j] = old[s[j]]`, that is `σ ↦ σ * s`. -/
noncomputable def dist (n : ℕ) (σ : Perm (Fin n)) : ℕ :=
  sInf {k | ∃ w, IsWord n w σ ∧ w.length = k}

open Classical in
/-- The growth function: the number of vertices of the Cayley graph of `A_n` (the even
permutations) at distance `d` from the identity. -/
noncomputable def growth (n d : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Perm (Fin n) => sign σ = 1 ∧ dist n σ = d)).card

/-- The Diameter column of the row: `D = floor(n/2)`. -/
def D (n : ℕ) : ℕ := n / 2

/-- `c_odd`: the number of cycles of odd length of `σ`, fixed points included (the odd parts of
Mathlib's `Equiv.Perm.partition`, the cycle type with a part `1` for each fixed point). -/
def cOdd {n : ℕ} (σ : Perm (Fin n)) : ℕ :=
  Multiset.card (σ.partition.parts.filter (fun k => k % 2 = 1))

/-- `d` is a mode (a most frequent distance) of the growth function of `A_n`. This is the weakest
reading of the Mode column: it allows ties. -/
def IsMode (n d : ℕ) : Prop :=
  ∀ e, growth n e ≤ growth n d

/-- The Mode entry `D-0|1` read with the legend of the table (`a|b`: `a` for even `n`, `b` for odd
`n`): the mode is `D - 0` for even `n` and `D - 1` for odd `n`. -/
def PrintedReading : Prop :=
  ∀ n, 4 ≤ n → IsMode n (if n % 2 = 0 then D n - 0 else D n - 1)

/-- The Mode entry `D-0|1` read in the other order (odd first, as some rows of the table do): the
mode is `D - 1` for even `n` and `D - 0` for odd `n`. -/
def SwappedReading : Prop :=
  ∀ n, 4 ≤ n → IsMode n (if n % 2 = 0 then D n - 1 else D n - 0)

/-- The metric: the sum of `floor(l/2)` over the cycle lengths `l` of `σ` (`dist_eq_met`). -/
def met {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) : ℕ :=
  (σ.cycleType.map (· / 2)).sum

/-! Reused from DirectedThreeCycles01i.lean (all proved): class data, cycle data, the move table of
the generators `(0 1 x)`. -/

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

/-- The generator `(0 1 x)` of `Fin (m + 2)` as a product of two transpositions (it is the 3-cycle `0 -> 1 -> x -> 0`). -/
def g {m : ℕ} (x : Fin (m + 2)) : Perm (Fin (m + 2)) := swap 0 1 * swap 1 x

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

/-! The move table on D-data (`S = false`). -/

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

/-! The move table on S-data (`S = true`). -/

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

/-! Every move has a row in the table. -/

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

/-! Reused from DirectedThreeCycles01iMode.lean (proved): the cycle type of cycle data. -/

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


/-! Reused from DirectedThreeCycles01iMode.lean (proved): partitions and the factor of
`Equiv.Perm.card_of_cycleType`. -/

/-- `zf l` is the product of the factorials of the multiplicities of the entries of `l`
(`zf_eq`). -/
def zf : List ℕ → ℕ
  | [] => 1
  | x :: l => (l.count x + 1) * zf l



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


/-- The permutations of `M` points with cycle type `l` (parts at least `2`). -/
def CT (M : ℕ) (l : List ℕ) : ℕ :=
  if l.sum ≤ M then M.factorial / ((M - l.sum).factorial * l.prod * zf l) else 0


/-! New definitions: the cycle type and the metric of class data, and the layer sum. -/

/-- The cycle type of class data: the cycle `(0 A 1 B)` of length `a + b + 2` (S-class), or the
cycles of `0` and `1` of lengths `a + 1` and `b + 1` when they are not fixed points (D-class), and
one cycle of length `j - 1` for each job `j`. -/
def Cls.ct (c : Cls) : Multiset ℕ :=
  (if c.S then {c.a + c.b + 2} else
    (if c.a = 0 then 0 else {c.a + 1}) + (if c.b = 0 then 0 else {c.b + 1})) +
    ((c.J.map (· - 1) : List ℕ) : Multiset ℕ)

/-- The metric of class data: `floor(l/2)` summed over the cycles of the class. -/
def Cls.Mc (c : Cls) : ℕ :=
  (if c.S then (c.a + c.b + 2) / 2 else (c.a + 1) / 2 + (c.b + 1) / 2) +
    (c.J.map (fun j => (j - 1) / 2)).sum

/-- The layer at distance `d` of `A_n` as a computable sum over the partitions `l` of the cycle
lengths at least `2` (`growth_eq_layer`): `l` is the cycle type of an even permutation when
`sum l + length l` is even (`Equiv.Perm.sign_of_cycleType`), its distance is the sum of `x / 2`
over `x ∈ l` (`dist_eq_met`), and `CT n l` permutations have the cycle type `l`
(`Equiv.Perm.card_of_cycleType`). -/
def layer (n d : ℕ) : ℕ :=
  ((parts n n).map (fun l =>
    if (l.sum + l.length) % 2 = 0 ∧ (l.map (· / 2)).sum = d then CT n l else 0)).sum


/-! The metric of cycle data and of class data (proved). -/

/-- The cycle type of cycle data is the cycle type of its class. -/
theorem St.cycleType_eq {m : ℕ} (s : St m) (hs : s.Valid) : s.perm.cycleType = s.cls.ct := by
  rw [U_cT_perm s hs]
  obtain ⟨S, A, B, O⟩ := s
  have hO : ((O.map List.length : List ℕ) : Multiset ℕ) =
      (((O.map (fun c => c.length + 1)).map (· - 1) : List ℕ) : Multiset ℕ) := by
    simp [List.map_map, Function.comp_def]
  cases S
  · simp only [St.cls, Cls.ct, Bool.false_eq_true, if_false, List.length_eq_zero_iff, hO]
  · simp only [St.cls, Cls.ct, if_true, hO]

/-- The metric of the cycle type of a class is the metric of the class. -/
theorem Cls.met_ct (c : Cls) : (c.ct.map (· / 2)).sum = c.Mc := by
  obtain ⟨S, a, b, J⟩ := c
  have hJ : ((((J.map (· - 1) : List ℕ) : Multiset ℕ)).map (· / 2)).sum =
      (J.map (fun j => (j - 1) / 2)).sum := by
    rw [Multiset.map_coe, Multiset.sum_coe, List.map_map]
    rfl
  cases S <;> simp only [Cls.ct, Cls.Mc, Multiset.map_add, Multiset.sum_add, hJ] <;>
    split_ifs <;> simp_all

/-- The metric of cycle data is the metric of its class. -/
theorem met_perm {m : ℕ} (s : St m) (hs : s.Valid) : met s.perm = s.cls.Mc := by
  unfold met
  rw [St.cycleType_eq s hs, Cls.met_ct]

/-- One row of the move table lowers the class metric by at most `1`. -/
theorem sum_map_eraseIdx (f : ℕ → ℕ) (J : List ℕ) (i : ℕ) (hi : i < J.length) :
    (J.map f).sum = ((J.eraseIdx i).map f).sum + f (J.getD i 0) := by
  induction J generalizing i with
  | nil => simp at hi
  | cons x J ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      simp only [List.length_cons] at hi
      simp only [List.eraseIdx_cons_succ, List.map_cons, List.sum_cons, List.getD_cons_succ]
      rw [ih i (by omega)]
      omega

theorem Mc_step (c : Cls) (p : Pos) (hp : c.PosOK p) : c.Mc ≤ (c.step p).Mc + 1 := by
  obtain ⟨S, a, b, J⟩ := c
  cases p with
  | inA k =>
    simp only [Cls.PosOK] at hp
    cases S <;> simp only [Cls.step, Cls.Mc, Bool.not_false, Bool.not_true, if_true,
      Bool.false_eq_true, if_false, List.map_append, List.sum_append] <;>
      split_ifs <;> simp <;> omega
  | inB j =>
    simp only [Cls.PosOK] at hp
    cases S <;> simp only [Cls.step, Cls.Mc, if_true, Bool.false_eq_true, if_false] <;> omega
  | inO i =>
    simp only [Cls.PosOK] at hp
    have h := sum_map_eraseIdx (fun j => (j - 1) / 2) J i hp
    cases S <;> simp only [Cls.step, Cls.Mc, Bool.not_false, Bool.not_true, if_true,
      Bool.false_eq_true, if_false] at h ⊢ <;> omega
  | fix =>
    cases S <;> simp only [Cls.step, Cls.Mc, Bool.not_false, Bool.not_true, if_true,
      Bool.false_eq_true, if_false] <;> omega


/-! Lower bound: a 3-cycle lowers the metric by at most `1` (proved). -/

/-- The generator `g x = (0 1 x)` is a 3-cycle. -/
theorem g_isThreeCycle {m : ℕ} (x : Fin (m + 2)) (hx : 2 ≤ x.val) : (g x).IsThreeCycle := by
  have h10 : (1 : Fin (m + 2)) ≠ 0 := by
    intro e; have := congrArg Fin.val e; simp at this
  have h1x : (1 : Fin (m + 2)) ≠ x := by
    intro e; have := congrArg Fin.val e; simp at this; omega
  have h0x : (0 : Fin (m + 2)) ≠ x := by
    intro e; have := congrArg Fin.val e; simp at this; omega
  unfold g
  rw [swap_comm]
  exact isThreeCycle_swap_mul_swap_same h10 h1x h0x

/-- The metric is a conjugation invariant. -/
theorem met_conj {α : Type*} [Fintype α] [DecidableEq α] (σ π : Perm α) :
    met (π * σ * π⁻¹) = met σ := by
  unfold met
  rw [cycleType_conj]

/-- Every 3-cycle is a conjugate of `g x`. -/
theorem exists_conj_g {m : ℕ} (τ : Perm (Fin (m + 2))) (hτ : τ.IsThreeCycle) (x : Fin (m + 2))
    (hx : 2 ≤ x.val) : ∃ π : Perm (Fin (m + 2)), τ = π * g x * π⁻¹ := by
  have hc : IsConj (g x) τ := by
    rw [isConj_iff_cycleType_eq, (g_isThreeCycle x hx).cycleType, hτ.cycleType]
  obtain ⟨π, hπ⟩ := isConj_iff.1 hc
  exact ⟨π, hπ.symm⟩

/-- Lower bound for one move: a 3-cycle lowers the metric by at most `1`. -/
theorem met_le_mul {n : ℕ} (σ τ : Perm (Fin n)) (hτ : τ.IsThreeCycle) :
    met σ ≤ met (σ * τ) + 1 := by
  have h3 : 3 ≤ n := by
    have h := hτ.card_support
    have h' := Finset.card_le_univ τ.support
    rw [Fintype.card_fin] at h'
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set x : Fin (m + 2) := ⟨2, by omega⟩ with hxdef
  have hx : 2 ≤ x.val := le_refl _
  obtain ⟨π, rfl⟩ := exists_conj_g τ hτ x hx
  obtain ⟨s, hs, hp⟩ := St.decompose (π⁻¹ * σ * π)
  obtain ⟨s', p, hs', hok, h1, h2⟩ := step_all s hs x hx
  have e1 : met σ = met s.perm := by
    rw [hp]
    have := met_conj σ π⁻¹
    rw [inv_inv] at this
    exact this.symm
  have e2 : met (σ * (π * g x * π⁻¹)) = met s'.perm := by
    rw [h1, hp]
    have e : σ * (π * g x * π⁻¹) = π * (π⁻¹ * σ * π * g x) * π⁻¹ := by group
    rw [e, met_conj]
  rw [e1, e2, met_perm s hs, met_perm s' hs', h2]
  exact Mc_step _ p hok

/-- Lower bound: every word for `σ` has at least `met σ` letters. -/
theorem met_le_length {n : ℕ} (w : List (Perm (Fin n))) (σ : Perm (Fin n)) (h : IsWord n w σ) :
    met σ ≤ w.length := by
  induction w generalizing σ with
  | nil =>
    obtain ⟨_, hp⟩ := h
    subst hp
    simp [met]
  | cons τ w ih =>
    obtain ⟨hg, hp⟩ := h
    have hτ : τ.IsThreeCycle := hg τ List.mem_cons_self
    have hw := ih w.prod ⟨fun t ht => hg t (List.mem_cons_of_mem _ ht), rfl⟩
    subst hp
    rw [List.prod_cons, List.length_cons]
    have e : τ * w.prod = τ * (w.prod * τ) * τ⁻¹ := by group
    have h2 := met_le_mul (w.prod * τ) τ⁻¹ hτ.inv
    rw [mul_inv_cancel_right] at h2
    rw [e, met_conj]
    omega


/-! Group U: upper bound (some 3-cycle lowers the metric by exactly `1`; the assembly
`exists_step_down` is proved from the open statement `exists_good_cls`). -/


/-- Removing and re-adding `1` to the job list. -/
theorem map_toList_sub (R : Multiset ℕ) :
    ((R.toList.map (· + 1)).map (fun j => j - 1) : List ℕ) = R.toList := by
  simp [List.map_map, Function.comp_def]

/-- An even permutation other than the identity has the cycle type of a class with a row `inA k`
that lowers the class metric by `1`: an odd cycle of length `L ≥ 3` is placed as `(0 A 1)` with
`|A| = L - 2` and split into `1, 1, L - 2` (`k = L - 2`); otherwise there are at least two cycles,
all of even length, placed as `(0 A)` and `(1 B)` and turned into two odd cycles (`k = 1`). -/
theorem exists_good_cls {m : ℕ} (σ : Perm (Fin (m + 2))) (hσ : sign σ = 1) (h1 : σ ≠ 1) :
    ∃ (c : Cls) (k : ℕ), c.WF ∧ c.Fits (m + 2) ∧ c.ct = σ.cycleType ∧ 1 ≤ k ∧ k ≤ c.a ∧
      (c.step (Pos.inA k)).Mc + 1 = c.Mc := by
  have h2 : ∀ x ∈ σ.cycleType, 2 ≤ x := fun x hx => two_le_of_mem_cycleType hx
  have hsum : σ.cycleType.sum ≤ m + 2 := by
    have := sum_cycleType_le σ
    simpa using this
  have hsg : (σ.cycleType.sum + Multiset.card σ.cycleType) % 2 = 0 := by
    have h := sign_of_cycleType σ
    rw [hσ] at h
    exact Nat.even_iff.1 ((neg_one_pow_eq_one_iff_even (by decide)).1 h.symm)
  have hne : σ.cycleType ≠ 0 := by
    rw [Ne, cycleType_eq_zero]
    exact h1
  generalize σ.cycleType = μ at h2 hsum hsg hne ⊢
  have hJsum : ∀ R : Multiset ℕ, ((R.toList.map (· + 1)).map (fun j => (j - 1) / 2)).sum =
      (R.map (· / 2)).sum := by
    intro R
    conv_rhs => rw [← Multiset.coe_toList R, Multiset.map_coe, Multiset.sum_coe]
    simp [List.map_map, Function.comp_def]
  have hJs : ∀ R : Multiset ℕ, ((R.toList.map (· + 1)).map (fun j => j - 1)).sum = R.sum := by
    intro R
    rw [map_toList_sub, ← Multiset.sum_coe, Multiset.coe_toList]
  have hWF : ∀ R : Multiset ℕ, (∀ x ∈ R, 2 ≤ x) → ∀ j ∈ R.toList.map (· + 1), 3 ≤ j := by
    intro R hR j hj
    rw [List.mem_map] at hj
    obtain ⟨x, hx, rfl⟩ := hj
    have := hR x (Multiset.mem_toList.1 hx)
    omega
  have hct : ∀ R : Multiset ℕ,
      (((R.toList.map (· + 1)).map (· - 1) : List ℕ) : Multiset ℕ) = R := by
    intro R
    rw [map_toList_sub, Multiset.coe_toList]
  by_cases hodd : ∃ L ∈ μ, L % 2 = 1
  · obtain ⟨L, hL, hLo⟩ := hodd
    have hL2 := h2 L hL
    have hsplit : L + (μ.erase L).sum = μ.sum := Multiset.sum_erase hL
    refine ⟨⟨true, L - 2, 0, (μ.erase L).toList.map (· + 1)⟩, L - 2,
      hWF _ (fun x hx => h2 x (Multiset.mem_of_mem_erase hx)), ?_, ?_, by omega, le_rfl, ?_⟩
    · simp only [Cls.Fits]
      rw [hJs]
      omega
    · simp only [Cls.ct, if_true]
      rw [hct, show L - 2 + 0 + 2 = L by omega, Multiset.singleton_add, Multiset.cons_erase hL]
    · simp only [Cls.step, Cls.Mc, Bool.not_true, Bool.false_eq_true, if_false, if_true,
        List.map_append, List.sum_append, hJsum]
      split_ifs <;> simp <;> omega
  · have hodd' : ∀ x ∈ μ, x % 2 = 0 := by
      intro x hx
      by_contra hc
      exact hodd ⟨x, hx, by omega⟩
    have hev : 2 ∣ μ.sum := Multiset.dvd_sum (fun x hx => Nat.dvd_of_mod_eq_zero (hodd' x hx))
    have hcard : Multiset.card μ % 2 = 0 := by omega
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne
    have hc1 : 0 < Multiset.card (μ.erase p) := by
      have h3 := Multiset.card_erase_add_one hp
      have h4 : Multiset.card μ ≠ 0 := by rwa [Ne, Multiset.card_eq_zero]
      omega
    obtain ⟨q, hq⟩ := Multiset.card_pos_iff_exists_mem.1 hc1
    have hp2 := h2 p hp
    have hq2 := h2 q (Multiset.mem_of_mem_erase hq)
    have hpe := hodd' p hp
    have hqe := hodd' q (Multiset.mem_of_mem_erase hq)
    have hs1 : p + (μ.erase p).sum = μ.sum := Multiset.sum_erase hp
    have hs2 : q + ((μ.erase p).erase q).sum = (μ.erase p).sum := Multiset.sum_erase hq
    refine ⟨⟨false, p - 1, q - 1, ((μ.erase p).erase q).toList.map (· + 1)⟩, 1,
      hWF _ (fun x hx => h2 x (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx))),
      ?_, ?_, le_rfl, by simp only; omega, ?_⟩
    · simp only [Cls.Fits]
      rw [hJs]
      omega
    · simp only [Cls.ct, Bool.false_eq_true, if_false]
      rw [hct, if_neg (by omega), if_neg (by omega), show p - 1 + 1 = p by omega,
        show q - 1 + 1 = q by omega, add_assoc, Multiset.singleton_add, Multiset.singleton_add,
        Multiset.cons_erase hq, Multiset.cons_erase hp]
    · simp only [Cls.step, Cls.Mc, Bool.not_false, Bool.false_eq_true, if_false, if_true,
        List.map_append, List.sum_append, hJsum]
      simp
      omega


/-- Upper bound for one move: some 3-cycle lowers the metric by exactly `1`. -/
theorem exists_step_down {m : ℕ} (σ : Perm (Fin (m + 2))) (hσ : sign σ = 1) (h1 : σ ≠ 1) :
    ∃ τ : Perm (Fin (m + 2)), τ.IsThreeCycle ∧ met (σ * τ) + 1 = met σ := by
  obtain ⟨c, k, hc, hf, hct, hk1, hka, hM⟩ := exists_good_cls σ hσ h1
  obtain ⟨s, hs, hcs⟩ := St.realize (m := m) c hc hf
  have hct' : s.perm.cycleType = σ.cycleType := by rw [St.cycleType_eq s hs, hcs, hct]
  obtain ⟨π, hπ⟩ := isConj_iff.1 (isConj_iff_cycleType_eq.2 hct')
  have hlen : s.A.length = c.a := by rw [← hcs]; rfl
  have hkA : k - 1 < s.A.length := by omega
  obtain ⟨s', hs', h1', h2'⟩ := stepA_all s hs (k - 1) hkA
  have hx : 2 ≤ (s.A[k - 1]).val :=
    valid_ge2 s hs _ (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem hkA)))
  refine ⟨π * g s.A[k - 1] * π⁻¹, ?_, ?_⟩
  · show (π * g s.A[k - 1] * π⁻¹).cycleType = {3}
    rw [cycleType_conj]
    exact g_isThreeCycle _ hx
  · have e : σ * (π * g s.A[k - 1] * π⁻¹) = π * s'.perm * π⁻¹ := by
      rw [h1', ← hπ]
      group
    rw [e, met_conj, ← hπ, met_conj, met_perm s' hs', met_perm s hs, h2', hcs,
      show k - 1 + 1 = k by omega]
    exact hM


/-! The exact metric (proved from group U). -/

/-- Only the identity has metric `0`. -/
theorem met_eq_zero {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    met σ = 0 ↔ σ = 1 := by
  constructor
  · intro h
    rw [← cycleType_eq_zero, Multiset.eq_zero_iff_forall_notMem]
    intro k hk
    have h2 := two_le_of_mem_cycleType hk
    have : k / 2 ≤ met σ := by
      unfold met
      exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun x : ℕ => x / 2) hk)
    omega
  · rintro rfl
    simp [met]

/-- Every even permutation is a product of `met σ` 3-cycles. -/
theorem exists_word_met {n : ℕ} (σ : Perm (Fin n)) (hσ : sign σ = 1) :
    ∃ w, IsWord n w σ ∧ w.length = met σ := by
  obtain ⟨k, hk⟩ : ∃ k, met σ = k := ⟨_, rfl⟩
  induction k generalizing σ with
  | zero =>
    have := (met_eq_zero σ).1 hk
    subst this
    exact ⟨[], ⟨by simp, by simp⟩, by simp [met]⟩
  | succ k ih =>
    have h1 : σ ≠ 1 := by
      rintro rfl
      simp [met] at hk
    obtain ⟨y, hy⟩ : ∃ y, σ y ≠ y := by
      by_contra hc
      exact h1 (Equiv.ext fun y => not_not.1 fun h => hc ⟨y, h⟩)
    have hn : 2 ≤ n := by
      have a1 := y.isLt
      have a2 := (σ y).isLt
      have a3 : (σ y).val ≠ y.val := fun e => hy (Fin.ext e)
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨τ, hτ, hd⟩ := exists_step_down σ hσ h1
    have hs' : sign (σ * τ) = 1 := by rw [map_mul, hσ, hτ.sign, one_mul]
    obtain ⟨w, ⟨hg, hp⟩, hl⟩ := ih (σ * τ) hs' (by omega)
    refine ⟨w ++ [τ⁻¹], ⟨?_, ?_⟩, ?_⟩
    · intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · exact hg t ht
      · rw [List.mem_singleton] at ht
        subst ht
        exact hτ.inv
    · rw [List.prod_append, hp]
      simp
    · simp only [List.length_append, List.length_singleton]
      omega

/-- The exact metric: the distance of an even permutation is the sum of `floor(l/2)` over its
cycle lengths `l`. -/
theorem dist_eq_met {n : ℕ} (σ : Perm (Fin n)) (hσ : sign σ = 1) : dist n σ = met σ := by
  obtain ⟨w, hw, hl⟩ := exists_word_met σ hσ
  apply le_antisymm
  · exact hl ▸ Nat.sInf_le ⟨w, hw, rfl⟩
  · have hne : {k | ∃ w, IsWord n w σ ∧ w.length = k}.Nonempty := ⟨_, w, hw, rfl⟩
    obtain ⟨w', hw', hl'⟩ := Nat.sInf_mem hne
    unfold dist
    rw [← hl']
    exact met_le_length w' σ hw'

/-- `2 * met σ + c_odd σ = n`: a cycle of length `l` has `l = 2 * floor(l/2) + (l mod 2)`. -/
theorem two_sum_aux (μ : Multiset ℕ) :
    2 * (μ.map (· / 2)).sum + Multiset.card (μ.filter (fun k => k % 2 = 1)) = μ.sum := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons a μ ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
    by_cases h : a % 2 = 1
    · rw [Multiset.filter_cons_of_pos (p := fun k : ℕ => k % 2 = 1) μ h, Multiset.card_cons]
      omega
    · rw [Multiset.filter_cons_of_neg (p := fun k : ℕ => k % 2 = 1) μ h]
      omega

theorem two_met_add_cOdd {n : ℕ} (σ : Perm (Fin n)) : 2 * met σ + cOdd σ = n := by
  have h2 := two_sum_aux σ.partition.parts
  have h3 : σ.partition.parts.sum = n := by
    rw [σ.partition.parts_sum]
    simp
  rw [h3] at h2
  have hm : (σ.partition.parts.map (· / 2)).sum = met σ := by
    rw [parts_partition, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate]
    simp [met]
  rw [← hm]
  exact h2

/-- The exact metric in the form of the scout notes: `dist σ = (n - c_odd σ)/2` for even `σ`. -/
theorem dist_eq_cOdd {n : ℕ} (σ : Perm (Fin n)) (hσ : sign σ = 1) :
    dist n σ = (n - cOdd σ) / 2 := by
  rw [dist_eq_met σ hσ]
  have := two_met_add_cOdd σ
  omega


/-! Group K: the layers as a computable sum over partitions. -/


/-- The layer at distance `d` counted by cycle types. -/
theorem growth_eq_card_cycleType (n d : ℕ) :
    growth n d = (Finset.univ.filter (fun σ : Perm (Fin n) =>
      (σ.cycleType.sum + Multiset.card σ.cycleType) % 2 = 0 ∧
        (σ.cycleType.map (· / 2)).sum = d)).card := by
  unfold growth
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hs : sign σ = 1 ↔ (σ.cycleType.sum + Multiset.card σ.cycleType) % 2 = 0 := by
    rw [sign_of_cycleType, neg_one_pow_eq_one_iff_even (by decide), Nat.even_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hs.1 h1, by rw [← h2, dist_eq_met σ h1]; rfl⟩
  · rintro ⟨h1, h2⟩
    have h1' := hs.2 h1
    exact ⟨h1', by rw [dist_eq_met σ h1']; exact h2⟩

/-- The cycle-type count is the computable layer sum. -/
theorem card_eq_layer (n d : ℕ) :
    (Finset.univ.filter (fun σ : Perm (Fin n) =>
      (σ.cycleType.sum + Multiset.card σ.cycleType) % 2 = 0 ∧
        (σ.cycleType.map (· / 2)).sum = d)).card = layer n d := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun σ : Perm (Fin n) => σ.cycleType)
    (t := ((parts n n).map (fun l : List ℕ => (l : Multiset ℕ))).toFinset)]
  · rw [List.sum_toFinset _ (P_nodup n n), List.map_map]
    unfold layer
    congr 1
    apply List.map_congr_left
    intro l hl
    obtain ⟨hl2, hls⟩ := parts_mem n n l hl
    simp only [Function.comp_apply]
    have hcoe : ((l : Multiset ℕ).sum + Multiset.card (l : Multiset ℕ)) % 2 = 0 ∧
        ((l : Multiset ℕ).map (· / 2)).sum = d ↔
        (l.sum + l.length) % 2 = 0 ∧ (l.map (· / 2)).sum = d := by
      rw [Multiset.sum_coe, Multiset.coe_card, Multiset.map_coe, Multiset.sum_coe]
    split_ifs with hc
    · have e : (Finset.univ.filter (fun σ : Perm (Fin n) =>
          (σ.cycleType.sum + Multiset.card σ.cycleType) % 2 = 0 ∧
            (σ.cycleType.map (· / 2)).sum = d)).filter (fun σ => σ.cycleType = (l : Multiset ℕ)) =
          Finset.univ.filter (fun σ : Perm (Fin n) => σ.cycleType = (l : Multiset ℕ)) := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h
          rw [h]
          exact ⟨hcoe.2 hc, rfl⟩
      rw [e, Equiv.Perm.card_of_cycleType, Fintype.card_fin, CT, if_pos hls, zf_eq,
        Multiset.sum_coe, Multiset.prod_coe, if_pos ⟨hls, fun a ha => (hl2 a ha).1⟩]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ hσ hct
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rw [hct] at hσ
      exact hc (hcoe.1 hσ)
  · intro σ _
    obtain ⟨l, hl, hle⟩ := parts_complete n n σ.cycleType
      (fun x hx => ⟨two_le_of_mem_cycleType hx, le_trans (Multiset.le_sum_of_mem hx)
        (by have := sum_cycleType_le σ; simpa using this)⟩)
      (by have := sum_cycleType_le σ; simpa using this)
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    exact ⟨l, hl, hle⟩

/-- The layer formula. -/
theorem growth_eq_layer (n d : ℕ) : growth n d = layer n d := by
  rw [growth_eq_card_cycleType, card_eq_layer]



/-! Group Q (optional): the Diameter column `D = floor(n/2)` is right. Nothing below uses it. -/

/-- The diameter of the Cayley graph of `A_n`: the largest distance from the identity to an even
permutation. -/
noncomputable def diam (n : ℕ) : ℕ :=
  sSup {k | ∃ σ : Perm (Fin n), sign σ = 1 ∧ dist n σ = k}


/-- A cycle type of an even permutation with metric `n / 2`. -/
theorem diam_witness (n : ℕ) (hn : 3 ≤ n) : ∃ μ : Multiset ℕ, (∀ a ∈ μ, 2 ≤ a) ∧ μ.sum ≤ n ∧
    (μ.sum + Multiset.card μ) % 2 = 0 ∧ (μ.map (· / 2)).sum = n / 2 := by
  by_cases h1 : n % 2 = 1
  · refine ⟨{n}, by simp; omega, by simp, by simp; omega, by simp⟩
  by_cases h0 : n % 4 = 0
  · refine ⟨Multiset.replicate (n / 2) 2, ?_, ?_, ?_, ?_⟩
    · intro a ha
      rw [Multiset.eq_of_mem_replicate ha]
    · simp; omega
    · simp; omega
    · simp
  · refine ⟨4 ::ₘ Multiset.replicate ((n - 4) / 2) 2, ?_, ?_, ?_, ?_⟩
    · intro a ha
      rcases Multiset.mem_cons.1 ha with rfl | ha
      · omega
      · rw [Multiset.eq_of_mem_replicate ha]
    · simp; omega
    · simp; omega
    · simp; omega

/-- The Diameter column of the row: for `n ≥ 2` the diameter is `D n = floor(n/2)`. Witnesses:
an `n`-cycle for odd `n`; `n/2` disjoint transpositions for `n = 0 mod 4`; a 4-cycle and `(n-4)/2`
disjoint transpositions for `n = 2 mod 4`, `n ≥ 6`; `n = 2` gives the identity only, `D 2 = 1` fails,
so the statement starts at `n = 3`. -/
theorem diam_eq (n : ℕ) (hn : 3 ≤ n) : diam n = D n := by
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨μ, hμ2, hμs, hμsg, hμm⟩ := diam_witness n hn
    obtain ⟨σ, hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n)).2
      ⟨by rw [Fintype.card_fin]; exact hμs, hμ2⟩
    have hsg : sign σ = 1 := by
      rw [sign_of_cycleType, hσ]
      exact (Nat.even_iff.2 hμsg).neg_one_pow
    refine ⟨σ, hsg, ?_⟩
    rw [dist_eq_met σ hsg]
    unfold met D
    rw [hσ, hμm]
  · rintro k ⟨σ, hσ, rfl⟩
    rw [dist_eq_met σ hσ]
    have := two_met_add_cOdd σ
    unfold D
    omega



/-! The refutations (kernel computation; proved from the groups above). -/

theorem layer_4 : layer 4 0 = 1 ∧ layer 4 1 = 8 ∧ layer 4 2 = 3 ∧ layer 4 3 = 0 := by
  decide +kernel

/-- The layers of `A_4`: `1, 8, 3`. -/
theorem growth_4 : growth 4 0 = 1 ∧ growth 4 1 = 8 ∧ growth 4 2 = 3 ∧ growth 4 3 = 0 := by
  simp only [growth_eq_layer]
  exact layer_4

/-- The printed reading at `n = 4` (even, so the mode would be `D 4 - 0 = 2`): the layer at
distance `1` is larger than the layer at distance `2`. -/
theorem printed_fails_4 : ¬ IsMode 4 (D 4 - 0) := by
  intro h
  have h1 := h 1
  have e : D 4 - 0 = 2 := rfl
  rw [e, growth_4.2.1, growth_4.2.2.1] at h1
  omega

/-- The printed reading (`a|b`: `a` for even `n`, `b` for odd `n`) is false. -/
theorem printed_refuted : ¬ PrintedReading := by
  intro h
  have h4 := h 4 le_rfl
  simp only [show (4 : ℕ) % 2 = 0 from rfl, if_true] at h4
  exact printed_fails_4 h4

theorem layer_27_12 : layer 27 12 = 2467655415831905227698575625 := by
  decide +kernel

theorem layer_27_13 : layer 27 13 = 2410306187667294268195593750 := by
  decide +kernel

/-- The layer of `A_27` at distance `12`. -/
theorem growth_27_12 : growth 27 12 = 2467655415831905227698575625 :=
  (growth_eq_layer 27 12).trans layer_27_12

/-- The layer of `A_27` at distance `13 = D 27`. -/
theorem growth_27_13 : growth 27 13 = 2410306187667294268195593750 :=
  (growth_eq_layer 27 13).trans layer_27_13

/-- The swapped reading at `n = 27` (odd, so the mode would be `D 27 - 0 = 13`): the layer at
distance `12` is larger than the layer at distance `13`. -/
theorem swapped_fails_27 : ¬ IsMode 27 (D 27 - 0) := by
  intro h
  have h1 := h 12
  have e : D 27 - 0 = 13 := rfl
  rw [e, growth_27_12, growth_27_13] at h1
  omega

/-- The swapped reading (odd `n` first) is false. -/
theorem swapped_refuted : ¬ SwappedReading := by
  intro h
  have h27 := h 27 (by norm_num)
  simp only [show (27 : ℕ) % 2 = 1 from rfl, show (1 : ℕ) ≠ 0 from one_ne_zero, if_false] at h27
  exact swapped_fails_27 h27

/-- The Mode entry `D-0|1` of row 3-cyc is false in both orders of the notation `a|b`. -/
theorem both_readings_refuted : ¬ PrintedReading ∧ ¬ SwappedReading :=
  ⟨printed_refuted, swapped_refuted⟩

end CayleyPy3Cyc
