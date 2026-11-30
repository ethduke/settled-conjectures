import Mathlib

/-!
Conjecture 12 of arXiv 2603.22195v1 (CayleyPy-4), section Consecutive-(k)-cycles, subsection
Quasi-polynomials for diameters, Cayley graphs. Refutation of items 4 and 5 at k = 3.

Setting (from the paper). Fix k. For n > k the generators of S_n are the consecutive cycles
(i, i+1, ..., i+k-1) for i = 0, ..., n-k (indices are not wrapped), together with their inverses
(the inverse-closed case). D_k(n) is the diameter of the resulting Cayley graph, and the last
layer is the set of group elements at distance D_k(n) from the identity. The conjecture has five
items; item 1 says that all of them are valid for n ≥ 2k. Items 4 and 5 read, in paraphrase:

4. The last layer always contains either the full reversal R = (n-1, n-2, ..., 1, 0) or its
   modified form with one adjacent inversion, R' = R ∘ (i, i+1).
5. The alternation between R and R' in the last layers has period T = k - 1: the sequence S(n),
   equal to R or R' according to whether the last layer contains R or R', is periodic with
   period k - 1.

Formalization.
* `cyc k n i h` is the cycle (i, i+1, ..., i+k-1) in `Perm (Fin n)`, built as `List.formPerm` of
  the list [i, i+1, ..., i+k-1], so it sends i to i+1, ..., i+k-2 to i+k-1 and i+k-1 to i. It is
  defined for i + k ≤ n, that is i = 0, ..., n-k. `gens k n` is the set of these cycles and their
  inverses.
* `IsWord k n w σ`: all letters of the list `w` are generators and their product is `σ`.
  `Reachable k n σ` means some word gives `σ`; `dist k n σ` is the least length of such a word
  (the distance from the identity in the Cayley graph); `lastLayer k n` is the set of reachable
  `σ` whose distance is maximal among reachable elements. It is nonempty (`lastLayer_nonempty`).
* `rev n` is `Fin.revPerm`, the map j ↦ n-1-j, whose list of values is R = (n-1, ..., 1, 0).
  R' is any `rev n * swap a b` with `b = a + 1` (the paper leaves i free, so it is quantified).
* `ContainsR k n`: R lies in the last layer. `ContainsR' k n`: some R' lies in the last layer.
* `Item4 k n` is `ContainsR k n ∨ ContainsR' k n`.
* `Item5 k` reads S(n) = R as the last layer contains R: for all n ≥ 2k,
  `ContainsR k n ↔ ContainsR k (n + (k - 1))`. `Item5' k` is the same with R' in place of R.
  `Item5Weak k` is the weakest reading: some choice S(n) ∈ {R, R'} (a `Bool`, `true` for R), made
  for every n ≥ 2k among the shapes actually present in the last layer, is (k-1)-periodic on
  n ≥ 2k. Item 4 together with `Item5` or `Item5'` implies `Item5Weak`.
* `Conjecture12Items45`: for every k ≥ 2, item 4 holds for all n ≥ 2k and `Item5 k` holds.
  `Conjecture12Items45'` is the same with `Item5'`.

Main results.
* `sign_eq_one_of_reachable`: for k = 3 every reachable element is even (each 3-cycle is even).
* `sign_rev`: the sign of R is 1 if n % 4 is 0 or 1, and -1 otherwise; R' has the opposite sign.
* `not_item5Weak_three`: `Item5Weak 3` fails (n = 8 forces R, period 2 then forces R at n = 10,
  which is odd). Hence `conjecture12_false : ¬ Conjecture12Items45` and `conjecture12_false'`.
* `forced_choice_three`: for k = 3 and n ≥ 6, any admissible choice has S(n) = R exactly when
  n % 4 is 0 or 1, so `period_two_fails_three`: S(n + 2) ≠ S(n) for every n ≥ 6 with
  n % 4 = 0, and `items45_fail_mod_four`: item 4 at such an n is incompatible with
  `ContainsR 3 n ↔ ContainsR 3 (n + 2)`.
No breadth-first search is used: only the parity of the permutations matters.
-/

namespace CayleyPy4Conj12

open Equiv Equiv.Perm

/-! Generators, words, distance and the last layer -/

/-- The consecutive cycle (i, i+1, ..., i+k-1) of `Fin n`, defined when `i + k ≤ n`. -/
def cyc (k n i : ℕ) (h : i + k ≤ n) : Perm (Fin n) :=
  (List.ofFn (fun j : Fin k => (⟨i + j.val, by omega⟩ : Fin n))).formPerm

/-- The generating set: the consecutive k-cycles, i = 0, ..., n-k, and their inverses. -/
def gens (k n : ℕ) : Set (Perm (Fin n)) :=
  {g | ∃ i, ∃ h : i + k ≤ n, g = cyc k n i h ∨ g = (cyc k n i h)⁻¹}

/-- `w` is a word in the generators whose product is `σ`. -/
def IsWord (k n : ℕ) (w : List (Perm (Fin n))) (σ : Perm (Fin n)) : Prop :=
  (∀ g ∈ w, g ∈ gens k n) ∧ w.prod = σ

/-- `σ` is a vertex of the connected component of the identity in the Cayley graph. -/
def Reachable (k n : ℕ) (σ : Perm (Fin n)) : Prop :=
  ∃ w, IsWord k n w σ

/-- The distance from the identity: the least length of a word whose product is `σ`. -/
noncomputable def dist (k n : ℕ) (σ : Perm (Fin n)) : ℕ :=
  sInf {m | ∃ w, IsWord k n w σ ∧ w.length = m}

/-- The last layer: reachable elements whose distance is maximal among reachable elements. -/
def lastLayer (k n : ℕ) : Set (Perm (Fin n)) :=
  {σ | Reachable k n σ ∧ ∀ τ, Reachable k n τ → dist k n τ ≤ dist k n σ}

/-- The full reversal R = (n-1, n-2, ..., 1, 0), that is j ↦ n-1-j. -/
def rev (n : ℕ) : Perm (Fin n) := Fin.revPerm

/-- The last layer contains R. -/
def ContainsR (k n : ℕ) : Prop := rev n ∈ lastLayer k n

/-- The last layer contains some R' = R ∘ (i, i+1). -/
def ContainsR' (k n : ℕ) : Prop :=
  ∃ a b : Fin n, b.val = a.val + 1 ∧ rev n * swap a b ∈ lastLayer k n

/-! The two items -/

/-- Item 4 at `(k, n)`. -/
def Item4 (k n : ℕ) : Prop := ContainsR k n ∨ ContainsR' k n

/-- Item 5, with S(n) = R meaning that the last layer contains R; period k - 1 on n ≥ 2k. -/
def Item5 (k : ℕ) : Prop :=
  ∀ n, 2 * k ≤ n → (ContainsR k n ↔ ContainsR k (n + (k - 1)))

/-- Item 5, with S(n) = R' meaning that the last layer contains some R'. -/
def Item5' (k : ℕ) : Prop :=
  ∀ n, 2 * k ≤ n → (ContainsR' k n ↔ ContainsR' k (n + (k - 1)))

/-- The weakest reading of item 5: some admissible choice of S(n) (`true` for R, `false` for R')
is (k-1)-periodic on n ≥ 2k. -/
def Item5Weak (k : ℕ) : Prop :=
  ∃ S : ℕ → Bool,
    (∀ n, 2 * k ≤ n → (S n = true → ContainsR k n) ∧ (S n = false → ContainsR' k n)) ∧
    ∀ n, 2 * k ≤ n → S (n + (k - 1)) = S n

/-- Items 4 and 5 of Conjecture 12, over the range n ≥ 2k given by item 1, for every k ≥ 2. -/
def Conjecture12Items45 : Prop :=
  ∀ k, 2 ≤ k → (∀ n, 2 * k ≤ n → Item4 k n) ∧ Item5 k

/-- The same with the R' reading of item 5. -/
def Conjecture12Items45' : Prop :=
  ∀ k, 2 ≤ k → (∀ n, 2 * k ≤ n → Item4 k n) ∧ Item5' k

/-! Sanity checks on the definitions -/

theorem cyc_three (n i : ℕ) (h : i + 3 ≤ n) :
    cyc 3 n i h =
      swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ * swap ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ := by
  simp [cyc, List.ofFn_succ, List.formPerm_cons_cons]

/-- The 3-cycle (i, i+1, i+2) sends i to i+1, i+1 to i+2 and i+2 to i. -/
theorem cyc_three_apply (n i : ℕ) (h : i + 3 ≤ n) :
    cyc 3 n i h ⟨i, by omega⟩ = ⟨i + 1, by omega⟩ ∧
    cyc 3 n i h ⟨i + 1, by omega⟩ = ⟨i + 2, by omega⟩ ∧
    cyc 3 n i h ⟨i + 2, by omega⟩ = ⟨i, by omega⟩ := by
  simp [cyc_three, swap_apply_def, Fin.ext_iff]

theorem lastLayer_nonempty (k n : ℕ) : (lastLayer k n).Nonempty := by
  classical
  have h1 : Reachable k n 1 := ⟨[], by simp [IsWord]⟩
  obtain ⟨σ, hσ, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (Reachable k n))
    (dist k n) ⟨1, by simpa using h1⟩
  exact ⟨σ, (Finset.mem_filter.1 hσ).2, fun τ hτ => hmax τ (by simpa using hτ)⟩

/-! Parity -/

theorem sign_cyc_three (n i : ℕ) (h : i + 3 ≤ n) : sign (cyc 3 n i h) = 1 := by
  rw [cyc_three, map_mul, sign_swap (by simp [Fin.ext_iff]), sign_swap (by simp [Fin.ext_iff])]
  decide

/-- For k = 3 every reachable element is an even permutation. -/
theorem sign_eq_one_of_reachable {n : ℕ} {σ : Perm (Fin n)} (hσ : Reachable 3 n σ) :
    sign σ = 1 := by
  obtain ⟨w, hw, rfl⟩ := hσ
  rw [map_list_prod]
  apply List.prod_eq_one
  intro x hx
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
  obtain ⟨i, hi, rfl | rfl⟩ := hw g hg
  · exact sign_cyc_three n i hi
  · rw [sign_inv]
    exact sign_cyc_three n i hi

theorem sign_eq_one_of_mem_lastLayer {n : ℕ} {σ : Perm (Fin n)} (hσ : σ ∈ lastLayer 3 n) :
    sign σ = 1 :=
  sign_eq_one_of_reachable hσ.1

theorem finRotate_mul_rev (n : ℕ) :
    finRotate (n + 1) * rev (n + 1) = decomposeFin.symm (0, rev n) := by
  ext x
  refine Fin.cases ?_ (fun y => ?_) x
  · simp [rev]
  · simp [rev, Fin.rev_succ]

theorem sign_rev_succ (n : ℕ) : sign (rev (n + 1)) = (-1) ^ n * sign (rev n) := by
  have h := congrArg sign (finRotate_mul_rev n)
  rw [map_mul, decomposeFin.symm_sign, sign_finRotate] at h
  simp at h
  rw [← h, ← mul_assoc, Int.units_mul_self, one_mul]

theorem sign_rev_add_two (n : ℕ) : sign (rev (n + 2)) = -sign (rev n) := by
  rw [sign_rev_succ, sign_rev_succ, ← mul_assoc, ← pow_add]
  have h : Odd (n + 1 + n) := ⟨n, by ring⟩
  rw [h.neg_one_pow, neg_one_mul]

/-- The sign of the reversal R of n points. -/
theorem sign_rev : ∀ n, sign (rev n) = if n % 4 = 0 ∨ n % 4 = 1 then 1 else -1
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    rw [sign_rev_add_two, sign_rev n]
    by_cases h : n % 4 = 0 ∨ n % 4 = 1
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega), neg_neg]

/-- R' = R ∘ (a, a+1) has the sign opposite to R. -/
theorem sign_rev_mul_swap {n : ℕ} (a b : Fin n) (hab : b.val = a.val + 1) :
    sign (rev n * swap a b) = -sign (rev n) := by
  rw [map_mul, sign_swap (by rintro rfl; omega), mul_neg_one]

theorem not_containsR_three {n : ℕ} (hn : n % 4 = 2 ∨ n % 4 = 3) : ¬ ContainsR 3 n := by
  intro hR
  have h1 := sign_eq_one_of_mem_lastLayer hR
  rw [sign_rev, if_neg (by omega)] at h1
  exact absurd h1 (by decide)

theorem not_containsR'_three {n : ℕ} (hn : n % 4 = 0 ∨ n % 4 = 1) : ¬ ContainsR' 3 n := by
  rintro ⟨a, b, hab, hmem⟩
  have h1 := sign_eq_one_of_mem_lastLayer hmem
  rw [sign_rev_mul_swap a b hab, sign_rev, if_pos hn] at h1
  exact absurd h1 (by decide)

/-! The refutation -/

/-- The weakest reading of item 5 already fails for k = 3. -/
theorem not_item5Weak_three : ¬ Item5Weak 3 := by
  rintro ⟨S, hS, hper⟩
  cases h8 : S 8 with
  | false => exact not_containsR'_three (n := 8) (by decide) ((hS 8 (by decide)).2 h8)
  | true =>
    have h10 : S 10 = true := (hper 8 (by decide)).trans h8
    exact not_containsR_three (n := 10) (by decide) ((hS 10 (by decide)).1 h10)

theorem item5Weak_of_item4_item5 {k : ℕ} (h4 : ∀ n, 2 * k ≤ n → Item4 k n) (h5 : Item5 k) :
    Item5Weak k := by
  classical
  refine ⟨fun n => decide (ContainsR k n), fun n hn => ⟨fun h => ?_, fun h => ?_⟩,
    fun n hn => ?_⟩
  · simpa using h
  · have hR : ¬ ContainsR k n := by simpa using h
    exact (h4 n hn).resolve_left hR
  · simp only [decide_eq_decide]
    exact (h5 n hn).symm

theorem item5Weak_of_item4_item5' {k : ℕ} (h4 : ∀ n, 2 * k ≤ n → Item4 k n)
    (h5 : Item5' k) :
    Item5Weak k := by
  classical
  refine ⟨fun n => !decide (ContainsR' k n), fun n hn => ⟨fun h => ?_, fun h => ?_⟩,
    fun n hn => ?_⟩
  · have hR' : ¬ ContainsR' k n := by simpa using h
    exact (h4 n hn).resolve_right hR'
  · simpa using h
  · simp only [Bool.not_inj_iff, decide_eq_decide]
    exact (h5 n hn).symm

/-- Items 4 and 5 cannot both hold for k = 3. -/
theorem items45_false_three : ¬ ((∀ n, 2 * 3 ≤ n → Item4 3 n) ∧ Item5 3) := fun h =>
  not_item5Weak_three (item5Weak_of_item4_item5 h.1 h.2)

theorem items45_false_three' : ¬ ((∀ n, 2 * 3 ≤ n → Item4 3 n) ∧ Item5' 3) := fun h =>
  not_item5Weak_three (item5Weak_of_item4_item5' h.1 h.2)

/-- Conjecture 12 (items 4 and 5) is false as printed. -/
theorem conjecture12_false : ¬ Conjecture12Items45 := fun h =>
  items45_false_three (h 3 (by decide))

theorem conjecture12_false' : ¬ Conjecture12Items45' := fun h =>
  items45_false_three' (h 3 (by decide))

/-! The k = 3 picture for every n: the shape in the last layer has period 4, not 2 -/

/-- For k = 3, an admissible choice S(n) is R exactly when n % 4 is 0 or 1. -/
theorem forced_choice_three (S : ℕ → Bool)
    (hS : ∀ n, 2 * 3 ≤ n →
      (S n = true → ContainsR 3 n) ∧ (S n = false → ContainsR' 3 n))
    (n : ℕ) (hn : 2 * 3 ≤ n) : S n = true ↔ n % 4 = 0 ∨ n % 4 = 1 := by
  constructor
  · intro h
    by_contra h'
    exact not_containsR_three (by omega) ((hS n hn).1 h)
  · intro h
    cases hs : S n with
    | false => exact absurd ((hS n hn).2 hs) (not_containsR'_three h)
    | true => rfl

/-- For k = 3, period 2 fails at every n ≥ 6 with n % 4 = 0. -/
theorem period_two_fails_three (S : ℕ → Bool)
    (hS : ∀ n, 2 * 3 ≤ n →
      (S n = true → ContainsR 3 n) ∧ (S n = false → ContainsR' 3 n))
    (n : ℕ) (hn : 2 * 3 ≤ n) (h4 : n % 4 = 0) : S (n + 2) ≠ S n := by
  have a := (forced_choice_three S hS n hn).2 (Or.inl h4)
  have b := forced_choice_three S hS (n + 2) (by omega)
  intro h
  rw [h] at b
  have := b.1 a
  omega

/-- For k = 3 and every n ≥ 6 with n % 4 = 0, item 4 at n and period 2 at n are incompatible. -/
theorem items45_fail_mod_four (n : ℕ) (h4 : n % 4 = 0) (hI : Item4 3 n) :
    ¬ (ContainsR 3 n ↔ ContainsR 3 (n + 2)) := by
  intro h
  have hR : ContainsR 3 n := hI.resolve_right (not_containsR'_three (Or.inl h4))
  exact not_containsR_three (n := n + 2) (by omega) (h.1 hR)

end CayleyPy4Conj12
