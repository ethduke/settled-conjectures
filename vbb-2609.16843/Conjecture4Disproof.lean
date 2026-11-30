import Mathlib

/-!
# Preperiod, period and modulus of the 3-sumfree sequences `S_{1, d-1, 2d-1}`

Source: Daan van Berkel and Wieb Bosma, *On t-sumfree sequences*, arXiv:2609.16843v2
(https://arxiv.org/abs/2609.16843), Conjecture 4 in Section 1.
Credit: @ethduke

Exact statement (Conjecture 4): For every `d ≥ 3` the 3-sumfree sequence `S_{1, d-1, 2d-1}` is
ultimately periodic, and, with the exception of `d = 3` or `d = 5`, the preperiod length is
`d + 3` and the period length is `d` modulo `8d - 1`.

Definitions from Section 1 of the paper.
* Given `s_1 < s_2 < s_3`, for `n > 3` the entry `s_n` is the smallest integer exceeding `s_{n-1}`
  that is not equal to the sum of 3 different previous entries (greedy, strict 3-sumfree sequence
  `S_{s_1, s_2, s_3}`).
* `S` is called ultimately periodic when its characteristic sequence is. Equivalently, the first
  difference sequence `D_i = s_{i+1} - s_i` is ultimately periodic, and then `S` consists of `k`
  entries `a_1 < ⋯ < a_k` and all integers `b_i + j m` (`j ≥ 0`, `1 ≤ i ≤ p`). Here `k` is the
  preperiod length, `p` the period length (the same numbers as for `D`, minimal values), and the
  modulus `m` is the length of the period of the characteristic sequence.

Encoding.
* Indices start at `0`: `sumfree3 f g h 0 = f`, `… 1 = g`, `… 2 = h`, and entry `n ≥ 3` is the least
  integer above entry `n - 1` that is not the sum of the entries at three different positions
  `i < j < l < n`. The set in the `sInf` is nonempty (any integer above every such sum lies in it).
* `D n = s (n + 1) - s n`, so `D n` is the paper's `D_{n+1}` and the paper's preperiod length `k`
  is the least `k` with `D (n + p) = D n` for every `n ≥ k`.
* The period length is the least `p ≥ 1` that is an eventual period of `D`, and the preperiod
  length is the least `k` from which `D` repeats with that period.
* The modulus `m` is encoded as `s (n + p) = s n + m` for every `n ≥ k`: from the `k`-th entry on,
  each block of `p` consecutive entries is the previous block shifted by `m`. This is the
  description `b_i + j m` above.
* `Conjecture4` states the whole conjecture: ultimate periodicity for every `d ≥ 3`, and the values
  `k = d + 3`, `p = d`, `m = 8d - 1` for every `d ≥ 3` other than `3` and `5`.
-/

namespace OMA.S_arxiv_2609_16843

/-- The greedy, strict 3-sumfree sequence `S_{f,g,h}`, indexed from `0`. -/
noncomputable def sumfree3 (f g h : ℕ) : ℕ → ℕ
  | 0 => f
  | 1 => g
  | 2 => h
  | n + 3 => sInf {x : ℕ | sumfree3 f g h (n + 2) < x ∧
      ¬ ∃ i j l : Fin (n + 3), i < j ∧ j < l ∧
        sumfree3 f g h i + sumfree3 f g h j + sumfree3 f g h l = x}

/-- The first difference sequence `D`. -/
noncomputable def diff (f g h : ℕ) (n : ℕ) : ℕ :=
  sumfree3 f g h (n + 1) - sumfree3 f g h n

/-- `D` is ultimately periodic. -/
def UltimatelyPeriodic (D : ℕ → ℕ) : Prop :=
  ∃ k p : ℕ, 0 < p ∧ ∀ n, k ≤ n → D (n + p) = D n

/-- Conjecture 4 of van Berkel and Bosma, as printed. -/
def Conjecture4 : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    UltimatelyPeriodic (diff 1 (d - 1) (2 * d - 1)) ∧
    (d ≠ 3 → d ≠ 5 →
      IsLeast {p : ℕ | 0 < p ∧ ∃ k, ∀ n, k ≤ n →
        diff 1 (d - 1) (2 * d - 1) (n + p) = diff 1 (d - 1) (2 * d - 1) n} d ∧
      IsLeast {k : ℕ | ∀ n, k ≤ n →
        diff 1 (d - 1) (2 * d - 1) (n + d) = diff 1 (d - 1) (2 * d - 1) n} (d + 3) ∧
      ∀ n, d + 3 ≤ n →
        sumfree3 1 (d - 1) (2 * d - 1) (n + d) =
          sumfree3 1 (d - 1) (2 * d - 1) n + (8 * d - 1))

end OMA.S_arxiv_2609_16843

/-!
Disproof of Conjecture 4 of van Berkel and Bosma (arXiv:2609.16843v2) at `d = 4`.

For `d = 4` the sequence is `S_{1,3,7} = 1, 3, 7, 8, 9, 10, 15, 29, 35, 36, 56, 62, 63, …`.
Its first differences are `2, 4, 1, 1, 1, 5, 14, 6, 1, 20, 6, 1, …`. Under the conjecture the
difference sequence would repeat with period `4` from index `7` on (indices from `0`), so
`D 11 = D 7`. But `D 7 = 35 - 29 = 6` and `D 11 = 63 - 62 = 1`.

Plan.
1. `step`: entry `n + 3` is the least `v` above entry `n + 2` that is not a sum of three entries
   at different earlier positions.
2. `conv`: once the earlier entries are known, the three-sum condition is a bounded search over
   the list of known values, which the kernel decides.
3. `vals_eq`: the first `13` entries, by induction along the list.
-/

namespace OMA.P_arxiv_2609_16843

open OMA.S_arxiv_2609_16843

/-- A sum of the entries at three different positions below `k` of a list. -/
def IsSum3L (L : List ℕ) (k x : ℕ) : Prop :=
  ∃ l, l < k ∧ ∃ j, j < l ∧ ∃ i, i < j ∧ L.getD i 0 + L.getD j 0 + L.getD l 0 = x

instance (L : List ℕ) (k x : ℕ) : Decidable (IsSum3L L k x) := by
  unfold IsSum3L; infer_instance

lemma step (f g h n v : ℕ) (h1 : sumfree3 f g h (n + 2) < v)
    (h2 : ¬ ∃ i j l : Fin (n + 3), i < j ∧ j < l ∧
      sumfree3 f g h i + sumfree3 f g h j + sumfree3 f g h l = v)
    (h3 : ∀ x, sumfree3 f g h (n + 2) < x → x < v → ∃ i j l : Fin (n + 3), i < j ∧ j < l ∧
      sumfree3 f g h i + sumfree3 f g h j + sumfree3 f g h l = x) :
    sumfree3 f g h (n + 3) = v := by
  rw [sumfree3]
  refine le_antisymm (Nat.sInf_le ?_) (le_csInf ⟨v, ?_⟩ ?_)
  · exact ⟨h1, h2⟩
  · exact ⟨h1, h2⟩
  · rintro x ⟨hx1, hx2⟩
    by_contra hlt
    exact hx2 (h3 x hx1 (by omega))

lemma conv (s : ℕ → ℕ) (L : List ℕ) (k x : ℕ) (IH : ∀ i, i < k → s i = L.getD i 0) :
    (∃ i j l : Fin k, i < j ∧ j < l ∧ s i + s j + s l = x) ↔ IsSum3L L k x := by
  constructor
  · rintro ⟨i, j, l, hij, hjl, hs⟩
    refine ⟨l, l.isLt, j, hjl, i, hij, ?_⟩
    rw [← IH _ i.isLt, ← IH _ j.isLt, ← IH _ l.isLt]
    exact hs
  · rintro ⟨l, hl, j, hjl, i, hij, hs⟩
    refine ⟨⟨i, by omega⟩, ⟨j, by omega⟩, ⟨l, hl⟩, hij, hjl, ?_⟩
    simp only
    rw [IH _ (by omega), IH _ (by omega), IH _ hl]
    exact hs

/-- The first `13` entries of `S_{1,3,7}`. -/
def vals : List ℕ := [1, 3, 7, 8, 9, 10, 15, 29, 35, 36, 56, 62, 63]

/-- The greedy rule holds along `vals` (a finite check). -/
theorem vals_greedy : ∀ n, n < 10 →
    vals.getD (n + 2) 0 < vals.getD (n + 3) 0 ∧
    ¬ IsSum3L vals (n + 3) (vals.getD (n + 3) 0) ∧
    ∀ x, x < vals.getD (n + 3) 0 → vals.getD (n + 2) 0 < x → IsSum3L vals (n + 3) x := by
  decide +kernel

theorem vals_eq : ∀ m, m < 13 → sumfree3 1 3 7 m = vals.getD m 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro hm
    match m, hm with
    | 0, _ => rw [sumfree3]; rfl
    | 1, _ => rw [sumfree3]; rfl
    | 2, _ => rw [sumfree3]; rfl
    | n + 3, hm =>
      have IH' : ∀ i, i < n + 3 → sumfree3 1 3 7 i = vals.getD i 0 :=
        fun i hi => IH i hi (by omega)
      obtain ⟨g1, g2, g3⟩ := vals_greedy n (by omega)
      apply step
      · rw [IH' (n + 2) (by omega)]; exact g1
      · rw [conv _ vals _ _ IH']; exact g2
      · intro x hx1 hx2
        rw [conv _ vals _ _ IH']
        rw [IH' (n + 2) (by omega)] at hx1
        exact g3 x hx2 hx1

theorem conjecture4_false : ¬ Conjecture4 := by
  intro h
  unfold Conjecture4 at h
  obtain ⟨_, hk, _⟩ := (h 4 (by norm_num)).2 (by norm_num) (by norm_num)
  have h7 := hk.1 7 le_rfl
  norm_num [diff] at h7
  rw [vals_eq 12 (by norm_num), vals_eq 11 (by norm_num), vals_eq 8 (by norm_num),
    vals_eq 7 (by norm_num)] at h7
  revert h7
  decide

end OMA.P_arxiv_2609_16843
