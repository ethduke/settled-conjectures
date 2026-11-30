import Mathlib

/-!
# Periods of the 0-additive sequences with bases `{1, k}` and `{2, k}`

A strictly increasing sequence is 0-additive with base `{a, b}` (Queneau; equivalently the greedy,
strict 2-sumfree sequence `S_{a,b}` of van Berkel and Bosma, arXiv:2609.18522) when `a_1 = a`,
`a_2 = b` and, for `n > 2`, `a_n` is the least integer exceeding `a_{n-1}` that is not a sum
`a_i + a_j` with `i < j < n`. It is regular when its first differences are ultimately periodic, and
its period is the least period of the first differences.

Queneau's formulas (as quoted in https://mathoverflow.net/questions/470827 and confirmed by the
conjectured table of van Berkel–Bosma, Conjecture 5 of arXiv:2609.18522):
* `P0(1, k) = 1` for odd `k` and `k = 2`, `4` for `k = 4`, `3` for `k = 6`, `k + 3` for even `k ≥ 8`;
* `P0(2, k) = 2` for `k = 3, 8`, `1` for `k = 4`, `k` for `5 ≤ k ≡ 1 (mod 4)`, `k + 1` for
  `6 ≤ k ≡ 2 (mod 4)`, `(3k + 3)/4` for `7 ≤ k ≡ 3 (mod 4)`, `3k/4` for `12 ≤ k ≡ 0 (mod 4)`.

Indices start at `0`.
-/

namespace Queneau

/-- The greedy strict 2-sumfree sequence with base `{a, b}`, indexed from `0`. -/
noncomputable def sumfree2 (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | n + 2 => sInf {x : ℕ | sumfree2 a b (n + 1) < x ∧
      ¬ ∃ i j : Fin (n + 2), i < j ∧ sumfree2 a b i + sumfree2 a b j = x}

/-- First differences. -/
noncomputable def diff2 (a b : ℕ) (n : ℕ) : ℕ := sumfree2 a b (n + 1) - sumfree2 a b n

/-- The period: the least `p ≥ 1` that is an eventual period of the first differences. -/
def HasPeriod (D : ℕ → ℕ) (p : ℕ) : Prop :=
  IsLeast {q : ℕ | 0 < q ∧ ∃ K, ∀ n, K ≤ n → D (n + q) = D n} p

/-- Queneau's formula for base `{1, k}`. -/
def P01 (k : ℕ) : ℕ :=
  if k % 2 = 1 ∨ k = 2 then 1 else if k = 4 then 4 else if k = 6 then 3 else k + 3

/-- Queneau's formula for base `{2, k}`. -/
def P02 (k : ℕ) : ℕ :=
  if k = 3 ∨ k = 8 then 2 else if k = 4 then 1 else
  if k % 4 = 1 then k else if k % 4 = 2 then k + 1 else if k % 4 = 3 then (3 * k + 3) / 4
  else 3 * k / 4

/-- Queneau's period formula for base `{1, k}`. -/
def Queneau1 : Prop := ∀ k : ℕ, 2 ≤ k → HasPeriod (diff2 1 k) (P01 k)

/-- Queneau's period formula for base `{2, k}`. -/
def Queneau2 : Prop := ∀ k : ℕ, 3 ≤ k → HasPeriod (diff2 2 k) (P02 k)

end Queneau
