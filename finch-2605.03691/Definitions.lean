import Mathlib

/-!
# Definitions for Finch, *Small Matrices with Small Inverses: Unimodular Zerofree Cases*

Source: Steven Finch, arXiv:2605.03691v4 (https://arxiv.org/abs/2605.03691).

An `n × n` integer matrix `M` with determinant `±1` is unimodular; its inverse `M⁻¹` is again an
integer matrix. `α = ‖M‖` and `β = ‖M⁻¹‖` are the largest absolute values of an entry of `M` and of
`M⁻¹`. `M` is zerofree if no entry of `M` and no entry of `M⁻¹` is zero. A matrix is tied to
`α = a` and `β = b` when its `α` is `a` and its `β` is `b`.

Encoding. A unimodular integer matrix and its inverse are encoded as a pair `M, N` of integer
matrices with `M * N = 1`. (Over `ℤ`, `M * N = 1` forces `det M = ±1` and `N = M⁻¹`; conversely the
inverse of a unimodular integer matrix is an integer matrix.)
-/

namespace Finch2605

/-- The largest absolute value of an entry of `M` is `a`. -/
def MaxAbs {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (a : ℤ) : Prop :=
  (∀ i j, |M i j| ≤ a) ∧ ∃ i j, |M i j| = a

/-- A unimodular zerofree matrix `M` with inverse `N`, tied to `α = a` and `β = b`. -/
def Tied (n : ℕ) (a b : ℤ) : Prop :=
  ∃ M N : Matrix (Fin n) (Fin n) ℤ, M * N = 1 ∧ (∀ i j, M i j ≠ 0 ∧ N i j ≠ 0) ∧
    MaxAbs M a ∧ MaxAbs N b

/-- Conjecture 1: no `3 × 3` matrices are tied to `α = 2` and `2 ≤ β ≤ 4`. -/
def Conjecture1 : Prop := ∀ b : ℤ, 2 ≤ b → b ≤ 4 → ¬ Tied 3 2 b

/-- Conjecture 2: no `4 × 4` matrices are tied to `α = 2` and `β = 3`. -/
def Conjecture2 : Prop := ¬ Tied 4 2 3

/-- Conjecture 3: no `5 × 5` matrices are tied to `α = β = 2`. -/
def Conjecture3 : Prop := ¬ Tied 5 2 2

/-- Conjecture 4: no `6 × 6` matrices are tied to `α = β = 3`. -/
def Conjecture4 : Prop := ¬ Tied 6 3 3

end Finch2605
