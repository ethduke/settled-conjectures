import Mathlib

/-!
Disproof of Conjecture 4 of Finch, arXiv:2605.03691v4: a `6 × 6` unimodular zerofree matrix
tied to `α = β = 3`. (Definitions repeated from `Definitions.lean` so that the file stands alone.)
-/

namespace Finch2605

def MaxAbs {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (a : ℤ) : Prop :=
  (∀ i j, |M i j| ≤ a) ∧ ∃ i j, |M i j| = a

def Tied (n : ℕ) (a b : ℤ) : Prop :=
  ∃ M N : Matrix (Fin n) (Fin n) ℤ, M * N = 1 ∧ (∀ i j, M i j ≠ 0 ∧ N i j ≠ 0) ∧
    MaxAbs M a ∧ MaxAbs N b

def Conjecture4 : Prop := ¬ Tied 6 3 3

/-- The witness `M`. -/
def M6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-1, 2, 2, 3, 1, 1; -1, -3, -2, -3, -2, 2; -3, 1, 3, 2, -2, 3;
     -1, -1, 1, -1, -3, 1; -1, -3, -3, -3, -1, 2; 2, 2, 2, 2, 1, -3]

/-- Its inverse. -/
def N6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![3, 2, -3, 2, -3, -2; 1, -1, -2, 2, -2, -3; -2, 3, 2, -3, -2, 1;
     2, -2, -1, 2, 3, 1; -2, 2, 2, -3, -1, 1; 2, 2, -2, 1, -3, -2]

theorem M6_mul_N6 : M6 * N6 = 1 := by
  decide +kernel

theorem zerofree6 : ∀ i j, M6 i j ≠ 0 ∧ N6 i j ≠ 0 := by
  have h : ∀ i j, 0 < |M6 i j| ∧ 0 < |N6 i j| := by decide +kernel
  exact fun i j => ⟨abs_pos.mp (h i j).1, abs_pos.mp (h i j).2⟩

theorem maxM6 : MaxAbs M6 3 := ⟨by decide +kernel, 0, 3, by decide +kernel⟩

theorem maxN6 : MaxAbs N6 3 := ⟨by decide +kernel, 0, 0, by decide +kernel⟩

theorem conjecture4_false : ¬ Conjecture4 := fun h =>
  h ⟨M6, N6, M6_mul_N6, zerofree6, maxM6, maxN6⟩

end Finch2605
