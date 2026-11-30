import Mathlib

/-!
Finch, *n-th Roots of n-th Powers*, arXiv:2602.17719v8, Addendum I: after the 9 x 9 example
(where the least value of the largest absolute entry of the concatenation `(M M⁻¹)` is 3), the
paper says that the 10 x 10 case remains open. We settle it: the least value is 2.

Definitions (Section 2 of the paper): an integer matrix `M` with determinant `±1` is unimodular, and
it is zerofree if no entry of `M` and no entry of `M⁻¹` is zero. A unimodular zerofree `n x n` matrix
is minimal when the largest absolute entry of `(M M⁻¹)` is as small as possible. Encoding: `M` and
its inverse are a pair of integer matrices with `M * N = 1`.

Lower bound (Proposition 0 of Finch, arXiv:2605.03691, with proof): if every entry of `M` is `±1` then `M` is the
all-ones matrix mod 2, whose determinant is 0, contradicting `det M * det N = 1`.
Upper bound: an explicit pair found by a computer search, checked here by the kernel.
-/

namespace Finch2602

/-- The largest absolute entry of the concatenation `(M N)` is `c`. -/
def ConcatMax {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℤ) (c : ℤ) : Prop :=
  (∀ i j, |M i j| ≤ c ∧ |N i j| ≤ c) ∧ ∃ i j, |M i j| = c ∨ |N i j| = c

/-- The values of the largest absolute entry of `(M M⁻¹)` over unimodular zerofree `n x n` `M`. -/
def Values (n : ℕ) : Set ℤ :=
  {c | ∃ M N : Matrix (Fin n) (Fin n) ℤ, M * N = 1 ∧ (∀ i j, M i j ≠ 0 ∧ N i j ≠ 0) ∧
    ConcatMax M N c}

/-- The 10 x 10 case: the least value is 2. -/
def TenByTen : Prop := IsLeast (Values 10) 2

def M10 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![2, -2, -2, -1, -1, 1, -1, 2, -1, 2;
     1, -1, -1, -1, -1, 1, -1, 2, -1, 1;
     -1, 1, 1, 2, 1, -2, -1, -1, -2, -1;
     -2, 1, 1, -2, -2, -1, -2, -2, -1, -1;
     2, -1, -2, 1, 2, 1, 2, 1, 2, 1;
     -1, 1, 1, 1, 1, -2, 2, -1, 1, -2;
     1, -1, -1, -2, -2, 2, -2, 1, -1, 2;
     -1, 1, 1, 1, 1, -1, 2, -1, 1, -1;
     -1, 1, 1, 2, 1, -1, -2, -1, -2, -1;
     1, -1, -2, -2, -1, 1, -2, 1, -1, 1]

def N10 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-1, -2, 1, -2, -1, 2, 2, -2, -1, 1;
     -2, 2, 2, 1, 2, 1, 2, -1, -1, -1;
     -1, -2, 1, -2, -2, -1, -1, -2, -2, 1;
     1, 2, -1, 2, 2, 1, 1, 1, 2, -2;
     -1, -2, 1, -2, -2, -2, -2, -1, -2, 2;
     1, -1, -2, -1, -1, 1, 1, 2, 2, 1;
     1, -1, -1, -1, -1, 1, 1, 2, 1, 1;
     -1, 2, 1, 1, 1, -1, -1, -1, -1, -1;
     -1, 2, 1, 2, 2, -1, -1, -2, -1, -2;
     -1, 1, 2, 1, 1, -2, -1, -1, -2, -1]

theorem M10_mul_N10 : M10 * N10 = 1 := by
  decide +kernel

theorem two_mem : (2 : ℤ) ∈ Values 10 := by
  refine ⟨M10, N10, M10_mul_N10, ?_, ?_, 0, 0, Or.inl ?_⟩
  · have h : ∀ i j, 0 < |M10 i j| ∧ 0 < |N10 i j| := by decide +kernel
    exact fun i j => ⟨abs_pos.mp (h i j).1, abs_pos.mp (h i j).2⟩
  · decide +kernel
  · decide +kernel

/-- Proposition 0 of Finch, arXiv:2605.03691: for `n ≥ 2` some entry of `M` has absolute value at least 2. -/
theorem lower {n : ℕ} (hn : 2 ≤ n) (M N : Matrix (Fin n) (Fin n) ℤ) (hMN : M * N = 1)
    (hz : ∀ i j, M i j ≠ 0) (hle : ∀ i j, |M i j| ≤ 1) : False := by
  have hodd : ∀ i j, ((M i j : ℤ) : ZMod 2) = 1 := by
    intro i j
    have h1 := hle i j
    have h2 := hz i j
    rcases abs_le.mp h1 with ⟨ha, hb⟩
    have : M i j = 1 ∨ M i j = -1 := by omega
    rcases this with h | h <;> rw [h] <;> decide
  have hmap : (Int.castRingHom (ZMod 2)).mapMatrix M = Matrix.of (fun _ _ => 1) := by
    ext i j
    simp [hodd i j]
  have hdet0 : ((Int.castRingHom (ZMod 2)).mapMatrix M).det = 0 := by
    rw [hmap]
    apply Matrix.det_zero_of_row_eq (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    · simp
    · rfl
  have hdet : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
  have h2 : ((M.det * N.det : ℤ) : ZMod 2) = 1 := by rw [hdet]; simp
  have hc : ((M.det : ℤ) : ZMod 2) = ((Int.castRingHom (ZMod 2)).mapMatrix M).det := by
    rw [← RingHom.map_det]; rfl
  rw [Int.cast_mul, hc, hdet0, zero_mul] at h2
  exact zero_ne_one h2

theorem tenByTen : TenByTen := by
  refine ⟨two_mem, ?_⟩
  rintro c ⟨M, N, hMN, hz, ⟨hle, i, j, hij⟩⟩
  by_contra hc
  have hc' : c ≤ 1 := by omega
  exact lower (by norm_num) M N hMN (fun i j => (hz i j).1)
    (fun i j => le_trans (hle i j).1 hc')

end Finch2602
