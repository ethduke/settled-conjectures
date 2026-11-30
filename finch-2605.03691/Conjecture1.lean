import Mathlib

/-!
Proof of Conjecture 1 of Finch, arXiv:2605.03691v4 (Sec. Cases When n=3): no `3 × 3` unimodular
zerofree integer matrix is tied to `α = 2` and `2 ≤ β ≤ 4`. (Definitions repeated from
`Definitions.lean` so that the file stands alone.)

Outline. If `M * N = 1` then `det M * det N = 1`, so `det M = ±1`, and
`adjugate M = adjugate M * (M * N) = det M • N`. Hence every entry of `adjugate M` is nonzero with
absolute value at most `β ≤ 4`, and every entry of `M` lies in `{1, 2, -1, -2}`. Replacing
`M, N` by `D * M * E, E * N * D` for diagonal sign matrices `D, E` keeps `M * N = 1` and all
absolute values, and makes the first row and the first column of `M` positive. A kernel-checked
enumeration of the remaining `2 ^ 5 * 4 ^ 4 = 8192` matrices shows that none has determinant `±1`
and all nine cofactors nonzero of absolute value at most `4`. (In fact the largest cofactor of
every `3 × 3` unimodular zerofree matrix with entries in `{1, 2, -1, -2}` has absolute value `5`.)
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

/-! ### The finite check -/

/-- The possible entries of `M`: nonzero integers of absolute value at most `2`. -/
def vals : List ℤ := [1, 2, -1, -2]

/-- The possible entries of the first row and the first column of a normalized `M`. -/
def pos : List ℤ := [1, 2]

/-- `y` is nonzero with `|y| ≤ 4`. -/
def sm (y : ℤ) : Bool := decide (y ≠ 0 ∧ -4 ≤ y ∧ y ≤ 4)

/-- The matrix `!![a, b, c; d, e, f; g, h, i]` has determinant `±1` and all nine entries of its
adjugate are nonzero of absolute value at most `4` (formulas of `Matrix.det_fin_three` and
`Matrix.adjugate_fin_three`). -/
def bad (a b c d e f g h i : ℤ) : Bool :=
  (a * e * i - a * f * h - b * d * i + b * f * g + c * d * h - c * e * g == 1 ||
    a * e * i - a * f * h - b * d * i + b * f * g + c * d * h - c * e * g == -1) &&
  sm (e * i - f * h) && sm (-(b * i) + c * h) && sm (b * f - c * e) &&
  sm (-(d * i) + f * g) && sm (a * i - c * g) && sm (-(a * f) + c * d) &&
  sm (d * h - e * g) && sm (-(a * h) + b * g) && sm (a * e - b * d)

/-- No normalized matrix (first row and first column in `pos`, other entries in `vals`) is
`bad`. -/
def chkAll : Bool :=
  pos.all fun a => pos.all fun b => pos.all fun c =>
  pos.all fun d => vals.all fun e => vals.all fun f =>
  pos.all fun g => vals.all fun h => vals.all fun i =>
  !bad a b c d e f g h i

theorem chkAll_eq : chkAll = true := by decide +kernel

theorem bad_false {a b c d e f g h i : ℤ} (ha : a ∈ pos) (hb : b ∈ pos) (hc : c ∈ pos)
    (hd : d ∈ pos) (he : e ∈ vals) (hf : f ∈ vals) (hg : g ∈ pos) (hh : h ∈ vals)
    (hi : i ∈ vals) : bad a b c d e f g h i = false := by
  have H := chkAll_eq
  simp only [chkAll, List.all_eq_true] at H
  simpa using H a ha b hb c hc d hd e he f hf g hg h hh i hi

/-! ### From `M * N = 1` to the finite check -/

theorem mem_vals {x : ℤ} (h0 : x ≠ 0) (h2 : |x| ≤ 2) : x ∈ vals := by
  rw [abs_le] at h2
  simp only [vals, List.mem_cons, List.mem_nil_iff, or_false]
  omega

theorem mem_pos {x : ℤ} (h0 : 0 < x) (h2 : |x| ≤ 2) : x ∈ pos := by
  rw [abs_le] at h2
  simp only [pos, List.mem_cons, List.mem_nil_iff, or_false]
  omega

theorem sm_of {x y d : ℤ} (hd : d = 1 ∨ d = -1) (hx : x = d * y) (h0 : y ≠ 0)
    (h4 : |y| ≤ 4) : sm x = true := by
  rw [abs_le] at h4
  simp only [sm, decide_eq_true_eq]
  rcases hd with rfl | rfl <;> subst hx <;> omega

/-- If `M * N = 1` and every entry of `N` is nonzero of absolute value at most `4`, then `M` is
`bad`. -/
theorem bad_true (M N : Matrix (Fin 3) (Fin 3) ℤ) (hMN : M * N = 1)
    (hN : ∀ i j, N i j ≠ 0 ∧ |N i j| ≤ 4) :
    bad (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) = true := by
  have hdet : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
  have hd : M.det = 1 ∨ M.det = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hdet
  have hadj : M.adjugate = M.det • N := by
    calc M.adjugate = M.adjugate * (M * N) := by rw [hMN, Matrix.mul_one]
      _ = (M.adjugate * M) * N := by rw [Matrix.mul_assoc]
      _ = M.det • N := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hs : ∀ i j, sm (M.adjugate i j) = true := fun i j =>
    sm_of hd (by rw [hadj, Matrix.smul_apply, smul_eq_mul]) (hN i j).1 (hN i j).2
  rw [Matrix.adjugate_fin_three] at hs
  rw [Matrix.det_fin_three] at hd
  simp only [bad, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hs 0 0⟩, hs 0 1⟩, hs 0 2⟩, hs 1 0⟩, hs 1 1⟩, hs 1 2⟩, hs 2 0⟩, hs 2 1⟩,
    hs 2 2⟩

/-! ### Sign normalization -/

/-- Multiplying `M` by diagonal sign matrices `D, E` on both sides (and `N` correspondingly)
keeps `M * N = 1`. -/
theorem flip_mul (M N : Matrix (Fin 3) (Fin 3) ℤ) (d e : Fin 3 → ℤ) (hd : ∀ i, d i * d i = 1)
    (he : ∀ j, e j * e j = 1) (hMN : M * N = 1) :
    (Matrix.diagonal d * M * Matrix.diagonal e) * (Matrix.diagonal e * N * Matrix.diagonal d) =
      1 := by
  have hDD : Matrix.diagonal d * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext hd)
  have hEE : Matrix.diagonal e * Matrix.diagonal e = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext he)
  calc (Matrix.diagonal d * M * Matrix.diagonal e) * (Matrix.diagonal e * N * Matrix.diagonal d)
      = Matrix.diagonal d * M * (Matrix.diagonal e * Matrix.diagonal e) * N *
          Matrix.diagonal d := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hEE, Matrix.mul_one, Matrix.mul_assoc (Matrix.diagonal d) M N, hMN, Matrix.mul_one, hDD]

/-- The reduction: a sign normalization making the first row and column of `M` positive leads to
a contradiction with the finite check. -/
theorem false_of_flip (M N : Matrix (Fin 3) (Fin 3) ℤ) (d e : Fin 3 → ℤ) (hd : ∀ i, |d i| = 1)
    (he : ∀ j, |e j| = 1) (hMN : M * N = 1) (hz : ∀ i j, M i j ≠ 0 ∧ N i j ≠ 0)
    (hM : ∀ i j, |M i j| ≤ 2) (hN : ∀ i j, |N i j| ≤ 4) (hrow : ∀ j, 0 < d 0 * M 0 j * e j)
    (hcol : ∀ i, 0 < d i * M i 0 * e 0) : False := by
  have hdd : ∀ i, d i * d i = 1 := fun i => by rw [← abs_mul_abs_self, hd i, one_mul]
  have hee : ∀ j, e j * e j = 1 := fun j => by rw [← abs_mul_abs_self, he j, one_mul]
  have hd0 : ∀ i, d i ≠ 0 := fun i h => by simpa [h] using hd i
  have he0 : ∀ j, e j ≠ 0 := fun j h => by simpa [h] using he j
  have hM' : ∀ i j, (Matrix.diagonal d * M * Matrix.diagonal e) i j = d i * M i j * e j :=
    fun i j => by rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hN' : ∀ i j, (Matrix.diagonal e * N * Matrix.diagonal d) i j ≠ 0 ∧
      |(Matrix.diagonal e * N * Matrix.diagonal d) i j| ≤ 4 := fun i j => by
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    refine ⟨mul_ne_zero (mul_ne_zero (he0 i) (hz i j).2) (hd0 j), ?_⟩
    rw [abs_mul, abs_mul, he i, hd j, one_mul, mul_one]
    exact hN i j
  have hv : ∀ i j, d i * M i j * e j ∈ vals := fun i j => by
    refine mem_vals (mul_ne_zero (mul_ne_zero (hd0 i) (hz i j).1) (he0 j)) ?_
    rw [abs_mul, abs_mul, hd i, he j, one_mul, mul_one]
    exact hM i j
  have hp : ∀ i j, 0 < d i * M i j * e j → d i * M i j * e j ∈ pos := fun i j h => by
    refine mem_pos h ?_
    rw [abs_mul, abs_mul, hd i, he j, one_mul, mul_one]
    exact hM i j
  have h1 := bad_true _ _ (flip_mul M N d e hdd hee hMN) hN'
  simp only [hM'] at h1
  rw [bad_false (hp 0 0 (hrow 0)) (hp 0 1 (hrow 1)) (hp 0 2 (hrow 2)) (hp 1 0 (hcol 1))
    (hv 1 1) (hv 1 2) (hp 2 0 (hcol 2)) (hv 2 1) (hv 2 2)] at h1
  exact Bool.false_ne_true h1

/-- The sign of a nonzero integer, as `1` or `-1`. -/
def sgn (x : ℤ) : ℤ := if 0 < x then 1 else -1

theorem abs_sgn (x : ℤ) : |sgn x| = 1 := by
  unfold sgn
  split_ifs <;> norm_num

theorem sgn_mul_self (x : ℤ) : sgn x * sgn x = 1 := by
  unfold sgn
  split_ifs <;> norm_num

theorem sgn_mul_pos {x : ℤ} (hx : x ≠ 0) : 0 < sgn x * x := by
  unfold sgn
  split_ifs <;> omega

theorem conjecture1_true : Conjecture1 := by
  rintro b - hb4 ⟨M, N, hMN, hz, ⟨hM, -⟩, ⟨hN, -⟩⟩
  refine false_of_flip M N (fun i => sgn (M i 0) * sgn (M 0 0)) (fun j => sgn (M 0 j))
    (fun i => by rw [abs_mul, abs_sgn, abs_sgn, one_mul]) (fun j => abs_sgn _) hMN hz hM
    (fun i j => (hN i j).trans hb4) (fun j => ?_) (fun i => ?_)
  · show 0 < sgn (M 0 0) * sgn (M 0 0) * M 0 j * sgn (M 0 j)
    have h : sgn (M 0 0) * sgn (M 0 0) * M 0 j * sgn (M 0 j) =
        (sgn (M 0 0) * sgn (M 0 0)) * (sgn (M 0 j) * M 0 j) := by ring
    rw [h, sgn_mul_self, one_mul]
    exact sgn_mul_pos (hz 0 j).1
  · show 0 < sgn (M i 0) * sgn (M 0 0) * M i 0 * sgn (M 0 0)
    have h : sgn (M i 0) * sgn (M 0 0) * M i 0 * sgn (M 0 0) =
        (sgn (M 0 0) * sgn (M 0 0)) * (sgn (M i 0) * M i 0) := by ring
    rw [h, sgn_mul_self, one_mul]
    exact sgn_mul_pos (hz i 0).1

end Finch2605
