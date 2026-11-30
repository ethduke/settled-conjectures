import Mathlib

/-!
Proof of Conjecture 2 of Finch, arXiv:2605.03691v4 (Sec. Cases When n=4): no `4 × 4` unimodular
zerofree integer matrix is tied to `α = 2` and `β = 3`. (Definitions repeated from
`Definitions.lean` so that the file stands alone.)

Outline. If `M * N = 1` then `det M = ±1` and `adjugate M = det M • N`, so every cofactor of `M`
is nonzero of absolute value at most `3`, and one of them has absolute value `3`; every entry of
`M` lies in `{1, 2, -1, -2}`. Replacing `M, N` by `D * M * E, E * N * D` for diagonal sign
matrices `D, E` keeps all of this and makes the first row and the first column of `M` positive.
Each row of `M` is encoded by a number `r < 256` (base `4` digits, digit `0, 1, 2, 3` for the entry
`1, 2, -1, -2`). The kernel-checked search `chk` runs over the rows `r0, r1` of a normalized `M`;
for each pair it lists the rows `t` for which the four `3 × 3` minors of the rows `r0, r1, t` lie
in `{±1, ±2, ±3}` (the list `S r0 r1`). Rows `2` and `3` of `M` must both belong to this list
(their cofactors are these minors), and for every such pair of rows the search checks that the
determinant is not `±1`, or some cofactor is not in `{±1, ±2, ±3}`, or no cofactor is `±3`. The
search is split into `16` pieces, each a separate `decide +kernel`. (A computer search, not used
in the proof, shows more: every `4 × 4` unimodular zerofree matrix with entries in `{1, 2, -1, -2}`
and all cofactors in `{±1, ±2, ±3}` has all cofactors in `{±1, ±2}`.)
-/

namespace Finch2605

/-- The largest absolute value of an entry of `M` is `a`. -/
def MaxAbs {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (a : ℤ) : Prop :=
  (∀ i j, |M i j| ≤ a) ∧ ∃ i j, |M i j| = a

/-- A unimodular zerofree matrix `M` with inverse `N`, tied to `α = a` and `β = b`. -/
def Tied (n : ℕ) (a b : ℤ) : Prop :=
  ∃ M N : Matrix (Fin n) (Fin n) ℤ, M * N = 1 ∧ (∀ i j, M i j ≠ 0 ∧ N i j ≠ 0) ∧
    MaxAbs M a ∧ MaxAbs N b

/-- Conjecture 2: no `4 × 4` matrices are tied to `α = 2` and `β = 3`. -/
def Conjecture2 : Prop := ¬ Tied 4 2 3

/-! ### The finite check -/

/-- The entry with code `0, 1, 2, 3`. -/
def val : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => -1
  | _ => -2

/-- The entries `0, 1, 2, 3` of the row with code `r`. -/
def d0 (r : ℕ) : ℤ := val (r / 64 % 4)

/-- See `d0`. -/
def d1 (r : ℕ) : ℤ := val (r / 16 % 4)

/-- See `d0`. -/
def d2 (r : ℕ) : ℤ := val (r / 4 % 4)

/-- See `d0`. -/
def d3 (r : ℕ) : ℤ := val (r % 4)

/-- `y` is nonzero with `|y| ≤ 3`. -/
def sm (y : ℤ) : Bool := Nat.ble y.natAbs 3 && Nat.blt 0 y.natAbs

/-- `|y| = 3`. -/
def big (y : ℤ) : Bool := Nat.beq y.natAbs 3

/-- The determinant of the matrix with rows `(a, b, c)`, `(a', b', c')`, `(x, y, z)` (expanded
along the last row). -/
def D3 (a b c a' b' c' x y z : ℤ) : ℤ :=
  x * (b * c' - c * b') - y * (a * c' - c * a') + z * (a * b' - b * a')

/-- The minor of the rows with codes `r, s, t` (in this order) without column `0`. -/
def E0 (r s t : ℕ) : ℤ := D3 (d1 r) (d2 r) (d3 r) (d1 s) (d2 s) (d3 s) (d1 t) (d2 t) (d3 t)

/-- The minor of the rows with codes `r, s, t` without column `1`. -/
def E1 (r s t : ℕ) : ℤ := D3 (d0 r) (d2 r) (d3 r) (d0 s) (d2 s) (d3 s) (d0 t) (d2 t) (d3 t)

/-- The minor of the rows with codes `r, s, t` without column `2`. -/
def E2 (r s t : ℕ) : ℤ := D3 (d0 r) (d1 r) (d3 r) (d0 s) (d1 s) (d3 s) (d0 t) (d1 t) (d3 t)

/-- The minor of the rows with codes `r, s, t` without column `3`. -/
def E3 (r s t : ℕ) : ℤ := D3 (d0 r) (d1 r) (d2 r) (d0 s) (d1 s) (d2 s) (d0 t) (d1 t) (d2 t)

/-- The four minors of the rows `r, s, t` are nonzero of absolute value at most `3`. -/
def sm4 (r s t : ℕ) : Bool := sm (E0 r s t) && sm (E1 r s t) && sm (E2 r s t) && sm (E3 r s t)

/-- One of the four minors of the rows `r, s, t` has absolute value `3`. -/
def big4 (r s t : ℕ) : Bool :=
  big (E0 r s t) || big (E1 r s t) || big (E2 r s t) || big (E3 r s t)

/-- The determinant of the matrix with rows `r0, r1, r2, r3`, expanded along the last row. -/
def dt (r0 r1 r2 r3 : ℕ) : ℤ :=
  d1 r3 * E1 r0 r1 r2 + d3 r3 * E3 r0 r1 r2 - d0 r3 * E0 r0 r1 r2 - d2 r3 * E2 r0 r1 r2

/-- The conditions on the matrix with rows `r0, r1, r2, r3` besides those on the minors of the
rows `r0, r1, r2` and `r0, r1, r3`. -/
def stage3 (r0 r1 r2 r3 : ℕ) : Bool :=
  Nat.beq (dt r0 r1 r2 r3).natAbs 1 && sm4 r2 r3 r0 && sm4 r2 r3 r1 &&
    (big4 r0 r1 r2 || big4 r0 r1 r3 || big4 r2 r3 r0 || big4 r2 r3 r1)

/-- A bad matrix: determinant `±1`, all sixteen cofactors in `{±1, ±2, ±3}`, one of them `±3`. -/
def bad (r0 r1 r2 r3 : ℕ) : Bool := sm4 r0 r1 r2 && sm4 r0 r1 r3 && stage3 r0 r1 r2 r3

/-- The rows `t` (with positive first entry) such that the minors of `r0, r1, t` are small. -/
def S (r0 r1 : ℕ) : List ℕ := (List.range 128).filter (sm4 r0 r1)

/-- No bad matrix has first row `r0` and second row in the piece `q`. -/
def chk (r0 q : ℕ) : Bool :=
  (List.range' (128 * q) 128).all fun r1 => (S r0 r1).all fun r2 => (S r0 r1).all fun r3 =>
    !stage3 r0 r1 r2 r3

/-- The codes of the positive rows. -/
def L0 : List ℕ := [0, 1, 4, 5, 16, 17, 20, 21, 64, 65, 68, 69, 80, 81, 84, 85]

/-- The pieces. -/
def Q : List ℕ := [0]

/-- The whole search. -/
def chkAll : Bool := L0.all fun r0 => Q.all fun q => chk r0 q
theorem chk_0_0 : chk 0 0 = true := by decide +kernel
theorem chk_1_0 : chk 1 0 = true := by decide +kernel
theorem chk_4_0 : chk 4 0 = true := by decide +kernel
theorem chk_5_0 : chk 5 0 = true := by decide +kernel
theorem chk_16_0 : chk 16 0 = true := by decide +kernel
theorem chk_17_0 : chk 17 0 = true := by decide +kernel
theorem chk_20_0 : chk 20 0 = true := by decide +kernel
theorem chk_21_0 : chk 21 0 = true := by decide +kernel
theorem chk_64_0 : chk 64 0 = true := by decide +kernel
theorem chk_65_0 : chk 65 0 = true := by decide +kernel
theorem chk_68_0 : chk 68 0 = true := by decide +kernel
theorem chk_69_0 : chk 69 0 = true := by decide +kernel
theorem chk_80_0 : chk 80 0 = true := by decide +kernel
theorem chk_81_0 : chk 81 0 = true := by decide +kernel
theorem chk_84_0 : chk 84 0 = true := by decide +kernel
theorem chk_85_0 : chk 85 0 = true := by decide +kernel
theorem chkAll_eq : chkAll = true := by
  simp only [chkAll, L0, Q, List.all_cons, List.all_nil, Bool.and_true,
    chk_0_0, chk_1_0, chk_4_0, chk_5_0, chk_16_0, chk_17_0, chk_20_0, chk_21_0, chk_64_0, chk_65_0, chk_68_0, chk_69_0, chk_80_0, chk_81_0, chk_84_0, chk_85_0]

theorem bad_false {r0 q r1 r2 r3 : ℕ} (h : chk r0 q = true) (h1 : 128 * q ≤ r1)
    (h1' : r1 < 128 * q + 128) (h2 : r2 < 128) (h3 : r3 < 128) : bad r0 r1 r2 r3 = false := by
  unfold chk at h
  rw [List.all_eq_true] at h
  have h' := h r1 (List.mem_range'_1.2 ⟨h1, h1'⟩)
  rw [List.all_eq_true] at h'
  unfold bad
  cases hs2 : sm4 r0 r1 r2
  · rfl
  cases hs3 : sm4 r0 r1 r3
  · rfl
  have h'' := h' r2 (List.mem_filter.2 ⟨List.mem_range.2 h2, hs2⟩)
  rw [List.all_eq_true] at h''
  have h4 := h'' r3 (List.mem_filter.2 ⟨List.mem_range.2 h3, hs3⟩)
  cases h5 : stage3 r0 r1 r2 r3
  · rfl
  · rw [h5] at h4
    exact absurd h4 (by decide)

/-! ### From a matrix to codes -/

/-- The code of an entry `1, 2, -1, -2`. -/
def enc (x : ℤ) : ℕ := if x = 1 then 0 else if x = 2 then 1 else if x = -1 then 2 else 3

theorem enc_spec {x : ℤ} (h0 : x ≠ 0) (h2 : |x| ≤ 2) :
    enc x < 4 ∧ val (enc x) = x ∧ (0 < x → enc x < 2) := by
  rw [abs_le] at h2
  have : x = 1 ∨ x = 2 ∨ x = -1 ∨ x = -2 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [enc, val]

/-- The code of row `i` of `M`. -/
def R (M : Matrix (Fin 4) (Fin 4) ℤ) (i : Fin 4) : ℕ :=
  64 * enc (M i 0) + 16 * enc (M i 1) + 4 * enc (M i 2) + enc (M i 3)

theorem d_R (M : Matrix (Fin 4) (Fin 4) ℤ) (i : Fin 4) (hM : ∀ j, M i j ≠ 0 ∧ |M i j| ≤ 2) :
    d0 (R M i) = M i 0 ∧ d1 (R M i) = M i 1 ∧ d2 (R M i) = M i 2 ∧ d3 (R M i) = M i 3 ∧
      (0 < M i 0 → R M i < 128) := by
  obtain ⟨a0, v0, p0⟩ := enc_spec (hM 0).1 (hM 0).2
  obtain ⟨a1, v1, -⟩ := enc_spec (hM 1).1 (hM 1).2
  obtain ⟨a2, v2, -⟩ := enc_spec (hM 2).1 (hM 2).2
  obtain ⟨a3, v3, -⟩ := enc_spec (hM 3).1 (hM 3).2
  unfold d0 d1 d2 d3 R
  refine ⟨?_, ?_, ?_, ?_, fun h => by have := p0 h; omega⟩
  · rw [show (64 * enc (M i 0) + 16 * enc (M i 1) + 4 * enc (M i 2) + enc (M i 3)) / 64 % 4 =
      enc (M i 0) by omega, v0]
  · rw [show (64 * enc (M i 0) + 16 * enc (M i 1) + 4 * enc (M i 2) + enc (M i 3)) / 16 % 4 =
      enc (M i 1) by omega, v1]
  · rw [show (64 * enc (M i 0) + 16 * enc (M i 1) + 4 * enc (M i 2) + enc (M i 3)) / 4 % 4 =
      enc (M i 2) by omega, v2]
  · rw [show (64 * enc (M i 0) + 16 * enc (M i 1) + 4 * enc (M i 2) + enc (M i 3)) % 4 =
      enc (M i 3) by omega, v3]

theorem mem_L0 {a b c e : ℕ} (ha : a < 2) (hb : b < 2) (hc : c < 2) (he : e < 2) :
    64 * a + 16 * b + 4 * c + e ∈ L0 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases e <;> simp [L0]

/-! ### Cofactors of a `4 × 4` matrix -/

/-- The minor of the rows `a, b, c` (in this order) of `M` without column `0`. -/
def F0 (M : Matrix (Fin 4) (Fin 4) ℤ) (a b c : Fin 4) : ℤ :=
  D3 (M a 1) (M a 2) (M a 3) (M b 1) (M b 2) (M b 3) (M c 1) (M c 2) (M c 3)

/-- The minor of the rows `a, b, c` of `M` without column `1`. -/
def F1 (M : Matrix (Fin 4) (Fin 4) ℤ) (a b c : Fin 4) : ℤ :=
  D3 (M a 0) (M a 2) (M a 3) (M b 0) (M b 2) (M b 3) (M c 0) (M c 2) (M c 3)

/-- The minor of the rows `a, b, c` of `M` without column `2`. -/
def F2 (M : Matrix (Fin 4) (Fin 4) ℤ) (a b c : Fin 4) : ℤ :=
  D3 (M a 0) (M a 1) (M a 3) (M b 0) (M b 1) (M b 3) (M c 0) (M c 1) (M c 3)

/-- The minor of the rows `a, b, c` of `M` without column `3`. -/
def F3 (M : Matrix (Fin 4) (Fin 4) ℤ) (a b c : Fin 4) : ℤ :=
  D3 (M a 0) (M a 1) (M a 2) (M b 0) (M b 1) (M b 2) (M c 0) (M c 1) (M c 2)
theorem adj_0_0 (M : Matrix (Fin 4) (Fin 4) ℤ) : M.adjugate 0 0 = F0 M 2 3 1 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
  simp [F0, D3]
  ring
theorem adj_0_1 (M : Matrix (Fin 4) (Fin 4) ℤ) : M.adjugate 0 1 = -F0 M 2 3 0 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
  simp [F0, D3, Fin.succAbove]
  ring
theorem adj_0_2 (M : Matrix (Fin 4) (Fin 4) ℤ) : M.adjugate 0 2 = F0 M 0 1 3 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
  simp [F0, D3, Fin.succAbove]
  ring
theorem adj_0_3 (M : Matrix (Fin 4) (Fin 4) ℤ) : M.adjugate 0 3 = -F0 M 0 1 2 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
  simp [F0, D3, Fin.succAbove]
  ring
theorem adj_1_0 (M : Matrix (Fin 4) (Fin 4) ℤ) : M.adjugate 1 0 = -F1 M 2 3 1 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
  simp [F1, D3, Fin.succAbove]
  ring
theorem adj_1_1 (M : Matrix (Fin 4) (Fin 4) ℤ) : M.adjugate 1 1 = F1 M 2 3 0 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
  simp [F1, D3, Fin.succAbove]
  ring
theorem adj_1_2 (M : Matrix (Fin 4) (Fin 4) ℤ) : M.adjugate 1 2 = -F1 M 0 1 3 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
  simp [F1, D3, Fin.succAbove]
  ring
theorem adj_1_3 (M : Matrix (Fin 4) (Fin 4) ℤ) : M.adjugate 1 3 = F1 M 0 1 2 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
  simp [F1, D3, Fin.succAbove]
  ring
theorem adj_2_0 (M : Matrix (Fin 4) (Fin 4) ℤ) : M.adjugate 2 0 = F2 M 2 3 1 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
  simp [F2, D3, Fin.succAbove]
  ring
theorem adj_2_1 (M : Matrix (Fin 4) (Fin 4) ℤ) : M.adjugate 2 1 = -F2 M 2 3 0 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
  simp [F2, D3, Fin.succAbove]
  ring
theorem adj_2_2 (M : Matrix (Fin 4) (Fin 4) ℤ) : M.adjugate 2 2 = F2 M 0 1 3 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
  simp [F2, D3, Fin.succAbove]
  ring
theorem adj_2_3 (M : Matrix (Fin 4) (Fin 4) ℤ) : M.adjugate 2 3 = -F2 M 0 1 2 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
  simp [F2, D3, Fin.succAbove]
  ring
theorem adj_3_0 (M : Matrix (Fin 4) (Fin 4) ℤ) : M.adjugate 3 0 = -F3 M 2 3 1 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
  simp [F3, D3, Fin.succAbove]
  ring
theorem adj_3_1 (M : Matrix (Fin 4) (Fin 4) ℤ) : M.adjugate 3 1 = F3 M 2 3 0 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
  simp [F3, D3, Fin.succAbove]
  ring
theorem adj_3_2 (M : Matrix (Fin 4) (Fin 4) ℤ) : M.adjugate 3 2 = -F3 M 0 1 3 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
  simp [F3, D3, Fin.succAbove]
  ring
theorem adj_3_3 (M : Matrix (Fin 4) (Fin 4) ℤ) : M.adjugate 3 3 = F3 M 0 1 2 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
  simp [F3, D3, Fin.succAbove]
  ring

theorem sm_of {d n a F : ℤ} (hd : d = 1 ∨ d = -1) (hA : a = d * n) (hF : a = F ∨ a = -F)
    (h0 : n ≠ 0) (h3 : |n| ≤ 3) : sm F = true := by
  rw [abs_le] at h3
  simp only [sm, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
  rcases hd with rfl | rfl <;> rcases hF with h | h <;> omega

theorem big_of {d n a F : ℤ} (hd : d = 1 ∨ d = -1) (hA : a = d * n) (hF : a = F ∨ a = -F)
    (h3 : |n| = 3) : big F = true := by
  have h3' : n = 3 ∨ n = -3 := by rcases abs_choice n with h | h <;> omega
  simp only [big, Nat.beq_eq]
  rcases hd with rfl | rfl <;> rcases hF with h | h <;> omega

theorem fin4_forall {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (i : Fin 4) :
    P i := by
  fin_cases i
  exacts [h0, h1, h2, h3]

/-- If `M * N = 1` and `N` has nonzero entries of absolute value at most `3`, one of them `3`, and
`M` has nonzero entries of absolute value at most `2`, then the codes of the rows of `M` are
`bad`. -/
theorem bad_true (M N : Matrix (Fin 4) (Fin 4) ℤ) (hMN : M * N = 1)
    (hz : ∀ i j, M i j ≠ 0 ∧ N i j ≠ 0) (hM : ∀ i j, |M i j| ≤ 2) (hN : ∀ i j, |N i j| ≤ 3)
    (hN3 : ∃ i j, |N i j| = 3) : bad (R M 0) (R M 1) (R M 2) (R M 3) = true := by
  have hdet : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
  have hd : M.det = 1 ∨ M.det = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hdet
  have hadj : M.adjugate = M.det • N := by
    calc M.adjugate = M.adjugate * (M * N) := by rw [hMN, Matrix.mul_one]
      _ = (M.adjugate * M) * N := by rw [Matrix.mul_assoc]
      _ = M.det • N := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hA : ∀ i j, M.adjugate i j = M.det * N i j := fun i j => by
    rw [hadj, Matrix.smul_apply, smul_eq_mul]
  have hR : ∀ i, d0 (R M i) = M i 0 ∧ d1 (R M i) = M i 1 ∧ d2 (R M i) = M i 2 ∧
      d3 (R M i) = M i 3 ∧ (0 < M i 0 → R M i < 128) := fun i =>
    d_R M i (fun j => ⟨(hz i j).1, hM i j⟩)
  have h0 : ∀ i, d0 (R M i) = M i 0 := fun i => (hR i).1
  have h1 : ∀ i, d1 (R M i) = M i 1 := fun i => (hR i).2.1
  have h2 : ∀ i, d2 (R M i) = M i 2 := fun i => (hR i).2.2.1
  have h3 : ∀ i, d3 (R M i) = M i 3 := fun i => (hR i).2.2.2.1
  have e0 : ∀ a b c, E0 (R M a) (R M b) (R M c) = F0 M a b c := fun a b c => by
    simp only [E0, F0, h1, h2, h3]
  have e1 : ∀ a b c, E1 (R M a) (R M b) (R M c) = F1 M a b c := fun a b c => by
    simp only [E1, F1, h0, h2, h3]
  have e2 : ∀ a b c, E2 (R M a) (R M b) (R M c) = F2 M a b c := fun a b c => by
    simp only [E2, F2, h0, h1, h3]
  have e3 : ∀ a b c, E3 (R M a) (R M b) (R M c) = F3 M a b c := fun a b c => by
    simp only [E3, F3, h0, h1, h2]
  have s_0_0 : sm (E0 (R M 2) (R M 3) (R M 1)) = true := by
    rw [e0]
    exact sm_of hd (hA 0 0) (Or.inl (adj_0_0 M)) (hz 0 0).2 (hN 0 0)
  have b_0_0 : |N 0 0| = 3 → big (E0 (R M 2) (R M 3) (R M 1)) = true := fun h => by
    rw [e0]
    exact big_of hd (hA 0 0) (Or.inl (adj_0_0 M)) h
  have s_0_1 : sm (E0 (R M 2) (R M 3) (R M 0)) = true := by
    rw [e0]
    exact sm_of hd (hA 0 1) (Or.inr (adj_0_1 M)) (hz 0 1).2 (hN 0 1)
  have b_0_1 : |N 0 1| = 3 → big (E0 (R M 2) (R M 3) (R M 0)) = true := fun h => by
    rw [e0]
    exact big_of hd (hA 0 1) (Or.inr (adj_0_1 M)) h
  have s_0_2 : sm (E0 (R M 0) (R M 1) (R M 3)) = true := by
    rw [e0]
    exact sm_of hd (hA 0 2) (Or.inl (adj_0_2 M)) (hz 0 2).2 (hN 0 2)
  have b_0_2 : |N 0 2| = 3 → big (E0 (R M 0) (R M 1) (R M 3)) = true := fun h => by
    rw [e0]
    exact big_of hd (hA 0 2) (Or.inl (adj_0_2 M)) h
  have s_0_3 : sm (E0 (R M 0) (R M 1) (R M 2)) = true := by
    rw [e0]
    exact sm_of hd (hA 0 3) (Or.inr (adj_0_3 M)) (hz 0 3).2 (hN 0 3)
  have b_0_3 : |N 0 3| = 3 → big (E0 (R M 0) (R M 1) (R M 2)) = true := fun h => by
    rw [e0]
    exact big_of hd (hA 0 3) (Or.inr (adj_0_3 M)) h
  have s_1_0 : sm (E1 (R M 2) (R M 3) (R M 1)) = true := by
    rw [e1]
    exact sm_of hd (hA 1 0) (Or.inr (adj_1_0 M)) (hz 1 0).2 (hN 1 0)
  have b_1_0 : |N 1 0| = 3 → big (E1 (R M 2) (R M 3) (R M 1)) = true := fun h => by
    rw [e1]
    exact big_of hd (hA 1 0) (Or.inr (adj_1_0 M)) h
  have s_1_1 : sm (E1 (R M 2) (R M 3) (R M 0)) = true := by
    rw [e1]
    exact sm_of hd (hA 1 1) (Or.inl (adj_1_1 M)) (hz 1 1).2 (hN 1 1)
  have b_1_1 : |N 1 1| = 3 → big (E1 (R M 2) (R M 3) (R M 0)) = true := fun h => by
    rw [e1]
    exact big_of hd (hA 1 1) (Or.inl (adj_1_1 M)) h
  have s_1_2 : sm (E1 (R M 0) (R M 1) (R M 3)) = true := by
    rw [e1]
    exact sm_of hd (hA 1 2) (Or.inr (adj_1_2 M)) (hz 1 2).2 (hN 1 2)
  have b_1_2 : |N 1 2| = 3 → big (E1 (R M 0) (R M 1) (R M 3)) = true := fun h => by
    rw [e1]
    exact big_of hd (hA 1 2) (Or.inr (adj_1_2 M)) h
  have s_1_3 : sm (E1 (R M 0) (R M 1) (R M 2)) = true := by
    rw [e1]
    exact sm_of hd (hA 1 3) (Or.inl (adj_1_3 M)) (hz 1 3).2 (hN 1 3)
  have b_1_3 : |N 1 3| = 3 → big (E1 (R M 0) (R M 1) (R M 2)) = true := fun h => by
    rw [e1]
    exact big_of hd (hA 1 3) (Or.inl (adj_1_3 M)) h
  have s_2_0 : sm (E2 (R M 2) (R M 3) (R M 1)) = true := by
    rw [e2]
    exact sm_of hd (hA 2 0) (Or.inl (adj_2_0 M)) (hz 2 0).2 (hN 2 0)
  have b_2_0 : |N 2 0| = 3 → big (E2 (R M 2) (R M 3) (R M 1)) = true := fun h => by
    rw [e2]
    exact big_of hd (hA 2 0) (Or.inl (adj_2_0 M)) h
  have s_2_1 : sm (E2 (R M 2) (R M 3) (R M 0)) = true := by
    rw [e2]
    exact sm_of hd (hA 2 1) (Or.inr (adj_2_1 M)) (hz 2 1).2 (hN 2 1)
  have b_2_1 : |N 2 1| = 3 → big (E2 (R M 2) (R M 3) (R M 0)) = true := fun h => by
    rw [e2]
    exact big_of hd (hA 2 1) (Or.inr (adj_2_1 M)) h
  have s_2_2 : sm (E2 (R M 0) (R M 1) (R M 3)) = true := by
    rw [e2]
    exact sm_of hd (hA 2 2) (Or.inl (adj_2_2 M)) (hz 2 2).2 (hN 2 2)
  have b_2_2 : |N 2 2| = 3 → big (E2 (R M 0) (R M 1) (R M 3)) = true := fun h => by
    rw [e2]
    exact big_of hd (hA 2 2) (Or.inl (adj_2_2 M)) h
  have s_2_3 : sm (E2 (R M 0) (R M 1) (R M 2)) = true := by
    rw [e2]
    exact sm_of hd (hA 2 3) (Or.inr (adj_2_3 M)) (hz 2 3).2 (hN 2 3)
  have b_2_3 : |N 2 3| = 3 → big (E2 (R M 0) (R M 1) (R M 2)) = true := fun h => by
    rw [e2]
    exact big_of hd (hA 2 3) (Or.inr (adj_2_3 M)) h
  have s_3_0 : sm (E3 (R M 2) (R M 3) (R M 1)) = true := by
    rw [e3]
    exact sm_of hd (hA 3 0) (Or.inr (adj_3_0 M)) (hz 3 0).2 (hN 3 0)
  have b_3_0 : |N 3 0| = 3 → big (E3 (R M 2) (R M 3) (R M 1)) = true := fun h => by
    rw [e3]
    exact big_of hd (hA 3 0) (Or.inr (adj_3_0 M)) h
  have s_3_1 : sm (E3 (R M 2) (R M 3) (R M 0)) = true := by
    rw [e3]
    exact sm_of hd (hA 3 1) (Or.inl (adj_3_1 M)) (hz 3 1).2 (hN 3 1)
  have b_3_1 : |N 3 1| = 3 → big (E3 (R M 2) (R M 3) (R M 0)) = true := fun h => by
    rw [e3]
    exact big_of hd (hA 3 1) (Or.inl (adj_3_1 M)) h
  have s_3_2 : sm (E3 (R M 0) (R M 1) (R M 3)) = true := by
    rw [e3]
    exact sm_of hd (hA 3 2) (Or.inr (adj_3_2 M)) (hz 3 2).2 (hN 3 2)
  have b_3_2 : |N 3 2| = 3 → big (E3 (R M 0) (R M 1) (R M 3)) = true := fun h => by
    rw [e3]
    exact big_of hd (hA 3 2) (Or.inr (adj_3_2 M)) h
  have s_3_3 : sm (E3 (R M 0) (R M 1) (R M 2)) = true := by
    rw [e3]
    exact sm_of hd (hA 3 3) (Or.inl (adj_3_3 M)) (hz 3 3).2 (hN 3 3)
  have b_3_3 : |N 3 3| = 3 → big (E3 (R M 0) (R M 1) (R M 2)) = true := fun h => by
    rw [e3]
    exact big_of hd (hA 3 3) (Or.inl (adj_3_3 M)) h
  have hdet3 : M.det = M 3 0 * M.adjugate 0 3 + M 3 1 * M.adjugate 1 3 +
      M 3 2 * M.adjugate 2 3 + M 3 3 * M.adjugate 3 3 := by
    have h := congrFun (congrFun (Matrix.mul_adjugate M) 3) 3
    rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h
    exact h.symm
  rw [adj_0_3, adj_1_3, adj_2_3, adj_3_3] at hdet3
  have hdt : dt (R M 0) (R M 1) (R M 2) (R M 3) = M.det := by
    simp only [dt, e0, e1, e2, e3, h0, h1, h2, h3, hdet3]
    ring
  have hdt1 : Nat.beq (dt (R M 0) (R M 1) (R M 2) (R M 3)).natAbs 1 = true := by
    rw [hdt, Nat.beq_eq]
    rcases hd with h | h <;> rw [h] <;> rfl
  have hbig : (big4 (R M 0) (R M 1) (R M 2) || big4 (R M 0) (R M 1) (R M 3) ||
      big4 (R M 2) (R M 3) (R M 0) || big4 (R M 2) (R M 3) (R M 1)) = true := by
    obtain ⟨a, b, hab⟩ := hN3
    revert hab
    revert b
    revert a
    refine fin4_forall (P := fun a => ∀ b, |N a b| = 3 → (big4 (R M 0) (R M 1) (R M 2) || big4 (R M 0) (R M 1) (R M 3) || big4 (R M 2) (R M 3) (R M 0) || big4 (R M 2) (R M 3) (R M 1)) = true) ?_ ?_ ?_ ?_
    all_goals refine fin4_forall ?_ ?_ ?_ ?_
    all_goals intro h
    all_goals simp only [big4] at *
    exacts [by simp only [b_0_0 h, Bool.true_or, Bool.or_true], by simp only [b_0_1 h, Bool.true_or, Bool.or_true], by simp only [b_0_2 h, Bool.true_or, Bool.or_true], by simp only [b_0_3 h, Bool.true_or], by simp only [b_1_0 h, Bool.true_or, Bool.or_true], by simp only [b_1_1 h, Bool.true_or, Bool.or_true], by simp only [b_1_2 h, Bool.true_or, Bool.or_true], by simp only [b_1_3 h, Bool.true_or, Bool.or_true], by simp only [b_2_0 h, Bool.true_or, Bool.or_true], by simp only [b_2_1 h, Bool.true_or, Bool.or_true], by simp only [b_2_2 h, Bool.true_or, Bool.or_true], by simp only [b_2_3 h, Bool.true_or, Bool.or_true], by simp only [b_3_0 h, Bool.or_true], by simp only [b_3_1 h, Bool.true_or, Bool.or_true], by simp only [b_3_2 h, Bool.true_or, Bool.or_true], by simp only [b_3_3 h, Bool.true_or, Bool.or_true]]
  simp only [bad, stage3, sm4, s_0_0, s_0_1, s_0_2, s_0_3, s_1_0, s_1_1, s_1_2, s_1_3, s_2_0, s_2_1, s_2_2, s_2_3, s_3_0, s_3_1, s_3_2, s_3_3, hdt1, hbig,
    Bool.and_true]

/-! ### The normalized case -/

theorem core (M N : Matrix (Fin 4) (Fin 4) ℤ) (hMN : M * N = 1)
    (hz : ∀ i j, M i j ≠ 0 ∧ N i j ≠ 0) (hM : ∀ i j, |M i j| ≤ 2) (hN : ∀ i j, |N i j| ≤ 3)
    (hN3 : ∃ i j, |N i j| = 3) (hrow : ∀ j, 0 < M 0 j) (hcol : ∀ i, 0 < M i 0) : False := by
  have hb := bad_true M N hMN hz hM hN hN3
  have hR : ∀ i, (0 < M i 0 → R M i < 128) := fun i =>
    (d_R M i (fun j => ⟨(hz i j).1, hM i j⟩)).2.2.2.2
  have hp : ∀ j, enc (M 0 j) < 2 := fun j => (enc_spec (hz 0 j).1 (hM 0 j)).2.2 (hrow j)
  have hr0 : R M 0 ∈ L0 := mem_L0 (hp 0) (hp 1) (hp 2) (hp 3)
  have hr1 := hR 1 (hcol 1)
  have hr2 := hR 2 (hcol 2)
  have hr3 := hR 3 (hcol 3)
  have hq : R M 1 / 128 ∈ Q := by
    simp only [Q, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hc : chk (R M 0) (R M 1 / 128) = true := by
    have h := chkAll_eq
    unfold chkAll at h
    rw [List.all_eq_true] at h
    have h' := h _ hr0
    rw [List.all_eq_true] at h'
    exact h' _ hq
  have h := bad_false (r1 := R M 1) hc (by omega) (by omega) hr2 hr3
  rw [hb] at h
  exact absurd h (by decide)

/-! ### Sign normalization -/

/-- Multiplying `M` by diagonal sign matrices `D, E` on both sides (and `N` correspondingly)
keeps `M * N = 1`. -/
theorem flip_mul (M N : Matrix (Fin 4) (Fin 4) ℤ) (d e : Fin 4 → ℤ) (hd : ∀ i, d i * d i = 1)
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
theorem false_of_flip (M N : Matrix (Fin 4) (Fin 4) ℤ) (d e : Fin 4 → ℤ) (hd : ∀ i, |d i| = 1)
    (he : ∀ j, |e j| = 1) (hMN : M * N = 1) (hz : ∀ i j, M i j ≠ 0 ∧ N i j ≠ 0)
    (hM : ∀ i j, |M i j| ≤ 2) (hN : ∀ i j, |N i j| ≤ 3) (hN3 : ∃ i j, |N i j| = 3)
    (hrow : ∀ j, 0 < d 0 * M 0 j * e j) (hcol : ∀ i, 0 < d i * M i 0 * e 0) : False := by
  have hdd : ∀ i, d i * d i = 1 := fun i => by rw [← abs_mul_abs_self, hd i, one_mul]
  have hee : ∀ j, e j * e j = 1 := fun j => by rw [← abs_mul_abs_self, he j, one_mul]
  have hd0 : ∀ i, d i ≠ 0 := fun i h => by simpa [h] using hd i
  have he0 : ∀ j, e j ≠ 0 := fun j h => by simpa [h] using he j
  have hM' : ∀ i j, (Matrix.diagonal d * M * Matrix.diagonal e) i j = d i * M i j * e j :=
    fun i j => by rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hN' : ∀ i j, (Matrix.diagonal e * N * Matrix.diagonal d) i j = e i * N i j * d j :=
    fun i j => by rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have habsN : ∀ i j, |(Matrix.diagonal e * N * Matrix.diagonal d) i j| = |N i j| := fun i j => by
    rw [hN', abs_mul, abs_mul, he i, hd j, one_mul, mul_one]
  refine core _ _ (flip_mul M N d e hdd hee hMN) (fun i j => ⟨?_, ?_⟩) (fun i j => ?_)
    (fun i j => by rw [habsN]; exact hN i j) ?_ (fun j => by rw [hM']; exact hrow j)
    (fun i => by rw [hM']; exact hcol i)
  · rw [hM']
    exact mul_ne_zero (mul_ne_zero (hd0 i) (hz i j).1) (he0 j)
  · rw [hN']
    exact mul_ne_zero (mul_ne_zero (he0 i) (hz i j).2) (hd0 j)
  · rw [hM', abs_mul, abs_mul, hd i, he j, one_mul, mul_one]
    exact hM i j
  · obtain ⟨i, j, h⟩ := hN3
    exact ⟨i, j, by rw [habsN]; exact h⟩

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

theorem conjecture2_true : Conjecture2 := by
  rintro ⟨M, N, hMN, hz, ⟨hM, -⟩, ⟨hN, hN3⟩⟩
  refine false_of_flip M N (fun i => sgn (M i 0) * sgn (M 0 0)) (fun j => sgn (M 0 j))
    (fun i => by rw [abs_mul, abs_sgn, abs_sgn, one_mul]) (fun j => abs_sgn _) hMN hz hM hN hN3
    (fun j => ?_) (fun i => ?_)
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
