import Mathlib

/-!
Proof of Conjecture 3 of Finch, arXiv:2605.03691v4: no `5 × 5` unimodular zerofree integer matrix
is tied to `α = β = 2`. (Definitions repeated from `Definitions.lean` so that the file stands alone.)

Proof. All entries of `M` and `N = M⁻¹` are `±1` or `±2`, so they are nonzero mod `3`. Hence it is
enough to show that no `5 × 5` matrices `H`, `K` over `ZMod 3` with nonzero entries satisfy
`H * K = 1` (`core`). Replacing `(H, K)` by `(H D, D K)` with `D = diagonal (column 0 of K)` makes
column `0` of `K` all ones. Then rows `1, …, 4` of `H` have zero sum, so each is `ε (1 + e_p)`
(`row_shape`), and `(H K) i j = ε_i (σ_j + K p_i j)` with `σ_j` the sum of column `j` of `K`.
The positions `p_1, …, p_4` are distinct, and column `1` of `K` then gives a contradiction
(`final_check`).
-/

namespace Finch2605

/-- The largest absolute value of an entry of `M` is `a`. -/
def MaxAbs {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (a : ℤ) : Prop :=
  (∀ i j, |M i j| ≤ a) ∧ ∃ i j, |M i j| = a

/-- A unimodular zerofree matrix `M` with inverse `N`, tied to `α = a` and `β = b`. -/
def Tied (n : ℕ) (a b : ℤ) : Prop :=
  ∃ M N : Matrix (Fin n) (Fin n) ℤ, M * N = 1 ∧ (∀ i j, M i j ≠ 0 ∧ N i j ≠ 0) ∧
    MaxAbs M a ∧ MaxAbs N b

/-- Conjecture 3: no `5 × 5` matrices are tied to `α = β = 2`. -/
def Conjecture3 : Prop := ¬ Tied 5 2 2

theorem zmod3_mul_self : ∀ x : ZMod 3, x ≠ 0 → x * x = 1 := by decide

theorem zmod3_mul_ne : ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem row_shape : ∀ a b c d e : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → e ≠ 0 →
    a + b + c + d + e = 0 → ∃ p : Fin 5, ∃ ε : ZMod 3, ε ≠ 0 ∧
      ∀ r : Fin 5, ![a, b, c, d, e] r = ε * (1 + if r = p then 1 else 0) := by
  decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem final_check : ∀ k0 k1 k2 k3 k4 : ZMod 3, k0 ≠ 0 → k1 ≠ 0 → k2 ≠ 0 → k3 ≠ 0 → k4 ≠ 0 →
    ∀ a b c d : Fin 5, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      k0 + k1 + k2 + k3 + k4 + ![k0, k1, k2, k3, k4] a ≠ 0 →
      k0 + k1 + k2 + k3 + k4 + ![k0, k1, k2, k3, k4] b = 0 →
      k0 + k1 + k2 + k3 + k4 + ![k0, k1, k2, k3, k4] c = 0 →
      k0 + k1 + k2 + k3 + k4 + ![k0, k1, k2, k3, k4] d = 0 → False := by
  decide +kernel

theorem zmod3_no_zero_div : ∀ a b x : ZMod 3, b ≠ 0 → a * x = 1 → b * x = 0 → False := by
  decide

theorem vec5_eval (f : Fin 5 → ZMod 3) (r : Fin 5) : ![f 0, f 1, f 2, f 3, f 4] r = f r := by
  fin_cases r <;> rfl

/-- The case where column `0` of `K` is all ones. -/
theorem core_normalized (H K : Matrix (Fin 5) (Fin 5) (ZMod 3)) (hHK : H * K = 1)
    (hH : ∀ i j, H i j ≠ 0) (hK : ∀ i j, K i j ≠ 0) (hK0 : ∀ i, K i 0 = 1) : False := by
  have entry : ∀ i j, (H * K) i j =
      H i 0 * K 0 j + H i 1 * K 1 j + H i 2 * K 2 j + H i 3 * K 3 j + H i 4 * K 4 j := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_five]
  have rowsum : ∀ i : Fin 4, H i.succ 0 + H i.succ 1 + H i.succ 2 + H i.succ 3 + H i.succ 4 = 0 := by
    intro i
    have h := entry i.succ 0
    rw [hHK, Matrix.one_apply_ne (Fin.succ_ne_zero i), hK0, hK0, hK0, hK0, hK0] at h
    simpa using h.symm
  have shape : ∀ i : Fin 4, ∃ p : Fin 5, ∃ ε : ZMod 3, ε ≠ 0 ∧ ∀ j, (H * K) i.succ j =
      ε * (K 0 j + K 1 j + K 2 j + K 3 j + K 4 j + K p j) := by
    intro i
    obtain ⟨p, ε, hε, hrow⟩ := row_shape _ _ _ _ _ (hH i.succ 0) (hH i.succ 1) (hH i.succ 2)
      (hH i.succ 3) (hH i.succ 4) (rowsum i)
    refine ⟨p, ε, hε, fun j => ?_⟩
    have h0 := hrow 0
    have h1 := hrow 1
    have h2 := hrow 2
    have h3 := hrow 3
    have h4 := hrow 4
    rw [vec5_eval (H i.succ)] at h0 h1 h2 h3 h4
    rw [entry, h0, h1, h2, h3, h4]
    fin_cases p <;> simp <;> ring
  choose p ε hε hs using shape
  have dist : ∀ a b : Fin 4, a ≠ b → p a ≠ p b := by
    intro a b hab heq
    have h1 := hs a a.succ
    have h2 := hs b a.succ
    rw [hHK, Matrix.one_apply_eq] at h1
    rw [hHK, Matrix.one_apply_ne (fun h => hab (Fin.succ_injective _ h).symm)] at h2
    rw [heq] at h1
    exact zmod3_no_zero_div _ _ _ (hε b) h1.symm h2.symm
  have c0 : K 0 1 + K 1 1 + K 2 1 + K 3 1 + K 4 1 + K (p 0) 1 ≠ 0 := by
    intro h
    have h1 := hs 0 1
    rw [hHK, h, mul_zero] at h1
    exact one_ne_zero h1
  have cz : ∀ i : Fin 4, i ≠ 0 → K 0 1 + K 1 1 + K 2 1 + K 3 1 + K 4 1 + K (p i) 1 = 0 := by
    intro i hi
    have h1 := hs i 1
    have hne : i.succ ≠ (1 : Fin 5) := fun h => hi (Fin.succ_injective _ (h.trans rfl))
    rw [hHK, Matrix.one_apply_ne hne] at h1
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact absurd h (hε i)
    · exact h
  have v : ∀ r, ![K 0 1, K 1 1, K 2 1, K 3 1, K 4 1] r = K r 1 := vec5_eval (fun r => K r 1)
  apply final_check (K 0 1) (K 1 1) (K 2 1) (K 3 1) (K 4 1) (hK 0 1) (hK 1 1) (hK 2 1) (hK 3 1)
    (hK 4 1) (p 0) (p 1) (p 2) (p 3) (dist 0 1 (by decide)) (dist 0 2 (by decide))
    (dist 0 3 (by decide)) (dist 1 2 (by decide)) (dist 1 3 (by decide)) (dist 2 3 (by decide))
  · rw [v]; exact c0
  · rw [v]; exact cz 1 (by decide)
  · rw [v]; exact cz 2 (by decide)
  · rw [v]; exact cz 3 (by decide)

/-- No pair of `5 × 5` matrices over `ZMod 3` with nonzero entries are mutually inverse. -/
theorem core (H K : Matrix (Fin 5) (Fin 5) (ZMod 3)) (hHK : H * K = 1)
    (hH : ∀ i j, H i j ≠ 0) (hK : ∀ i j, K i j ≠ 0) : False := by
  set D : Matrix (Fin 5) (Fin 5) (ZMod 3) := Matrix.diagonal (fun i => K i 0) with hD
  have hDD : D * D = 1 := by
    rw [hD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact zmod3_mul_self _ (hK i 0)
  apply core_normalized (H * D) (D * K)
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, hDD, Matrix.one_mul, hHK]
  · intro i j
    rw [hD, Matrix.mul_diagonal]
    exact zmod3_mul_ne _ _ (hH i j) (hK j 0)
  · intro i j
    rw [hD, Matrix.diagonal_mul]
    exact zmod3_mul_ne _ _ (hK i 0) (hK i j)
  · intro i
    rw [hD, Matrix.diagonal_mul]
    exact zmod3_mul_self _ (hK i 0)

theorem cast_ne_zero_of_small (x : ℤ) (hx : x ≠ 0) (hb : |x| ≤ 2) : (x : ZMod 3) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [abs_le] at hb
  omega

theorem conjecture3_true : Conjecture3 := by
  rintro ⟨M, N, hMN, hz, ⟨hM, _⟩, ⟨hN, _⟩⟩
  have h := congrArg (Int.castRingHom (ZMod 3)).mapMatrix hMN
  rw [map_mul, map_one] at h
  apply core _ _ h
  · intro i j
    simpa using cast_ne_zero_of_small (M i j) (hz i j).1 (hM i j)
  · intro i j
    simpa using cast_ne_zero_of_small (N i j) (hz i j).2 (hN i j)

end Finch2605
