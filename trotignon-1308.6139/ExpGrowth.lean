import ExpCount

/-!
# The gap is 2^{Θ(n²)} along multiples of four
The lower exponent is rounded UP. All constants and the threshold are
explicit. The integer statement gives a formulation without any rounding,
using integer powers of the counts.
-/
namespace Growth
open Gap

theorem linear_cost (b : ℕ) (hb : 16 ≤ b) : 256*(b+1) ≤ 2^b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih => rw [pow_succ]; omega

theorem labels_cost (n : ℕ) (hn : 4096 ≤ n) :
    n.factorial ≤ (2^(n/256))^n := by
  have h := linear_cost (n/256) (by omega)
  exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (by omega) n)

theorem exponent_budget (k n : ℕ) (he : n = 4*k) (hn : 4096 ≤ n) :
    (n*n+127)/128 + (n/256)*n ≤ width k * width k := by
  have h : n ≤ 9 * width k := by unfold width; omega
  have hs : n*n ≤ 81 * (width k * width k) := by
    calc
      _ ≤ 9 * width k * (9 * width k) := Nat.mul_le_mul h h
      _ = _ := by ring
  have hm : 256*((n/256)*n) ≤ n*n := by
    calc
      _ = (n/256*256)*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right n (Nat.div_mul_le_self n 256)
  have big : 4096 * 4096 ≤ n*n := Nat.mul_le_mul hn hn
  omega

theorem lower (n : ℕ) (hn : 4096 ≤ n) (hd : 4 ∣ n) :
    2 ^ ((n*n+127)/128) ≤ W n - T n := by
  obtain ⟨k,he⟩ := hd
  have hc : 2 ^ (width k * width k) ≤ (W n - T n) * n.factorial := by
    rw [he]
    exact factorial_bound (k := k) (by omega)
  apply Nat.le_of_mul_le_mul_right (c := (2^(n/256))^n) _ (by positivity)
  calc
    _ = 2 ^ ((n*n+127)/128 + (n/256)*n) := by rw [Nat.pow_add,Nat.pow_mul]
    _ ≤ 2 ^ (width k * width k) := Nat.pow_le_pow_right (by decide) (exponent_budget k n he hn)
    _ ≤ _ := hc.trans (Nat.mul_le_mul_left _ (labels_cost n hn))

theorem explicit_bounds (n : ℕ) (hn : 4096 ≤ n) (hd : 4 ∣ n) :
    2 ^ ((n*n+127)/128) ≤ W n - T n ∧ W n - T n ≤ 2 ^ (n*n) :=
  ⟨lower n hn hd,upper n⟩

/-- Raising the gap to a fixed positive power avoids fractional exponents.
Equivalently, eventually n²/c ≤ log₂(W(n)−T(n)) ≤ C n² along 4 ∣ n. -/
theorem exponential_gap :
    ∃ c C N : ℕ, 0 < c ∧ 0 < C ∧ ∀ n ≥ N, 4 ∣ n →
      2^(n*n) ≤ (W n - T n)^c ∧ W n - T n ≤ 2^(C*(n*n)) := by
  refine ⟨128,1,4096,by decide,by decide,?_⟩
  intro n hn hd
  obtain ⟨a,b⟩ := explicit_bounds n hn hd
  refine ⟨?_,by simpa only [one_mul] using b⟩
  have h := Nat.pow_le_pow_left a 128
  rw [← Nat.pow_mul] at h
  exact (Nat.pow_le_pow_right (by decide) (by omega)).trans h

open Filter Asymptotics

noncomputable def logGap (n : ℕ) : ℝ := Real.logb 2 ((W n - T n : ℕ) : ℝ)

theorem log_bounds (n : ℕ) (hn : 4096 ≤ n) (hd : 4 ∣ n) :
    0 ≤ logGap n ∧ logGap n ≤ (n : ℝ)^2 ∧ (n : ℝ)^2 ≤ 128 * logGap n := by
  obtain ⟨a,b⟩ := explicit_bounds n hn hd
  let d : ℝ := ((W n - T n : ℕ) : ℝ)
  let r := (n*n+127)/128
  have h₁ : (2 : ℝ)^r ≤ d := by unfold r d; exact_mod_cast a
  have h₂ : d ≤ (2 : ℝ)^(n*n) := by unfold d; exact_mod_cast b
  have two : (1 : ℝ) < 2 := by norm_num
  have l := Real.logb_le_logb_of_le two (by positivity) h₁
  have u := Real.logb_le_logb_of_le two (lt_of_lt_of_le (by positivity) h₁) h₂
  rw [Real.logb_pow,Real.logb_self_eq_one two,mul_one] at l
  rw [Real.logb_pow,Real.logb_self_eq_one two,mul_one,Nat.cast_mul,← sq] at u
  have v : n^2 ≤ 128*r := by unfold r; rw [sq]; omega
  have w : (n : ℝ)^2 ≤ 128*(r : ℝ) := by exact_mod_cast v
  exact ⟨le_trans (Nat.cast_nonneg _) l,u,w.trans (mul_le_mul_of_nonneg_left l (by norm_num))⟩

/-- The usual real logarithm formulation in Mathlib's asymptotic notation. -/
theorem log_gap_theta :
    (fun k : ℕ => logGap (4*k)) =Θ[atTop] (fun k : ℕ => ((4*k : ℕ) : ℝ)^2) := by
  have bounds := fun (k : ℕ) (hk : 1024 ≤ k) => log_bounds (4*k) (by omega) (dvd_mul_right 4 k)
  constructor
  · refine isBigO_iff.mpr ⟨1,?_⟩
    filter_upwards [eventually_ge_atTop 1024] with k hk
    obtain ⟨p,u,_⟩ := bounds k hk
    rw [Real.norm_of_nonneg p,Real.norm_of_nonneg (sq_nonneg _),one_mul]
    exact u
  · refine isBigO_iff.mpr ⟨128,?_⟩
    filter_upwards [eventually_ge_atTop 1024] with k hk
    obtain ⟨p,_,l⟩ := bounds k hk
    rw [Real.norm_of_nonneg p,Real.norm_of_nonneg (sq_nonneg _)]
    exact l

#print axioms Growth.log_gap_theta
#print axioms Growth.seed_steps
#print axioms Growth.Groups.respect
#print axioms Growth.Scheme.no_wang
#print axioms Growth.belongs
#print axioms Growth.model_inj
#print axioms Growth.factorial_bound
#print axioms Growth.explicit_bounds
#print axioms Growth.exponential_gap
end Growth
