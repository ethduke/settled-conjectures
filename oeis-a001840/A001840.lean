import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A001840 and Forberg's exponential floor

Richard R. Forberg's empirical formula of 24 July 2013, https://oeis.org/A001840.
The sequence starts at n = 0. We derive the coefficients from the rational
generating function, then prove the floor formula by two rational bounds on exp.
-/

namespace A001840

noncomputable section

open Set Real

private def P (a x : ℝ) := a + a * x / 2 + x ^ 2
private def Q (a x : ℝ) := a - a * x / 2 + x ^ 2
private def gap (a x : ℝ) := log (P a x) - log (Q a x) - x

private lemma pos {a x : ℝ} (ha : 0 < a) (hx : x ∈ Icc (0 : ℝ) 2) :
    0 < P a x ∧ 0 < Q a x := by
  obtain ⟨h0,h2⟩ := hx
  unfold P Q
  refine ⟨by positivity, ?_⟩
  rcases h0.eq_or_lt with h|h
  · subst x
    simpa using ha
  · nlinarith [mul_le_mul_of_nonneg_left h2 ha.le]

private def slopeGap (a x : ℝ) :=
  x ^ 2 * (a ^ 2 / 4 - 3 * a - x ^ 2) / (P a x * Q a x)

private lemma gap_deriv {a x : ℝ} (ha : 0 < a) (hx : x ∈ Icc (0 : ℝ) 2) :
    HasDerivAt (gap a) (slopeGap a x) x := by
  obtain ⟨hp,hq⟩ := pos ha hx
  have h := hasDerivAt_id' x
  have h₁ := hasDerivAt_const x a
  have h₂ := (h.const_mul a).div_const 2
  have h₃ := h.pow 2
  have hP := ((h₁.add h₂).add h₃).log hp.ne'
  have hQ := ((h₁.sub h₂).add h₃).log hq.ne'
  convert (hP.sub hQ).sub h using 1 <;> try rfl
  change slopeGap a x = _ / P a x - _ / Q a x - 1
  unfold slopeGap
  field_simp
  unfold P Q
  ring

private lemma gap_mvt {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (h2 : x ≤ 2) :
    ∃ t ∈ Ioo (0 : ℝ) x, gap a x = slopeGap a t * x := by
  have hd : ∀ t ∈ Icc (0 : ℝ) x, HasDerivAt (gap a) (slopeGap a t) t :=
    fun _ ht => gap_deriv ha ⟨ht.1,ht.2.trans h2⟩
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (gap a) (slopeGap a) hx
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hz : gap a 0 = 0 := by simp [gap,P,Q]
  rw [hz,sub_zero,sub_zero] at he
  exact ⟨t,ht,((eq_div_iff hx.ne').mp he).symm⟩

private lemma exp_bounds {x : ℝ} (hx : 0 < x) (h2 : x ≤ 2) :
    P 12 x / Q 12 x < exp x ∧ exp x < P 18 x / Q 18 x := by
  obtain ⟨p,q⟩ := pos (a := 12) (by norm_num) ⟨hx.le,h2⟩
  obtain ⟨u,v⟩ := pos (a := 18) (by norm_num) ⟨hx.le,h2⟩
  rw [← log_lt_log_iff (div_pos p q) (exp_pos x),
    ← log_lt_log_iff (exp_pos x) (div_pos u v), log_exp,
    log_div p.ne' q.ne', log_div u.ne' v.ne']
  constructor
  · obtain ⟨t,ht,he⟩ := gap_mvt (a := 12) (by norm_num) hx h2
    obtain ⟨hp,hq⟩ := pos (a := 12) (by norm_num) ⟨ht.1.le,ht.2.le.trans h2⟩
    have ht2 := pow_pos ht.1 2
    have hs : slopeGap 12 t < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht2 (by linarith)) (mul_pos hp hq)
    exact sub_neg.mp (show gap 12 x < 0 from he ▸ mul_neg_of_neg_of_pos hs hx)
  · obtain ⟨t,ht,he⟩ := gap_mvt (a := 18) (by norm_num) hx h2
    obtain ⟨hp,hq⟩ := pos (a := 18) (by norm_num) ⟨ht.1.le,ht.2.le.trans h2⟩
    have ht2 := pow_pos ht.1 2
    have hs : 0 < slopeGap 18 t :=
      div_pos (mul_pos ht2 (by nlinarith [ht.1,ht.2.trans_le h2])) (mul_pos hp hq)
    exact sub_pos.mp (show 0 < gap 18 x from he ▸ mul_pos hs hx)

private lemma adjust {m a : ℝ} (hm : 0 < m) (ha : 0 < a) (h2 : 6 / m ≤ 2) :
    m / (P a (6 / m) / Q a (6 / m) - 1) = m^2 / 6 - m / 2 + 6 / a := by
  have hx : 0 < 6 / m := by positivity
  have hq := (pos ha ⟨hx.le,h2⟩).2
  have he : P a (6 / m) / Q a (6 / m) - 1 = a * (6 / m) / Q a (6 / m) := by
    rw [div_sub_one hq.ne']
    unfold P Q
    ring
  rw [he, div_div_eq_mul_div]
  unfold Q
  field_simp

/-- A strict interval of width 1/6, valid for every real m ≥ 3. -/
theorem bounds {m : ℝ} (hm3 : 3 ≤ m) :
    (m-2)*(m-1)/6 < m / (exp (6/m) - 1) ∧
    m / (exp (6/m) - 1) < ((m-2)*(m-1)+1)/6 := by
  have hm : 0 < m := by linarith
  have hx : 0 < 6 / m := by positivity
  have h2 : 6 / m ≤ 2 := (div_le_iff₀ hm).mpr (by linarith)
  obtain ⟨hl,hu⟩ := exp_bounds hx h2
  have he : 0 < exp (6 / m) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  have hq := (pos (a := 12) (by norm_num) ⟨hx.le,h2⟩).2
  have hp : 0 < P 12 (6/m) / Q 12 (6/m) - 1 := by
    apply sub_pos.mpr
    rw [one_lt_div hq]
    unfold P Q
    linarith
  constructor
  · have h := div_lt_div_of_pos_left hm he (sub_lt_sub_right hu 1)
    rw [adjust hm (by norm_num) h2] at h
    linarith
  · have h := div_lt_div_of_pos_left hm hp (sub_lt_sub_right hl 1)
    rw [adjust hm (by norm_num) h2] at h
    linarith

/-- Forberg's formula equals the established quadratic floor. -/
theorem floor_identity (n : ℕ) :
    ⌊((n : ℝ)+3) / (exp (6 / (n+3 : ℝ)) - 1)⌋ = (↑(((n+1)*(n+2))/6 : ℕ) : ℤ) := by
  obtain ⟨hl,hu⟩ := bounds (m := (n : ℝ)+3) (by simp)
  have hr := Nat.div_add_mod ((n+1)*(n+2)) 6
  have hr' := Nat.mod_lt ((n+1)*(n+2)) (by decide : 0 < 6)
  have h₁ : 6 * (((n+1)*(n+2))/6) ≤ (n+1)*(n+2) := by omega
  have h₂ : (n+1)*(n+2)+1 ≤ 6 * (((n+1)*(n+2))/6 + 1) := by omega
  have r₁ := Nat.cast_le (α := ℝ) |>.mpr h₁
  have r₂ := Nat.cast_le (α := ℝ) |>.mpr h₂
  push_cast at r₁ r₂
  rw [Int.floor_eq_iff, Int.cast_natCast]
  constructor <;> linarith

open PowerSeries

private def a (n : ℕ) := ((n+1)*(n+2))/6

private lemma step (n : ℕ) : a (n+3) = a n + (n+3) := by
  unfold a
  rw [show (n+3+1)*(n+3+2) = (n+1)*(n+2)+6*(n+3) by ring]
  exact Nat.add_mul_div_left _ _ (by decide)

/-- Multiplication by 1 - X³ takes the third-step difference. -/
private lemma difference :
    (mk fun n => (a n : ℝ)) * (1 - X^3) = X * (mk fun n => ((1+n).choose 1 : ℝ)) := by
  ext n
  rw [mul_sub,mul_one,map_sub]
  match n with
  | 0 | 1 | 2 =>
    norm_num [coeff_mul_X_pow',coeff_mk,coeff_succ_X_mul,a,Nat.choose_one_right]
  | n+3 =>
    rw [coeff_mul_X_pow,coeff_succ_X_mul,coeff_mk,coeff_mk,coeff_mk,step,Nat.choose_one_right]
    push_cast
    ring

/-- Direct coefficient extraction from the defining generating function. -/
theorem coefficient (n : ℕ) :
    coeff n (X * ((1-X)^2 * (1-X^3))⁻¹ : PowerSeries ℝ) =
      (↑(((n+1)*(n+2))/6 : ℕ) : ℝ) := by
  let D : PowerSeries ℝ := (1-X)^2 * (1-X^3)
  have hd : constantCoeff D ≠ 0 := by simp [D]
  have h : (mk fun k => (a k : ℝ)) * D = X := by
    unfold D
    rw [mul_comm ((1-X)^2), ← mul_assoc, difference, mul_assoc,
        mk_add_choose_mul_one_sub_pow_eq_one ℝ 1, mul_one]
  change coeff n (X * D⁻¹) = (a n : ℝ)
  rw [← h, mul_assoc, PowerSeries.mul_inv_cancel D hd, mul_one, coeff_mk]

/-- Forberg's empirical formula for OEIS A001840, including n = 0. -/
theorem main (n : ℕ) :
    coeff n (X * ((1-X)^2 * (1-X^3))⁻¹ : PowerSeries ℝ) =
      (↑⌊((n : ℝ)+3) / (exp (6 / (n+3 : ℝ)) - 1)⌋ : ℝ) := by
  rw [coefficient, floor_identity, Int.cast_natCast]

#print axioms bounds
#print axioms floor_identity
#print axioms coefficient
#print axioms main

end

end A001840
