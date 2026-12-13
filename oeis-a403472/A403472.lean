import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!

# OEIS A403472 · the cube-root asymptotic

Source https://oeis.org/A403472, formula credited to Václav Kotěšovec on
December 13, 2026. Sequence by Seiichi Manyama. OEIS Foundation, CC BY-SA 4.0.
https://oeis.org/wiki/Legal_Documents

The cube of the generating function has coefficient choose(3k,k)^2.
Theorem `uniqueRoot` constructs and characterizes its real formal cube root.
Theorem `main` states the limit directly for any series with these cubed
coefficients. The constant in the denominator is (36π)^(1/3) since
36 = 3^2 * 2^2. The logarithm is natural. Only the behavior at infinity
matters, so the denominator at n = 0 and n = 1 is immaterial.

Rescale by 16/729. Stirling gives n b_n → c = 3/(4π) for the input
coefficients. Kaluza's reciprocal sign criterion, proved below, gives
the coefficient signs needed for two convolution estimates. They compare
the partial sums of the root with (c log n)^(1/3). A final convolution
with the differences of n b_n yields the individual coefficient limit.

Lean 4.33.1 with Mathlib. Written with OpenAI Codex.
-/

noncomputable section
open PowerSeries Finset Filter
open scoped Topology
namespace A403472

/-! ## Formal cube root, Kaluza's argument and the derivative identities -/

abbrev PS := PowerSeries ℝ

lemma conv (A B : PS) (n : ℕ) :
    coeff n (A*B) = ∑ j ∈ range (n+1), coeff j A * coeff (n-j) B := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma root_exists (F : PS) (hf : constantCoeff F = 1) :
    ∃ G : PS, G^3 = F := by
  have h := PowerSeries.HasSubst.of_constantCoeff_zero' (a := F - 1) (by simp [hf])
  let U := binomialSeries ℝ (1/3 : ℚ)
  have hc : U^3 = 1 + X := by
    unfold U
    rw [pow_succ, sq, ← binomialSeries_add, ← binomialSeries_add,
      show (1/3:ℚ)+1/3+1/3 = ((1:ℕ):ℚ) by norm_num, binomialSeries_nat, pow_one]
  refine ⟨substAlgHom h U, ?_⟩
  rw [← map_pow, hc, map_add, map_one, substAlgHom_X]
  change (1 : PS) + (F-1) = F
  ring

lemma pos_mul {A B : PS} {n : ℕ} (ha : ∀ j ≤ n, 0 ≤ coeff j A)
    (hb : ∀ j ≤ n, 0 ≤ coeff j B) : 0 ≤ coeff n (A*B) := by
  rw [conv]
  exact sum_nonneg fun i hi ↦ mul_nonneg (ha i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (hb _ (Nat.sub_le ..))

lemma kaluza (F : PS) (hf : constantCoeff F = 1)
    (hp : ∀ j, 0 < coeff j F)
    (hr : Monotone fun j : ℕ ↦ coeff (j+1) F / coeff j F) :
    ∀ n, 0 ≤ coeff n (1-F⁻¹) := by
  let L : PS := 1-F⁻¹
  have he (n : ℕ) :
      (∑ j ∈ range (n+1), coeff j L * coeff (n-j) F) = coeff n F - coeff n 1 := by
    rw [← conv]
    unfold L
    rw [sub_mul, one_mul, PowerSeries.inv_mul_cancel _ (by simp [hf]), map_sub]
  change ∀ n, 0 ≤ coeff n L
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [L,coeff_zero_eq_constantCoeff,constantCoeff_inv,hf]
    | succ n =>
      have bound : (∑ j ∈ range (n+1), coeff j L * coeff (n+1-j) F) ≤
          (∑ j ∈ range (n+1), coeff j L * coeff (n-j) F) *
            (coeff (n+1) F / coeff n F) := by
        rw [sum_mul]
        refine sum_le_sum fun j hj ↦ ?_
        have hj' := mem_range.mp hj
        have ht := (div_le_iff₀ (hp (n-j))).mp (hr (Nat.sub_le n j))
        rw [show n+1-j=n-j+1 by omega, mul_assoc, mul_comm (coeff (n-j) F)]
        exact mul_le_mul_of_nonneg_left ht (ih j hj')
      have hu := he (n+1)
      rw [sum_range_succ, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hf,
        mul_one, coeff_one, if_neg (Nat.succ_ne_zero _), sub_zero] at hu
      rw [he] at bound
      have h1 : 0 ≤ coeff n (1:PS) := by rw [coeff_one]; split <;> norm_num
      have h2 := mul_le_mul_of_nonneg_right (sub_le_self (coeff n F) h1)
        (div_nonneg (hp (n+1)).le (hp n).le)
      rw [mul_div_cancel₀ _ (hp n).ne'] at h2
      exact sub_nonneg.mp (by linarith : 0 ≤ coeff (n+1) L - 0)


lemma triple (A : PS) (n : ℕ) : coeff n (3*A) = 3 * coeff n A := by
  rw [show (3:PS) = 1+1+1 by ring, add_mul, add_mul, one_mul, map_add, map_add]
  ring

lemma signs (F G : PS) (hf : constantCoeff F = 1) (hg : G^3 = F)
    (hl : ∀ n, 0 ≤ coeff n (1-F⁻¹)) :
    (∀ n, 0 ≤ coeff n G) ∧
    (∀ n, coeff (n+1) (G*F⁻¹) ≤ 0) ∧
    3 * derivative ℝ G = derivative ℝ F * (G*F⁻¹) := by
  let L : PS := 1-F⁻¹
  have hinv : F * F⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hf])
  have hL : derivative ℝ L = F⁻¹^2 * derivative ℝ F := by
    unfold L
    rw [map_sub, derivative_one, derivative_inv']
    ring
  have df : derivative ℝ F = 3 * G^2 * derivative ℝ G := by
    conv_lhs => rw [← hg, derivative_pow]
    norm_num
  have dg : 3 * derivative ℝ G = derivative ℝ L * (G^2 * G^2) := by
    rw [hL, df]
    calc
      _ = 3 * derivative ℝ G * (F * F⁻¹)^2 := by rw [hinv]; ring
      _ = _ := by rw [← hg]; ring
  have dgf : 3 * derivative ℝ G = derivative ℝ F * (G*F⁻¹) := by
    rw [df]
    calc
      _ = 3 * derivative ℝ G * (F*F⁻¹) := by rw [hinv, mul_one]
      _ = _ := by rw [← hg]; ring
  have dlpos (i : ℕ) : 0 ≤ coeff i (derivative ℝ L) := by
    rw [coeff_derivative]
    exact mul_nonneg (hl _) (by positivity)
  have hpos : ∀ n, 0 ≤ coeff n G := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        have hh := congrArg (constantCoeff (R := ℝ)) hg
        rw [map_pow, hf] at hh
        rw [coeff_zero_eq_constantCoeff_apply]
        by_contra! hneg
        have he := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (constantCoeff G)) hneg.le
        rw [← pow_succ, hh] at he
        norm_num at he
      | succ n =>
        have hsq (i : ℕ) (hi : i ≤ n) : 0 ≤ coeff i (G^2) := by
          rw [sq]
          exact pos_mul (fun j hj ↦ ih j (by omega)) (fun j hj ↦ ih j (by omega))
        have hh : 0 ≤ coeff n (3 * derivative ℝ G) := by
          rw [dg]
          exact pos_mul (fun i _ ↦ dlpos i) (fun i hi ↦
            pos_mul (fun j hj ↦ hsq j (by omega)) (fun j hj ↦ hsq j (by omega)))
        rw [triple, coeff_derivative] at hh
        exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ coeff (n+1) G * ((n:ℝ)+1))
          (by positivity)
  refine ⟨hpos, fun n ↦ ?_, dgf⟩
  have dh : 3 * derivative ℝ (G*F⁻¹) =
      -(derivative ℝ L * G + derivative ℝ L * G) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_inv', mul_add,
      show 3 * (F⁻¹ * derivative ℝ G) = F⁻¹ * (3 * derivative ℝ G) by ring, dgf, hL]
    ring
  have hn := congrArg (coeff n) dh
  rw [triple, coeff_derivative, map_neg, map_add] at hn
  have hx : 0 ≤ coeff n (derivative ℝ L * G) :=
    pos_mul (fun i _ ↦ dlpos i) (fun i _ ↦ hpos i)
  exact nonpos_of_mul_nonpos_left (by linarith :
    coeff (n+1) (G*F⁻¹) * ((n:ℝ)+1) ≤ 0) (by positivity)

/-! ## Partial sums and finite convolution bounds -/

def J : PS := PowerSeries.mk fun _ => 1
def tot (F : PS) (n : ℕ) := coeff n (F*J)
def NN (F : PS) := ∀ i, 0 ≤ coeff i F

lemma total (F : PS) (n : ℕ) : tot F n = ∑ i ∈ range (n+1), coeff i F := by
  simp [tot,conv,J,coeff_mk]

lemma plus (F : PS) (n : ℕ) : tot F (n+1) = tot F n + coeff (n+1) F := by
  rw [total, total, sum_range_succ]

lemma start (F : PS) : tot F 0 = constantCoeff F := by
  simp [total,coeff_zero_eq_constantCoeff]

lemma nn_mul {A B : PS} (ha : NN A) (hb : NN B) : NN (A*B) :=
  fun _ ↦ pos_mul (fun i _ ↦ ha i) (fun i _ ↦ hb i)

lemma nn_tot {A : PS} (ha : NN A) (n : ℕ) : 0 ≤ tot A n := by
  rw [total]
  exact sum_nonneg fun i _ ↦ ha i

lemma mono_tot {A : PS} (ha : NN A) : Monotone (tot A) :=
  monotone_nat_of_le_succ fun n ↦ by rw [plus]; exact le_add_of_nonneg_right (ha _)

lemma total_mul (A B : PS) (n : ℕ) :
    tot (A*B) n = ∑ j ∈ range (n+1), coeff j A * tot B (n-j) := by
  unfold tot
  rw [mul_assoc, conv]

lemma upper_mul {A B : PS} (ha : NN A) (hb : NN B) (n : ℕ) :
    tot (A*B) n ≤ tot A n * tot B n := by
  rw [total_mul, total A, sum_mul]
  exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    (mono_tot hb (Nat.sub_le ..)) (ha j)

lemma lower_mul {A B : PS} (ha : NN A) (hb : NN B) (m n : ℕ) :
    tot A m * tot B n ≤ tot (A*B) (m+n) := by
  rw [total_mul, total A, sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (range_mono (show m+1 ≤ m+n+1 by omega))
    (fun j _ _ ↦ mul_nonneg (ha j) (nn_tot hb _)))
  refine sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (mono_tot hb ?_) (ha j)
  have := mem_range.mp hj
  omega

lemma cube_bounds {F G : PS} (hg : NN G) (he : G^3 = F) (n : ℕ) :
    tot F n ≤ (tot G n)^3 ∧ (tot G n)^3 ≤ tot F (3*n) := by
  rw [← he, pow_succ, sq, pow_succ, sq]
  constructor
  · exact (upper_mul (nn_mul hg hg) hg n).trans
      (mul_le_mul_of_nonneg_right (upper_mul hg hg n) (nn_tot hg n))
  · rw [show 3*n=n+n+n by omega]
    exact (mul_le_mul_of_nonneg_right (lower_mul hg hg n n) (nn_tot hg n)).trans
      (lower_mul (nn_mul hg hg) hg _ _)

lemma squeeze {A H : PS} (ha : NN A) (hh : Antitone (tot H)) (h0 : tot H 0 = 1)
    (m n : ℕ) (hm : m+m ≤ n) :
    tot A n * tot H n ≤ tot (A*H) n ∧
    tot (A*H) n ≤ tot A m * tot H m + (tot A n - tot A m) := by
  rw [total_mul]
  constructor
  · rw [total A, sum_mul]
    exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hh (Nat.sub_le ..)) (ha _)
  · have he (f : ℕ → ℝ) : (∑ i ∈ range (n+1), f i) =
        (∑ i ∈ range (m+1), f i) + ∑ i ∈ range (n-m), f (m+1+i) := by
      rw [← sum_range_add, show m+1+(n-m)=n+1 by omega]
    rw [total A n, he (fun j ↦ coeff j A), total A m, add_sub_cancel_left, sum_mul, he]
    apply add_le_add
    · refine sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hh ?_) (ha _)
      have := mem_range.mp hj
      omega
    · exact sum_le_sum fun i _ ↦ mul_le_of_le_one_right (ha _)
        ((hh (Nat.zero_le _)).trans h0.le)

def delta (F : PS) := (1-X) * (X * derivative ℝ F)

lemma geom : (1-X) * J = 1 := by
  ext n
  cases n with
  | zero => simp [J,coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_one, if_neg (by omega)]
    simp [J,coeff_mk]

lemma dtotal (F : PS) (n : ℕ) : tot (delta F) n = n * coeff n F := by
  unfold tot delta
  rw [mul_right_comm, geom, one_mul]
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

lemma dnn {F : PS} (hv : Monotone fun n : ℕ ↦ (n:ℝ) * coeff n F) : NN (delta F) := by
  intro i
  cases i with
  | zero => rw [coeff_zero_eq_constantCoeff_apply, ← start, dtotal]; simp
  | succ n =>
    have h := plus (delta F) n
    rw [dtotal,dtotal] at h
    have hx : (n:ℝ)*coeff n F ≤ (↑(n+1 : ℕ):ℝ)*coeff (n+1) F := hv (Nat.le_succ n)
    linarith

lemma single {G F H : PS} (h : 3*derivative ℝ G = derivative ℝ F * H) (n : ℕ) :
    tot (delta F * H) n = 3 * (n * coeff n G) := by
  rw [← dtotal, show delta F * H = 3 * delta G by
    unfold delta
    calc
      _ = (1-X) * (X * (derivative ℝ F * H)) := by ring
      _ = _ := by rw [← h]; ring]
  unfold tot
  rw [mul_assoc, triple]

/-! ## Binomial ratios and the Stirling limit -/

open Real Stirling

def base : PS := PowerSeries.mk fun k ↦ ((Nat.choose (3*k) k : ℝ))^2
def F : PS := rescale (16/729 : ℝ) base
def b (n : ℕ) : ℝ := coeff n F
def c : ℝ := 3 / (4 * π)
lemma cp : 0 < c := by unfold c; positivity
lemma bc (n : ℕ) : b n = (16/729 : ℝ)^n * (Nat.choose (3*n) n : ℝ)^2 := by
  rw [b,F,base,coeff_rescale,coeff_mk]
lemma b0 : b 0 = 1 := by norm_num [bc]
lemma fc : constantCoeff F = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact b0
lemma bp (n : ℕ) : 0 < b n := by
  rw [bc]
  have := Nat.choose_pos (show n ≤ 3*n by omega)
  positivity
lemma fact (n : ℕ) : (Nat.choose (3*n) n : ℝ) =
    (Nat.factorial (3*n) : ℝ) / (n.factorial * (Nat.factorial (2*n) : ℝ)) := by
  rw [Nat.cast_choose ℝ (show n ≤ 3*n by omega), show 3*n-n=2*n by omega]

def rat (x : ℝ) := 2*(3*x+1)*(3*x+2) / (9*(x+1)*(2*x+1))
set_option maxHeartbeats 800000 in
lemma br (n : ℕ) : b (n+1) = b n * rat n ^ 2 := by
  rw [bc,bc,fact,fact,show 3*(n+1)=3*n+1+1+1 by omega,
    show 2*(n+1)=2*n+1+1 by omega,pow_succ]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  unfold rat
  field_simp
  ring

lemma bm : Monotone fun n : ℕ ↦ b (n+1) / b n := by
  apply monotone_nat_of_le_succ
  intro n
  rw [br (n+1), mul_div_cancel_left₀ _ (bp _).ne',br n,mul_div_cancel_left₀ _ (bp _).ne']
  apply pow_le_pow_left₀
  · unfold rat; positivity
  unfold rat
  push_cast
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

lemma vm : Monotone fun n : ℕ ↦ (n:ℝ)*b n := by
  apply monotone_nat_of_le_succ
  intro n
  rw [br, Nat.cast_succ]
  have := bp n
  unfold rat
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

lemma wa : Antitone fun n : ℕ ↦ ((n:ℝ)+1)*b n := by
  apply antitone_nat_of_succ_le
  intro n
  rw [br, Nat.cast_succ]
  have := bp n
  unfold rat
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 800000 in
lemma stir_id (n : ℕ) (hn : 0 < n) :
    (n:ℝ) * b n = 3/4 * (stirlingSeq (3*n) / (stirlingSeq n * stirlingSeq (2*n)))^2 := by
  rw [bc,fact]
  unfold stirlingSeq
  simp only [Nat.cast_mul,Nat.cast_ofNat,pow_mul,div_pow,mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ 2*↑n),
    sq_sqrt (by positivity : (0:ℝ) ≤ 2*(3*↑n)),sq_sqrt (by positivity : (0:ℝ) ≤ 2*(2*↑n))]
  field_simp
  ring_nf
  rw [Nat.mul_comm n 2, pow_mul (27:ℝ) 2 n, pow_mul (4:ℝ) 2 n, show (27:ℝ)^2=729 by norm_num,
    show (4:ℝ)^2=16 by norm_num]

lemma vlim : Tendsto (fun n : ℕ ↦ (n:ℝ)*b n) atTop (𝓝 c) := by
  have h := tendsto_stirlingSeq_sqrt_pi
  have h3 := h.comp (tendsto_atTop_mono (f := fun n : ℕ ↦ n) (g := fun n ↦ 3*n)
    (fun n ↦ by omega) tendsto_id)
  have h2 := h.comp (tendsto_atTop_mono (f := fun n : ℕ ↦ n) (g := fun n ↦ 2*n)
    (fun n ↦ by omega) tendsto_id)
  have ht := ((h3.div (h.mul h2) (by positivity)).pow 2).const_mul (3/4:ℝ)
  rw [show 3/4*(√π/(√π*√π))^2=c by
    rw [Real.mul_self_sqrt pi_pos.le, div_pow,Real.sq_sqrt pi_pos.le]
    unfold c
    field_simp] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (stir_id n hn).symm

lemma vb (n : ℕ) : (n:ℝ)*b n ≤ c := vm.ge_of_tendsto vlim n

lemma wb (n : ℕ) : c ≤ ((n:ℝ)+1)*b n := by
  have h := vlim.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' : Tendsto b atTop (𝓝 0) := by
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_left₀ _ (by positivity)
  apply wa.le_of_tendsto _ n
  simpa only [add_zero,add_mul,one_mul] using (vlim.add h')

/-! ## Harmonic estimates for the input series -/

open Real
def B := tot F
lemma fp : NN F := fun i ↦ (bp i).le
lemma Btail (n : ℕ) : B (3*n) - B n ≤ 2*c := by
  unfold B
  rw [total,total,show 3*n+1=n+1+2*n by omega,sum_range_add,add_sub_cancel_left]
  calc
    _ ≤ ∑ _j ∈ range (2*n), c/((n:ℝ)+1) := by
      refine sum_le_sum fun j _ ↦ (le_div_iff₀ (by positivity)).2 ?_
      have hk := vb (n+1+j)
      change b _ * _ ≤ _
      push_cast at hk
      nlinarith [bp (n+1+j), mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (bp (n+1+j)).le]
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      push_cast
      have := cp
      field_simp
      linarith

lemma Bhalf (n : ℕ) : B n - B (n/2) ≤ 2*c := by
  by_cases hn : n ≤ 1
  · have : B 1 ≤ B 0 + c := by
      unfold B
      rw [plus F 0]
      have h := vb 1
      rw [Nat.cast_one,one_mul] at h
      exact add_le_add le_rfl h
    have h1 : B n ≤ B 1 := mono_tot fp hn
    have h2 : B 0 ≤ B (n/2) := mono_tot fp (Nat.zero_le _)
    linarith [cp]
  · have h : B n ≤ B (3*(n/2)) := mono_tot fp (by omega)
    linarith [Btail (n/2)]

lemma Bharm (n : ℕ) :
    c * (harmonic (n+1) : ℝ) ≤ B n ∧ B n ≤ 1 + c * (harmonic n : ℝ) := by
  induction n with
  | zero =>
    have h := wb 0
    norm_num [b0] at h
    simpa [B,start,fc,harmonic] using h
  | succ n ih =>
    have h1 := wb (n+1)
    have h2 := vb (n+1)
    push_cast at h1 h2
    have e : B (n+1) = B n + b (n+1) := plus F n
    rw [e]
    constructor
    · rw [harmonic_succ]
      push_cast
      rw [mul_add]
      apply add_le_add ih.1
      rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
      linarith
    · rw [harmonic_succ]
      push_cast
      rw [mul_add,← add_assoc]
      apply add_le_add ih.2
      rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      linarith

lemma Blog (n : ℕ) (hn : 0 < n) :
    c * log n ≤ B n ∧ B n ≤ c * log n + (1+c) := by
  obtain ⟨h1,h2⟩ := Bharm n
  constructor
  · apply le_trans _ h1
    apply mul_le_mul_of_nonneg_left _ cp.le
    exact (Real.log_le_log (by positivity)
      (show (n:ℝ) ≤ ((↑(n+1+1 : ℕ)):ℝ) by push_cast; linarith)).trans
        (log_add_one_le_harmonic (n+1))
  · linarith [mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) cp.le]

def T (n : ℕ) := (c*log n) ^ ((3:ℝ)⁻¹)
lemma Ttop : Tendsto T atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<(3:ℝ)⁻¹)).comp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop cp)

lemma Tp {n : ℕ} (hn : 1 < n) : 0 < T n :=
  Real.rpow_pos_of_pos (mul_pos cp (log_pos (by exact_mod_cast hn))) _

lemma Tc {n : ℕ} (hn : 1 < n) : T n ^ 3 = c*log n := by
  simpa [T] using Real.rpow_inv_natCast_pow
    (mul_pos cp (log_pos (show (1:ℝ) < n by exact_mod_cast hn))).le (by decide : (3:ℕ) ≠ 0)

lemma scaled (a : ℝ) : Tendsto (fun n : ℕ ↦ (c * log n + a) / T n ^ 3) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := a)).div_atTop
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop cp)
  have hh := h.const_add 1
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  change 1 + a / (c*log n) = _
  rw [Tc hn, add_div,div_self (mul_pos cp (log_pos (by exact_mod_cast hn))).ne']

lemma Blim : Tendsto (fun n ↦ B n / T n ^ 3) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (scaled 0) (scaled (1+c))
  · filter_upwards [eventually_gt_atTop 1] with n hn
    rw [add_zero]
    exact div_le_div_of_nonneg_right (Blog n (by omega)).1 (pow_nonneg (Tp hn).le _)
  · filter_upwards [eventually_gt_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (Blog n (by omega)).2 (pow_nonneg (Tp hn).le _)

lemma half_lim : Tendsto (fun n ↦ B (n/2) / T n ^ 3) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (scaled (-2*c)) Blim
  · filter_upwards [eventually_gt_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (by linarith [(Blog n (by omega)).1, Bhalf n])
      (pow_nonneg (Tp hn).le _)
  · filter_upwards [eventually_gt_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (mono_tot fp (Nat.div_le_self ..)) (pow_nonneg (Tp hn).le _)

/-! ## Two squeezes and a bound for the last half of the convolution -/

open Real
lemma Ulim {G : PS} (hg : NN G) (he : G^3 = F) :
    Tendsto (fun n ↦ tot G n / T n) atTop (𝓝 1) := by
  have h : Tendsto (fun n ↦ (tot G n / T n)^3) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' Blim (scaled (1+3*c))
    · filter_upwards [eventually_gt_atTop 1] with n hn
      rw [div_pow]
      exact div_le_div_of_nonneg_right (cube_bounds hg he n).1 (pow_nonneg (Tp hn).le _)
    · filter_upwards [eventually_gt_atTop 1] with n hn
      rw [div_pow]
      apply div_le_div_of_nonneg_right _ (pow_nonneg (Tp hn).le _)
      apply (cube_bounds hg he n).2.trans
      change B (3*n) ≤ _
      linarith [Btail n,(Blog n (by omega)).2]
  have hh := h.rpow_const (p := ((3:ℕ):ℝ)⁻¹) (Or.inl one_ne_zero)
  rw [one_rpow] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  exact Real.pow_rpow_inv_natCast (div_nonneg (nn_tot hg n) (Tp hn).le) (by decide)

lemma Bpos (n : ℕ) : 0 < B n := by
  have h : B 0 ≤ B n := mono_tot fp (Nat.zero_le n)
  rw [show B 0 = 1 by rw [B, start, fc]] at h
  linarith

def v (n : ℕ) := (n:ℝ)*b n
lemma vp (n : ℕ) : 0 ≤ v n := mul_nonneg (Nat.cast_nonneg _) (bp _).le

lemma vhalf : Tendsto (fun n ↦ v (n/2)) atTop (𝓝 c) := by
  have ht : Tendsto (fun n : ℕ ↦ n/2) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  exact vlim.comp ht

lemma gap (n : ℕ) (hn : 0 < n) : v n - v (n/2) ≤ 2*c / n := by
  let m := n/2
  have hm : (n:ℝ) ≤ 2*((m:ℝ)+1) := by
    exact_mod_cast (show n ≤ 2*(m+1) by unfold m; omega)
  have hw := wb m
  have hv := vb n
  change v n - v m ≤ _
  calc
    _ ≤ c - v m := sub_le_sub_right hv _
    _ ≤ c / ((m:ℝ)+1) := by
      rw [le_div_iff₀ (by positivity)]
      unfold v
      nlinarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) m)]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hm cp.le]

lemma tail_lim : Tendsto (fun n ↦ (v n - v (n/2))*T n^2) atTop (𝓝 0) := by
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (2*c^2)
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards with n
    exact mul_nonneg (sub_nonneg.mpr (vm (Nat.div_le_self ..))) (sq_nonneg _)
  · filter_upwards [eventually_gt_atTop 1,Ttop.eventually (eventually_ge_atTop 1)]
      with n hn ht
    change _ ≤ 2*c^2*(log n / n)
    calc
      _ ≤ (2*c/n) * T n^3 := by
        have := cp
        exact mul_le_mul (gap n (by omega)) (pow_le_pow_right₀ ht (by decide))
          (sq_nonneg _) (by positivity)
      _ = _ := by rw [Tc hn]; ring

def lo (G : PS) (n : ℕ) := ((tot G n - 2*c) / T n) / (B n / T n^3)
def hi (G : PS) (n : ℕ) := (tot G n / T n) / (B (n/2) / T n^3)

lemma scaled_bounds {G H : PS} (hg : NN G) (hf : F*H = G) (hh : Antitone (tot H))
    (h0 : tot H 0 = 1) (n : ℕ) (hn : 1 < n) :
    lo G n ≤ tot H n * T n^2 ∧ tot H (n/2) * T n^2 ≤ hi G n := by
  have hx := (squeeze fp hh h0 n (2*n) (by omega)).2
  have hy := (squeeze fp hh h0 0 (n/2) (by omega)).1
  rw [hf] at hx hy
  have ht := Tp hn
  have h1 := Bpos n
  have h2 := Bpos (n/2)
  unfold lo hi
  constructor
  · have hu : tot G n ≤ tot G (2*n) := by
      exact mono_tot hg (by omega)
    have hb : B (2*n) ≤ B (3*n) := mono_tot fp (by omega)
    change tot G (2*n) ≤ B n * tot H n + (B (2*n) - B n) at hx
    have hle : tot G n - 2*c ≤ B n * tot H n := by linarith [Btail n]
    field_simp
    nlinarith
  · change B (n/2) * tot H (n/2) ≤ tot G (n/2) at hy
    have hu : tot G (n/2) ≤ tot G n := mono_tot hg (by omega)
    field_simp
    nlinarith

/-! ## The normalized limit and the original generating function -/

open Real

lemma root_const {G A : PS} (hg : G^3 = A) (ha : constantCoeff A = 1) :
    constantCoeff G = 1 := by
  have hh := congrArg (constantCoeff (R := ℝ)) hg
  rw [map_pow,ha] at hh
  have ht : 0 < constantCoeff G ^ 2 + constantCoeff G + 1 := by
    nlinarith [sq_nonneg (constantCoeff G + 1/2)]
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show (constantCoeff G - 1) *
    (constantCoeff G ^ 2 + constantCoeff G + 1) = 0 by nlinarith)).resolve_right ht.ne'

lemma normalized {G : PS} (he : G^3 = F) :
    Tendsto (fun n : ℕ ↦ 3 * ((n:ℝ)*coeff n G) * T n ^ 2) atTop (𝓝 c) := by
  let H := G*F⁻¹
  obtain ⟨hp,hm,hd⟩ := signs F G fc he (kaluza F fc bp bm)
  have h0 : tot H 0 = 1 := by
    rw [start]
    unfold H
    rw [map_mul,constantCoeff_inv,fc,root_const he fc,inv_one,mul_one]
  have ha : Antitone (tot H) := antitone_nat_of_succ_le fun n ↦ by
    rw [plus]
    exact add_le_of_nonpos_right (hm n)
  have hf : F * H = G := by
    unfold H
    rw [mul_left_comm,PowerSeries.mul_inv_cancel _ (by rw [fc]; norm_num),mul_one]
  have hu := Ulim hp he
  have hhi : Tendsto (hi G) atTop (𝓝 1) := by
    have t := hu.div half_lim one_ne_zero
    rw [div_one] at t
    exact t
  have hlo : Tendsto (lo G) atTop (𝓝 1) := by
    have hz := (tendsto_const_nhds (x := 2*c)).div_atTop Ttop
    have t := (hu.sub hz).div Blim one_ne_zero
    rw [sub_zero,div_one] at t
    apply t.congr'
    filter_upwards with n
    simp only [lo,Pi.div_apply,sub_div]
  have low : Tendsto (fun n ↦ v n * lo G n) atTop (𝓝 c) := by
    have t := vlim.mul hlo
    rw [mul_one] at t
    exact t
  have high := (vhalf.mul hhi).add tail_lim
  rw [mul_one,add_zero] at high
  have bound (n : ℕ) :=
    squeeze (dnn vm) ha h0 (n/2) n (by omega)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hh := (bound n).1
    rw [dtotal, single hd] at hh
    apply le_trans (mul_le_mul_of_nonneg_left (scaled_bounds hp hf ha h0 n hn).1 (vp n))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hh := (bound n).2
    rw [dtotal,dtotal,single hd] at hh
    apply le_trans (mul_le_mul_of_nonneg_right hh (sq_nonneg (T n)))
    rw [add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (scaled_bounds hp hf ha h0 n hn).2
      (vp _)) le_rfl

def prediction (n : ℕ) : ℝ :=
  (729/16:ℝ)^n / ((36*π)^((3:ℝ)⁻¹) * n * (log n)^((2:ℝ)/3))

lemma factor (n : ℕ) (hn : 1 < n) :
    (36*π)^((3:ℝ)⁻¹) * (log n)^((2:ℝ)/3) = 3*T n^2/c := by
  have hp := Tp hn
  have hc := cp
  have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have cube (x : ℝ) (hx : 0 ≤ x) : (x ^ ((3:ℝ)⁻¹))^3 = x := by
    simpa using Real.rpow_inv_natCast_pow hx (by decide : (3:ℕ) ≠ 0)
  have aux : ((36*π)^((3:ℝ)⁻¹) * (log n)^((2:ℝ)/3))^3 = (3*T n^2/c)^3 := by
    rw [mul_pow,cube _ (by positivity),← Real.rpow_mul_natCast hl.le,
      show (2:ℝ)/3 * (↑(3:ℕ) : ℝ) = (↑(2:ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      div_pow,mul_pow,← pow_mul,show (2:ℕ)*3 = 3*2 by decide,pow_mul,Tc hn]
    unfold c
    field_simp
    ring
  apply_fun (fun x : ℝ ↦ x^((↑(3:ℕ):ℝ)⁻¹)) at aux
  rw [Real.pow_rpow_inv_natCast (by positivity) (by decide),
    Real.pow_rpow_inv_natCast (by positivity) (by decide)] at aux
  exact aux

lemma base_const : constantCoeff base = 1 := by norm_num [base,constantCoeff_mk]

theorem uniqueRoot : ∃! G : PS, G^3 = base := by
  obtain ⟨G,hg⟩ := root_exists base base_const
  refine ⟨G,hg,fun A ha ↦ ?_⟩
  let D := A^2 + A*G + G^2
  have hu : constantCoeff D ≠ 0 := by
    unfold D
    rw [map_add,map_add,map_mul,map_pow,map_pow,root_const ha base_const,root_const hg base_const]
    norm_num
  apply sub_eq_zero.mp
  have hr : (A-G)*D = 0 := by
    unfold D
    calc
      _ = A^3-G^3 := by ring
      _ = 0 := by rw [ha,hg,sub_self]
  rw [← mul_one (A-G),← PowerSeries.mul_inv_cancel D hu,← mul_assoc,hr,zero_mul]

theorem asymptotic (G : PS) (hg : G^3 = base) :
    Tendsto (fun n : ℕ ↦ coeff n G / prediction n) atTop (𝓝 1) := by
  have he : (rescale (16/729:ℝ) G)^3 = F := by rw [← map_pow,hg]; rfl
  have h := (normalized he).div_const c
  rw [div_self cp.ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [coeff_rescale, prediction, mul_right_comm _ (n:ℝ) ((log n)^((2:ℝ)/3)), factor n hn,
    show (16/729:ℝ) = (729/16:ℝ)⁻¹ by norm_num, inv_pow,div_div_eq_mul_div]
  ring

/-- The coefficient of the real cube root divided by Kotěšovec's
    proposed equivalent tends to one. -/
theorem main (G : PowerSeries ℝ)
    (h : ∀ k : ℕ, coeff k (G ^ 3) = (Nat.choose (3*k) k : ℝ)^2) :
    Tendsto (fun n : ℕ ↦ coeff n G /
      ((729/16:ℝ)^n / ((36 * Real.pi)^((1:ℝ)/3) * n * (Real.log n)^((2:ℝ)/3))))
      atTop (𝓝 1) := by
  have he : G ^ 3 = base := by
    ext k
    rw [h, base, coeff_mk]
  simpa only [prediction, one_div] using asymptotic G he

#print axioms uniqueRoot
#print axioms asymptotic
#print axioms main

end A403472
