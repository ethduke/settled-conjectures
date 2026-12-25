import Mathlib

/-!
# A318199: eighteen consecutive increasing terms

OEIS A318199, https://oeis.org/A318199: a(n) is the largest m with m ^ n ≤ n ^ prime(n).
The entry records the conjecture that the sequence has no 18 consecutive increasing terms.
-/

namespace A318199

/-- a(n), with `Nat.nth Nat.Prime (n - 1)` the n-th prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.findGreatest (fun m => m ^ n ≤ n ^ Nat.nth Nat.Prime (n - 1)) (n ^ Nat.nth Nat.Prime (n - 1))

end A318199

/-!
Disproof of the conjecture recorded in OEIS A318199: the 18 terms a(10073436), ..., a(10073453)
are strictly increasing. The prime indices are certified by a segmented sieve on big natural
numbers (verified below, evaluated by the kernel), and the 34 inequalities between huge powers by
truncated (mantissa, exponent) arithmetic with proved one-sided error.
-/
namespace A318199

/-- value of a (mantissa, exponent) pair -/
def val (x : ℕ × ℕ) : ℕ := x.1 * 2 ^ x.2

def tlo (P : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 >>> (x.1.log2 + 1 - P), x.2 + (x.1.log2 + 1 - P))

def thi (P : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 + 2 ^ (x.1.log2 + 1 - P) - 1) >>> (x.1.log2 + 1 - P), x.2 + (x.1.log2 + 1 - P))

theorem tlo_le (P : ℕ) (x : ℕ × ℕ) : val (tlo P x) ≤ val x := by
  obtain ⟨M, e⟩ := x
  simp only [val, tlo, Nat.shiftRight_eq_div_pow]
  generalize M.log2 + 1 - P = s
  rw [Nat.add_comm e s, pow_add, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self M (2 ^ s))

theorem le_thi (P : ℕ) (x : ℕ × ℕ) : val x ≤ val (thi P x) := by
  obtain ⟨M, e⟩ := x
  simp only [val, thi, Nat.shiftRight_eq_div_pow]
  generalize M.log2 + 1 - P = s
  rw [Nat.add_comm e s, pow_add, ← mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  have ht : 0 < 2 ^ s := by positivity
  generalize 2 ^ s = t at ht ⊢
  have h1 := Nat.div_add_mod (M + t - 1) t
  have h2 := Nat.mod_lt (M + t - 1) ht
  rw [Nat.mul_comm] at h1
  generalize (M + t - 1) / t * t = u at h1 ⊢
  omega

def stepLo (P b : ℕ) (h : ℕ × ℕ) (odd : Bool) : ℕ × ℕ :=
  if odd then tlo P ((tlo P (h.1 * h.1, 2 * h.2)).1 * b, (tlo P (h.1 * h.1, 2 * h.2)).2)
  else tlo P (h.1 * h.1, 2 * h.2)

def stepHi (P b : ℕ) (h : ℕ × ℕ) (odd : Bool) : ℕ × ℕ :=
  if odd then thi P ((thi P (h.1 * h.1, 2 * h.2)).1 * b, (thi P (h.1 * h.1, 2 * h.2)).2)
  else thi P (h.1 * h.1, 2 * h.2)

def powLo (P b : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 0)
  | f + 1, k => stepLo P b (powLo P b f (k / 2)) (k % 2 == 1)

def powHi (P b : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 0)
  | f + 1, k => stepHi P b (powHi P b f (k / 2)) (k % 2 == 1)

theorem val_sq (h : ℕ × ℕ) : val (h.1 * h.1, 2 * h.2) = val h ^ 2 := by
  simp only [val]; ring

theorem powLo_le (P b : ℕ) : ∀ f k, k < 2 ^ f → val (powLo P b f k) ≤ b ^ k := by
  intro f
  induction f with
  | zero => intro k hk; have : k = 0 := by simpa using hk
            subst this; simp [powLo, val]
  | succ f ih =>
    intro k hk
    have hk2 : k / 2 < 2 ^ f := by rw [pow_succ] at hk; omega
    have h0 := ih (k / 2) hk2
    have hsq : val (tlo P ((powLo P b f (k / 2)).1 * (powLo P b f (k / 2)).1,
        2 * (powLo P b f (k / 2)).2)) ≤ b ^ (2 * (k / 2)) := by
      refine (tlo_le P _).trans ?_
      rw [val_sq, pow_mul']
      exact Nat.pow_le_pow_left h0 2
    simp only [powLo, stepLo]
    rcases Nat.mod_two_eq_zero_or_one k with hm | hm
    · have hk' : 2 * (k / 2) = k := by omega
      simp only [hm]
      rw [hk'] at hsq
      simpa using hsq
    · have hk' : 2 * (k / 2) + 1 = k := by omega
      simp only [hm]
      refine (tlo_le P _).trans ?_
      have : val ((tlo P ((powLo P b f (k / 2)).1 * (powLo P b f (k / 2)).1,
          2 * (powLo P b f (k / 2)).2)).1 * b,
          (tlo P ((powLo P b f (k / 2)).1 * (powLo P b f (k / 2)).1,
          2 * (powLo P b f (k / 2)).2)).2) =
          val (tlo P ((powLo P b f (k / 2)).1 * (powLo P b f (k / 2)).1,
          2 * (powLo P b f (k / 2)).2)) * b := by
        simp only [val]; ring
      have hb : b ^ k = b ^ (2 * (k / 2)) * b := by rw [← pow_succ, hk']
      rw [this, hb]
      exact Nat.mul_le_mul_right b hsq

theorem le_powHi (P b : ℕ) : ∀ f k, k < 2 ^ f → b ^ k ≤ val (powHi P b f k) := by
  intro f
  induction f with
  | zero => intro k hk; have : k = 0 := by simpa using hk
            subst this; simp [powHi, val]
  | succ f ih =>
    intro k hk
    have hk2 : k / 2 < 2 ^ f := by rw [pow_succ] at hk; omega
    have h0 := ih (k / 2) hk2
    have hsq : b ^ (2 * (k / 2)) ≤ val (thi P ((powHi P b f (k / 2)).1 * (powHi P b f (k / 2)).1,
        2 * (powHi P b f (k / 2)).2)) := by
      refine le_trans ?_ (le_thi P _)
      rw [val_sq, pow_mul']
      exact Nat.pow_le_pow_left h0 2
    simp only [powHi, stepHi]
    rcases Nat.mod_two_eq_zero_or_one k with hm | hm
    · have hk' : 2 * (k / 2) = k := by omega
      simp only [hm]
      rw [hk'] at hsq
      simpa using hsq
    · have hk' : 2 * (k / 2) + 1 = k := by omega
      simp only [hm]
      refine le_trans ?_ (le_thi P _)
      have : val ((thi P ((powHi P b f (k / 2)).1 * (powHi P b f (k / 2)).1,
          2 * (powHi P b f (k / 2)).2)).1 * b,
          (thi P ((powHi P b f (k / 2)).1 * (powHi P b f (k / 2)).1,
          2 * (powHi P b f (k / 2)).2)).2) =
          val (thi P ((powHi P b f (k / 2)).1 * (powHi P b f (k / 2)).1,
          2 * (powHi P b f (k / 2)).2)) * b := by
        simp only [val]; ring
      have hb : b ^ k = b ^ (2 * (k / 2)) * b := by rw [← pow_succ, hk']
      rw [this, hb]
      exact Nat.mul_le_mul_right b hsq

/-- decidable strict comparison of two (mantissa, exponent) pairs -/
def ltv (x y : ℕ × ℕ) : Bool :=
  if x.2 ≤ y.2 then decide (x.1 < y.1 * 2 ^ (y.2 - x.2))
  else decide (x.1 * 2 ^ (x.2 - y.2) < y.1)

theorem ltv_sound (x y : ℕ × ℕ) (h : ltv x y = true) : val x < val y := by
  obtain ⟨a, e⟩ := x
  obtain ⟨c, g⟩ := y
  simp only [ltv] at h
  simp only [val]
  split_ifs at h with hle
  · have h' : a < c * 2 ^ (g - e) := by simpa using h
    have hg : g = (g - e) + e := by omega
    rw [hg, pow_add, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h' (by positivity)
  · have h' : a * 2 ^ (e - g) < c := by simpa using h
    have he : e = (e - g) + g := by omega
    rw [he, pow_add, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h' (by positivity)

theorem pow_lt_pow_of_check (P f a k c l : ℕ) (hk : k < 2 ^ f) (hl : l < 2 ^ f)
    (h : ltv (powHi P a f k) (powLo P c f l) = true) : a ^ k < c ^ l :=
  lt_of_le_of_lt (le_powHi P a f k hk) (lt_of_lt_of_le (ltv_sound _ _ h) (powLo_le P c f l hl))

/-- SWAR popcount on a 2^k-bit word -/
def pc (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | f + 1, x, w =>
    pc k f ((x &&& ((2 ^ (2 ^ k) - 1) / (2 ^ w + 1))) +
      ((x >>> w) &&& ((2 ^ (2 ^ k) - 1) / (2 ^ w + 1)))) (2 * w)

theorem land_split (c u v x y : ℕ) (hu : u < 2 ^ c) (hv : v < 2 ^ c) :
    (u + 2 ^ c * x) &&& (v + 2 ^ c * y) = (u &&& v) + 2 ^ c * (x &&& y) := by
  have huv : u &&& v < 2 ^ c := Nat.and_lt_two_pow _ hv
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.add_comm u, Nat.add_comm v, Nat.add_comm (u &&& v), Nat.testBit_and,
    Nat.testBit_two_pow_mul_add _ hu, Nat.testBit_two_pow_mul_add _ hv,
    Nat.testBit_two_pow_mul_add _ huv]
  split_ifs <;> simp [Nat.testBit_and]

/-- the mask with ones in the even base-B digits, F double-digits -/
def mk (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | F + 1 => (B - 1) + B * B * mk B F

theorem mk_mul (B : ℕ) (hB : 1 ≤ B) : ∀ F, (B + 1) * mk B F = B ^ (2 * F) - 1 := by
  intro F
  induction F with
  | zero => simp [mk]
  | succ F ih =>
    have h1 : 1 ≤ B ^ (2 * F) := Nat.one_le_pow _ _ hB
    have h2 : B ^ (2 * (F + 1)) = B * B * B ^ (2 * F) := by ring
    simp only [mk]
    rw [h2]
    obtain ⟨t, ht⟩ : ∃ t, B ^ (2 * F) = t + 1 := ⟨B ^ (2 * F) - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
    rw [ht] at ih ⊢
    simp only [Nat.add_sub_cancel] at ih
    subst hb
    simp only [Nat.add_sub_cancel]
    have : (b + 1 + 1) * (b + (b + 1) * (b + 1) * mk (b + 1) F) =
        (b + 1 + 1) * b + (b + 1) * (b + 1) * ((b + 1 + 1) * mk (b + 1) F) := by ring
    rw [this, ih]
    have h3 : (b + 1) * (b + 1) * (t + 1) = (b + 1 + 1) * b + (b + 1) * (b + 1) * t + 1 := by ring
    rw [h3]; rfl

theorem mk_eq (B : ℕ) (hB : 1 ≤ B) (F : ℕ) : mk B F = (B ^ (2 * F) - 1) / (B + 1) := by
  rw [← mk_mul B hB F, Nat.mul_div_cancel_left _ (by omega)]

def evens : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evens t

def ps : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: b :: t => (a + b) :: ps t

theorem evens_cons (b : ℕ) (t : List ℕ) : evens (b :: t) = b :: evens t.tail := by
  cases t <;> simp [evens]

theorem ofDigits_ps (C : ℕ) (L : List ℕ) :
    Nat.ofDigits C (evens L) + Nat.ofDigits C (evens L.tail) = Nat.ofDigits C (ps L) := by
  induction L using ps.induct with
  | case1 => simp [evens, ps]
  | case2 a => simp [evens, ps]
  | case3 a b t ih =>
    simp only [evens, ps, List.tail_cons, evens_cons, Nat.ofDigits_cons]
    rw [← ih]; push_cast; ring

theorem ps_sum (L : List ℕ) : (ps L).sum = L.sum := by
  induction L using ps.induct with
  | case1 => simp [ps]
  | case2 a => simp [ps]
  | case3 a b t ih => simp [ps, ih]; ring

theorem ps_length (L : List ℕ) (F : ℕ) (h : L.length ≤ 2 * F) : (ps L).length ≤ F := by
  induction L using ps.induct generalizing F with
  | case1 => simp [ps]
  | case2 a => simp [ps] at h ⊢; omega
  | case3 a b t ih =>
    simp only [ps, List.length_cons] at h ⊢
    have := ih (F - 1) (by omega)
    omega

theorem ps_bound (L : List ℕ) (c : ℕ) (h : ∀ d ∈ L, d ≤ c) : ∀ d ∈ ps L, d ≤ 2 * c := by
  induction L using ps.induct with
  | case1 => simp [ps]
  | case2 a => intro d hd; simp [ps] at hd; rw [hd]; have := h a (by simp); omega
  | case3 a b t ih =>
    intro d hd
    simp only [ps, List.mem_cons] at hd
    rcases hd with hd | hd
    · have := h a (by simp); have := h b (by simp); omega
    · exact ih (fun d hd => h d (by simp [hd])) d hd

theorem land_mk (w : ℕ) : ∀ (F : ℕ) (L : List ℕ), L.length ≤ 2 * F → (∀ d ∈ L, d < 2 ^ w) →
    Nat.ofDigits (2 ^ w) L &&& mk (2 ^ w) F = Nat.ofDigits (2 ^ w * 2 ^ w) (evens L) := by
  intro F
  induction F with
  | zero =>
    intro L hL _
    have : L = [] := by simpa using hL
    subst this; simp [evens, mk]
  | succ F ih =>
    intro L hL hd
    have hB : 0 < 2 ^ w := by positivity
    have hBB : 2 ^ w * 2 ^ w = 2 ^ (w + w) := by rw [pow_add]
    match L, hL, hd with
    | [], _, _ => simp [evens]
    | [a], _, hd =>
      have ha : a < 2 ^ w := hd a (by simp)
      have ha2 : a < 2 ^ (w + w) := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))
      have hm : 2 ^ w - 1 < 2 ^ (w + w) :=
        lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) (by omega : w ≤ w + w))
      have h := land_split (w + w) a (2 ^ w - 1) 0 (mk (2 ^ w) F) ha2 hm
      simp only [evens, mk, Nat.ofDigits_singleton, hBB]
      simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_and] at h
      rw [h, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]
    | a :: b :: t, hL, hd =>
      have ha : a < 2 ^ w := hd a (by simp)
      have hb : b < 2 ^ w := hd b (by simp)
      have hab : a + 2 ^ w * b < 2 ^ (w + w) := by
        rw [pow_add]; nlinarith
      have hm : 2 ^ w - 1 < 2 ^ (w + w) :=
        lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) (by omega : w ≤ w + w))
      have hrec := ih t (by simp at hL; omega) (fun d hd' => hd d (by simp [hd']))
      have h := land_split (w + w) (a + 2 ^ w * b) (2 ^ w - 1)
        (Nat.ofDigits (2 ^ w) t) (mk (2 ^ w) F) hab hm
      have e1 : Nat.ofDigits (2 ^ w) (a :: b :: t) =
          (a + 2 ^ w * b) + 2 ^ (w + w) * Nat.ofDigits (2 ^ w) t := by
        simp only [Nat.ofDigits_cons, pow_add]; push_cast; ring
      have e2 : (a + 2 ^ w * b) &&& (2 ^ w - 1) = a := by
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      have key : Nat.ofDigits (2 ^ w) (a :: b :: t) &&& mk (2 ^ w) (F + 1) =
          a + 2 ^ (w + w) * Nat.ofDigits (2 ^ w * 2 ^ w) (evens t) := by
        rw [e1]
        show _ &&& (2 ^ w - 1 + 2 ^ w * 2 ^ w * mk (2 ^ w) F) = _
        rw [hBB, h, e2, hrec, hBB]
      rw [key, hBB]
      simp [evens, Nat.ofDigits_cons]

theorem shift_ofDigits (w : ℕ) (L : List ℕ) (hd : ∀ d ∈ L, d < 2 ^ w) :
    Nat.ofDigits (2 ^ w) L >>> w = Nat.ofDigits (2 ^ w) L.tail := by
  cases L with
  | nil => simp
  | cons a t =>
    have ha : a < 2 ^ w := hd a (by simp)
    simp only [List.tail_cons, Nat.ofDigits_cons, Nat.shiftRight_eq_div_pow]
    push_cast
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, Nat.zero_add]

theorem pc_step (w F : ℕ) (L : List ℕ) (hL : L.length ≤ 2 * F) (hd : ∀ d ∈ L, d < 2 ^ w) :
    (Nat.ofDigits (2 ^ w) L &&& mk (2 ^ w) F) + ((Nat.ofDigits (2 ^ w) L >>> w) &&& mk (2 ^ w) F)
      = Nat.ofDigits (2 ^ (2 * w)) (ps L) := by
  rw [shift_ofDigits w L hd, land_mk w F L hL hd,
    land_mk w F L.tail (by simp; omega) (fun d h => hd d (List.mem_of_mem_tail h)),
    ofDigits_ps, two_mul, pow_add]

theorem pc_spec (k : ℕ) : ∀ (f i : ℕ) (L : List ℕ), i + f = k → L.length ≤ 2 ^ f →
    (∀ d ∈ L, d ≤ 2 ^ i) → pc k f (Nat.ofDigits (2 ^ (2 ^ i)) L) (2 ^ i) = L.sum := by
  intro f
  induction f with
  | zero =>
    intro i L _ hL _
    match L, hL with
    | [], _ => simp [pc]
    | [a], _ => simp [pc]
    | _ :: _ :: _, hL => simp at hL
  | succ f ih =>
    intro i L hik hL hd
    have hlt : ∀ d ∈ L, d < 2 ^ (2 ^ i) := fun d h =>
      lt_of_le_of_lt (hd d h) (Nat.pow_lt_pow_right (by omega) Nat.lt_two_pow_self)
    have hm : (2 ^ (2 ^ k) - 1) / (2 ^ (2 ^ i) + 1) = mk (2 ^ (2 ^ i)) (2 ^ f) := by
      rw [mk_eq _ (Nat.one_le_two_pow), ← pow_mul]
      congr 2
      rw [← hik]; ring
    have hL' : L.length ≤ 2 * 2 ^ f := by rw [pow_succ] at hL; omega
    simp only [pc]
    rw [hm, pc_step (2 ^ i) (2 ^ f) L hL' hlt]
    have e : 2 * 2 ^ i = 2 ^ (i + 1) := by ring
    rw [e, ih (i + 1) (ps L) (by omega) (ps_length L _ hL')
      (by rw [pow_succ, Nat.mul_comm]; exact ps_bound L _ hd), ps_sum]

theorem pc_eq (k x : ℕ) (hx : x < 2 ^ (2 ^ k)) : pc k k x 1 = (Nat.digits 2 x).sum := by
  have h := pc_spec k k 0 (Nat.digits 2 x) (by omega)
    ((Nat.digits_length_le_iff (by omega) x).mpr hx)
    (fun d hd => by have := Nat.digits_lt_base (by omega : 1 < 2) hd; simp; omega)
  simpa [Nat.ofDigits_digits] using h

/-- bits at 0, p, 2p, ..., (k-1)p -/
def rp (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => rp p k + 2 ^ (p * k)

theorem rp_mul (p : ℕ) : ∀ k, (2 ^ p - 1) * rp p k = 2 ^ (p * k) - 1 := by
  intro k
  induction k with
  | zero => simp [rp]
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (p * k) := Nat.one_le_two_pow
    have h3 : 2 ^ (p * (k + 1)) = 2 ^ p * 2 ^ (p * k) := by rw [← pow_add]; ring_nf
    simp only [rp]
    rw [Nat.mul_add, ih, h3]
    obtain ⟨u, hu⟩ : ∃ u, 2 ^ p = u + 1 := ⟨2 ^ p - 1, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, 2 ^ (p * k) = v + 1 := ⟨2 ^ (p * k) - 1, by omega⟩
    rw [hu, hv]
    simp only [Nat.add_sub_cancel]
    have : (u + 1) * (v + 1) = v + u * (v + 1) + 1 := by ring
    rw [this]; rfl

theorem rp_eq (p k : ℕ) (hp : 1 ≤ p) : (2 ^ (p * k) - 1) / (2 ^ p - 1) = rp p k := by
  have h : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp
  rw [← rp_mul p k, Nat.mul_div_cancel_left _ (by omega)]

theorem rp_lt (p : ℕ) (hp : 1 ≤ p) : ∀ k, rp p k < 2 ^ (p * k) := by
  intro k
  have h : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp
  have h1 := rp_mul p k
  have h2 : 1 ≤ 2 ^ (p * k) := Nat.one_le_two_pow
  have h3 : rp p k ≤ (2 ^ p - 1) * rp p k := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem rp_testBit (p : ℕ) (hp : 1 ≤ p) : ∀ k j, (rp p k).testBit j = true ↔ p ∣ j ∧ j < p * k := by
  intro k
  induction k with
  | zero => intro j; simp [rp]
  | succ k ih =>
    intro j
    have e : rp p (k + 1) = 2 ^ (p * k) * 1 + rp p k := by simp [rp]; ring
    rw [e, Nat.testBit_two_pow_mul_add _ (rp_lt p hp k)]
    split_ifs with hj
    · rw [ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [Nat.mul_succ]; omega⟩
      · rintro ⟨h1, _⟩; exact ⟨h1, hj⟩
    · have hj' : p * k ≤ j := by omega
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · intro h
        have : j = p * k := by omega
        subst this
        exact ⟨Dvd.intro k rfl, by rw [Nat.mul_succ]; omega⟩
      · rintro ⟨⟨t, rfl⟩, h2⟩
        have h3 : k ≤ t := Nat.le_of_mul_le_mul_left hj' (by omega)
        have h4 : t < k + 1 := Nat.lt_of_mul_lt_mul_left h2
        have : t = k := by omega
        subst this; omega

/-- mask of multiples of p (from p*p on) inside [a, a+S), bit i ↔ a+i -/
def mark (a S p : ℕ) : ℕ :=
  if max (p * p) (((a + p - 1) / p) * p) - a < S then
    ((2 ^ (p * ((S - (max (p * p) (((a + p - 1) / p) * p) - a) + p - 1) / p)) - 1) / (2 ^ p - 1)) <<<
      (max (p * p) (((a + p - 1) / p) * p) - a)
  else 0

theorem mark_testBit (a S p i : ℕ) (hp : 1 ≤ p) (hi : i < S) :
    (mark a S p).testBit i = true ↔ p ∣ a + i ∧ p * p ≤ a + i := by
  -- c = least multiple of p that is ≥ a
  have hc1 : a ≤ ((a + p - 1) / p) * p := by
    have h1 := Nat.div_add_mod (a + p - 1) p
    have h2 := Nat.mod_lt (a + p - 1) (by omega : 0 < p)
    rw [Nat.mul_comm] at h1
    generalize (a + p - 1) / p * p = u at h1 ⊢
    omega
  have hc2 : ∀ n, a ≤ n → p ∣ n → ((a + p - 1) / p) * p ≤ n := by
    rintro n hn ⟨t, rfl⟩
    rw [Nat.mul_comm p t]
    refine Nat.mul_le_mul_right p ?_
    have h7 : (a + p - 1) / p < t + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have : (t + 1) * p = p * t + p := by ring
      omega
    omega
  have hcd : p ∣ ((a + p - 1) / p) * p := Dvd.intro_left _ rfl
  have hsd : p ∣ max (p * p) (((a + p - 1) / p) * p) := by
    rcases max_choice (p * p) (((a + p - 1) / p) * p) with h | h <;> rw [h]
    · exact Dvd.intro _ rfl
    · exact hcd
  have hsa : a ≤ max (p * p) (((a + p - 1) / p) * p) := le_trans hc1 (le_max_right _ _)
  unfold mark
  generalize hst : max (p * p) (((a + p - 1) / p) * p) = st at hsd hsa ⊢
  split_ifs with hoff
  · rw [Nat.testBit_shiftLeft, rp_eq p _ hp]
    simp only [Bool.and_eq_true, decide_eq_true_eq, rp_testBit p hp]
    constructor
    · rintro ⟨h1, h2, _⟩
      have hd : p ∣ a + i := by
        have : a + i = (i - (st - a)) + st := by omega
        rw [this]; exact Dvd.dvd.add h2 hsd
      refine ⟨hd, ?_⟩
      have : st ≤ a + i := by omega
      exact le_trans (by rw [← hst]; exact le_max_left _ _) this
    · rintro ⟨h1, h2⟩
      have h3 : st ≤ a + i := by
        rw [← hst]; exact max_le h2 (hc2 _ (by omega) h1)
      refine ⟨by omega, ?_, ?_⟩
      · have : i - (st - a) = a + i - st := by omega
        rw [this]; exact Nat.dvd_sub h1 hsd
      · have h4 : i - (st - a) < S - (st - a) := by omega
        refine lt_of_lt_of_le h4 ?_
        have h5 := Nat.div_add_mod (S - (st - a) + p - 1) p
        have h6 := Nat.mod_lt (S - (st - a) + p - 1) (by omega : 0 < p)
        generalize p * ((S - (st - a) + p - 1) / p) = u at h5 ⊢
        omega
  · simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_and, not_le]
    intro h1
    by_contra h2
    have h3 : st ≤ a + i := by
      rw [← hst]; exact max_le (by omega) (hc2 _ (by omega) h1)
    omega

def sieveSeg (a S : ℕ) (D : List ℕ) : ℕ :=
  D.foldl (fun acc p => acc ||| mark a S p) 0

theorem foldl_testBit (a S i : ℕ) : ∀ (D : List ℕ) (acc : ℕ),
    (D.foldl (fun acc p => acc ||| mark a S p) acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ p ∈ D, (mark a S p).testBit i = true := by
  intro D
  induction D with
  | nil => intro acc; simp
  | cons q D ih =>
    intro acc
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons,
      exists_eq_or_imp]
    tauto

theorem sieve_testBit (a S R i : ℕ) (D : List ℕ) (hD2 : ∀ p ∈ D, 2 ≤ p)
    (hDc : ∀ q, q.Prime → q ≤ R → q ∈ D) (ha : 2 ≤ a) (hR : a + S ≤ (R + 1) ^ 2) (hi : i < S) :
    (sieveSeg a S D).testBit i = true ↔ ¬ (a + i).Prime := by
  unfold sieveSeg
  rw [foldl_testBit]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨p, hpD, hb⟩
    have hp := hD2 p hpD
    obtain ⟨h1, h2⟩ := (mark_testBit a S p i (by omega) hi).mp hb
    intro hprime
    rcases (Nat.dvd_prime hprime).mp h1 with h | h
    · omega
    · rw [h] at h2; nlinarith
  · intro hnp
    have hn : 2 ≤ a + i := by omega
    have hq : (a + i).minFac.Prime := Nat.minFac_prime (by omega)
    have hsq : (a + i).minFac ^ 2 ≤ a + i := Nat.minFac_sq_le_self (by omega) hnp
    have hqR : (a + i).minFac ≤ R := by
      by_contra h
      have h' : R + 1 ≤ (a + i).minFac := by omega
      have : (R + 1) ^ 2 ≤ (a + i).minFac ^ 2 := Nat.pow_le_pow_left h' 2
      omega
    refine ⟨(a + i).minFac, hDc _ hq hqR, ?_⟩
    rw [mark_testBit a S _ i hq.one_le hi]
    exact ⟨Nat.minFac_dvd _, by rw [← sq]; exact hsq⟩

theorem digits_sum_eq : ∀ (S y : ℕ), y < 2 ^ S →
    (Nat.digits 2 y).sum = ((Finset.range S).filter (fun i => y.testBit i = true)).card := by
  intro S
  induction S with
  | zero => intro y hy; have : y = 0 := by simpa using hy
            subst this; simp
  | succ S ih =>
    intro y hy
    rcases Nat.eq_zero_or_pos y with h0 | hpos
    · subst h0; simp
    · have hy2 : y / 2 < 2 ^ S := by rw [pow_succ] at hy; omega
      rw [Nat.digits_def' (by omega) hpos, List.sum_cons, ih _ hy2, Finset.card_filter,
        Finset.card_filter, Finset.sum_range_succ']
      simp only [Nat.testBit_succ, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one y with h | h <;> simp [h, Nat.add_comm]

def segCount (k a S : ℕ) (D : List ℕ) : ℕ :=
  S - pc k k (sieveSeg a S D &&& (2 ^ S - 1)) 1

theorem segCount_eq (k a S R : ℕ) (D : List ℕ) (hS : S ≤ 2 ^ k) (hD2 : ∀ p ∈ D, 2 ≤ p)
    (hDc : ∀ q, q.Prime → q ≤ R → q ∈ D) (ha : 2 ≤ a) (hR : a + S ≤ (R + 1) ^ 2) :
    segCount k a S D = Nat.count (fun i => (a + i).Prime) S := by
  have hlt : sieveSeg a S D &&& (2 ^ S - 1) < 2 ^ S := by
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)
  have hlt2 : sieveSeg a S D &&& (2 ^ S - 1) < 2 ^ (2 ^ k) :=
    lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hS)
  unfold segCount
  rw [pc_eq k _ hlt2, digits_sum_eq S _ hlt, Nat.count_eq_card_filter_range]
  have hfilt : (Finset.range S).filter (fun i => (sieveSeg a S D &&& (2 ^ S - 1)).testBit i = true)
      = (Finset.range S).filter (fun i => ¬ (a + i).Prime) := by
    apply Finset.filter_congr
    intro i hi
    have hi' : i < S := Finset.mem_range.mp hi
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
    simp only [hi', decide_true, Bool.true_and]
    exact sieve_testBit a S R i D hD2 hDc ha hR hi'
  rw [hfilt]
  have := Finset.card_filter_add_card_filter_not (s := Finset.range S)
    (fun i => (a + i).Prime)
  rw [Finset.card_range] at this
  omega

/-- one segment step for the prime counting function -/
theorem count_step (k a S R c v : ℕ) (D : List ℕ) (hS : S ≤ 2 ^ k) (hD2 : ∀ p ∈ D, 2 ≤ p)
    (hDc : ∀ q, q.Prime → q ≤ R → q ∈ D) (ha : 2 ≤ a) (hR : a + S ≤ (R + 1) ^ 2)
    (hc : Nat.count Nat.Prime a = c) (hv : segCount k a S D = v) :
    Nat.count Nat.Prime (a + S) = c + v := by
  rw [Nat.count_add, hc, ← hv, segCount_eq k a S R D hS hD2 hDc ha hR]

def D : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441]

def go (D : List ℕ) : List ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | rest, n, f + 1 =>
    if rest.head? == some n then go D rest.tail (n + 1) f
    else D.any (fun e => n % e == 0) && go D rest (n + 1) f

theorem go_spec (D : List ℕ) : ∀ (f : ℕ) (rest : List ℕ) (n : ℕ), (∀ x ∈ rest, x ∈ D) →
    go D rest n f = true → ∀ m, n ≤ m → m < n + f → ∃ d ∈ D, m % d = 0 := by
  intro f
  induction f with
  | zero => intro rest n _ _ m h1 h2; omega
  | succ f ih =>
    intro rest n hsub hgo m h1 h2
    rw [go] at hgo
    split_ifs at hgo with hh
    · rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · have hmem : n ∈ rest := by
          cases rest with
          | nil => simp at hh
          | cons a t => simp at hh; simp [hh]
        exact ⟨n, hsub n hmem, Nat.mod_self n⟩
      · exact ih rest.tail (n + 1) (fun x hx => hsub x (List.mem_of_mem_tail hx)) hgo m
          (by omega) (by omega)
    · rw [Bool.and_eq_true] at hgo
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · obtain ⟨d, hd, hmod⟩ := List.any_eq_true.mp hgo.1
        exact ⟨d, hd, by simpa using hmod⟩
      · exact ih rest (n + 1) hsub hgo.2 m (by omega) (by omega)

theorem D_two : ∀ p ∈ D, 2 ≤ p := by
  have h : D.all (fun p => decide (2 ≤ p)) = true := by decide +kernel
  intro p hp
  simpa using List.all_eq_true.mp h p hp

theorem D_cov : ∀ q, q.Prime → q ≤ 13447 → q ∈ D := by
  have h : go D D 2 13446 = true := by decide +kernel
  intro q hq hle
  obtain ⟨d, hd, hmod⟩ := go_spec D 13446 D 2 (fun x hx => hx) h q hq.two_le (by omega)
  have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
  rcases (Nat.dvd_prime hq).mp hdvd with h | h
  · have := D_two d hd; omega
  · rw [← h]; exact hd

theorem a_lt (n n' p p' m : ℕ) (hn : 0 < n) (hn' : n + 1 = n')
    (hp : Nat.nth Nat.Prime (n - 1) = p) (hp' : Nat.nth Nat.Prime (n' - 1) = p')
    (h1 : n ^ p < m ^ n) (h2 : m ^ n' ≤ n' ^ p') :
    A318199.a n < A318199.a n' := by
  subst hn'
  unfold A318199.a
  rw [hp, hp']
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Nat.zero_pow hn] at h1
    omega
  have hge : m ≤ Nat.findGreatest (fun m => m ^ (n + 1) ≤ (n + 1) ^ p') ((n + 1) ^ p') :=
    Nat.le_findGreatest (le_trans (Nat.le_self_pow (by omega) m) h2) h2
  refine lt_of_lt_of_le ?_ hge
  by_contra hcon
  rw [not_lt] at hcon
  have hspec : (Nat.findGreatest (fun m => m ^ n ≤ n ^ p) (n ^ p)) ^ n ≤ n ^ p :=
    Nat.findGreatest_spec (P := fun m => m ^ n ≤ n ^ p) (m := 0) (Nat.zero_le _)
      (by simp [Nat.zero_pow hn])
  have := Nat.pow_le_pow_left hcon n
  omega

theorem cnt0 : Nat.count Nat.Prime 2 = 0 := by decide

def g0 : PLift (segCount 18 2 262142 D = 23000) := ⟨by decide +kernel⟩
theorem cnt1 : Nat.count Nat.Prime 262144 = 23000 :=
  count_step 18 2 262142 13447 0 23000 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt0 g0.down
def g1 : PLift (segCount 18 262144 262144 D = 20390) := ⟨by decide +kernel⟩
theorem cnt2 : Nat.count Nat.Prime 524288 = 43390 :=
  count_step 18 262144 262144 13447 23000 20390 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt1 g1.down
def g2 : PLift (segCount 18 524288 262144 D = 19556) := ⟨by decide +kernel⟩
theorem cnt3 : Nat.count Nat.Prime 786432 = 62946 :=
  count_step 18 524288 262144 13447 43390 19556 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt2 g2.down
def g3 : PLift (segCount 18 786432 262144 D = 19079) := ⟨by decide +kernel⟩
theorem cnt4 : Nat.count Nat.Prime 1048576 = 82025 :=
  count_step 18 786432 262144 13447 62946 19079 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt3 g3.down
def g4 : PLift (segCount 18 1048576 262144 D = 18761) := ⟨by decide +kernel⟩
theorem cnt5 : Nat.count Nat.Prime 1310720 = 100786 :=
  count_step 18 1048576 262144 13447 82025 18761 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt4 g4.down
def g5 : PLift (segCount 18 1310720 262144 D = 18482) := ⟨by decide +kernel⟩
theorem cnt6 : Nat.count Nat.Prime 1572864 = 119268 :=
  count_step 18 1310720 262144 13447 100786 18482 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt5 g5.down
def g6 : PLift (segCount 18 1572864 262144 D = 18256) := ⟨by decide +kernel⟩
theorem cnt7 : Nat.count Nat.Prime 1835008 = 137524 :=
  count_step 18 1572864 262144 13447 119268 18256 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt6 g6.down
def g7 : PLift (segCount 18 1835008 262144 D = 18087) := ⟨by decide +kernel⟩
theorem cnt8 : Nat.count Nat.Prime 2097152 = 155611 :=
  count_step 18 1835008 262144 13447 137524 18087 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt7 g7.down
def g8 : PLift (segCount 18 2097152 262144 D = 17903) := ⟨by decide +kernel⟩
theorem cnt9 : Nat.count Nat.Prime 2359296 = 173514 :=
  count_step 18 2097152 262144 13447 155611 17903 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt8 g8.down
def g9 : PLift (segCount 18 2359296 262144 D = 17794) := ⟨by decide +kernel⟩
theorem cnt10 : Nat.count Nat.Prime 2621440 = 191308 :=
  count_step 18 2359296 262144 13447 173514 17794 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt9 g9.down
def g10 : PLift (segCount 18 2621440 262144 D = 17706) := ⟨by decide +kernel⟩
theorem cnt11 : Nat.count Nat.Prime 2883584 = 209014 :=
  count_step 18 2621440 262144 13447 191308 17706 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt10 g10.down
def g11 : PLift (segCount 18 2883584 262144 D = 17535) := ⟨by decide +kernel⟩
theorem cnt12 : Nat.count Nat.Prime 3145728 = 226549 :=
  count_step 18 2883584 262144 13447 209014 17535 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt11 g11.down
def g12 : PLift (segCount 18 3145728 262144 D = 17520) := ⟨by decide +kernel⟩
theorem cnt13 : Nat.count Nat.Prime 3407872 = 244069 :=
  count_step 18 3145728 262144 13447 226549 17520 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt12 g12.down
def g13 : PLift (segCount 18 3407872 262144 D = 17309) := ⟨by decide +kernel⟩
theorem cnt14 : Nat.count Nat.Prime 3670016 = 261378 :=
  count_step 18 3407872 262144 13447 244069 17309 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt13 g13.down
def g14 : PLift (segCount 18 3670016 262144 D = 17359) := ⟨by decide +kernel⟩
theorem cnt15 : Nat.count Nat.Prime 3932160 = 278737 :=
  count_step 18 3670016 262144 13447 261378 17359 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt14 g14.down
def g15 : PLift (segCount 18 3932160 262144 D = 17210) := ⟨by decide +kernel⟩
theorem cnt16 : Nat.count Nat.Prime 4194304 = 295947 :=
  count_step 18 3932160 262144 13447 278737 17210 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt15 g15.down
def g16 : PLift (segCount 18 4194304 262144 D = 17138) := ⟨by decide +kernel⟩
theorem cnt17 : Nat.count Nat.Prime 4456448 = 313085 :=
  count_step 18 4194304 262144 13447 295947 17138 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt16 g16.down
def g17 : PLift (segCount 18 4456448 262144 D = 17092) := ⟨by decide +kernel⟩
theorem cnt18 : Nat.count Nat.Prime 4718592 = 330177 :=
  count_step 18 4456448 262144 13447 313085 17092 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt17 g17.down
def g18 : PLift (segCount 18 4718592 262144 D = 17082) := ⟨by decide +kernel⟩
theorem cnt19 : Nat.count Nat.Prime 4980736 = 347259 :=
  count_step 18 4718592 262144 13447 330177 17082 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt18 g18.down
def g19 : PLift (segCount 18 4980736 262144 D = 16936) := ⟨by decide +kernel⟩
theorem cnt20 : Nat.count Nat.Prime 5242880 = 364195 :=
  count_step 18 4980736 262144 13447 347259 16936 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt19 g19.down
def g20 : PLift (segCount 18 5242880 262144 D = 16918) := ⟨by decide +kernel⟩
theorem cnt21 : Nat.count Nat.Prime 5505024 = 381113 :=
  count_step 18 5242880 262144 13447 364195 16918 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt20 g20.down
def g21 : PLift (segCount 18 5505024 262144 D = 16793) := ⟨by decide +kernel⟩
theorem cnt22 : Nat.count Nat.Prime 5767168 = 397906 :=
  count_step 18 5505024 262144 13447 381113 16793 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt21 g21.down
def g22 : PLift (segCount 18 5767168 262144 D = 16865) := ⟨by decide +kernel⟩
theorem cnt23 : Nat.count Nat.Prime 6029312 = 414771 :=
  count_step 18 5767168 262144 13447 397906 16865 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt22 g22.down
def g23 : PLift (segCount 18 6029312 262144 D = 16731) := ⟨by decide +kernel⟩
theorem cnt24 : Nat.count Nat.Prime 6291456 = 431502 :=
  count_step 18 6029312 262144 13447 414771 16731 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt23 g23.down
def g24 : PLift (segCount 18 6291456 262144 D = 16680) := ⟨by decide +kernel⟩
theorem cnt25 : Nat.count Nat.Prime 6553600 = 448182 :=
  count_step 18 6291456 262144 13447 431502 16680 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt24 g24.down
def g25 : PLift (segCount 18 6553600 262144 D = 16699) := ⟨by decide +kernel⟩
theorem cnt26 : Nat.count Nat.Prime 6815744 = 464881 :=
  count_step 18 6553600 262144 13447 448182 16699 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt25 g25.down
def g26 : PLift (segCount 18 6815744 262144 D = 16734) := ⟨by decide +kernel⟩
theorem cnt27 : Nat.count Nat.Prime 7077888 = 481615 :=
  count_step 18 6815744 262144 13447 464881 16734 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt26 g26.down
def g27 : PLift (segCount 18 7077888 262144 D = 16562) := ⟨by decide +kernel⟩
theorem cnt28 : Nat.count Nat.Prime 7340032 = 498177 :=
  count_step 18 7077888 262144 13447 481615 16562 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt27 g27.down
def g28 : PLift (segCount 18 7340032 262144 D = 16528) := ⟨by decide +kernel⟩
theorem cnt29 : Nat.count Nat.Prime 7602176 = 514705 :=
  count_step 18 7340032 262144 13447 498177 16528 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt28 g28.down
def g29 : PLift (segCount 18 7602176 262144 D = 16547) := ⟨by decide +kernel⟩
theorem cnt30 : Nat.count Nat.Prime 7864320 = 531252 :=
  count_step 18 7602176 262144 13447 514705 16547 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt29 g29.down
def g30 : PLift (segCount 18 7864320 262144 D = 16460) := ⟨by decide +kernel⟩
theorem cnt31 : Nat.count Nat.Prime 8126464 = 547712 :=
  count_step 18 7864320 262144 13447 531252 16460 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt30 g30.down
def g31 : PLift (segCount 18 8126464 262144 D = 16451) := ⟨by decide +kernel⟩
theorem cnt32 : Nat.count Nat.Prime 8388608 = 564163 :=
  count_step 18 8126464 262144 13447 547712 16451 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt31 g31.down
def g32 : PLift (segCount 18 8388608 262144 D = 16456) := ⟨by decide +kernel⟩
theorem cnt33 : Nat.count Nat.Prime 8650752 = 580619 :=
  count_step 18 8388608 262144 13447 564163 16456 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt32 g32.down
def g33 : PLift (segCount 18 8650752 262144 D = 16397) := ⟨by decide +kernel⟩
theorem cnt34 : Nat.count Nat.Prime 8912896 = 597016 :=
  count_step 18 8650752 262144 13447 580619 16397 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt33 g33.down
def g34 : PLift (segCount 18 8912896 262144 D = 16318) := ⟨by decide +kernel⟩
theorem cnt35 : Nat.count Nat.Prime 9175040 = 613334 :=
  count_step 18 8912896 262144 13447 597016 16318 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt34 g34.down
def g35 : PLift (segCount 18 9175040 262144 D = 16352) := ⟨by decide +kernel⟩
theorem cnt36 : Nat.count Nat.Prime 9437184 = 629686 :=
  count_step 18 9175040 262144 13447 613334 16352 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt35 g35.down
def g36 : PLift (segCount 18 9437184 262144 D = 16319) := ⟨by decide +kernel⟩
theorem cnt37 : Nat.count Nat.Prime 9699328 = 646005 :=
  count_step 18 9437184 262144 13447 629686 16319 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt36 g36.down
def g37 : PLift (segCount 18 9699328 262144 D = 16221) := ⟨by decide +kernel⟩
theorem cnt38 : Nat.count Nat.Prime 9961472 = 662226 :=
  count_step 18 9699328 262144 13447 646005 16221 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt37 g37.down
def g38 : PLift (segCount 18 9961472 262144 D = 16200) := ⟨by decide +kernel⟩
theorem cnt39 : Nat.count Nat.Prime 10223616 = 678426 :=
  count_step 18 9961472 262144 13447 662226 16200 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt38 g38.down
def g39 : PLift (segCount 18 10223616 262144 D = 16290) := ⟨by decide +kernel⟩
theorem cnt40 : Nat.count Nat.Prime 10485760 = 694716 :=
  count_step 18 10223616 262144 13447 678426 16290 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt39 g39.down
def g40 : PLift (segCount 18 10485760 262144 D = 16260) := ⟨by decide +kernel⟩
theorem cnt41 : Nat.count Nat.Prime 10747904 = 710976 :=
  count_step 18 10485760 262144 13447 694716 16260 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt40 g40.down
def g41 : PLift (segCount 18 10747904 262144 D = 16152) := ⟨by decide +kernel⟩
theorem cnt42 : Nat.count Nat.Prime 11010048 = 727128 :=
  count_step 18 10747904 262144 13447 710976 16152 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt41 g41.down
def g42 : PLift (segCount 18 11010048 262144 D = 16159) := ⟨by decide +kernel⟩
theorem cnt43 : Nat.count Nat.Prime 11272192 = 743287 :=
  count_step 18 11010048 262144 13447 727128 16159 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt42 g42.down
def g43 : PLift (segCount 18 11272192 262144 D = 16114) := ⟨by decide +kernel⟩
theorem cnt44 : Nat.count Nat.Prime 11534336 = 759401 :=
  count_step 18 11272192 262144 13447 743287 16114 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt43 g43.down
def g44 : PLift (segCount 18 11534336 262144 D = 16148) := ⟨by decide +kernel⟩
theorem cnt45 : Nat.count Nat.Prime 11796480 = 775549 :=
  count_step 18 11534336 262144 13447 759401 16148 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt44 g44.down
def g45 : PLift (segCount 18 11796480 262144 D = 16103) := ⟨by decide +kernel⟩
theorem cnt46 : Nat.count Nat.Prime 12058624 = 791652 :=
  count_step 18 11796480 262144 13447 775549 16103 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt45 g45.down
def g46 : PLift (segCount 18 12058624 262144 D = 16086) := ⟨by decide +kernel⟩
theorem cnt47 : Nat.count Nat.Prime 12320768 = 807738 :=
  count_step 18 12058624 262144 13447 791652 16086 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt46 g46.down
def g47 : PLift (segCount 18 12320768 262144 D = 16011) := ⟨by decide +kernel⟩
theorem cnt48 : Nat.count Nat.Prime 12582912 = 823749 :=
  count_step 18 12320768 262144 13447 807738 16011 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt47 g47.down
def g48 : PLift (segCount 18 12582912 262144 D = 16096) := ⟨by decide +kernel⟩
theorem cnt49 : Nat.count Nat.Prime 12845056 = 839845 :=
  count_step 18 12582912 262144 13447 823749 16096 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt48 g48.down
def g49 : PLift (segCount 18 12845056 262144 D = 15887) := ⟨by decide +kernel⟩
theorem cnt50 : Nat.count Nat.Prime 13107200 = 855732 :=
  count_step 18 12845056 262144 13447 839845 15887 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt49 g49.down
def g50 : PLift (segCount 18 13107200 262144 D = 16003) := ⟨by decide +kernel⟩
theorem cnt51 : Nat.count Nat.Prime 13369344 = 871735 :=
  count_step 18 13107200 262144 13447 855732 16003 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt50 g50.down
def g51 : PLift (segCount 18 13369344 262144 D = 15907) := ⟨by decide +kernel⟩
theorem cnt52 : Nat.count Nat.Prime 13631488 = 887642 :=
  count_step 18 13369344 262144 13447 871735 15907 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt51 g51.down
def g52 : PLift (segCount 18 13631488 262144 D = 16006) := ⟨by decide +kernel⟩
theorem cnt53 : Nat.count Nat.Prime 13893632 = 903648 :=
  count_step 18 13631488 262144 13447 887642 16006 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt52 g52.down
def g53 : PLift (segCount 18 13893632 262144 D = 15904) := ⟨by decide +kernel⟩
theorem cnt54 : Nat.count Nat.Prime 14155776 = 919552 :=
  count_step 18 13893632 262144 13447 903648 15904 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt53 g53.down
def g54 : PLift (segCount 18 14155776 262144 D = 15960) := ⟨by decide +kernel⟩
theorem cnt55 : Nat.count Nat.Prime 14417920 = 935512 :=
  count_step 18 14155776 262144 13447 919552 15960 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt54 g54.down
def g55 : PLift (segCount 18 14417920 262144 D = 15839) := ⟨by decide +kernel⟩
theorem cnt56 : Nat.count Nat.Prime 14680064 = 951351 :=
  count_step 18 14417920 262144 13447 935512 15839 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt55 g55.down
def g56 : PLift (segCount 18 14680064 262144 D = 15879) := ⟨by decide +kernel⟩
theorem cnt57 : Nat.count Nat.Prime 14942208 = 967230 :=
  count_step 18 14680064 262144 13447 951351 15879 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt56 g56.down
def g57 : PLift (segCount 18 14942208 262144 D = 15799) := ⟨by decide +kernel⟩
theorem cnt58 : Nat.count Nat.Prime 15204352 = 983029 :=
  count_step 18 14942208 262144 13447 967230 15799 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt57 g57.down
def g58 : PLift (segCount 18 15204352 262144 D = 15811) := ⟨by decide +kernel⟩
theorem cnt59 : Nat.count Nat.Prime 15466496 = 998840 :=
  count_step 18 15204352 262144 13447 983029 15811 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt58 g58.down
def g59 : PLift (segCount 18 15466496 262144 D = 15893) := ⟨by decide +kernel⟩
theorem cnt60 : Nat.count Nat.Prime 15728640 = 1014733 :=
  count_step 18 15466496 262144 13447 998840 15893 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt59 g59.down
def g60 : PLift (segCount 18 15728640 262144 D = 15834) := ⟨by decide +kernel⟩
theorem cnt61 : Nat.count Nat.Prime 15990784 = 1030567 :=
  count_step 18 15728640 262144 13447 1014733 15834 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt60 g60.down
def g61 : PLift (segCount 18 15990784 262144 D = 15757) := ⟨by decide +kernel⟩
theorem cnt62 : Nat.count Nat.Prime 16252928 = 1046324 :=
  count_step 18 15990784 262144 13447 1030567 15757 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt61 g61.down
def g62 : PLift (segCount 18 16252928 262144 D = 15777) := ⟨by decide +kernel⟩
theorem cnt63 : Nat.count Nat.Prime 16515072 = 1062101 :=
  count_step 18 16252928 262144 13447 1046324 15777 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt62 g62.down
def g63 : PLift (segCount 18 16515072 262144 D = 15770) := ⟨by decide +kernel⟩
theorem cnt64 : Nat.count Nat.Prime 16777216 = 1077871 :=
  count_step 18 16515072 262144 13447 1062101 15770 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt63 g63.down
def g64 : PLift (segCount 18 16777216 262144 D = 15834) := ⟨by decide +kernel⟩
theorem cnt65 : Nat.count Nat.Prime 17039360 = 1093705 :=
  count_step 18 16777216 262144 13447 1077871 15834 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt64 g64.down
def g65 : PLift (segCount 18 17039360 262144 D = 15671) := ⟨by decide +kernel⟩
theorem cnt66 : Nat.count Nat.Prime 17301504 = 1109376 :=
  count_step 18 17039360 262144 13447 1093705 15671 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt65 g65.down
def g66 : PLift (segCount 18 17301504 262144 D = 15833) := ⟨by decide +kernel⟩
theorem cnt67 : Nat.count Nat.Prime 17563648 = 1125209 :=
  count_step 18 17301504 262144 13447 1109376 15833 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt66 g66.down
def g67 : PLift (segCount 18 17563648 262144 D = 15670) := ⟨by decide +kernel⟩
theorem cnt68 : Nat.count Nat.Prime 17825792 = 1140879 :=
  count_step 18 17563648 262144 13447 1125209 15670 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt67 g67.down
def g68 : PLift (segCount 18 17825792 262144 D = 15653) := ⟨by decide +kernel⟩
theorem cnt69 : Nat.count Nat.Prime 18087936 = 1156532 :=
  count_step 18 17825792 262144 13447 1140879 15653 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt68 g68.down
def g69 : PLift (segCount 18 18087936 262144 D = 15735) := ⟨by decide +kernel⟩
theorem cnt70 : Nat.count Nat.Prime 18350080 = 1172267 :=
  count_step 18 18087936 262144 13447 1156532 15735 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt69 g69.down
def g70 : PLift (segCount 18 18350080 262144 D = 15617) := ⟨by decide +kernel⟩
theorem cnt71 : Nat.count Nat.Prime 18612224 = 1187884 :=
  count_step 18 18350080 262144 13447 1172267 15617 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt70 g70.down
def g71 : PLift (segCount 18 18612224 262144 D = 15685) := ⟨by decide +kernel⟩
theorem cnt72 : Nat.count Nat.Prime 18874368 = 1203569 :=
  count_step 18 18612224 262144 13447 1187884 15685 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt71 g71.down
def g72 : PLift (segCount 18 18874368 262144 D = 15604) := ⟨by decide +kernel⟩
theorem cnt73 : Nat.count Nat.Prime 19136512 = 1219173 :=
  count_step 18 18874368 262144 13447 1203569 15604 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt72 g72.down
def g73 : PLift (segCount 18 19136512 262144 D = 15625) := ⟨by decide +kernel⟩
theorem cnt74 : Nat.count Nat.Prime 19398656 = 1234798 :=
  count_step 18 19136512 262144 13447 1219173 15625 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt73 g73.down
def g74 : PLift (segCount 18 19398656 262144 D = 15545) := ⟨by decide +kernel⟩
theorem cnt75 : Nat.count Nat.Prime 19660800 = 1250343 :=
  count_step 18 19398656 262144 13447 1234798 15545 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt74 g74.down
def g75 : PLift (segCount 18 19660800 262144 D = 15668) := ⟨by decide +kernel⟩
theorem cnt76 : Nat.count Nat.Prime 19922944 = 1266011 :=
  count_step 18 19660800 262144 13447 1250343 15668 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt75 g75.down
def g76 : PLift (segCount 18 19922944 262144 D = 15640) := ⟨by decide +kernel⟩
theorem cnt77 : Nat.count Nat.Prime 20185088 = 1281651 :=
  count_step 18 19922944 262144 13447 1266011 15640 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt76 g76.down
def g77 : PLift (segCount 18 20185088 262144 D = 15455) := ⟨by decide +kernel⟩
theorem cnt78 : Nat.count Nat.Prime 20447232 = 1297106 :=
  count_step 18 20185088 262144 13447 1281651 15455 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt77 g77.down
def g78 : PLift (segCount 18 20447232 262144 D = 15640) := ⟨by decide +kernel⟩
theorem cnt79 : Nat.count Nat.Prime 20709376 = 1312746 :=
  count_step 18 20447232 262144 13447 1297106 15640 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt78 g78.down
def g79 : PLift (segCount 18 20709376 262144 D = 15484) := ⟨by decide +kernel⟩
theorem cnt80 : Nat.count Nat.Prime 20971520 = 1328230 :=
  count_step 18 20709376 262144 13447 1312746 15484 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt79 g79.down
def g80 : PLift (segCount 18 20971520 262144 D = 15526) := ⟨by decide +kernel⟩
theorem cnt81 : Nat.count Nat.Prime 21233664 = 1343756 :=
  count_step 18 20971520 262144 13447 1328230 15526 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt80 g80.down
def g81 : PLift (segCount 18 21233664 262144 D = 15626) := ⟨by decide +kernel⟩
theorem cnt82 : Nat.count Nat.Prime 21495808 = 1359382 :=
  count_step 18 21233664 262144 13447 1343756 15626 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt81 g81.down
def g82 : PLift (segCount 18 21495808 262144 D = 15491) := ⟨by decide +kernel⟩
theorem cnt83 : Nat.count Nat.Prime 21757952 = 1374873 :=
  count_step 18 21495808 262144 13447 1359382 15491 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt82 g82.down
def g83 : PLift (segCount 18 21757952 262144 D = 15566) := ⟨by decide +kernel⟩
theorem cnt84 : Nat.count Nat.Prime 22020096 = 1390439 :=
  count_step 18 21757952 262144 13447 1374873 15566 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt83 g83.down
def g84 : PLift (segCount 18 22020096 262144 D = 15400) := ⟨by decide +kernel⟩
theorem cnt85 : Nat.count Nat.Prime 22282240 = 1405839 :=
  count_step 18 22020096 262144 13447 1390439 15400 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt84 g84.down
def g85 : PLift (segCount 18 22282240 262144 D = 15445) := ⟨by decide +kernel⟩
theorem cnt86 : Nat.count Nat.Prime 22544384 = 1421284 :=
  count_step 18 22282240 262144 13447 1405839 15445 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt85 g85.down
def g86 : PLift (segCount 18 22544384 262144 D = 15501) := ⟨by decide +kernel⟩
theorem cnt87 : Nat.count Nat.Prime 22806528 = 1436785 :=
  count_step 18 22544384 262144 13447 1421284 15501 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt86 g86.down
def g87 : PLift (segCount 18 22806528 262144 D = 15528) := ⟨by decide +kernel⟩
theorem cnt88 : Nat.count Nat.Prime 23068672 = 1452313 :=
  count_step 18 22806528 262144 13447 1436785 15528 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt87 g87.down
def g88 : PLift (segCount 18 23068672 262144 D = 15459) := ⟨by decide +kernel⟩
theorem cnt89 : Nat.count Nat.Prime 23330816 = 1467772 :=
  count_step 18 23068672 262144 13447 1452313 15459 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt88 g88.down
def g89 : PLift (segCount 18 23330816 262144 D = 15401) := ⟨by decide +kernel⟩
theorem cnt90 : Nat.count Nat.Prime 23592960 = 1483173 :=
  count_step 18 23330816 262144 13447 1467772 15401 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt89 g89.down
def g90 : PLift (segCount 18 23592960 262144 D = 15378) := ⟨by decide +kernel⟩
theorem cnt91 : Nat.count Nat.Prime 23855104 = 1498551 :=
  count_step 18 23592960 262144 13447 1483173 15378 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt90 g90.down
def g91 : PLift (segCount 18 23855104 262144 D = 15471) := ⟨by decide +kernel⟩
theorem cnt92 : Nat.count Nat.Prime 24117248 = 1514022 :=
  count_step 18 23855104 262144 13447 1498551 15471 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt91 g91.down
def g92 : PLift (segCount 18 24117248 262144 D = 15475) := ⟨by decide +kernel⟩
theorem cnt93 : Nat.count Nat.Prime 24379392 = 1529497 :=
  count_step 18 24117248 262144 13447 1514022 15475 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt92 g92.down
def g93 : PLift (segCount 18 24379392 262144 D = 15381) := ⟨by decide +kernel⟩
theorem cnt94 : Nat.count Nat.Prime 24641536 = 1544878 :=
  count_step 18 24379392 262144 13447 1529497 15381 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt93 g93.down
def g94 : PLift (segCount 18 24641536 262144 D = 15426) := ⟨by decide +kernel⟩
theorem cnt95 : Nat.count Nat.Prime 24903680 = 1560304 :=
  count_step 18 24641536 262144 13447 1544878 15426 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt94 g94.down
def g95 : PLift (segCount 18 24903680 262144 D = 15357) := ⟨by decide +kernel⟩
theorem cnt96 : Nat.count Nat.Prime 25165824 = 1575661 :=
  count_step 18 24903680 262144 13447 1560304 15357 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt95 g95.down
def g96 : PLift (segCount 18 25165824 262144 D = 15262) := ⟨by decide +kernel⟩
theorem cnt97 : Nat.count Nat.Prime 25427968 = 1590923 :=
  count_step 18 25165824 262144 13447 1575661 15262 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt96 g96.down
def g97 : PLift (segCount 18 25427968 262144 D = 15387) := ⟨by decide +kernel⟩
theorem cnt98 : Nat.count Nat.Prime 25690112 = 1606310 :=
  count_step 18 25427968 262144 13447 1590923 15387 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt97 g97.down
def g98 : PLift (segCount 18 25690112 262144 D = 15411) := ⟨by decide +kernel⟩
theorem cnt99 : Nat.count Nat.Prime 25952256 = 1621721 :=
  count_step 18 25690112 262144 13447 1606310 15411 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt98 g98.down
def g99 : PLift (segCount 18 25952256 262144 D = 15333) := ⟨by decide +kernel⟩
theorem cnt100 : Nat.count Nat.Prime 26214400 = 1637054 :=
  count_step 18 25952256 262144 13447 1621721 15333 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt99 g99.down
def g100 : PLift (segCount 18 26214400 262144 D = 15368) := ⟨by decide +kernel⟩
theorem cnt101 : Nat.count Nat.Prime 26476544 = 1652422 :=
  count_step 18 26214400 262144 13447 1637054 15368 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt100 g100.down
def g101 : PLift (segCount 18 26476544 262144 D = 15354) := ⟨by decide +kernel⟩
theorem cnt102 : Nat.count Nat.Prime 26738688 = 1667776 :=
  count_step 18 26476544 262144 13447 1652422 15354 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt101 g101.down
def g102 : PLift (segCount 18 26738688 262144 D = 15339) := ⟨by decide +kernel⟩
theorem cnt103 : Nat.count Nat.Prime 27000832 = 1683115 :=
  count_step 18 26738688 262144 13447 1667776 15339 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt102 g102.down
def g103 : PLift (segCount 18 27000832 262144 D = 15301) := ⟨by decide +kernel⟩
theorem cnt104 : Nat.count Nat.Prime 27262976 = 1698416 :=
  count_step 18 27000832 262144 13447 1683115 15301 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt103 g103.down
def g104 : PLift (segCount 18 27262976 262144 D = 15285) := ⟨by decide +kernel⟩
theorem cnt105 : Nat.count Nat.Prime 27525120 = 1713701 :=
  count_step 18 27262976 262144 13447 1698416 15285 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt104 g104.down
def g105 : PLift (segCount 18 27525120 262144 D = 15339) := ⟨by decide +kernel⟩
theorem cnt106 : Nat.count Nat.Prime 27787264 = 1729040 :=
  count_step 18 27525120 262144 13447 1713701 15339 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt105 g105.down
def g106 : PLift (segCount 18 27787264 262144 D = 15325) := ⟨by decide +kernel⟩
theorem cnt107 : Nat.count Nat.Prime 28049408 = 1744365 :=
  count_step 18 27787264 262144 13447 1729040 15325 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt106 g106.down
def g107 : PLift (segCount 18 28049408 262144 D = 15286) := ⟨by decide +kernel⟩
theorem cnt108 : Nat.count Nat.Prime 28311552 = 1759651 :=
  count_step 18 28049408 262144 13447 1744365 15286 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt107 g107.down
def g108 : PLift (segCount 18 28311552 262144 D = 15246) := ⟨by decide +kernel⟩
theorem cnt109 : Nat.count Nat.Prime 28573696 = 1774897 :=
  count_step 18 28311552 262144 13447 1759651 15246 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt108 g108.down
def g109 : PLift (segCount 18 28573696 262144 D = 15211) := ⟨by decide +kernel⟩
theorem cnt110 : Nat.count Nat.Prime 28835840 = 1790108 :=
  count_step 18 28573696 262144 13447 1774897 15211 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt109 g109.down
def g110 : PLift (segCount 18 28835840 262144 D = 15244) := ⟨by decide +kernel⟩
theorem cnt111 : Nat.count Nat.Prime 29097984 = 1805352 :=
  count_step 18 28835840 262144 13447 1790108 15244 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt110 g110.down
def g111 : PLift (segCount 18 29097984 262144 D = 15293) := ⟨by decide +kernel⟩
theorem cnt112 : Nat.count Nat.Prime 29360128 = 1820645 :=
  count_step 18 29097984 262144 13447 1805352 15293 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt111 g111.down
def g112 : PLift (segCount 18 29360128 262144 D = 15183) := ⟨by decide +kernel⟩
theorem cnt113 : Nat.count Nat.Prime 29622272 = 1835828 :=
  count_step 18 29360128 262144 13447 1820645 15183 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt112 g112.down
def g113 : PLift (segCount 18 29622272 262144 D = 15252) := ⟨by decide +kernel⟩
theorem cnt114 : Nat.count Nat.Prime 29884416 = 1851080 :=
  count_step 18 29622272 262144 13447 1835828 15252 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt113 g113.down
def g114 : PLift (segCount 18 29884416 262144 D = 15364) := ⟨by decide +kernel⟩
theorem cnt115 : Nat.count Nat.Prime 30146560 = 1866444 :=
  count_step 18 29884416 262144 13447 1851080 15364 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt114 g114.down
def g115 : PLift (segCount 18 30146560 262144 D = 15276) := ⟨by decide +kernel⟩
theorem cnt116 : Nat.count Nat.Prime 30408704 = 1881720 :=
  count_step 18 30146560 262144 13447 1866444 15276 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt115 g115.down
def g116 : PLift (segCount 18 30408704 262144 D = 15236) := ⟨by decide +kernel⟩
theorem cnt117 : Nat.count Nat.Prime 30670848 = 1896956 :=
  count_step 18 30408704 262144 13447 1881720 15236 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt116 g116.down
def g117 : PLift (segCount 18 30670848 262144 D = 15198) := ⟨by decide +kernel⟩
theorem cnt118 : Nat.count Nat.Prime 30932992 = 1912154 :=
  count_step 18 30670848 262144 13447 1896956 15198 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt117 g117.down
def g118 : PLift (segCount 18 30932992 262144 D = 15050) := ⟨by decide +kernel⟩
theorem cnt119 : Nat.count Nat.Prime 31195136 = 1927204 :=
  count_step 18 30932992 262144 13447 1912154 15050 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt118 g118.down
def g119 : PLift (segCount 18 31195136 262144 D = 15180) := ⟨by decide +kernel⟩
theorem cnt120 : Nat.count Nat.Prime 31457280 = 1942384 :=
  count_step 18 31195136 262144 13447 1927204 15180 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt119 g119.down
def g120 : PLift (segCount 18 31457280 262144 D = 15159) := ⟨by decide +kernel⟩
theorem cnt121 : Nat.count Nat.Prime 31719424 = 1957543 :=
  count_step 18 31457280 262144 13447 1942384 15159 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt120 g120.down
def g121 : PLift (segCount 18 31719424 262144 D = 15198) := ⟨by decide +kernel⟩
theorem cnt122 : Nat.count Nat.Prime 31981568 = 1972741 :=
  count_step 18 31719424 262144 13447 1957543 15198 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt121 g121.down
def g122 : PLift (segCount 18 31981568 262144 D = 15149) := ⟨by decide +kernel⟩
theorem cnt123 : Nat.count Nat.Prime 32243712 = 1987890 :=
  count_step 18 31981568 262144 13447 1972741 15149 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt122 g122.down
def g123 : PLift (segCount 18 32243712 262144 D = 15201) := ⟨by decide +kernel⟩
theorem cnt124 : Nat.count Nat.Prime 32505856 = 2003091 :=
  count_step 18 32243712 262144 13447 1987890 15201 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt123 g123.down
def g124 : PLift (segCount 18 32505856 262144 D = 15167) := ⟨by decide +kernel⟩
theorem cnt125 : Nat.count Nat.Prime 32768000 = 2018258 :=
  count_step 18 32505856 262144 13447 2003091 15167 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt124 g124.down
def g125 : PLift (segCount 18 32768000 262144 D = 15141) := ⟨by decide +kernel⟩
theorem cnt126 : Nat.count Nat.Prime 33030144 = 2033399 :=
  count_step 18 32768000 262144 13447 2018258 15141 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt125 g125.down
def g126 : PLift (segCount 18 33030144 262144 D = 15161) := ⟨by decide +kernel⟩
theorem cnt127 : Nat.count Nat.Prime 33292288 = 2048560 :=
  count_step 18 33030144 262144 13447 2033399 15161 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt126 g126.down
def g127 : PLift (segCount 18 33292288 262144 D = 15129) := ⟨by decide +kernel⟩
theorem cnt128 : Nat.count Nat.Prime 33554432 = 2063689 :=
  count_step 18 33292288 262144 13447 2048560 15129 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt127 g127.down
def g128 : PLift (segCount 18 33554432 262144 D = 15154) := ⟨by decide +kernel⟩
theorem cnt129 : Nat.count Nat.Prime 33816576 = 2078843 :=
  count_step 18 33554432 262144 13447 2063689 15154 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt128 g128.down
def g129 : PLift (segCount 18 33816576 262144 D = 15019) := ⟨by decide +kernel⟩
theorem cnt130 : Nat.count Nat.Prime 34078720 = 2093862 :=
  count_step 18 33816576 262144 13447 2078843 15019 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt129 g129.down
def g130 : PLift (segCount 18 34078720 262144 D = 14997) := ⟨by decide +kernel⟩
theorem cnt131 : Nat.count Nat.Prime 34340864 = 2108859 :=
  count_step 18 34078720 262144 13447 2093862 14997 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt130 g130.down
def g131 : PLift (segCount 18 34340864 262144 D = 15113) := ⟨by decide +kernel⟩
theorem cnt132 : Nat.count Nat.Prime 34603008 = 2123972 :=
  count_step 18 34340864 262144 13447 2108859 15113 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt131 g131.down
def g132 : PLift (segCount 18 34603008 262144 D = 14998) := ⟨by decide +kernel⟩
theorem cnt133 : Nat.count Nat.Prime 34865152 = 2138970 :=
  count_step 18 34603008 262144 13447 2123972 14998 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt132 g132.down
def g133 : PLift (segCount 18 34865152 262144 D = 15082) := ⟨by decide +kernel⟩
theorem cnt134 : Nat.count Nat.Prime 35127296 = 2154052 :=
  count_step 18 34865152 262144 13447 2138970 15082 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt133 g133.down
def g134 : PLift (segCount 18 35127296 262144 D = 15116) := ⟨by decide +kernel⟩
theorem cnt135 : Nat.count Nat.Prime 35389440 = 2169168 :=
  count_step 18 35127296 262144 13447 2154052 15116 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt134 g134.down
def g135 : PLift (segCount 18 35389440 262144 D = 15087) := ⟨by decide +kernel⟩
theorem cnt136 : Nat.count Nat.Prime 35651584 = 2184255 :=
  count_step 18 35389440 262144 13447 2169168 15087 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt135 g135.down
def g136 : PLift (segCount 18 35651584 262144 D = 15024) := ⟨by decide +kernel⟩
theorem cnt137 : Nat.count Nat.Prime 35913728 = 2199279 :=
  count_step 18 35651584 262144 13447 2184255 15024 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt136 g136.down
def g137 : PLift (segCount 18 35913728 262144 D = 15076) := ⟨by decide +kernel⟩
theorem cnt138 : Nat.count Nat.Prime 36175872 = 2214355 :=
  count_step 18 35913728 262144 13447 2199279 15076 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt137 g137.down
def g138 : PLift (segCount 18 36175872 262144 D = 15098) := ⟨by decide +kernel⟩
theorem cnt139 : Nat.count Nat.Prime 36438016 = 2229453 :=
  count_step 18 36175872 262144 13447 2214355 15098 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt138 g138.down
def g139 : PLift (segCount 18 36438016 262144 D = 15028) := ⟨by decide +kernel⟩
theorem cnt140 : Nat.count Nat.Prime 36700160 = 2244481 :=
  count_step 18 36438016 262144 13447 2229453 15028 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt139 g139.down
def g140 : PLift (segCount 18 36700160 262144 D = 14952) := ⟨by decide +kernel⟩
theorem cnt141 : Nat.count Nat.Prime 36962304 = 2259433 :=
  count_step 18 36700160 262144 13447 2244481 14952 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt140 g140.down
def g141 : PLift (segCount 18 36962304 262144 D = 15150) := ⟨by decide +kernel⟩
theorem cnt142 : Nat.count Nat.Prime 37224448 = 2274583 :=
  count_step 18 36962304 262144 13447 2259433 15150 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt141 g141.down
def g142 : PLift (segCount 18 37224448 262144 D = 14991) := ⟨by decide +kernel⟩
theorem cnt143 : Nat.count Nat.Prime 37486592 = 2289574 :=
  count_step 18 37224448 262144 13447 2274583 14991 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt142 g142.down
def g143 : PLift (segCount 18 37486592 262144 D = 15081) := ⟨by decide +kernel⟩
theorem cnt144 : Nat.count Nat.Prime 37748736 = 2304655 :=
  count_step 18 37486592 262144 13447 2289574 15081 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt143 g143.down
def g144 : PLift (segCount 18 37748736 262144 D = 14947) := ⟨by decide +kernel⟩
theorem cnt145 : Nat.count Nat.Prime 38010880 = 2319602 :=
  count_step 18 37748736 262144 13447 2304655 14947 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt144 g144.down
def g145 : PLift (segCount 18 38010880 262144 D = 15116) := ⟨by decide +kernel⟩
theorem cnt146 : Nat.count Nat.Prime 38273024 = 2334718 :=
  count_step 18 38010880 262144 13447 2319602 15116 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt145 g145.down
def g146 : PLift (segCount 18 38273024 262144 D = 15041) := ⟨by decide +kernel⟩
theorem cnt147 : Nat.count Nat.Prime 38535168 = 2349759 :=
  count_step 18 38273024 262144 13447 2334718 15041 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt146 g146.down
def g147 : PLift (segCount 18 38535168 262144 D = 15030) := ⟨by decide +kernel⟩
theorem cnt148 : Nat.count Nat.Prime 38797312 = 2364789 :=
  count_step 18 38535168 262144 13447 2349759 15030 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt147 g147.down
def g148 : PLift (segCount 18 38797312 262144 D = 14997) := ⟨by decide +kernel⟩
theorem cnt149 : Nat.count Nat.Prime 39059456 = 2379786 :=
  count_step 18 38797312 262144 13447 2364789 14997 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt148 g148.down
def g149 : PLift (segCount 18 39059456 262144 D = 15104) := ⟨by decide +kernel⟩
theorem cnt150 : Nat.count Nat.Prime 39321600 = 2394890 :=
  count_step 18 39059456 262144 13447 2379786 15104 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt149 g149.down
def g150 : PLift (segCount 18 39321600 262144 D = 15005) := ⟨by decide +kernel⟩
theorem cnt151 : Nat.count Nat.Prime 39583744 = 2409895 :=
  count_step 18 39321600 262144 13447 2394890 15005 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt150 g150.down
def g151 : PLift (segCount 18 39583744 262144 D = 15012) := ⟨by decide +kernel⟩
theorem cnt152 : Nat.count Nat.Prime 39845888 = 2424907 :=
  count_step 18 39583744 262144 13447 2409895 15012 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt151 g151.down
def g152 : PLift (segCount 18 39845888 262144 D = 14908) := ⟨by decide +kernel⟩
theorem cnt153 : Nat.count Nat.Prime 40108032 = 2439815 :=
  count_step 18 39845888 262144 13447 2424907 14908 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt152 g152.down
def g153 : PLift (segCount 18 40108032 262144 D = 15043) := ⟨by decide +kernel⟩
theorem cnt154 : Nat.count Nat.Prime 40370176 = 2454858 :=
  count_step 18 40108032 262144 13447 2439815 15043 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt153 g153.down
def g154 : PLift (segCount 18 40370176 262144 D = 14867) := ⟨by decide +kernel⟩
theorem cnt155 : Nat.count Nat.Prime 40632320 = 2469725 :=
  count_step 18 40370176 262144 13447 2454858 14867 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt154 g154.down
def g155 : PLift (segCount 18 40632320 262144 D = 15050) := ⟨by decide +kernel⟩
theorem cnt156 : Nat.count Nat.Prime 40894464 = 2484775 :=
  count_step 18 40632320 262144 13447 2469725 15050 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt155 g155.down
def g156 : PLift (segCount 18 40894464 262144 D = 14935) := ⟨by decide +kernel⟩
theorem cnt157 : Nat.count Nat.Prime 41156608 = 2499710 :=
  count_step 18 40894464 262144 13447 2484775 14935 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt156 g156.down
def g157 : PLift (segCount 18 41156608 262144 D = 14884) := ⟨by decide +kernel⟩
theorem cnt158 : Nat.count Nat.Prime 41418752 = 2514594 :=
  count_step 18 41156608 262144 13447 2499710 14884 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt157 g157.down
def g158 : PLift (segCount 18 41418752 262144 D = 14876) := ⟨by decide +kernel⟩
theorem cnt159 : Nat.count Nat.Prime 41680896 = 2529470 :=
  count_step 18 41418752 262144 13447 2514594 14876 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt158 g158.down
def g159 : PLift (segCount 18 41680896 262144 D = 14931) := ⟨by decide +kernel⟩
theorem cnt160 : Nat.count Nat.Prime 41943040 = 2544401 :=
  count_step 18 41680896 262144 13447 2529470 14931 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt159 g159.down
def g160 : PLift (segCount 18 41943040 262144 D = 14935) := ⟨by decide +kernel⟩
theorem cnt161 : Nat.count Nat.Prime 42205184 = 2559336 :=
  count_step 18 41943040 262144 13447 2544401 14935 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt160 g160.down
def g161 : PLift (segCount 18 42205184 262144 D = 14961) := ⟨by decide +kernel⟩
theorem cnt162 : Nat.count Nat.Prime 42467328 = 2574297 :=
  count_step 18 42205184 262144 13447 2559336 14961 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt161 g161.down
def g162 : PLift (segCount 18 42467328 262144 D = 14913) := ⟨by decide +kernel⟩
theorem cnt163 : Nat.count Nat.Prime 42729472 = 2589210 :=
  count_step 18 42467328 262144 13447 2574297 14913 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt162 g162.down
def g163 : PLift (segCount 18 42729472 262144 D = 14843) := ⟨by decide +kernel⟩
theorem cnt164 : Nat.count Nat.Prime 42991616 = 2604053 :=
  count_step 18 42729472 262144 13447 2589210 14843 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt163 g163.down
def g164 : PLift (segCount 18 42991616 262144 D = 14913) := ⟨by decide +kernel⟩
theorem cnt165 : Nat.count Nat.Prime 43253760 = 2618966 :=
  count_step 18 42991616 262144 13447 2604053 14913 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt164 g164.down
def g165 : PLift (segCount 18 43253760 262144 D = 14939) := ⟨by decide +kernel⟩
theorem cnt166 : Nat.count Nat.Prime 43515904 = 2633905 :=
  count_step 18 43253760 262144 13447 2618966 14939 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt165 g165.down
def g166 : PLift (segCount 18 43515904 262144 D = 14839) := ⟨by decide +kernel⟩
theorem cnt167 : Nat.count Nat.Prime 43778048 = 2648744 :=
  count_step 18 43515904 262144 13447 2633905 14839 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt166 g166.down
def g167 : PLift (segCount 18 43778048 262144 D = 14911) := ⟨by decide +kernel⟩
theorem cnt168 : Nat.count Nat.Prime 44040192 = 2663655 :=
  count_step 18 43778048 262144 13447 2648744 14911 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt167 g167.down
def g168 : PLift (segCount 18 44040192 262144 D = 14898) := ⟨by decide +kernel⟩
theorem cnt169 : Nat.count Nat.Prime 44302336 = 2678553 :=
  count_step 18 44040192 262144 13447 2663655 14898 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt168 g168.down
def g169 : PLift (segCount 18 44302336 262144 D = 14840) := ⟨by decide +kernel⟩
theorem cnt170 : Nat.count Nat.Prime 44564480 = 2693393 :=
  count_step 18 44302336 262144 13447 2678553 14840 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt169 g169.down
def g170 : PLift (segCount 18 44564480 262144 D = 14962) := ⟨by decide +kernel⟩
theorem cnt171 : Nat.count Nat.Prime 44826624 = 2708355 :=
  count_step 18 44564480 262144 13447 2693393 14962 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt170 g170.down
def g171 : PLift (segCount 18 44826624 262144 D = 14907) := ⟨by decide +kernel⟩
theorem cnt172 : Nat.count Nat.Prime 45088768 = 2723262 :=
  count_step 18 44826624 262144 13447 2708355 14907 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt171 g171.down
def g172 : PLift (segCount 18 45088768 262144 D = 14938) := ⟨by decide +kernel⟩
theorem cnt173 : Nat.count Nat.Prime 45350912 = 2738200 :=
  count_step 18 45088768 262144 13447 2723262 14938 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt172 g172.down
def g173 : PLift (segCount 18 45350912 262144 D = 14924) := ⟨by decide +kernel⟩
theorem cnt174 : Nat.count Nat.Prime 45613056 = 2753124 :=
  count_step 18 45350912 262144 13447 2738200 14924 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt173 g173.down
def g174 : PLift (segCount 18 45613056 262144 D = 14850) := ⟨by decide +kernel⟩
theorem cnt175 : Nat.count Nat.Prime 45875200 = 2767974 :=
  count_step 18 45613056 262144 13447 2753124 14850 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt174 g174.down
def g175 : PLift (segCount 18 45875200 262144 D = 14831) := ⟨by decide +kernel⟩
theorem cnt176 : Nat.count Nat.Prime 46137344 = 2782805 :=
  count_step 18 45875200 262144 13447 2767974 14831 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt175 g175.down
def g176 : PLift (segCount 18 46137344 262144 D = 14820) := ⟨by decide +kernel⟩
theorem cnt177 : Nat.count Nat.Prime 46399488 = 2797625 :=
  count_step 18 46137344 262144 13447 2782805 14820 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt176 g176.down
def g177 : PLift (segCount 18 46399488 262144 D = 14884) := ⟨by decide +kernel⟩
theorem cnt178 : Nat.count Nat.Prime 46661632 = 2812509 :=
  count_step 18 46399488 262144 13447 2797625 14884 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt177 g177.down
def g178 : PLift (segCount 18 46661632 262144 D = 14862) := ⟨by decide +kernel⟩
theorem cnt179 : Nat.count Nat.Prime 46923776 = 2827371 :=
  count_step 18 46661632 262144 13447 2812509 14862 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt178 g178.down
def g179 : PLift (segCount 18 46923776 262144 D = 14820) := ⟨by decide +kernel⟩
theorem cnt180 : Nat.count Nat.Prime 47185920 = 2842191 :=
  count_step 18 46923776 262144 13447 2827371 14820 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt179 g179.down
def g180 : PLift (segCount 18 47185920 262144 D = 14792) := ⟨by decide +kernel⟩
theorem cnt181 : Nat.count Nat.Prime 47448064 = 2856983 :=
  count_step 18 47185920 262144 13447 2842191 14792 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt180 g180.down
def g181 : PLift (segCount 18 47448064 262144 D = 14787) := ⟨by decide +kernel⟩
theorem cnt182 : Nat.count Nat.Prime 47710208 = 2871770 :=
  count_step 18 47448064 262144 13447 2856983 14787 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt181 g181.down
def g182 : PLift (segCount 18 47710208 262144 D = 14848) := ⟨by decide +kernel⟩
theorem cnt183 : Nat.count Nat.Prime 47972352 = 2886618 :=
  count_step 18 47710208 262144 13447 2871770 14848 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt182 g182.down
def g183 : PLift (segCount 18 47972352 262144 D = 14689) := ⟨by decide +kernel⟩
theorem cnt184 : Nat.count Nat.Prime 48234496 = 2901307 :=
  count_step 18 47972352 262144 13447 2886618 14689 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt183 g183.down
def g184 : PLift (segCount 18 48234496 262144 D = 14841) := ⟨by decide +kernel⟩
theorem cnt185 : Nat.count Nat.Prime 48496640 = 2916148 :=
  count_step 18 48234496 262144 13447 2901307 14841 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt184 g184.down
def g185 : PLift (segCount 18 48496640 262144 D = 14735) := ⟨by decide +kernel⟩
theorem cnt186 : Nat.count Nat.Prime 48758784 = 2930883 :=
  count_step 18 48496640 262144 13447 2916148 14735 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt185 g185.down
def g186 : PLift (segCount 18 48758784 262144 D = 14835) := ⟨by decide +kernel⟩
theorem cnt187 : Nat.count Nat.Prime 49020928 = 2945718 :=
  count_step 18 48758784 262144 13447 2930883 14835 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt186 g186.down
def g187 : PLift (segCount 18 49020928 262144 D = 14820) := ⟨by decide +kernel⟩
theorem cnt188 : Nat.count Nat.Prime 49283072 = 2960538 :=
  count_step 18 49020928 262144 13447 2945718 14820 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt187 g187.down
def g188 : PLift (segCount 18 49283072 262144 D = 14872) := ⟨by decide +kernel⟩
theorem cnt189 : Nat.count Nat.Prime 49545216 = 2975410 :=
  count_step 18 49283072 262144 13447 2960538 14872 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt188 g188.down
def g189 : PLift (segCount 18 49545216 262144 D = 14825) := ⟨by decide +kernel⟩
theorem cnt190 : Nat.count Nat.Prime 49807360 = 2990235 :=
  count_step 18 49545216 262144 13447 2975410 14825 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt189 g189.down
def g190 : PLift (segCount 18 49807360 262144 D = 14770) := ⟨by decide +kernel⟩
theorem cnt191 : Nat.count Nat.Prime 50069504 = 3005005 :=
  count_step 18 49807360 262144 13447 2990235 14770 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt190 g190.down
def g191 : PLift (segCount 18 50069504 262144 D = 14810) := ⟨by decide +kernel⟩
theorem cnt192 : Nat.count Nat.Prime 50331648 = 3019815 :=
  count_step 18 50069504 262144 13447 3005005 14810 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt191 g191.down
def g192 : PLift (segCount 18 50331648 262144 D = 14807) := ⟨by decide +kernel⟩
theorem cnt193 : Nat.count Nat.Prime 50593792 = 3034622 :=
  count_step 18 50331648 262144 13447 3019815 14807 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt192 g192.down
def g193 : PLift (segCount 18 50593792 262144 D = 14803) := ⟨by decide +kernel⟩
theorem cnt194 : Nat.count Nat.Prime 50855936 = 3049425 :=
  count_step 18 50593792 262144 13447 3034622 14803 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt193 g193.down
def g194 : PLift (segCount 18 50855936 262144 D = 14703) := ⟨by decide +kernel⟩
theorem cnt195 : Nat.count Nat.Prime 51118080 = 3064128 :=
  count_step 18 50855936 262144 13447 3049425 14703 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt194 g194.down
def g195 : PLift (segCount 18 51118080 262144 D = 14774) := ⟨by decide +kernel⟩
theorem cnt196 : Nat.count Nat.Prime 51380224 = 3078902 :=
  count_step 18 51118080 262144 13447 3064128 14774 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt195 g195.down
def g196 : PLift (segCount 18 51380224 262144 D = 14771) := ⟨by decide +kernel⟩
theorem cnt197 : Nat.count Nat.Prime 51642368 = 3093673 :=
  count_step 18 51380224 262144 13447 3078902 14771 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt196 g196.down
def g197 : PLift (segCount 18 51642368 262144 D = 14797) := ⟨by decide +kernel⟩
theorem cnt198 : Nat.count Nat.Prime 51904512 = 3108470 :=
  count_step 18 51642368 262144 13447 3093673 14797 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt197 g197.down
def g198 : PLift (segCount 18 51904512 262144 D = 14716) := ⟨by decide +kernel⟩
theorem cnt199 : Nat.count Nat.Prime 52166656 = 3123186 :=
  count_step 18 51904512 262144 13447 3108470 14716 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt198 g198.down
def g199 : PLift (segCount 18 52166656 262144 D = 14726) := ⟨by decide +kernel⟩
theorem cnt200 : Nat.count Nat.Prime 52428800 = 3137912 :=
  count_step 18 52166656 262144 13447 3123186 14726 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt199 g199.down
def g200 : PLift (segCount 18 52428800 262144 D = 14747) := ⟨by decide +kernel⟩
theorem cnt201 : Nat.count Nat.Prime 52690944 = 3152659 :=
  count_step 18 52428800 262144 13447 3137912 14747 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt200 g200.down
def g201 : PLift (segCount 18 52690944 262144 D = 14752) := ⟨by decide +kernel⟩
theorem cnt202 : Nat.count Nat.Prime 52953088 = 3167411 :=
  count_step 18 52690944 262144 13447 3152659 14752 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt201 g201.down
def g202 : PLift (segCount 18 52953088 262144 D = 14733) := ⟨by decide +kernel⟩
theorem cnt203 : Nat.count Nat.Prime 53215232 = 3182144 :=
  count_step 18 52953088 262144 13447 3167411 14733 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt202 g202.down
def g203 : PLift (segCount 18 53215232 262144 D = 14733) := ⟨by decide +kernel⟩
theorem cnt204 : Nat.count Nat.Prime 53477376 = 3196877 :=
  count_step 18 53215232 262144 13447 3182144 14733 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt203 g203.down
def g204 : PLift (segCount 18 53477376 262144 D = 14685) := ⟨by decide +kernel⟩
theorem cnt205 : Nat.count Nat.Prime 53739520 = 3211562 :=
  count_step 18 53477376 262144 13447 3196877 14685 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt204 g204.down
def g205 : PLift (segCount 18 53739520 262144 D = 14727) := ⟨by decide +kernel⟩
theorem cnt206 : Nat.count Nat.Prime 54001664 = 3226289 :=
  count_step 18 53739520 262144 13447 3211562 14727 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt205 g205.down
def g206 : PLift (segCount 18 54001664 262144 D = 14656) := ⟨by decide +kernel⟩
theorem cnt207 : Nat.count Nat.Prime 54263808 = 3240945 :=
  count_step 18 54001664 262144 13447 3226289 14656 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt206 g206.down
def g207 : PLift (segCount 18 54263808 262144 D = 14657) := ⟨by decide +kernel⟩
theorem cnt208 : Nat.count Nat.Prime 54525952 = 3255602 :=
  count_step 18 54263808 262144 13447 3240945 14657 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt207 g207.down
def g208 : PLift (segCount 18 54525952 262144 D = 14744) := ⟨by decide +kernel⟩
theorem cnt209 : Nat.count Nat.Prime 54788096 = 3270346 :=
  count_step 18 54525952 262144 13447 3255602 14744 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt208 g208.down
def g209 : PLift (segCount 18 54788096 262144 D = 14685) := ⟨by decide +kernel⟩
theorem cnt210 : Nat.count Nat.Prime 55050240 = 3285031 :=
  count_step 18 54788096 262144 13447 3270346 14685 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt209 g209.down
def g210 : PLift (segCount 18 55050240 262144 D = 14718) := ⟨by decide +kernel⟩
theorem cnt211 : Nat.count Nat.Prime 55312384 = 3299749 :=
  count_step 18 55050240 262144 13447 3285031 14718 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt210 g210.down
def g211 : PLift (segCount 18 55312384 262144 D = 14658) := ⟨by decide +kernel⟩
theorem cnt212 : Nat.count Nat.Prime 55574528 = 3314407 :=
  count_step 18 55312384 262144 13447 3299749 14658 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt211 g211.down
def g212 : PLift (segCount 18 55574528 262144 D = 14777) := ⟨by decide +kernel⟩
theorem cnt213 : Nat.count Nat.Prime 55836672 = 3329184 :=
  count_step 18 55574528 262144 13447 3314407 14777 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt212 g212.down
def g213 : PLift (segCount 18 55836672 262144 D = 14701) := ⟨by decide +kernel⟩
theorem cnt214 : Nat.count Nat.Prime 56098816 = 3343885 :=
  count_step 18 55836672 262144 13447 3329184 14701 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt213 g213.down
def g214 : PLift (segCount 18 56098816 262144 D = 14744) := ⟨by decide +kernel⟩
theorem cnt215 : Nat.count Nat.Prime 56360960 = 3358629 :=
  count_step 18 56098816 262144 13447 3343885 14744 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt214 g214.down
def g215 : PLift (segCount 18 56360960 262144 D = 14614) := ⟨by decide +kernel⟩
theorem cnt216 : Nat.count Nat.Prime 56623104 = 3373243 :=
  count_step 18 56360960 262144 13447 3358629 14614 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt215 g215.down
def g216 : PLift (segCount 18 56623104 262144 D = 14739) := ⟨by decide +kernel⟩
theorem cnt217 : Nat.count Nat.Prime 56885248 = 3387982 :=
  count_step 18 56623104 262144 13447 3373243 14739 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt216 g216.down
def g217 : PLift (segCount 18 56885248 262144 D = 14722) := ⟨by decide +kernel⟩
theorem cnt218 : Nat.count Nat.Prime 57147392 = 3402704 :=
  count_step 18 56885248 262144 13447 3387982 14722 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt217 g217.down
def g218 : PLift (segCount 18 57147392 262144 D = 14749) := ⟨by decide +kernel⟩
theorem cnt219 : Nat.count Nat.Prime 57409536 = 3417453 :=
  count_step 18 57147392 262144 13447 3402704 14749 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt218 g218.down
def g219 : PLift (segCount 18 57409536 262144 D = 14626) := ⟨by decide +kernel⟩
theorem cnt220 : Nat.count Nat.Prime 57671680 = 3432079 :=
  count_step 18 57409536 262144 13447 3417453 14626 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt219 g219.down
def g220 : PLift (segCount 18 57671680 262144 D = 14591) := ⟨by decide +kernel⟩
theorem cnt221 : Nat.count Nat.Prime 57933824 = 3446670 :=
  count_step 18 57671680 262144 13447 3432079 14591 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt220 g220.down
def g221 : PLift (segCount 18 57933824 262144 D = 14633) := ⟨by decide +kernel⟩
theorem cnt222 : Nat.count Nat.Prime 58195968 = 3461303 :=
  count_step 18 57933824 262144 13447 3446670 14633 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt221 g221.down
def g222 : PLift (segCount 18 58195968 262144 D = 14669) := ⟨by decide +kernel⟩
theorem cnt223 : Nat.count Nat.Prime 58458112 = 3475972 :=
  count_step 18 58195968 262144 13447 3461303 14669 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt222 g222.down
def g223 : PLift (segCount 18 58458112 262144 D = 14682) := ⟨by decide +kernel⟩
theorem cnt224 : Nat.count Nat.Prime 58720256 = 3490654 :=
  count_step 18 58458112 262144 13447 3475972 14682 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt223 g223.down
def g224 : PLift (segCount 18 58720256 262144 D = 14695) := ⟨by decide +kernel⟩
theorem cnt225 : Nat.count Nat.Prime 58982400 = 3505349 :=
  count_step 18 58720256 262144 13447 3490654 14695 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt224 g224.down
def g225 : PLift (segCount 18 58982400 262144 D = 14567) := ⟨by decide +kernel⟩
theorem cnt226 : Nat.count Nat.Prime 59244544 = 3519916 :=
  count_step 18 58982400 262144 13447 3505349 14567 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt225 g225.down
def g226 : PLift (segCount 18 59244544 262144 D = 14620) := ⟨by decide +kernel⟩
theorem cnt227 : Nat.count Nat.Prime 59506688 = 3534536 :=
  count_step 18 59244544 262144 13447 3519916 14620 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt226 g226.down
def g227 : PLift (segCount 18 59506688 262144 D = 14651) := ⟨by decide +kernel⟩
theorem cnt228 : Nat.count Nat.Prime 59768832 = 3549187 :=
  count_step 18 59506688 262144 13447 3534536 14651 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt227 g227.down
def g228 : PLift (segCount 18 59768832 262144 D = 14650) := ⟨by decide +kernel⟩
theorem cnt229 : Nat.count Nat.Prime 60030976 = 3563837 :=
  count_step 18 59768832 262144 13447 3549187 14650 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt228 g228.down
def g229 : PLift (segCount 18 60030976 262144 D = 14599) := ⟨by decide +kernel⟩
theorem cnt230 : Nat.count Nat.Prime 60293120 = 3578436 :=
  count_step 18 60030976 262144 13447 3563837 14599 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt229 g229.down
def g230 : PLift (segCount 18 60293120 262144 D = 14659) := ⟨by decide +kernel⟩
theorem cnt231 : Nat.count Nat.Prime 60555264 = 3593095 :=
  count_step 18 60293120 262144 13447 3578436 14659 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt230 g230.down
def g231 : PLift (segCount 18 60555264 262144 D = 14696) := ⟨by decide +kernel⟩
theorem cnt232 : Nat.count Nat.Prime 60817408 = 3607791 :=
  count_step 18 60555264 262144 13447 3593095 14696 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt231 g231.down
def g232 : PLift (segCount 18 60817408 262144 D = 14673) := ⟨by decide +kernel⟩
theorem cnt233 : Nat.count Nat.Prime 61079552 = 3622464 :=
  count_step 18 60817408 262144 13447 3607791 14673 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt232 g232.down
def g233 : PLift (segCount 18 61079552 262144 D = 14476) := ⟨by decide +kernel⟩
theorem cnt234 : Nat.count Nat.Prime 61341696 = 3636940 :=
  count_step 18 61079552 262144 13447 3622464 14476 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt233 g233.down
def g234 : PLift (segCount 18 61341696 262144 D = 14569) := ⟨by decide +kernel⟩
theorem cnt235 : Nat.count Nat.Prime 61603840 = 3651509 :=
  count_step 18 61341696 262144 13447 3636940 14569 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt234 g234.down
def g235 : PLift (segCount 18 61603840 262144 D = 14624) := ⟨by decide +kernel⟩
theorem cnt236 : Nat.count Nat.Prime 61865984 = 3666133 :=
  count_step 18 61603840 262144 13447 3651509 14624 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt235 g235.down
def g236 : PLift (segCount 18 61865984 262144 D = 14655) := ⟨by decide +kernel⟩
theorem cnt237 : Nat.count Nat.Prime 62128128 = 3680788 :=
  count_step 18 61865984 262144 13447 3666133 14655 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt236 g236.down
def g237 : PLift (segCount 18 62128128 262144 D = 14608) := ⟨by decide +kernel⟩
theorem cnt238 : Nat.count Nat.Prime 62390272 = 3695396 :=
  count_step 18 62128128 262144 13447 3680788 14608 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt237 g237.down
def g238 : PLift (segCount 18 62390272 262144 D = 14506) := ⟨by decide +kernel⟩
theorem cnt239 : Nat.count Nat.Prime 62652416 = 3709902 :=
  count_step 18 62390272 262144 13447 3695396 14506 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt238 g238.down
def g239 : PLift (segCount 18 62652416 262144 D = 14676) := ⟨by decide +kernel⟩
theorem cnt240 : Nat.count Nat.Prime 62914560 = 3724578 :=
  count_step 18 62652416 262144 13447 3709902 14676 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt239 g239.down
def g240 : PLift (segCount 18 62914560 262144 D = 14551) := ⟨by decide +kernel⟩
theorem cnt241 : Nat.count Nat.Prime 63176704 = 3739129 :=
  count_step 18 62914560 262144 13447 3724578 14551 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt240 g240.down
def g241 : PLift (segCount 18 63176704 262144 D = 14627) := ⟨by decide +kernel⟩
theorem cnt242 : Nat.count Nat.Prime 63438848 = 3753756 :=
  count_step 18 63176704 262144 13447 3739129 14627 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt241 g241.down
def g242 : PLift (segCount 18 63438848 262144 D = 14588) := ⟨by decide +kernel⟩
theorem cnt243 : Nat.count Nat.Prime 63700992 = 3768344 :=
  count_step 18 63438848 262144 13447 3753756 14588 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt242 g242.down
def g243 : PLift (segCount 18 63700992 262144 D = 14696) := ⟨by decide +kernel⟩
theorem cnt244 : Nat.count Nat.Prime 63963136 = 3783040 :=
  count_step 18 63700992 262144 13447 3768344 14696 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt243 g243.down
def g244 : PLift (segCount 18 63963136 262144 D = 14578) := ⟨by decide +kernel⟩
theorem cnt245 : Nat.count Nat.Prime 64225280 = 3797618 :=
  count_step 18 63963136 262144 13447 3783040 14578 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt244 g244.down
def g245 : PLift (segCount 18 64225280 262144 D = 14560) := ⟨by decide +kernel⟩
theorem cnt246 : Nat.count Nat.Prime 64487424 = 3812178 :=
  count_step 18 64225280 262144 13447 3797618 14560 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt245 g245.down
def g246 : PLift (segCount 18 64487424 262144 D = 14470) := ⟨by decide +kernel⟩
theorem cnt247 : Nat.count Nat.Prime 64749568 = 3826648 :=
  count_step 18 64487424 262144 13447 3812178 14470 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt246 g246.down
def g247 : PLift (segCount 18 64749568 262144 D = 14547) := ⟨by decide +kernel⟩
theorem cnt248 : Nat.count Nat.Prime 65011712 = 3841195 :=
  count_step 18 64749568 262144 13447 3826648 14547 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt247 g247.down
def g248 : PLift (segCount 18 65011712 262144 D = 14535) := ⟨by decide +kernel⟩
theorem cnt249 : Nat.count Nat.Prime 65273856 = 3855730 :=
  count_step 18 65011712 262144 13447 3841195 14535 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt248 g248.down
def g249 : PLift (segCount 18 65273856 262144 D = 14636) := ⟨by decide +kernel⟩
theorem cnt250 : Nat.count Nat.Prime 65536000 = 3870366 :=
  count_step 18 65273856 262144 13447 3855730 14636 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt249 g249.down
def g250 : PLift (segCount 18 65536000 262144 D = 14469) := ⟨by decide +kernel⟩
theorem cnt251 : Nat.count Nat.Prime 65798144 = 3884835 :=
  count_step 18 65536000 262144 13447 3870366 14469 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt250 g250.down
def g251 : PLift (segCount 18 65798144 262144 D = 14674) := ⟨by decide +kernel⟩
theorem cnt252 : Nat.count Nat.Prime 66060288 = 3899509 :=
  count_step 18 65798144 262144 13447 3884835 14674 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt251 g251.down
def g252 : PLift (segCount 18 66060288 262144 D = 14639) := ⟨by decide +kernel⟩
theorem cnt253 : Nat.count Nat.Prime 66322432 = 3914148 :=
  count_step 18 66060288 262144 13447 3899509 14639 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt252 g252.down
def g253 : PLift (segCount 18 66322432 262144 D = 14550) := ⟨by decide +kernel⟩
theorem cnt254 : Nat.count Nat.Prime 66584576 = 3928698 :=
  count_step 18 66322432 262144 13447 3914148 14550 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt253 g253.down
def g254 : PLift (segCount 18 66584576 262144 D = 14538) := ⟨by decide +kernel⟩
theorem cnt255 : Nat.count Nat.Prime 66846720 = 3943236 :=
  count_step 18 66584576 262144 13447 3928698 14538 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt254 g254.down
def g255 : PLift (segCount 18 66846720 262144 D = 14573) := ⟨by decide +kernel⟩
theorem cnt256 : Nat.count Nat.Prime 67108864 = 3957809 :=
  count_step 18 66846720 262144 13447 3943236 14573 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt255 g255.down
def g256 : PLift (segCount 18 67108864 262144 D = 14570) := ⟨by decide +kernel⟩
theorem cnt257 : Nat.count Nat.Prime 67371008 = 3972379 :=
  count_step 18 67108864 262144 13447 3957809 14570 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt256 g256.down
def g257 : PLift (segCount 18 67371008 262144 D = 14563) := ⟨by decide +kernel⟩
theorem cnt258 : Nat.count Nat.Prime 67633152 = 3986942 :=
  count_step 18 67371008 262144 13447 3972379 14563 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt257 g257.down
def g258 : PLift (segCount 18 67633152 262144 D = 14560) := ⟨by decide +kernel⟩
theorem cnt259 : Nat.count Nat.Prime 67895296 = 4001502 :=
  count_step 18 67633152 262144 13447 3986942 14560 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt258 g258.down
def g259 : PLift (segCount 18 67895296 262144 D = 14541) := ⟨by decide +kernel⟩
theorem cnt260 : Nat.count Nat.Prime 68157440 = 4016043 :=
  count_step 18 67895296 262144 13447 4001502 14541 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt259 g259.down
def g260 : PLift (segCount 18 68157440 262144 D = 14524) := ⟨by decide +kernel⟩
theorem cnt261 : Nat.count Nat.Prime 68419584 = 4030567 :=
  count_step 18 68157440 262144 13447 4016043 14524 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt260 g260.down
def g261 : PLift (segCount 18 68419584 262144 D = 14494) := ⟨by decide +kernel⟩
theorem cnt262 : Nat.count Nat.Prime 68681728 = 4045061 :=
  count_step 18 68419584 262144 13447 4030567 14494 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt261 g261.down
def g262 : PLift (segCount 18 68681728 262144 D = 14468) := ⟨by decide +kernel⟩
theorem cnt263 : Nat.count Nat.Prime 68943872 = 4059529 :=
  count_step 18 68681728 262144 13447 4045061 14468 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt262 g262.down
def g263 : PLift (segCount 18 68943872 262144 D = 14514) := ⟨by decide +kernel⟩
theorem cnt264 : Nat.count Nat.Prime 69206016 = 4074043 :=
  count_step 18 68943872 262144 13447 4059529 14514 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt263 g263.down
def g264 : PLift (segCount 18 69206016 262144 D = 14582) := ⟨by decide +kernel⟩
theorem cnt265 : Nat.count Nat.Prime 69468160 = 4088625 :=
  count_step 18 69206016 262144 13447 4074043 14582 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt264 g264.down
def g265 : PLift (segCount 18 69468160 262144 D = 14577) := ⟨by decide +kernel⟩
theorem cnt266 : Nat.count Nat.Prime 69730304 = 4103202 :=
  count_step 18 69468160 262144 13447 4088625 14577 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt265 g265.down
def g266 : PLift (segCount 18 69730304 262144 D = 14419) := ⟨by decide +kernel⟩
theorem cnt267 : Nat.count Nat.Prime 69992448 = 4117621 :=
  count_step 18 69730304 262144 13447 4103202 14419 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt266 g266.down
def g267 : PLift (segCount 18 69992448 262144 D = 14537) := ⟨by decide +kernel⟩
theorem cnt268 : Nat.count Nat.Prime 70254592 = 4132158 :=
  count_step 18 69992448 262144 13447 4117621 14537 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt267 g267.down
def g268 : PLift (segCount 18 70254592 262144 D = 14569) := ⟨by decide +kernel⟩
theorem cnt269 : Nat.count Nat.Prime 70516736 = 4146727 :=
  count_step 18 70254592 262144 13447 4132158 14569 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt268 g268.down
def g269 : PLift (segCount 18 70516736 262144 D = 14421) := ⟨by decide +kernel⟩
theorem cnt270 : Nat.count Nat.Prime 70778880 = 4161148 :=
  count_step 18 70516736 262144 13447 4146727 14421 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt269 g269.down
def g270 : PLift (segCount 18 70778880 262144 D = 14494) := ⟨by decide +kernel⟩
theorem cnt271 : Nat.count Nat.Prime 71041024 = 4175642 :=
  count_step 18 70778880 262144 13447 4161148 14494 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt270 g270.down
def g271 : PLift (segCount 18 71041024 262144 D = 14509) := ⟨by decide +kernel⟩
theorem cnt272 : Nat.count Nat.Prime 71303168 = 4190151 :=
  count_step 18 71041024 262144 13447 4175642 14509 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt271 g271.down
def g272 : PLift (segCount 18 71303168 262144 D = 14569) := ⟨by decide +kernel⟩
theorem cnt273 : Nat.count Nat.Prime 71565312 = 4204720 :=
  count_step 18 71303168 262144 13447 4190151 14569 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt272 g272.down
def g273 : PLift (segCount 18 71565312 262144 D = 14429) := ⟨by decide +kernel⟩
theorem cnt274 : Nat.count Nat.Prime 71827456 = 4219149 :=
  count_step 18 71565312 262144 13447 4204720 14429 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt273 g273.down
def g274 : PLift (segCount 18 71827456 262144 D = 14501) := ⟨by decide +kernel⟩
theorem cnt275 : Nat.count Nat.Prime 72089600 = 4233650 :=
  count_step 18 71827456 262144 13447 4219149 14501 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt274 g274.down
def g275 : PLift (segCount 18 72089600 262144 D = 14619) := ⟨by decide +kernel⟩
theorem cnt276 : Nat.count Nat.Prime 72351744 = 4248269 :=
  count_step 18 72089600 262144 13447 4233650 14619 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt275 g275.down
def g276 : PLift (segCount 18 72351744 262144 D = 14427) := ⟨by decide +kernel⟩
theorem cnt277 : Nat.count Nat.Prime 72613888 = 4262696 :=
  count_step 18 72351744 262144 13447 4248269 14427 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt276 g276.down
def g277 : PLift (segCount 18 72613888 262144 D = 14490) := ⟨by decide +kernel⟩
theorem cnt278 : Nat.count Nat.Prime 72876032 = 4277186 :=
  count_step 18 72613888 262144 13447 4262696 14490 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt277 g277.down
def g278 : PLift (segCount 18 72876032 262144 D = 14505) := ⟨by decide +kernel⟩
theorem cnt279 : Nat.count Nat.Prime 73138176 = 4291691 :=
  count_step 18 72876032 262144 13447 4277186 14505 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt278 g278.down
def g279 : PLift (segCount 18 73138176 262144 D = 14448) := ⟨by decide +kernel⟩
theorem cnt280 : Nat.count Nat.Prime 73400320 = 4306139 :=
  count_step 18 73138176 262144 13447 4291691 14448 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt279 g279.down
def g280 : PLift (segCount 18 73400320 262144 D = 14479) := ⟨by decide +kernel⟩
theorem cnt281 : Nat.count Nat.Prime 73662464 = 4320618 :=
  count_step 18 73400320 262144 13447 4306139 14479 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt280 g280.down
def g281 : PLift (segCount 18 73662464 262144 D = 14493) := ⟨by decide +kernel⟩
theorem cnt282 : Nat.count Nat.Prime 73924608 = 4335111 :=
  count_step 18 73662464 262144 13447 4320618 14493 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt281 g281.down
def g282 : PLift (segCount 18 73924608 262144 D = 14359) := ⟨by decide +kernel⟩
theorem cnt283 : Nat.count Nat.Prime 74186752 = 4349470 :=
  count_step 18 73924608 262144 13447 4335111 14359 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt282 g282.down
def g283 : PLift (segCount 18 74186752 262144 D = 14474) := ⟨by decide +kernel⟩
theorem cnt284 : Nat.count Nat.Prime 74448896 = 4363944 :=
  count_step 18 74186752 262144 13447 4349470 14474 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt283 g283.down
def g284 : PLift (segCount 18 74448896 262144 D = 14392) := ⟨by decide +kernel⟩
theorem cnt285 : Nat.count Nat.Prime 74711040 = 4378336 :=
  count_step 18 74448896 262144 13447 4363944 14392 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt284 g284.down
def g285 : PLift (segCount 18 74711040 262144 D = 14504) := ⟨by decide +kernel⟩
theorem cnt286 : Nat.count Nat.Prime 74973184 = 4392840 :=
  count_step 18 74711040 262144 13447 4378336 14504 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt285 g285.down
def g286 : PLift (segCount 18 74973184 262144 D = 14479) := ⟨by decide +kernel⟩
theorem cnt287 : Nat.count Nat.Prime 75235328 = 4407319 :=
  count_step 18 74973184 262144 13447 4392840 14479 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt286 g286.down
def g287 : PLift (segCount 18 75235328 262144 D = 14499) := ⟨by decide +kernel⟩
theorem cnt288 : Nat.count Nat.Prime 75497472 = 4421818 :=
  count_step 18 75235328 262144 13447 4407319 14499 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt287 g287.down
def g288 : PLift (segCount 18 75497472 262144 D = 14444) := ⟨by decide +kernel⟩
theorem cnt289 : Nat.count Nat.Prime 75759616 = 4436262 :=
  count_step 18 75497472 262144 13447 4421818 14444 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt288 g288.down
def g289 : PLift (segCount 18 75759616 262144 D = 14560) := ⟨by decide +kernel⟩
theorem cnt290 : Nat.count Nat.Prime 76021760 = 4450822 :=
  count_step 18 75759616 262144 13447 4436262 14560 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt289 g289.down
def g290 : PLift (segCount 18 76021760 262144 D = 14359) := ⟨by decide +kernel⟩
theorem cnt291 : Nat.count Nat.Prime 76283904 = 4465181 :=
  count_step 18 76021760 262144 13447 4450822 14359 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt290 g290.down
def g291 : PLift (segCount 18 76283904 262144 D = 14399) := ⟨by decide +kernel⟩
theorem cnt292 : Nat.count Nat.Prime 76546048 = 4479580 :=
  count_step 18 76283904 262144 13447 4465181 14399 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt291 g291.down
def g292 : PLift (segCount 18 76546048 262144 D = 14334) := ⟨by decide +kernel⟩
theorem cnt293 : Nat.count Nat.Prime 76808192 = 4493914 :=
  count_step 18 76546048 262144 13447 4479580 14334 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt292 g292.down
def g293 : PLift (segCount 18 76808192 262144 D = 14491) := ⟨by decide +kernel⟩
theorem cnt294 : Nat.count Nat.Prime 77070336 = 4508405 :=
  count_step 18 76808192 262144 13447 4493914 14491 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt293 g293.down
def g294 : PLift (segCount 18 77070336 262144 D = 14423) := ⟨by decide +kernel⟩
theorem cnt295 : Nat.count Nat.Prime 77332480 = 4522828 :=
  count_step 18 77070336 262144 13447 4508405 14423 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt294 g294.down
def g295 : PLift (segCount 18 77332480 262144 D = 14448) := ⟨by decide +kernel⟩
theorem cnt296 : Nat.count Nat.Prime 77594624 = 4537276 :=
  count_step 18 77332480 262144 13447 4522828 14448 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt295 g295.down
def g296 : PLift (segCount 18 77594624 262144 D = 14359) := ⟨by decide +kernel⟩
theorem cnt297 : Nat.count Nat.Prime 77856768 = 4551635 :=
  count_step 18 77594624 262144 13447 4537276 14359 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt296 g296.down
def g297 : PLift (segCount 18 77856768 262144 D = 14472) := ⟨by decide +kernel⟩
theorem cnt298 : Nat.count Nat.Prime 78118912 = 4566107 :=
  count_step 18 77856768 262144 13447 4551635 14472 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt297 g297.down
def g298 : PLift (segCount 18 78118912 262144 D = 14358) := ⟨by decide +kernel⟩
theorem cnt299 : Nat.count Nat.Prime 78381056 = 4580465 :=
  count_step 18 78118912 262144 13447 4566107 14358 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt298 g298.down
def g299 : PLift (segCount 18 78381056 262144 D = 14368) := ⟨by decide +kernel⟩
theorem cnt300 : Nat.count Nat.Prime 78643200 = 4594833 :=
  count_step 18 78381056 262144 13447 4580465 14368 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt299 g299.down
def g300 : PLift (segCount 18 78643200 262144 D = 14424) := ⟨by decide +kernel⟩
theorem cnt301 : Nat.count Nat.Prime 78905344 = 4609257 :=
  count_step 18 78643200 262144 13447 4594833 14424 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt300 g300.down
def g301 : PLift (segCount 18 78905344 262144 D = 14428) := ⟨by decide +kernel⟩
theorem cnt302 : Nat.count Nat.Prime 79167488 = 4623685 :=
  count_step 18 78905344 262144 13447 4609257 14428 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt301 g301.down
def g302 : PLift (segCount 18 79167488 262144 D = 14426) := ⟨by decide +kernel⟩
theorem cnt303 : Nat.count Nat.Prime 79429632 = 4638111 :=
  count_step 18 79167488 262144 13447 4623685 14426 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt302 g302.down
def g303 : PLift (segCount 18 79429632 262144 D = 14377) := ⟨by decide +kernel⟩
theorem cnt304 : Nat.count Nat.Prime 79691776 = 4652488 :=
  count_step 18 79429632 262144 13447 4638111 14377 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt303 g303.down
def g304 : PLift (segCount 18 79691776 262144 D = 14414) := ⟨by decide +kernel⟩
theorem cnt305 : Nat.count Nat.Prime 79953920 = 4666902 :=
  count_step 18 79691776 262144 13447 4652488 14414 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt304 g304.down
def g305 : PLift (segCount 18 79953920 262144 D = 14292) := ⟨by decide +kernel⟩
theorem cnt306 : Nat.count Nat.Prime 80216064 = 4681194 :=
  count_step 18 79953920 262144 13447 4666902 14292 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt305 g305.down
def g306 : PLift (segCount 18 80216064 262144 D = 14509) := ⟨by decide +kernel⟩
theorem cnt307 : Nat.count Nat.Prime 80478208 = 4695703 :=
  count_step 18 80216064 262144 13447 4681194 14509 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt306 g306.down
def g307 : PLift (segCount 18 80478208 262144 D = 14358) := ⟨by decide +kernel⟩
theorem cnt308 : Nat.count Nat.Prime 80740352 = 4710061 :=
  count_step 18 80478208 262144 13447 4695703 14358 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt307 g307.down
def g308 : PLift (segCount 18 80740352 262144 D = 14488) := ⟨by decide +kernel⟩
theorem cnt309 : Nat.count Nat.Prime 81002496 = 4724549 :=
  count_step 18 80740352 262144 13447 4710061 14488 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt308 g308.down
def g309 : PLift (segCount 18 81002496 262144 D = 14529) := ⟨by decide +kernel⟩
theorem cnt310 : Nat.count Nat.Prime 81264640 = 4739078 :=
  count_step 18 81002496 262144 13447 4724549 14529 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt309 g309.down
def g310 : PLift (segCount 18 81264640 262144 D = 14371) := ⟨by decide +kernel⟩
theorem cnt311 : Nat.count Nat.Prime 81526784 = 4753449 :=
  count_step 18 81264640 262144 13447 4739078 14371 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt310 g310.down
def g311 : PLift (segCount 18 81526784 262144 D = 14355) := ⟨by decide +kernel⟩
theorem cnt312 : Nat.count Nat.Prime 81788928 = 4767804 :=
  count_step 18 81526784 262144 13447 4753449 14355 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt311 g311.down
def g312 : PLift (segCount 18 81788928 262144 D = 14446) := ⟨by decide +kernel⟩
theorem cnt313 : Nat.count Nat.Prime 82051072 = 4782250 :=
  count_step 18 81788928 262144 13447 4767804 14446 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt312 g312.down
def g313 : PLift (segCount 18 82051072 262144 D = 14275) := ⟨by decide +kernel⟩
theorem cnt314 : Nat.count Nat.Prime 82313216 = 4796525 :=
  count_step 18 82051072 262144 13447 4782250 14275 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt313 g313.down
def g314 : PLift (segCount 18 82313216 262144 D = 14409) := ⟨by decide +kernel⟩
theorem cnt315 : Nat.count Nat.Prime 82575360 = 4810934 :=
  count_step 18 82313216 262144 13447 4796525 14409 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt314 g314.down
def g315 : PLift (segCount 18 82575360 262144 D = 14444) := ⟨by decide +kernel⟩
theorem cnt316 : Nat.count Nat.Prime 82837504 = 4825378 :=
  count_step 18 82575360 262144 13447 4810934 14444 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt315 g315.down
def g316 : PLift (segCount 18 82837504 262144 D = 14358) := ⟨by decide +kernel⟩
theorem cnt317 : Nat.count Nat.Prime 83099648 = 4839736 :=
  count_step 18 82837504 262144 13447 4825378 14358 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt316 g316.down
def g317 : PLift (segCount 18 83099648 262144 D = 14294) := ⟨by decide +kernel⟩
theorem cnt318 : Nat.count Nat.Prime 83361792 = 4854030 :=
  count_step 18 83099648 262144 13447 4839736 14294 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt317 g317.down
def g318 : PLift (segCount 18 83361792 262144 D = 14390) := ⟨by decide +kernel⟩
theorem cnt319 : Nat.count Nat.Prime 83623936 = 4868420 :=
  count_step 18 83361792 262144 13447 4854030 14390 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt318 g318.down
def g319 : PLift (segCount 18 83623936 262144 D = 14386) := ⟨by decide +kernel⟩
theorem cnt320 : Nat.count Nat.Prime 83886080 = 4882806 :=
  count_step 18 83623936 262144 13447 4868420 14386 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt319 g319.down
def g320 : PLift (segCount 18 83886080 262144 D = 14364) := ⟨by decide +kernel⟩
theorem cnt321 : Nat.count Nat.Prime 84148224 = 4897170 :=
  count_step 18 83886080 262144 13447 4882806 14364 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt320 g320.down
def g321 : PLift (segCount 18 84148224 262144 D = 14299) := ⟨by decide +kernel⟩
theorem cnt322 : Nat.count Nat.Prime 84410368 = 4911469 :=
  count_step 18 84148224 262144 13447 4897170 14299 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt321 g321.down
def g322 : PLift (segCount 18 84410368 262144 D = 14350) := ⟨by decide +kernel⟩
theorem cnt323 : Nat.count Nat.Prime 84672512 = 4925819 :=
  count_step 18 84410368 262144 13447 4911469 14350 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt322 g322.down
def g323 : PLift (segCount 18 84672512 262144 D = 14296) := ⟨by decide +kernel⟩
theorem cnt324 : Nat.count Nat.Prime 84934656 = 4940115 :=
  count_step 18 84672512 262144 13447 4925819 14296 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt323 g323.down
def g324 : PLift (segCount 18 84934656 262144 D = 14325) := ⟨by decide +kernel⟩
theorem cnt325 : Nat.count Nat.Prime 85196800 = 4954440 :=
  count_step 18 84934656 262144 13447 4940115 14325 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt324 g324.down
def g325 : PLift (segCount 18 85196800 262144 D = 14423) := ⟨by decide +kernel⟩
theorem cnt326 : Nat.count Nat.Prime 85458944 = 4968863 :=
  count_step 18 85196800 262144 13447 4954440 14423 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt325 g325.down
def g326 : PLift (segCount 18 85458944 262144 D = 14312) := ⟨by decide +kernel⟩
theorem cnt327 : Nat.count Nat.Prime 85721088 = 4983175 :=
  count_step 18 85458944 262144 13447 4968863 14312 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt326 g326.down
def g327 : PLift (segCount 18 85721088 262144 D = 14389) := ⟨by decide +kernel⟩
theorem cnt328 : Nat.count Nat.Prime 85983232 = 4997564 :=
  count_step 18 85721088 262144 13447 4983175 14389 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt327 g327.down
def g328 : PLift (segCount 18 85983232 262144 D = 14305) := ⟨by decide +kernel⟩
theorem cnt329 : Nat.count Nat.Prime 86245376 = 5011869 :=
  count_step 18 85983232 262144 13447 4997564 14305 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt328 g328.down
def g329 : PLift (segCount 18 86245376 262144 D = 14374) := ⟨by decide +kernel⟩
theorem cnt330 : Nat.count Nat.Prime 86507520 = 5026243 :=
  count_step 18 86245376 262144 13447 5011869 14374 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt329 g329.down
def g330 : PLift (segCount 18 86507520 262144 D = 14353) := ⟨by decide +kernel⟩
theorem cnt331 : Nat.count Nat.Prime 86769664 = 5040596 :=
  count_step 18 86507520 262144 13447 5026243 14353 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt330 g330.down
def g331 : PLift (segCount 18 86769664 262144 D = 14364) := ⟨by decide +kernel⟩
theorem cnt332 : Nat.count Nat.Prime 87031808 = 5054960 :=
  count_step 18 86769664 262144 13447 5040596 14364 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt331 g331.down
def g332 : PLift (segCount 18 87031808 262144 D = 14339) := ⟨by decide +kernel⟩
theorem cnt333 : Nat.count Nat.Prime 87293952 = 5069299 :=
  count_step 18 87031808 262144 13447 5054960 14339 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt332 g332.down
def g333 : PLift (segCount 18 87293952 262144 D = 14270) := ⟨by decide +kernel⟩
theorem cnt334 : Nat.count Nat.Prime 87556096 = 5083569 :=
  count_step 18 87293952 262144 13447 5069299 14270 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt333 g333.down
def g334 : PLift (segCount 18 87556096 262144 D = 14285) := ⟨by decide +kernel⟩
theorem cnt335 : Nat.count Nat.Prime 87818240 = 5097854 :=
  count_step 18 87556096 262144 13447 5083569 14285 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt334 g334.down
def g335 : PLift (segCount 18 87818240 262144 D = 14424) := ⟨by decide +kernel⟩
theorem cnt336 : Nat.count Nat.Prime 88080384 = 5112278 :=
  count_step 18 87818240 262144 13447 5097854 14424 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt335 g335.down
def g336 : PLift (segCount 18 88080384 262144 D = 14389) := ⟨by decide +kernel⟩
theorem cnt337 : Nat.count Nat.Prime 88342528 = 5126667 :=
  count_step 18 88080384 262144 13447 5112278 14389 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt336 g336.down
def g337 : PLift (segCount 18 88342528 262144 D = 14191) := ⟨by decide +kernel⟩
theorem cnt338 : Nat.count Nat.Prime 88604672 = 5140858 :=
  count_step 18 88342528 262144 13447 5126667 14191 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt337 g337.down
def g338 : PLift (segCount 18 88604672 262144 D = 14381) := ⟨by decide +kernel⟩
theorem cnt339 : Nat.count Nat.Prime 88866816 = 5155239 :=
  count_step 18 88604672 262144 13447 5140858 14381 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt338 g338.down
def g339 : PLift (segCount 18 88866816 262144 D = 14346) := ⟨by decide +kernel⟩
theorem cnt340 : Nat.count Nat.Prime 89128960 = 5169585 :=
  count_step 18 88866816 262144 13447 5155239 14346 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt339 g339.down
def g340 : PLift (segCount 18 89128960 262144 D = 14316) := ⟨by decide +kernel⟩
theorem cnt341 : Nat.count Nat.Prime 89391104 = 5183901 :=
  count_step 18 89128960 262144 13447 5169585 14316 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt340 g340.down
def g341 : PLift (segCount 18 89391104 262144 D = 14231) := ⟨by decide +kernel⟩
theorem cnt342 : Nat.count Nat.Prime 89653248 = 5198132 :=
  count_step 18 89391104 262144 13447 5183901 14231 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt341 g341.down
def g342 : PLift (segCount 18 89653248 262144 D = 14226) := ⟨by decide +kernel⟩
theorem cnt343 : Nat.count Nat.Prime 89915392 = 5212358 :=
  count_step 18 89653248 262144 13447 5198132 14226 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt342 g342.down
def g343 : PLift (segCount 18 89915392 262144 D = 14378) := ⟨by decide +kernel⟩
theorem cnt344 : Nat.count Nat.Prime 90177536 = 5226736 :=
  count_step 18 89915392 262144 13447 5212358 14378 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt343 g343.down
def g344 : PLift (segCount 18 90177536 262144 D = 14326) := ⟨by decide +kernel⟩
theorem cnt345 : Nat.count Nat.Prime 90439680 = 5241062 :=
  count_step 18 90177536 262144 13447 5226736 14326 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt344 g344.down
def g345 : PLift (segCount 18 90439680 262144 D = 14309) := ⟨by decide +kernel⟩
theorem cnt346 : Nat.count Nat.Prime 90701824 = 5255371 :=
  count_step 18 90439680 262144 13447 5241062 14309 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt345 g345.down
def g346 : PLift (segCount 18 90701824 262144 D = 14377) := ⟨by decide +kernel⟩
theorem cnt347 : Nat.count Nat.Prime 90963968 = 5269748 :=
  count_step 18 90701824 262144 13447 5255371 14377 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt346 g346.down
def g347 : PLift (segCount 18 90963968 262144 D = 14288) := ⟨by decide +kernel⟩
theorem cnt348 : Nat.count Nat.Prime 91226112 = 5284036 :=
  count_step 18 90963968 262144 13447 5269748 14288 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt347 g347.down
def g348 : PLift (segCount 18 91226112 262144 D = 14295) := ⟨by decide +kernel⟩
theorem cnt349 : Nat.count Nat.Prime 91488256 = 5298331 :=
  count_step 18 91226112 262144 13447 5284036 14295 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt348 g348.down
def g349 : PLift (segCount 18 91488256 262144 D = 14350) := ⟨by decide +kernel⟩
theorem cnt350 : Nat.count Nat.Prime 91750400 = 5312681 :=
  count_step 18 91488256 262144 13447 5298331 14350 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt349 g349.down
def g350 : PLift (segCount 18 91750400 262144 D = 14238) := ⟨by decide +kernel⟩
theorem cnt351 : Nat.count Nat.Prime 92012544 = 5326919 :=
  count_step 18 91750400 262144 13447 5312681 14238 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt350 g350.down
def g351 : PLift (segCount 18 92012544 262144 D = 14277) := ⟨by decide +kernel⟩
theorem cnt352 : Nat.count Nat.Prime 92274688 = 5341196 :=
  count_step 18 92012544 262144 13447 5326919 14277 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt351 g351.down
def g352 : PLift (segCount 18 92274688 262144 D = 14238) := ⟨by decide +kernel⟩
theorem cnt353 : Nat.count Nat.Prime 92536832 = 5355434 :=
  count_step 18 92274688 262144 13447 5341196 14238 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt352 g352.down
def g353 : PLift (segCount 18 92536832 262144 D = 14348) := ⟨by decide +kernel⟩
theorem cnt354 : Nat.count Nat.Prime 92798976 = 5369782 :=
  count_step 18 92536832 262144 13447 5355434 14348 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt353 g353.down
def g354 : PLift (segCount 18 92798976 262144 D = 14190) := ⟨by decide +kernel⟩
theorem cnt355 : Nat.count Nat.Prime 93061120 = 5383972 :=
  count_step 18 92798976 262144 13447 5369782 14190 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt354 g354.down
def g355 : PLift (segCount 18 93061120 262144 D = 14272) := ⟨by decide +kernel⟩
theorem cnt356 : Nat.count Nat.Prime 93323264 = 5398244 :=
  count_step 18 93061120 262144 13447 5383972 14272 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt355 g355.down
def g356 : PLift (segCount 18 93323264 262144 D = 14316) := ⟨by decide +kernel⟩
theorem cnt357 : Nat.count Nat.Prime 93585408 = 5412560 :=
  count_step 18 93323264 262144 13447 5398244 14316 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt356 g356.down
def g357 : PLift (segCount 18 93585408 262144 D = 14227) := ⟨by decide +kernel⟩
theorem cnt358 : Nat.count Nat.Prime 93847552 = 5426787 :=
  count_step 18 93585408 262144 13447 5412560 14227 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt357 g357.down
def g358 : PLift (segCount 18 93847552 262144 D = 14405) := ⟨by decide +kernel⟩
theorem cnt359 : Nat.count Nat.Prime 94109696 = 5441192 :=
  count_step 18 93847552 262144 13447 5426787 14405 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt358 g358.down
def g359 : PLift (segCount 18 94109696 262144 D = 14187) := ⟨by decide +kernel⟩
theorem cnt360 : Nat.count Nat.Prime 94371840 = 5455379 :=
  count_step 18 94109696 262144 13447 5441192 14187 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt359 g359.down
def g360 : PLift (segCount 18 94371840 262144 D = 14299) := ⟨by decide +kernel⟩
theorem cnt361 : Nat.count Nat.Prime 94633984 = 5469678 :=
  count_step 18 94371840 262144 13447 5455379 14299 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt360 g360.down
def g361 : PLift (segCount 18 94633984 262144 D = 14358) := ⟨by decide +kernel⟩
theorem cnt362 : Nat.count Nat.Prime 94896128 = 5484036 :=
  count_step 18 94633984 262144 13447 5469678 14358 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt361 g361.down
def g362 : PLift (segCount 18 94896128 262144 D = 14267) := ⟨by decide +kernel⟩
theorem cnt363 : Nat.count Nat.Prime 95158272 = 5498303 :=
  count_step 18 94896128 262144 13447 5484036 14267 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt362 g362.down
def g363 : PLift (segCount 18 95158272 262144 D = 14300) := ⟨by decide +kernel⟩
theorem cnt364 : Nat.count Nat.Prime 95420416 = 5512603 :=
  count_step 18 95158272 262144 13447 5498303 14300 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt363 g363.down
def g364 : PLift (segCount 18 95420416 262144 D = 14267) := ⟨by decide +kernel⟩
theorem cnt365 : Nat.count Nat.Prime 95682560 = 5526870 :=
  count_step 18 95420416 262144 13447 5512603 14267 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt364 g364.down
def g365 : PLift (segCount 18 95682560 262144 D = 14283) := ⟨by decide +kernel⟩
theorem cnt366 : Nat.count Nat.Prime 95944704 = 5541153 :=
  count_step 18 95682560 262144 13447 5526870 14283 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt365 g365.down
def g366 : PLift (segCount 18 95944704 262144 D = 14225) := ⟨by decide +kernel⟩
theorem cnt367 : Nat.count Nat.Prime 96206848 = 5555378 :=
  count_step 18 95944704 262144 13447 5541153 14225 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt366 g366.down
def g367 : PLift (segCount 18 96206848 262144 D = 14250) := ⟨by decide +kernel⟩
theorem cnt368 : Nat.count Nat.Prime 96468992 = 5569628 :=
  count_step 18 96206848 262144 13447 5555378 14250 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt367 g367.down
def g368 : PLift (segCount 18 96468992 262144 D = 14307) := ⟨by decide +kernel⟩
theorem cnt369 : Nat.count Nat.Prime 96731136 = 5583935 :=
  count_step 18 96468992 262144 13447 5569628 14307 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt368 g368.down
def g369 : PLift (segCount 18 96731136 262144 D = 14246) := ⟨by decide +kernel⟩
theorem cnt370 : Nat.count Nat.Prime 96993280 = 5598181 :=
  count_step 18 96731136 262144 13447 5583935 14246 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt369 g369.down
def g370 : PLift (segCount 18 96993280 262144 D = 14198) := ⟨by decide +kernel⟩
theorem cnt371 : Nat.count Nat.Prime 97255424 = 5612379 :=
  count_step 18 96993280 262144 13447 5598181 14198 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt370 g370.down
def g371 : PLift (segCount 18 97255424 262144 D = 14326) := ⟨by decide +kernel⟩
theorem cnt372 : Nat.count Nat.Prime 97517568 = 5626705 :=
  count_step 18 97255424 262144 13447 5612379 14326 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt371 g371.down
def g372 : PLift (segCount 18 97517568 262144 D = 14280) := ⟨by decide +kernel⟩
theorem cnt373 : Nat.count Nat.Prime 97779712 = 5640985 :=
  count_step 18 97517568 262144 13447 5626705 14280 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt372 g372.down
def g373 : PLift (segCount 18 97779712 262144 D = 14235) := ⟨by decide +kernel⟩
theorem cnt374 : Nat.count Nat.Prime 98041856 = 5655220 :=
  count_step 18 97779712 262144 13447 5640985 14235 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt373 g373.down
def g374 : PLift (segCount 18 98041856 262144 D = 14227) := ⟨by decide +kernel⟩
theorem cnt375 : Nat.count Nat.Prime 98304000 = 5669447 :=
  count_step 18 98041856 262144 13447 5655220 14227 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt374 g374.down
def g375 : PLift (segCount 18 98304000 262144 D = 14305) := ⟨by decide +kernel⟩
theorem cnt376 : Nat.count Nat.Prime 98566144 = 5683752 :=
  count_step 18 98304000 262144 13447 5669447 14305 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt375 g375.down
def g376 : PLift (segCount 18 98566144 262144 D = 14129) := ⟨by decide +kernel⟩
theorem cnt377 : Nat.count Nat.Prime 98828288 = 5697881 :=
  count_step 18 98566144 262144 13447 5683752 14129 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt376 g376.down
def g377 : PLift (segCount 18 98828288 262144 D = 14244) := ⟨by decide +kernel⟩
theorem cnt378 : Nat.count Nat.Prime 99090432 = 5712125 :=
  count_step 18 98828288 262144 13447 5697881 14244 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt377 g377.down
def g378 : PLift (segCount 18 99090432 262144 D = 14131) := ⟨by decide +kernel⟩
theorem cnt379 : Nat.count Nat.Prime 99352576 = 5726256 :=
  count_step 18 99090432 262144 13447 5712125 14131 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt378 g378.down
def g379 : PLift (segCount 18 99352576 262144 D = 14294) := ⟨by decide +kernel⟩
theorem cnt380 : Nat.count Nat.Prime 99614720 = 5740550 :=
  count_step 18 99352576 262144 13447 5726256 14294 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt379 g379.down
def g380 : PLift (segCount 18 99614720 262144 D = 14181) := ⟨by decide +kernel⟩
theorem cnt381 : Nat.count Nat.Prime 99876864 = 5754731 :=
  count_step 18 99614720 262144 13447 5740550 14181 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt380 g380.down
def g381 : PLift (segCount 18 99876864 262144 D = 14294) := ⟨by decide +kernel⟩
theorem cnt382 : Nat.count Nat.Prime 100139008 = 5769025 :=
  count_step 18 99876864 262144 13447 5754731 14294 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt381 g381.down
def g382 : PLift (segCount 18 100139008 262144 D = 14204) := ⟨by decide +kernel⟩
theorem cnt383 : Nat.count Nat.Prime 100401152 = 5783229 :=
  count_step 18 100139008 262144 13447 5769025 14204 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt382 g382.down
def g383 : PLift (segCount 18 100401152 262144 D = 14177) := ⟨by decide +kernel⟩
theorem cnt384 : Nat.count Nat.Prime 100663296 = 5797406 :=
  count_step 18 100401152 262144 13447 5783229 14177 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt383 g383.down
def g384 : PLift (segCount 18 100663296 262144 D = 14193) := ⟨by decide +kernel⟩
theorem cnt385 : Nat.count Nat.Prime 100925440 = 5811599 :=
  count_step 18 100663296 262144 13447 5797406 14193 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt384 g384.down
def g385 : PLift (segCount 18 100925440 262144 D = 14254) := ⟨by decide +kernel⟩
theorem cnt386 : Nat.count Nat.Prime 101187584 = 5825853 :=
  count_step 18 100925440 262144 13447 5811599 14254 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt385 g385.down
def g386 : PLift (segCount 18 101187584 262144 D = 14263) := ⟨by decide +kernel⟩
theorem cnt387 : Nat.count Nat.Prime 101449728 = 5840116 :=
  count_step 18 101187584 262144 13447 5825853 14263 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt386 g386.down
def g387 : PLift (segCount 18 101449728 262144 D = 14192) := ⟨by decide +kernel⟩
theorem cnt388 : Nat.count Nat.Prime 101711872 = 5854308 :=
  count_step 18 101449728 262144 13447 5840116 14192 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt387 g387.down
def g388 : PLift (segCount 18 101711872 262144 D = 14269) := ⟨by decide +kernel⟩
theorem cnt389 : Nat.count Nat.Prime 101974016 = 5868577 :=
  count_step 18 101711872 262144 13447 5854308 14269 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt388 g388.down
def g389 : PLift (segCount 18 101974016 262144 D = 14230) := ⟨by decide +kernel⟩
theorem cnt390 : Nat.count Nat.Prime 102236160 = 5882807 :=
  count_step 18 101974016 262144 13447 5868577 14230 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt389 g389.down
def g390 : PLift (segCount 18 102236160 262144 D = 14327) := ⟨by decide +kernel⟩
theorem cnt391 : Nat.count Nat.Prime 102498304 = 5897134 :=
  count_step 18 102236160 262144 13447 5882807 14327 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt390 g390.down
def g391 : PLift (segCount 18 102498304 262144 D = 14216) := ⟨by decide +kernel⟩
theorem cnt392 : Nat.count Nat.Prime 102760448 = 5911350 :=
  count_step 18 102498304 262144 13447 5897134 14216 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt391 g391.down
def g392 : PLift (segCount 18 102760448 262144 D = 14158) := ⟨by decide +kernel⟩
theorem cnt393 : Nat.count Nat.Prime 103022592 = 5925508 :=
  count_step 18 102760448 262144 13447 5911350 14158 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt392 g392.down
def g393 : PLift (segCount 18 103022592 262144 D = 14183) := ⟨by decide +kernel⟩
theorem cnt394 : Nat.count Nat.Prime 103284736 = 5939691 :=
  count_step 18 103022592 262144 13447 5925508 14183 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt393 g393.down
def g394 : PLift (segCount 18 103284736 262144 D = 14233) := ⟨by decide +kernel⟩
theorem cnt395 : Nat.count Nat.Prime 103546880 = 5953924 :=
  count_step 18 103284736 262144 13447 5939691 14233 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt394 g394.down
def g395 : PLift (segCount 18 103546880 262144 D = 14169) := ⟨by decide +kernel⟩
theorem cnt396 : Nat.count Nat.Prime 103809024 = 5968093 :=
  count_step 18 103546880 262144 13447 5953924 14169 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt395 g395.down
def g396 : PLift (segCount 18 103809024 262144 D = 14294) := ⟨by decide +kernel⟩
theorem cnt397 : Nat.count Nat.Prime 104071168 = 5982387 :=
  count_step 18 103809024 262144 13447 5968093 14294 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt396 g396.down
def g397 : PLift (segCount 18 104071168 262144 D = 14256) := ⟨by decide +kernel⟩
theorem cnt398 : Nat.count Nat.Prime 104333312 = 5996643 :=
  count_step 18 104071168 262144 13447 5982387 14256 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt397 g397.down
def g398 : PLift (segCount 18 104333312 262144 D = 14186) := ⟨by decide +kernel⟩
theorem cnt399 : Nat.count Nat.Prime 104595456 = 6010829 :=
  count_step 18 104333312 262144 13447 5996643 14186 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt398 g398.down
def g399 : PLift (segCount 18 104595456 262144 D = 14180) := ⟨by decide +kernel⟩
theorem cnt400 : Nat.count Nat.Prime 104857600 = 6025009 :=
  count_step 18 104595456 262144 13447 6010829 14180 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt399 g399.down
def g400 : PLift (segCount 18 104857600 262144 D = 14165) := ⟨by decide +kernel⟩
theorem cnt401 : Nat.count Nat.Prime 105119744 = 6039174 :=
  count_step 18 104857600 262144 13447 6025009 14165 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt400 g400.down
def g401 : PLift (segCount 18 105119744 262144 D = 14222) := ⟨by decide +kernel⟩
theorem cnt402 : Nat.count Nat.Prime 105381888 = 6053396 :=
  count_step 18 105119744 262144 13447 6039174 14222 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt401 g401.down
def g402 : PLift (segCount 18 105381888 262144 D = 14121) := ⟨by decide +kernel⟩
theorem cnt403 : Nat.count Nat.Prime 105644032 = 6067517 :=
  count_step 18 105381888 262144 13447 6053396 14121 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt402 g402.down
def g403 : PLift (segCount 18 105644032 262144 D = 14212) := ⟨by decide +kernel⟩
theorem cnt404 : Nat.count Nat.Prime 105906176 = 6081729 :=
  count_step 18 105644032 262144 13447 6067517 14212 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt403 g403.down
def g404 : PLift (segCount 18 105906176 262144 D = 14121) := ⟨by decide +kernel⟩
theorem cnt405 : Nat.count Nat.Prime 106168320 = 6095850 :=
  count_step 18 105906176 262144 13447 6081729 14121 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt404 g404.down
def g405 : PLift (segCount 18 106168320 262144 D = 14182) := ⟨by decide +kernel⟩
theorem cnt406 : Nat.count Nat.Prime 106430464 = 6110032 :=
  count_step 18 106168320 262144 13447 6095850 14182 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt405 g405.down
def g406 : PLift (segCount 18 106430464 262144 D = 14229) := ⟨by decide +kernel⟩
theorem cnt407 : Nat.count Nat.Prime 106692608 = 6124261 :=
  count_step 18 106430464 262144 13447 6110032 14229 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt406 g406.down
def g407 : PLift (segCount 18 106692608 262144 D = 14098) := ⟨by decide +kernel⟩
theorem cnt408 : Nat.count Nat.Prime 106954752 = 6138359 :=
  count_step 18 106692608 262144 13447 6124261 14098 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt407 g407.down
def g408 : PLift (segCount 18 106954752 262144 D = 14264) := ⟨by decide +kernel⟩
theorem cnt409 : Nat.count Nat.Prime 107216896 = 6152623 :=
  count_step 18 106954752 262144 13447 6138359 14264 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt408 g408.down
def g409 : PLift (segCount 18 107216896 262144 D = 14227) := ⟨by decide +kernel⟩
theorem cnt410 : Nat.count Nat.Prime 107479040 = 6166850 :=
  count_step 18 107216896 262144 13447 6152623 14227 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt409 g409.down
def g410 : PLift (segCount 18 107479040 262144 D = 14223) := ⟨by decide +kernel⟩
theorem cnt411 : Nat.count Nat.Prime 107741184 = 6181073 :=
  count_step 18 107479040 262144 13447 6166850 14223 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt410 g410.down
def g411 : PLift (segCount 18 107741184 262144 D = 14073) := ⟨by decide +kernel⟩
theorem cnt412 : Nat.count Nat.Prime 108003328 = 6195146 :=
  count_step 18 107741184 262144 13447 6181073 14073 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt411 g411.down
def g412 : PLift (segCount 18 108003328 262144 D = 14229) := ⟨by decide +kernel⟩
theorem cnt413 : Nat.count Nat.Prime 108265472 = 6209375 :=
  count_step 18 108003328 262144 13447 6195146 14229 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt412 g412.down
def g413 : PLift (segCount 18 108265472 262144 D = 14322) := ⟨by decide +kernel⟩
theorem cnt414 : Nat.count Nat.Prime 108527616 = 6223697 :=
  count_step 18 108265472 262144 13447 6209375 14322 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt413 g413.down
def g414 : PLift (segCount 18 108527616 262144 D = 14157) := ⟨by decide +kernel⟩
theorem cnt415 : Nat.count Nat.Prime 108789760 = 6237854 :=
  count_step 18 108527616 262144 13447 6223697 14157 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt414 g414.down
def g415 : PLift (segCount 18 108789760 262144 D = 14129) := ⟨by decide +kernel⟩
theorem cnt416 : Nat.count Nat.Prime 109051904 = 6251983 :=
  count_step 18 108789760 262144 13447 6237854 14129 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt415 g415.down
def g416 : PLift (segCount 18 109051904 262144 D = 14180) := ⟨by decide +kernel⟩
theorem cnt417 : Nat.count Nat.Prime 109314048 = 6266163 :=
  count_step 18 109051904 262144 13447 6251983 14180 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt416 g416.down
def g417 : PLift (segCount 18 109314048 262144 D = 14230) := ⟨by decide +kernel⟩
theorem cnt418 : Nat.count Nat.Prime 109576192 = 6280393 :=
  count_step 18 109314048 262144 13447 6266163 14230 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt417 g417.down
def g418 : PLift (segCount 18 109576192 262144 D = 14161) := ⟨by decide +kernel⟩
theorem cnt419 : Nat.count Nat.Prime 109838336 = 6294554 :=
  count_step 18 109576192 262144 13447 6280393 14161 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt418 g418.down
def g419 : PLift (segCount 18 109838336 262144 D = 14281) := ⟨by decide +kernel⟩
theorem cnt420 : Nat.count Nat.Prime 110100480 = 6308835 :=
  count_step 18 109838336 262144 13447 6294554 14281 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt419 g419.down
def g420 : PLift (segCount 18 110100480 262144 D = 13912) := ⟨by decide +kernel⟩
theorem cnt421 : Nat.count Nat.Prime 110362624 = 6322747 :=
  count_step 18 110100480 262144 13447 6308835 13912 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt420 g420.down
def g421 : PLift (segCount 18 110362624 262144 D = 14174) := ⟨by decide +kernel⟩
theorem cnt422 : Nat.count Nat.Prime 110624768 = 6336921 :=
  count_step 18 110362624 262144 13447 6322747 14174 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt421 g421.down
def g422 : PLift (segCount 18 110624768 262144 D = 14163) := ⟨by decide +kernel⟩
theorem cnt423 : Nat.count Nat.Prime 110886912 = 6351084 :=
  count_step 18 110624768 262144 13447 6336921 14163 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt422 g422.down
def g423 : PLift (segCount 18 110886912 262144 D = 14153) := ⟨by decide +kernel⟩
theorem cnt424 : Nat.count Nat.Prime 111149056 = 6365237 :=
  count_step 18 110886912 262144 13447 6351084 14153 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt423 g423.down
def g424 : PLift (segCount 18 111149056 262144 D = 14150) := ⟨by decide +kernel⟩
theorem cnt425 : Nat.count Nat.Prime 111411200 = 6379387 :=
  count_step 18 111149056 262144 13447 6365237 14150 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt424 g424.down
def g425 : PLift (segCount 18 111411200 262144 D = 14009) := ⟨by decide +kernel⟩
theorem cnt426 : Nat.count Nat.Prime 111673344 = 6393396 :=
  count_step 18 111411200 262144 13447 6379387 14009 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt425 g425.down
def g426 : PLift (segCount 18 111673344 262144 D = 14166) := ⟨by decide +kernel⟩
theorem cnt427 : Nat.count Nat.Prime 111935488 = 6407562 :=
  count_step 18 111673344 262144 13447 6393396 14166 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt426 g426.down
def g427 : PLift (segCount 18 111935488 262144 D = 14307) := ⟨by decide +kernel⟩
theorem cnt428 : Nat.count Nat.Prime 112197632 = 6421869 :=
  count_step 18 111935488 262144 13447 6407562 14307 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt427 g427.down
def g428 : PLift (segCount 18 112197632 262144 D = 14054) := ⟨by decide +kernel⟩
theorem cnt429 : Nat.count Nat.Prime 112459776 = 6435923 :=
  count_step 18 112197632 262144 13447 6421869 14054 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt428 g428.down
def g429 : PLift (segCount 18 112459776 262144 D = 14131) := ⟨by decide +kernel⟩
theorem cnt430 : Nat.count Nat.Prime 112721920 = 6450054 :=
  count_step 18 112459776 262144 13447 6435923 14131 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt429 g429.down
def g430 : PLift (segCount 18 112721920 262144 D = 14160) := ⟨by decide +kernel⟩
theorem cnt431 : Nat.count Nat.Prime 112984064 = 6464214 :=
  count_step 18 112721920 262144 13447 6450054 14160 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt430 g430.down
def g431 : PLift (segCount 18 112984064 262144 D = 14178) := ⟨by decide +kernel⟩
theorem cnt432 : Nat.count Nat.Prime 113246208 = 6478392 :=
  count_step 18 112984064 262144 13447 6464214 14178 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt431 g431.down
def g432 : PLift (segCount 18 113246208 262144 D = 14126) := ⟨by decide +kernel⟩
theorem cnt433 : Nat.count Nat.Prime 113508352 = 6492518 :=
  count_step 18 113246208 262144 13447 6478392 14126 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt432 g432.down
def g433 : PLift (segCount 18 113508352 262144 D = 14009) := ⟨by decide +kernel⟩
theorem cnt434 : Nat.count Nat.Prime 113770496 = 6506527 :=
  count_step 18 113508352 262144 13447 6492518 14009 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt433 g433.down
def g434 : PLift (segCount 18 113770496 262144 D = 14078) := ⟨by decide +kernel⟩
theorem cnt435 : Nat.count Nat.Prime 114032640 = 6520605 :=
  count_step 18 113770496 262144 13447 6506527 14078 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt434 g434.down
def g435 : PLift (segCount 18 114032640 262144 D = 14152) := ⟨by decide +kernel⟩
theorem cnt436 : Nat.count Nat.Prime 114294784 = 6534757 :=
  count_step 18 114032640 262144 13447 6520605 14152 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt435 g435.down
def g436 : PLift (segCount 18 114294784 262144 D = 14025) := ⟨by decide +kernel⟩
theorem cnt437 : Nat.count Nat.Prime 114556928 = 6548782 :=
  count_step 18 114294784 262144 13447 6534757 14025 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt436 g436.down
def g437 : PLift (segCount 18 114556928 262144 D = 14129) := ⟨by decide +kernel⟩
theorem cnt438 : Nat.count Nat.Prime 114819072 = 6562911 :=
  count_step 18 114556928 262144 13447 6548782 14129 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt437 g437.down
def g438 : PLift (segCount 18 114819072 262144 D = 14194) := ⟨by decide +kernel⟩
theorem cnt439 : Nat.count Nat.Prime 115081216 = 6577105 :=
  count_step 18 114819072 262144 13447 6562911 14194 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt438 g438.down
def g439 : PLift (segCount 18 115081216 262144 D = 14042) := ⟨by decide +kernel⟩
theorem cnt440 : Nat.count Nat.Prime 115343360 = 6591147 :=
  count_step 18 115081216 262144 13447 6577105 14042 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt439 g439.down
def g440 : PLift (segCount 18 115343360 262144 D = 14126) := ⟨by decide +kernel⟩
theorem cnt441 : Nat.count Nat.Prime 115605504 = 6605273 :=
  count_step 18 115343360 262144 13447 6591147 14126 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt440 g440.down
def g441 : PLift (segCount 18 115605504 262144 D = 14078) := ⟨by decide +kernel⟩
theorem cnt442 : Nat.count Nat.Prime 115867648 = 6619351 :=
  count_step 18 115605504 262144 13447 6605273 14078 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt441 g441.down
def g442 : PLift (segCount 18 115867648 262144 D = 14265) := ⟨by decide +kernel⟩
theorem cnt443 : Nat.count Nat.Prime 116129792 = 6633616 :=
  count_step 18 115867648 262144 13447 6619351 14265 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt442 g442.down
def g443 : PLift (segCount 18 116129792 262144 D = 14129) := ⟨by decide +kernel⟩
theorem cnt444 : Nat.count Nat.Prime 116391936 = 6647745 :=
  count_step 18 116129792 262144 13447 6633616 14129 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt443 g443.down
def g444 : PLift (segCount 18 116391936 262144 D = 14115) := ⟨by decide +kernel⟩
theorem cnt445 : Nat.count Nat.Prime 116654080 = 6661860 :=
  count_step 18 116391936 262144 13447 6647745 14115 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt444 g444.down
def g445 : PLift (segCount 18 116654080 262144 D = 14053) := ⟨by decide +kernel⟩
theorem cnt446 : Nat.count Nat.Prime 116916224 = 6675913 :=
  count_step 18 116654080 262144 13447 6661860 14053 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt445 g445.down
def g446 : PLift (segCount 18 116916224 262144 D = 14118) := ⟨by decide +kernel⟩
theorem cnt447 : Nat.count Nat.Prime 117178368 = 6690031 :=
  count_step 18 116916224 262144 13447 6675913 14118 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt446 g446.down
def g447 : PLift (segCount 18 117178368 262144 D = 14064) := ⟨by decide +kernel⟩
theorem cnt448 : Nat.count Nat.Prime 117440512 = 6704095 :=
  count_step 18 117178368 262144 13447 6690031 14064 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt447 g447.down
def g448 : PLift (segCount 18 117440512 262144 D = 14120) := ⟨by decide +kernel⟩
theorem cnt449 : Nat.count Nat.Prime 117702656 = 6718215 :=
  count_step 18 117440512 262144 13447 6704095 14120 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt448 g448.down
def g449 : PLift (segCount 18 117702656 262144 D = 14148) := ⟨by decide +kernel⟩
theorem cnt450 : Nat.count Nat.Prime 117964800 = 6732363 :=
  count_step 18 117702656 262144 13447 6718215 14148 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt449 g449.down
def g450 : PLift (segCount 18 117964800 262144 D = 14076) := ⟨by decide +kernel⟩
theorem cnt451 : Nat.count Nat.Prime 118226944 = 6746439 :=
  count_step 18 117964800 262144 13447 6732363 14076 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt450 g450.down
def g451 : PLift (segCount 18 118226944 262144 D = 14116) := ⟨by decide +kernel⟩
theorem cnt452 : Nat.count Nat.Prime 118489088 = 6760555 :=
  count_step 18 118226944 262144 13447 6746439 14116 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt451 g451.down
def g452 : PLift (segCount 18 118489088 262144 D = 14110) := ⟨by decide +kernel⟩
theorem cnt453 : Nat.count Nat.Prime 118751232 = 6774665 :=
  count_step 18 118489088 262144 13447 6760555 14110 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt452 g452.down
def g453 : PLift (segCount 18 118751232 262144 D = 13968) := ⟨by decide +kernel⟩
theorem cnt454 : Nat.count Nat.Prime 119013376 = 6788633 :=
  count_step 18 118751232 262144 13447 6774665 13968 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt453 g453.down
def g454 : PLift (segCount 18 119013376 262144 D = 13993) := ⟨by decide +kernel⟩
theorem cnt455 : Nat.count Nat.Prime 119275520 = 6802626 :=
  count_step 18 119013376 262144 13447 6788633 13993 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt454 g454.down
def g455 : PLift (segCount 18 119275520 262144 D = 14123) := ⟨by decide +kernel⟩
theorem cnt456 : Nat.count Nat.Prime 119537664 = 6816749 :=
  count_step 18 119275520 262144 13447 6802626 14123 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt455 g455.down
def g456 : PLift (segCount 18 119537664 262144 D = 14052) := ⟨by decide +kernel⟩
theorem cnt457 : Nat.count Nat.Prime 119799808 = 6830801 :=
  count_step 18 119537664 262144 13447 6816749 14052 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt456 g456.down
def g457 : PLift (segCount 18 119799808 262144 D = 14239) := ⟨by decide +kernel⟩
theorem cnt458 : Nat.count Nat.Prime 120061952 = 6845040 :=
  count_step 18 119799808 262144 13447 6830801 14239 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt457 g457.down
def g458 : PLift (segCount 18 120061952 262144 D = 14049) := ⟨by decide +kernel⟩
theorem cnt459 : Nat.count Nat.Prime 120324096 = 6859089 :=
  count_step 18 120061952 262144 13447 6845040 14049 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt458 g458.down
def g459 : PLift (segCount 18 120324096 262144 D = 14013) := ⟨by decide +kernel⟩
theorem cnt460 : Nat.count Nat.Prime 120586240 = 6873102 :=
  count_step 18 120324096 262144 13447 6859089 14013 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt459 g459.down
def g460 : PLift (segCount 18 120586240 262144 D = 13972) := ⟨by decide +kernel⟩
theorem cnt461 : Nat.count Nat.Prime 120848384 = 6887074 :=
  count_step 18 120586240 262144 13447 6873102 13972 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt460 g460.down
def g461 : PLift (segCount 18 120848384 262144 D = 14225) := ⟨by decide +kernel⟩
theorem cnt462 : Nat.count Nat.Prime 121110528 = 6901299 :=
  count_step 18 120848384 262144 13447 6887074 14225 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt461 g461.down
def g462 : PLift (segCount 18 121110528 262144 D = 14051) := ⟨by decide +kernel⟩
theorem cnt463 : Nat.count Nat.Prime 121372672 = 6915350 :=
  count_step 18 121110528 262144 13447 6901299 14051 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt462 g462.down
def g463 : PLift (segCount 18 121372672 262144 D = 14077) := ⟨by decide +kernel⟩
theorem cnt464 : Nat.count Nat.Prime 121634816 = 6929427 :=
  count_step 18 121372672 262144 13447 6915350 14077 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt463 g463.down
def g464 : PLift (segCount 18 121634816 262144 D = 14064) := ⟨by decide +kernel⟩
theorem cnt465 : Nat.count Nat.Prime 121896960 = 6943491 :=
  count_step 18 121634816 262144 13447 6929427 14064 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt464 g464.down
def g465 : PLift (segCount 18 121896960 262144 D = 14093) := ⟨by decide +kernel⟩
theorem cnt466 : Nat.count Nat.Prime 122159104 = 6957584 :=
  count_step 18 121896960 262144 13447 6943491 14093 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt465 g465.down
def g466 : PLift (segCount 18 122159104 262144 D = 13998) := ⟨by decide +kernel⟩
theorem cnt467 : Nat.count Nat.Prime 122421248 = 6971582 :=
  count_step 18 122159104 262144 13447 6957584 13998 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt466 g466.down
def g467 : PLift (segCount 18 122421248 262144 D = 14041) := ⟨by decide +kernel⟩
theorem cnt468 : Nat.count Nat.Prime 122683392 = 6985623 :=
  count_step 18 122421248 262144 13447 6971582 14041 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt467 g467.down
def g468 : PLift (segCount 18 122683392 262144 D = 14143) := ⟨by decide +kernel⟩
theorem cnt469 : Nat.count Nat.Prime 122945536 = 6999766 :=
  count_step 18 122683392 262144 13447 6985623 14143 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt468 g468.down
def g469 : PLift (segCount 18 122945536 262144 D = 14041) := ⟨by decide +kernel⟩
theorem cnt470 : Nat.count Nat.Prime 123207680 = 7013807 :=
  count_step 18 122945536 262144 13447 6999766 14041 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt469 g469.down
def g470 : PLift (segCount 18 123207680 262144 D = 14156) := ⟨by decide +kernel⟩
theorem cnt471 : Nat.count Nat.Prime 123469824 = 7027963 :=
  count_step 18 123207680 262144 13447 7013807 14156 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt470 g470.down
def g471 : PLift (segCount 18 123469824 262144 D = 14060) := ⟨by decide +kernel⟩
theorem cnt472 : Nat.count Nat.Prime 123731968 = 7042023 :=
  count_step 18 123469824 262144 13447 7027963 14060 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt471 g471.down
def g472 : PLift (segCount 18 123731968 262144 D = 14116) := ⟨by decide +kernel⟩
theorem cnt473 : Nat.count Nat.Prime 123994112 = 7056139 :=
  count_step 18 123731968 262144 13447 7042023 14116 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt472 g472.down
def g473 : PLift (segCount 18 123994112 262144 D = 14091) := ⟨by decide +kernel⟩
theorem cnt474 : Nat.count Nat.Prime 124256256 = 7070230 :=
  count_step 18 123994112 262144 13447 7056139 14091 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt473 g473.down
def g474 : PLift (segCount 18 124256256 262144 D = 14102) := ⟨by decide +kernel⟩
theorem cnt475 : Nat.count Nat.Prime 124518400 = 7084332 :=
  count_step 18 124256256 262144 13447 7070230 14102 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt474 g474.down
def g475 : PLift (segCount 18 124518400 262144 D = 14044) := ⟨by decide +kernel⟩
theorem cnt476 : Nat.count Nat.Prime 124780544 = 7098376 :=
  count_step 18 124518400 262144 13447 7084332 14044 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt475 g475.down
def g476 : PLift (segCount 18 124780544 262144 D = 14034) := ⟨by decide +kernel⟩
theorem cnt477 : Nat.count Nat.Prime 125042688 = 7112410 :=
  count_step 18 124780544 262144 13447 7098376 14034 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt476 g476.down
def g477 : PLift (segCount 18 125042688 262144 D = 14084) := ⟨by decide +kernel⟩
theorem cnt478 : Nat.count Nat.Prime 125304832 = 7126494 :=
  count_step 18 125042688 262144 13447 7112410 14084 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt477 g477.down
def g478 : PLift (segCount 18 125304832 262144 D = 14019) := ⟨by decide +kernel⟩
theorem cnt479 : Nat.count Nat.Prime 125566976 = 7140513 :=
  count_step 18 125304832 262144 13447 7126494 14019 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt478 g478.down
def g479 : PLift (segCount 18 125566976 262144 D = 14119) := ⟨by decide +kernel⟩
theorem cnt480 : Nat.count Nat.Prime 125829120 = 7154632 :=
  count_step 18 125566976 262144 13447 7140513 14119 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt479 g479.down
def g480 : PLift (segCount 18 125829120 262144 D = 14088) := ⟨by decide +kernel⟩
theorem cnt481 : Nat.count Nat.Prime 126091264 = 7168720 :=
  count_step 18 125829120 262144 13447 7154632 14088 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt480 g480.down
def g481 : PLift (segCount 18 126091264 262144 D = 14063) := ⟨by decide +kernel⟩
theorem cnt482 : Nat.count Nat.Prime 126353408 = 7182783 :=
  count_step 18 126091264 262144 13447 7168720 14063 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt481 g481.down
def g482 : PLift (segCount 18 126353408 262144 D = 14082) := ⟨by decide +kernel⟩
theorem cnt483 : Nat.count Nat.Prime 126615552 = 7196865 :=
  count_step 18 126353408 262144 13447 7182783 14082 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt482 g482.down
def g483 : PLift (segCount 18 126615552 262144 D = 14012) := ⟨by decide +kernel⟩
theorem cnt484 : Nat.count Nat.Prime 126877696 = 7210877 :=
  count_step 18 126615552 262144 13447 7196865 14012 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt483 g483.down
def g484 : PLift (segCount 18 126877696 262144 D = 14127) := ⟨by decide +kernel⟩
theorem cnt485 : Nat.count Nat.Prime 127139840 = 7225004 :=
  count_step 18 126877696 262144 13447 7210877 14127 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt484 g484.down
def g485 : PLift (segCount 18 127139840 262144 D = 13937) := ⟨by decide +kernel⟩
theorem cnt486 : Nat.count Nat.Prime 127401984 = 7238941 :=
  count_step 18 127139840 262144 13447 7225004 13937 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt485 g485.down
def g486 : PLift (segCount 18 127401984 262144 D = 14014) := ⟨by decide +kernel⟩
theorem cnt487 : Nat.count Nat.Prime 127664128 = 7252955 :=
  count_step 18 127401984 262144 13447 7238941 14014 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt486 g486.down
def g487 : PLift (segCount 18 127664128 262144 D = 14053) := ⟨by decide +kernel⟩
theorem cnt488 : Nat.count Nat.Prime 127926272 = 7267008 :=
  count_step 18 127664128 262144 13447 7252955 14053 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt487 g487.down
def g488 : PLift (segCount 18 127926272 262144 D = 14129) := ⟨by decide +kernel⟩
theorem cnt489 : Nat.count Nat.Prime 128188416 = 7281137 :=
  count_step 18 127926272 262144 13447 7267008 14129 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt488 g488.down
def g489 : PLift (segCount 18 128188416 262144 D = 13956) := ⟨by decide +kernel⟩
theorem cnt490 : Nat.count Nat.Prime 128450560 = 7295093 :=
  count_step 18 128188416 262144 13447 7281137 13956 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt489 g489.down
def g490 : PLift (segCount 18 128450560 262144 D = 14132) := ⟨by decide +kernel⟩
theorem cnt491 : Nat.count Nat.Prime 128712704 = 7309225 :=
  count_step 18 128450560 262144 13447 7295093 14132 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt490 g490.down
def g491 : PLift (segCount 18 128712704 262144 D = 14123) := ⟨by decide +kernel⟩
theorem cnt492 : Nat.count Nat.Prime 128974848 = 7323348 :=
  count_step 18 128712704 262144 13447 7309225 14123 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt491 g491.down
def g492 : PLift (segCount 18 128974848 262144 D = 14034) := ⟨by decide +kernel⟩
theorem cnt493 : Nat.count Nat.Prime 129236992 = 7337382 :=
  count_step 18 128974848 262144 13447 7323348 14034 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt492 g492.down
def g493 : PLift (segCount 18 129236992 262144 D = 14094) := ⟨by decide +kernel⟩
theorem cnt494 : Nat.count Nat.Prime 129499136 = 7351476 :=
  count_step 18 129236992 262144 13447 7337382 14094 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt493 g493.down
def g494 : PLift (segCount 18 129499136 262144 D = 14076) := ⟨by decide +kernel⟩
theorem cnt495 : Nat.count Nat.Prime 129761280 = 7365552 :=
  count_step 18 129499136 262144 13447 7351476 14076 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt494 g494.down
def g495 : PLift (segCount 18 129761280 262144 D = 13862) := ⟨by decide +kernel⟩
theorem cnt496 : Nat.count Nat.Prime 130023424 = 7379414 :=
  count_step 18 129761280 262144 13447 7365552 13862 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt495 g495.down
def g496 : PLift (segCount 18 130023424 262144 D = 13982) := ⟨by decide +kernel⟩
theorem cnt497 : Nat.count Nat.Prime 130285568 = 7393396 :=
  count_step 18 130023424 262144 13447 7379414 13982 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt496 g496.down
def g497 : PLift (segCount 18 130285568 262144 D = 13972) := ⟨by decide +kernel⟩
theorem cnt498 : Nat.count Nat.Prime 130547712 = 7407368 :=
  count_step 18 130285568 262144 13447 7393396 13972 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt497 g497.down
def g498 : PLift (segCount 18 130547712 262144 D = 14089) := ⟨by decide +kernel⟩
theorem cnt499 : Nat.count Nat.Prime 130809856 = 7421457 :=
  count_step 18 130547712 262144 13447 7407368 14089 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt498 g498.down
def g499 : PLift (segCount 18 130809856 262144 D = 14140) := ⟨by decide +kernel⟩
theorem cnt500 : Nat.count Nat.Prime 131072000 = 7435597 :=
  count_step 18 130809856 262144 13447 7421457 14140 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt499 g499.down
def g500 : PLift (segCount 18 131072000 262144 D = 13974) := ⟨by decide +kernel⟩
theorem cnt501 : Nat.count Nat.Prime 131334144 = 7449571 :=
  count_step 18 131072000 262144 13447 7435597 13974 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt500 g500.down
def g501 : PLift (segCount 18 131334144 262144 D = 14023) := ⟨by decide +kernel⟩
theorem cnt502 : Nat.count Nat.Prime 131596288 = 7463594 :=
  count_step 18 131334144 262144 13447 7449571 14023 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt501 g501.down
def g502 : PLift (segCount 18 131596288 262144 D = 14046) := ⟨by decide +kernel⟩
theorem cnt503 : Nat.count Nat.Prime 131858432 = 7477640 :=
  count_step 18 131596288 262144 13447 7463594 14046 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt502 g502.down
def g503 : PLift (segCount 18 131858432 262144 D = 13942) := ⟨by decide +kernel⟩
theorem cnt504 : Nat.count Nat.Prime 132120576 = 7491582 :=
  count_step 18 131858432 262144 13447 7477640 13942 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt503 g503.down
def g504 : PLift (segCount 18 132120576 262144 D = 14027) := ⟨by decide +kernel⟩
theorem cnt505 : Nat.count Nat.Prime 132382720 = 7505609 :=
  count_step 18 132120576 262144 13447 7491582 14027 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt504 g504.down
def g505 : PLift (segCount 18 132382720 262144 D = 13999) := ⟨by decide +kernel⟩
theorem cnt506 : Nat.count Nat.Prime 132644864 = 7519608 :=
  count_step 18 132382720 262144 13447 7505609 13999 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt505 g505.down
def g506 : PLift (segCount 18 132644864 262144 D = 14023) := ⟨by decide +kernel⟩
theorem cnt507 : Nat.count Nat.Prime 132907008 = 7533631 :=
  count_step 18 132644864 262144 13447 7519608 14023 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt506 g506.down
def g507 : PLift (segCount 18 132907008 262144 D = 14067) := ⟨by decide +kernel⟩
theorem cnt508 : Nat.count Nat.Prime 133169152 = 7547698 :=
  count_step 18 132907008 262144 13447 7533631 14067 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt507 g507.down
def g508 : PLift (segCount 18 133169152 262144 D = 13955) := ⟨by decide +kernel⟩
theorem cnt509 : Nat.count Nat.Prime 133431296 = 7561653 :=
  count_step 18 133169152 262144 13447 7547698 13955 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt508 g508.down
def g509 : PLift (segCount 18 133431296 262144 D = 13932) := ⟨by decide +kernel⟩
theorem cnt510 : Nat.count Nat.Prime 133693440 = 7575585 :=
  count_step 18 133431296 262144 13447 7561653 13932 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt509 g509.down
def g510 : PLift (segCount 18 133693440 262144 D = 13957) := ⟨by decide +kernel⟩
theorem cnt511 : Nat.count Nat.Prime 133955584 = 7589542 :=
  count_step 18 133693440 262144 13447 7575585 13957 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt510 g510.down
def g511 : PLift (segCount 18 133955584 262144 D = 14011) := ⟨by decide +kernel⟩
theorem cnt512 : Nat.count Nat.Prime 134217728 = 7603553 :=
  count_step 18 133955584 262144 13447 7589542 14011 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt511 g511.down
def g512 : PLift (segCount 18 134217728 262144 D = 14102) := ⟨by decide +kernel⟩
theorem cnt513 : Nat.count Nat.Prime 134479872 = 7617655 :=
  count_step 18 134217728 262144 13447 7603553 14102 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt512 g512.down
def g513 : PLift (segCount 18 134479872 262144 D = 13972) := ⟨by decide +kernel⟩
theorem cnt514 : Nat.count Nat.Prime 134742016 = 7631627 :=
  count_step 18 134479872 262144 13447 7617655 13972 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt513 g513.down
def g514 : PLift (segCount 18 134742016 262144 D = 14066) := ⟨by decide +kernel⟩
theorem cnt515 : Nat.count Nat.Prime 135004160 = 7645693 :=
  count_step 18 134742016 262144 13447 7631627 14066 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt514 g514.down
def g515 : PLift (segCount 18 135004160 262144 D = 14011) := ⟨by decide +kernel⟩
theorem cnt516 : Nat.count Nat.Prime 135266304 = 7659704 :=
  count_step 18 135004160 262144 13447 7645693 14011 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt515 g515.down
def g516 : PLift (segCount 18 135266304 262144 D = 13971) := ⟨by decide +kernel⟩
theorem cnt517 : Nat.count Nat.Prime 135528448 = 7673675 :=
  count_step 18 135266304 262144 13447 7659704 13971 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt516 g516.down
def g517 : PLift (segCount 18 135528448 262144 D = 13899) := ⟨by decide +kernel⟩
theorem cnt518 : Nat.count Nat.Prime 135790592 = 7687574 :=
  count_step 18 135528448 262144 13447 7673675 13899 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt517 g517.down
def g518 : PLift (segCount 18 135790592 262144 D = 13962) := ⟨by decide +kernel⟩
theorem cnt519 : Nat.count Nat.Prime 136052736 = 7701536 :=
  count_step 18 135790592 262144 13447 7687574 13962 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt518 g518.down
def g519 : PLift (segCount 18 136052736 262144 D = 13949) := ⟨by decide +kernel⟩
theorem cnt520 : Nat.count Nat.Prime 136314880 = 7715485 :=
  count_step 18 136052736 262144 13447 7701536 13949 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt519 g519.down
def g520 : PLift (segCount 18 136314880 262144 D = 14154) := ⟨by decide +kernel⟩
theorem cnt521 : Nat.count Nat.Prime 136577024 = 7729639 :=
  count_step 18 136314880 262144 13447 7715485 14154 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt520 g520.down
def g521 : PLift (segCount 18 136577024 262144 D = 14004) := ⟨by decide +kernel⟩
theorem cnt522 : Nat.count Nat.Prime 136839168 = 7743643 :=
  count_step 18 136577024 262144 13447 7729639 14004 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt521 g521.down
def g522 : PLift (segCount 18 136839168 262144 D = 13970) := ⟨by decide +kernel⟩
theorem cnt523 : Nat.count Nat.Prime 137101312 = 7757613 :=
  count_step 18 136839168 262144 13447 7743643 13970 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt522 g522.down
def g523 : PLift (segCount 18 137101312 262144 D = 13954) := ⟨by decide +kernel⟩
theorem cnt524 : Nat.count Nat.Prime 137363456 = 7771567 :=
  count_step 18 137101312 262144 13447 7757613 13954 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt523 g523.down
def g524 : PLift (segCount 18 137363456 262144 D = 14128) := ⟨by decide +kernel⟩
theorem cnt525 : Nat.count Nat.Prime 137625600 = 7785695 :=
  count_step 18 137363456 262144 13447 7771567 14128 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt524 g524.down
def g525 : PLift (segCount 18 137625600 262144 D = 13847) := ⟨by decide +kernel⟩
theorem cnt526 : Nat.count Nat.Prime 137887744 = 7799542 :=
  count_step 18 137625600 262144 13447 7785695 13847 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt525 g525.down
def g526 : PLift (segCount 18 137887744 262144 D = 13929) := ⟨by decide +kernel⟩
theorem cnt527 : Nat.count Nat.Prime 138149888 = 7813471 :=
  count_step 18 137887744 262144 13447 7799542 13929 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt526 g526.down
def g527 : PLift (segCount 18 138149888 262144 D = 13945) := ⟨by decide +kernel⟩
theorem cnt528 : Nat.count Nat.Prime 138412032 = 7827416 :=
  count_step 18 138149888 262144 13447 7813471 13945 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt527 g527.down
def g528 : PLift (segCount 18 138412032 262144 D = 13941) := ⟨by decide +kernel⟩
theorem cnt529 : Nat.count Nat.Prime 138674176 = 7841357 :=
  count_step 18 138412032 262144 13447 7827416 13941 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt528 g528.down
def g529 : PLift (segCount 18 138674176 262144 D = 14029) := ⟨by decide +kernel⟩
theorem cnt530 : Nat.count Nat.Prime 138936320 = 7855386 :=
  count_step 18 138674176 262144 13447 7841357 14029 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt529 g529.down
def g530 : PLift (segCount 18 138936320 262144 D = 13947) := ⟨by decide +kernel⟩
theorem cnt531 : Nat.count Nat.Prime 139198464 = 7869333 :=
  count_step 18 138936320 262144 13447 7855386 13947 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt530 g530.down
def g531 : PLift (segCount 18 139198464 262144 D = 14040) := ⟨by decide +kernel⟩
theorem cnt532 : Nat.count Nat.Prime 139460608 = 7883373 :=
  count_step 18 139198464 262144 13447 7869333 14040 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt531 g531.down
def g532 : PLift (segCount 18 139460608 262144 D = 13995) := ⟨by decide +kernel⟩
theorem cnt533 : Nat.count Nat.Prime 139722752 = 7897368 :=
  count_step 18 139460608 262144 13447 7883373 13995 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt532 g532.down
def g533 : PLift (segCount 18 139722752 262144 D = 14035) := ⟨by decide +kernel⟩
theorem cnt534 : Nat.count Nat.Prime 139984896 = 7911403 :=
  count_step 18 139722752 262144 13447 7897368 14035 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt533 g533.down
def g534 : PLift (segCount 18 139984896 262144 D = 13922) := ⟨by decide +kernel⟩
theorem cnt535 : Nat.count Nat.Prime 140247040 = 7925325 :=
  count_step 18 139984896 262144 13447 7911403 13922 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt534 g534.down
def g535 : PLift (segCount 18 140247040 262144 D = 13938) := ⟨by decide +kernel⟩
theorem cnt536 : Nat.count Nat.Prime 140509184 = 7939263 :=
  count_step 18 140247040 262144 13447 7925325 13938 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt535 g535.down
def g536 : PLift (segCount 18 140509184 262144 D = 13969) := ⟨by decide +kernel⟩
theorem cnt537 : Nat.count Nat.Prime 140771328 = 7953232 :=
  count_step 18 140509184 262144 13447 7939263 13969 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt536 g536.down
def g537 : PLift (segCount 18 140771328 262144 D = 13852) := ⟨by decide +kernel⟩
theorem cnt538 : Nat.count Nat.Prime 141033472 = 7967084 :=
  count_step 18 140771328 262144 13447 7953232 13852 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt537 g537.down
def g538 : PLift (segCount 18 141033472 262144 D = 13955) := ⟨by decide +kernel⟩
theorem cnt539 : Nat.count Nat.Prime 141295616 = 7981039 :=
  count_step 18 141033472 262144 13447 7967084 13955 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt538 g538.down
def g539 : PLift (segCount 18 141295616 262144 D = 13985) := ⟨by decide +kernel⟩
theorem cnt540 : Nat.count Nat.Prime 141557760 = 7995024 :=
  count_step 18 141295616 262144 13447 7981039 13985 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt539 g539.down
def g540 : PLift (segCount 18 141557760 262144 D = 13957) := ⟨by decide +kernel⟩
theorem cnt541 : Nat.count Nat.Prime 141819904 = 8008981 :=
  count_step 18 141557760 262144 13447 7995024 13957 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt540 g540.down
def g541 : PLift (segCount 18 141819904 262144 D = 14069) := ⟨by decide +kernel⟩
theorem cnt542 : Nat.count Nat.Prime 142082048 = 8023050 :=
  count_step 18 141819904 262144 13447 8008981 14069 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt541 g541.down
def g542 : PLift (segCount 18 142082048 262144 D = 13999) := ⟨by decide +kernel⟩
theorem cnt543 : Nat.count Nat.Prime 142344192 = 8037049 :=
  count_step 18 142082048 262144 13447 8023050 13999 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt542 g542.down
def g543 : PLift (segCount 18 142344192 262144 D = 13984) := ⟨by decide +kernel⟩
theorem cnt544 : Nat.count Nat.Prime 142606336 = 8051033 :=
  count_step 18 142344192 262144 13447 8037049 13984 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt543 g543.down
def g544 : PLift (segCount 18 142606336 262144 D = 14004) := ⟨by decide +kernel⟩
theorem cnt545 : Nat.count Nat.Prime 142868480 = 8065037 :=
  count_step 18 142606336 262144 13447 8051033 14004 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt544 g544.down
def g545 : PLift (segCount 18 142868480 262144 D = 14006) := ⟨by decide +kernel⟩
theorem cnt546 : Nat.count Nat.Prime 143130624 = 8079043 :=
  count_step 18 142868480 262144 13447 8065037 14006 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt545 g545.down
def g546 : PLift (segCount 18 143130624 262144 D = 13992) := ⟨by decide +kernel⟩
theorem cnt547 : Nat.count Nat.Prime 143392768 = 8093035 :=
  count_step 18 143130624 262144 13447 8079043 13992 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt546 g546.down
def g547 : PLift (segCount 18 143392768 262144 D = 13978) := ⟨by decide +kernel⟩
theorem cnt548 : Nat.count Nat.Prime 143654912 = 8107013 :=
  count_step 18 143392768 262144 13447 8093035 13978 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt547 g547.down
def g548 : PLift (segCount 18 143654912 262144 D = 13972) := ⟨by decide +kernel⟩
theorem cnt549 : Nat.count Nat.Prime 143917056 = 8120985 :=
  count_step 18 143654912 262144 13447 8107013 13972 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt548 g548.down
def g549 : PLift (segCount 18 143917056 262144 D = 13981) := ⟨by decide +kernel⟩
theorem cnt550 : Nat.count Nat.Prime 144179200 = 8134966 :=
  count_step 18 143917056 262144 13447 8120985 13981 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt549 g549.down
def g550 : PLift (segCount 18 144179200 262144 D = 14056) := ⟨by decide +kernel⟩
theorem cnt551 : Nat.count Nat.Prime 144441344 = 8149022 :=
  count_step 18 144179200 262144 13447 8134966 14056 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt550 g550.down
def g551 : PLift (segCount 18 144441344 262144 D = 13912) := ⟨by decide +kernel⟩
theorem cnt552 : Nat.count Nat.Prime 144703488 = 8162934 :=
  count_step 18 144441344 262144 13447 8149022 13912 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt551 g551.down
def g552 : PLift (segCount 18 144703488 262144 D = 13861) := ⟨by decide +kernel⟩
theorem cnt553 : Nat.count Nat.Prime 144965632 = 8176795 :=
  count_step 18 144703488 262144 13447 8162934 13861 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt552 g552.down
def g553 : PLift (segCount 18 144965632 262144 D = 13831) := ⟨by decide +kernel⟩
theorem cnt554 : Nat.count Nat.Prime 145227776 = 8190626 :=
  count_step 18 144965632 262144 13447 8176795 13831 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt553 g553.down
def g554 : PLift (segCount 18 145227776 262144 D = 13964) := ⟨by decide +kernel⟩
theorem cnt555 : Nat.count Nat.Prime 145489920 = 8204590 :=
  count_step 18 145227776 262144 13447 8190626 13964 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt554 g554.down
def g555 : PLift (segCount 18 145489920 262144 D = 14009) := ⟨by decide +kernel⟩
theorem cnt556 : Nat.count Nat.Prime 145752064 = 8218599 :=
  count_step 18 145489920 262144 13447 8204590 14009 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt555 g555.down
def g556 : PLift (segCount 18 145752064 262144 D = 13971) := ⟨by decide +kernel⟩
theorem cnt557 : Nat.count Nat.Prime 146014208 = 8232570 :=
  count_step 18 145752064 262144 13447 8218599 13971 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt556 g556.down
def g557 : PLift (segCount 18 146014208 262144 D = 13992) := ⟨by decide +kernel⟩
theorem cnt558 : Nat.count Nat.Prime 146276352 = 8246562 :=
  count_step 18 146014208 262144 13447 8232570 13992 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt557 g557.down
def g558 : PLift (segCount 18 146276352 262144 D = 13876) := ⟨by decide +kernel⟩
theorem cnt559 : Nat.count Nat.Prime 146538496 = 8260438 :=
  count_step 18 146276352 262144 13447 8246562 13876 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt558 g558.down
def g559 : PLift (segCount 18 146538496 262144 D = 13990) := ⟨by decide +kernel⟩
theorem cnt560 : Nat.count Nat.Prime 146800640 = 8274428 :=
  count_step 18 146538496 262144 13447 8260438 13990 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt559 g559.down
def g560 : PLift (segCount 18 146800640 262144 D = 13990) := ⟨by decide +kernel⟩
theorem cnt561 : Nat.count Nat.Prime 147062784 = 8288418 :=
  count_step 18 146800640 262144 13447 8274428 13990 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt560 g560.down
def g561 : PLift (segCount 18 147062784 262144 D = 13912) := ⟨by decide +kernel⟩
theorem cnt562 : Nat.count Nat.Prime 147324928 = 8302330 :=
  count_step 18 147062784 262144 13447 8288418 13912 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt561 g561.down
def g562 : PLift (segCount 18 147324928 262144 D = 13981) := ⟨by decide +kernel⟩
theorem cnt563 : Nat.count Nat.Prime 147587072 = 8316311 :=
  count_step 18 147324928 262144 13447 8302330 13981 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt562 g562.down
def g563 : PLift (segCount 18 147587072 262144 D = 13860) := ⟨by decide +kernel⟩
theorem cnt564 : Nat.count Nat.Prime 147849216 = 8330171 :=
  count_step 18 147587072 262144 13447 8316311 13860 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt563 g563.down
def g564 : PLift (segCount 18 147849216 262144 D = 13985) := ⟨by decide +kernel⟩
theorem cnt565 : Nat.count Nat.Prime 148111360 = 8344156 :=
  count_step 18 147849216 262144 13447 8330171 13985 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt564 g564.down
def g565 : PLift (segCount 18 148111360 262144 D = 13884) := ⟨by decide +kernel⟩
theorem cnt566 : Nat.count Nat.Prime 148373504 = 8358040 :=
  count_step 18 148111360 262144 13447 8344156 13884 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt565 g565.down
def g566 : PLift (segCount 18 148373504 262144 D = 13970) := ⟨by decide +kernel⟩
theorem cnt567 : Nat.count Nat.Prime 148635648 = 8372010 :=
  count_step 18 148373504 262144 13447 8358040 13970 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt566 g566.down
def g567 : PLift (segCount 18 148635648 262144 D = 13926) := ⟨by decide +kernel⟩
theorem cnt568 : Nat.count Nat.Prime 148897792 = 8385936 :=
  count_step 18 148635648 262144 13447 8372010 13926 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt567 g567.down
def g568 : PLift (segCount 18 148897792 262144 D = 13874) := ⟨by decide +kernel⟩
theorem cnt569 : Nat.count Nat.Prime 149159936 = 8399810 :=
  count_step 18 148897792 262144 13447 8385936 13874 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt568 g568.down
def g569 : PLift (segCount 18 149159936 262144 D = 13913) := ⟨by decide +kernel⟩
theorem cnt570 : Nat.count Nat.Prime 149422080 = 8413723 :=
  count_step 18 149159936 262144 13447 8399810 13913 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt569 g569.down
def g570 : PLift (segCount 18 149422080 262144 D = 13902) := ⟨by decide +kernel⟩
theorem cnt571 : Nat.count Nat.Prime 149684224 = 8427625 :=
  count_step 18 149422080 262144 13447 8413723 13902 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt570 g570.down
def g571 : PLift (segCount 18 149684224 262144 D = 13955) := ⟨by decide +kernel⟩
theorem cnt572 : Nat.count Nat.Prime 149946368 = 8441580 :=
  count_step 18 149684224 262144 13447 8427625 13955 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt571 g571.down
def g572 : PLift (segCount 18 149946368 262144 D = 13935) := ⟨by decide +kernel⟩
theorem cnt573 : Nat.count Nat.Prime 150208512 = 8455515 :=
  count_step 18 149946368 262144 13447 8441580 13935 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt572 g572.down
def g573 : PLift (segCount 18 150208512 262144 D = 13852) := ⟨by decide +kernel⟩
theorem cnt574 : Nat.count Nat.Prime 150470656 = 8469367 :=
  count_step 18 150208512 262144 13447 8455515 13852 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt573 g573.down
def g574 : PLift (segCount 18 150470656 262144 D = 13862) := ⟨by decide +kernel⟩
theorem cnt575 : Nat.count Nat.Prime 150732800 = 8483229 :=
  count_step 18 150470656 262144 13447 8469367 13862 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt574 g574.down
def g575 : PLift (segCount 18 150732800 262144 D = 13892) := ⟨by decide +kernel⟩
theorem cnt576 : Nat.count Nat.Prime 150994944 = 8497121 :=
  count_step 18 150732800 262144 13447 8483229 13892 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt575 g575.down
def g576 : PLift (segCount 18 150994944 262144 D = 13975) := ⟨by decide +kernel⟩
theorem cnt577 : Nat.count Nat.Prime 151257088 = 8511096 :=
  count_step 18 150994944 262144 13447 8497121 13975 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt576 g576.down
def g577 : PLift (segCount 18 151257088 262144 D = 13857) := ⟨by decide +kernel⟩
theorem cnt578 : Nat.count Nat.Prime 151519232 = 8524953 :=
  count_step 18 151257088 262144 13447 8511096 13857 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt577 g577.down
def g578 : PLift (segCount 18 151519232 262144 D = 13870) := ⟨by decide +kernel⟩
theorem cnt579 : Nat.count Nat.Prime 151781376 = 8538823 :=
  count_step 18 151519232 262144 13447 8524953 13870 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt578 g578.down
def g579 : PLift (segCount 18 151781376 262144 D = 13912) := ⟨by decide +kernel⟩
theorem cnt580 : Nat.count Nat.Prime 152043520 = 8552735 :=
  count_step 18 151781376 262144 13447 8538823 13912 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt579 g579.down
def g580 : PLift (segCount 18 152043520 262144 D = 13823) := ⟨by decide +kernel⟩
theorem cnt581 : Nat.count Nat.Prime 152305664 = 8566558 :=
  count_step 18 152043520 262144 13447 8552735 13823 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt580 g580.down
def g581 : PLift (segCount 18 152305664 262144 D = 13850) := ⟨by decide +kernel⟩
theorem cnt582 : Nat.count Nat.Prime 152567808 = 8580408 :=
  count_step 18 152305664 262144 13447 8566558 13850 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt581 g581.down
def g582 : PLift (segCount 18 152567808 262144 D = 14063) := ⟨by decide +kernel⟩
theorem cnt583 : Nat.count Nat.Prime 152829952 = 8594471 :=
  count_step 18 152567808 262144 13447 8580408 14063 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt582 g582.down
def g583 : PLift (segCount 18 152829952 262144 D = 13906) := ⟨by decide +kernel⟩
theorem cnt584 : Nat.count Nat.Prime 153092096 = 8608377 :=
  count_step 18 152829952 262144 13447 8594471 13906 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt583 g583.down
def g584 : PLift (segCount 18 153092096 262144 D = 13858) := ⟨by decide +kernel⟩
theorem cnt585 : Nat.count Nat.Prime 153354240 = 8622235 :=
  count_step 18 153092096 262144 13447 8608377 13858 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt584 g584.down
def g585 : PLift (segCount 18 153354240 262144 D = 13926) := ⟨by decide +kernel⟩
theorem cnt586 : Nat.count Nat.Prime 153616384 = 8636161 :=
  count_step 18 153354240 262144 13447 8622235 13926 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt585 g585.down
def g586 : PLift (segCount 18 153616384 262144 D = 13981) := ⟨by decide +kernel⟩
theorem cnt587 : Nat.count Nat.Prime 153878528 = 8650142 :=
  count_step 18 153616384 262144 13447 8636161 13981 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt586 g586.down
def g587 : PLift (segCount 18 153878528 262144 D = 13839) := ⟨by decide +kernel⟩
theorem cnt588 : Nat.count Nat.Prime 154140672 = 8663981 :=
  count_step 18 153878528 262144 13447 8650142 13839 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt587 g587.down
def g588 : PLift (segCount 18 154140672 262144 D = 13916) := ⟨by decide +kernel⟩
theorem cnt589 : Nat.count Nat.Prime 154402816 = 8677897 :=
  count_step 18 154140672 262144 13447 8663981 13916 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt588 g588.down
def g589 : PLift (segCount 18 154402816 262144 D = 13961) := ⟨by decide +kernel⟩
theorem cnt590 : Nat.count Nat.Prime 154664960 = 8691858 :=
  count_step 18 154402816 262144 13447 8677897 13961 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt589 g589.down
def g590 : PLift (segCount 18 154664960 262144 D = 13843) := ⟨by decide +kernel⟩
theorem cnt591 : Nat.count Nat.Prime 154927104 = 8705701 :=
  count_step 18 154664960 262144 13447 8691858 13843 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt590 g590.down
def g591 : PLift (segCount 18 154927104 262144 D = 13923) := ⟨by decide +kernel⟩
theorem cnt592 : Nat.count Nat.Prime 155189248 = 8719624 :=
  count_step 18 154927104 262144 13447 8705701 13923 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt591 g591.down
def g592 : PLift (segCount 18 155189248 262144 D = 13829) := ⟨by decide +kernel⟩
theorem cnt593 : Nat.count Nat.Prime 155451392 = 8733453 :=
  count_step 18 155189248 262144 13447 8719624 13829 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt592 g592.down
def g593 : PLift (segCount 18 155451392 262144 D = 13993) := ⟨by decide +kernel⟩
theorem cnt594 : Nat.count Nat.Prime 155713536 = 8747446 :=
  count_step 18 155451392 262144 13447 8733453 13993 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt593 g593.down
def g594 : PLift (segCount 18 155713536 262144 D = 13901) := ⟨by decide +kernel⟩
theorem cnt595 : Nat.count Nat.Prime 155975680 = 8761347 :=
  count_step 18 155713536 262144 13447 8747446 13901 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt594 g594.down
def g595 : PLift (segCount 18 155975680 262144 D = 13904) := ⟨by decide +kernel⟩
theorem cnt596 : Nat.count Nat.Prime 156237824 = 8775251 :=
  count_step 18 155975680 262144 13447 8761347 13904 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt595 g595.down
def g596 : PLift (segCount 18 156237824 262144 D = 13948) := ⟨by decide +kernel⟩
theorem cnt597 : Nat.count Nat.Prime 156499968 = 8789199 :=
  count_step 18 156237824 262144 13447 8775251 13948 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt596 g596.down
def g597 : PLift (segCount 18 156499968 262144 D = 13870) := ⟨by decide +kernel⟩
theorem cnt598 : Nat.count Nat.Prime 156762112 = 8803069 :=
  count_step 18 156499968 262144 13447 8789199 13870 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt597 g597.down
def g598 : PLift (segCount 18 156762112 262144 D = 13878) := ⟨by decide +kernel⟩
theorem cnt599 : Nat.count Nat.Prime 157024256 = 8816947 :=
  count_step 18 156762112 262144 13447 8803069 13878 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt598 g598.down
def g599 : PLift (segCount 18 157024256 262144 D = 13902) := ⟨by decide +kernel⟩
theorem cnt600 : Nat.count Nat.Prime 157286400 = 8830849 :=
  count_step 18 157024256 262144 13447 8816947 13902 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt599 g599.down
def g600 : PLift (segCount 18 157286400 262144 D = 13909) := ⟨by decide +kernel⟩
theorem cnt601 : Nat.count Nat.Prime 157548544 = 8844758 :=
  count_step 18 157286400 262144 13447 8830849 13909 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt600 g600.down
def g601 : PLift (segCount 18 157548544 262144 D = 13834) := ⟨by decide +kernel⟩
theorem cnt602 : Nat.count Nat.Prime 157810688 = 8858592 :=
  count_step 18 157548544 262144 13447 8844758 13834 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt601 g601.down
def g602 : PLift (segCount 18 157810688 262144 D = 13934) := ⟨by decide +kernel⟩
theorem cnt603 : Nat.count Nat.Prime 158072832 = 8872526 :=
  count_step 18 157810688 262144 13447 8858592 13934 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt602 g602.down
def g603 : PLift (segCount 18 158072832 262144 D = 13832) := ⟨by decide +kernel⟩
theorem cnt604 : Nat.count Nat.Prime 158334976 = 8886358 :=
  count_step 18 158072832 262144 13447 8872526 13832 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt603 g603.down
def g604 : PLift (segCount 18 158334976 262144 D = 13785) := ⟨by decide +kernel⟩
theorem cnt605 : Nat.count Nat.Prime 158597120 = 8900143 :=
  count_step 18 158334976 262144 13447 8886358 13785 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt604 g604.down
def g605 : PLift (segCount 18 158597120 262144 D = 13823) := ⟨by decide +kernel⟩
theorem cnt606 : Nat.count Nat.Prime 158859264 = 8913966 :=
  count_step 18 158597120 262144 13447 8900143 13823 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt605 g605.down
def g606 : PLift (segCount 18 158859264 262144 D = 13984) := ⟨by decide +kernel⟩
theorem cnt607 : Nat.count Nat.Prime 159121408 = 8927950 :=
  count_step 18 158859264 262144 13447 8913966 13984 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt606 g606.down
def g607 : PLift (segCount 18 159121408 262144 D = 13850) := ⟨by decide +kernel⟩
theorem cnt608 : Nat.count Nat.Prime 159383552 = 8941800 :=
  count_step 18 159121408 262144 13447 8927950 13850 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt607 g607.down
def g608 : PLift (segCount 18 159383552 262144 D = 13805) := ⟨by decide +kernel⟩
theorem cnt609 : Nat.count Nat.Prime 159645696 = 8955605 :=
  count_step 18 159383552 262144 13447 8941800 13805 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt608 g608.down
def g609 : PLift (segCount 18 159645696 262144 D = 13965) := ⟨by decide +kernel⟩
theorem cnt610 : Nat.count Nat.Prime 159907840 = 8969570 :=
  count_step 18 159645696 262144 13447 8955605 13965 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt609 g609.down
def g610 : PLift (segCount 18 159907840 262144 D = 13940) := ⟨by decide +kernel⟩
theorem cnt611 : Nat.count Nat.Prime 160169984 = 8983510 :=
  count_step 18 159907840 262144 13447 8969570 13940 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt610 g610.down
def g611 : PLift (segCount 18 160169984 262144 D = 13811) := ⟨by decide +kernel⟩
theorem cnt612 : Nat.count Nat.Prime 160432128 = 8997321 :=
  count_step 18 160169984 262144 13447 8983510 13811 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt611 g611.down
def g612 : PLift (segCount 18 160432128 262144 D = 13952) := ⟨by decide +kernel⟩
theorem cnt613 : Nat.count Nat.Prime 160694272 = 9011273 :=
  count_step 18 160432128 262144 13447 8997321 13952 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt612 g612.down
def g613 : PLift (segCount 18 160694272 262144 D = 13959) := ⟨by decide +kernel⟩
theorem cnt614 : Nat.count Nat.Prime 160956416 = 9025232 :=
  count_step 18 160694272 262144 13447 9011273 13959 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt613 g613.down
def g614 : PLift (segCount 18 160956416 262144 D = 13854) := ⟨by decide +kernel⟩
theorem cnt615 : Nat.count Nat.Prime 161218560 = 9039086 :=
  count_step 18 160956416 262144 13447 9025232 13854 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt614 g614.down
def g615 : PLift (segCount 18 161218560 262144 D = 13714) := ⟨by decide +kernel⟩
theorem cnt616 : Nat.count Nat.Prime 161480704 = 9052800 :=
  count_step 18 161218560 262144 13447 9039086 13714 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt615 g615.down
def g616 : PLift (segCount 18 161480704 262144 D = 13865) := ⟨by decide +kernel⟩
theorem cnt617 : Nat.count Nat.Prime 161742848 = 9066665 :=
  count_step 18 161480704 262144 13447 9052800 13865 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt616 g616.down
def g617 : PLift (segCount 18 161742848 262144 D = 13829) := ⟨by decide +kernel⟩
theorem cnt618 : Nat.count Nat.Prime 162004992 = 9080494 :=
  count_step 18 161742848 262144 13447 9066665 13829 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt617 g617.down
def g618 : PLift (segCount 18 162004992 262144 D = 13856) := ⟨by decide +kernel⟩
theorem cnt619 : Nat.count Nat.Prime 162267136 = 9094350 :=
  count_step 18 162004992 262144 13447 9080494 13856 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt618 g618.down
def g619 : PLift (segCount 18 162267136 262144 D = 13871) := ⟨by decide +kernel⟩
theorem cnt620 : Nat.count Nat.Prime 162529280 = 9108221 :=
  count_step 18 162267136 262144 13447 9094350 13871 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt619 g619.down
def g620 : PLift (segCount 18 162529280 262144 D = 13854) := ⟨by decide +kernel⟩
theorem cnt621 : Nat.count Nat.Prime 162791424 = 9122075 :=
  count_step 18 162529280 262144 13447 9108221 13854 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt620 g620.down
def g621 : PLift (segCount 18 162791424 262144 D = 13898) := ⟨by decide +kernel⟩
theorem cnt622 : Nat.count Nat.Prime 163053568 = 9135973 :=
  count_step 18 162791424 262144 13447 9122075 13898 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt621 g621.down
def g622 : PLift (segCount 18 163053568 262144 D = 13896) := ⟨by decide +kernel⟩
theorem cnt623 : Nat.count Nat.Prime 163315712 = 9149869 :=
  count_step 18 163053568 262144 13447 9135973 13896 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt622 g622.down
def g623 : PLift (segCount 18 163315712 262144 D = 13962) := ⟨by decide +kernel⟩
theorem cnt624 : Nat.count Nat.Prime 163577856 = 9163831 :=
  count_step 18 163315712 262144 13447 9149869 13962 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt623 g623.down
def g624 : PLift (segCount 18 163577856 262144 D = 13857) := ⟨by decide +kernel⟩
theorem cnt625 : Nat.count Nat.Prime 163840000 = 9177688 :=
  count_step 18 163577856 262144 13447 9163831 13857 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt624 g624.down
def g625 : PLift (segCount 18 163840000 262144 D = 13862) := ⟨by decide +kernel⟩
theorem cnt626 : Nat.count Nat.Prime 164102144 = 9191550 :=
  count_step 18 163840000 262144 13447 9177688 13862 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt625 g625.down
def g626 : PLift (segCount 18 164102144 262144 D = 13821) := ⟨by decide +kernel⟩
theorem cnt627 : Nat.count Nat.Prime 164364288 = 9205371 :=
  count_step 18 164102144 262144 13447 9191550 13821 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt626 g626.down
def g627 : PLift (segCount 18 164364288 262144 D = 13900) := ⟨by decide +kernel⟩
theorem cnt628 : Nat.count Nat.Prime 164626432 = 9219271 :=
  count_step 18 164364288 262144 13447 9205371 13900 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt627 g627.down
def g628 : PLift (segCount 18 164626432 262144 D = 13796) := ⟨by decide +kernel⟩
theorem cnt629 : Nat.count Nat.Prime 164888576 = 9233067 :=
  count_step 18 164626432 262144 13447 9219271 13796 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt628 g628.down
def g629 : PLift (segCount 18 164888576 262144 D = 13841) := ⟨by decide +kernel⟩
theorem cnt630 : Nat.count Nat.Prime 165150720 = 9246908 :=
  count_step 18 164888576 262144 13447 9233067 13841 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt629 g629.down
def g630 : PLift (segCount 18 165150720 262144 D = 13755) := ⟨by decide +kernel⟩
theorem cnt631 : Nat.count Nat.Prime 165412864 = 9260663 :=
  count_step 18 165150720 262144 13447 9246908 13755 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt630 g630.down
def g631 : PLift (segCount 18 165412864 262144 D = 13793) := ⟨by decide +kernel⟩
theorem cnt632 : Nat.count Nat.Prime 165675008 = 9274456 :=
  count_step 18 165412864 262144 13447 9260663 13793 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt631 g631.down
def g632 : PLift (segCount 18 165675008 262144 D = 13855) := ⟨by decide +kernel⟩
theorem cnt633 : Nat.count Nat.Prime 165937152 = 9288311 :=
  count_step 18 165675008 262144 13447 9274456 13855 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt632 g632.down
def g633 : PLift (segCount 18 165937152 262144 D = 13836) := ⟨by decide +kernel⟩
theorem cnt634 : Nat.count Nat.Prime 166199296 = 9302147 :=
  count_step 18 165937152 262144 13447 9288311 13836 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt633 g633.down
def g634 : PLift (segCount 18 166199296 262144 D = 13937) := ⟨by decide +kernel⟩
theorem cnt635 : Nat.count Nat.Prime 166461440 = 9316084 :=
  count_step 18 166199296 262144 13447 9302147 13937 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt634 g634.down
def g635 : PLift (segCount 18 166461440 262144 D = 13885) := ⟨by decide +kernel⟩
theorem cnt636 : Nat.count Nat.Prime 166723584 = 9329969 :=
  count_step 18 166461440 262144 13447 9316084 13885 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt635 g635.down
def g636 : PLift (segCount 18 166723584 262144 D = 13802) := ⟨by decide +kernel⟩
theorem cnt637 : Nat.count Nat.Prime 166985728 = 9343771 :=
  count_step 18 166723584 262144 13447 9329969 13802 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt636 g636.down
def g637 : PLift (segCount 18 166985728 262144 D = 13916) := ⟨by decide +kernel⟩
theorem cnt638 : Nat.count Nat.Prime 167247872 = 9357687 :=
  count_step 18 166985728 262144 13447 9343771 13916 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt637 g637.down
def g638 : PLift (segCount 18 167247872 262144 D = 13870) := ⟨by decide +kernel⟩
theorem cnt639 : Nat.count Nat.Prime 167510016 = 9371557 :=
  count_step 18 167247872 262144 13447 9357687 13870 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt638 g638.down
def g639 : PLift (segCount 18 167510016 262144 D = 13843) := ⟨by decide +kernel⟩
theorem cnt640 : Nat.count Nat.Prime 167772160 = 9385400 :=
  count_step 18 167510016 262144 13447 9371557 13843 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt639 g639.down
def g640 : PLift (segCount 18 167772160 262144 D = 13847) := ⟨by decide +kernel⟩
theorem cnt641 : Nat.count Nat.Prime 168034304 = 9399247 :=
  count_step 18 167772160 262144 13447 9385400 13847 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt640 g640.down
def g641 : PLift (segCount 18 168034304 262144 D = 13818) := ⟨by decide +kernel⟩
theorem cnt642 : Nat.count Nat.Prime 168296448 = 9413065 :=
  count_step 18 168034304 262144 13447 9399247 13818 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt641 g641.down
def g642 : PLift (segCount 18 168296448 262144 D = 13800) := ⟨by decide +kernel⟩
theorem cnt643 : Nat.count Nat.Prime 168558592 = 9426865 :=
  count_step 18 168296448 262144 13447 9413065 13800 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt642 g642.down
def g643 : PLift (segCount 18 168558592 262144 D = 13866) := ⟨by decide +kernel⟩
theorem cnt644 : Nat.count Nat.Prime 168820736 = 9440731 :=
  count_step 18 168558592 262144 13447 9426865 13866 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt643 g643.down
def g644 : PLift (segCount 18 168820736 262144 D = 13885) := ⟨by decide +kernel⟩
theorem cnt645 : Nat.count Nat.Prime 169082880 = 9454616 :=
  count_step 18 168820736 262144 13447 9440731 13885 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt644 g644.down
def g645 : PLift (segCount 18 169082880 262144 D = 13836) := ⟨by decide +kernel⟩
theorem cnt646 : Nat.count Nat.Prime 169345024 = 9468452 :=
  count_step 18 169082880 262144 13447 9454616 13836 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt645 g645.down
def g646 : PLift (segCount 18 169345024 262144 D = 13978) := ⟨by decide +kernel⟩
theorem cnt647 : Nat.count Nat.Prime 169607168 = 9482430 :=
  count_step 18 169345024 262144 13447 9468452 13978 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt646 g646.down
def g647 : PLift (segCount 18 169607168 262144 D = 13791) := ⟨by decide +kernel⟩
theorem cnt648 : Nat.count Nat.Prime 169869312 = 9496221 :=
  count_step 18 169607168 262144 13447 9482430 13791 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt647 g647.down
def g648 : PLift (segCount 18 169869312 262144 D = 13847) := ⟨by decide +kernel⟩
theorem cnt649 : Nat.count Nat.Prime 170131456 = 9510068 :=
  count_step 18 169869312 262144 13447 9496221 13847 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt648 g648.down
def g649 : PLift (segCount 18 170131456 262144 D = 13864) := ⟨by decide +kernel⟩
theorem cnt650 : Nat.count Nat.Prime 170393600 = 9523932 :=
  count_step 18 170131456 262144 13447 9510068 13864 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt649 g649.down
def g650 : PLift (segCount 18 170393600 262144 D = 13786) := ⟨by decide +kernel⟩
theorem cnt651 : Nat.count Nat.Prime 170655744 = 9537718 :=
  count_step 18 170393600 262144 13447 9523932 13786 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt650 g650.down
def g651 : PLift (segCount 18 170655744 262144 D = 13774) := ⟨by decide +kernel⟩
theorem cnt652 : Nat.count Nat.Prime 170917888 = 9551492 :=
  count_step 18 170655744 262144 13447 9537718 13774 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt651 g651.down
def g652 : PLift (segCount 18 170917888 262144 D = 13956) := ⟨by decide +kernel⟩
theorem cnt653 : Nat.count Nat.Prime 171180032 = 9565448 :=
  count_step 18 170917888 262144 13447 9551492 13956 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt652 g652.down
def g653 : PLift (segCount 18 171180032 262144 D = 13865) := ⟨by decide +kernel⟩
theorem cnt654 : Nat.count Nat.Prime 171442176 = 9579313 :=
  count_step 18 171180032 262144 13447 9565448 13865 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt653 g653.down
def g654 : PLift (segCount 18 171442176 262144 D = 13760) := ⟨by decide +kernel⟩
theorem cnt655 : Nat.count Nat.Prime 171704320 = 9593073 :=
  count_step 18 171442176 262144 13447 9579313 13760 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt654 g654.down
def g655 : PLift (segCount 18 171704320 262144 D = 13870) := ⟨by decide +kernel⟩
theorem cnt656 : Nat.count Nat.Prime 171966464 = 9606943 :=
  count_step 18 171704320 262144 13447 9593073 13870 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt655 g655.down
def g656 : PLift (segCount 18 171966464 262144 D = 13786) := ⟨by decide +kernel⟩
theorem cnt657 : Nat.count Nat.Prime 172228608 = 9620729 :=
  count_step 18 171966464 262144 13447 9606943 13786 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt656 g656.down
def g657 : PLift (segCount 18 172228608 262144 D = 13852) := ⟨by decide +kernel⟩
theorem cnt658 : Nat.count Nat.Prime 172490752 = 9634581 :=
  count_step 18 172228608 262144 13447 9620729 13852 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt657 g657.down
def g658 : PLift (segCount 18 172490752 262144 D = 13819) := ⟨by decide +kernel⟩
theorem cnt659 : Nat.count Nat.Prime 172752896 = 9648400 :=
  count_step 18 172490752 262144 13447 9634581 13819 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt658 g658.down
def g659 : PLift (segCount 18 172752896 262144 D = 13803) := ⟨by decide +kernel⟩
theorem cnt660 : Nat.count Nat.Prime 173015040 = 9662203 :=
  count_step 18 172752896 262144 13447 9648400 13803 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt659 g659.down
def g660 : PLift (segCount 18 173015040 262144 D = 13794) := ⟨by decide +kernel⟩
theorem cnt661 : Nat.count Nat.Prime 173277184 = 9675997 :=
  count_step 18 173015040 262144 13447 9662203 13794 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt660 g660.down
def g661 : PLift (segCount 18 173277184 262144 D = 13934) := ⟨by decide +kernel⟩
theorem cnt662 : Nat.count Nat.Prime 173539328 = 9689931 :=
  count_step 18 173277184 262144 13447 9675997 13934 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt661 g661.down
def g662 : PLift (segCount 18 173539328 262144 D = 13798) := ⟨by decide +kernel⟩
theorem cnt663 : Nat.count Nat.Prime 173801472 = 9703729 :=
  count_step 18 173539328 262144 13447 9689931 13798 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt662 g662.down
def g663 : PLift (segCount 18 173801472 262144 D = 13844) := ⟨by decide +kernel⟩
theorem cnt664 : Nat.count Nat.Prime 174063616 = 9717573 :=
  count_step 18 173801472 262144 13447 9703729 13844 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt663 g663.down
def g664 : PLift (segCount 18 174063616 262144 D = 13799) := ⟨by decide +kernel⟩
theorem cnt665 : Nat.count Nat.Prime 174325760 = 9731372 :=
  count_step 18 174063616 262144 13447 9717573 13799 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt664 g664.down
def g665 : PLift (segCount 18 174325760 262144 D = 13754) := ⟨by decide +kernel⟩
theorem cnt666 : Nat.count Nat.Prime 174587904 = 9745126 :=
  count_step 18 174325760 262144 13447 9731372 13754 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt665 g665.down
def g666 : PLift (segCount 18 174587904 262144 D = 13718) := ⟨by decide +kernel⟩
theorem cnt667 : Nat.count Nat.Prime 174850048 = 9758844 :=
  count_step 18 174587904 262144 13447 9745126 13718 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt666 g666.down
def g667 : PLift (segCount 18 174850048 262144 D = 13836) := ⟨by decide +kernel⟩
theorem cnt668 : Nat.count Nat.Prime 175112192 = 9772680 :=
  count_step 18 174850048 262144 13447 9758844 13836 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt667 g667.down
def g668 : PLift (segCount 18 175112192 262144 D = 13922) := ⟨by decide +kernel⟩
theorem cnt669 : Nat.count Nat.Prime 175374336 = 9786602 :=
  count_step 18 175112192 262144 13447 9772680 13922 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt668 g668.down
def g669 : PLift (segCount 18 175374336 262144 D = 13814) := ⟨by decide +kernel⟩
theorem cnt670 : Nat.count Nat.Prime 175636480 = 9800416 :=
  count_step 18 175374336 262144 13447 9786602 13814 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt669 g669.down
def g670 : PLift (segCount 18 175636480 262144 D = 13786) := ⟨by decide +kernel⟩
theorem cnt671 : Nat.count Nat.Prime 175898624 = 9814202 :=
  count_step 18 175636480 262144 13447 9800416 13786 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt670 g670.down
def g671 : PLift (segCount 18 175898624 262144 D = 13827) := ⟨by decide +kernel⟩
theorem cnt672 : Nat.count Nat.Prime 176160768 = 9828029 :=
  count_step 18 175898624 262144 13447 9814202 13827 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt671 g671.down
def g672 : PLift (segCount 18 176160768 262144 D = 13805) := ⟨by decide +kernel⟩
theorem cnt673 : Nat.count Nat.Prime 176422912 = 9841834 :=
  count_step 18 176160768 262144 13447 9828029 13805 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt672 g672.down
def g673 : PLift (segCount 18 176422912 262144 D = 13765) := ⟨by decide +kernel⟩
theorem cnt674 : Nat.count Nat.Prime 176685056 = 9855599 :=
  count_step 18 176422912 262144 13447 9841834 13765 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt673 g673.down
def g674 : PLift (segCount 18 176685056 262144 D = 13869) := ⟨by decide +kernel⟩
theorem cnt675 : Nat.count Nat.Prime 176947200 = 9869468 :=
  count_step 18 176685056 262144 13447 9855599 13869 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt674 g674.down
def g675 : PLift (segCount 18 176947200 262144 D = 13889) := ⟨by decide +kernel⟩
theorem cnt676 : Nat.count Nat.Prime 177209344 = 9883357 :=
  count_step 18 176947200 262144 13447 9869468 13889 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt675 g675.down
def g676 : PLift (segCount 18 177209344 262144 D = 13737) := ⟨by decide +kernel⟩
theorem cnt677 : Nat.count Nat.Prime 177471488 = 9897094 :=
  count_step 18 177209344 262144 13447 9883357 13737 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt676 g676.down
def g677 : PLift (segCount 18 177471488 262144 D = 13823) := ⟨by decide +kernel⟩
theorem cnt678 : Nat.count Nat.Prime 177733632 = 9910917 :=
  count_step 18 177471488 262144 13447 9897094 13823 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt677 g677.down
def g678 : PLift (segCount 18 177733632 262144 D = 13877) := ⟨by decide +kernel⟩
theorem cnt679 : Nat.count Nat.Prime 177995776 = 9924794 :=
  count_step 18 177733632 262144 13447 9910917 13877 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt678 g678.down
def g679 : PLift (segCount 18 177995776 262144 D = 13889) := ⟨by decide +kernel⟩
theorem cnt680 : Nat.count Nat.Prime 178257920 = 9938683 :=
  count_step 18 177995776 262144 13447 9924794 13889 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt679 g679.down
def g680 : PLift (segCount 18 178257920 262144 D = 13610) := ⟨by decide +kernel⟩
theorem cnt681 : Nat.count Nat.Prime 178520064 = 9952293 :=
  count_step 18 178257920 262144 13447 9938683 13610 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt680 g680.down
def g681 : PLift (segCount 18 178520064 262144 D = 13838) := ⟨by decide +kernel⟩
theorem cnt682 : Nat.count Nat.Prime 178782208 = 9966131 :=
  count_step 18 178520064 262144 13447 9952293 13838 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt681 g681.down
def g682 : PLift (segCount 18 178782208 262144 D = 13813) := ⟨by decide +kernel⟩
theorem cnt683 : Nat.count Nat.Prime 179044352 = 9979944 :=
  count_step 18 178782208 262144 13447 9966131 13813 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt682 g682.down
def g683 : PLift (segCount 18 179044352 262144 D = 13792) := ⟨by decide +kernel⟩
theorem cnt684 : Nat.count Nat.Prime 179306496 = 9993736 :=
  count_step 18 179044352 262144 13447 9979944 13792 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt683 g683.down
def g684 : PLift (segCount 18 179306496 262144 D = 13808) := ⟨by decide +kernel⟩
theorem cnt685 : Nat.count Nat.Prime 179568640 = 10007544 :=
  count_step 18 179306496 262144 13447 9993736 13808 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt684 g684.down
def g685 : PLift (segCount 18 179568640 262144 D = 13971) := ⟨by decide +kernel⟩
theorem cnt686 : Nat.count Nat.Prime 179830784 = 10021515 :=
  count_step 18 179568640 262144 13447 10007544 13971 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt685 g685.down
def g686 : PLift (segCount 18 179830784 262144 D = 13773) := ⟨by decide +kernel⟩
theorem cnt687 : Nat.count Nat.Prime 180092928 = 10035288 :=
  count_step 18 179830784 262144 13447 10021515 13773 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt686 g686.down
def g687 : PLift (segCount 18 180092928 262144 D = 13749) := ⟨by decide +kernel⟩
theorem cnt688 : Nat.count Nat.Prime 180355072 = 10049037 :=
  count_step 18 180092928 262144 13447 10035288 13749 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt687 g687.down
def g688 : PLift (segCount 18 180355072 262144 D = 13713) := ⟨by decide +kernel⟩
theorem cnt689 : Nat.count Nat.Prime 180617216 = 10062750 :=
  count_step 18 180355072 262144 13447 10049037 13713 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt688 g688.down
def g689 : PLift (segCount 18 180617216 203735 D = 10685) := ⟨by decide +kernel⟩
theorem cnt690 : Nat.count Nat.Prime 180820951 = 10073435 :=
  count_step 18 180617216 203735 13447 10062750 10685 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt689 g689.down
theorem nth0 : Nat.nth Nat.Prime 10073435 = 180820951 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 180820951) (by norm_num)
  rw [cnt690] at h
  exact h
def g690 : PLift (segCount 18 180820951 36 D = 1) := ⟨by decide +kernel⟩
theorem cnt691 : Nat.count Nat.Prime 180820987 = 10073436 :=
  count_step 18 180820951 36 13447 10073435 1 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt690 g690.down
theorem nth1 : Nat.nth Nat.Prime 10073436 = 180820987 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 180820987) (by norm_num)
  rw [cnt691] at h
  exact h
def g691 : PLift (segCount 18 180820987 36 D = 1) := ⟨by decide +kernel⟩
theorem cnt692 : Nat.count Nat.Prime 180821023 = 10073437 :=
  count_step 18 180820987 36 13447 10073436 1 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt691 g691.down
theorem nth2 : Nat.nth Nat.Prime 10073437 = 180821023 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 180821023) (by norm_num)
  rw [cnt692] at h
  exact h
def g692 : PLift (segCount 18 180821023 18 D = 1) := ⟨by decide +kernel⟩
theorem cnt693 : Nat.count Nat.Prime 180821041 = 10073438 :=
  count_step 18 180821023 18 13447 10073437 1 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt692 g692.down
theorem nth3 : Nat.nth Nat.Prime 10073438 = 180821041 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 180821041) (by norm_num)
  rw [cnt693] at h
  exact h
def g693 : PLift (segCount 18 180821041 18 D = 1) := ⟨by decide +kernel⟩
theorem cnt694 : Nat.count Nat.Prime 180821059 = 10073439 :=
  count_step 18 180821041 18 13447 10073438 1 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt693 g693.down
theorem nth4 : Nat.nth Nat.Prime 10073439 = 180821059 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 180821059) (by norm_num)
  rw [cnt694] at h
  exact h
def g694 : PLift (segCount 18 180821059 34 D = 1) := ⟨by decide +kernel⟩
theorem cnt695 : Nat.count Nat.Prime 180821093 = 10073440 :=
  count_step 18 180821059 34 13447 10073439 1 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt694 g694.down
theorem nth5 : Nat.nth Nat.Prime 10073440 = 180821093 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 180821093) (by norm_num)
  rw [cnt695] at h
  exact h
def g695 : PLift (segCount 18 180821093 24 D = 1) := ⟨by decide +kernel⟩
theorem cnt696 : Nat.count Nat.Prime 180821117 = 10073441 :=
  count_step 18 180821093 24 13447 10073440 1 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt695 g695.down
theorem nth6 : Nat.nth Nat.Prime 10073441 = 180821117 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 180821117) (by norm_num)
  rw [cnt696] at h
  exact h
def g696 : PLift (segCount 18 180821117 26 D = 1) := ⟨by decide +kernel⟩
theorem cnt697 : Nat.count Nat.Prime 180821143 = 10073442 :=
  count_step 18 180821117 26 13447 10073441 1 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt696 g696.down
theorem nth7 : Nat.nth Nat.Prime 10073442 = 180821143 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 180821143) (by norm_num)
  rw [cnt697] at h
  exact h
def g697 : PLift (segCount 18 180821143 18 D = 1) := ⟨by decide +kernel⟩
theorem cnt698 : Nat.count Nat.Prime 180821161 = 10073443 :=
  count_step 18 180821143 18 13447 10073442 1 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt697 g697.down
theorem nth8 : Nat.nth Nat.Prime 10073443 = 180821161 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 180821161) (by norm_num)
  rw [cnt698] at h
  exact h
def g698 : PLift (segCount 18 180821161 28 D = 1) := ⟨by decide +kernel⟩
theorem cnt699 : Nat.count Nat.Prime 180821189 = 10073444 :=
  count_step 18 180821161 28 13447 10073443 1 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt698 g698.down
theorem nth9 : Nat.nth Nat.Prime 10073444 = 180821189 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 180821189) (by norm_num)
  rw [cnt699] at h
  exact h
def g699 : PLift (segCount 18 180821189 48 D = 1) := ⟨by decide +kernel⟩
theorem cnt700 : Nat.count Nat.Prime 180821237 = 10073445 :=
  count_step 18 180821189 48 13447 10073444 1 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt699 g699.down
theorem nth10 : Nat.nth Nat.Prime 10073445 = 180821237 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 180821237) (by norm_num)
  rw [cnt700] at h
  exact h
def g700 : PLift (segCount 18 180821237 24 D = 1) := ⟨by decide +kernel⟩
theorem cnt701 : Nat.count Nat.Prime 180821261 = 10073446 :=
  count_step 18 180821237 24 13447 10073445 1 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt700 g700.down
theorem nth11 : Nat.nth Nat.Prime 10073446 = 180821261 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 180821261) (by norm_num)
  rw [cnt701] at h
  exact h
def g701 : PLift (segCount 18 180821261 26 D = 1) := ⟨by decide +kernel⟩
theorem cnt702 : Nat.count Nat.Prime 180821287 = 10073447 :=
  count_step 18 180821261 26 13447 10073446 1 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt701 g701.down
theorem nth12 : Nat.nth Nat.Prime 10073447 = 180821287 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 180821287) (by norm_num)
  rw [cnt702] at h
  exact h
def g702 : PLift (segCount 18 180821287 30 D = 1) := ⟨by decide +kernel⟩
theorem cnt703 : Nat.count Nat.Prime 180821317 = 10073448 :=
  count_step 18 180821287 30 13447 10073447 1 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt702 g702.down
theorem nth13 : Nat.nth Nat.Prime 10073448 = 180821317 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 180821317) (by norm_num)
  rw [cnt703] at h
  exact h
def g703 : PLift (segCount 18 180821317 22 D = 1) := ⟨by decide +kernel⟩
theorem cnt704 : Nat.count Nat.Prime 180821339 = 10073449 :=
  count_step 18 180821317 22 13447 10073448 1 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt703 g703.down
theorem nth14 : Nat.nth Nat.Prime 10073449 = 180821339 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 180821339) (by norm_num)
  rw [cnt704] at h
  exact h
def g704 : PLift (segCount 18 180821339 48 D = 1) := ⟨by decide +kernel⟩
theorem cnt705 : Nat.count Nat.Prime 180821387 = 10073450 :=
  count_step 18 180821339 48 13447 10073449 1 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt704 g704.down
theorem nth15 : Nat.nth Nat.Prime 10073450 = 180821387 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 180821387) (by norm_num)
  rw [cnt705] at h
  exact h
def g705 : PLift (segCount 18 180821387 42 D = 1) := ⟨by decide +kernel⟩
theorem cnt706 : Nat.count Nat.Prime 180821429 = 10073451 :=
  count_step 18 180821387 42 13447 10073450 1 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt705 g705.down
theorem nth16 : Nat.nth Nat.Prime 10073451 = 180821429 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 180821429) (by norm_num)
  rw [cnt706] at h
  exact h
def g706 : PLift (segCount 18 180821429 18 D = 1) := ⟨by decide +kernel⟩
theorem cnt707 : Nat.count Nat.Prime 180821447 = 10073452 :=
  count_step 18 180821429 18 13447 10073451 1 D (by norm_num) D_two D_cov (by norm_num) (by norm_num) cnt706 g706.down
theorem nth17 : Nat.nth Nat.Prime 10073452 = 180821447 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 180821447) (by norm_num)
  rw [cnt707] at h
  exact h
theorem ca0 : ltv (powHi 512 10073436 28 180820951) (powLo 512 511659313873171407997468511187950320265942516987077900911269190947935620835656917239813439220253933491778807162509173995002694 28 10073436) = true := by decide +kernel
theorem cb0 : ltv (powHi 512 511659313873171407997468511187950320265942516987077900911269190947935620835656917239813439220253933491778807162509173995002694 28 10073437) (powLo 512 10073437 28 180820987) = true := by decide +kernel
theorem st0 : A318199.a 10073436 < A318199.a 10073437 :=
  a_lt 10073436 10073437 180820951 180820987 511659313873171407997468511187950320265942516987077900911269190947935620835656917239813439220253933491778807162509173995002694 (by norm_num) (by norm_num) nth0 nth1
    (pow_lt_pow_of_check 512 28 10073436 180820951 511659313873171407997468511187950320265942516987077900911269190947935620835656917239813439220253933491778807162509173995002694 10073436 (by norm_num) (by norm_num) ca0)
    (pow_lt_pow_of_check 512 28 511659313873171407997468511187950320265942516987077900911269190947935620835656917239813439220253933491778807162509173995002694 10073437 10073437 180820987 (by norm_num) (by norm_num) cb0).le
theorem ca1 : ltv (powHi 512 10073437 28 180820987) (powLo 512 511675009608472566023235023055035730352652264531736381794327815523065068621874878143472906556935198042899568735395270247705596 28 10073437) = true := by decide +kernel
theorem cb1 : ltv (powHi 512 511675009608472566023235023055035730352652264531736381794327815523065068621874878143472906556935198042899568735395270247705596 28 10073438) (powLo 512 10073438 28 180821023) = true := by decide +kernel
theorem st1 : A318199.a 10073437 < A318199.a 10073438 :=
  a_lt 10073437 10073438 180820987 180821023 511675009608472566023235023055035730352652264531736381794327815523065068621874878143472906556935198042899568735395270247705596 (by norm_num) (by norm_num) nth1 nth2
    (pow_lt_pow_of_check 512 28 10073437 180820987 511675009608472566023235023055035730352652264531736381794327815523065068621874878143472906556935198042899568735395270247705596 10073437 (by norm_num) (by norm_num) ca1)
    (pow_lt_pow_of_check 512 28 511675009608472566023235023055035730352652264531736381794327815523065068621874878143472906556935198042899568735395270247705596 10073438 10073438 180821023 (by norm_num) (by norm_num) cb1).le
theorem ca2 : ltv (powHi 512 10073438 28 180821023) (powLo 512 511675962109874047629408910261821855859231658230785242208146524954057313972751492101067628310760396240606465647548852883636131 28 10073438) = true := by decide +kernel
theorem cb2 : ltv (powHi 512 511675962109874047629408910261821855859231658230785242208146524954057313972751492101067628310760396240606465647548852883636131 28 10073439) (powLo 512 10073439 28 180821041) = true := by decide +kernel
theorem st2 : A318199.a 10073438 < A318199.a 10073439 :=
  a_lt 10073438 10073439 180821023 180821041 511675962109874047629408910261821855859231658230785242208146524954057313972751492101067628310760396240606465647548852883636131 (by norm_num) (by norm_num) nth2 nth3
    (pow_lt_pow_of_check 512 28 10073438 180821023 511675962109874047629408910261821855859231658230785242208146524954057313972751492101067628310760396240606465647548852883636131 10073438 (by norm_num) (by norm_num) ca2)
    (pow_lt_pow_of_check 512 28 511675962109874047629408910261821855859231658230785242208146524954057313972751492101067628310760396240606465647548852883636131 10073439 10073439 180821041 (by norm_num) (by norm_num) cb2).le
theorem ca3 : ltv (powHi 512 10073439 28 180821041) (powLo 512 511676914612950547353156907681103449187435324793672721210643193696209926041853816771921179912577633281231745593135588408599254 28 10073439) = true := by decide +kernel
theorem cb3 : ltv (powHi 512 511676914612950547353156907681103449187435324793672721210643193696209926041853816771921179912577633281231745593135588408599254 28 10073440) (powLo 512 10073440 28 180821059) = true := by decide +kernel
theorem st3 : A318199.a 10073439 < A318199.a 10073440 :=
  a_lt 10073439 10073440 180821041 180821059 511676914612950547353156907681103449187435324793672721210643193696209926041853816771921179912577633281231745593135588408599254 (by norm_num) (by norm_num) nth3 nth4
    (pow_lt_pow_of_check 512 28 10073439 180821041 511676914612950547353156907681103449187435324793672721210643193696209926041853816771921179912577633281231745593135588408599254 10073439 (by norm_num) (by norm_num) ca3)
    (pow_lt_pow_of_check 512 28 511676914612950547353156907681103449187435324793672721210643193696209926041853816771921179912577633281231745593135588408599254 10073440 10073440 180821059 (by norm_num) (by norm_num) cb3).le
theorem ca4 : ltv (powHi 512 10073440 28 180821059) (powLo 512 511690972665333149425112865908581963273248564613295391193750513301463261528899371153840083118504005105749924593803302575695857 28 10073440) = true := by decide +kernel
theorem cb4 : ltv (powHi 512 511690972665333149425112865908581963273248564613295391193750513301463261528899371153840083118504005105749924593803302575695857 28 10073441) (powLo 512 10073441 28 180821093) = true := by decide +kernel
theorem st4 : A318199.a 10073440 < A318199.a 10073441 :=
  a_lt 10073440 10073441 180821059 180821093 511690972665333149425112865908581963273248564613295391193750513301463261528899371153840083118504005105749924593803302575695857 (by norm_num) (by norm_num) nth4 nth5
    (pow_lt_pow_of_check 512 28 10073440 180821059 511690972665333149425112865908581963273248564613295391193750513301463261528899371153840083118504005105749924593803302575695857 10073440 (by norm_num) (by norm_num) ca4)
    (pow_lt_pow_of_check 512 28 511690972665333149425112865908581963273248564613295391193750513301463261528899371153840083118504005105749924593803302575695857 10073441 10073441 180821093 (by norm_num) (by norm_num) cb4).le
theorem ca5 : ltv (powHi 512 10073441 28 180821093) (powLo 512 511696839870528331131559392008008390733322574176860185916341770761929872675968470237509296303761385869603222888725155364771234 28 10073441) = true := by decide +kernel
theorem cb5 : ltv (powHi 512 511696839870528331131559392008008390733322574176860185916341770761929872675968470237509296303761385869603222888725155364771234 28 10073442) (powLo 512 10073442 28 180821117) = true := by decide +kernel
theorem st5 : A318199.a 10073441 < A318199.a 10073442 :=
  a_lt 10073441 10073442 180821093 180821117 511696839870528331131559392008008390733322574176860185916341770761929872675968470237509296303761385869603222888725155364771234 (by norm_num) (by norm_num) nth5 nth6
    (pow_lt_pow_of_check 512 28 10073441 180821093 511696839870528331131559392008008390733322574176860185916341770761929872675968470237509296303761385869603222888725155364771234 10073441 (by norm_num) (by norm_num) ca5)
    (pow_lt_pow_of_check 512 28 511696839870528331131559392008008390733322574176860185916341770761929872675968470237509296303761385869603222888725155364771234 10073442 10073442 180821117 (by norm_num) (by norm_num) cb5).le
theorem ca6 : ltv (powHi 512 10073442 28 180821117) (powLo 512 511704345396304593745301228524583896697352830141718858159396986367624665545198226921017575134267548626920419831643965651221423 28 10073442) = true := by decide +kernel
theorem cb6 : ltv (powHi 512 511704345396304593745301228524583896697352830141718858159396986367624665545198226921017575134267548626920419831643965651221423 28 10073443) (powLo 512 10073443 28 180821143) = true := by decide +kernel
theorem st6 : A318199.a 10073442 < A318199.a 10073443 :=
  a_lt 10073442 10073443 180821117 180821143 511704345396304593745301228524583896697352830141718858159396986367624665545198226921017575134267548626920419831643965651221423 (by norm_num) (by norm_num) nth6 nth7
    (pow_lt_pow_of_check 512 28 10073442 180821117 511704345396304593745301228524583896697352830141718858159396986367624665545198226921017575134267548626920419831643965651221423 10073442 (by norm_num) (by norm_num) ca6)
    (pow_lt_pow_of_check 512 28 511704345396304593745301228524583896697352830141718858159396986367624665545198226921017575134267548626920419831643965651221423 10073443 10073443 180821143 (by norm_num) (by norm_num) cb6).le
theorem ca7 : ltv (powHi 512 10073443 28 180821143) (powLo 512 511705297949536991241336839745437802781604876479353465494191966944636144822208582343186727611854921441106839712516987274595877 28 10073443) = true := by decide +kernel
theorem cb7 : ltv (powHi 512 511705297949536991241336839745437802781604876479353465494191966944636144822208582343186727611854921441106839712516987274595877 28 10073444) (powLo 512 10073444 28 180821161) = true := by decide +kernel
theorem st7 : A318199.a 10073443 < A318199.a 10073444 :=
  a_lt 10073443 10073444 180821143 180821161 511705297949536991241336839745437802781604876479353465494191966944636144822208582343186727611854921441106839712516987274595877 (by norm_num) (by norm_num) nth7 nth8
    (pow_lt_pow_of_check 512 28 10073443 180821143 511705297949536991241336839745437802781604876479353465494191966944636144822208582343186727611854921441106839712516987274595877 10073443 (by norm_num) (by norm_num) ca7)
    (pow_lt_pow_of_check 512 28 511705297949536991241336839745437802781604876479353465494191966944636144822208582343186727611854921441106839712516987274595877 10073444 10073444 180821161 (by norm_num) (by norm_num) cb7).le
theorem ca8 : ltv (powHi 512 10073444 28 180821161) (powLo 512 511714441883687592075651320584353399788672536993163780276745253033449206155932989450854618515243643807784529522391913159734988 28 10073444) = true := by decide +kernel
theorem cb8 : ltv (powHi 512 511714441883687592075651320584353399788672536993163780276745253033449206155932989450854618515243643807784529522391913159734988 28 10073445) (powLo 512 10073445 28 180821189) = true := by decide +kernel
theorem st8 : A318199.a 10073444 < A318199.a 10073445 :=
  a_lt 10073444 10073445 180821161 180821189 511714441883687592075651320584353399788672536993163780276745253033449206155932989450854618515243643807784529522391913159734988 (by norm_num) (by norm_num) nth8 nth9
    (pow_lt_pow_of_check 512 28 10073444 180821161 511714441883687592075651320584353399788672536993163780276745253033449206155932989450854618515243643807784529522391913159734988 10073444 (by norm_num) (by norm_num) ca8)
    (pow_lt_pow_of_check 512 28 511714441883687592075651320584353399788672536993163780276745253033449206155932989450854618515243643807784529522391913159734988 10073445 10073445 180821189 (by norm_num) (by norm_num) cb8).le
theorem ca9 : ltv (powHi 512 10073445 28 180821189) (powLo 512 511739969422716435245772478298048364101387001247540787675804141496160888437676955481035603130248387439038176939377564603206957 28 10073445) = true := by decide +kernel
theorem cb9 : ltv (powHi 512 511739969422716435245772478298048364101387001247540787675804141496160888437676955481035603130248387439038176939377564603206957 28 10073446) (powLo 512 10073446 28 180821237) = true := by decide +kernel
theorem st9 : A318199.a 10073445 < A318199.a 10073446 :=
  a_lt 10073445 10073446 180821189 180821237 511739969422716435245772478298048364101387001247540787675804141496160888437676955481035603130248387439038176939377564603206957 (by norm_num) (by norm_num) nth9 nth10
    (pow_lt_pow_of_check 512 28 10073445 180821189 511739969422716435245772478298048364101387001247540787675804141496160888437676955481035603130248387439038176939377564603206957 10073445 (by norm_num) (by norm_num) ca9)
    (pow_lt_pow_of_check 512 28 511739969422716435245772478298048364101387001247540787675804141496160888437676955481035603130248387439038176939377564603206957 10073446 10073446 180821237 (by norm_num) (by norm_num) cb9).le
theorem ca10 : ltv (powHi 512 10073446 28 180821237) (powLo 512 511745837182825428368100627162069622021840928080826373943010993738398239783496599830150942554372050166876384716129410292583589 28 10073446) = true := by decide +kernel
theorem cb10 : ltv (powHi 512 511745837182825428368100627162069622021840928080826373943010993738398239783496599830150942554372050166876384716129410292583589 28 10073447) (powLo 512 10073447 28 180821261) = true := by decide +kernel
theorem st10 : A318199.a 10073446 < A318199.a 10073447 :=
  a_lt 10073446 10073447 180821237 180821261 511745837182825428368100627162069622021840928080826373943010993738398239783496599830150942554372050166876384716129410292583589 (by norm_num) (by norm_num) nth10 nth11
    (pow_lt_pow_of_check 512 28 10073446 180821237 511745837182825428368100627162069622021840928080826373943010993738398239783496599830150942554372050166876384716129410292583589 10073446 (by norm_num) (by norm_num) ca10)
    (pow_lt_pow_of_check 512 28 511745837182825428368100627162069622021840928080826373943010993738398239783496599830150942554372050166876384716129410292583589 10073447 10073447 180821261 (by norm_num) (by norm_num) cb10).le
theorem ca11 : ltv (powHi 512 10073447 28 180821261) (powLo 512 511753343419629209158409479906887523077556871785691790937332387655789201932083108458031219128042421506051777921094053709666522 28 10073447) = true := by decide +kernel
theorem cb11 : ltv (powHi 512 511753343419629209158409479906887523077556871785691790937332387655789201932083108458031219128042421506051777921094053709666522 28 10073448) (powLo 512 10073448 28 180821287) = true := by decide +kernel
theorem st11 : A318199.a 10073447 < A318199.a 10073448 :=
  a_lt 10073447 10073448 180821261 180821287 511753343419629209158409479906887523077556871785691790937332387655789201932083108458031219128042421506051777921094053709666522 (by norm_num) (by norm_num) nth11 nth12
    (pow_lt_pow_of_check 512 28 10073447 180821261 511753343419629209158409479906887523077556871785691790937332387655789201932083108458031219128042421506051777921094053709666522 10073447 (by norm_num) (by norm_num) ca11)
    (pow_lt_pow_of_check 512 28 511753343419629209158409479906887523077556871785691790937332387655789201932083108458031219128042421506051777921094053709666522 10073448 10073448 180821287 (by norm_num) (by norm_num) cb11).le
theorem ca12 : ltv (powHi 512 10073448 28 180821287) (powLo 512 511764126649564382069181098542687454341198463591461826630467152928597083743811000498604260129694031323259465743899377790102945 28 10073448) = true := by decide +kernel
theorem cb12 : ltv (powHi 512 511764126649564382069181098542687454341198463591461826630467152928597083743811000498604260129694031323259465743899377790102945 28 10073449) (powLo 512 10073449 28 180821317) = true := by decide +kernel
theorem st12 : A318199.a 10073448 < A318199.a 10073449 :=
  a_lt 10073448 10073449 180821287 180821317 511764126649564382069181098542687454341198463591461826630467152928597083743811000498604260129694031323259465743899377790102945 (by norm_num) (by norm_num) nth12 nth13
    (pow_lt_pow_of_check 512 28 10073448 180821287 511764126649564382069181098542687454341198463591461826630467152928597083743811000498604260129694031323259465743899377790102945 10073448 (by norm_num) (by norm_num) ca12)
    (pow_lt_pow_of_check 512 28 511764126649564382069181098542687454341198463591461826630467152928597083743811000498604260129694031323259465743899377790102945 10073449 10073449 180821317 (by norm_num) (by norm_num) cb12).le
theorem ca13 : ltv (powHi 512 10073449 28 180821317) (powLo 512 511768356219584683963701108283509354977294140584639094550048709437634530530574357846996102191683804707492220685860363943565604 28 10073449) = true := by decide +kernel
theorem cb13 : ltv (powHi 512 511768356219584683963701108283509354977294140584639094550048709437634530530574357846996102191683804707492220685860363943565604 28 10073450) (powLo 512 10073450 28 180821339) = true := by decide +kernel
theorem st13 : A318199.a 10073449 < A318199.a 10073450 :=
  a_lt 10073449 10073450 180821317 180821339 511768356219584683963701108283509354977294140584639094550048709437634530530574357846996102191683804707492220685860363943565604 (by norm_num) (by norm_num) nth13 nth14
    (pow_lt_pow_of_check 512 28 10073449 180821317 511768356219584683963701108283509354977294140584639094550048709437634530530574357846996102191683804707492220685860363943565604 10073449 (by norm_num) (by norm_num) ca13)
    (pow_lt_pow_of_check 512 28 511768356219584683963701108283509354977294140584639094550048709437634530530574357846996102191683804707492220685860363943565604 10073450 10073450 180821339 (by norm_num) (by norm_num) cb13).le
theorem ca14 : ltv (powHi 512 10073450 28 180821339) (powLo 512 511793886431689445697541435995630659485552826312358940393603694903588852238551472335333367090182138085876727143839146748749815 28 10073450) = true := by decide +kernel
theorem cb14 : ltv (powHi 512 511793886431689445697541435995630659485552826312358940393603694903588852238551472335333367090182138085876727143839146748749815 28 10073451) (powLo 512 10073451 28 180821387) = true := by decide +kernel
theorem st14 : A318199.a 10073450 < A318199.a 10073451 :=
  a_lt 10073450 10073451 180821339 180821387 511793886431689445697541435995630659485552826312358940393603694903588852238551472335333367090182138085876727143839146748749815 (by norm_num) (by norm_num) nth14 nth15
    (pow_lt_pow_of_check 512 28 10073450 180821339 511793886431689445697541435995630659485552826312358940393603694903588852238551472335333367090182138085876727143839146748749815 10073450 (by norm_num) (by norm_num) ca14)
    (pow_lt_pow_of_check 512 28 511793886431689445697541435995630659485552826312358940393603694903588852238551472335333367090182138085876727143839146748749815 10073451 10073451 180821387 (by norm_num) (by norm_num) cb14).le
theorem ca15 : ltv (powHi 512 10073451 28 180821387) (powLo 512 511814502064389689483856522884321243578010162333153764121091159018235457290737111548218088205846815922097020802930280320048627 28 10073451) = true := by decide +kernel
theorem cb15 : ltv (powHi 512 511814502064389689483856522884321243578010162333153764121091159018235457290737111548218088205846815922097020802930280320048627 28 10073452) (powLo 512 10073452 28 180821429) = true := by decide +kernel
theorem st15 : A318199.a 10073451 < A318199.a 10073452 :=
  a_lt 10073451 10073452 180821387 180821429 511814502064389689483856522884321243578010162333153764121091159018235457290737111548218088205846815922097020802930280320048627 (by norm_num) (by norm_num) nth15 nth16
    (pow_lt_pow_of_check 512 28 10073451 180821387 511814502064389689483856522884321243578010162333153764121091159018235457290737111548218088205846815922097020802930280320048627 10073451 (by norm_num) (by norm_num) ca15)
    (pow_lt_pow_of_check 512 28 511814502064389689483856522884321243578010162333153764121091159018235457290737111548218088205846815922097020802930280320048627 10073452 10073452 180821429 (by norm_num) (by norm_num) cb15).le
theorem ca16 : ltv (powHi 512 10073452 28 180821429) (powLo 512 511815454812339090198055558118827664999363698333967665977273658181668795177327763467476685289313242933496952556308948438438264 28 10073452) = true := by decide +kernel
theorem cb16 : ltv (powHi 512 511815454812339090198055558118827664999363698333967665977273658181668795177327763467476685289313242933496952556308948438438264 28 10073453) (powLo 512 10073453 28 180821447) = true := by decide +kernel
theorem st16 : A318199.a 10073452 < A318199.a 10073453 :=
  a_lt 10073452 10073453 180821429 180821447 511815454812339090198055558118827664999363698333967665977273658181668795177327763467476685289313242933496952556308948438438264 (by norm_num) (by norm_num) nth16 nth17
    (pow_lt_pow_of_check 512 28 10073452 180821429 511815454812339090198055558118827664999363698333967665977273658181668795177327763467476685289313242933496952556308948438438264 10073452 (by norm_num) (by norm_num) ca16)
    (pow_lt_pow_of_check 512 28 511815454812339090198055558118827664999363698333967665977273658181668795177327763467476685289313242933496952556308948438438264 10073453 10073453 180821447 (by norm_num) (by norm_num) cb16).le

end A318199

/-- The conjecture is false: a(10073436) < a(10073437) < ... < a(10073453). -/
theorem A318199.main :
    ∃ i : ℕ, 1 ≤ i ∧ ∀ j : ℕ, j < 17 → A318199.a (i + j) < A318199.a (i + j + 1) := by
  refine ⟨10073436, by norm_num, ?_⟩
  intro j hj
  interval_cases j
  · exact A318199.st0
  · exact A318199.st1
  · exact A318199.st2
  · exact A318199.st3
  · exact A318199.st4
  · exact A318199.st5
  · exact A318199.st6
  · exact A318199.st7
  · exact A318199.st8
  · exact A318199.st9
  · exact A318199.st10
  · exact A318199.st11
  · exact A318199.st12
  · exact A318199.st13
  · exact A318199.st14
  · exact A318199.st15
  · exact A318199.st16

#print axioms A318199.main
