import Mathlib

/-!
# Periods of the 0-additive sequences with bases `{1, k}` and `{2, k}`

A strictly increasing sequence is 0-additive with base `{a, b}` (Queneau; equivalently the greedy,
strict 2-sumfree sequence `S_{a,b}` of van Berkel and Bosma, arXiv:2609.18522) when `a_1 = a`,
`a_2 = b` and, for `n > 2`, `a_n` is the least integer exceeding `a_{n-1}` that is not a sum
`a_i + a_j` with `i < j < n`. It is regular when its first differences are ultimately periodic, and
its period is the least period of the first differences.

Queneau's formulas (as quoted in https://mathoverflow.net/questions/470827 and confirmed by the
conjectured table of van Berkel–Bosma, Conjecture 5 of arXiv:2609.18522):
* `P0(1, k) = 1` for odd `k` and `k = 2`, `4` for `k = 4`, `3` for `k = 6`, `k + 3` for even `k ≥ 8`;
* `P0(2, k) = 2` for `k = 3, 8`, `1` for `k = 4`, `k` for `5 ≤ k ≡ 1 (mod 4)`, `k + 1` for
  `6 ≤ k ≡ 2 (mod 4)`, `(3k + 3)/4` for `7 ≤ k ≡ 3 (mod 4)`, `3k/4` for `12 ≤ k ≡ 0 (mod 4)`.

Indices start at `0`.
-/

namespace Queneau

/-- The greedy strict 2-sumfree sequence with base `{a, b}`, indexed from `0`. -/
noncomputable def sumfree2 (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | n + 2 => sInf {x : ℕ | sumfree2 a b (n + 1) < x ∧
      ¬ ∃ i j : Fin (n + 2), i < j ∧ sumfree2 a b i + sumfree2 a b j = x}

/-- First differences. -/
noncomputable def diff2 (a b : ℕ) (n : ℕ) : ℕ := sumfree2 a b (n + 1) - sumfree2 a b n

/-- The period: the least `p ≥ 1` that is an eventual period of the first differences. -/
def HasPeriod (D : ℕ → ℕ) (p : ℕ) : Prop :=
  IsLeast {q : ℕ | 0 < q ∧ ∃ K, ∀ n, K ≤ n → D (n + q) = D n} p

/-- Queneau's formula for base `{1, k}`. -/
def P01 (k : ℕ) : ℕ :=
  if k % 2 = 1 ∨ k = 2 then 1 else if k = 4 then 4 else if k = 6 then 3 else k + 3

/-- Queneau's formula for base `{2, k}`. -/
def P02 (k : ℕ) : ℕ :=
  if k = 3 ∨ k = 8 then 2 else if k = 4 then 1 else
  if k % 4 = 1 then k else if k % 4 = 2 then k + 1 else if k % 4 = 3 then (3 * k + 3) / 4
  else 3 * k / 4

/-- Queneau's period formula for base `{1, k}`. -/
def Queneau1 : Prop := ∀ k : ℕ, 2 ≤ k → HasPeriod (diff2 1 k) (P01 k)

/-- Queneau's period formula for base `{2, k}`. -/
def Queneau2 : Prop := ∀ k : ℕ, 3 ≤ k → HasPeriod (diff2 2 k) (P02 k)


/-!
# Proof of `Queneau2`

Write `S` for the set of entries of the greedy strict 2-sumfree sequence with base `{2, k}`.
For each class of `k` mod 4 the set `S` is given explicitly (all bounds linear in `k`); every
`x > k` lies in `S` exactly when it is not a sum of two distinct elements of `S` (`notsum*`,
by residues mod the modulus and `omega`, and `issum*`, by explicit witnesses). Hence the
sequence is the increasing enumeration `Nat.nth` of `S` (`seq_eq_gen`, by strong induction
with the greedy rule `step`). From some point on `S` is periodic mod `M` with residue set `R`;
the period of the differences is the number of residues in `R` (`Nat.count`), and it is the
least period because no shift `0 < c < M` maps `R` into itself (`main_gen`).

* Family A, `k ≡ 1 (mod 4)`, `k ≥ 5`: `M = 3k`; `S = {2, 2k} ∪ {x ≥ k : x mod 3k ∈ R}`,
  `R = {r ≡ 2 (mod 4) : 2 ≤ r ≤ 2k - 4} ∪ {r ≡ 1 (mod 4) : k ≤ r ≤ 3k - 2}`; period `k`.
* Family B, `k ≡ 2 (mod 4)`, `k ≥ 6`: `M = 3k + 3`;
  `S = {2, k, 2k + 2} ∪ {x ≥ k + 1 : x mod M ∈ R}`,
  `R = {r ≡ 2 : 2 ≤ r ≤ 2k - 2} ∪ {r ≡ 3 : k + 1 ≤ r ≤ 3k + 1}`; period `k + 1`.
* Family C, `k ≡ 3 (mod 4)`, `k ≥ 15`: `M = 3k - 2`; below `6k + 4` the set `S` is `{2}` and
  six arithmetic progressions of difference 4, from `6k + 4` on it is periodic with
  `R = {2} ∪ {r ≡ 3 : 7 ≤ r ≤ k + 4} ∪ {r ≡ 0 : k + 5 ≤ r ≤ 2k + 2} ∪ {r ≡ 1 : 2k + 3 ≤ r ≤ 3k - 4}`;
  period `(3k + 3)/4`.
* Family D, `k ≡ 0 (mod 4)`, `k ≥ 16`: `M = 3k - 3`; the same shape with
  `R = {2} ∪ {r ≡ 1 : 9 ≤ r ≤ k + 5} ∪ {r ≡ 0 : k + 4 ≤ r ≤ 2k} ∪ {r ≡ 3 : 2k + 3 ≤ r ≤ 3k - 5}`;
  period `3k/4`.
* The remaining values `k = 3, 4, 7, 8, 11, 12` are done with fixed data and `decide`.
-/

/-! ## Generic part: the greedy rule, enumeration by `Nat.nth`, periods from residues -/

lemma step (a b n v : ℕ) (h1 : sumfree2 a b (n + 1) < v)
    (h2 : ¬ ∃ i j : Fin (n + 2), i < j ∧ sumfree2 a b i + sumfree2 a b j = v)
    (h3 : ∀ x, sumfree2 a b (n + 1) < x → x < v →
      ∃ i j : Fin (n + 2), i < j ∧ sumfree2 a b i + sumfree2 a b j = x) :
    sumfree2 a b (n + 2) = v := by
  rw [sumfree2]
  refine le_antisymm (Nat.sInf_le ⟨h1, h2⟩) (le_csInf ⟨v, h1, h2⟩ ?_)
  rintro x ⟨hx1, hx2⟩
  by_contra hlt
  exact hx2 (h3 x hx1 (by omega))

/-- An increasing enumeration of a set with the two sum properties is the greedy sequence. -/
theorem seq_eq_gen (a b : ℕ) (P : ℕ → Prop) (e : ℕ → ℕ) (hm : StrictMono e)
    (hmem : ∀ n, P (e n)) (hsurj : ∀ x, P x → ∃ n, e n = x)
    (h0 : e 0 = a) (h1 : e 1 = b)
    (hns : ∀ x y z, P x → b < x → P y → P z → y < z → y + z = x → False)
    (his : ∀ x, b < x → ¬ P x → ∃ y z, P y ∧ P z ∧ y < z ∧ y + z = x) :
    ∀ n, sumfree2 a b n = e n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    match n with
    | 0 => rw [sumfree2]; exact h0.symm
    | 1 => rw [sumfree2]; exact h1.symm
    | n + 2 =>
      have IH' : ∀ i, i < n + 2 → sumfree2 a b i = e i := fun i hi => IH i hi
      apply step
      · rw [IH' (n + 1) (by omega)]; exact hm (by omega)
      · rintro ⟨i, j, hij, hs⟩
        rw [IH' i i.isLt, IH' j j.isLt] at hs
        have hb : b < e (n + 2) := by rw [← h1]; exact hm (by omega)
        exact hns _ _ _ (hmem _) hb (hmem _) (hmem _) (hm hij) hs
      · intro x hx1 hx2
        rw [IH' (n + 1) (by omega)] at hx1
        have hnm : ¬ P x := by
          intro hP
          obtain ⟨m, rfl⟩ := hsurj x hP
          have := hm.lt_iff_lt.mp hx1
          have := hm.lt_iff_lt.mp hx2
          omega
        have hx3 : b < x := by
          have : e 1 ≤ e (n + 1) := hm.monotone (by omega)
          rw [h1] at this; omega
        obtain ⟨y, z, hy, hz, hyz, hs⟩ := his x hx3 hnm
        obtain ⟨i, rfl⟩ := hsurj y hy
        obtain ⟨j, rfl⟩ := hsurj z hz
        have hij := hm.lt_iff_lt.mp hyz
        have hj : j < n + 2 := hm.lt_iff_lt.mp (by omega)
        refine ⟨⟨i, by omega⟩, ⟨j, hj⟩, Fin.mk_lt_mk.mpr hij, ?_⟩
        simp only
        rw [IH' i (by omega), IH' j hj]
        exact hs

lemma count_zero_of (P : ℕ → Prop) [DecidablePred P] (n : ℕ) (h : ∀ i, i < n → ¬ P i) :
    Nat.count P n = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.count_succ, ih (fun i hi => h i (by omega)), if_neg (h n (by omega))]

lemma count_congr' (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (n : ℕ)
    (h : ∀ i, i < n → (P i ↔ Q i)) : Nat.count P n = Nat.count Q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, ih (fun i hi => h i (by omega))]
    by_cases hp : P n
    · rw [if_pos hp, if_pos ((h n (by omega)).mp hp)]
    · rw [if_neg hp, if_neg (fun hq => hp ((h n (by omega)).mpr hq))]

/-- Counting a band `lo ≤ r ≤ hi`, `r ≡ c (mod 4)`. -/
lemma count_band (lo hi c n : ℕ) (hc : c < 4) (hlh : lo ≤ hi + 1) :
    Nat.count (fun r => lo ≤ r ∧ r ≤ hi ∧ r % 4 = c) n + (min n lo + 3 - c) / 4 =
      (min n (hi + 1) + 3 - c) / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ]
    split_ifs with h <;> omega

lemma count_or (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred (fun i => P i ∨ Q i)] (n : ℕ) (h : ∀ i, P i → ¬ Q i) :
    Nat.count (fun i => P i ∨ Q i) n = Nat.count P n + Nat.count Q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, Nat.count_succ, ih]
    by_cases hp : P n
    · rw [if_pos (Or.inl hp), if_pos hp, if_neg (h n hp)]; omega
    · by_cases hq : Q n
      · rw [if_pos (Or.inr hq), if_pos hq, if_neg hp]; omega
      · rw [if_neg (fun h' => h'.elim hp hq), if_neg hp, if_neg hq]; omega

lemma mod_two (R M : ℕ) (h : R < 2 * M) :
    (R % M = R ∧ R < M) ∨ (R % M = R - M ∧ M ≤ R) := by
  rcases Nat.lt_or_ge R M with h1 | h1
  · left; exact ⟨Nat.mod_eq_of_lt h1, h1⟩
  · right; refine ⟨?_, h1⟩; rw [Nat.mod_eq_sub_mod h1]; exact Nat.mod_eq_of_lt (by omega)

lemma mod_small (y M : ℕ) : M ≤ y ∨ y % M = y := by
  rcases Nat.lt_or_ge y M with h | h
  · right; exact Nat.mod_eq_of_lt h
  · left; exact h

lemma mod_mid (y M : ℕ) : y < M ∨ 2 * M ≤ y ∨ y % M = y - M := by
  rcases Nat.lt_or_ge y M with h | h
  · left; exact h
  · rcases Nat.lt_or_ge y (2 * M) with h' | h'
    · right; right; rw [Nat.mod_eq_sub_mod h]; exact Nat.mod_eq_of_lt (by omega)
    · right; left; exact h'

lemma sub_mod2 (x a M : ℕ) (ha : a ≤ x) (haM : a < M) :
    (a ≤ x % M ∧ (x - a) % M = x % M - a) ∨ (x % M < a ∧ (x - a) % M = x % M + M - a) := by
  have h1 := Nat.div_add_mod x M
  rcases Nat.lt_or_ge (x % M) a with h | h
  · right
    refine ⟨h, ?_⟩
    have hq : 1 ≤ x / M := by
      rcases Nat.eq_zero_or_pos (x / M) with h0 | h0
      · rw [h0, Nat.mul_zero, Nat.zero_add] at h1; omega
      · exact h0
    have h2 : x - a = M * (x / M - 1) + (x % M + M - a) := by
      have : M * (x / M - 1) + M = M * (x / M) := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    rw [h2, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  · left
    refine ⟨h, ?_⟩
    have h2 : x - a = M * (x / M) + (x % M - a) := by omega
    rw [h2, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by have := Nat.mod_lt x (by omega : 0 < M); omega)

lemma add_mod2 (y z M : ℕ) (hM : 0 < M) :
    ((y + z) % M = y % M + z % M ∧ y % M + z % M < M) ∨
    ((y + z) % M = y % M + z % M - M ∧ M ≤ y % M + z % M) := by
  rw [Nat.add_mod]
  exact mod_two _ _ (by have := Nat.mod_lt y hM; have := Nat.mod_lt z hM; omega)

/-- The main generic statement: the period of the first differences, from the set of entries. -/
theorem main_gen (a b M p L : ℕ) (T Rm : ℕ → Prop) [DecidablePred T] [DecidablePred Rm]
    (hab : a < b) (hTa : T a) (hTb : T b) (hlow : ∀ x, x < b → T x → x = a)
    (hns : ∀ x y z, T x → b < x → T y → T z → y < z → y + z = x → False)
    (his : ∀ x, b < x → ¬ T x → ∃ y z, T y ∧ T z ∧ y ≠ z ∧ y + z = x)
    (hM : 1 < M) (hT : ∀ x, L ≤ x → (T x ↔ Rm (x % M)))
    (hcnt : Nat.count Rm M = p)
    (hmin : ∀ c, 0 < c → c < M → ∃ r, r < M ∧ Rm r ∧ ¬ Rm ((r + c) % M)) :
    HasPeriod (diff2 a b) p := by
  obtain ⟨r1, hr1M, hr1, -⟩ := hmin 1 (by omega) hM
  have hp : 0 < p := by
    rw [← hcnt]; have := Nat.count_strict_mono hr1 hr1M; omega
  have hTper : ∀ j, L ≤ M * j + r1 → T (M * j + r1) := by
    intro j hj
    rw [hT _ hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1M]; exact hr1
  have hinf : (Set.ofPred T).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro y
    have := Nat.le_mul_of_pos_left (y + L + 1) (by omega : 0 < M)
    exact ⟨M * (y + L + 1) + r1, hTper _ (by omega), by omega⟩
  have hm := Nat.nth_strictMono hinf
  have his' : ∀ x, b < x → ¬ T x → ∃ y z, T y ∧ T z ∧ y < z ∧ y + z = x := by
    intro x hx hnx
    obtain ⟨y, z, hy, hz, hyz, hs⟩ := his x hx hnx
    rcases Nat.lt_or_gt_of_ne hyz with h | h
    · exact ⟨y, z, hy, hz, h, hs⟩
    · exact ⟨z, y, hz, hy, h, by omega⟩
  have hca : Nat.count T a = 0 := count_zero_of T a (fun i hi hTi => by
    have := hlow i (by omega) hTi; omega)
  have hcb : Nat.count T b = 1 := by
    rw [show b = (a + 1) + (b - a - 1) by omega, Nat.count_add, Nat.count_succ, hca, if_pos hTa,
      count_zero_of _ _ (fun i hi hTi => by have := hlow _ (by omega) hTi; omega)]
  have h0 : Nat.nth T 0 = a := by rw [← hca]; exact Nat.nth_count hTa
  have h1 : Nat.nth T 1 = b := by rw [← hcb]; exact Nat.nth_count hTb
  have hseq := seq_eq_gen a b T (Nat.nth T) hm (Nat.nth_mem_of_infinite hinf)
    (fun x hx => ⟨Nat.count T x, Nat.nth_count hx⟩) h0 h1 hns his'
  have hD : ∀ n, diff2 a b n = Nat.nth T (n + 1) - Nat.nth T n := by
    intro n; unfold diff2; rw [hseq, hseq]
  have hML : L ≤ M * L := Nat.le_mul_of_pos_left L (by omega)
  have base : Nat.count T (M * L + M) = Nat.count T (M * L) + p := by
    rw [Nat.count_add, ← hcnt]
    congr 1
    apply count_congr'
    intro i hi
    rw [hT _ (by omega), Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have stp : ∀ w, L ≤ w → Nat.count T (w + 1 + M) + Nat.count T w =
      Nat.count T (w + M) + Nat.count T (w + 1) := by
    intro w hw
    rw [show w + 1 + M = (w + M) + 1 by ring, Nat.count_succ, Nat.count_succ]
    have e : T (w + M) ↔ T w := by rw [hT _ (by omega), hT _ hw, Nat.add_mod_right]
    by_cases h : T w
    · rw [if_pos (e.mpr h), if_pos h]; omega
    · rw [if_neg (fun h' => h (e.mp h')), if_neg h]; omega
  have hd : ∀ d, Nat.count T (L + d + M) + Nat.count T L =
      Nat.count T (L + M) + Nat.count T (L + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have := stp (L + d) (by omega)
      rw [show L + (d + 1) = L + d + 1 by ring]
      omega
  have hcntT : ∀ w, L ≤ w → Nat.count T (w + M) = Nat.count T w + p := by
    intro w hw
    have e1 := hd (w - L)
    have e2 := hd (M * L - L)
    rw [show L + (w - L) = w by omega] at e1
    rw [show L + (M * L - L) = M * L by omega] at e2
    omega
  have hshift : ∀ n, Nat.count T L ≤ n → Nat.nth T (n + p) = Nat.nth T n + M := by
    intro n hn
    have hTy : T (Nat.nth T n) := Nat.nth_mem_of_infinite hinf n
    have hcy : Nat.count T (Nat.nth T n) = n := Nat.count_nth_of_infinite hinf n
    have hyL : L ≤ Nat.nth T n := by
      by_contra hlt
      have := Nat.count_strict_mono hTy (show Nat.nth T n < L by omega)
      omega
    have hTyM : T (Nat.nth T n + M) := by
      rw [hT _ (by omega), Nat.add_mod_right, ← hT _ hyL]; exact hTy
    rw [← Nat.nth_count hTyM, hcntT _ hyL, hcy]
  have hper : ∀ n, Nat.count T L ≤ n → diff2 a b (n + p) = diff2 a b n := by
    intro n hn
    rw [hD, hD, show n + p + 1 = n + 1 + p by ring, hshift _ (by omega), hshift _ hn]
    omega
  refine ⟨⟨hp, Nat.count T L, hper⟩, ?_⟩
  rintro q ⟨hq, K, hK⟩
  by_contra hlt0
  have hlt : q < p := Nat.lt_of_not_le hlt0
  have hgap : ∀ d, Nat.nth T (max K (Nat.count T L) + d + q) - Nat.nth T (max K (Nat.count T L) + d)
      = Nat.nth T (max K (Nat.count T L) + q) - Nat.nth T (max K (Nat.count T L)) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have h := hK (max K (Nat.count T L) + d) (by omega)
      rw [hD, hD] at h
      have m1 := hm (show max K (Nat.count T L) + d < max K (Nat.count T L) + d + 1 by omega)
      have m2 := hm (show max K (Nat.count T L) + d + q < max K (Nat.count T L) + d + q + 1 by omega)
      have m3 := hm (show max K (Nat.count T L) + d < max K (Nat.count T L) + d + q by omega)
      rw [show max K (Nat.count T L) + (d + 1) + q = max K (Nat.count T L) + d + q + 1 by ring,
        show max K (Nat.count T L) + (d + 1) = max K (Nat.count T L) + d + 1 by ring]
      omega
  have hc1 := hm (show max K (Nat.count T L) < max K (Nat.count T L) + q by omega)
  have hc2 := hm (show max K (Nat.count T L) + q < max K (Nat.count T L) + p by omega)
  rw [hshift _ (by omega)] at hc2
  obtain ⟨r, hrM, hr, hnr⟩ := hmin (Nat.nth T (max K (Nat.count T L) + q) -
    Nat.nth T (max K (Nat.count T L))) (by omega) (by omega)
  have hyL : L ≤ Nat.nth T (max K (Nat.count T L)) := by
    by_contra hlt'
    have := Nat.count_strict_mono (Nat.nth_mem_of_infinite hinf (max K (Nat.count T L)))
      (show Nat.nth T (max K (Nat.count T L)) < L by omega)
    rw [Nat.count_nth_of_infinite hinf] at this
    omega
  have hxL : Nat.nth T (max K (Nat.count T L)) + 1 ≤ M * (Nat.nth T (max K (Nat.count T L)) + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hTx : T (M * (Nat.nth T (max K (Nat.count T L)) + 1) + r) := by
    rw [hT _ (by omega), Nat.mul_add_mod, Nat.mod_eq_of_lt hrM]; exact hr
  have hnx := Nat.nth_count hTx
  have hge : max K (Nat.count T L) ≤ Nat.count T (M * (Nat.nth T (max K (Nat.count T L)) + 1) + r) := by
    by_contra hlt'
    have := hm (show Nat.count T (M * (Nat.nth T (max K (Nat.count T L)) + 1) + r) <
      max K (Nat.count T L) by omega)
    rw [hnx] at this
    omega
  have hg := hgap (Nat.count T (M * (Nat.nth T (max K (Nat.count T L)) + 1) + r) - max K (Nat.count T L))
  rw [show max K (Nat.count T L) + (Nat.count T (M * (Nat.nth T (max K (Nat.count T L)) + 1) + r) -
    max K (Nat.count T L)) = Nat.count T (M * (Nat.nth T (max K (Nat.count T L)) + 1) + r) by omega,
    hnx] at hg
  have hm4 := hm (show Nat.count T (M * (Nat.nth T (max K (Nat.count T L)) + 1) + r) <
    Nat.count T (M * (Nat.nth T (max K (Nat.count T L)) + 1) + r) + q by omega)
  rw [hnx] at hm4
  have hT2 := Nat.nth_mem_of_infinite hinf
    (Nat.count T (M * (Nat.nth T (max K (Nat.count T L)) + 1) + r) + q)
  rw [hT _ (by omega)] at hT2
  apply hnr
  rw [show Nat.nth T (Nat.count T (M * (Nat.nth T (max K (Nat.count T L)) + 1) + r) + q) =
    M * (Nat.nth T (max K (Nat.count T L)) + 1) + (r + (Nat.nth T (max K (Nat.count T L) + q) -
      Nat.nth T (max K (Nat.count T L)))) by omega, Nat.mul_add_mod] at hT2
  exact hT2

lemma mod_at (y M j : ℕ) : y < M * j ∨ M * (j + 1) ≤ y ∨ y % M = y - M * j := by
  rcases Nat.lt_or_ge y (M * j) with h | h
  · left; exact h
  · rcases Nat.lt_or_ge y (M * (j + 1)) with h' | h'
    · right; right
      have e : M * (j + 1) = M * j + M := Nat.mul_succ M j
      obtain ⟨d, rfl⟩ : ∃ d, y = M * j + d := ⟨y - M * j, by omega⟩
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    · right; left; exact h'

/-! ## Family A: `k ≡ 1 (mod 4)`, `k ≥ 5`; period `k`, modulus `3k` -/

/-- Residues mod `3k` of the entries above `2k`. -/
abbrev RA (k r : ℕ) : Prop :=
  (2 ≤ r ∧ r ≤ 2 * k - 4 ∧ r % 4 = 2) ∨ (k ≤ r ∧ r ≤ 3 * k - 2 ∧ r % 4 = 1)

/-- The entries of `S_{2,k}` for `k ≡ 1 (mod 4)`. -/
abbrev memA (k x : ℕ) : Prop := x = 2 ∨ x = 2 * k ∨ (k ≤ x ∧ RA k (x % (3 * k)))

lemma notsumA (k x y z : ℕ) (hk : k % 4 = 1) (hk5 : 5 ≤ k) (hx : memA k x) (hkx : k < x)
    (hy : memA k y) (hz : memA k z) (hyz : y < z) (hs : y + z = x) : False := by
  have hM : 0 < 3 * k := by omega
  have e := add_mod2 y z (3 * k) hM
  rw [hs] at e
  have fy := mod_small y (3 * k)
  have fz := mod_small z (3 * k)
  have fx := mod_small x (3 * k)
  have := Nat.mod_lt x hM
  have := Nat.mod_lt y hM
  have := Nat.mod_lt z hM
  unfold memA RA at hx hy hz
  omega

lemma issumA (k x : ℕ) (hk : k % 4 = 1) (hk5 : 5 ≤ k) (hkx : k < x) (hx : ¬ memA k x) :
    ∃ y z, memA k y ∧ memA k z ∧ y ≠ z ∧ y + z = x := by
  have hM : 0 < 3 * k := by omega
  have hr := Nat.mod_lt x hM
  have fx := mod_small x (3 * k)
  have fx2 := mod_mid x (3 * k)
  have m1 : (k + 1) % (3 * k) = k + 1 := Nat.mod_eq_of_lt (by omega)
  have m2 : k % (3 * k) = k := Nat.mod_eq_of_lt (by omega)
  have m3 : (2 * k) % (3 * k) = 2 * k := Nat.mod_eq_of_lt (by omega)
  unfold memA RA at hx
  rcases (by omega : x ≤ 2 * k + 2 ∨ (2 * k + 2 < x ∧ x % (3 * k) % 4 = 0) ∨
      (2 * k + 2 < x ∧ x % (3 * k) % 4 = 1) ∨ (2 * k + 2 < x ∧ 2 ≤ x % (3 * k) % 4))
    with h | h | h | h
  · have e := sub_mod2 x 2 (3 * k) (by omega) (by omega)
    exact ⟨2, x - 2, by unfold memA RA; omega, by unfold memA RA; omega, by omega, by omega⟩
  · have e := sub_mod2 x (k + 1) (3 * k) (by omega) (by omega)
    exact ⟨k + 1, x - (k + 1), by unfold memA RA; omega, by unfold memA RA; omega, by omega,
      by omega⟩
  · have e := sub_mod2 x (2 * k) (3 * k) (by omega) (by omega)
    exact ⟨2 * k, x - 2 * k, by unfold memA RA; omega, by unfold memA RA; omega, by omega,
      by omega⟩
  · have e := sub_mod2 x k (3 * k) (by omega) (by omega)
    exact ⟨k, x - k, by unfold memA RA; omega, by unfold memA RA; omega, by omega, by omega⟩

lemma countA (k : ℕ) (hk : k % 4 = 1) (hk5 : 5 ≤ k) : Nat.count (RA k) (3 * k) = k := by
  unfold RA
  rw [count_or _ _ _ (fun i h1 h2 => by omega)]
  have h1 := count_band 2 (2 * k - 4) 2 (3 * k) (by omega) (by omega)
  have h2 := count_band k (3 * k - 2) 1 (3 * k) (by omega) (by omega)
  omega

lemma minA (k : ℕ) (hk : k % 4 = 1) (hk5 : 5 ≤ k) (c : ℕ) (hc : 0 < c) (hcM : c < 3 * k) :
    ∃ r, r < 3 * k ∧ RA k r ∧ ¬ RA k ((r + c) % (3 * k)) := by
  rcases (by omega : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3) with h | h | h | h
  · have := mod_two (2 * k - 4 + c) (3 * k) (by omega)
    exact ⟨2 * k - 4, by omega, by unfold RA; omega, by unfold RA; omega⟩
  · have := mod_two (2 + c) (3 * k) (by omega)
    exact ⟨2, by omega, by unfold RA; omega, by unfold RA; omega⟩
  · have := mod_two (2 + c) (3 * k) (by omega)
    exact ⟨2, by omega, by unfold RA; omega, by unfold RA; omega⟩
  · have := mod_two (k + c) (3 * k) (by omega)
    exact ⟨k, by omega, by unfold RA; omega, by unfold RA; omega⟩

theorem familyA (k : ℕ) (hk : k % 4 = 1) (hk5 : 5 ≤ k) : HasPeriod (diff2 2 k) k := by
  have hM : 0 < 3 * k := by omega
  have m2 : k % (3 * k) = k := Nat.mod_eq_of_lt (by omega)
  refine main_gen 2 k (3 * k) k (2 * k + 1) (memA k) (RA k) (by omega)
    (by unfold memA; omega) (by unfold memA RA; omega) ?_
    (fun x y z hx hkx hy hz hyz hs => notsumA k x y z hk hk5 hx hkx hy hz hyz hs)
    (fun x hkx hx => issumA k x hk hk5 hkx hx) (by omega) ?_ (countA k hk hk5)
    (fun c hc hcM => minA k hk hk5 c hc hcM)
  · intro x hx h; unfold memA at h; omega
  · intro x hx
    unfold memA
    constructor
    · rintro (h | h | ⟨-, h⟩)
      · omega
      · omega
      · exact h
    · intro h; exact Or.inr (Or.inr ⟨by omega, h⟩)

/-! ## Family B: `k ≡ 2 (mod 4)`, `k ≥ 6`; period `k + 1`, modulus `3k + 3` -/

/-- Residues mod `3k + 3` of the entries above `2k + 2`. -/
abbrev RB (k r : ℕ) : Prop :=
  (2 ≤ r ∧ r ≤ 2 * k - 2 ∧ r % 4 = 2) ∨ (k + 1 ≤ r ∧ r ≤ 3 * k + 1 ∧ r % 4 = 3)

/-- The entries of `S_{2,k}` for `k ≡ 2 (mod 4)`. -/
abbrev memB (k x : ℕ) : Prop :=
  x = 2 ∨ x = k ∨ x = 2 * k + 2 ∨ (k + 1 ≤ x ∧ RB k (x % (3 * k + 3)))

lemma notsumB (k x y z : ℕ) (hk : k % 4 = 2) (hk6 : 6 ≤ k) (hx : memB k x) (hkx : k < x)
    (hy : memB k y) (hz : memB k z) (hyz : y < z) (hs : y + z = x) : False := by
  have hM : 0 < 3 * k + 3 := by omega
  have e := add_mod2 y z (3 * k + 3) hM
  rw [hs] at e
  have fy := mod_small y (3 * k + 3)
  have fz := mod_small z (3 * k + 3)
  have fx := mod_small x (3 * k + 3)
  have := Nat.mod_lt x hM
  have := Nat.mod_lt y hM
  have := Nat.mod_lt z hM
  unfold memB RB at hx hy hz
  omega

lemma issumB (k x : ℕ) (hk : k % 4 = 2) (hk6 : 6 ≤ k) (hkx : k < x) (hx : ¬ memB k x) :
    ∃ y z, memB k y ∧ memB k z ∧ y ≠ z ∧ y + z = x := by
  have hM : 0 < 3 * k + 3 := by omega
  have hr := Nat.mod_lt x hM
  have fx := mod_small x (3 * k + 3)
  have fx2 := mod_mid x (3 * k + 3)
  have m1 : (k + 1) % (3 * k + 3) = k + 1 := Nat.mod_eq_of_lt (by omega)
  have m2 : (k + 4) % (3 * k + 3) = k + 4 := Nat.mod_eq_of_lt (by omega)
  have m3 : (k + 8) % (3 * k + 3) = k + 8 := Nat.mod_eq_of_lt (by omega)
  have m4 : (2 * k + 2) % (3 * k + 3) = 2 * k + 2 := Nat.mod_eq_of_lt (by omega)
  unfold memB RB at hx
  rcases (by omega : x ≤ 2 * k + 4 ∨ x = 2 * k + 8 ∨
      (2 * k + 4 < x ∧ x ≠ 2 * k + 8 ∧ x % (3 * k + 3) % 4 = 0) ∨
      (2 * k + 4 < x ∧ x ≠ 2 * k + 8 ∧ x % (3 * k + 3) % 4 = 3) ∨
      (2 * k + 4 < x ∧ x ≠ 2 * k + 8 ∧ (x % (3 * k + 3) % 4 = 1 ∨ x % (3 * k + 3) % 4 = 2)))
    with h | h | h | h | h
  · have e := sub_mod2 x 2 (3 * k + 3) (by omega) (by omega)
    exact ⟨2, x - 2, by unfold memB RB; omega, by unfold memB RB; omega, by omega, by omega⟩
  · exact ⟨k, k + 8, by unfold memB RB; omega, by unfold memB RB; omega, by omega, by omega⟩
  · have e := sub_mod2 x (k + 4) (3 * k + 3) (by omega) (by omega)
    exact ⟨k + 4, x - (k + 4), by unfold memB RB; omega, by unfold memB RB; omega, by omega,
      by omega⟩
  · have e := sub_mod2 x (2 * k + 2) (3 * k + 3) (by omega) (by omega)
    exact ⟨2 * k + 2, x - (2 * k + 2), by unfold memB RB; omega, by unfold memB RB; omega,
      by omega, by omega⟩
  · have e := sub_mod2 x (k + 1) (3 * k + 3) (by omega) (by omega)
    exact ⟨k + 1, x - (k + 1), by unfold memB RB; omega, by unfold memB RB; omega, by omega,
      by omega⟩

lemma countB (k : ℕ) (hk : k % 4 = 2) (hk6 : 6 ≤ k) :
    Nat.count (RB k) (3 * k + 3) = k + 1 := by
  unfold RB
  rw [count_or _ _ _ (fun i h1 h2 => by omega)]
  have h1 := count_band 2 (2 * k - 2) 2 (3 * k + 3) (by omega) (by omega)
  have h2 := count_band (k + 1) (3 * k + 1) 3 (3 * k + 3) (by omega) (by omega)
  omega

lemma minB (k : ℕ) (hk : k % 4 = 2) (hk6 : 6 ≤ k) (c : ℕ) (hc : 0 < c) (hcM : c < 3 * k + 3) :
    ∃ r, r < 3 * k + 3 ∧ RB k r ∧ ¬ RB k ((r + c) % (3 * k + 3)) := by
  rcases (by omega : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3) with h | h | h | h
  · have := mod_two (2 * k - 2 + c) (3 * k + 3) (by omega)
    exact ⟨2 * k - 2, by omega, by unfold RB; omega, by unfold RB; omega⟩
  · have := mod_two (k + 1 + c) (3 * k + 3) (by omega)
    exact ⟨k + 1, by omega, by unfold RB; omega, by unfold RB; omega⟩
  · have := mod_two (2 + c) (3 * k + 3) (by omega)
    exact ⟨2, by omega, by unfold RB; omega, by unfold RB; omega⟩
  · have := mod_two (2 + c) (3 * k + 3) (by omega)
    exact ⟨2, by omega, by unfold RB; omega, by unfold RB; omega⟩

theorem familyB (k : ℕ) (hk : k % 4 = 2) (hk6 : 6 ≤ k) : HasPeriod (diff2 2 k) (k + 1) := by
  refine main_gen 2 k (3 * k + 3) (k + 1) (2 * k + 3) (memB k) (RB k) (by omega)
    (by unfold memB; omega) (by unfold memB; omega) ?_
    (fun x y z hx hkx hy hz hyz hs => notsumB k x y z hk hk6 hx hkx hy hz hyz hs)
    (fun x hkx hx => issumB k x hk hk6 hkx hx) (by omega) ?_ (countB k hk hk6)
    (fun c hc hcM => minB k hk hk6 c hc hcM)
  · intro x hx h; unfold memB at h; omega
  · intro x hx
    unfold memB
    constructor
    · rintro (h | h | h | ⟨-, h⟩)
      · omega
      · omega
      · omega
      · exact h
    · intro h; exact Or.inr (Or.inr (Or.inr ⟨by omega, h⟩))
/-! ## Family C: `k ≡ 3 (mod 4)`, `k ≥ 15`; period `(3k + 3)/4`, modulus `3k - 2` -/

/-- Residues mod `3 * k - 2` of the entries from `6 * k + 4` on. -/
abbrev RC (k r : ℕ) : Prop :=
  (2 ≤ r ∧ r ≤ 2 ∧ r % 4 = 2) ∨
    (7 ≤ r ∧ r ≤ k + 4 ∧ r % 4 = 3) ∨
    (k + 5 ≤ r ∧ r ≤ 2 * k + 2 ∧ r % 4 = 0) ∨
    (2 * k + 3 ≤ r ∧ r ≤ 3 * k - 4 ∧ r % 4 = 1)

/-- The entries of `S_{2,k}` below `6 * k + 4`. -/
abbrev finC (k x : ℕ) : Prop :=
  x = 2 ∨
    (k ≤ x ∧ x ≤ 2 * k - 3 ∧ x % 4 = 3) ∨
    (k + 1 ≤ x ∧ x ≤ 2 * k + 2 ∧ x % 4 = 0) ∨
    (2 * k + 3 ≤ x ∧ x ≤ 3 * k ∧ x % 4 = 1) ∨
    (4 * k - 6 ≤ x ∧ x ≤ 4 * k + 6 ∧ x % 4 = 2) ∨
    (4 * k + 3 ≤ x ∧ x ≤ 5 * k ∧ x % 4 = 3) ∨
    (5 * k + 1 ≤ x ∧ x ≤ 6 * k - 2 ∧ x % 4 = 0)

/-- The entries of `S_{2,k}`. -/
abbrev memC (k x : ℕ) : Prop := finC k x ∨ (6 * k + 4 ≤ x ∧ RC k (x % (3 * k - 2)))

lemma nsC1 (k x y z : ℕ) (hk : k % 4 = 3) (hk0 : 15 ≤ k) (hx : finC k x) (hkx : k < x)
    (hy : finC k y) (hz : finC k z) (hyz : y < z) (hs : y + z = x) : False := by
  unfold finC at hx hy hz
  rcases hz with h | h | h | h | h | h | h <;> rcases hy with h' | h' | h' | h' | h' | h' | h' <;> omega

lemma nsC2 (k x y z : ℕ) (hk : k % 4 = 3) (hk0 : 15 ≤ k) (hxL : 6 * k + 4 ≤ x) (hxR : RC k (x % (3 * k - 2)))
    (hy : finC k y) (hz : finC k z) (hyz : y < z) (hs : y + z = x) : False := by
  have h2 := mod_at x (3 * k - 2) 2
  have h3 := mod_at x (3 * k - 2) 3
  have h4 := mod_at x (3 * k - 2) 4
  unfold finC at hy hz
  unfold RC at hxR
  rcases hz with h | h | h | h | h | h | h <;> rcases hy with h' | h' | h' | h' | h' | h' | h' <;> omega

lemma nsC3 (k x y z : ℕ) (hk : k % 4 = 3) (hk0 : 15 ≤ k) (hxR : RC k (x % (3 * k - 2)))
    (hy : finC k y) (hzR : RC k (z % (3 * k - 2))) (hs : y + z = x) : False := by
  have hM : 0 < 3 * k - 2 := by omega
  have e := add_mod2 y z (3 * k - 2) hM
  rw [hs] at e
  have hzr := Nat.mod_lt z hM
  have h0 := mod_at y (3 * k - 2) 0
  have h1 := mod_at y (3 * k - 2) 1
  have h2 := mod_at y (3 * k - 2) 2
  unfold finC at hy
  unfold RC at hxR hzR
  rcases hy with h' | h' | h' | h' | h' | h' | h' <;> rcases hzR with h | h | h | h <;> omega

lemma nsC4 (k x y z : ℕ) (hk : k % 4 = 3) (hk0 : 15 ≤ k) (hxR : RC k (x % (3 * k - 2)))
    (hyR : RC k (y % (3 * k - 2))) (hzR : RC k (z % (3 * k - 2))) (hs : y + z = x) : False := by
  have hM : 0 < 3 * k - 2 := by omega
  have e := add_mod2 y z (3 * k - 2) hM
  rw [hs] at e
  have hzr := Nat.mod_lt z hM
  have hyr := Nat.mod_lt y hM
  unfold RC at hxR hyR hzR
  rcases hyR with h' | h' | h' | h' <;> rcases hzR with h | h | h | h <;> omega

lemma notsumC (k x y z : ℕ) (hk : k % 4 = 3) (hk0 : 15 ≤ k) (hx : memC k x) (hkx : k < x)
    (hy : memC k y) (hz : memC k z) (hyz : y < z) (hs : y + z = x) : False := by
  have hfin : ∀ w, finC k w → w < 6 * k + 4 := by intro w hw; unfold finC at hw; omega
  rcases hz with hz | ⟨hzL, hzR⟩
  · have hy' : finC k y := by
      rcases hy with hy | ⟨h1, -⟩
      · exact hy
      · have := hfin z hz; omega
    rcases hx with hx | ⟨hxL, hxR⟩
    · exact nsC1 k x y z hk hk0 hx hkx hy' hz hyz hs
    · exact nsC2 k x y z hk hk0 hxL hxR hy' hz hyz hs
  · have hx' : RC k (x % (3 * k - 2)) := by
      rcases hx with hx | ⟨-, h⟩
      · have := hfin x hx; omega
      · exact h
    rcases hy with hy | ⟨hyL, hyR⟩
    · exact nsC3 k x y z hk hk0 hx' hy hzR hs
    · exact nsC4 k x y z hk hk0 hx' hyR hzR hs

set_option maxHeartbeats 20000000 in
lemma issumC (k x : ℕ) (hk : k % 4 = 3) (hk0 : 15 ≤ k) (hkx : k < x) (hx : ¬ memC k x) :
    ∃ y z, memC k y ∧ memC k z ∧ y ≠ z ∧ y + z = x := by
  have hM : 0 < 3 * k - 2 := by omega
  have hxr := Nat.mod_lt x hM
  have hx2 := mod_at x (3 * k - 2) 2
  have hx3 := mod_at x (3 * k - 2) 3
  rcases (by omega : x < 9 * k ∨ 9 * k ≤ x) with hxb | hxb
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with hc | hc | hc | hc
    · rcases (by omega : x ≤ 2 * k + 2 ∨
          (2 * k + 2 < x ∧ x ≤ 3 * k + 3) ∨
          (3 * k + 3 < x ∧ x ≤ 4 * k + 4) ∨
          (4 * k + 4 < x ∧ x ≤ 5 * k - 3) ∨
          (5 * k - 3 < x ∧ x ≤ 6 * k - 2) ∨
          (6 * k - 2 < x ∧ x ≤ 7 * k + 3) ∨
          (7 * k + 3 < x ∧ x ≤ 8 * k + 4) ∨
          8 * k + 4 < x) with h | h | h | h | h | h | h | h
      · exact absurd (Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))) hx
      · exact ⟨k + 1, x - (k + 1), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), by omega, by omega⟩
      · exact ⟨k + 4, x - (k + 4), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))), by omega, by omega⟩
      · exact ⟨2 * k - 3, x - (2 * k - 3), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))), by omega, by omega⟩
      · exact absurd (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩)))))))) hx
      · exact ⟨5 * k + 1, x - (5 * k + 1), Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩))))))), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), by omega, by omega⟩
      · have ha := mod_at (6 * k + 7) (3 * k - 2) 2
        exact ⟨6 * k + 7, x - (6 * k + 7), Or.inr ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩, Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), by omega, by omega⟩
      · have hb := mod_at (x - (2 * k - 3)) (3 * k - 2) 2
        exact ⟨2 * k - 3, x - (2 * k - 3), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inr ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩, by omega, by omega⟩
    · rcases (by omega : x ≤ 2 * k - 1 ∨
          (2 * k - 1 < x ∧ x ≤ 3 * k) ∨
          (3 * k < x ∧ x ≤ 4 * k + 5) ∨
          (4 * k + 5 < x ∧ x ≤ 5 * k + 2) ∨
          (5 * k + 2 < x ∧ x ≤ 6 * k + 3) ∨
          (6 * k + 3 < x ∧ x ≤ 7 * k) ∨
          (7 * k < x ∧ x ≤ 8 * k + 1) ∨
          8 * k + 1 < x) with h | h | h | h | h | h | h | h
      · exact ⟨2, x - (2), Or.inl (Or.inl (by omega)), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), by omega, by omega⟩
      · exact absurd (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))))) hx
      · exact ⟨2 * k + 3, x - (2 * k + 3), Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), by omega, by omega⟩
      · exact ⟨2, x - (2), Or.inl (Or.inl (by omega)), Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))))), by omega, by omega⟩
      · exact ⟨4 * k + 6, x - (4 * k + 6), Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))))), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), by omega, by omega⟩
      · exact absurd (Or.inr ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩) hx
      · exact ⟨2 * k + 3, x - (2 * k + 3), Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))), Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩))))))), by omega, by omega⟩
      · have hb := mod_at (x - (k)) (3 * k - 2) 2
        exact ⟨k, x - (k), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩, by omega, by omega⟩
    · rcases (by omega : x ≤ 2 * k + 4 ∨
          (2 * k + 4 < x ∧ x ≤ 3 * k - 3) ∨
          (3 * k - 3 < x ∧ x ≤ 4 * k - 10) ∨
          (4 * k - 10 < x ∧ x ≤ 4 * k + 6) ∨
          (4 * k + 6 < x ∧ x ≤ 5 * k + 3) ∨
          (5 * k + 3 < x ∧ x ≤ 6 * k + 8) ∨
          (6 * k + 8 < x ∧ x ≤ 7 * k - 3) ∨
          (7 * k - 3 < x ∧ x ≤ 8 * k - 2) ∨
          8 * k - 2 < x) with h | h | h | h | h | h | h | h | h
      · exact ⟨2, x - (2), Or.inl (Or.inl (by omega)), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), by omega, by omega⟩
      · exact ⟨k, x - (k), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), by omega, by omega⟩
      · exact ⟨2 * k - 3, x - (2 * k - 3), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), by omega, by omega⟩
      · exact absurd (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))))) hx
      · exact ⟨2 * k + 3, x - (2 * k + 3), Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))), Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))), by omega, by omega⟩
      · exact ⟨4 * k + 6, x - (4 * k + 6), Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))))), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), by omega, by omega⟩
      · exact ⟨2 * k - 3, x - (2 * k - 3), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))))), by omega, by omega⟩
      · exact absurd (Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩) hx
      · have hb := mod_at (x - (k + 1)) (3 * k - 2) 2
        exact ⟨k + 1, x - (k + 1), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩, by omega, by omega⟩
    · rcases (by omega : x ≤ 2 * k - 3 ∨
          (2 * k - 3 < x ∧ x ≤ 3 * k + 2) ∨
          (3 * k + 2 < x ∧ x ≤ 4 * k - 1) ∨
          (4 * k - 1 < x ∧ x ≤ 5 * k) ∨
          (5 * k < x ∧ x ≤ 6 * k + 5) ∨
          (6 * k + 5 < x ∧ x ≤ 7 * k + 6) ∨
          (7 * k + 6 < x ∧ x ≤ 8 * k - 5) ∨
          (8 * k - 5 < x ∧ x ≤ 9 * k - 8) ∨
          9 * k - 8 < x) with h | h | h | h | h | h | h | h | h
      · exact absurd (Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))) hx
      · exact ⟨k, x - (k), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), by omega, by omega⟩
      · exact ⟨2 * k + 2, x - (2 * k + 2), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), by omega, by omega⟩
      · exact absurd (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))))))) hx
      · exact ⟨4 * k + 3, x - (4 * k + 3), Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))))), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), by omega, by omega⟩
      · exact ⟨k + 8, x - (k + 8), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩))))))), by omega, by omega⟩
      · exact ⟨2 * k - 3, x - (2 * k - 3), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩))))))), by omega, by omega⟩
      · exact absurd (Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩)))⟩) hx
      · exact absurd (Or.inr ⟨by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩) hx
  · rcases (by omega : x % (3 * k - 2) % 4 = 0 ∨ x % (3 * k - 2) % 4 = 1 ∨ x % (3 * k - 2) % 4 = 2 ∨ x % (3 * k - 2) % 4 = 3) with hc | hc | hc | hc
    · rcases (by omega : x % (3 * k - 2) ≤ k - 3 ∨
          (k - 3 < x % (3 * k - 2) ∧ x % (3 * k - 2) ≤ k + 1) ∨
          (k + 1 < x % (3 * k - 2) ∧ x % (3 * k - 2) ≤ 2 * k + 2) ∨
          2 * k + 2 < x % (3 * k - 2)) with h | h | h | h
      · have e := sub_mod2 x (2 * k - 7) (3 * k - 2) (by omega) (by omega)
        exact ⟨2 * k - 7, x - (2 * k - 7), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩, by omega, by omega⟩
      · have e := sub_mod2 x (2 * k - 3) (3 * k - 2) (by omega) (by omega)
        exact ⟨2 * k - 3, x - (2 * k - 3), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩, by omega, by omega⟩
      · exact absurd (Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩) hx
      · have e := sub_mod2 x (k + 1) (3 * k - 2) (by omega) (by omega)
        exact ⟨k + 1, x - (k + 1), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩, by omega, by omega⟩
    · rcases (by omega : x % (3 * k - 2) ≤ k - 2 ∨
          (k - 2 < x % (3 * k - 2) ∧ x % (3 * k - 2) ≤ 2 * k - 5) ∨
          (2 * k - 5 < x % (3 * k - 2) ∧ x % (3 * k - 2) ≤ 2 * k - 1) ∨
          2 * k - 1 < x % (3 * k - 2)) with h | h | h | h
      · have e := sub_mod2 x (2 * k - 6) (3 * k - 2) (by omega) (by omega)
        exact ⟨2 * k - 6, x - (2 * k - 6), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩, by omega, by omega⟩
      · have e := sub_mod2 x (2 * k - 3) (3 * k - 2) (by omega) (by omega)
        exact ⟨2 * k - 3, x - (2 * k - 3), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩)))⟩, by omega, by omega⟩
      · have e := sub_mod2 x (2 * k - 3) (3 * k - 2) (by omega) (by omega)
        exact ⟨2 * k - 3, x - (2 * k - 3), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inr ⟨by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩, by omega, by omega⟩
      · exact absurd (Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩)))⟩) hx
    · rcases (by omega : x % (3 * k - 2) ≤ 2 ∨
          (2 < x % (3 * k - 2) ∧ x % (3 * k - 2) ≤ k - 1) ∨
          (k - 1 < x % (3 * k - 2) ∧ x % (3 * k - 2) ≤ 2 * k) ∨
          2 * k < x % (3 * k - 2)) with h | h | h | h
      · exact absurd (Or.inr ⟨by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩) hx
      · have e := sub_mod2 x (k + 1) (3 * k - 2) (by omega) (by omega)
        exact ⟨k + 1, x - (k + 1), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩)))⟩, by omega, by omega⟩
      · have e := sub_mod2 x (3 * k - 4) (3 * k - 2) (by omega) (by omega)
        exact ⟨3 * k - 4, x - (3 * k - 4), Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩, by omega, by omega⟩
      · have e := sub_mod2 x (2 * k - 3) (3 * k - 2) (by omega) (by omega)
        exact ⟨2 * k - 3, x - (2 * k - 3), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inr ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩, by omega, by omega⟩
    · rcases (by omega : x % (3 * k - 2) ≤ 3 ∨
          (3 < x % (3 * k - 2) ∧ x % (3 * k - 2) ≤ k + 4) ∨
          (k + 4 < x % (3 * k - 2) ∧ x % (3 * k - 2) ≤ 2 * k + 5) ∨
          2 * k + 5 < x % (3 * k - 2)) with h | h | h | h
      · have e := sub_mod2 x (2 * k - 3) (3 * k - 2) (by omega) (by omega)
        exact ⟨2 * k - 3, x - (2 * k - 3), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inr ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩, by omega, by omega⟩
      · exact absurd (Or.inr ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩) hx
      · have e := sub_mod2 x (k + 1) (3 * k - 2) (by omega) (by omega)
        exact ⟨k + 1, x - (k + 1), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inr ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩, by omega, by omega⟩
      · have e := sub_mod2 x (2) (3 * k - 2) (by omega) (by omega)
        exact ⟨2, x - (2), Or.inl (Or.inl (by omega)), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩)))⟩, by omega, by omega⟩

lemma countC (k : ℕ) (hk : k % 4 = 3) (hk0 : 15 ≤ k) :
    Nat.count (RC k) (3 * k - 2) = (3 * k + 3) / 4 := by
  unfold RC
  rw [count_or _ _ _ (fun i h1 h2 => by omega), count_or _ _ _ (fun i h1 h2 => by omega), count_or _ _ _ (fun i h1 h2 => by omega)]
  have := count_band (2) (2) 2 (3 * k - 2) (by omega) (by omega)
  have := count_band (7) (k + 4) 3 (3 * k - 2) (by omega) (by omega)
  have := count_band (k + 5) (2 * k + 2) 0 (3 * k - 2) (by omega) (by omega)
  have := count_band (2 * k + 3) (3 * k - 4) 1 (3 * k - 2) (by omega) (by omega)
  omega

lemma minC (k : ℕ) (hk : k % 4 = 3) (hk0 : 15 ≤ k) (c : ℕ) (hc : 0 < c) (hcM : c < 3 * k - 2) :
    ∃ r, r < 3 * k - 2 ∧ RC k r ∧ ¬ RC k ((r + c) % (3 * k - 2)) := by
  rcases (by omega : (c % 4 = 0) ∨
      (c % 4 = 1 ∧ c ≤ k - 2) ∨
      (c % 4 = 1 ∧ k + 2 ≤ c) ∨
      (c % 4 = 2 ∧ c ≤ 2 * k - 4) ∨
      (c % 4 = 2 ∧ 2 * k ≤ c) ∨
      (c % 4 = 3)) with h | h | h | h | h | h
  · have := mod_two (2 + c) (3 * k - 2) (by omega)
    exact ⟨2, by omega, by unfold RC; omega, by unfold RC; omega⟩
  · have := mod_two (2 * k + 3 + c) (3 * k - 2) (by omega)
    exact ⟨2 * k + 3, by omega, by unfold RC; omega, by unfold RC; omega⟩
  · have := mod_two (k + 4 + c) (3 * k - 2) (by omega)
    exact ⟨k + 4, by omega, by unfold RC; omega, by unfold RC; omega⟩
  · have := mod_two (k + 5 + c) (3 * k - 2) (by omega)
    exact ⟨k + 5, by omega, by unfold RC; omega, by unfold RC; omega⟩
  · have := mod_two (k + 4 + c) (3 * k - 2) (by omega)
    exact ⟨k + 4, by omega, by unfold RC; omega, by unfold RC; omega⟩
  · have := mod_two (7 + c) (3 * k - 2) (by omega)
    exact ⟨7, by omega, by unfold RC; omega, by unfold RC; omega⟩

theorem familyC (k : ℕ) (hk : k % 4 = 3) (hk0 : 15 ≤ k) :
    HasPeriod (diff2 2 k) ((3 * k + 3) / 4) := by
  refine main_gen 2 k (3 * k - 2) ((3 * k + 3) / 4) (6 * k + 4) (memC k) (RC k) (by omega)
    (Or.inl (Or.inl rfl)) (Or.inl (Or.inr (Or.inl ⟨le_refl k, by omega, by omega⟩))) ?_
    (fun x y z hx hkx hy hz hyz hs => notsumC k x y z hk hk0 hx hkx hy hz hyz hs)
    (fun x hkx hx => issumC k x hk hk0 hkx hx) (by omega) ?_ (countC k hk hk0)
    (fun c hc hcM => minC k hk hk0 c hc hcM)
  · intro x hx h; unfold memC finC at h; omega
  · intro x hx
    unfold memC
    constructor
    · rintro (h | ⟨-, h⟩)
      · unfold finC at h; omega
      · exact h
    · intro h; exact Or.inr ⟨hx, h⟩

/-! ## Family D: `k ≡ 0 (mod 4)`, `k ≥ 16`; period `3k/4`, modulus `3k - 3` -/

/-- Residues mod `3 * k - 3` of the entries from `6 * k + 4` on. -/
abbrev RD (k r : ℕ) : Prop :=
  (2 ≤ r ∧ r ≤ 2 ∧ r % 4 = 2) ∨
    (9 ≤ r ∧ r ≤ k + 5 ∧ r % 4 = 1) ∨
    (k + 4 ≤ r ∧ r ≤ 2 * k ∧ r % 4 = 0) ∨
    (2 * k + 3 ≤ r ∧ r ≤ 3 * k - 5 ∧ r % 4 = 3)

/-- The entries of `S_{2,k}` below `6 * k + 4`. -/
abbrev finD (k x : ℕ) : Prop :=
  x = 2 ∨
    (k ≤ x ∧ x ≤ 2 * k ∧ x % 4 = 0) ∨
    (k + 1 ≤ x ∧ x ≤ 2 * k - 3 ∧ x % 4 = 1) ∨
    (2 * k + 3 ≤ x ∧ x ≤ 3 * k - 1 ∧ x % 4 = 3) ∨
    (4 * k - 6 ≤ x ∧ x ≤ 4 * k + 6 ∧ x % 4 = 2) ∨
    (4 * k + 1 ≤ x ∧ x ≤ 5 * k - 3 ∧ x % 4 = 1) ∨
    (5 * k ≤ x ∧ x ≤ 6 * k - 4 ∧ x % 4 = 0)

/-- The entries of `S_{2,k}`. -/
abbrev memD (k x : ℕ) : Prop := finD k x ∨ (6 * k + 4 ≤ x ∧ RD k (x % (3 * k - 3)))

lemma nsD1 (k x y z : ℕ) (hk : k % 4 = 0) (hk0 : 16 ≤ k) (hx : finD k x) (hkx : k < x)
    (hy : finD k y) (hz : finD k z) (hyz : y < z) (hs : y + z = x) : False := by
  unfold finD at hx hy hz
  rcases hz with h | h | h | h | h | h | h <;> rcases hy with h' | h' | h' | h' | h' | h' | h' <;> omega

lemma nsD2 (k x y z : ℕ) (hk : k % 4 = 0) (hk0 : 16 ≤ k) (hxL : 6 * k + 4 ≤ x) (hxR : RD k (x % (3 * k - 3)))
    (hy : finD k y) (hz : finD k z) (hyz : y < z) (hs : y + z = x) : False := by
  have h2 := mod_at x (3 * k - 3) 2
  have h3 := mod_at x (3 * k - 3) 3
  have h4 := mod_at x (3 * k - 3) 4
  unfold finD at hy hz
  unfold RD at hxR
  rcases hz with h | h | h | h | h | h | h <;> rcases hy with h' | h' | h' | h' | h' | h' | h' <;> omega

lemma nsD3 (k x y z : ℕ) (hk : k % 4 = 0) (hk0 : 16 ≤ k) (hxR : RD k (x % (3 * k - 3)))
    (hy : finD k y) (hzR : RD k (z % (3 * k - 3))) (hs : y + z = x) : False := by
  have hM : 0 < 3 * k - 3 := by omega
  have e := add_mod2 y z (3 * k - 3) hM
  rw [hs] at e
  have hzr := Nat.mod_lt z hM
  have h0 := mod_at y (3 * k - 3) 0
  have h1 := mod_at y (3 * k - 3) 1
  have h2 := mod_at y (3 * k - 3) 2
  unfold finD at hy
  unfold RD at hxR hzR
  rcases hy with h' | h' | h' | h' | h' | h' | h' <;> rcases hzR with h | h | h | h <;> omega

lemma nsD4 (k x y z : ℕ) (hk : k % 4 = 0) (hk0 : 16 ≤ k) (hxR : RD k (x % (3 * k - 3)))
    (hyR : RD k (y % (3 * k - 3))) (hzR : RD k (z % (3 * k - 3))) (hs : y + z = x) : False := by
  have hM : 0 < 3 * k - 3 := by omega
  have e := add_mod2 y z (3 * k - 3) hM
  rw [hs] at e
  have hzr := Nat.mod_lt z hM
  have hyr := Nat.mod_lt y hM
  unfold RD at hxR hyR hzR
  rcases hyR with h' | h' | h' | h' <;> rcases hzR with h | h | h | h <;> omega

lemma notsumD (k x y z : ℕ) (hk : k % 4 = 0) (hk0 : 16 ≤ k) (hx : memD k x) (hkx : k < x)
    (hy : memD k y) (hz : memD k z) (hyz : y < z) (hs : y + z = x) : False := by
  have hfin : ∀ w, finD k w → w < 6 * k + 4 := by intro w hw; unfold finD at hw; omega
  rcases hz with hz | ⟨hzL, hzR⟩
  · have hy' : finD k y := by
      rcases hy with hy | ⟨h1, -⟩
      · exact hy
      · have := hfin z hz; omega
    rcases hx with hx | ⟨hxL, hxR⟩
    · exact nsD1 k x y z hk hk0 hx hkx hy' hz hyz hs
    · exact nsD2 k x y z hk hk0 hxL hxR hy' hz hyz hs
  · have hx' : RD k (x % (3 * k - 3)) := by
      rcases hx with hx | ⟨-, h⟩
      · have := hfin x hx; omega
      · exact h
    rcases hy with hy | ⟨hyL, hyR⟩
    · exact nsD3 k x y z hk hk0 hx' hy hzR hs
    · exact nsD4 k x y z hk hk0 hx' hyR hzR hs

set_option maxHeartbeats 20000000 in
lemma issumD (k x : ℕ) (hk : k % 4 = 0) (hk0 : 16 ≤ k) (hkx : k < x) (hx : ¬ memD k x) :
    ∃ y z, memD k y ∧ memD k z ∧ y ≠ z ∧ y + z = x := by
  have hM : 0 < 3 * k - 3 := by omega
  have hxr := Nat.mod_lt x hM
  have hx2 := mod_at x (3 * k - 3) 2
  have hx3 := mod_at x (3 * k - 3) 3
  rcases (by omega : x < 9 * k ∨ 9 * k ≤ x) with hxb | hxb
  · rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with hc | hc | hc | hc
    · rcases (by omega : x ≤ 2 * k ∨
          (2 * k < x ∧ x ≤ 3 * k) ∨
          (3 * k < x ∧ x ≤ 4 * k) ∨
          (4 * k < x ∧ x ≤ 5 * k - 4) ∨
          (5 * k - 4 < x ∧ x ≤ 6 * k - 4) ∨
          (6 * k - 4 < x ∧ x ≤ 7 * k) ∨
          (7 * k < x ∧ x ≤ 8 * k - 4) ∨
          8 * k - 4 < x) with h | h | h | h | h | h | h | h
      · exact absurd (Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))) hx
      · exact ⟨k, x - (k), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), by omega, by omega⟩
      · exact ⟨k + 1, x - (k + 1), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))), by omega, by omega⟩
      · exact ⟨2 * k - 3, x - (2 * k - 3), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))), by omega, by omega⟩
      · exact absurd (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩)))))))) hx
      · exact ⟨5 * k, x - (5 * k), Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩))))))), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), by omega, by omega⟩
      · have hb := mod_at (x - (2)) (3 * k - 3) 2
        exact ⟨2, x - (2), Or.inl (Or.inl (by omega)), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩, by omega, by omega⟩
      · have ha := mod_at (7 * k - 1) (3 * k - 3) 2
        exact ⟨7 * k - 1, x - (7 * k - 1), Or.inr ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩, Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), by omega, by omega⟩
    · rcases (by omega : x ≤ 2 * k - 3 ∨
          (2 * k - 3 < x ∧ x ≤ 3 * k + 1) ∨
          (3 * k + 1 < x ∧ x ≤ 4 * k - 3) ∨
          (4 * k - 3 < x ∧ x ≤ 5 * k - 3) ∨
          (5 * k - 3 < x ∧ x ≤ 6 * k + 1) ∨
          (6 * k + 1 < x ∧ x ≤ 7 * k + 1) ∨
          (7 * k + 1 < x ∧ x ≤ 8 * k - 7) ∨
          (8 * k - 7 < x ∧ x ≤ 9 * k - 11) ∨
          (9 * k - 11 < x ∧ x ≤ 9 * k - 7) ∨
          9 * k - 7 < x) with h | h | h | h | h | h | h | h | h | h
      · exact absurd (Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))) hx
      · exact ⟨k + 1, x - (k + 1), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), by omega, by omega⟩
      · exact ⟨2 * k, x - (2 * k), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), by omega, by omega⟩
      · exact absurd (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))))))) hx
      · exact ⟨4 * k + 1, x - (4 * k + 1), Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))))), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), by omega, by omega⟩
      · exact ⟨k + 5, x - (k + 5), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩))))))), by omega, by omega⟩
      · exact ⟨2 * k - 3, x - (2 * k - 3), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩))))))), by omega, by omega⟩
      · exact absurd (Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩)))⟩) hx
      · exact absurd (Or.inr ⟨by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩) hx
      · have hb := mod_at (x - (k)) (3 * k - 3) 2
        exact ⟨k, x - (k), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩)))⟩, by omega, by omega⟩
    · rcases (by omega : x ≤ 2 * k + 2 ∨
          (2 * k + 2 < x ∧ x ≤ 3 * k - 2) ∨
          (3 * k - 2 < x ∧ x ≤ 4 * k - 10) ∨
          (4 * k - 10 < x ∧ x ≤ 4 * k + 6) ∨
          (4 * k + 6 < x ∧ x ≤ 5 * k + 2) ∨
          (5 * k + 2 < x ∧ x ≤ 6 * k + 6) ∨
          (6 * k + 6 < x ∧ x ≤ 7 * k - 6) ∨
          (7 * k - 6 < x ∧ x ≤ 8 * k - 6) ∨
          8 * k - 6 < x) with h | h | h | h | h | h | h | h | h
      · exact ⟨2, x - (2), Or.inl (Or.inl (by omega)), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), by omega, by omega⟩
      · exact ⟨k + 1, x - (k + 1), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), by omega, by omega⟩
      · exact ⟨2 * k - 3, x - (2 * k - 3), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), by omega, by omega⟩
      · exact absurd (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))))) hx
      · exact ⟨2 * k + 3, x - (2 * k + 3), Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))), Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))), by omega, by omega⟩
      · exact ⟨4 * k + 6, x - (4 * k + 6), Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))))), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), by omega, by omega⟩
      · exact ⟨2 * k - 3, x - (2 * k - 3), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))))), by omega, by omega⟩
      · exact absurd (Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩) hx
      · have ha := mod_at (7 * k - 2) (3 * k - 3) 2
        exact ⟨7 * k - 2, x - (7 * k - 2), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩, Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), by omega, by omega⟩
    · rcases (by omega : x ≤ 2 * k - 1 ∨
          (2 * k - 1 < x ∧ x ≤ 3 * k - 1) ∨
          (3 * k - 1 < x ∧ x ≤ 4 * k + 3) ∨
          (4 * k + 3 < x ∧ x ≤ 5 * k - 1) ∨
          (5 * k - 1 < x ∧ x ≤ 6 * k - 1) ∨
          (6 * k - 1 < x ∧ x ≤ 6 * k + 3) ∨
          (6 * k + 3 < x ∧ x ≤ 7 * k - 1) ∨
          (7 * k - 1 < x ∧ x ≤ 8 * k - 1) ∨
          8 * k - 1 < x) with h | h | h | h | h | h | h | h | h
      · exact ⟨2, x - (2), Or.inl (Or.inl (by omega)), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), by omega, by omega⟩
      · exact absurd (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))))) hx
      · exact ⟨2 * k + 3, x - (2 * k + 3), Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), by omega, by omega⟩
      · exact ⟨2, x - (2), Or.inl (Or.inl (by omega)), Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))))), by omega, by omega⟩
      · exact ⟨4 * k + 2, x - (4 * k + 2), Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))))), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), by omega, by omega⟩
      · exact ⟨2 * k - 3, x - (2 * k - 3), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))))), by omega, by omega⟩
      · exact absurd (Or.inr ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩) hx
      · exact ⟨2 * k + 3, x - (2 * k + 3), Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))), Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩))))))), by omega, by omega⟩
      · have hb := mod_at (x - (k + 5)) (3 * k - 3) 2
        exact ⟨k + 5, x - (k + 5), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩, by omega, by omega⟩
  · rcases (by omega : x % (3 * k - 3) % 4 = 0 ∨ x % (3 * k - 3) % 4 = 1 ∨ x % (3 * k - 3) % 4 = 2 ∨ x % (3 * k - 3) % 4 = 3) with hc | hc | hc | hc
    · rcases (by omega : x % (3 * k - 3) ≤ k - 4 ∨
          (k - 4 < x % (3 * k - 3) ∧ x % (3 * k - 3) ≤ k) ∨
          (k < x % (3 * k - 3) ∧ x % (3 * k - 3) ≤ 2 * k) ∨
          2 * k < x % (3 * k - 3)) with h | h | h | h
      · have e := sub_mod2 x (2 * k - 7) (3 * k - 3) (by omega) (by omega)
        exact ⟨2 * k - 7, x - (2 * k - 7), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩, by omega, by omega⟩
      · have e := sub_mod2 x (2 * k - 3) (3 * k - 3) (by omega) (by omega)
        exact ⟨2 * k - 3, x - (2 * k - 3), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩, by omega, by omega⟩
      · exact absurd (Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩) hx
      · have e := sub_mod2 x (k) (3 * k - 3) (by omega) (by omega)
        exact ⟨k, x - (k), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩, by omega, by omega⟩
    · rcases (by omega : x % (3 * k - 3) ≤ 5 ∨
          (5 < x % (3 * k - 3) ∧ x % (3 * k - 3) ≤ k + 5) ∨
          (k + 5 < x % (3 * k - 3) ∧ x % (3 * k - 3) ≤ 2 * k + 5) ∨
          2 * k + 5 < x % (3 * k - 3)) with h | h | h | h
      · have e := sub_mod2 x (2 * k - 3) (3 * k - 3) (by omega) (by omega)
        exact ⟨2 * k - 3, x - (2 * k - 3), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inr ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩, by omega, by omega⟩
      · exact absurd (Or.inr ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩) hx
      · have e := sub_mod2 x (k) (3 * k - 3) (by omega) (by omega)
        exact ⟨k, x - (k), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inr ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩, by omega, by omega⟩
      · have e := sub_mod2 x (2) (3 * k - 3) (by omega) (by omega)
        exact ⟨2, x - (2), Or.inl (Or.inl (by omega)), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩)))⟩, by omega, by omega⟩
    · rcases (by omega : x % (3 * k - 3) ≤ 2 ∨
          (2 < x % (3 * k - 3) ∧ x % (3 * k - 3) ≤ k - 2) ∨
          (k - 2 < x % (3 * k - 3) ∧ x % (3 * k - 3) ≤ 2 * k - 2) ∨
          2 * k - 2 < x % (3 * k - 3)) with h | h | h | h
      · exact absurd (Or.inr ⟨by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩) hx
      · have e := sub_mod2 x (k) (3 * k - 3) (by omega) (by omega)
        exact ⟨k, x - (k), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩)))⟩, by omega, by omega⟩
      · have e := sub_mod2 x (3 * k - 5) (3 * k - 3) (by omega) (by omega)
        exact ⟨3 * k - 5, x - (3 * k - 5), Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))))), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩, by omega, by omega⟩
      · have e := sub_mod2 x (2 * k - 7) (3 * k - 3) (by omega) (by omega)
        exact ⟨2 * k - 7, x - (2 * k - 7), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inr ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩, by omega, by omega⟩
    · rcases (by omega : x % (3 * k - 3) ≤ k - 1 ∨
          (k - 1 < x % (3 * k - 3) ∧ x % (3 * k - 3) ≤ 2 * k - 5) ∨
          (2 * k - 5 < x % (3 * k - 3) ∧ x % (3 * k - 3) ≤ 2 * k - 1) ∨
          2 * k - 1 < x % (3 * k - 3)) with h | h | h | h
      · have e := sub_mod2 x (2 * k - 4) (3 * k - 3) (by omega) (by omega)
        exact ⟨2 * k - 4, x - (2 * k - 4), Or.inl (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩))), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩, by omega, by omega⟩
      · have e := sub_mod2 x (2 * k - 3) (3 * k - 3) (by omega) (by omega)
        exact ⟨2 * k - 3, x - (2 * k - 3), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩)))⟩, by omega, by omega⟩
      · have e := sub_mod2 x (2 * k - 3) (3 * k - 3) (by omega) (by omega)
        exact ⟨2 * k - 3, x - (2 * k - 3), Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega, by omega, by omega⟩)))), Or.inr ⟨by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩, by omega, by omega⟩
      · exact absurd (Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr (⟨by omega, by omega, by omega⟩)))⟩) hx

lemma countD (k : ℕ) (hk : k % 4 = 0) (hk0 : 16 ≤ k) :
    Nat.count (RD k) (3 * k - 3) = 3 * k / 4 := by
  unfold RD
  rw [count_or _ _ _ (fun i h1 h2 => by omega), count_or _ _ _ (fun i h1 h2 => by omega), count_or _ _ _ (fun i h1 h2 => by omega)]
  have := count_band (2) (2) 2 (3 * k - 3) (by omega) (by omega)
  have := count_band (9) (k + 5) 1 (3 * k - 3) (by omega) (by omega)
  have := count_band (k + 4) (2 * k) 0 (3 * k - 3) (by omega) (by omega)
  have := count_band (2 * k + 3) (3 * k - 5) 3 (3 * k - 3) (by omega) (by omega)
  omega

lemma minD (k : ℕ) (hk : k % 4 = 0) (hk0 : 16 ≤ k) (c : ℕ) (hc : 0 < c) (hcM : c < 3 * k - 3) :
    ∃ r, r < 3 * k - 3 ∧ RD k r ∧ ¬ RD k ((r + c) % (3 * k - 3)) := by
  rcases (by omega : (c % 4 = 0) ∨
      (c % 4 = 1) ∨
      (c % 4 = 2 ∧ c ≤ 2 * k - 2) ∨
      (c % 4 = 2 ∧ 2 * k + 2 ≤ c) ∨
      (c % 4 = 3 ∧ c ≤ k - 1) ∨
      (c % 4 = 3 ∧ k + 3 ≤ c)) with h | h | h | h | h | h
  · have := mod_two (2 + c) (3 * k - 3) (by omega)
    exact ⟨2, by omega, by unfold RD; omega, by unfold RD; omega⟩
  · have := mod_two (9 + c) (3 * k - 3) (by omega)
    exact ⟨9, by omega, by unfold RD; omega, by unfold RD; omega⟩
  · have := mod_two (k + 4 + c) (3 * k - 3) (by omega)
    exact ⟨k + 4, by omega, by unfold RD; omega, by unfold RD; omega⟩
  · have := mod_two (2 + c) (3 * k - 3) (by omega)
    exact ⟨2, by omega, by unfold RD; omega, by unfold RD; omega⟩
  · have := mod_two (2 * k + 3 + c) (3 * k - 3) (by omega)
    exact ⟨2 * k + 3, by omega, by unfold RD; omega, by unfold RD; omega⟩
  · have := mod_two (k + 1 + c) (3 * k - 3) (by omega)
    exact ⟨k + 1, by omega, by unfold RD; omega, by unfold RD; omega⟩

theorem familyD (k : ℕ) (hk : k % 4 = 0) (hk0 : 16 ≤ k) :
    HasPeriod (diff2 2 k) (3 * k / 4) := by
  refine main_gen 2 k (3 * k - 3) (3 * k / 4) (6 * k + 4) (memD k) (RD k) (by omega)
    (Or.inl (Or.inl rfl)) (Or.inl (Or.inr (Or.inl ⟨le_refl k, by omega, by omega⟩))) ?_
    (fun x y z hx hkx hy hz hyz hs => notsumD k x y z hk hk0 hx hkx hy hz hyz hs)
    (fun x hkx hx => issumD k x hk hk0 hkx hx) (by omega) ?_ (countD k hk hk0)
    (fun c hc hcM => minD k hk hk0 c hc hcM)
  · intro x hx h; unfold memD finD at h; omega
  · intro x hx
    unfold memD
    constructor
    · rintro (h | ⟨-, h⟩)
      · unfold finD at h; omega
      · exact h
    · intro h; exact Or.inr ⟨hx, h⟩


/-! ## Small cases `k = 3, 4, 7, 8, 11, 12` (fixed parameters, finite checks) -/

/-- Membership in `A ∪ {x ≥ L : x mod M ∈ R}`. -/
abbrev memS (A R : List ℕ) (L M x : ℕ) : Prop := x ∈ A ∨ (L ≤ x ∧ x % M ∈ R)

/-- Fixed-parameter version: all hypotheses are finite checks. -/
theorem small_gen (k M p L X0 : ℕ) (A R : List ℕ) (S W : List (ℕ × ℕ))
    (h2k : 2 < k) (hA2 : 2 ∈ A) (hAk : k ∈ A) (hlow : ∀ x ∈ A, x < k → x = 2)
    (hAL : ∀ y ∈ A, y < L) (hLX : L ≤ X0)
    (hN0 : ∀ a ∈ A, ∀ b ∈ A, a < b → ¬ memS A R L M (a + b))
    (hN1 : ∀ a ∈ A, ∀ r ∈ R, (a + r) % M ∉ R)
    (hN2 : ∀ q ∈ R, ∀ r ∈ R, (q + r) % M ∉ R)
    (hRM : ∀ r ∈ R, r < M)
    (hS : ∀ t ∈ S, memS A R L M t.1 ∧ memS A R L M t.2 ∧ t.1 ≠ t.2)
    (hScov : ∀ x, x < X0 → k < x → ¬ memS A R L M x → ∃ t ∈ S, t.1 + t.2 = x)
    (hW : ∀ t ∈ W, memS A R L M t.1 ∧ t.2 ∈ R ∧ t.1 + t.1 + L ≤ X0)
    (hWcov : ∀ ρ, ρ < M → ρ ∉ R → ∃ t ∈ W, (t.1 + t.2) % M = ρ)
    (hM : 1 < M) (hcnt : Nat.count (fun r => r ∈ R) M = p)
    (hmin : ∀ c, c < M → 0 < c → ∃ r ∈ R, (r + c) % M ∉ R) :
    HasPeriod (diff2 2 k) p := by
  have hM0 : 0 < M := by omega
  have hkL := hAL k hAk
  refine main_gen 2 k M p L (memS A R L M) (fun r => r ∈ R) h2k (Or.inl hA2) (Or.inl hAk) ?_ ?_ ?_
    hM ?_ hcnt ?_
  · intro x hx h
    rcases h with h | ⟨h1, -⟩
    · exact hlow x h hx
    · omega
  · intro x a b hx hkx ha hb hab hs
    rcases hb with hbA | ⟨hbL, hbR⟩
    · have hbl := hAL b hbA
      have haA : a ∈ A := by
        rcases ha with haA | ⟨haL, -⟩
        · exact haA
        · omega
      exact hN0 a haA b hbA hab (by rw [hs]; exact hx)
    · have hxR : x % M ∈ R := by
        rcases hx with hxA | ⟨-, hxR⟩
        · have := hAL x hxA; omega
        · exact hxR
      rcases ha with haA | ⟨haL, haR⟩
      · refine hN1 a haA (b % M) hbR ?_
        rw [Nat.add_mod_mod, hs]; exact hxR
      · refine hN2 (a % M) haR (b % M) hbR ?_
        rw [← Nat.add_mod, hs]; exact hxR
  · intro x hkx hnx
    rcases Nat.lt_or_ge x X0 with hlt | hge
    · obtain ⟨⟨y, z⟩, ht, hs⟩ := hScov x hlt hkx hnx
      obtain ⟨h1, h2, h3⟩ := hS _ ht
      exact ⟨y, z, h1, h2, h3, hs⟩
    · have hρ : x % M ∉ R := fun hR => hnx (Or.inr ⟨by omega, hR⟩)
      obtain ⟨⟨a, r⟩, ht, hmod⟩ := hWcov (x % M) (Nat.mod_lt _ hM0) hρ
      obtain ⟨h1, h2, h3⟩ := hW _ ht
      refine ⟨a, x - a, h1, Or.inr ⟨by omega, ?_⟩, by omega, by omega⟩
      have e1 : (x - a + a) % M = (r + a) % M := by
        rw [show x - a + a = x by omega, show r + a = a + r by ring]
        exact hmod.symm
      have e2 : (x - a) % M = r % M := Nat.ModEq.add_right_cancel' a e1
      rw [e2, Nat.mod_eq_of_lt (hRM r h2)]
      exact h2
  · intro x hx
    constructor
    · rintro (h | ⟨-, h⟩)
      · have := hAL x h; omega
      · exact h
    · intro h; exact Or.inr ⟨hx, h⟩
  · intro c hc hcM
    obtain ⟨r, hr, hnr⟩ := hmin c hcM hc
    exact ⟨r, hRM r hr, hr, hnr⟩

/-- Entries below the periodic part, `k = 3`. -/
def A3 : List ℕ := [2, 3, 4]
/-- Residues mod 6 of the periodic part, `k = 3`. -/
def R3 : List ℕ := [2, 3]
/-- Witnesses below 16, `k = 3`. -/
def S3 : List (ℕ × ℕ) :=
  [(2, 3), (2, 4), (3, 4), (2, 8), (2, 9), (3, 9), (4, 9)]
/-- Residue witnesses, `k = 3`. -/
def W3 : List (ℕ × ℕ) :=
  [(3, 3), (4, 3), (2, 2), (2, 3)]

/-- The case `k = 3`: period 2, modulus 6. -/
theorem small3 : HasPeriod (diff2 2 3) 2 :=
  small_gen 3 6 2 8 16 A3 R3 S3 W3 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- Entries below the periodic part, `k = 4`. -/
def A4 : List ℕ := [2, 4]
/-- Residues mod 3 of the periodic part, `k = 4`. -/
def R4 : List ℕ := [2]
/-- Witnesses below 13, `k = 4`. -/
def S4 : List (ℕ × ℕ) :=
  [(2, 4), (2, 5), (4, 5), (2, 8), (4, 8)]
/-- Residue witnesses, `k = 4`. -/
def W4 : List (ℕ × ℕ) :=
  [(4, 2), (2, 2)]

/-- The case `k = 4`: period 1, modulus 3. -/
theorem small4 : HasPeriod (diff2 2 4) 1 :=
  small_gen 4 3 1 5 13 A4 R4 S4 W4 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- Entries below the periodic part, `k = 7`. -/
def A7 : List ℕ := [2, 7, 8, 11]
/-- Residues mod 19 of the periodic part, `k = 7`. -/
def R7 : List ℕ := [2, 3, 7, 12, 16, 17]
/-- Witnesses below 34, `k = 7`. -/
def S7 : List (ℕ × ℕ) :=
  [(2, 7), (2, 8), (2, 11), (2, 12), (7, 8), (2, 16), (2, 17), (8, 12), (2, 21), 
   (2, 22), (8, 17), (11, 16), (2, 26), (7, 22), (8, 22), (11, 21), (2, 31)]
/-- Residue witnesses, `k = 7`. -/
def W7 : List (ℕ × ℕ) :=
  [(2, 17), (8, 12), (2, 2), (2, 3), (8, 17), (11, 16), (2, 7), (7, 3), (8, 3), 
   (11, 2), (2, 12), (8, 7), (2, 16)]

/-- The case `k = 7`: period 6, modulus 19. -/
theorem small7 : HasPeriod (diff2 2 7) 6 :=
  small_gen 7 19 6 12 34 A7 R7 S7 W7 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- Entries below the periodic part, `k = 8`. -/
def A8 : List ℕ := [2, 8, 9, 12, 13]
/-- Residues mod 7 of the periodic part, `k = 8`. -/
def R8 : List ℕ := [2, 5]
/-- Witnesses below 42, `k = 8`. -/
def S8 : List (ℕ × ℕ) :=
  [(2, 8), (2, 9), (2, 12), (2, 13), (8, 9), (2, 16), (8, 12), (2, 19), (9, 13), 
   (8, 16), (2, 23), (8, 19), (2, 26), (13, 16), (8, 23), (2, 30), (8, 26), (2, 33), 
   (13, 23), (8, 30), (2, 37), (8, 33)]
/-- Residue witnesses, `k = 8`. -/
def W8 : List (ℕ × ℕ) :=
  [(2, 5), (13, 2), (8, 2), (2, 2), (8, 5)]

/-- The case `k = 8`: period 2, modulus 7. -/
theorem small8 : HasPeriod (diff2 2 8) 2 :=
  small_gen 8 7 2 16 42 A8 R8 S8 W8 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- Entries below the periodic part, `k = 11`. -/
def A11 : List ℕ := [2, 11, 12, 15, 16, 19]
/-- Residues mod 31 of the periodic part, `k = 11`. -/
def R11 : List ℕ := [2, 7, 11, 15, 16, 20, 24, 25, 29]
/-- Witnesses below 58, `k = 11`. -/
def S11 : List (ℕ × ℕ) :=
  [(2, 11), (2, 12), (2, 15), (2, 16), (2, 19), (2, 20), (11, 12), (2, 24), (2, 25), 
   (12, 16), (11, 19), (2, 29), (12, 20), (15, 19), (2, 33), (11, 25), (12, 25), 
   (15, 24), (2, 38), (12, 29), (19, 24), (2, 42), (12, 33), (2, 46), (2, 47), 
   (12, 38), (19, 33), (2, 51), (12, 42), (2, 55)]
/-- Residue witnesses, `k = 11`. -/
def W11 : List (ℕ × ℕ) :=
  [(2, 29), (12, 20), (19, 15), (2, 2), (11, 25), (12, 25), (15, 24), (2, 7), 
   (12, 29), (19, 24), (2, 11), (12, 2), (2, 15), (2, 16), (12, 7), (19, 2), 
   (2, 20), (12, 11), (2, 24), (2, 25), (12, 16), (15, 15)]

/-- The case `k = 11`: period 9, modulus 31. -/
theorem small11 : HasPeriod (diff2 2 11) 9 :=
  small_gen 11 31 9 20 58 A11 R11 S11 W11 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- Entries below the periodic part, `k = 12`. -/
def A12 : List ℕ := [2, 12, 13, 16, 17, 20, 21]
/-- Residues mod 33 of the periodic part, `k = 12`. -/
def R12 : List ℕ := [2, 9, 13, 16, 17, 20, 24, 27, 31]
/-- Witnesses below 66, `k = 12`. -/
def S12 : List (ℕ × ℕ) :=
  [(2, 12), (2, 13), (2, 16), (2, 17), (2, 20), (2, 21), (12, 13), (2, 24), 
   (12, 16), (2, 27), (13, 17), (12, 20), (2, 31), (13, 21), (12, 24), (2, 35), 
   (17, 21), (12, 27), (13, 27), (17, 24), (12, 31), (2, 42), (21, 24), (12, 35), 
   (2, 46), (2, 49), (2, 50), (12, 42), (2, 53), (21, 35), (12, 46), (2, 57), 
   (12, 49), (2, 60), (13, 50), (12, 53)]
/-- Residue witnesses, `k = 12`. -/
def W12 : List (ℕ × ℕ) :=
  [(2, 31), (17, 17), (12, 24), (2, 2), (21, 17), (12, 27), (13, 27), (17, 24), 
   (12, 31), (2, 9), (21, 24), (12, 2), (2, 13), (2, 16), (2, 17), (12, 9), (2, 20), 
   (21, 2), (12, 13), (2, 24), (12, 16), (2, 27), (13, 17), (12, 20)]

/-- The case `k = 12`: period 9, modulus 33. -/
theorem small12 : HasPeriod (diff2 2 12) 9 :=
  small_gen 12 33 9 24 66 A12 R12 S12 W12 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)


/-! ## Assembly -/

/-- Queneau's period formula for base `{2, k}`: the `f = 2` case of Conjecture 5 of
van Berkel and Bosma, arXiv:2609.18522. -/
theorem queneau2 : Queneau2 := by
  intro k hk
  rcases (by omega : k = 3 ∨ k = 4 ∨ k = 7 ∨ k = 8 ∨ k = 11 ∨ k = 12 ∨
      (k % 4 = 1 ∧ 5 ≤ k) ∨ (k % 4 = 2 ∧ 6 ≤ k) ∨ (k % 4 = 3 ∧ 15 ≤ k) ∨ (k % 4 = 0 ∧ 16 ≤ k))
    with h | h | h | h | h | h | h | h | h | h
  · subst h; exact small3
  · subst h; exact small4
  · subst h; exact small7
  · subst h; exact small8
  · subst h; exact small11
  · subst h; exact small12
  · have e : P02 k = k := by unfold P02; split_ifs <;> omega
    rw [e]; exact familyA k h.1 h.2
  · have e : P02 k = k + 1 := by unfold P02; split_ifs <;> omega
    rw [e]; exact familyB k h.1 h.2
  · have e : P02 k = (3 * k + 3) / 4 := by unfold P02; split_ifs <;> omega
    rw [e]; exact familyC k h.1 h.2
  · have e : P02 k = 3 * k / 4 := by unfold P02; split_ifs <;> omega
    rw [e]; exact familyD k h.1 h.2

end Queneau
