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
Proof of `Queneau1`.

Credit: @ethduke. The explicit description for even `k ≥ 8` is Theorem 2sum1g of van Berkel and
Bosma, On t-sumfree sequences, arXiv:2609.16843 (https://arxiv.org/abs/2609.16843), whose proof
there is only sketched; the proof below is complete.

* `seq_eq_gen`: an increasing enumeration of a set `P` that starts with `a, b`, in which no
  member above `b` is a sum of two distinct members and every non-member above `b` is such a sum,
  is the greedy sequence (strong induction with the greedy rule `step`).
* Odd `k = 2t + 1`: the set is `{1} ∪ {odd x ≥ k}`, differences are eventually `2`, period `1`.
* Even `k = 2e ≥ 8`, `m = 8e + 3`: the set is `A ∪ P` with
  `A = {1} ∪ {even x ∈ [2e, 4e]} ∪ {4e + 3}` and `P = {x ≥ 4e + 5 : x mod m ∈ R}`,
  `R = {1, 3} ∪ {even r ∈ [2e, 4e - 2]} ∪ {odd r ∈ [4e + 5, 6e + 1]} ∪ {8e, 8e + 2}`.
  `not_sum` reduces to residues mod `m`, `is_sum` uses explicit witnesses (one summand from `A`).
  The enumeration has blocks of `2e + 3` entries; the differences in a block are `2` except
  `2e - 1`, `2e - 3`, `7` at offsets `e - 2`, `e + 2`, `2e + 2`, which gives period `2e + 3`.
* `k = 2, 4, 6`: the same method with explicit lists, checked by `decide +kernel`.
-/

/-! Generic part -/

lemma step (a b n v : ℕ) (h1 : sumfree2 a b (n + 1) < v)
    (h2 : ¬ ∃ i j : Fin (n + 2), i < j ∧ sumfree2 a b i + sumfree2 a b j = v)
    (h3 : ∀ x, sumfree2 a b (n + 1) < x → x < v → ∃ i j : Fin (n + 2), i < j ∧
      sumfree2 a b i + sumfree2 a b j = x) :
    sumfree2 a b (n + 2) = v := by
  rw [sumfree2]
  refine le_antisymm (Nat.sInf_le ⟨h1, h2⟩) (le_csInf ⟨v, h1, h2⟩ ?_)
  rintro x ⟨hx1, hx2⟩
  by_contra hlt
  exact hx2 (h3 x hx1 (by omega))

/-- If an increasing enumeration `ev` of a set `P` satisfies the two sum properties, it is the
greedy sequence. -/
theorem seq_eq_gen (a b : ℕ) (P : ℕ → Prop) (ev : ℕ → ℕ) (hm : StrictMono ev)
    (hmem : ∀ n, P (ev n)) (hsurj : ∀ x, P x → ∃ n, ev n = x)
    (h0 : ev 0 = a) (h1 : ev 1 = b)
    (hns : ∀ x u v, b < x → P x → P u → P v → u < v → u + v = x → False)
    (his : ∀ x, b < x → ¬ P x → ∃ u v, P u ∧ P v ∧ u < v ∧ u + v = x) :
    ∀ n, sumfree2 a b n = ev n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    match n with
    | 0 => rw [sumfree2]; exact h0.symm
    | 1 => rw [sumfree2]; exact h1.symm
    | n + 2 =>
      have IH' : ∀ i, i < n + 2 → sumfree2 a b i = ev i := fun i hi => IH i hi
      have hb : b < ev (n + 2) := by rw [← h1]; exact hm (by omega)
      apply step
      · rw [IH' (n + 1) (by omega)]; exact hm (by omega)
      · rintro ⟨i, j, hij, hs⟩
        rw [IH' i i.isLt, IH' j j.isLt] at hs
        exact hns _ _ _ hb (hmem _) (hmem _) (hmem _) (hm hij) hs
      · intro x hx1 hx2
        rw [IH' (n + 1) (by omega)] at hx1
        have hnm : ¬ P x := by
          intro hP
          obtain ⟨k, rfl⟩ := hsurj x hP
          have := hm.lt_iff_lt.mp hx1
          have := hm.lt_iff_lt.mp hx2
          omega
        have hx3 : b < x := by
          have : ev 1 ≤ ev (n + 1) := hm.monotone (by omega)
          rw [h1] at this; omega
        obtain ⟨u, v, hu, hv, huv, hs⟩ := his x hx3 hnm
        obtain ⟨i, rfl⟩ := hsurj u hu
        obtain ⟨j, rfl⟩ := hsurj v hv
        have hij := hm.lt_iff_lt.mp huv
        have hj : j < n + 2 := hm.lt_iff_lt.mp (by omega)
        refine ⟨⟨i, by omega⟩, ⟨j, hj⟩, Fin.mk_lt_mk.mpr hij, ?_⟩
        simp only
        rw [IH' i (by omega), IH' j hj]
        exact hs

lemma mul_cases (M Q : ℕ) :
    (Q = 0 ∧ M * Q = 0) ∨ (Q = 1 ∧ M * Q = M) ∨ (2 ≤ Q ∧ 2 * M ≤ M * Q) := by
  rcases Q with _ | _ | Q
  · simp
  · simp
  · right; right; constructor
    · omega
    · nlinarith

lemma mul_pred (M Q : ℕ) (h : 1 ≤ Q) : M * (Q - 1) + M = M * Q := by
  cases Q with
  | zero => omega
  | succ Q => simp [Nat.mul_succ]

lemma mod_two (R M : ℕ) (h : R < 2 * M) :
    (R % M = R ∧ R < M) ∨ (R % M = R - M ∧ M ≤ R) := by
  rcases Nat.lt_or_ge R M with h1 | h1
  · left; exact ⟨Nat.mod_eq_of_lt h1, h1⟩
  · right; refine ⟨?_, h1⟩; rw [Nat.mod_eq_sub_mod h1]; exact Nat.mod_eq_of_lt (by omega)

lemma exists_block (p j : ℕ) (hp : 0 < p) : ∃ q r, r < p ∧ j = p * q + r :=
  ⟨j / p, j % p, Nat.mod_lt _ hp, (Nat.div_add_mod j p).symm⟩

/-! Odd `k = 2t + 1` -/

/-- Membership in `S_{1, 2t+1}`: `1` and the odd numbers from `2t + 1` on. -/
def memOdd (t x : ℕ) : Prop := x = 1 ∨ (2 * t + 1 ≤ x ∧ x % 2 = 1)

/-- The increasing enumeration of `S_{1, 2t+1}`. -/
def evOdd (t n : ℕ) : ℕ := if n = 0 then 1 else 2 * t + 2 * n - 1

theorem seq_odd (t : ℕ) (ht : 1 ≤ t) : ∀ n, sumfree2 1 (2 * t + 1) n = evOdd t n :=
  seq_eq_gen 1 (2 * t + 1) (memOdd t) (evOdd t)
    (strictMono_nat_of_lt_succ (fun n => by
      unfold evOdd; split_ifs <;> first | contradiction | omega))
    (fun n => by unfold evOdd memOdd; split_ifs <;> first | contradiction | omega)
    (fun x hx => by
      unfold memOdd at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ⟨0, by simp [evOdd]⟩
      · exact ⟨(x + 1 - 2 * t) / 2, by
          unfold evOdd; split_ifs <;> first | contradiction | omega⟩)
    (by simp [evOdd]) (by unfold evOdd; split_ifs <;> first | contradiction | omega)
    (fun x u v _ hx hu hv _ hs => by unfold memOdd at hx hu hv; omega)
    (fun x hx hnm => ⟨1, x - 1, Or.inl rfl, by unfold memOdd at hnm ⊢; omega, by omega,
      by omega⟩)

theorem period_odd (t : ℕ) (ht : 1 ≤ t) : HasPeriod (diff2 1 (2 * t + 1)) 1 := by
  refine ⟨⟨by omega, 1, fun n hn => ?_⟩, fun q hq => hq.1⟩
  unfold diff2
  simp only [seq_odd t ht]
  unfold evOdd; split_ifs <;> first | contradiction | omega

/-! Even `k = 2e ≥ 8` -/

/-- The finite part `{1} ∪ {even x ∈ [2e, 4e]} ∪ {4e + 3}`. -/
def memA (e x : ℕ) : Prop :=
  x = 1 ∨ (2 * e ≤ x ∧ x ≤ 4 * e ∧ x % 2 = 0) ∨ x = 4 * e + 3

/-- The residues mod `8e + 3` of the periodic part. -/
def memR (e r : ℕ) : Prop :=
  r = 1 ∨ r = 3 ∨ (2 * e ≤ r ∧ r ≤ 4 * e - 2 ∧ r % 2 = 0) ∨
    (4 * e + 5 ≤ r ∧ r ≤ 6 * e + 1 ∧ r % 2 = 1) ∨ r = 8 * e ∨ r = 8 * e + 2

/-- The periodic part. -/
def memP (e x : ℕ) : Prop := 4 * e + 5 ≤ x ∧ memR e (x % (8 * e + 3))

/-- Membership in `S_{1, 2e}`. -/
def memT (e x : ℕ) : Prop := memA e x ∨ memP e x

lemma memP_of (e Q r y : ℕ) (hr : memR e r) (hrm : r < 8 * e + 3)
    (hy : y = (8 * e + 3) * Q + r) (hy2 : 4 * e + 5 ≤ y) : memP e y := by
  have h : y % (8 * e + 3) = r := by
    rw [hy, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hrm
  exact ⟨hy2, by rw [h]; exact hr⟩

lemma resid (e y : ℕ) (he : 1 ≤ e) (hy : memT e y) :
    (memA e y ∧ y % (8 * e + 3) = y) ∨ memP e y := by
  rcases hy with hy | hy
  · left; refine ⟨hy, Nat.mod_eq_of_lt ?_⟩; unfold memA at hy; omega
  · right; exact hy

/-- No member is a sum of two distinct members. -/
lemma not_sum (e x a b : ℕ) (he : 4 ≤ e) (hx : memT e x) (ha : memT e a) (hb : memT e b)
    (hab : a < b) (hs : a + b = x) : False := by
  have e1 : (a % (8 * e + 3) + b % (8 * e + 3)) % (8 * e + 3) = x % (8 * e + 3) := by
    rw [← hs]; exact (Nat.mod_modEq a _).add (Nat.mod_modEq b _)
  have ra := resid e a (by omega) ha
  have rb := resid e b (by omega) hb
  have rx := resid e x (by omega) hx
  have hR : a % (8 * e + 3) + b % (8 * e + 3) < 2 * (8 * e + 3) := by
    have := Nat.mod_lt a (show 0 < 8 * e + 3 by omega)
    have := Nat.mod_lt b (show 0 < 8 * e + 3 by omega)
    omega
  have two := mod_two _ _ hR
  unfold memA memP memR at ra rb rx
  omega

lemma sum_of (e x a c : ℕ) (ha : memA e a) (hc : memP e c) (hac : a < c) (hs : a + c = x) :
    ∃ a b, memT e a ∧ memT e b ∧ a < b ∧ a + b = x :=
  ⟨a, c, Or.inl ha, Or.inr hc, hac, hs⟩

lemma memP_lt (e y : ℕ) (hr : memR e y) (hrm : y < 8 * e + 3) (hy2 : 4 * e + 5 ≤ y) :
    memP e y := memP_of e 0 y y hr hrm (by simp) hy2

/-- Every non-member above `2e` is a sum of two distinct members. -/
lemma is_sum (e x : ℕ) (he : 4 ≤ e) (hx : ¬ memT e x) (hx2 : 2 * e < x) :
    ∃ a b, memT e a ∧ memT e b ∧ a < b ∧ a + b = x := by
  have hxA : ¬ memA e x := fun h => hx (Or.inl h)
  have hxP : ¬ memP e x := fun h => hx (Or.inr h)
  unfold memA at hxA
  rcases Nat.lt_or_ge x (8 * e + 8) with hs | hs
  · have two := mod_two x (8 * e + 3) (by omega)
    unfold memP memR at hxP
    rcases (by omega : (x % 2 = 1 ∧ x ≤ 4 * e + 1) ∨ (x % 2 = 0 ∧ x ≤ 6 * e) ∨
      (x % 2 = 0 ∧ 6 * e + 2 ≤ x ∧ x ≤ 8 * e - 2) ∨
      (x % 2 = 1 ∧ 6 * e + 3 ≤ x ∧ x ≤ 8 * e + 1) ∨
      x = 8 * e + 3 ∨ x = 8 * e + 5 ∨ x = 8 * e + 7) with h | h | h | h | h | h | h
    · exact ⟨1, x - 1, Or.inl (by unfold memA; omega), Or.inl (by unfold memA; omega),
        by omega, by omega⟩
    · exact ⟨2 * e, x - 2 * e, Or.inl (by unfold memA; omega), Or.inl (by unfold memA; omega),
        by omega, by omega⟩
    · exact ⟨x - 4 * e, 4 * e, Or.inl (by unfold memA; omega), Or.inl (by unfold memA; omega),
        by omega, by omega⟩
    · rcases (by omega : x = 6 * e + 3 ∨ 6 * e + 5 ≤ x) with h' | h'
      · exact ⟨2 * e, x - 2 * e, Or.inl (by unfold memA; omega),
          Or.inl (by unfold memA; omega), by omega, by omega⟩
      · exact sum_of e x (2 * e) (x - 2 * e) (by unfold memA; omega)
          (memP_lt e _ (by unfold memR; omega) (by omega) (by omega)) (by omega) (by omega)
    · exact ⟨4 * e, 4 * e + 3, Or.inl (by unfold memA; omega), Or.inl (by unfold memA; omega),
        by omega, by omega⟩
    · exact sum_of e x (4 * e) (4 * e + 5) (by unfold memA; omega)
        (memP_lt e _ (by unfold memR; omega) (by omega) (by omega)) (by omega) (by omega)
    · exact sum_of e x (4 * e) (4 * e + 7) (by unfold memA; omega)
        (memP_lt e _ (by unfold memR; omega) (by omega) (by omega)) (by omega) (by omega)
  · have h1 := Nat.div_add_mod x (8 * e + 3)
    have h2 := Nat.mod_lt x (show 0 < 8 * e + 3 by omega)
    have h3 := mul_cases (8 * e + 3) (x / (8 * e + 3))
    have hQ : 1 ≤ x / (8 * e + 3) := by omega
    have h4 := mul_pred (8 * e + 3) (x / (8 * e + 3)) hQ
    have hρ : ¬ memR e (x % (8 * e + 3)) := fun h => hxP ⟨by omega, h⟩
    unfold memR at hρ
    rcases (by omega : x % (8 * e + 3) = 0 ∨
      (x % (8 * e + 3) % 2 = 0 ∧ 2 ≤ x % (8 * e + 3) ∧ x % (8 * e + 3) ≤ 2 * e - 2) ∨
      (x % (8 * e + 3) % 2 = 1 ∧ 5 ≤ x % (8 * e + 3) ∧ x % (8 * e + 3) ≤ 2 * e - 1) ∨
      (x % (8 * e + 3) % 2 = 1 ∧ 2 * e + 1 ≤ x % (8 * e + 3) ∧
        x % (8 * e + 3) ≤ 4 * e - 1) ∨
      x % (8 * e + 3) = 4 * e ∨ x % (8 * e + 3) = 4 * e + 1 ∨
      x % (8 * e + 3) = 4 * e + 2 ∨ x % (8 * e + 3) = 4 * e + 3 ∨
      x % (8 * e + 3) = 4 * e + 4 ∨
      (x % (8 * e + 3) % 2 = 0 ∧ 4 * e + 6 ≤ x % (8 * e + 3) ∧
        x % (8 * e + 3) ≤ 6 * e + 2) ∨
      (x % (8 * e + 3) % 2 = 0 ∧ 6 * e ≤ x % (8 * e + 3) ∧ x % (8 * e + 3) ≤ 8 * e - 2) ∨
      (x % (8 * e + 3) % 2 = 1 ∧ 6 * e + 3 ≤ x % (8 * e + 3) ∧
        x % (8 * e + 3) ≤ 8 * e + 1))
      with h | h | h | h | h | h | h | h | h | h | h | h
    · exact sum_of e x 1 (x - 1) (by unfold memA; omega)
        (memP_of e (x / (8 * e + 3) - 1) (8 * e + 2) _ (by unfold memR; omega) (by omega)
          (by omega) (by omega)) (by omega) (by omega)
    · exact sum_of e x (4 * e) (x - 4 * e) (by unfold memA; omega)
        (memP_of e (x / (8 * e + 3) - 1) (x % (8 * e + 3) + 4 * e + 3) _
          (by unfold memR; omega) (by omega) (by omega) (by omega)) (by omega) (by omega)
    · exact sum_of e x (4 * e + 3) (x - (4 * e + 3)) (by unfold memA; omega)
        (memP_of e (x / (8 * e + 3) - 1) (x % (8 * e + 3) + 4 * e) _
          (by unfold memR; omega) (by omega) (by omega) (by omega)) (by omega) (by omega)
    · exact sum_of e x 1 (x - 1) (by unfold memA; omega)
        (memP_of e (x / (8 * e + 3)) (x % (8 * e + 3) - 1) _
          (by unfold memR; omega) (by omega) (by omega) (by omega)) (by omega) (by omega)
    · exact sum_of e x (4 * e + 3) (x - (4 * e + 3)) (by unfold memA; omega)
        (memP_of e (x / (8 * e + 3) - 1) (8 * e) _
          (by unfold memR; omega) (by omega) (by omega) (by omega)) (by omega) (by omega)
    · exact sum_of e x (4 * e) (x - 4 * e) (by unfold memA; omega)
        (memP_of e (x / (8 * e + 3)) 1 _
          (by unfold memR; omega) (by omega) (by omega) (by omega)) (by omega) (by omega)
    · exact sum_of e x (4 * e + 3) (x - (4 * e + 3)) (by unfold memA; omega)
        (memP_of e (x / (8 * e + 3) - 1) (8 * e + 2) _
          (by unfold memR; omega) (by omega) (by omega) (by omega)) (by omega) (by omega)
    · exact sum_of e x (4 * e) (x - 4 * e) (by unfold memA; omega)
        (memP_of e (x / (8 * e + 3)) 3 _
          (by unfold memR; omega) (by omega) (by omega) (by omega)) (by omega) (by omega)
    · exact sum_of e x (4 * e + 3) (x - (4 * e + 3)) (by unfold memA; omega)
        (memP_of e (x / (8 * e + 3)) 1 _
          (by unfold memR; omega) (by omega) (by omega) (by omega)) (by omega) (by omega)
    · exact sum_of e x 1 (x - 1) (by unfold memA; omega)
        (memP_of e (x / (8 * e + 3)) (x % (8 * e + 3) - 1) _
          (by unfold memR; omega) (by omega) (by omega) (by omega)) (by omega) (by omega)
    · exact sum_of e x (4 * e) (x - 4 * e) (by unfold memA; omega)
        (memP_of e (x / (8 * e + 3)) (x % (8 * e + 3) - 4 * e) _
          (by unfold memR; omega) (by omega) (by omega) (by omega)) (by omega) (by omega)
    · exact sum_of e x (4 * e + 3) (x - (4 * e + 3)) (by unfold memA; omega)
        (memP_of e (x / (8 * e + 3)) (x % (8 * e + 3) - (4 * e + 3)) _
          (by unfold memR; omega) (by omega) (by omega) (by omega)) (by omega) (by omega)

/-! The enumeration: blocks of `2e + 3` entries -/

/-- Entry `r < 2e + 3` of the first block of the periodic part. -/
def Bv (e r : ℕ) : ℕ :=
  if r ≤ e - 2 then 4 * e + 5 + 2 * r else if r ≤ e + 2 then 6 * e + 2 + 2 * r
  else 8 * e - 3 + 2 * r

/-- Entry `j` of the periodic part: block `j / (2e + 3)`, offset `j % (2e + 3)`. -/
def eP (e j : ℕ) : ℕ := Bv e (j % (2 * e + 3)) + (8 * e + 3) * (j / (2 * e + 3))

/-- The explicit form of the sequence `S_{1, 2e}`. -/
def ev (e n : ℕ) : ℕ :=
  if n = 0 then 1 else if n ≤ e + 1 then 2 * e + 2 * n - 2 else if n = e + 2 then 4 * e + 3
  else eP e (n - (e + 3))

/-- The differences in a block. -/
def Dv (e r : ℕ) : ℕ :=
  if r = e - 2 then 2 * e - 1 else if r = e + 2 then 2 * e - 3 else if r = 2 * e + 2 then 7
  else 2

lemma eP_block (e q r : ℕ) (hr : r < 2 * e + 3) :
    eP e ((2 * e + 3) * q + r) = Bv e r + (8 * e + 3) * q := by
  unfold eP
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
    add_zero]

lemma eP_zero (e : ℕ) (he : 4 ≤ e) : eP e 0 = 4 * e + 5 := by
  have := eP_block e 0 0 (by omega)
  rw [mul_zero, add_zero] at this
  rw [this]; unfold Bv; split_ifs <;> first | contradiction | omega

lemma eP_lt_succ (e j : ℕ) (he : 4 ≤ e) : eP e j < eP e (j + 1) := by
  obtain ⟨q, r, hr, rfl⟩ := exists_block (2 * e + 3) j (by omega)
  rcases (by omega : r + 1 < 2 * e + 3 ∨ r + 1 = 2 * e + 3) with h | h
  · rw [eP_block e q r hr, show (2 * e + 3) * q + r + 1 = (2 * e + 3) * q + (r + 1) by ring,
      eP_block e q (r + 1) h]
    unfold Bv; split_ifs <;> first | contradiction | omega
  · rw [eP_block e q r hr, show (2 * e + 3) * q + r + 1 = (2 * e + 3) * (q + 1) + 0 by
      rw [mul_add]; omega, eP_block e (q + 1) 0 (by omega), mul_add]
    unfold Bv; split_ifs <;> first | contradiction | omega

lemma eP_mem (e j : ℕ) (he : 4 ≤ e) : memP e (eP e j) := by
  obtain ⟨q, r, hr, rfl⟩ := exists_block (2 * e + 3) j (by omega)
  rw [eP_block e q r hr]
  have hq : (8 * e + 3) * (q + 1) = (8 * e + 3) * q + (8 * e + 3) := by ring
  unfold Bv
  split_ifs with h1 h2
  · exact memP_of e q (4 * e + 5 + 2 * r) _ (by unfold memR; omega) (by omega) (by omega)
      (by omega)
  · rcases (by omega : r ≤ e ∨ e + 1 ≤ r) with h3 | h3
    · exact memP_of e q (6 * e + 2 + 2 * r) _ (by unfold memR; omega) (by omega) (by omega)
        (by omega)
    · exact memP_of e (q + 1) (6 * e + 2 + 2 * r - (8 * e + 3)) _ (by unfold memR; omega)
        (by omega) (by omega) (by omega)
  · exact memP_of e (q + 1) (8 * e - 3 + 2 * r - (8 * e + 3)) _ (by unfold memR; omega)
      (by omega) (by omega) (by omega)

lemma eP_surj (e x : ℕ) (he : 4 ≤ e) (hx : memP e x) : ∃ j, eP e j = x := by
  obtain ⟨hx1, hx2⟩ := hx
  have h1 := Nat.div_add_mod x (8 * e + 3)
  have h2 := Nat.mod_lt x (show 0 < 8 * e + 3 by omega)
  have h3 := mul_cases (8 * e + 3) (x / (8 * e + 3))
  unfold memR at hx2
  rcases hx2 with h | h | h | h | h | h
  · have hQ : 1 ≤ x / (8 * e + 3) := by omega
    have h4 := mul_pred (8 * e + 3) (x / (8 * e + 3)) hQ
    refine ⟨(2 * e + 3) * (x / (8 * e + 3) - 1) + (e + 1), ?_⟩
    rw [eP_block e _ _ (by omega)]; unfold Bv; split_ifs <;> first | contradiction | omega
  · have hQ : 1 ≤ x / (8 * e + 3) := by omega
    have h4 := mul_pred (8 * e + 3) (x / (8 * e + 3)) hQ
    refine ⟨(2 * e + 3) * (x / (8 * e + 3) - 1) + (e + 2), ?_⟩
    rw [eP_block e _ _ (by omega)]; unfold Bv; split_ifs <;> first | contradiction | omega
  · have hQ : 1 ≤ x / (8 * e + 3) := by omega
    have h4 := mul_pred (8 * e + 3) (x / (8 * e + 3)) hQ
    refine ⟨(2 * e + 3) * (x / (8 * e + 3) - 1) + (x % (8 * e + 3) + 6) / 2, ?_⟩
    rw [eP_block e _ _ (by omega)]; unfold Bv; split_ifs <;> first | contradiction | omega
  · refine ⟨(2 * e + 3) * (x / (8 * e + 3)) + (x % (8 * e + 3) - (4 * e + 5)) / 2, ?_⟩
    rw [eP_block e _ _ (by omega)]; unfold Bv; split_ifs <;> first | contradiction | omega
  · refine ⟨(2 * e + 3) * (x / (8 * e + 3)) + (e - 1), ?_⟩
    rw [eP_block e _ _ (by omega)]; unfold Bv; split_ifs <;> first | contradiction | omega
  · refine ⟨(2 * e + 3) * (x / (8 * e + 3)) + e, ?_⟩
    rw [eP_block e _ _ (by omega)]; unfold Bv; split_ifs <;> first | contradiction | omega

lemma ev_P (e j : ℕ) : ev e (e + 3 + j) = eP e j := by
  unfold ev
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  congr 1; omega

lemma ev_lt_succ (e n : ℕ) (he : 4 ≤ e) : ev e n < ev e (n + 1) := by
  rcases (by omega : n ≤ e + 1 ∨ n = e + 2 ∨ e + 3 ≤ n) with h | h | h
  · unfold ev; split_ifs <;> first | contradiction | omega
  · subst h
    rw [show e + 2 + 1 = e + 3 + 0 by ring, ev_P, eP_zero e he]
    unfold ev; split_ifs <;> first | contradiction | omega
  · obtain ⟨j, rfl⟩ : ∃ j, n = e + 3 + j := ⟨n - (e + 3), by omega⟩
    rw [show e + 3 + j + 1 = e + 3 + (j + 1) by ring, ev_P, ev_P]
    exact eP_lt_succ e j he

lemma ev_mono (e : ℕ) (he : 4 ≤ e) : StrictMono (ev e) :=
  strictMono_nat_of_lt_succ (fun n => ev_lt_succ e n he)

lemma ev_mem (e n : ℕ) (he : 4 ≤ e) : memT e (ev e n) := by
  rcases (by omega : n ≤ e + 2 ∨ e + 3 ≤ n) with h | h
  · left; unfold ev memA; split_ifs <;> first | contradiction | omega
  · obtain ⟨j, rfl⟩ : ∃ j, n = e + 3 + j := ⟨n - (e + 3), by omega⟩
    rw [ev_P]; right; exact eP_mem e j he

lemma ev_surj (e x : ℕ) (he : 4 ≤ e) (hx : memT e x) : ∃ n, ev e n = x := by
  rcases hx with hx | hx
  · unfold memA at hx
    rcases hx with hx | hx | hx
    · exact ⟨0, by unfold ev; split_ifs <;> first | contradiction | omega⟩
    · exact ⟨(x - 2 * e) / 2 + 1, by
        unfold ev; split_ifs <;> first | contradiction | omega⟩
    · exact ⟨e + 2, by unfold ev; split_ifs <;> first | contradiction | omega⟩
  · obtain ⟨j, hj⟩ := eP_surj e x he hx
    exact ⟨e + 3 + j, by rw [ev_P]; exact hj⟩

/-- The sequence `S_{1, 2e}` is the explicit enumeration. -/
theorem seq_fam (e : ℕ) (he : 4 ≤ e) : ∀ n, sumfree2 1 (2 * e) n = ev e n :=
  seq_eq_gen 1 (2 * e) (memT e) (ev e) (ev_mono e he) (fun n => ev_mem e n he)
    (fun x hx => ev_surj e x he hx) (by unfold ev; simp)
    (by unfold ev; split_ifs <;> first | contradiction | omega)
    (fun x u v _ hx hu hv huv hs => not_sum e x u v he hx hu hv huv hs)
    (fun x hx hnm => is_sum e x he hnm hx)

lemma diff_any (e j : ℕ) (he : 4 ≤ e) :
    diff2 1 (2 * e) (e + 3 + j) = Dv e (j % (2 * e + 3)) := by
  obtain ⟨q, r, hr, rfl⟩ := exists_block (2 * e + 3) j (by omega)
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  unfold diff2
  rw [seq_fam e he, seq_fam e he,
    show e + 3 + ((2 * e + 3) * q + r) + 1 = e + 3 + ((2 * e + 3) * q + r + 1) by ring,
    ev_P, ev_P]
  rcases (by omega : r + 1 < 2 * e + 3 ∨ r + 1 = 2 * e + 3) with h | h
  · rw [show (2 * e + 3) * q + r + 1 = (2 * e + 3) * q + (r + 1) by ring, eP_block e q _ h,
      eP_block e q r hr]
    unfold Bv Dv; split_ifs <;> first | contradiction | omega
  · rw [show (2 * e + 3) * q + r + 1 = (2 * e + 3) * (q + 1) + 0 by rw [mul_add]; omega,
      eP_block e _ 0 (by omega), eP_block e q r hr, mul_add]
    unfold Bv Dv; split_ifs <;> first | contradiction | omega

lemma diff_per (e n : ℕ) (he : 4 ≤ e) (hn : e + 3 ≤ n) :
    diff2 1 (2 * e) (n + (2 * e + 3)) = diff2 1 (2 * e) n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = e + 3 + j := ⟨n - (e + 3), by omega⟩
  rw [show e + 3 + j + (2 * e + 3) = e + 3 + ((2 * e + 3) * 1 + j) by ring, diff_any e _ he,
    diff_any e _ he, Nat.mul_add_mod]

/-- Even `k = 2e ≥ 8`: period `k + 3`. -/
theorem family (e : ℕ) (he : 4 ≤ e) : HasPeriod (diff2 1 (2 * e)) (2 * e + 3) := by
  refine ⟨⟨by omega, e + 3, fun n hn => diff_per e n he hn⟩, ?_⟩
  rintro q ⟨hq, K, hK⟩
  by_contra hlt
  rw [not_le] at hlt
  have hKle : K ≤ (2 * e + 3) * K := Nat.le_mul_of_pos_left K (by omega)
  rcases (by omega : e = 4 ∨ 5 ≤ e) with h4 | h5
  · have h := hK (e + 3 + ((2 * e + 3) * K + (e + 2))) (by omega)
    rw [show e + 3 + ((2 * e + 3) * K + (e + 2)) + q = e + 3 + ((2 * e + 3) * K + (e + 2 + q))
      by ring, diff_any e _ he, diff_any e _ he, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (show e + 2 < 2 * e + 3 by omega)] at h
    have two := mod_two (e + 2 + q) (2 * e + 3) (by omega)
    unfold Dv at h
    split_ifs at h <;> first | contradiction | omega
  · have h := hK (e + 3 + ((2 * e + 3) * K + (e - 2))) (by omega)
    rw [show e + 3 + ((2 * e + 3) * K + (e - 2)) + q = e + 3 + ((2 * e + 3) * K + (e - 2 + q))
      by ring, diff_any e _ he, diff_any e _ he, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (show e - 2 < 2 * e + 3 by omega)] at h
    have two := mod_two (e - 2 + q) (2 * e + 3) (by omega)
    unfold Dv at h
    split_ifs at h <;> first | contradiction | omega

/-! Small `k = 2, 4, 6`: explicit lists -/

/-- Membership in `A ∪ {x ≥ L : x mod m ∈ R}`. -/
abbrev memL (A R : List ℕ) (L m x : ℕ) : Prop := x ∈ A ∨ (L ≤ x ∧ x % m ∈ R)

lemma not_sumL (A R : List ℕ) (L m : ℕ) (hAL : ∀ y ∈ A, y < L)
    (hN0 : ∀ a ∈ A, ∀ b ∈ A, a < b → ¬ memL A R L m (a + b))
    (hN1 : ∀ a ∈ A, ∀ r ∈ R, (a + r) % m ∉ R)
    (hN2 : ∀ q ∈ R, ∀ r ∈ R, (q + r) % m ∉ R)
    (x a b : ℕ) (hx : memL A R L m x) (ha : memL A R L m a) (hb : memL A R L m b)
    (hab : a < b) (hs : a + b = x) : False := by
  rcases hb with hbA | ⟨hbL, hbR⟩
  · have hbl := hAL b hbA
    have haA : a ∈ A := by
      rcases ha with haA | ⟨haL, _⟩
      · exact haA
      · omega
    exact hN0 a haA b hbA hab (by rw [hs]; exact hx)
  · have hxR : x % m ∈ R := by
      rcases hx with hxA | ⟨_, hxR⟩
      · have := hAL x hxA; omega
      · exact hxR
    rcases ha with haA | ⟨haL, haR⟩
    · refine hN1 a haA (b % m) hbR ?_
      rw [Nat.add_mod_mod, hs]; exact hxR
    · refine hN2 (a % m) haR (b % m) hbR ?_
      have e1 : (a % m + b % m) % m = (a + b) % m :=
        (Nat.mod_modEq a m).add (Nat.mod_modEq b m)
      rw [e1, hs]; exact hxR

lemma is_sumL (A R : List ℕ) (L m h X0 : ℕ) (S W : List (ℕ × ℕ)) (hm : 0 < m)
    (hL : 0 < L) (hLX : L ≤ X0)
    (hS : ∀ t ∈ S, memL A R L m t.1 ∧ memL A R L m t.2 ∧ t.1 < t.2)
    (hScov : ∀ x, x < X0 → h < x → ¬ memL A R L m x → ∃ t ∈ S, t.1 + t.2 = x)
    (hW : ∀ t ∈ W, memL A R L m t.1 ∧ t.2 ∈ R ∧ t.2 < m ∧ t.1 + t.1 + L ≤ X0)
    (hWcov : ∀ ρ, ρ < m → ρ ∉ R → ∃ t ∈ W, (t.1 + t.2) % m = ρ) :
    ∀ x, h < x → ¬ memL A R L m x → ∃ a b, memL A R L m a ∧ memL A R L m b ∧ a < b ∧
      a + b = x := by
  intro x hx hnm
  rcases Nat.lt_or_ge x X0 with hlt | hge
  · obtain ⟨⟨a, b⟩, ht, hs⟩ := hScov x hlt hx hnm
    obtain ⟨h1, h2, h3⟩ := hS _ ht
    exact ⟨a, b, h1, h2, h3, hs⟩
  · have hρ : x % m ∉ R := fun hR => hnm (Or.inr ⟨by omega, hR⟩)
    obtain ⟨⟨a, r⟩, ht, hmod⟩ := hWcov (x % m) (Nat.mod_lt _ hm) hρ
    obtain ⟨h1, h2, h3, h4⟩ := hW _ ht
    refine ⟨a, x - a, h1, Or.inr ⟨by omega, ?_⟩, by omega, by omega⟩
    have e1 : (x - a + a) % m = (r + a) % m := by
      rw [show x - a + a = x by omega, show r + a = a + r by ring]
      exact hmod.symm
    have e2 : (x - a) % m = r % m := Nat.ModEq.add_right_cancel' a e1
    rw [e2, Nat.mod_eq_of_lt h3]
    exact h2

/-- Entry `j` of the periodic part: block `j / p`, offset `j mod p`, with `p` the length of `B`. -/
def ePL (B : List ℕ) (m j : ℕ) : ℕ := B.getD (j % B.length) 0 + m * (j / B.length)

/-- The entries of `A`, followed by the periodic part. -/
def eL (A B : List ℕ) (m n : ℕ) : ℕ :=
  if n < A.length then A.getD n 0 else ePL B m (n - A.length)

/-- First differences of `eL`. -/
def DeL (A B : List ℕ) (m n : ℕ) : ℕ := eL A B m (n + 1) - eL A B m n

lemma ePL_block (B : List ℕ) (m q r : ℕ) (hr : r < B.length) :
    ePL B m (B.length * q + r) = B.getD r 0 + m * q := by
  unfold ePL
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
    add_zero]

lemma eL_A (A B : List ℕ) (m n : ℕ) (hn : n < A.length) : eL A B m n = A.getD n 0 := by
  unfold eL; rw [if_pos hn]

lemma eL_P (A B : List ℕ) (m j : ℕ) : eL A B m (A.length + j) = ePL B m j := by
  unfold eL
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

lemma ePL_lt_succ (B : List ℕ) (m : ℕ) (hp : 0 < B.length)
    (hB : ∀ r, r < B.length - 1 → B.getD r 0 < B.getD (r + 1) 0)
    (hBm : B.getD (B.length - 1) 0 < B.getD 0 0 + m) (j : ℕ) :
    ePL B m j < ePL B m (j + 1) := by
  obtain ⟨q, r, hr, rfl⟩ := exists_block B.length j hp
  rcases (by omega : r + 1 < B.length ∨ r + 1 = B.length) with h | h
  · rw [ePL_block B m q r hr, show B.length * q + r + 1 = B.length * q + (r + 1) by ring,
      ePL_block B m q (r + 1) h]
    have := hB r (by omega)
    omega
  · rw [ePL_block B m q r hr, show B.length * q + r + 1 = B.length * (q + 1) + 0 by
      rw [mul_add]; omega, ePL_block B m (q + 1) 0 hp, mul_add]
    obtain rfl : r = B.length - 1 := by omega
    omega

lemma eL_mono (A B : List ℕ) (m : ℕ) (hp : 0 < B.length)
    (hA : ∀ i, i < A.length - 1 → A.getD i 0 < A.getD (i + 1) 0)
    (hAB : A.getD (A.length - 1) 0 < B.getD 0 0)
    (hB : ∀ r, r < B.length - 1 → B.getD r 0 < B.getD (r + 1) 0)
    (hBm : B.getD (B.length - 1) 0 < B.getD 0 0 + m) : StrictMono (eL A B m) := by
  refine strictMono_nat_of_lt_succ (fun n => ?_)
  rcases (by omega : n + 1 < A.length ∨ n + 1 = A.length ∨ A.length ≤ n) with h | h | h
  · rw [eL_A A B m n (by omega), eL_A A B m (n + 1) h]
    exact hA n (by omega)
  · rw [eL_A A B m n (by omega), show n + 1 = A.length + (B.length * 0 + 0) by omega, eL_P,
      ePL_block B m 0 0 hp]
    obtain rfl : n = A.length - 1 := by omega
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, n = A.length + j := ⟨n - A.length, by omega⟩
    rw [show A.length + j + 1 = A.length + (j + 1) by ring, eL_P, eL_P]
    exact ePL_lt_succ B m hp hB hBm j

lemma eL_mem (A B R : List ℕ) (L m : ℕ) (hp : 0 < B.length)
    (hAm : ∀ i, i < A.length → memL A R L m (A.getD i 0))
    (hBL : ∀ r, r < B.length → L ≤ B.getD r 0)
    (hBR : ∀ r, r < B.length → B.getD r 0 % m ∈ R) (n : ℕ) : memL A R L m (eL A B m n) := by
  rcases Nat.lt_or_ge n A.length with h | h
  · rw [eL_A A B m n h]; exact hAm n h
  · obtain ⟨j, rfl⟩ : ∃ j, n = A.length + j := ⟨n - A.length, by omega⟩
    obtain ⟨q, r, hr, rfl⟩ := exists_block B.length j hp
    rw [eL_P, ePL_block B m q r hr]
    right
    refine ⟨?_, ?_⟩
    · have := hBL r hr; omega
    · rw [Nat.add_mul_mod_self_left]; exact hBR r hr

lemma eL_surj (A B R : List ℕ) (L m : ℕ)
    (hAs : ∀ y ∈ A, ∃ i, i < A.length ∧ A.getD i 0 = y)
    (hRs : ∀ ρ ∈ R, ∃ r, r < B.length ∧ B.getD r 0 % m = ρ)
    (hBLm : ∀ r, r < B.length → B.getD r 0 < L + m) (x : ℕ) (hx : memL A R L m x) :
    ∃ n, eL A B m n = x := by
  rcases hx with hx | ⟨hxL, hxR⟩
  · obtain ⟨i, hi, hiy⟩ := hAs x hx
    exact ⟨i, by rw [eL_A A B m i hi]; exact hiy⟩
  · obtain ⟨r, hr, hrx⟩ := hRs _ hxR
    have hb := hBLm r hr
    have hge : B.getD r 0 ≤ x := by
      by_contra hlt
      have h1 : (B.getD r 0 - x) % m = 0 := Nat.sub_mod_eq_zero_of_mod_eq hrx
      have h4 : B.getD r 0 - x < m := by omega
      rw [Nat.mod_eq_of_lt h4] at h1
      omega
    have h2 : (x - B.getD r 0) % m = 0 := Nat.sub_mod_eq_zero_of_mod_eq hrx.symm
    have h3 := Nat.div_add_mod (x - B.getD r 0) m
    refine ⟨A.length + (B.length * ((x - B.getD r 0) / m) + r), ?_⟩
    rw [eL_P, ePL_block B m _ r hr]
    omega

lemma eL_shift (A B : List ℕ) (m : ℕ) (hp : 0 < B.length) (n : ℕ) (hn : A.length ≤ n) :
    eL A B m (n + B.length) = eL A B m n + m := by
  obtain ⟨j, rfl⟩ : ∃ j, n = A.length + j := ⟨n - A.length, by omega⟩
  obtain ⟨q, r, hr, rfl⟩ := exists_block B.length j hp
  rw [show A.length + (B.length * q + r) + B.length = A.length + (B.length * (q + 1) + r) by
    rw [mul_add]; omega, eL_P, eL_P, ePL_block B m _ r hr, ePL_block B m _ r hr, mul_add]
  omega

lemma eL_shift_mul (A B : List ℕ) (m : ℕ) (hp : 0 < B.length) (K : ℕ) :
    ∀ n, A.length ≤ n → eL A B m (n + B.length * K) = eL A B m n + m * K := by
  induction K with
  | zero => intro n _; simp
  | succ K ih =>
    intro n hn
    rw [show n + B.length * (K + 1) = n + B.length * K + B.length by ring,
      eL_shift A B m hp _ (by omega), ih n hn]
    ring

lemma DeL_shift_mul (A B : List ℕ) (m : ℕ) (hp : 0 < B.length) (K n : ℕ)
    (hn : A.length ≤ n) : DeL A B m (n + B.length * K) = DeL A B m n := by
  unfold DeL
  rw [show n + B.length * K + 1 = n + 1 + B.length * K by ring,
    eL_shift_mul A B m hp K (n + 1) (by omega), eL_shift_mul A B m hp K n hn]
  omega

/-- The period from the explicit form of the sequence. -/
theorem finalL (a b : ℕ) (A B : List ℕ) (m p : ℕ) (hpB : B.length = p) (hp : 0 < p)
    (hseq : ∀ n, sumfree2 a b n = eL A B m n)
    (hpmin : ∀ q, q < p → 0 < q → ∃ j, j < p ∧
      DeL A B m (A.length + j + q) ≠ DeL A B m (A.length + j)) :
    HasPeriod (diff2 a b) p := by
  subst hpB
  have hD : ∀ n, diff2 a b n = DeL A B m n := by
    intro n; unfold diff2 DeL; rw [hseq, hseq]
  have hper : ∀ n, A.length ≤ n → diff2 a b (n + B.length) = diff2 a b n := by
    intro n hn
    rw [hD, hD]
    have := DeL_shift_mul A B m hp 1 n hn
    rwa [mul_one] at this
  refine ⟨⟨hp, A.length, hper⟩, ?_⟩
  rintro q ⟨hq, K, hK⟩
  by_contra hlt
  obtain ⟨j, hj, hne⟩ := hpmin q (by omega) hq
  have hKle : K ≤ B.length * K := Nat.le_mul_of_pos_left K hp
  have h1 := hK (A.length + j + B.length * K) (by omega)
  rw [hD, hD, show A.length + j + B.length * K + q = A.length + j + q + B.length * K by ring,
    DeL_shift_mul A B m hp K _ (by omega), DeL_shift_mul A B m hp K _ (by omega)] at h1
  exact hne h1

/-- The small cases from the data: `A` (initial entries), `B` (first period of the rest), `R`
(residues mod `m`), `L` (first entry of `B`), witness tables `S` and `W` below and above `X0`. -/
theorem small_gen (k : ℕ) (A B R : List ℕ) (L m p X0 : ℕ) (S W : List (ℕ × ℕ))
    (hpB : B.length = p) (hp : 0 < p) (hm : 0 < m) (hL : 0 < L) (hLX : L ≤ X0)
    (hA : ∀ i, i < A.length - 1 → A.getD i 0 < A.getD (i + 1) 0)
    (hAB : A.getD (A.length - 1) 0 < B.getD 0 0)
    (hB : ∀ r, r < B.length - 1 → B.getD r 0 < B.getD (r + 1) 0)
    (hBm : B.getD (B.length - 1) 0 < B.getD 0 0 + m)
    (hAm : ∀ i, i < A.length → memL A R L m (A.getD i 0))
    (hBL : ∀ r, r < B.length → L ≤ B.getD r 0)
    (hBR : ∀ r, r < B.length → B.getD r 0 % m ∈ R)
    (hAs : ∀ y ∈ A, ∃ i, i < A.length ∧ A.getD i 0 = y)
    (hRs : ∀ ρ ∈ R, ∃ r, r < B.length ∧ B.getD r 0 % m = ρ)
    (hBLm : ∀ r, r < B.length → B.getD r 0 < L + m)
    (h0 : eL A B m 0 = 1) (h1 : eL A B m 1 = k)
    (hAL : ∀ y ∈ A, y < L)
    (hN0 : ∀ a ∈ A, ∀ b ∈ A, a < b → ¬ memL A R L m (a + b))
    (hN1 : ∀ a ∈ A, ∀ r ∈ R, (a + r) % m ∉ R)
    (hN2 : ∀ q ∈ R, ∀ r ∈ R, (q + r) % m ∉ R)
    (hS : ∀ t ∈ S, memL A R L m t.1 ∧ memL A R L m t.2 ∧ t.1 < t.2)
    (hScov : ∀ x, x < X0 → k < x → ¬ memL A R L m x → ∃ t ∈ S, t.1 + t.2 = x)
    (hW : ∀ t ∈ W, memL A R L m t.1 ∧ t.2 ∈ R ∧ t.2 < m ∧ t.1 + t.1 + L ≤ X0)
    (hWcov : ∀ ρ, ρ < m → ρ ∉ R → ∃ t ∈ W, (t.1 + t.2) % m = ρ)
    (hpmin : ∀ q, q < p → 0 < q → ∃ j, j < p ∧
      DeL A B m (A.length + j + q) ≠ DeL A B m (A.length + j)) :
    HasPeriod (diff2 1 k) p := by
  have hp' : 0 < B.length := by omega
  refine finalL 1 k A B m p hpB hp ?_ hpmin
  exact seq_eq_gen 1 k (memL A R L m) (eL A B m) (eL_mono A B m hp' hA hAB hB hBm)
    (eL_mem A B R L m hp' hAm hBL hBR) (eL_surj A B R L m hAs hRs hBLm) h0 h1
    (fun x u v _ hx hu hv huv hs => not_sumL A R L m hAL hN0 hN1 hN2 x u v hx hu hv huv hs)
    (is_sumL A R L m k X0 S W hm hL hLX hS hScov hW hWcov)

theorem small2 : HasPeriod (diff2 1 2) 1 :=
  small_gen 2 [1, 2] [4] [1] 4 3 1 8 [(1, 2), (1, 4), (2, 4)] [(2, 1), (1, 1)]
    rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem small4 : HasPeriod (diff2 1 4) 4 :=
  small_gen 4 [1, 4, 6, 8] [11, 13, 16, 18] [11, 1, 4, 6] 11 12 4 27
    [(1, 4), (1, 6), (1, 8), (4, 6), (1, 11), (1, 13), (4, 11), (1, 16), (1, 18), (4, 16),
      (8, 13), (4, 18), (1, 23), (1, 25)]
    [(1, 11), (1, 1), (4, 11), (1, 4), (1, 6), (4, 4), (8, 1), (4, 6)]
    rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem small6 : HasPeriod (diff2 1 6) 3 :=
  small_gen 6 [1, 6, 8, 10, 12] [15, 17, 19] [6, 8, 1] 15 9 3 39
    [(1, 6), (1, 8), (1, 10), (1, 12), (6, 8), (1, 15), (1, 17), (1, 19), (6, 15), (10, 12),
      (6, 17), (1, 24), (1, 26), (1, 28), (6, 24), (12, 19), (6, 26), (1, 33), (1, 35),
      (1, 37)]
    [(1, 8), (1, 1), (6, 6), (12, 1), (6, 8), (1, 6)]
    rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-! Main theorem -/

/-- Queneau's period formula for the 0-additive sequences with base `{1, k}`. -/
theorem queneau1 : Queneau1 := by
  intro k hk
  rcases (by omega : k % 2 = 1 ∨ k = 2 ∨ k = 4 ∨ k = 6 ∨ (k % 2 = 0 ∧ 8 ≤ k)) with
    h | h | h | h | h
  · obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t + 1 := ⟨k / 2, by omega⟩
    rw [show P01 (2 * t + 1) = 1 by unfold P01; rw [if_pos (Or.inl (by omega))]]
    exact period_odd t (by omega)
  · subst h; rw [show P01 2 = 1 by decide]; exact small2
  · subst h; rw [show P01 4 = 4 by decide]; exact small4
  · subst h; rw [show P01 6 = 3 by decide]; exact small6
  · obtain ⟨e, rfl⟩ : ∃ e, k = 2 * e := ⟨k / 2, by omega⟩
    rw [show P01 (2 * e) = 2 * e + 3 by
      unfold P01; split_ifs <;> first | contradiction | omega]
    exact family e (by omega)

end Queneau
