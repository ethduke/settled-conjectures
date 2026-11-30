import Mathlib

/-!
Corrected form of Conjecture 4 of Daan van Berkel and Wieb Bosma, On t-sumfree sequences,
arXiv:2609.16843v2 (https://arxiv.org/abs/2609.16843). Credit: @ethduke

For every `d ≥ 6` the greedy strict 3-sumfree sequence `S_{1, d-1, 2d-1}` has preperiod length
`d + 3`, period length `d` and modulus `8d - 3` (the paper prints `8d - 1`).

Proof outline. With `M = 8d - 3` the set of entries is
`T_d = {1, d-1, 2d-1} ∪ [2d, 3d-2] ∪ {4d-1} ∪ {x ≥ 10d-5 : x mod M ∈ [2d-2, 3d-3]}`.
* `not_sum`: no element of `T_d` above `2d - 1` is a sum of three distinct elements of `T_d`
  (size bounds for the finite part, residues mod `M` for the periodic part).
* `is_sum`: every other integer above `2d - 1` is such a sum (explicit witnesses; the value
  `8d - 3 = (2d+2) + (3d-3) + (3d-2)` is where `d ≥ 6` is used).
* `seq_eq`: the sequence is the increasing enumeration `e d` of `T_d` (strong induction with the
  greedy rule `step`).
* `family`: the period, preperiod and modulus are read off from `e d`.
-/

namespace OMA.S_arxiv_2609_16843

/-- The greedy, strict 3-sumfree sequence `S_{f,g,h}`, indexed from `0`. -/
noncomputable def sumfree3 (f g h : ℕ) : ℕ → ℕ
  | 0 => f
  | 1 => g
  | 2 => h
  | n + 3 => sInf {x : ℕ | sumfree3 f g h (n + 2) < x ∧
      ¬ ∃ i j l : Fin (n + 3), i < j ∧ j < l ∧
        sumfree3 f g h i + sumfree3 f g h j + sumfree3 f g h l = x}

/-- The first difference sequence `D`. -/
noncomputable def diff (f g h : ℕ) (n : ℕ) : ℕ :=
  sumfree3 f g h (n + 1) - sumfree3 f g h n

/-- `D` is ultimately periodic. -/
def UltimatelyPeriodic (D : ℕ → ℕ) : Prop :=
  ∃ k p : ℕ, 0 < p ∧ ∀ n, k ≤ n → D (n + p) = D n

end OMA.S_arxiv_2609_16843

namespace OMA.VBB16843Family

open OMA.S_arxiv_2609_16843

/-! The greedy rule -/

lemma step (f g h n v : ℕ) (h1 : sumfree3 f g h (n + 2) < v)
    (h2 : ¬ ∃ i j l : Fin (n + 3), i < j ∧ j < l ∧
      sumfree3 f g h i + sumfree3 f g h j + sumfree3 f g h l = v)
    (h3 : ∀ x, sumfree3 f g h (n + 2) < x → x < v → ∃ i j l : Fin (n + 3), i < j ∧ j < l ∧
      sumfree3 f g h i + sumfree3 f g h j + sumfree3 f g h l = x) :
    sumfree3 f g h (n + 3) = v := by
  rw [sumfree3]
  refine le_antisymm (Nat.sInf_le ?_) (le_csInf ⟨v, ?_⟩ ?_)
  · exact ⟨h1, h2⟩
  · exact ⟨h1, h2⟩
  · rintro x ⟨hx1, hx2⟩
    by_contra hlt
    exact hx2 (h3 x hx1 (by omega))

/-! The explicit set `T_d` (with `M = 8d - 3`) -/

/-- The finite part `{1, d-1, 2d-1} ∪ [2d, 3d-2] ∪ {4d-1}`. -/
def memA (d x : ℕ) : Prop :=
  x = 1 ∨ x = d - 1 ∨ x = 2 * d - 1 ∨ (2 * d ≤ x ∧ x ≤ 3 * d - 2) ∨ x = 4 * d - 1

/-- The periodic part: `x ≥ 10d - 5` with residue mod `8d - 3` in `[2d - 2, 3d - 3]`. -/
def memP (d x : ℕ) : Prop :=
  10 * d - 5 ≤ x ∧ 2 * d - 2 ≤ x % (8 * d - 3) ∧ x % (8 * d - 3) ≤ 3 * d - 3

/-- Membership in `T_d`. -/
def memT (d x : ℕ) : Prop := memA d x ∨ memP d x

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

lemma memP_of (d Q c y : ℕ) (hd : 6 ≤ d) (hQ : 1 ≤ Q) (hc1 : 2 * d - 2 ≤ c)
    (hc2 : c ≤ 3 * d - 3) (hy : y = (8 * d - 3) * Q + c) : memP d y := by
  have hM : (8 * d - 3) * 1 ≤ (8 * d - 3) * Q := Nat.mul_le_mul_left _ hQ
  have hr : y % (8 * d - 3) = c := by
    rw [hy, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  unfold memP; omega

lemma resid (d y : ℕ) (hd : 6 ≤ d) (hy : memT d y) :
    (memA d y ∧ y % (8 * d - 3) = y) ∨ memP d y := by
  rcases hy with hy | hy
  · left; refine ⟨hy, Nat.mod_eq_of_lt ?_⟩; unfold memA at hy; omega
  · right; exact hy

lemma mod_two (R M : ℕ) (h : R < 2 * M) :
    (R % M = R ∧ R < M) ∨ (R % M = R - M ∧ M ≤ R) := by
  rcases Nat.lt_or_ge R M with h1 | h1
  · left; exact ⟨Nat.mod_eq_of_lt h1, h1⟩
  · right; refine ⟨?_, h1⟩; rw [Nat.mod_eq_sub_mod h1]; exact Nat.mod_eq_of_lt (by omega)

/-- (a) No element of `T_d` above `2d - 1` is a sum of three distinct elements of `T_d`. -/
lemma not_sum (d x a b c : ℕ) (hd : 6 ≤ d) (hx : memT d x) (hx2 : 2 * d ≤ x)
    (ha : memT d a) (hb : memT d b) (hc : memT d c) (hab : a < b) (hbc : b < c)
    (hs : a + b + c = x) : False := by
  have e1 : (a % (8 * d - 3) + b % (8 * d - 3) + c % (8 * d - 3)) % (8 * d - 3)
      = x % (8 * d - 3) := by
    rw [← hs]; exact ((Nat.mod_modEq a _).add (Nat.mod_modEq b _)).add (Nat.mod_modEq c _)
  have ra := resid d a hd ha
  have rb := resid d b hd hb
  have rc := resid d c hd hc
  unfold memA memP at ra rb rc
  unfold memT memA memP at hx
  have hR : a % (8 * d - 3) + b % (8 * d - 3) + c % (8 * d - 3) < 2 * (8 * d - 3) := by
    omega
  have two := mod_two _ _ hR
  omega

lemma sumA (d x a b c : ℕ) (ha : memA d a) (hb : memA d b) (hc : memA d c) (hab : a < b)
    (hbc : b < c) (hs : a + b + c = x) :
    ∃ a b c, memT d a ∧ memT d b ∧ memT d c ∧ a < b ∧ b < c ∧ a + b + c = x :=
  ⟨a, b, c, Or.inl ha, Or.inl hb, Or.inl hc, hab, hbc, hs⟩

lemma sumP (d x a b : ℕ) (hd : 6 ≤ d) (ha : memA d a) (hb : memA d b) (hab : a < b)
    (hp : memP d (x - a - b)) :
    ∃ a b c, memT d a ∧ memT d b ∧ memT d c ∧ a < b ∧ b < c ∧ a + b + c = x := by
  refine ⟨a, b, x - a - b, Or.inl ha, Or.inl hb, Or.inr hp, hab, ?_, ?_⟩
  · unfold memA at hb; unfold memP at hp; omega
  · unfold memP at hp; omega

/-- (b) Every integer above `2d - 1` outside `T_d` is a sum of three distinct elements. -/
lemma is_sum (d x : ℕ) (hd : 6 ≤ d) (hx : ¬ memT d x) (hx2 : 2 * d ≤ x) :
    ∃ a b c, memT d a ∧ memT d b ∧ memT d c ∧ a < b ∧ b < c ∧ a + b + c = x := by
  have hxA : ¬ memA d x := fun h => hx (Or.inl h)
  have hxP : ¬ memP d x := fun h => hx (Or.inr h)
  unfold memA at hxA
  rcases Nat.lt_or_ge x (10 * d - 5) with hs | hs
  · rcases (by omega : x ≤ 4 * d - 2 ∨ (4 * d ≤ x ∧ x ≤ 5 * d - 2) ∨
      (5 * d - 1 ≤ x ∧ x ≤ 6 * d - 4) ∨ (6 * d - 3 ≤ x ∧ x ≤ 7 * d - 6) ∨
      (6 * d ≤ x ∧ x ≤ 7 * d - 2) ∨ (7 * d - 2 ≤ x ∧ x ≤ 8 * d - 4) ∨ x = 8 * d - 3 ∨
      (8 * d - 2 ≤ x ∧ x ≤ 9 * d - 4) ∨ (9 * d - 3 ≤ x ∧ x ≤ 10 * d - 6))
      with h | h | h | h | h | h | h | h | h
    · exact sumA d x 1 (d - 1) (x - d) (by unfold memA; omega) (by unfold memA; omega)
        (by unfold memA; omega) (by omega) (by omega) (by omega)
    · exact sumA d x 1 (2 * d - 1) (x - 2 * d) (by unfold memA; omega)
        (by unfold memA; omega) (by unfold memA; omega) (by omega) (by omega) (by omega)
    · exact sumA d x (d - 1) (2 * d - 1) (x - 3 * d + 2) (by unfold memA; omega)
        (by unfold memA; omega) (by unfold memA; omega) (by omega) (by omega) (by omega)
    · exact sumA d x (d - 1) (x - 4 * d + 3) (3 * d - 2) (by unfold memA; omega)
        (by unfold memA; omega) (by unfold memA; omega) (by omega) (by omega) (by omega)
    · exact sumA d x 1 (x - 4 * d) (4 * d - 1) (by unfold memA; omega)
        (by unfold memA; omega) (by unfold memA; omega) (by omega) (by omega) (by omega)
    · exact sumA d x (d - 1) (x - 5 * d + 2) (4 * d - 1) (by unfold memA; omega)
        (by unfold memA; omega) (by unfold memA; omega) (by omega) (by omega) (by omega)
    · exact sumA d x (2 * d + 2) (3 * d - 3) (3 * d - 2) (by unfold memA; omega)
        (by unfold memA; omega) (by unfold memA; omega) (by omega) (by omega) (by omega)
    · exact sumA d x (2 * d - 1) (x - 6 * d + 2) (4 * d - 1) (by unfold memA; omega)
        (by unfold memA; omega) (by unfold memA; omega) (by omega) (by omega) (by omega)
    · exact sumA d x (x - 7 * d + 3) (3 * d - 2) (4 * d - 1) (by unfold memA; omega)
        (by unfold memA; omega) (by unfold memA; omega) (by omega) (by omega) (by omega)
  · have h1 := Nat.div_add_mod x (8 * d - 3)
    have h2 := Nat.mod_lt x (show 0 < 8 * d - 3 by omega)
    have h3 := mul_cases (8 * d - 3) (x / (8 * d - 3))
    unfold memP at hxP
    rcases (by omega : 3 * d - 2 ≤ x % (8 * d - 3) ∨ x % (8 * d - 3) ≤ 2 * d - 3)
      with hr | hr
    · have hQ : 1 ≤ x / (8 * d - 3) := by omega
      rcases (by omega : x % (8 * d - 3) ≤ 4 * d - 3 ∨
        (4 * d - 2 ≤ x % (8 * d - 3) ∧ x % (8 * d - 3) ≤ 5 * d - 3) ∨
        (5 * d - 2 ≤ x % (8 * d - 3) ∧ x % (8 * d - 3) ≤ 6 * d - 5) ∨
        x % (8 * d - 3) = 6 * d - 4 ∨
        (6 * d - 3 ≤ x % (8 * d - 3) ∧ x % (8 * d - 3) ≤ 7 * d - 5) ∨
        (7 * d - 4 ≤ x % (8 * d - 3) ∧ x % (8 * d - 3) ≤ 8 * d - 7) ∨
        8 * d - 6 ≤ x % (8 * d - 3)) with h | h | h | h | h | h | h
      · exact sumP d x 1 (d - 1) hd (by unfold memA; omega) (by unfold memA; omega) (by omega)
          (memP_of d _ (x % (8 * d - 3) - 1 - (d - 1)) _ hd hQ (by omega) (by omega)
            (by omega))
      · exact sumP d x 1 (x % (8 * d - 3) - 2 * d + 1) hd (by unfold memA; omega)
          (by unfold memA; omega) (by omega)
          (memP_of d _ (2 * d - 2) _ hd hQ (by omega) (by omega) (by omega))
      · exact sumP d x (d - 1) (x % (8 * d - 3) - 3 * d + 3) hd (by unfold memA; omega)
          (by unfold memA; omega) (by omega)
          (memP_of d _ (2 * d - 2) _ hd hQ (by omega) (by omega) (by omega))
      · exact sumP d x (d - 1) (3 * d - 2) hd (by unfold memA; omega)
          (by unfold memA; omega) (by omega)
          (memP_of d _ (2 * d - 1) _ hd hQ (by omega) (by omega) (by omega))
      · exact sumP d x (2 * d - 1) (x % (8 * d - 3) - 4 * d + 3) hd (by unfold memA; omega)
          (by unfold memA; omega) (by omega)
          (memP_of d _ (2 * d - 2) _ hd hQ (by omega) (by omega) (by omega))
      · exact sumP d x (x % (8 * d - 3) - 5 * d + 4) (3 * d - 2) hd (by unfold memA; omega)
          (by unfold memA; omega) (by omega)
          (memP_of d _ (2 * d - 2) _ hd hQ (by omega) (by omega) (by omega))
      · exact sumP d x (3 * d - 3) (3 * d - 2) hd (by unfold memA; omega)
          (by unfold memA; omega) (by omega)
          (memP_of d _ (x % (8 * d - 3) - 6 * d + 5) _ hd hQ (by omega) (by omega)
            (by omega))
    · have hQ : 2 ≤ x / (8 * d - 3) := by omega
      have h4 := mul_pred (8 * d - 3) (x / (8 * d - 3)) (by omega)
      rcases (by omega : x % (8 * d - 3) ≤ d - 2 ∨ d - 1 ≤ x % (8 * d - 3)) with h | h
      · exact sumP d x (x % (8 * d - 3) + 2 * d) (4 * d - 1) hd (by unfold memA; omega)
          (by unfold memA; omega) (by omega)
          (memP_of d (x / (8 * d - 3) - 1) (2 * d - 2) _ hd (by omega) (by omega) (by omega)
            (by omega))
      · exact sumP d x (3 * d - 2) (4 * d - 1) hd (by unfold memA; omega)
          (by unfold memA; omega) (by omega)
          (memP_of d (x / (8 * d - 3) - 1) (x % (8 * d - 3) + d) _ hd (by omega) (by omega)
            (by omega) (by omega))

/-! The enumeration of `T_d` -/

/-- Entry `k` of the periodic part: block `k / d`, offset `k % d`. -/
def eP (d k : ℕ) : ℕ := 10 * d - 5 + (8 * d - 3) * (k / d) + k % d

/-- The explicit form of the sequence `S_{1, d-1, 2d-1}`. -/
def e (d n : ℕ) : ℕ :=
  if n = 0 then 1 else if n = 1 then d - 1 else if n = 2 then 2 * d - 1 else
  if n ≤ d + 1 then 2 * d + n - 3 else if n = d + 2 then 4 * d - 1 else eP d (n - (d + 3))

lemma eP_block (d q r : ℕ) (hr : r < d) :
    eP d (d * q + r) = 10 * d - 5 + (8 * d - 3) * q + r := by
  unfold eP
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
    add_zero]

lemma exists_block (d k : ℕ) (hd : 0 < d) : ∃ q r, r < d ∧ k = d * q + r :=
  ⟨k / d, k % d, Nat.mod_lt _ hd, (Nat.div_add_mod k d).symm⟩

lemma eP_lt_succ (d k : ℕ) (hd : 6 ≤ d) : eP d k < eP d (k + 1) := by
  obtain ⟨q, r, hr, rfl⟩ := exists_block d k (by omega)
  rcases (by omega : r + 1 < d ∨ r + 1 = d) with h | h
  · rw [eP_block d q r hr, show d * q + r + 1 = d * q + (r + 1) by ring,
      eP_block d q (r + 1) h]
    omega
  · rw [eP_block d q r hr, show d * q + r + 1 = d * (q + 1) + 0 by rw [mul_add]; omega,
      eP_block d (q + 1) 0 (by omega), mul_add]
    omega

lemma eP_mem (d k : ℕ) (hd : 6 ≤ d) : memP d (eP d k) := by
  obtain ⟨q, r, hr, rfl⟩ := exists_block d k (by omega)
  rw [eP_block d q r hr]
  apply memP_of d (q + 1) (2 * d - 2 + r) _ hd (by omega) (by omega) (by omega)
  rw [mul_add]; omega

lemma eP_surj (d x : ℕ) (hd : 6 ≤ d) (hx : memP d x) : ∃ k, eP d k = x := by
  unfold memP at hx
  have h1 := Nat.div_add_mod x (8 * d - 3)
  have h3 := mul_cases (8 * d - 3) (x / (8 * d - 3))
  have hQ : 1 ≤ x / (8 * d - 3) := by omega
  have h4 := mul_pred (8 * d - 3) (x / (8 * d - 3)) hQ
  refine ⟨d * (x / (8 * d - 3) - 1) + (x % (8 * d - 3) - (2 * d - 2)), ?_⟩
  rw [eP_block d _ _ (by omega)]
  omega

lemma eP_add (d k : ℕ) (hd : 6 ≤ d) : eP d (k + d) = eP d k + (8 * d - 3) := by
  obtain ⟨q, r, hr, rfl⟩ := exists_block d k (by omega)
  rw [show d * q + r + d = d * (q + 1) + r by rw [mul_add]; omega, eP_block d _ _ hr,
    eP_block d _ _ hr, mul_add]
  omega

lemma e_P (d k : ℕ) : e d (d + 3 + k) = eP d k := by
  unfold e
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  congr 1; omega

lemma e_lt_succ (d n : ℕ) (hd : 6 ≤ d) : e d n < e d (n + 1) := by
  rcases (by omega : n ≤ d ∨ n = d + 1 ∨ n = d + 2 ∨ d + 3 ≤ n) with h | h | h | h
  · unfold e; split_ifs <;> first | omega | contradiction
  · subst h; unfold e; split_ifs <;> first | omega | contradiction
  · subst h
    rw [show d + 2 + 1 = d + 3 + 0 by ring, e_P, show (0 : ℕ) = d * 0 + 0 by simp,
      eP_block d 0 0 (by omega)]
    unfold e; split_ifs <;> omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = d + 3 + k := ⟨n - (d + 3), by omega⟩
    rw [show d + 3 + k + 1 = d + 3 + (k + 1) by ring, e_P, e_P]
    exact eP_lt_succ d k hd

lemma e_mono (d : ℕ) (hd : 6 ≤ d) : StrictMono (e d) :=
  strictMono_nat_of_lt_succ (fun n => e_lt_succ d n hd)

lemma e_mem (d n : ℕ) (hd : 6 ≤ d) : memT d (e d n) := by
  rcases (by omega : n ≤ d + 2 ∨ d + 3 ≤ n) with h | h
  · left; unfold e memA; split_ifs <;> omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = d + 3 + k := ⟨n - (d + 3), by omega⟩
    rw [e_P]; right; exact eP_mem d k hd

lemma e_surj (d x : ℕ) (hd : 6 ≤ d) (hx : memT d x) : ∃ n, e d n = x := by
  rcases hx with hx | hx
  · unfold memA at hx
    rcases hx with hx | hx | hx | hx | hx
    · exact ⟨0, by unfold e; split_ifs <;> omega⟩
    · exact ⟨1, by unfold e; split_ifs <;> first | omega | contradiction⟩
    · exact ⟨2, by unfold e; split_ifs <;> first | omega | contradiction⟩
    · exact ⟨x - 2 * d + 3, by unfold e; split_ifs <;> first | omega | contradiction⟩
    · exact ⟨d + 2, by unfold e; split_ifs <;> first | omega | contradiction⟩
  · obtain ⟨k, hk⟩ := eP_surj d x hd hx
    exact ⟨d + 3 + k, by rw [e_P]; exact hk⟩

lemma e_two (d : ℕ) : e d 2 = 2 * d - 1 := by unfold e; split_ifs <;> first | omega | contradiction

/-! The sequence is the explicit enumeration -/

theorem seq_eq (d : ℕ) (hd : 6 ≤ d) : ∀ n, sumfree3 1 (d - 1) (2 * d - 1) n = e d n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    match n with
    | 0 => rw [sumfree3]; unfold e; simp
    | 1 => rw [sumfree3]; unfold e; simp
    | 2 => rw [sumfree3, e_two]
    | n + 3 =>
      have IH' : ∀ i, i < n + 3 → sumfree3 1 (d - 1) (2 * d - 1) i = e d i :=
        fun i hi => IH i hi
      have hm := e_mono d hd
      have hge : 2 * d ≤ e d (n + 3) := by
        have : e d 2 < e d (n + 3) := hm (by omega)
        rw [e_two] at this; omega
      apply step
      · rw [IH' (n + 2) (by omega)]; exact hm (by omega)
      · rintro ⟨i, j, l, hij, hjl, hs⟩
        rw [IH' i i.isLt, IH' j j.isLt, IH' l l.isLt] at hs
        exact not_sum d _ _ _ _ hd (e_mem d _ hd) hge (e_mem d _ hd) (e_mem d _ hd)
          (e_mem d _ hd) (hm hij) (hm hjl) hs
      · intro x hx1 hx2
        rw [IH' (n + 2) (by omega)] at hx1
        have hnm : ¬ memT d x := by
          intro hmem
          obtain ⟨m, rfl⟩ := e_surj d x hd hmem
          have := hm.lt_iff_lt.mp hx1
          have := hm.lt_iff_lt.mp hx2
          omega
        have hx3 : 2 * d ≤ x := by
          have : e d 2 ≤ e d (n + 2) := hm.monotone (by omega)
          rw [e_two] at this; omega
        obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hs⟩ := is_sum d x hd hnm hx3
        obtain ⟨i, rfl⟩ := e_surj d a hd ha
        obtain ⟨j, rfl⟩ := e_surj d b hd hb
        obtain ⟨l, rfl⟩ := e_surj d c hd hc
        have hij := hm.lt_iff_lt.mp hab
        have hjl := hm.lt_iff_lt.mp hbc
        have hl : l < n + 3 := hm.lt_iff_lt.mp (by omega)
        refine ⟨⟨i, by omega⟩, ⟨j, by omega⟩, ⟨l, hl⟩, Fin.mk_lt_mk.mpr hij,
          Fin.mk_lt_mk.mpr hjl, ?_⟩
        simp only
        rw [IH' i (by omega), IH' j (by omega), IH' l hl]
        exact hs

/-! Consequences -/

lemma e_shift (d n : ℕ) (hd : 6 ≤ d) (hn : d + 3 ≤ n) : e d (n + d) = e d n + (8 * d - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = d + 3 + k := ⟨n - (d + 3), by omega⟩
  rw [show d + 3 + k + d = d + 3 + (k + d) by ring, e_P, e_P, eP_add d k hd]

lemma diff_eq (d n : ℕ) (hd : 6 ≤ d) :
    diff 1 (d - 1) (2 * d - 1) n = e d (n + 1) - e d n := by
  unfold diff; rw [seq_eq d hd, seq_eq d hd]

lemma diff_in (d q r : ℕ) (hd : 6 ≤ d) (hr : r + 1 < d) :
    diff 1 (d - 1) (2 * d - 1) (d + 3 + d * q + r) = 1 := by
  rw [diff_eq d _ hd, show d + 3 + d * q + r + 1 = d + 3 + (d * q + (r + 1)) by ring,
    show d + 3 + d * q + r = d + 3 + (d * q + r) by ring, e_P, e_P, eP_block d q _ hr,
    eP_block d q r (by omega)]
  omega

lemma diff_jump (d q : ℕ) (hd : 6 ≤ d) :
    diff 1 (d - 1) (2 * d - 1) (d + 3 + d * q + (d - 1)) = 7 * d - 2 := by
  rw [diff_eq d _ hd, show d + 3 + d * q + (d - 1) + 1 = d + 3 + (d * (q + 1) + 0) by
      rw [mul_add]; omega,
    show d + 3 + d * q + (d - 1) = d + 3 + (d * q + (d - 1)) by ring, e_P, e_P,
    eP_block d _ 0 (by omega), eP_block d q (d - 1) (by omega), mul_add]
  omega

lemma diff_pre (d : ℕ) (hd : 6 ≤ d) : diff 1 (d - 1) (2 * d - 1) (d + 2) = 6 * d - 4 := by
  rw [diff_eq d _ hd, show d + 2 + 1 = d + 3 + (d * 0 + 0) by ring, e_P,
    eP_block d 0 0 (by omega)]
  unfold e; split_ifs <;> first | omega | contradiction

lemma diff_period (d n : ℕ) (hd : 6 ≤ d) (hn : d + 3 ≤ n) :
    diff 1 (d - 1) (2 * d - 1) (n + d) = diff 1 (d - 1) (2 * d - 1) n := by
  rw [diff_eq d _ hd, diff_eq d _ hd, show n + d + 1 = n + 1 + d by ring,
    e_shift d (n + 1) hd (by omega), e_shift d n hd hn]
  omega

/-- The corrected Conjecture 4 of van Berkel and Bosma for `d ≥ 6`: preperiod `d + 3`,
period `d`, modulus `8d - 3`. -/
theorem family (d : ℕ) (hd : 6 ≤ d) :
    UltimatelyPeriodic (diff 1 (d - 1) (2 * d - 1)) ∧
    IsLeast {p : ℕ | 0 < p ∧ ∃ k, ∀ n, k ≤ n →
      diff 1 (d - 1) (2 * d - 1) (n + p) = diff 1 (d - 1) (2 * d - 1) n} d ∧
    IsLeast {k : ℕ | ∀ n, k ≤ n →
      diff 1 (d - 1) (2 * d - 1) (n + d) = diff 1 (d - 1) (2 * d - 1) n} (d + 3) ∧
    ∀ n, d + 3 ≤ n →
      sumfree3 1 (d - 1) (2 * d - 1) (n + d) = sumfree3 1 (d - 1) (2 * d - 1) n + (8 * d - 3) := by
  refine ⟨⟨d + 3, d, by omega, fun n hn => diff_period d n hd hn⟩, ⟨⟨by omega, d + 3,
    fun n hn => diff_period d n hd hn⟩, ?_⟩, ⟨fun n hn => diff_period d n hd hn, ?_⟩, ?_⟩
  · rintro p ⟨hp, k, hk⟩
    by_contra hlt
    have h := hk (d + 3 + d * k + (d - 1)) (by nlinarith)
    rw [show d + 3 + d * k + (d - 1) + p = d + 3 + d * (k + 1) + (p - 1) by rw [mul_add]; omega,
      diff_in d (k + 1) (p - 1) hd (by omega), diff_jump d k hd] at h
    omega
  · intro k hk
    by_contra hlt
    have h := hk (d + 2) (by omega)
    rw [diff_pre d hd, show d + 2 + d = d + 3 + d * 0 + (d - 1) by omega, diff_jump d 0 hd] at h
    omega
  · intro n hn
    rw [seq_eq d hd, seq_eq d hd]
    exact e_shift d n hd hn

end OMA.VBB16843Family
