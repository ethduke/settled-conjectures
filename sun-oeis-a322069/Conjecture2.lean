import Mathlib

namespace A322069

/-- The arrangement g 1, ..., g n is a rotation or a reflection of (1, 2, ..., n). -/
def IsStandardCircle (n : ℕ) (g : ℕ → ℕ) : Prop :=
  ∃ r : ℕ, (∀ k ∈ Finset.Icc 1 n, g k = (k + r) % n + 1) ∨
    (∀ k ∈ Finset.Icc 1 n, g k = (r + n - k) % n + 1)

/-- The cyclic sum of 1/(g(k) g(k+1)), with g(n+1) read as g(1). -/
def cycSum (n : ℕ) (g : ℕ → ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 (n - 1), (1 : ℚ) / ((g k : ℚ) * (g (k + 1) : ℚ)) +
    1 / ((g n : ℚ) * (g 1 : ℚ))

/-- Conjecture 2 of OEIS A322069. -/
def Conjecture2 : Prop :=
  ∀ n : ℕ, 6 < n → ∃ g : ℕ → ℕ, Set.BijOn g (Set.Icc 1 n) (Set.Icc 1 n) ∧
    ¬ IsStandardCircle n g ∧ cycSum n g = 1

/-- The function k ↦ l[k-1]. -/
def ofList (l : List ℕ) (k : ℕ) : ℕ := l.getD (k - 1) 0

theorem bijOn_ofList (l : List ℕ) (n : ℕ) (hl : l.length = n) (hnd : l.Nodup)
    (hmem : ∀ x, x ∈ l ↔ 1 ≤ x ∧ x ≤ n) :
    Set.BijOn (ofList l) (Set.Icc 1 n) (Set.Icc 1 n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨hk1, hk2⟩ := hk
    have hlt : k - 1 < l.length := by omega
    have : ofList l k = l[k - 1] := by
      simp [ofList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [this]
    exact (hmem _).1 (List.getElem_mem hlt)
  · intro a ha b hb hab
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    have hla : a - 1 < l.length := by omega
    have hlb : b - 1 < l.length := by omega
    have e1 : ofList l a = l[a - 1] := by
      simp [ofList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hla]
    have e2 : ofList l b = l[b - 1] := by
      simp [ofList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlb]
    rw [e1, e2] at hab
    have := (List.Nodup.getElem_inj_iff hnd).1 hab
    omega
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((hmem x).2 hx)
    refine ⟨i + 1, ⟨by omega, by omega⟩, ?_⟩
    simp [ofList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem small7 : ∃ g : ℕ → ℕ, Set.BijOn g (Set.Icc 1 7) (Set.Icc 1 7) ∧
    ¬ IsStandardCircle 7 g ∧ cycSum 7 g = 1 := by
  refine ⟨ofList [1, 2, 3, 7, 4, 5, 6], bijOn_ofList _ _ rfl (by decide) ?_, ?_, ?_⟩
  · intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> intro h <;> omega
  · rintro ⟨r, h | h⟩
    · have h1 := h 1 (by simp); have h4 := h 4 (by simp)
      simp [ofList] at h1 h4; omega
    · have h1 := h 1 (by simp); have h2 := h 2 (by simp)
      simp [ofList] at h1 h2; omega
  · simp [cycSum, Finset.sum_Icc_succ_top, ofList]
    norm_num

theorem small8 : ∃ g : ℕ → ℕ, Set.BijOn g (Set.Icc 1 8) (Set.Icc 1 8) ∧
    ¬ IsStandardCircle 8 g ∧ cycSum 8 g = 1 := by
  refine ⟨ofList [1, 2, 6, 7, 8, 3, 4, 5], bijOn_ofList _ _ rfl (by decide) ?_, ?_, ?_⟩
  · intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> intro h <;> omega
  · rintro ⟨r, h | h⟩
    · have h1 := h 1 (by simp); have hk := h 3 (by simp)
      simp [ofList] at h1 hk; omega
    · have h1 := h 1 (by simp); have h2 := h 2 (by simp)
      simp [ofList] at h1 h2; omega
  · simp [cycSum, Finset.sum_Icc_succ_top, ofList]
    norm_num

theorem small9 : ∃ g : ℕ → ℕ, Set.BijOn g (Set.Icc 1 9) (Set.Icc 1 9) ∧
    ¬ IsStandardCircle 9 g ∧ cycSum 9 g = 1 := by
  refine ⟨ofList [1, 2, 3, 4, 9, 5, 6, 7, 8], bijOn_ofList _ _ rfl (by decide) ?_, ?_, ?_⟩
  · intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> intro h <;> omega
  · rintro ⟨r, h | h⟩
    · have h1 := h 1 (by simp); have hk := h 5 (by simp)
      simp [ofList] at h1 hk; omega
    · have h1 := h 1 (by simp); have h2 := h 2 (by simp)
      simp [ofList] at h1 h2; omega
  · simp [cycSum, Finset.sum_Icc_succ_top, ofList]
    norm_num

theorem small10 : ∃ g : ℕ → ℕ, Set.BijOn g (Set.Icc 1 10) (Set.Icc 1 10) ∧
    ¬ IsStandardCircle 10 g ∧ cycSum 10 g = 1 := by
  refine ⟨ofList [1, 2, 3, 4, 7, 10, 6, 5, 8, 9], bijOn_ofList _ _ rfl (by decide) ?_, ?_, ?_⟩
  · intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> intro h <;> omega
  · rintro ⟨r, h | h⟩
    · have h1 := h 1 (by simp); have hk := h 5 (by simp)
      simp [ofList] at h1 hk; omega
    · have h1 := h 1 (by simp); have h2 := h 2 (by simp)
      simp [ofList] at h1 h2; omega
  · simp [cycSum, Finset.sum_Icc_succ_top, ofList]
    norm_num

theorem small11 : ∃ g : ℕ → ℕ, Set.BijOn g (Set.Icc 1 11) (Set.Icc 1 11) ∧
    ¬ IsStandardCircle 11 g ∧ cycSum 11 g = 1 := by
  refine ⟨ofList [1, 2, 3, 4, 5, 11, 6, 7, 8, 9, 10], bijOn_ofList _ _ rfl (by decide) ?_, ?_, ?_⟩
  · intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> intro h <;> omega
  · rintro ⟨r, h | h⟩
    · have h1 := h 1 (by simp); have hk := h 6 (by simp)
      simp [ofList] at h1 hk; omega
    · have h1 := h 1 (by simp); have h2 := h 2 (by simp)
      simp [ofList] at h1 h2; omega
  · simp [cycSum, Finset.sum_Icc_succ_top, ofList]
    norm_num


/-- Sum of 1/(a b) over consecutive pairs of a list. -/
def pathSum : List ℕ → ℚ
  | a :: b :: t => 1 / ((a : ℚ) * b) + pathSum (b :: t)
  | _ => 0

theorem pathSum_cons_cons (a b : ℕ) (t : List ℕ) :
    pathSum (a :: b :: t) = 1 / ((a : ℚ) * b) + pathSum (b :: t) := rfl

theorem pathSum_split (l₁ l₂ : List ℕ) (x : ℕ) :
    pathSum (l₁ ++ x :: l₂) = pathSum (l₁ ++ [x]) + pathSum (x :: l₂) := by
  induction l₁ with
  | nil => simp [pathSum]
  | cons a t ih =>
    cases t with
    | nil => simp [pathSum_cons_cons, pathSum]
    | cons b t' =>
      simp only [List.cons_append] at ih ⊢
      rw [pathSum_cons_cons, pathSum_cons_cons, ih]; ring

/-- Odd numbers 2i+7 down to 7; between 2j+1 and 2j-1 (j >= 4) the number 4j is placed when 4j <= N. -/
def dseq (N : ℕ) : ℕ → List ℕ
  | 0 => [7]
  | i + 1 => (2 * i + 9) :: ((if 4 * i + 16 ≤ N then [4 * i + 16] else []) ++ dseq N i)

/-- The list a, a+4, ..., a+4k. -/
def eseq : ℕ → ℕ → List ℕ
  | 0, a => [a]
  | k + 1, a => a :: eseq k (a + 4)

theorem dseq_head (N i : ℕ) : ∃ r, dseq N i = (2 * i + 7) :: r := by
  cases i with
  | zero => exact ⟨[], rfl⟩
  | succ i =>
    refine ⟨(if 4 * i + 16 ≤ N then [4 * i + 16] else []) ++ dseq N i, ?_⟩
    rw [dseq]
    congr 1

theorem dseq_last (N i : ℕ) : ∃ r, dseq N i = r ++ [7] := by
  induction i with
  | zero => exact ⟨[], rfl⟩
  | succ i ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨(2 * i + 9) :: ((if 4 * i + 16 ≤ N then [4 * i + 16] else []) ++ r), ?_⟩
    simp only [dseq, hr, List.cons_append, List.append_assoc]

theorem eseq_head (k a : ℕ) : ∃ r, eseq k a = a :: r := by
  cases k with
  | zero => exact ⟨[], rfl⟩
  | succ k => exact ⟨_, rfl⟩

theorem eseq_last (k a : ℕ) : ∃ r, eseq k a = r ++ [a + 4 * k] := by
  induction k generalizing a with
  | zero => exact ⟨[], by simp [eseq]⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih (a + 4)
    exact ⟨a :: r, by simp only [eseq, hr, List.cons_append]; ring_nf⟩

theorem pathSum_dseq (N i : ℕ) :
    pathSum (dseq N i) = 1 / 2 * (1 / 7 - 1 / ((2 * i + 7 : ℕ) : ℚ)) := by
  induction i with
  | zero => simp [dseq, pathSum]
  | succ i ih =>
    obtain ⟨r, hr⟩ := dseq_head N i
    have h7 : ((2 * i + 7 : ℕ) : ℚ) ≠ 0 := by positivity
    have h9 : ((2 * i + 9 : ℕ) : ℚ) ≠ 0 := by positivity
    have h16 : ((4 * i + 16 : ℕ) : ℚ) ≠ 0 := by positivity
    simp only [dseq]
    split_ifs
    · simp only [List.singleton_append]
      rw [hr, pathSum_cons_cons, pathSum_cons_cons, ← hr, ih]
      push_cast at h7 h9 h16 ⊢
      field_simp
      ring
    · simp only [List.nil_append]
      rw [hr, pathSum_cons_cons, ← hr, ih]
      push_cast at h7 h9 ⊢
      field_simp
      ring

theorem pathSum_eseq (k a : ℕ) (ha : 0 < a) :
    pathSum (eseq k a) = 1 / 4 * (1 / (a : ℚ) - 1 / ((a + 4 * k : ℕ) : ℚ)) := by
  induction k generalizing a with
  | zero => simp [eseq, pathSum]
  | succ k ih =>
    obtain ⟨r, hr⟩ := eseq_head k (a + 4)
    simp only [eseq]
    rw [hr, pathSum_cons_cons, ← hr, ih (a + 4) (by omega)]
    have h1 : (a : ℚ) ≠ 0 := by positivity
    have h2 : ((a + 4 : ℕ) : ℚ) ≠ 0 := by positivity
    have h3 : ((a + 4 + 4 * k : ℕ) : ℚ) ≠ 0 := by positivity
    have e : a + 4 * (k + 1) = a + 4 + 4 * k := by ring
    rw [e]
    push_cast at h1 h2 h3 ⊢
    field_simp
    ring

theorem mem_dseq (N i x : ℕ) : x ∈ dseq N i ↔
    (x % 2 = 1 ∧ 7 ≤ x ∧ x ≤ 2 * i + 7) ∨ (x % 4 = 0 ∧ 16 ≤ x ∧ x ≤ 4 * i + 12 ∧ x ≤ N) := by
  induction i with
  | zero => simp [dseq]; omega
  | succ i ih =>
    simp only [dseq, List.mem_cons, List.mem_append, ih]
    split_ifs with hc
    · simp only [List.mem_singleton]; omega
    · simp only [List.not_mem_nil, false_or]; omega

theorem nodup_dseq (N i : ℕ) : (dseq N i).Nodup := by
  induction i with
  | zero => simp [dseq]
  | succ i ih =>
    simp only [dseq]
    rw [List.nodup_cons, List.nodup_append]
    split_ifs with hc
    · refine ⟨?_, by simp, ih, ?_⟩
      · simp only [List.mem_append, List.mem_singleton, mem_dseq]; omega
      · intro a ha b hb; simp only [List.mem_singleton] at ha; rw [mem_dseq] at hb; omega
    · refine ⟨?_, by simp, ih, by simp⟩
      simp only [List.mem_append, List.not_mem_nil, false_or, mem_dseq]; omega

theorem mem_eseq (k a x : ℕ) : x ∈ eseq k a ↔ a ≤ x ∧ x ≤ a + 4 * k ∧ x % 4 = a % 4 := by
  induction k generalizing a with
  | zero => simp [eseq]; omega
  | succ k ih => simp only [eseq, List.mem_cons, ih]; omega

theorem nodup_eseq (k a : ℕ) : (eseq k a).Nodup := by
  induction k generalizing a with
  | zero => simp [eseq]
  | succ k ih =>
    simp only [eseq]
    rw [List.nodup_cons]
    exact ⟨by rw [mem_eseq]; omega, ih _⟩

/-- The circle for N >= 12, with O = 2i+7 the largest odd number and T = 4k+10 the largest number
2 mod 4 up to N. -/
def circ (N i k : ℕ) : List ℕ :=
  1 :: 2 :: (dseq N i ++ (5 :: 8 :: 3 :: 12 :: 6 :: (eseq k 10 ++ [4])))

theorem pathSum_circ (N i k : ℕ) :
    pathSum (circ N i k) = 1 / 2 + 1 / (2 * ((2 * i + 7 : ℕ) : ℚ)) +
      1 / 2 * (1 / 7 - 1 / ((2 * i + 7 : ℕ) : ℚ)) + 1 / 35 + 1 / 40 + 1 / 24 + 1 / 36 + 1 / 72 +
      1 / 60 + 1 / 4 * (1 / 10 - 1 / ((10 + 4 * k : ℕ) : ℚ)) + 1 / (((10 + 4 * k : ℕ) : ℚ) * 4) := by
  obtain ⟨r1, hr1⟩ := dseq_head N i
  obtain ⟨r2, hr2⟩ := dseq_last N i
  obtain ⟨r3, hr3⟩ := eseq_head k 10
  obtain ⟨r4, hr4⟩ := eseq_last k 10
  have hD : pathSum (dseq N i ++ (5 :: 8 :: 3 :: 12 :: 6 :: (eseq k 10 ++ [4]))) =
      pathSum (dseq N i) + 1 / 35 + pathSum (5 :: 8 :: 3 :: 12 :: 6 :: (eseq k 10 ++ [4])) := by
    rw [pathSum_split, hr2, List.append_assoc, List.singleton_append, pathSum_split]
    simp [pathSum]
    norm_num
  have hE : pathSum (eseq k 10 ++ [4]) = pathSum (eseq k 10) + 1 / (((10 + 4 * k : ℕ) : ℚ) * 4) := by
    rw [hr4, List.append_assoc, List.singleton_append, pathSum_split]
    simp [pathSum]
  have h2 : pathSum (2 :: (dseq N i ++ (5 :: 8 :: 3 :: 12 :: 6 :: (eseq k 10 ++ [4])))) =
      1 / (2 * ((2 * i + 7 : ℕ) : ℚ)) +
        pathSum (dseq N i ++ (5 :: 8 :: 3 :: 12 :: 6 :: (eseq k 10 ++ [4]))) := by
    rw [hr1, List.cons_append, pathSum_cons_cons]
    norm_num
  have h6 : pathSum (6 :: (eseq k 10 ++ [4])) = 1 / 60 + pathSum (eseq k 10 ++ [4]) := by
    rw [hr3, List.cons_append, pathSum_cons_cons]
    norm_num
  unfold circ
  rw [pathSum_cons_cons, h2, hD, pathSum_cons_cons, pathSum_cons_cons, pathSum_cons_cons,
    pathSum_cons_cons, h6, hE, pathSum_dseq, pathSum_eseq k 10 (by norm_num)]
  norm_num
  ring

theorem sumRange_eq (l : List ℕ) :
    ∑ i ∈ Finset.range (l.length - 1), (1 : ℚ) / ((l.getD i 0 : ℚ) * (l.getD (i + 1) 0 : ℚ)) =
      pathSum l := by
  induction l with
  | nil => simp [pathSum]
  | cons a t ih =>
    cases t with
    | nil => simp [pathSum]
    | cons b t' =>
      rw [pathSum_cons_cons, ← ih]
      simp only [List.length_cons]
      rw [show t'.length + 1 + 1 - 1 = t'.length + 1 by omega, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_sub_cancel]
      ring

theorem sumIcc_ofList (l : List ℕ) :
    ∑ k ∈ Finset.Icc 1 (l.length - 1), (1 : ℚ) / ((ofList l k : ℚ) * (ofList l (k + 1) : ℚ)) =
      pathSum l := by
  rw [← sumRange_eq]
  have h : Finset.Icc 1 (l.length - 1) = Finset.Ico 1 (l.length - 1 + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ofList]
  rw [show 1 + i - 1 = i by omega, show 1 + i + 1 - 1 = i + 1 by omega]

theorem big (N : ℕ) (hN : 12 ≤ N) : ∃ g : ℕ → ℕ, Set.BijOn g (Set.Icc 1 N) (Set.Icc 1 N) ∧
    ¬ IsStandardCircle N g ∧ cycSum N g = 1 := by
  obtain ⟨i, hi1, hi2⟩ : ∃ i, 2 * i + 7 ≤ N ∧ N ≤ 2 * i + 8 := ⟨(N - 7) / 2, by omega, by omega⟩
  obtain ⟨k, hk1, hk2⟩ : ∃ k, 10 + 4 * k ≤ N ∧ N ≤ 4 * k + 13 := ⟨(N - 10) / 4, by omega, by omega⟩
  have hmem : ∀ x, x ∈ circ N i k ↔ 1 ≤ x ∧ x ≤ N := by
    intro x
    simp only [circ, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, mem_dseq, mem_eseq]
    omega
  have hnd : (circ N i k).Nodup := by
    unfold circ
    have hD := nodup_dseq N i
    have hE := nodup_eseq k 10
    rw [List.nodup_cons, List.nodup_cons, List.nodup_append]
    refine ⟨?_, ?_, hD, ?_, ?_⟩
    · simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, mem_dseq, mem_eseq]; omega
    · simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, mem_dseq, mem_eseq]; omega
    · rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons,
        List.nodup_append]
      refine ⟨?_, ?_, ?_, ?_, ?_, hE, by simp, ?_⟩
      · simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, mem_eseq]; omega
      · simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, mem_eseq]; omega
      · simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, mem_eseq]; omega
      · simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, mem_eseq]; omega
      · simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, mem_eseq]; omega
      · intro a ha b hb
        rw [mem_eseq] at ha
        simp only [List.mem_singleton] at hb
        omega
    · intro a ha b hb
      rw [mem_dseq] at ha
      simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, mem_eseq] at hb
      omega
  have hlen : (circ N i k).length = N := by
    have h1 := List.toFinset_card_of_nodup hnd
    have h2 : (circ N i k).toFinset = Finset.Icc 1 N := by
      ext x; rw [List.mem_toFinset, hmem x, Finset.mem_Icc]
    rw [h2, Nat.card_Icc] at h1
    omega
  have hfirst : ofList (circ N i k) 1 = 1 := by simp [ofList, circ]
  have hsecond : ofList (circ N i k) 2 = 2 := by simp [ofList, circ]
  have hthird : ofList (circ N i k) 3 = 2 * i + 7 := by
    obtain ⟨r, hr⟩ := dseq_head N i
    simp [ofList, circ, hr]
  have hlast : ofList (circ N i k) N = 4 := by
    have e : circ N i k = (1 :: 2 :: (dseq N i ++ (5 :: 8 :: 3 :: 12 :: 6 :: eseq k 10))) ++ [4] := by
      simp [circ]
    have hl' : (1 :: 2 :: (dseq N i ++ (5 :: 8 :: 3 :: 12 :: 6 :: eseq k 10))).length = N - 1 := by
      have := congrArg List.length e
      rw [hlen, List.length_append] at this
      simp only [List.length_singleton] at this
      omega
    unfold ofList
    rw [e, List.getD_append_right _ _ _ _ (by omega), hl']
    simp
  refine ⟨ofList (circ N i k), bijOn_ofList _ _ hlen hnd hmem, ?_, ?_⟩
  · rintro ⟨r, h | h⟩
    · have h1 := h 1 (by simp; omega)
      have h3 := h 3 (by simp; omega)
      rw [hfirst] at h1
      rw [hthird] at h3
      have e1 : (1 + r) % N = 0 := by omega
      have e3 : (3 + r) % N = 2 := by
        rw [show 3 + r = (1 + r) + 2 by ring, Nat.add_mod, e1, zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 := h 1 (by simp; omega)
      have h2 := h 2 (by simp; omega)
      rw [hfirst] at h1
      rw [hsecond] at h2
      have e2 : (r + N - 2) % N = 1 := by omega
      have e1 : (r + N - 1) % N = 0 := by omega
      rw [show r + N - 1 = (r + N - 2) + 1 by omega, Nat.add_mod, e2,
        Nat.mod_eq_of_lt (show 1 < N by omega), Nat.mod_eq_of_lt (show 1 + 1 < N by omega)] at e1
      omega
  · unfold cycSum
    rw [show N - 1 = (circ N i k).length - 1 by rw [hlen], sumIcc_ofList, hlast, hfirst,
      pathSum_circ]
    have h7 : ((2 * i + 7 : ℕ) : ℚ) ≠ 0 := by positivity
    have h10 : ((10 + 4 * k : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
    ring

theorem conjecture2 : Conjecture2 := by
  intro n hn
  rcases (show n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ 12 ≤ n by omega) with h | h | h | h | h | h
  · subst h; exact small7
  · subst h; exact small8
  · subst h; exact small9
  · subst h; exact small10
  · subst h; exact small11
  · exact big n h

end A322069
