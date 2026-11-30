import Mathlib

/-!
Exact values in the three small cases `d = 3, 4, 5` of Conjecture 4 of Daan van Berkel and
Wieb Bosma, On t-sumfree sequences, arXiv:2609.16843v2 (https://arxiv.org/abs/2609.16843).
Credit: @ethduke

The greedy strict 3-sumfree sequence `S_{1, d-1, 2d-1}` has (preperiod, period, modulus)
* `d = 3`: `S_{1,2,5}`, `(5, 1, 5)`: entries `1, 2, 5, 6, 7`, then `11 + 5j`;
* `d = 4`: `S_{1,3,7}`, `(7, 3, 27)`: entries `1, 3, 7, 8, 9, 10, 15`, then `29, 35, 36 + 27j`;
* `d = 5`: `S_{1,4,9}`, `(13, 10, 104)`: entries `1, 4, 9, 10, 11, 12, 13, 19, 37, 45, 46, 72, 79`,
  then `80, 81, 114, 115, 116, 123, 149, 150, 158, 176 + 104j`.

Proof outline (the method of the family proof for `d ≥ 6`, made generic in the data).
* The set of entries is `T = A ∪ {x ≥ L : x mod m ∈ R}` for explicit lists `A`, `R`.
* `not_sum`: no member of `T` is a sum of three distinct members. Since every element of `A` is
  below `L`, a sum with a periodic summand is periodic or not in `T` according to its residue, so
  this reduces to finite checks on `A` and on residues mod `m`, done by `decide`.
* `is_sum`: every non-member above the third entry is a sum of three distinct members: a finite
  witness table below a bound `X0`, and from `X0` on one triple `(a, b, r)` per residue class
  outside `R`, with `c = x - a - b` periodic of residue `r`.
* `seq_eq_gen`: an increasing enumeration `e` of a set with these two properties, starting with
  the three initial entries, is the greedy sequence (strong induction with the greedy rule `step`).
* `final`: the preperiod, period and modulus are read off from `e` (finite checks on first
  differences, then `e (n + p) = e n + m` from the preperiod on).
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

namespace OMA.VBB16843Small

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

/-- If an enumeration `e` of a set `P` satisfies the two sum properties, it is the sequence. -/
theorem seq_eq_gen (f g h : ℕ) (P : ℕ → Prop) (e : ℕ → ℕ) (hm : StrictMono e)
    (hmem : ∀ n, P (e n)) (hsurj : ∀ x, P x → ∃ n, e n = x)
    (h0 : e 0 = f) (h1 : e 1 = g) (h2 : e 2 = h)
    (hns : ∀ x a b c, P x → P a → P b → P c → a < b → b < c → a + b + c = x → False)
    (his : ∀ x, h < x → ¬ P x → ∃ a b c, P a ∧ P b ∧ P c ∧ a < b ∧ b < c ∧ a + b + c = x) :
    ∀ n, sumfree3 f g h n = e n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    match n with
    | 0 => rw [sumfree3]; exact h0.symm
    | 1 => rw [sumfree3]; exact h1.symm
    | 2 => rw [sumfree3]; exact h2.symm
    | n + 3 =>
      have IH' : ∀ i, i < n + 3 → sumfree3 f g h i = e i := fun i hi => IH i hi
      apply step
      · rw [IH' (n + 2) (by omega)]; exact hm (by omega)
      · rintro ⟨i, j, l, hij, hjl, hs⟩
        rw [IH' i i.isLt, IH' j j.isLt, IH' l l.isLt] at hs
        exact hns _ _ _ _ (hmem _) (hmem _) (hmem _) (hmem _) (hm hij) (hm hjl) hs
      · intro x hx1 hx2
        rw [IH' (n + 2) (by omega)] at hx1
        have hnm : ¬ P x := by
          intro hP
          obtain ⟨k, rfl⟩ := hsurj x hP
          have := hm.lt_iff_lt.mp hx1
          have := hm.lt_iff_lt.mp hx2
          omega
        have hx3 : h < x := by
          have : e 2 ≤ e (n + 2) := hm.monotone (by omega)
          rw [h2] at this; omega
        obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hs⟩ := his x hx3 hnm
        obtain ⟨i, rfl⟩ := hsurj a ha
        obtain ⟨j, rfl⟩ := hsurj b hb
        obtain ⟨l, rfl⟩ := hsurj c hc
        have hij := hm.lt_iff_lt.mp hab
        have hjl := hm.lt_iff_lt.mp hbc
        have hl : l < n + 3 := hm.lt_iff_lt.mp (by omega)
        refine ⟨⟨i, by omega⟩, ⟨j, by omega⟩, ⟨l, hl⟩, Fin.mk_lt_mk.mpr hij,
          Fin.mk_lt_mk.mpr hjl, ?_⟩
        simp only
        rw [IH' i (by omega), IH' j (by omega), IH' l hl]
        exact hs

/-! The explicit sets: a finite part `A` and a periodic part `x ≥ L`, `x mod m ∈ R` -/

/-- Membership in `A ∪ {x ≥ L : x mod m ∈ R}`. -/
abbrev memT (A R : List ℕ) (L m x : ℕ) : Prop := x ∈ A ∨ (L ≤ x ∧ x % m ∈ R)

/-- No member is a sum of three distinct members (finite checks on `A` and on residues). -/
lemma not_sum (A R : List ℕ) (L m : ℕ) (hAL : ∀ y ∈ A, y < L)
    (hN0 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c → ¬ memT A R L m (a + b + c))
    (hN1 : ∀ a ∈ A, ∀ b ∈ A, a < b → ∀ r ∈ R, (a + b + r) % m ∉ R)
    (hN2 : ∀ a ∈ A, ∀ r ∈ R, ∀ s ∈ R, (a + r + s) % m ∉ R)
    (hN3 : ∀ q ∈ R, ∀ r ∈ R, ∀ s ∈ R, (q + r + s) % m ∉ R)
    (x a b c : ℕ) (hx : memT A R L m x) (ha : memT A R L m a) (hb : memT A R L m b)
    (hc : memT A R L m c) (hab : a < b) (hbc : b < c) (hs : a + b + c = x) : False := by
  rcases hc with hcA | ⟨hcL, hcR⟩
  · have hcl := hAL c hcA
    have hbA : b ∈ A := by
      rcases hb with hbA | ⟨hbL, _⟩
      · exact hbA
      · omega
    have haA : a ∈ A := by
      rcases ha with haA | ⟨haL, _⟩
      · exact haA
      · omega
    exact hN0 a haA b hbA c hcA hab hbc (by rw [hs]; exact hx)
  · have hxR : x % m ∈ R := by
      rcases hx with hxA | ⟨_, hxR⟩
      · have := hAL x hxA; omega
      · exact hxR
    rcases hb with hbA | ⟨hbL, hbR⟩
    · have hbl := hAL b hbA
      have haA : a ∈ A := by
        rcases ha with haA | ⟨haL, _⟩
        · exact haA
        · omega
      refine hN1 a haA b hbA hab (c % m) hcR ?_
      rw [Nat.add_mod_mod, hs]; exact hxR
    · rcases ha with haA | ⟨haL, haR⟩
      · refine hN2 a haA (b % m) hbR (c % m) hcR ?_
        have e1 : (a + b % m + c % m) % m = (a + b + c) % m :=
          ((Nat.ModEq.refl a).add (Nat.mod_modEq b m)).add (Nat.mod_modEq c m)
        rw [e1, hs]; exact hxR
      · refine hN3 (a % m) haR (b % m) hbR (c % m) hcR ?_
        have e1 : (a % m + b % m + c % m) % m = (a + b + c) % m :=
          ((Nat.mod_modEq a m).add (Nat.mod_modEq b m)).add (Nat.mod_modEq c m)
        rw [e1, hs]; exact hxR

/-- A large non-member `x` is `a + b + c` with `c = x - a - b` in the periodic part. -/
lemma tail_sum (A R : List ℕ) (L m X0 x a b r : ℕ) (hL : 0 < L) (ha : memT A R L m a)
    (hb : memT A R L m b) (hab : a < b) (hr : r ∈ R) (hrm : r < m) (hX : a + b + b + L ≤ X0)
    (hx : X0 ≤ x) (hmod : (a + b + r) % m = x % m) :
    ∃ a b c, memT A R L m a ∧ memT A R L m b ∧ memT A R L m c ∧ a < b ∧ b < c ∧
      a + b + c = x := by
  refine ⟨a, b, x - a - b, ha, hb, Or.inr ⟨by omega, ?_⟩, hab, by omega, by omega⟩
  have h1 : (x - a - b + (a + b)) % m = (r + (a + b)) % m := by
    rw [show x - a - b + (a + b) = x by omega, show r + (a + b) = a + b + r by ring]
    exact hmod.symm
  have h2 : (x - a - b) % m = r % m := Nat.ModEq.add_right_cancel' (a + b) h1
  rw [h2, Nat.mod_eq_of_lt hrm]
  exact hr

/-- Every non-member above `h` is a sum of three distinct members: a witness table `S` below
`X0`, and a residue table `W` from `X0` on. -/
lemma is_sum (A R : List ℕ) (L m h X0 : ℕ) (S W : List (ℕ × ℕ × ℕ)) (hm : 0 < m)
    (hL : 0 < L) (hLX : L ≤ X0)
    (hS : ∀ t ∈ S, memT A R L m t.1 ∧ memT A R L m t.2.1 ∧ memT A R L m t.2.2 ∧
      t.1 < t.2.1 ∧ t.2.1 < t.2.2)
    (hScov : ∀ x, x < X0 → h < x → ¬ memT A R L m x → ∃ t ∈ S, t.1 + t.2.1 + t.2.2 = x)
    (hW : ∀ t ∈ W, memT A R L m t.1 ∧ memT A R L m t.2.1 ∧ t.1 < t.2.1 ∧ t.2.2 ∈ R ∧
      t.2.2 < m ∧ t.1 + t.2.1 + t.2.1 + L ≤ X0)
    (hWcov : ∀ ρ, ρ < m → ρ ∉ R → ∃ t ∈ W, (t.1 + t.2.1 + t.2.2) % m = ρ) :
    ∀ x, h < x → ¬ memT A R L m x → ∃ a b c, memT A R L m a ∧ memT A R L m b ∧
      memT A R L m c ∧ a < b ∧ b < c ∧ a + b + c = x := by
  intro x hx hnm
  rcases Nat.lt_or_ge x X0 with hlt | hge
  · obtain ⟨⟨a, b, c⟩, ht, hs⟩ := hScov x hlt hx hnm
    obtain ⟨h1, h2, h3, h4, h5⟩ := hS _ ht
    exact ⟨a, b, c, h1, h2, h3, h4, h5, hs⟩
  · have hρ : x % m ∉ R := fun hR => hnm (Or.inr ⟨by omega, hR⟩)
    obtain ⟨⟨a, b, r⟩, ht, hmod⟩ := hWcov (x % m) (Nat.mod_lt _ hm) hρ
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hW _ ht
    exact tail_sum A R L m X0 x a b r hL h1 h2 h3 h4 h5 h6 hge hmod

/-! The increasing enumeration -/

/-- Entry `j` of the periodic part: block `j / p`, offset `j mod p`, with `p` the length of `B`. -/
def eP (B : List ℕ) (m j : ℕ) : ℕ := B.getD (j % B.length) 0 + m * (j / B.length)

/-- The entries of `A`, followed by the periodic part. -/
def e (A B : List ℕ) (m n : ℕ) : ℕ :=
  if n < A.length then A.getD n 0 else eP B m (n - A.length)

/-- First differences of `e`. -/
def De (A B : List ℕ) (m n : ℕ) : ℕ := e A B m (n + 1) - e A B m n

lemma eP_block (B : List ℕ) (m q r : ℕ) (hr : r < B.length) :
    eP B m (B.length * q + r) = B.getD r 0 + m * q := by
  unfold eP
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
    add_zero]

lemma exists_block (p j : ℕ) (hp : 0 < p) : ∃ q r, r < p ∧ j = p * q + r :=
  ⟨j / p, j % p, Nat.mod_lt _ hp, (Nat.div_add_mod j p).symm⟩

lemma e_A (A B : List ℕ) (m n : ℕ) (hn : n < A.length) : e A B m n = A.getD n 0 := by
  unfold e; rw [if_pos hn]

lemma e_P (A B : List ℕ) (m j : ℕ) : e A B m (A.length + j) = eP B m j := by
  unfold e
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

lemma eP_lt_succ (B : List ℕ) (m : ℕ) (hp : 0 < B.length)
    (hB : ∀ r, r < B.length - 1 → B.getD r 0 < B.getD (r + 1) 0)
    (hBm : B.getD (B.length - 1) 0 < B.getD 0 0 + m) (j : ℕ) :
    eP B m j < eP B m (j + 1) := by
  obtain ⟨q, r, hr, rfl⟩ := exists_block B.length j hp
  rcases (by omega : r + 1 < B.length ∨ r + 1 = B.length) with h | h
  · rw [eP_block B m q r hr, show B.length * q + r + 1 = B.length * q + (r + 1) by ring,
      eP_block B m q (r + 1) h]
    have := hB r (by omega)
    omega
  · rw [eP_block B m q r hr, show B.length * q + r + 1 = B.length * (q + 1) + 0 by
      rw [mul_add]; omega, eP_block B m (q + 1) 0 hp, mul_add]
    obtain rfl : r = B.length - 1 := by omega
    omega

lemma e_lt_succ (A B : List ℕ) (m : ℕ) (hp : 0 < B.length)
    (hA : ∀ i, i < A.length - 1 → A.getD i 0 < A.getD (i + 1) 0)
    (hAB : A.getD (A.length - 1) 0 < B.getD 0 0)
    (hB : ∀ r, r < B.length - 1 → B.getD r 0 < B.getD (r + 1) 0)
    (hBm : B.getD (B.length - 1) 0 < B.getD 0 0 + m) (n : ℕ) :
    e A B m n < e A B m (n + 1) := by
  rcases (by omega : n + 1 < A.length ∨ n + 1 = A.length ∨ A.length ≤ n) with h | h | h
  · rw [e_A A B m n (by omega), e_A A B m (n + 1) h]
    exact hA n (by omega)
  · rw [e_A A B m n (by omega), show n + 1 = A.length + (B.length * 0 + 0) by omega, e_P,
      eP_block B m 0 0 hp]
    obtain rfl : n = A.length - 1 := by omega
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, n = A.length + j := ⟨n - A.length, by omega⟩
    rw [show A.length + j + 1 = A.length + (j + 1) by ring, e_P, e_P]
    exact eP_lt_succ B m hp hB hBm j

lemma e_mono (A B : List ℕ) (m : ℕ) (hp : 0 < B.length)
    (hA : ∀ i, i < A.length - 1 → A.getD i 0 < A.getD (i + 1) 0)
    (hAB : A.getD (A.length - 1) 0 < B.getD 0 0)
    (hB : ∀ r, r < B.length - 1 → B.getD r 0 < B.getD (r + 1) 0)
    (hBm : B.getD (B.length - 1) 0 < B.getD 0 0 + m) : StrictMono (e A B m) :=
  strictMono_nat_of_lt_succ (fun n => e_lt_succ A B m hp hA hAB hB hBm n)

lemma e_mem (A B R : List ℕ) (L m : ℕ) (hp : 0 < B.length)
    (hAm : ∀ i, i < A.length → memT A R L m (A.getD i 0))
    (hBL : ∀ r, r < B.length → L ≤ B.getD r 0)
    (hBR : ∀ r, r < B.length → B.getD r 0 % m ∈ R) (n : ℕ) : memT A R L m (e A B m n) := by
  rcases Nat.lt_or_ge n A.length with h | h
  · rw [e_A A B m n h]; exact hAm n h
  · obtain ⟨j, rfl⟩ : ∃ j, n = A.length + j := ⟨n - A.length, by omega⟩
    obtain ⟨q, r, hr, rfl⟩ := exists_block B.length j hp
    rw [e_P, eP_block B m q r hr]
    right
    refine ⟨?_, ?_⟩
    · have := hBL r hr; omega
    · rw [Nat.add_mul_mod_self_left]; exact hBR r hr

lemma e_surj (A B R : List ℕ) (L m : ℕ)
    (hAs : ∀ y ∈ A, ∃ i, i < A.length ∧ A.getD i 0 = y)
    (hRs : ∀ ρ ∈ R, ∃ r, r < B.length ∧ B.getD r 0 % m = ρ)
    (hBLm : ∀ r, r < B.length → B.getD r 0 < L + m) (x : ℕ) (hx : memT A R L m x) :
    ∃ n, e A B m n = x := by
  rcases hx with hx | ⟨hxL, hxR⟩
  · obtain ⟨i, hi, hiy⟩ := hAs x hx
    exact ⟨i, by rw [e_A A B m i hi]; exact hiy⟩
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
    rw [e_P, eP_block B m _ r hr]
    omega

/-! Shifts and differences -/

lemma e_shift (A B : List ℕ) (m : ℕ) (hp : 0 < B.length) (n : ℕ) (hn : A.length ≤ n) :
    e A B m (n + B.length) = e A B m n + m := by
  obtain ⟨j, rfl⟩ : ∃ j, n = A.length + j := ⟨n - A.length, by omega⟩
  obtain ⟨q, r, hr, rfl⟩ := exists_block B.length j hp
  rw [show A.length + (B.length * q + r) + B.length = A.length + (B.length * (q + 1) + r) by
    rw [mul_add]; omega, e_P, e_P, eP_block B m _ r hr, eP_block B m _ r hr, mul_add]
  omega

lemma e_shift_mul (A B : List ℕ) (m : ℕ) (hp : 0 < B.length) (K : ℕ) :
    ∀ n, A.length ≤ n → e A B m (n + B.length * K) = e A B m n + m * K := by
  induction K with
  | zero => intro n _; simp
  | succ K ih =>
    intro n hn
    rw [show n + B.length * (K + 1) = n + B.length * K + B.length by ring,
      e_shift A B m hp _ (by omega), ih n hn]
    ring

lemma De_shift_mul (A B : List ℕ) (m : ℕ) (hp : 0 < B.length) (K n : ℕ) (hn : A.length ≤ n) :
    De A B m (n + B.length * K) = De A B m n := by
  unfold De
  rw [show n + B.length * K + 1 = n + 1 + B.length * K by ring,
    e_shift_mul A B m hp K (n + 1) (by omega), e_shift_mul A B m hp K n hn]
  omega

/-- Preperiod `k`, period `p` and modulus `m` from the explicit form of the sequence. -/
theorem final (f g h : ℕ) (A B : List ℕ) (m k p : ℕ) (hk : A.length = k) (hpB : B.length = p)
    (hp : 0 < p) (hk0 : 0 < k) (hseq : ∀ n, sumfree3 f g h n = e A B m n)
    (hpmin : ∀ q, q < p → 0 < q → ∃ j, j < p ∧ De A B m (k + j + q) ≠ De A B m (k + j))
    (hkmin : De A B m (k - 1 + p) ≠ De A B m (k - 1)) :
    UltimatelyPeriodic (diff f g h) ∧
    IsLeast {p' : ℕ | 0 < p' ∧ ∃ k', ∀ n, k' ≤ n → diff f g h (n + p') = diff f g h n} p ∧
    IsLeast {k' : ℕ | ∀ n, k' ≤ n → diff f g h (n + p) = diff f g h n} k ∧
    ∀ n, k ≤ n → sumfree3 f g h (n + p) = sumfree3 f g h n + m := by
  subst hk hpB
  have hD : ∀ n, diff f g h n = De A B m n := by
    intro n; unfold diff De; rw [hseq, hseq]
  have hper : ∀ n, A.length ≤ n → diff f g h (n + B.length) = diff f g h n := by
    intro n hn
    rw [hD, hD]
    have := De_shift_mul A B m hp 1 n hn
    rwa [mul_one] at this
  refine ⟨⟨A.length, B.length, hp, hper⟩, ⟨⟨hp, A.length, hper⟩, ?_⟩, ⟨hper, ?_⟩, ?_⟩
  · rintro q ⟨hq, K, hK⟩
    by_contra hlt
    obtain ⟨j, hj, hne⟩ := hpmin q (by omega) hq
    have hKle : K ≤ B.length * K := Nat.le_mul_of_pos_left K hp
    have h1 := hK (A.length + j + B.length * K) (by omega)
    rw [hD, hD, show A.length + j + B.length * K + q = A.length + j + q + B.length * K by ring,
      De_shift_mul A B m hp K _ (by omega), De_shift_mul A B m hp K _ (by omega)] at h1
    exact hne h1
  · intro k' hk'
    by_contra hlt
    have h1 := hk' (A.length - 1) (by omega)
    rw [hD, hD] at h1
    exact hkmin h1
  · intro n hn
    rw [hseq, hseq]
    exact e_shift A B m hp n hn

/-! The case `d = 3`: `S_{1,2,5}` -/

/-- The first 5 entries (the preperiod). -/
def A3 : List ℕ := [1, 2, 5, 6, 7]

/-- The first period of the periodic part. -/
def B3 : List ℕ := [11]

/-- Residues mod 5 of the periodic part. -/
def R3 : List ℕ := [1]

/-- Witnesses `x = a + b + c` for the non-members `x` with 5 < x < 27. -/
def S3 : List (ℕ × ℕ × ℕ) :=
  [(1, 2, 5), (1, 2, 6), (1, 2, 7), (1, 5, 6), (1, 5, 7), (1, 2, 11), (2, 6, 7), (1, 5, 11),
   (1, 6, 11), (1, 2, 16), (2, 7, 11), (1, 5, 16), (1, 6, 16), (1, 2, 21), (2, 7, 16)]

/-- For each residue `ρ` outside `R3`, a triple `(a, b, r)` with `a + b + r ≡ ρ`. -/
def W3 : List (ℕ × ℕ × ℕ) :=
  [(2, 7, 1), (1, 5, 1), (2, 5, 1), (1, 2, 1)]

/-- The sequence `S_{1,2,5}` is the explicit enumeration. -/
theorem seq3 : ∀ n, sumfree3 1 2 5 n = e A3 B3 5 n :=
  seq_eq_gen 1 2 5 (memT A3 R3 11 5) (e A3 B3 5)
    (e_mono A3 B3 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
    (e_mem A3 B3 R3 11 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel))
    (e_surj A3 B3 R3 11 5 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (not_sum A3 R3 11 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
    (is_sum A3 R3 11 5 5 27 S3 W3 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel))

/-- The case `d = 3`: preperiod 5, period 1, modulus 5. -/
theorem small3 :
    UltimatelyPeriodic (diff 1 2 5) ∧
    IsLeast {p : ℕ | 0 < p ∧ ∃ k, ∀ n, k ≤ n → diff 1 2 5 (n + p) = diff 1 2 5 n} 1 ∧
    IsLeast {k : ℕ | ∀ n, k ≤ n → diff 1 2 5 (n + 1) = diff 1 2 5 n} 5 ∧
    ∀ n, 5 ≤ n → sumfree3 1 2 5 (n + 1) = sumfree3 1 2 5 n + 5 :=
  final 1 2 5 A3 B3 5 5 1 rfl rfl (by norm_num) (by norm_num) seq3
    (by decide +kernel) (by decide +kernel)

/-! The case `d = 4`: `S_{1,3,7}` -/

/-- The first 7 entries (the preperiod). -/
def A4 : List ℕ := [1, 3, 7, 8, 9, 10, 15]

/-- The first period of the periodic part. -/
def B4 : List ℕ := [29, 35, 36]

/-- Residues mod 27 of the periodic part. -/
def R4 : List ℕ := [2, 8, 9]

/-- Witnesses `x = a + b + c` for the non-members `x` with 7 < x < 69. -/
def S4 : List (ℕ × ℕ × ℕ) :=
  [(1, 3, 7), (1, 3, 8), (1, 3, 9), (1, 3, 10), (1, 7, 8), (1, 7, 9), (1, 7, 10), (1, 3, 15),
   (1, 9, 10), (3, 8, 10), (3, 9, 10), (1, 7, 15), (1, 8, 15), (1, 9, 15), (1, 10, 15),
   (3, 9, 15), (3, 10, 15), (7, 8, 15), (7, 9, 15), (7, 10, 15), (1, 3, 29), (9, 10, 15),
   (1, 7, 29), (1, 8, 29), (1, 3, 35), (1, 3, 36), (3, 9, 29), (3, 10, 29), (1, 7, 35),
   (1, 7, 36), (1, 8, 36), (1, 9, 36), (1, 10, 36), (3, 9, 36), (3, 10, 36), (7, 8, 35),
   (1, 15, 35), (1, 15, 36), (3, 15, 35), (3, 15, 36), (9, 10, 36), (7, 15, 35), (7, 15, 36),
   (8, 15, 36), (1, 3, 56), (10, 15, 36), (1, 7, 56), (1, 8, 56), (1, 3, 62), (1, 3, 63),
   (3, 9, 56)]

/-- For each residue `ρ` outside `R4`, a triple `(a, b, r)` with `a + b + r ≡ ρ`. -/
def W4 : List (ℕ × ℕ × ℕ) :=
  [(8, 10, 9), (9, 10, 9), (7, 15, 8), (7, 15, 9), (8, 15, 9), (1, 3, 2), (10, 15, 9),
   (1, 7, 2), (1, 8, 2), (1, 3, 8), (1, 3, 9), (3, 9, 2), (3, 10, 2), (1, 7, 8), (1, 7, 9),
   (1, 8, 9), (3, 7, 9), (3, 8, 9), (3, 9, 9), (3, 10, 9), (7, 8, 8), (7, 8, 9), (7, 9, 9),
   (8, 9, 9)]

/-- The sequence `S_{1,3,7}` is the explicit enumeration. -/
theorem seq4 : ∀ n, sumfree3 1 3 7 n = e A4 B4 27 n :=
  seq_eq_gen 1 3 7 (memT A4 R4 29 27) (e A4 B4 27)
    (e_mono A4 B4 27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
    (e_mem A4 B4 R4 29 27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel))
    (e_surj A4 B4 R4 29 27 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (not_sum A4 R4 29 27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
    (is_sum A4 R4 29 27 7 69 S4 W4 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel))

/-- The case `d = 4`: preperiod 7, period 3, modulus 27. -/
theorem small4 :
    UltimatelyPeriodic (diff 1 3 7) ∧
    IsLeast {p : ℕ | 0 < p ∧ ∃ k, ∀ n, k ≤ n → diff 1 3 7 (n + p) = diff 1 3 7 n} 3 ∧
    IsLeast {k : ℕ | ∀ n, k ≤ n → diff 1 3 7 (n + 3) = diff 1 3 7 n} 7 ∧
    ∀ n, 7 ≤ n → sumfree3 1 3 7 (n + 3) = sumfree3 1 3 7 n + 27 :=
  final 1 3 7 A4 B4 27 7 3 rfl rfl (by norm_num) (by norm_num) seq4
    (by decide +kernel) (by decide +kernel)

/-! The case `d = 5`: `S_{1,4,9}` -/

/-- The first 13 entries (the preperiod). -/
def A5 : List ℕ := [1, 4, 9, 10, 11, 12, 13, 19, 37, 45, 46, 72, 79]

/-- The first period of the periodic part. -/
def B5 : List ℕ := [80, 81, 114, 115, 116, 123, 149, 150, 158, 176]

/-- Residues mod 104 of the periodic part. -/
def R5 : List ℕ := [10, 11, 12, 19, 45, 46, 54, 72, 80, 81]

/-- Witnesses `x = a + b + c` for the non-members `x` with 9 < x < 257. -/
def S5 : List (ℕ × ℕ × ℕ) :=
  [(1, 4, 9), (1, 4, 10), (1, 4, 11), (1, 4, 12), (1, 4, 13), (1, 9, 10), (1, 9, 11),
   (1, 9, 12), (1, 9, 13), (1, 4, 19), (1, 11, 13), (1, 12, 13), (4, 10, 13), (4, 11, 13),
   (1, 9, 19), (1, 10, 19), (1, 11, 19), (1, 12, 19), (1, 13, 19), (4, 11, 19), (4, 12, 19),
   (4, 13, 19), (9, 10, 19), (9, 11, 19), (9, 12, 19), (9, 13, 19), (1, 4, 37), (11, 13, 19),
   (12, 13, 19), (1, 9, 37), (1, 10, 37), (1, 11, 37), (1, 4, 45), (1, 4, 46), (4, 11, 37),
   (4, 12, 37), (4, 13, 37), (1, 9, 45), (1, 9, 46), (1, 10, 46), (1, 11, 46), (1, 12, 46),
   (1, 13, 46), (4, 11, 46), (4, 12, 46), (4, 13, 46), (9, 10, 45), (1, 19, 45), (1, 19, 46),
   (9, 12, 46), (4, 19, 45), (4, 19, 46), (11, 13, 46), (12, 13, 46), (9, 19, 45), (9, 19, 46),
   (10, 19, 46), (11, 19, 46), (1, 4, 72), (13, 19, 46), (1, 9, 72), (1, 10, 72), (1, 4, 79),
   (1, 4, 80), (1, 4, 81), (4, 11, 72), (4, 12, 72), (1, 9, 79), (1, 9, 80), (1, 9, 81),
   (1, 10, 81), (1, 11, 81), (1, 12, 81), (1, 13, 81), (4, 11, 81), (4, 12, 81), (4, 13, 81),
   (1, 19, 79), (1, 19, 80), (1, 19, 81), (4, 19, 79), (4, 19, 80), (4, 19, 81), (11, 13, 81),
   (12, 13, 81), (9, 19, 79), (9, 19, 80), (9, 19, 81), (1, 37, 72), (11, 19, 81), (12, 19, 81),
   (4, 37, 72), (1, 37, 79), (1, 37, 80), (1, 4, 114), (1, 4, 115), (1, 4, 116), (4, 37, 81),
   (1, 9, 114), (1, 9, 115), (1, 9, 116), (1, 10, 116), (1, 4, 123), (1, 12, 116), (1, 13, 116),
   (4, 11, 116), (4, 12, 116), (1, 9, 123), (1, 10, 123), (1, 11, 123), (1, 12, 123),
   (1, 13, 123), (4, 11, 123), (4, 12, 123), (4, 13, 123), (12, 13, 116), (9, 10, 123),
   (1, 19, 123), (9, 12, 123), (9, 13, 123), (4, 19, 123), (11, 13, 123), (12, 13, 123),
   (9, 19, 123), (1, 37, 114), (1, 37, 115), (1, 4, 149), (1, 4, 150), (4, 37, 115),
   (4, 37, 116), (1, 9, 149), (1, 9, 150), (1, 10, 150), (1, 11, 150), (1, 4, 158),
   (1, 13, 150), (4, 11, 150), (4, 12, 150), (4, 13, 150), (1, 9, 158), (1, 10, 158),
   (1, 11, 158), (1, 12, 158), (1, 13, 158), (4, 11, 158), (4, 12, 158), (4, 13, 158),
   (9, 10, 158), (1, 19, 158), (9, 12, 158), (9, 13, 158), (1, 4, 176), (11, 13, 158),
   (12, 13, 158), (1, 9, 176), (1, 10, 176), (1, 11, 176), (1, 4, 184), (1, 4, 185),
   (4, 11, 176), (4, 12, 176), (4, 13, 176), (1, 9, 184), (1, 9, 185), (1, 10, 185),
   (1, 11, 185), (1, 12, 185), (1, 13, 185), (4, 11, 185), (4, 12, 185), (4, 13, 185),
   (1, 79, 123), (1, 19, 184), (1, 19, 185), (4, 79, 123), (4, 19, 184), (4, 19, 185),
   (11, 13, 185), (12, 13, 185), (9, 79, 123), (9, 19, 184), (9, 19, 185), (1, 37, 176),
   (11, 19, 185), (12, 19, 185), (4, 37, 176), (19, 79, 123), (1, 37, 184), (1, 4, 218),
   (1, 4, 219), (1, 4, 220), (4, 37, 185), (1, 9, 218), (1, 9, 219), (1, 9, 220), (1, 10, 220),
   (1, 4, 227), (1, 12, 220), (1, 13, 220), (4, 11, 220), (4, 12, 220), (1, 9, 227),
   (1, 10, 227), (1, 11, 227), (1, 12, 227), (1, 13, 227), (4, 11, 227), (4, 12, 227),
   (4, 13, 227), (12, 13, 220), (9, 10, 227), (1, 19, 227), (9, 12, 227), (1, 72, 176),
   (4, 19, 227), (11, 13, 227), (4, 72, 176), (9, 19, 227), (1, 37, 218)]

/-- For each residue `ρ` outside `R5`, a triple `(a, b, r)` with `a + b + r ≡ ρ`. -/
def W5 : List (ℕ × ℕ × ℕ) :=
  [(11, 12, 81), (11, 13, 81), (12, 13, 81), (9, 79, 19), (9, 19, 80), (9, 19, 81),
   (10, 19, 81), (11, 19, 81), (12, 19, 81), (13, 19, 81), (19, 79, 19), (1, 37, 80),
   (1, 4, 10), (1, 4, 11), (1, 4, 12), (4, 37, 81), (1, 9, 10), (1, 9, 11), (1, 9, 12),
   (1, 10, 12), (1, 4, 19), (4, 9, 12), (4, 10, 12), (4, 11, 12), (4, 12, 12), (1, 9, 19),
   (1, 10, 19), (1, 11, 19), (4, 9, 19), (4, 10, 19), (4, 11, 19), (4, 12, 19), (4, 13, 19),
   (12, 13, 12), (9, 10, 19), (9, 11, 19), (10, 11, 19), (10, 12, 19), (11, 12, 19),
   (11, 13, 19), (12, 13, 19), (9, 19, 19), (10, 19, 19), (11, 19, 19), (1, 4, 45), (1, 4, 46),
   (4, 37, 11), (4, 37, 12), (1, 9, 45), (1, 9, 46), (1, 10, 46), (4, 9, 45), (1, 4, 54),
   (4, 10, 46), (4, 11, 46), (4, 12, 46), (4, 13, 46), (1, 9, 54), (1, 10, 54), (1, 11, 54),
   (4, 9, 54), (4, 10, 54), (4, 11, 54), (4, 12, 54), (4, 13, 54), (9, 10, 54), (9, 11, 54),
   (10, 11, 54), (10, 12, 54), (1, 4, 72), (11, 13, 54), (12, 13, 54), (1, 9, 72), (1, 10, 72),
   (1, 11, 72), (1, 4, 80), (1, 4, 81), (4, 11, 72), (4, 12, 72), (4, 13, 72), (1, 9, 80),
   (1, 9, 81), (1, 10, 81), (4, 9, 80), (4, 9, 81), (4, 10, 81), (4, 11, 81), (4, 12, 81),
   (4, 13, 81), (9, 10, 80), (9, 10, 81), (9, 11, 81), (10, 11, 81), (10, 12, 81)]

/-- The sequence `S_{1,4,9}` is the explicit enumeration. -/
theorem seq5 : ∀ n, sumfree3 1 4 9 n = e A5 B5 104 n :=
  seq_eq_gen 1 4 9 (memT A5 R5 80 104) (e A5 B5 104)
    (e_mono A5 B5 104 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
    (e_mem A5 B5 R5 80 104 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel))
    (e_surj A5 B5 R5 80 104 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (not_sum A5 R5 80 104 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
    (is_sum A5 R5 80 104 9 257 S5 W5 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel))

/-- The case `d = 5`: preperiod 13, period 10, modulus 104. -/
theorem small5 :
    UltimatelyPeriodic (diff 1 4 9) ∧
    IsLeast {p : ℕ | 0 < p ∧ ∃ k, ∀ n, k ≤ n → diff 1 4 9 (n + p) = diff 1 4 9 n} 10 ∧
    IsLeast {k : ℕ | ∀ n, k ≤ n → diff 1 4 9 (n + 10) = diff 1 4 9 n} 13 ∧
    ∀ n, 13 ≤ n → sumfree3 1 4 9 (n + 10) = sumfree3 1 4 9 n + 104 :=
  final 1 4 9 A5 B5 104 13 10 rfl rfl (by norm_num) (by norm_num) seq5
    (by decide +kernel) (by decide +kernel)

end OMA.VBB16843Small
