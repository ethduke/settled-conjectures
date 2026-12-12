import Mathlib

/-!
Explicit diameters of Section 3 of arXiv 2610.08385: the involution formula, and the formula
for permutations supported on exactly four letters at n = 9

Source. A. Smolensky, `Cayley graph diameters for fixed cycle types are eventually
quasipolynomial`, arXiv 2610.08385 v1 (6 October 2026), Section 3 `Explicit diameters for
small n`. For a set of permutations of `n` letters the paper takes the group it generates and
the diameter `D_n` of its Cayley graph, that is, the largest word length of an element.
Section 3 says (LaTeX transcribed to plain text):

  `In many cases of interest it is easy to come up with very simple (conjectural) explicit
  formulas. In other cases the formulas appear to be manageable but less simple. For example:`
  (i)   `All permutations supported on exactly k letters:`
        `ceil(n/(k-1))` for `k` odd, `ceil(n/(k-1)) + [n = k-1 mod 2(k-1)]` for `k` even.
  (ii)  `All cycles of length at most k:` four formulas, for `k = 5, 6, 7, 8`, and
        `A general formula working for all k remains unclear.`
  (iii) `Involutions supported on at most 2k letters, i.e. of types 2^m, m <= k:`
        `ceil((n-1)/k)`.

No range of `n` or `k` is stated in the bullets themselves. The same section says that
`In practice the diameters usually appear to follow affine formulas from the first or second
admissible degree`, and its tables cover `n = 6, ..., 42`. The paper's second table
(`Diameters of the identity component for unions of conjugacy classes (n = 6-42)`) has rows
`invol. <= 4, 6, 8, 10, 12` that start at `n = max(6, 2k)`, and a row `supp = 4` that reads
`2, 3, 3, 3, 4, 4, 4` for `n = 6, ..., 12`.

Model used here. Permutations are `Equiv.Perm (Fin n)`. `ReachIn S j w` says that `w` is a
product of exactly `j` elements of the set `S`; `dist S w` is the least such `j`;
`IsDiameter S D` says that every permutation is such a product, that every word length is at
most `D`, and that some permutation has word length exactly `D`. In both cases treated here
the generated group is the whole symmetric group (this is part of `IsDiameter`). The
generating sets are
  `invGens n k`  = the permutations of cycle type `2^m` with `1 <= m <= k`   (bullet (iii)),
  `suppGens n k` = the permutations that move exactly `k` points             (bullet (i)).
Both sets are closed under inverses and under conjugation, so left and right word length
agree.

What is proved.
* `invol_diameter`: for all `k >= 1` and all `n >= k + 2`, the diameter for `invGens n k` is
  `ceil((n-1)/k)`. The value is written as the natural-number quotient
  `(n - 1 + (k - 1)) / k`, and `ceil_eq` identifies it with the ceiling of the rational
  number `(n-1)/k`. Since `2k >= k + 2` for `k >= 2`, this covers every `n >= 2k`, the range
  of the paper's table rows, and for `k = 1` (all transpositions) every `n >= 3`.
* `invol_diameter_max`: for all `k >= 1` and `n >= 3` the diameter is `max 2 (ceil((n-1)/k))`.
* `invol_diameter_small`: for `3 <= n <= k + 1` the diameter is `2` while `ceil((n-1)/k) = 1`.
  So among `n >= 2` the formula of bullet (iii) holds exactly when `n = 2` or `n >= k + 2`.
  The excluded range lies below `n = 2k`, the first degree in which the class `2^k` exists and
  the first entry of the paper's table rows; there the generating set is simply the set of
  all involutions (a remark, not formalized). It is recorded here as the range of validity
  of the formula, not as a counterexample to the paper.
* `invol_diameter_two`: for `n = 2` the diameter is `1 = ceil(1/k)`. (The cases `n <= 1`,
  where the group is trivial, are not formalized.)
* `supp_four_nine`: the diameter for `suppGens 9 4` is `3`, in agreement with the paper's own
  table. `printed_supp_formula_fails`: the formula printed in bullet (i) gives `4` at `k = 4`,
  `n = 9` (`printedSupp_four_nine`), so bullet (i) as printed is false there.
  This is a misprint rather than a wrong conjecture: see `What is not claimed`.

Proof of the involution formula. Let `rk f` be the number of moved points minus the number of
nontrivial cycles of `f`, that is, `n` minus the number of all cycles.
* `rk_cut`, `rk_join`, `rk_swap_mul`, `rk_mul`: multiplying by a transposition changes `rk` by
  at most one, and `rk` is subadditive. An element of `invGens n k` has `rk` at most `k`, so
  a product of `j` generators has `rk` at most `j k` (`reach_lower`); the `n`-cycle
  `finRotate n` has `rk = n - 1`. This is the lower bound.
* `two_invol`: every permutation `f` is a product `σ τ` of two involutions with
  `rk σ + rk τ = rk f` and `rk τ <= rk σ <= rk τ + 1` (induction on the support: cut one point
  off a cycle of the inverse and exchange the two factors). So `rk f <= 2k` gives word length
  at most `2` (`reach_two`).
* `cut_many`: if `2j <= rk f`, some involution with exactly `j` transpositions lowers `rk` by
  at least `j`. With `j = k` this gives, by induction, word length at most `t` whenever
  `rk f <= t k` and `t >= 2` (`reach_upper`). Finally `rk f <= n - 1`.

Proof for `suppGens 9 4`. The set is closed under conjugation, so word length depends on the
cycle type only. The table `tab` lists, for each of the 30 cycle types of nine points, one
permutation of that type and a factorization of it into at most three generators; the table
was found by a computer search and is checked in the kernel (`tab_ok`, `tab_complete`). The
lower bound: a product of two generators moves at most `8` points, and a `9`-cycle moves `9`.

What is not claimed.
* Bullet (ii) is not treated.
* No corrected form of bullet (i) is proved. The printed formula with the two parity cases
  exchanged (`ceil(n/(k-1))` for `k` even, `ceil(n/(k-1)) + [n = k-1 mod 2(k-1)]` for `k`
  odd) agrees with every entry of the paper's table rows `supp = 4, 5, 6, 7, 8`
  (`n <= 42`), whereas the printed formula disagrees with those rows exactly when
  `n = k-1 mod 2(k-1)` (too large for even `k`, for example `k = 4`, `n = 9`; too small for
  odd `k`, for example `k = 5`, `n = 12`, where the table has `4` and the formula `3`). So
  bullet (i) is in all likelihood a transcription slip. Only the single case `k = 4`,
  `n = 9` is formalized; the rest of this item is a numerical remark.
* The paper itself calls the formulas of Section 3 conjectural and gives no proofs for them.
* The numerical checks that guided this file (class-level breadth-first search for bullet
  (iii) with `k <= 5`, `n <= 12`) are not part of the formal proof.

Prior work known to the author of this file. That every permutation is a product of two
involutions is classical; the balanced form used here is a routine refinement. The paper's
introduction cites: Phongpattanacharoen and Siemons for the single class `2^s` (diameter
`ceil((n-2)/s) + [s odd]` for `n >= 4s`); M. H. Ghaffari and Z. Mostaghim (Trans. Comb. 6 (2017), no. 3, 45-59) for the set of all
products of `k` arbitrary transpositions, with value `ceil((n-2)/k + [k odd])`; and B. Subercaseaux (FUN 2026), Lemma 14, for the
permutations supported on at most `k` letters, with diameter `ceil((n-1)/(k-1))`. The union of
the classes `2^m`, `m <= k`, of bullet (iii) is not among the cited results. The lower bound
by counting cycles is standard.
Subercaseaux's formula with `k + 1` in place of `k` gives the same value `ceil((n-1)/k)`, and
the paper's table rows `supp <= k+1` and `invol. <= 2k` coincide; the two generating sets
are different (neither contains the other for `k >= 2`), so bullet (iii) is a neighbour of
that lemma and not a consequence of it. A search of the literature (December 2026) found no
earlier proof of bullet (iii) and no earlier note of the slip in bullet (i); MathOverflow
question 512777, which the paper cites, could not be read for this search. The two existing
Lean formalizations of the paper (the author's, and google-deepmind/formal-papers-2026,
arxiv/2610.08385) cover the main theorem and leave Section 3 out of scope.
-/

namespace SmolenskyExplicitDiameters

open Equiv

section Generic

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The rank of a permutation: moved points minus nontrivial cycles, that is,
`n` minus the number of all cycles (fixed points included). -/
def rk (f : Perm α) : ℕ := f.support.card - Multiset.card f.cycleType

lemma two_card_le (f : Perm α) : 2 * Multiset.card f.cycleType ≤ f.support.card := by
  rw [← Perm.sum_cycleType]
  have h : Multiset.card f.cycleType • 2 ≤ f.cycleType.sum :=
    Multiset.card_nsmul_le_sum (fun x hx => Perm.two_le_of_mem_cycleType hx)
  simpa [mul_comm] using h

lemma rk_add (f : Perm α) : rk f + Multiset.card f.cycleType = f.support.card := by
  have := two_card_le f
  unfold rk; omega

omit [Fintype α] [DecidableEq α] in
lemma exists_moved {f : Perm α} (h : f ≠ 1) : ∃ x, f x ≠ x := by
  by_contra hne
  push Not at hne
  exact h (Perm.ext hne)

lemma rk_one : rk (1 : Perm α) = 0 := by simp [rk]

lemma rk_inv (f : Perm α) : rk f⁻¹ = rk f := by
  unfold rk; rw [Perm.support_inv, Perm.cycleType_inv]

lemma rk_eq_zero {f : Perm α} (h : rk f = 0) : f = 1 := by
  have h1 := two_card_le f
  have h2 := rk_add f
  have : f.support.card = 0 := by omega
  exact Perm.card_support_eq_zero.1 this

lemma step_long (f : Perm α) (x : α) (hx : f x ≠ x) (hff : f (f x) ≠ x) :
    (swap x (f x) * f).support.card + 1 = f.support.card ∧
    Multiset.card (swap x (f x) * f).cycleType = Multiset.card f.cycleType := by
  constructor
  · rw [Perm.support_swap_mul_eq f x hff, Finset.sdiff_singleton_eq_erase,
      Finset.card_erase_of_mem (Perm.mem_support.2 hx)]
    have : 0 < f.support.card := Finset.card_pos.2 ⟨x, Perm.mem_support.2 hx⟩
    omega
  · have hzc : (f.cycleOf x).IsCycle := Perm.isCycle_cycleOf f hx
    have hzm : f.cycleOf x ∈ f.cycleFactorsFinset :=
      Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Perm.mem_support.2 hx)
    have hd : Perm.Disjoint (f * (f.cycleOf x)⁻¹) (f.cycleOf x) :=
      Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hzm
    generalize hz : f.cycleOf x = z at hzc hd
    have hzx : z x = f x := by rw [← hz]; exact Perm.cycleOf_apply_self f x
    have hzfx : z (f x) = f (f x) := by
      rw [← hz]
      exact Perm.SameCycle.cycleOf_apply (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl f x))
    generalize hr : f * z⁻¹ = r at hd
    have hf : f = r * z := by rw [← hr]; simp
    have hzzx : z (z x) ≠ x := by rw [hzx, hzfx]; exact hff
    have hz' : (swap x (z x) * z).IsCycle := hzc.swap_mul (by rw [hzx]; exact hx) hzzx
    have hd' : Perm.Disjoint (swap x (z x) * z) r := by
      rw [Perm.disjoint_iff_disjoint_support, Perm.support_swap_mul_eq z x hzzx]
      exact (Perm.disjoint_iff_disjoint_support.1 hd.symm).mono_left Finset.sdiff_subset
    have e1 : swap x (f x) * f = (swap x (z x) * z) * r := by
      rw [hzx, mul_assoc, ← hd.commute.eq, ← hf]
    rw [e1, hd'.cycleType_mul, hz'.cycleType, hf, hd.cycleType_mul, hzc.cycleType]
    simp [add_comm]

lemma step_two (f : Perm α) (x : α) (hx : f x ≠ x) (hff : f (f x) = x) :
    (swap x (f x) * f).support.card + 2 = f.support.card ∧
    Multiset.card (swap x (f x) * f).cycleType + 1 = Multiset.card f.cycleType := by
  generalize hy : f x = y at *
  generalize hg : swap x y * f = g
  have hgx : g x = x := by rw [← hg]; simp [hy]
  have hgy : g y = y := by rw [← hg]; simp [hff]
  have hd : Perm.Disjoint (swap x y) g := by
    intro t
    by_cases h1 : t = x
    · right; rw [h1, hgx]
    by_cases h2 : t = y
    · right; rw [h2, hgy]
    left; exact swap_apply_of_ne_of_ne h1 h2
  have hf : f = swap x y * g := by rw [← hg]; simp
  have hsw : (swap x y).cycleType = {2} :=
    Perm.isSwap_iff_cycleType.1 ⟨x, y, Ne.symm hx, rfl⟩
  have hct : f.cycleType = {2} + g.cycleType := by
    rw [hf, hd.cycleType_mul, hsw]
  constructor
  · rw [← Perm.sum_cycleType, ← Perm.sum_cycleType, hct]
    simp [add_comm]
  · rw [hct]; simp [add_comm]

/-- Cutting the point `x` off its cycle lowers the rank by exactly one. -/
lemma rk_cut (f : Perm α) (x : α) (hx : f x ≠ x) : rk (swap x (f x) * f) + 1 = rk f := by
  have h1 := rk_add f
  have h2 := rk_add (swap x (f x) * f)
  have h3 := two_card_le f
  by_cases h : f (f x) = x
  · have := step_two f x hx h
    omega
  · have := step_long f x hx h
    omega

omit [Fintype α] in
lemma cut_apply_self (f : Perm α) (x : α) : (swap x (f x) * f) x = x := by simp

lemma support_cut (f : Perm α) (x : α) :
    (swap x (f x) * f).support ⊆ f.support.erase x := by
  intro y hy
  rw [Perm.mem_support] at hy
  rw [Finset.mem_erase, Perm.mem_support]
  refine ⟨fun e => hy (by rw [e]; simp), fun e => ?_⟩
  rw [Perm.mul_apply, e] at hy
  by_cases h1 : y = x
  · exact hy (by rw [h1] at e ⊢; rw [e, swap_apply_left]) |>.elim
  by_cases h2 : y = f x
  · have h3 : f (f x) = f x := by rw [← h2]; exact e
    exact h1 (h2.trans (f.injective h3))
  exact hy (swap_apply_of_ne_of_ne h1 h2)

lemma card_support_cut_lt (f : Perm α) (x : α) (hx : f x ≠ x) :
    (swap x (f x) * f).support.card < f.support.card := by
  have h := Finset.card_le_card (support_cut f x)
  rw [Finset.card_erase_of_mem (Perm.mem_support.2 hx)] at h
  have : 0 < f.support.card := Finset.card_pos.2 ⟨x, Perm.mem_support.2 hx⟩
  omega

/-- Joining a fixed point to another point raises the rank by exactly one. -/
lemma rk_join (g : Perm α) (a b : α) (hab : a ≠ b) (hga : g a = a) :
    rk (swap a b * g) = rk g + 1 := by
  have h2a : (swap a b * g) a = b := by simp [hga]
  have hg : g = swap a ((swap a b * g) a) * (swap a b * g) := by rw [h2a]; simp
  have hne : (swap a b * g) a ≠ a := by rw [h2a]; exact Ne.symm hab
  have hs := rk_cut (swap a b * g) a hne
  rw [← hg] at hs
  omega

/-- Multiplying by a transposition raises the rank by at most one. -/
lemma rk_swap_mul_le : ∀ (N : ℕ) (f : Perm α), f.support.card ≤ N → ∀ a b : α,
    rk (swap a b * f) ≤ rk f + 1 := by
  intro N
  induction N with
  | zero =>
    intro f hf a b
    have hf1 : f = 1 := Perm.card_support_eq_zero.1 (Nat.le_zero.1 hf)
    subst hf1
    by_cases hab : a = b
    · subst hab; rw [swap_self]; exact Nat.le_succ _
    · rw [rk_join 1 a b hab (by simp)]
  | succ N ih =>
    intro f hf a b
    by_cases hab : a = b
    · subst hab; rw [swap_self]; exact Nat.le_succ _
    by_cases hfa : f a = a
    · rw [rk_join f a b hab hfa]
    by_cases hfb : f a = b
    · have := rk_cut f a hfa
      rw [hfb] at this
      omega
    have hlt := card_support_cut_lt f a hfa
    have hcut := rk_cut f a hfa
    have hfix := cut_apply_self f a
    generalize hc : f a = c at *
    generalize hh : swap a c * f = h1 at *
    have hf' : f = swap a c * h1 := by rw [← hh]; simp
    have key : swap a b * f = swap a c * (swap c b * h1) := by
      have e := Equiv.swap_mul_swap_mul_swap (x := b) (y := c) (z := a) (Ne.symm hfb)
        (Ne.symm hab)
      rw [hf', ← mul_assoc, ← mul_assoc, ← e]
      simp [swap_comm, mul_assoc]
    have hga : (swap c b * h1) a = a := by
      rw [Perm.mul_apply, hfix]
      exact swap_apply_of_ne_of_ne (Ne.symm hfa) hab
    have h3 := ih h1 (by omega) c b
    rw [key, rk_join _ a c (Ne.symm hfa) hga]
    omega

lemma rk_swap_mul (f : Perm α) (a b : α) : rk (swap a b * f) ≤ rk f + 1 :=
  rk_swap_mul_le _ f le_rfl a b

/-- The rank is subadditive. -/
lemma rk_mul_le : ∀ (N : ℕ) (g f : Perm α), rk g ≤ N → rk (g * f) ≤ rk g + rk f := by
  intro N
  induction N with
  | zero =>
    intro g f hg
    have : g = 1 := rk_eq_zero (Nat.le_zero.1 hg)
    subst this; simp [rk_one]
  | succ N ih =>
    intro g f hg
    by_cases h1 : g = 1
    · subst h1; simp [rk_one]
    obtain ⟨x, hx⟩ := exists_moved h1
    have hcut := rk_cut g x hx
    have h2 := ih (swap x (g x) * g) f (by omega)
    have h3 := rk_swap_mul (swap x (g x) * g * f) x (g x)
    have e : swap x (g x) * (swap x (g x) * g * f) = g * f := by
      simp [← mul_assoc]
    rw [e] at h3
    omega

lemma rk_mul (g f : Perm α) : rk (g * f) ≤ rk g + rk f := rk_mul_le _ g f le_rfl


/-! Involutions -/

lemma invol_cycleType {g : Perm α} (h : g * g = 1) :
    g.cycleType = Multiset.replicate (rk g) 2 ∧ g.support.card = 2 * rk g := by
  have h2 : g ^ 2 = 1 := by rw [pow_two]; exact h
  have hct : g.cycleType = Multiset.replicate (Multiset.card g.cycleType) 2 := by
    rw [Multiset.eq_replicate_card]
    intro b hb
    have h3 : b ∣ 2 := (Perm.dvd_of_mem_cycleType hb).trans (orderOf_dvd_of_pow_eq_one h2)
    have h4 := Perm.two_le_of_mem_cycleType hb
    rcases (Nat.dvd_prime Nat.prime_two).1 h3 with h5 | h5
    · omega
    · exact h5
  have hs : g.support.card = 2 * Multiset.card g.cycleType := by
    rw [← Perm.sum_cycleType]
    conv_lhs => rw [hct]
    simp [mul_comm]
  have hr := rk_add g
  have hrk : rk g = Multiset.card g.cycleType := by omega
  rw [hrk]
  exact ⟨hct, hs⟩

lemma of_cycleType_replicate {g : Perm α} {m : ℕ} (h : g.cycleType = Multiset.replicate m 2) :
    g * g = 1 ∧ rk g = m := by
  constructor
  · rw [← pow_two]
    apply orderOf_dvd_iff_pow_eq_one.1
    rw [← Perm.lcm_cycleType, h]
    apply Multiset.lcm_dvd.2
    intro b hb
    rw [Multiset.eq_of_mem_replicate hb]
  · have hr := rk_add g
    rw [← Perm.sum_cycleType, h] at hr
    simp at hr
    omega

omit [Fintype α] [DecidableEq α] in
lemma inv_of_invol {g : Perm α} (h : g * g = 1) : g⁻¹ = g :=
  (eq_inv_of_mul_eq_one_left h).symm

omit [Fintype α] in
lemma disjoint_swap {g : Perm α} {x y : α} (hx : g x = x) (hy : g y = y) :
    Perm.Disjoint (swap x y) g := by
  intro t
  by_cases h1 : t = x
  · right; rw [h1, hx]
  by_cases h2 : t = y
  · right; rw [h2, hy]
  left; exact swap_apply_of_ne_of_ne h1 h2

omit [Fintype α] in
lemma swap_mul_invol {g : Perm α} {x y : α} (hg : g * g = 1) (hx : g x = x) (hy : g y = y) :
    (swap x y * g) * (swap x y * g) = 1 := by
  have hc := (disjoint_swap hx hy).commute.eq
  rw [mul_assoc, ← mul_assoc g, ← hc, mul_assoc, hg, mul_one, swap_mul_self]

lemma support_swap_mul_subset {g : Perm α} {x y : α} {s : Finset α} (hx : x ∈ s) (hy : y ∈ s)
    (hg : g.support ⊆ s) : (swap x y * g).support ⊆ s := by
  intro t ht
  have h1 := Perm.support_mul_le (swap x y) g ht
  rcases Finset.mem_union.1 h1 with h2 | h2
  · rw [Perm.mem_support] at h2
    by_cases h3 : t = x
    · rw [h3]; exact hx
    by_cases h4 : t = y
    · rw [h4]; exact hy
    exact (h2 (swap_apply_of_ne_of_ne h3 h4)).elim
  · exact hg h2

/-- Every permutation is a product of two involutions `σ τ` whose numbers of transpositions
are balanced (`rk τ ≤ rk σ ≤ rk τ + 1`) and add up to the rank; moreover `τ` may be asked to fix
any given point. -/
lemma two_invol : ∀ (N : ℕ) (f : Perm α), f.support.card ≤ N → ∀ x : α,
    ∃ σ τ : Perm α, f = σ * τ ∧ σ * σ = 1 ∧ τ * τ = 1 ∧ σ.support ⊆ f.support ∧
      τ.support ⊆ f.support ∧ τ x = x ∧ rk τ ≤ rk σ ∧ rk σ ≤ rk τ + 1 ∧
      rk σ + rk τ = rk f := by
  intro N
  induction N with
  | zero =>
    intro f hf x
    have hf1 : f = 1 := Perm.card_support_eq_zero.1 (Nat.le_zero.1 hf)
    subst hf1
    exact ⟨1, 1, by simp, by simp, by simp, by simp, by simp, by simp, le_rfl, by simp,
      by simp [rk_one]⟩
  | succ N ih =>
    intro f hf x
    by_cases hf1 : f = 1
    · subst hf1
      exact ⟨1, 1, by simp, by simp, by simp, by simp, by simp, by simp, le_rfl, by simp,
        by simp [rk_one]⟩
    have H : ∀ x : α, f x ≠ x → ∃ σ τ : Perm α, f = σ * τ ∧ σ * σ = 1 ∧ τ * τ = 1 ∧
        σ.support ⊆ f.support ∧ τ.support ⊆ f.support ∧ τ x = x ∧ rk τ ≤ rk σ ∧
        rk σ ≤ rk τ + 1 ∧ rk σ + rk τ = rk f := by
      intro x hx
      have hlt := card_support_cut_lt f x hx
      have hcut := rk_cut f x hx
      have hfix := cut_apply_self f x
      have hsub := support_cut f x
      have hxs : x ∈ f.support := Perm.mem_support.2 hx
      have hy : f x ∈ f.support := by
        rw [Perm.mem_support]; exact fun e => hx (f.injective e)
      generalize hyy : f x = y at *
      generalize hp : swap x y * f = p at *
      have hf' : f = swap x y * p := by rw [← hp]; simp
      obtain ⟨σ, τ, e, hσ, hτ, sσ, sτ, hτy, r1, r2, r3⟩ :=
        ih p⁻¹ (by rw [Perm.support_inv]; omega) y
      rw [Perm.support_inv] at sσ sτ
      rw [rk_inv] at r3
      have hpe : p = τ * σ := by
        have : p = (σ * τ)⁻¹ := by rw [← e, inv_inv]
        rw [this, mul_inv_rev, inv_of_invol hσ, inv_of_invol hτ]
      have hsub' : p.support ⊆ f.support := hsub.trans (Finset.erase_subset _ _)
      have hxp : x ∉ p.support := Perm.notMem_support.2 hfix
      have hτx : τ x = x := Perm.notMem_support.1 (fun h => hxp (sτ h))
      have hσx : σ x = x := Perm.notMem_support.1 (fun h => hxp (sσ h))
      refine ⟨swap x y * τ, σ, ?_, swap_mul_invol hτ hτx hτy, hσ, ?_, sσ.trans hsub', hσx,
        ?_, ?_, ?_⟩
      · rw [hf', hpe, mul_assoc]
      · exact support_swap_mul_subset hxs hy (sτ.trans hsub')
      · rw [rk_join τ x y (Ne.symm hx) hτx]; omega
      · rw [rk_join τ x y (Ne.symm hx) hτx]; omega
      · rw [rk_join τ x y (Ne.symm hx) hτx]; omega
    by_cases hx : f x = x
    · obtain ⟨z, hz⟩ := exists_moved hf1
      obtain ⟨σ, τ, e, hσ, hτ, sσ, sτ, -, r⟩ := H z hz
      exact ⟨σ, τ, e, hσ, hτ, sσ, sτ,
        Perm.notMem_support.1 (fun h => (Perm.mem_support.1 (sτ h)) hx), r⟩
    · exact H x hx

/-- If `2 j ≤ rk f` then some involution `g` with exactly `j` transpositions lowers the rank
by `j`. -/
lemma cut_many : ∀ (j : ℕ) (f : Perm α), 2 * j ≤ rk f →
    ∃ g : Perm α, g * g = 1 ∧ g.support ⊆ f.support ∧ rk g = j ∧ rk (g * f) + j ≤ rk f := by
  intro j
  induction j with
  | zero =>
    intro f _
    exact ⟨1, by simp, by simp, rk_one, by simp⟩
  | succ j ih =>
    intro f hf
    have hf1 : f ≠ 1 := by
      intro e; rw [e, rk_one] at hf; omega
    obtain ⟨x, hx⟩ := exists_moved hf1
    have hcut := rk_cut f x hx
    have hfix := cut_apply_self f x
    have hsub := support_cut f x
    have hxs : x ∈ f.support := Perm.mem_support.2 hx
    have hy : f x ∈ f.support := by
      rw [Perm.mem_support]; exact fun e => hx (f.injective e)
    generalize hyy : f x = y at *
    generalize hp : swap x y * f = p at *
    have hsub' : p.support ⊆ f.support := hsub.trans (Finset.erase_subset _ _)
    by_cases hpy : p y = y
    · obtain ⟨g, hg, sg, rg, hr⟩ := ih p (by omega)
      have hgx : g x = x := Perm.notMem_support.1 (fun h => (Perm.mem_support.1 (sg h)) hfix)
      have hgy : g y = y := Perm.notMem_support.1 (fun h => (Perm.mem_support.1 (sg h)) hpy)
      refine ⟨swap x y * g, swap_mul_invol hg hgx hgy,
        support_swap_mul_subset hxs hy (sg.trans hsub'), ?_, ?_⟩
      · rw [rk_join g x y (Ne.symm hx) hgx, rg]
      · have e : swap x y * g * f = g * p := by
          rw [(disjoint_swap hgx hgy).commute.eq, mul_assoc, hp]
        rw [e]; omega
    · have hcut2 := rk_cut p y hpy
      have hfix2 := cut_apply_self p y
      have hsub2 := support_cut p y
      generalize hzz : p y = z at *
      generalize hq : swap y z * p = q at *
      have hp' : p = swap y z * q := by rw [← hq]; simp
      have hqx : q x = x := by
        rw [← hq, Perm.mul_apply, hfix]
        refine swap_apply_of_ne_of_ne (Ne.symm hx) ?_
        intro e
        have : p x = p y := by rw [hfix, hzz, e]
        exact hx (p.injective this).symm
      obtain ⟨g, hg, sg, rg, hr⟩ := ih q (by omega)
      have hgx : g x = x := Perm.notMem_support.1 (fun h => (Perm.mem_support.1 (sg h)) hqx)
      have hgy : g y = y := Perm.notMem_support.1 (fun h => (Perm.mem_support.1 (sg h)) hfix2)
      refine ⟨swap x y * g, swap_mul_invol hg hgx hgy,
        support_swap_mul_subset hxs hy
          ((sg.trans (hsub2.trans (Finset.erase_subset _ _))).trans hsub'), ?_, ?_⟩
      · rw [rk_join g x y (Ne.symm hx) hgx, rg]
      · have e : swap x y * g * f = swap (g y) (g z) * (g * q) := by
          rw [(disjoint_swap hgx hgy).commute.eq, mul_assoc, hp, hp', ← mul_assoc,
            Equiv.mul_swap_eq_swap_mul, mul_assoc]
        have h3 := rk_swap_mul (g * q) (g y) (g z)
        rw [e]; omega

end Generic

/-! Word distance and diameter -/

/-- `ReachIn S j w`: the permutation `w` is a product of exactly `j` elements of `S`. -/
def ReachIn {n : ℕ} (S : Set (Perm (Fin n))) : ℕ → Perm (Fin n) → Prop
  | 0, w => w = 1
  | j + 1, w => ∃ v, ReachIn S j v ∧ ∃ g ∈ S, w = v * g

/-- The word length of `w` over `S`: the least number of factors (it is `0` by convention if
`w` is not a product of elements of `S`). -/
noncomputable def dist {n : ℕ} (S : Set (Perm (Fin n))) (w : Perm (Fin n)) : ℕ :=
  sInf {j | ReachIn S j w}

/-- `IsDiameter S D`: every permutation of `Fin n` is a product of elements of `S`, every word
length is at most `D`, and some permutation has word length exactly `D`. -/
def IsDiameter {n : ℕ} (S : Set (Perm (Fin n))) (D : ℕ) : Prop :=
  (∀ w, ∃ j, ReachIn S j w) ∧ (∀ w, dist S w ≤ D) ∧ ∃ w, dist S w = D

/-- Bullet (iii): the involutions of cycle type `2^m` with `1 ≤ m ≤ k`. -/
def invGens (n k : ℕ) : Set (Perm (Fin n)) :=
  {g | ∃ m, 1 ≤ m ∧ m ≤ k ∧ g.cycleType = Multiset.replicate m 2}

/-- Bullet (i): the permutations that move exactly `k` points. -/
def suppGens (n k : ℕ) : Set (Perm (Fin n)) :=
  {g | g.support.card = k}

section Reach

variable {n : ℕ} {S : Set (Perm (Fin n))}

lemma isDiameter_of {D : ℕ} (h1 : ∀ w, ∃ j, j ≤ D ∧ ReachIn S j w)
    (h2 : ∃ w, ∀ j, ReachIn S j w → D ≤ j) : IsDiameter S D := by
  have hd : ∀ w, dist S w ≤ D := by
    intro w
    obtain ⟨j, hj, hr⟩ := h1 w
    exact (Nat.sInf_le hr).trans hj
  refine ⟨fun w => ?_, hd, ?_⟩
  · obtain ⟨j, -, hr⟩ := h1 w
    exact ⟨j, hr⟩
  · obtain ⟨w, hw⟩ := h2
    refine ⟨w, le_antisymm (hd w) ?_⟩
    obtain ⟨j, -, hr⟩ := h1 w
    exact hw _ (Nat.sInf_mem (s := {j | ReachIn S j w}) ⟨j, hr⟩)

lemma reach_left : ∀ (j : ℕ) (w g : Perm (Fin n)), ReachIn S j w → g ∈ S →
    ReachIn S (j + 1) (g * w)
  | 0, w, g, h, hg => by
    have hw : w = 1 := h
    exact ⟨1, rfl, g, hg, by rw [hw, mul_one, one_mul]⟩
  | j + 1, w, g, h, hg => by
    obtain ⟨v, hv, g', hg', e⟩ := h
    exact ⟨g * v, reach_left j v g hv hg, g', hg', by rw [e, mul_assoc]⟩

end Reach

section Invol

variable {n k : ℕ}

lemma mem_invGens_iff (g : Perm (Fin n)) :
    g ∈ invGens n k ↔ g * g = 1 ∧ 1 ≤ rk g ∧ rk g ≤ k := by
  constructor
  · rintro ⟨m, h1, h2, h3⟩
    obtain ⟨h4, h5⟩ := of_cycleType_replicate h3
    exact ⟨h4, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨rk g, h2, h3, (invol_cycleType h1).1⟩

lemma rk_le (f : Perm (Fin n)) : rk f + 1 ≤ n ∨ f = 1 := by
  by_cases h : f = 1
  · right; exact h
  left
  have h1 := rk_add f
  have h2 : f.support.card ≤ n := by
    have := Finset.card_le_univ f.support
    rwa [Fintype.card_fin] at this
  have h3 : Multiset.card f.cycleType ≠ 0 := by
    intro e
    exact h (Perm.cycleType_eq_zero.1 (Multiset.card_eq_zero.1 e))
  omega

lemma reach_two (f : Perm (Fin n)) (h : rk f ≤ 2 * k) :
    ∃ j, j ≤ 2 ∧ ReachIn (invGens n k) j f := by
  by_cases hf1 : f = 1
  · exact ⟨0, by omega, hf1⟩
  obtain ⟨x, -⟩ := exists_moved hf1
  obtain ⟨σ, τ, e, hσ, hτ, -, -, -, r1, r2, r3⟩ := two_invol _ f le_rfl x
  by_cases hτ0 : rk τ = 0
  · have hτ1 : τ = 1 := rk_eq_zero hτ0
    have hσg : σ ∈ invGens n k := by
      rw [mem_invGens_iff]
      refine ⟨hσ, ?_, by omega⟩
      by_contra h0
      have : σ = 1 := rk_eq_zero (by omega)
      exact hf1 (by rw [e, this, hτ1, mul_one])
    exact ⟨1, by omega, 1, rfl, σ, hσg, by rw [e, hτ1, mul_one, one_mul]⟩
  · have hσg : σ ∈ invGens n k := by
      rw [mem_invGens_iff]; exact ⟨hσ, by omega, by omega⟩
    have hτg : τ ∈ invGens n k := by
      rw [mem_invGens_iff]; exact ⟨hτ, by omega, by omega⟩
    exact ⟨2, le_rfl, σ, ⟨1, rfl, σ, hσg, by rw [one_mul]⟩, τ, hτg, e⟩

lemma reach_upper (hk : 1 ≤ k) : ∀ t : ℕ, 2 ≤ t → ∀ f : Perm (Fin n), rk f ≤ t * k →
    ∃ j, j ≤ t ∧ ReachIn (invGens n k) j f := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun f hf => reach_two f hf
  | succ t ht ih =>
    intro f hf
    by_cases h2 : rk f ≤ 2 * k
    · obtain ⟨j, hj, hr⟩ := reach_two f h2
      exact ⟨j, by omega, hr⟩
    obtain ⟨g, hg, -, rg, hr⟩ := cut_many k f (by omega)
    have hgg : g ∈ invGens n k := by
      rw [mem_invGens_iff]; exact ⟨hg, by omega, by omega⟩
    have h3 : rk (g * f) ≤ t * k := by
      have : (t + 1) * k = t * k + k := by ring
      omega
    obtain ⟨j, hj, hr⟩ := ih (g * f) h3
    refine ⟨j + 1, by omega, ?_⟩
    have e : f = g * (g * f) := by rw [← mul_assoc, hg, one_mul]
    rw [e]
    exact reach_left j _ g hr hgg

lemma reach_lower : ∀ (j : ℕ) (w : Perm (Fin n)), ReachIn (invGens n k) j w → rk w ≤ j * k
  | 0, w, h => by
    have hw : w = 1 := h
    rw [hw, rk_one]; omega
  | j + 1, w, h => by
    obtain ⟨v, hv, g, hg, e⟩ := h
    have h1 := reach_lower j v hv
    have h2 := ((mem_invGens_iff g).1 hg).2.2
    have h3 := rk_mul v g
    have : (j + 1) * k = j * k + k := by ring
    rw [e]; omega

lemma rk_finRotate (hn : 2 ≤ n) : rk (finRotate n) = n - 1 := by
  unfold rk
  rw [cycleType_finRotate_of_le hn, support_finRotate_of_le hn]
  simp

/-- Bullet (iii) in full: for `k ≥ 1` and `n ≥ 3` the diameter is `max 2 ⌈(n-1)/k⌉`. -/
theorem invol_diameter_max (hk : 1 ≤ k) (hn : 3 ≤ n) :
    IsDiameter (invGens n k) (max 2 ((n - 1 + (k - 1)) / k)) := by
  have hdiv := Nat.div_add_mod (n - 1 + (k - 1)) k
  have hmod := Nat.mod_lt (n - 1 + (k - 1)) (show 0 < k by omega)
  generalize hq : (n - 1 + (k - 1)) / k = q at *
  generalize hm : (n - 1 + (k - 1)) % k = m at *
  generalize hkq : k * q = kq at *
  apply isDiameter_of
  · intro w
    apply reach_upper hk _ (le_max_left _ _)
    have h1 : q * k ≤ max 2 q * k := Nat.mul_le_mul_right k (le_max_right _ _)
    rw [mul_comm q k, hkq] at h1
    rcases rk_le w with h | h
    · omega
    · rw [h, rk_one]; omega
  · refine ⟨finRotate n, fun j hr => ?_⟩
    have h1 := reach_lower j _ hr
    rw [rk_finRotate (by omega)] at h1
    apply max_le
    · rcases j with _ | _ | j
      · have : finRotate n = 1 := hr
        have h2 := rk_finRotate (n := n) (by omega)
        rw [this, rk_one] at h2; omega
      · obtain ⟨v, hv, g, ⟨m', hm1, hm2, hct⟩, e⟩ := hr
        have hv1 : v = 1 := hv
        rw [hv1, one_mul] at e
        rw [← e, cycleType_finRotate_of_le (by omega)] at hct
        have h3 : n ∈ Multiset.replicate m' 2 := by rw [← hct]; simp
        have := Multiset.eq_of_mem_replicate h3
        omega
      · omega
    · by_contra hlt
      have hlt' : j + 1 ≤ q := by omega
      have h2 : k * (j + 1) ≤ k * q := Nat.mul_le_mul_left k hlt'
      have h3 : k * (j + 1) = j * k + k := by ring
      omega

/-- Bullet (iii) of Section 3 for all `k ≥ 1` and all `n ≥ k + 2`: the diameter of the Cayley
graph of `S_n` with respect to the involutions of types `2^m`, `1 ≤ m ≤ k`, is `⌈(n-1)/k⌉`
(written here as the natural-number quotient `(n - 1 + (k - 1)) / k`). -/
theorem invol_diameter (hk : 1 ≤ k) (hn : k + 2 ≤ n) :
    IsDiameter (invGens n k) ((n - 1 + (k - 1)) / k) := by
  have h := invol_diameter_max hk (show 3 ≤ n by omega)
  have h2 : 2 ≤ (n - 1 + (k - 1)) / k := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  rwa [max_eq_right h2] at h

/-- In the range `3 ≤ n ≤ k + 1` (which is below `n = 2k`, outside the paper's tables) the
diameter is `2`, while `⌈(n-1)/k⌉ = 1`: the formula of bullet (iii) does not extend there. -/
theorem invol_diameter_small (hn : 3 ≤ n) (hnk : n ≤ k + 1) :
    IsDiameter (invGens n k) 2 ∧ (n - 1 + (k - 1)) / k = 1 := by
  have h := invol_diameter_max (show 1 ≤ k by omega) hn
  have h2 : (n - 1 + (k - 1)) / k = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  rw [h2] at h
  exact ⟨h, h2⟩

/-- For `n = 2` the diameter is `1`, which is the value of the formula. -/
theorem invol_diameter_two (hk : 1 ≤ k) :
    IsDiameter (invGens 2 k) 1 ∧ (2 - 1 + (k - 1)) / k = 1 := by
  refine ⟨?_, ?_⟩
  · apply isDiameter_of
    · intro w
      by_cases hw : w = 1
      · exact ⟨0, by omega, hw⟩
      · have h1 : w * w = 1 := by revert w; decide
        have h2 : rk w ≠ 0 := fun e => hw (rk_eq_zero e)
        have h3 : rk w + 1 ≤ 2 := (rk_le w).resolve_right hw
        have hg : w ∈ invGens 2 k := by
          rw [mem_invGens_iff]; exact ⟨h1, by omega, by omega⟩
        exact ⟨1, le_rfl, 1, rfl, w, hg, by rw [one_mul]⟩
    · refine ⟨finRotate 2, fun j hr => ?_⟩
      rcases j with _ | j
      · have h1 : finRotate 2 = 1 := hr
        have h2 := rk_finRotate (n := 2) le_rfl
        rw [h1, rk_one] at h2; omega
      · omega
  · apply Nat.div_eq_of_lt_le <;> omega

/-- The natural-number quotient used above is the ceiling of `(n - 1) / k`. -/
theorem ceil_eq (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (n - 1 + (k - 1)) / k = ⌈((n : ℚ) - 1) / k⌉₊ := by
  have hdiv := Nat.div_add_mod (n - 1 + (k - 1)) k
  have hmod := Nat.mod_lt (n - 1 + (k - 1)) (show 0 < k by omega)
  generalize hq : (n - 1 + (k - 1)) / k = q at *
  generalize hm : (n - 1 + (k - 1)) % k = m at *
  have hkpos : (0 : ℚ) < k := by exact_mod_cast hk
  have hcast : ((n : ℚ) - 1) = ((n - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hcast]
  apply le_antisymm
  · rcases q with _ | q
    · exact Nat.zero_le _
    · rw [Nat.add_one_le_iff, Nat.lt_ceil, lt_div_iff₀ hkpos]
      have h1 : q * k < n - 1 := by
        have : k * (q + 1) = q * k + k := by ring
        omega
      exact_mod_cast h1
  · rw [Nat.ceil_le, div_le_iff₀ hkpos]
    have h1 : n - 1 ≤ q * k := by
      have : k * q = q * k := by ring
      omega
    exact_mod_cast h1

end Invol

/-! Bullet (i) at `k = 4`, `n = 9` -/

section SuppFour

lemma reach_list {n : ℕ} {S : Set (Perm (Fin n))} : ∀ L : List (Perm (Fin n)),
    (∀ g ∈ L, g ∈ S) → ReachIn S L.length L.prod
  | [], _ => rfl
  | g :: L, h => by
    rw [List.prod_cons]
    exact reach_left _ _ g (reach_list L (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')))
      (h g List.mem_cons_self)

lemma reach_conj {n : ℕ} {S : Set (Perm (Fin n))}
    (hS : ∀ g ∈ S, ∀ c : Perm (Fin n), c * g * c⁻¹ ∈ S) (c : Perm (Fin n)) :
    ∀ (j : ℕ) (w : Perm (Fin n)), ReachIn S j w → ReachIn S j (c * w * c⁻¹)
  | 0, w, h => by
    have hw : w = 1 := h
    show c * w * c⁻¹ = 1
    rw [hw]; simp
  | j + 1, w, h => by
    obtain ⟨v, hv, g, hg, e⟩ := h
    refine ⟨c * v * c⁻¹, reach_conj hS c j v hv, c * g * c⁻¹, hS g hg c, ?_⟩
    rw [e]; simp [mul_assoc]

lemma suppGens_conj {n k : ℕ} : ∀ g ∈ suppGens n k, ∀ c : Perm (Fin n),
    c * g * c⁻¹ ∈ suppGens n k := by
  intro g hg c
  show (c * g * c⁻¹).support.card = k
  rw [Perm.card_support_conj]
  exact hg

theorem prodO_apply {α : Type*} [DecidableEq α] (O : List (List α)) (x : α)
    (h : x ∉ O.flatten) :
    (O.map List.formPerm).prod x = x := by
  induction O with
  | nil => simp
  | cons c O ih =>
    simp only [List.flatten_cons, List.mem_append, not_or] at h
    simp only [List.map_cons, List.prod_cons, Perm.mul_apply, ih h.2]
    exact List.formPerm_apply_of_notMem h.1

/-- The cycle type of a product of disjoint cycles. -/
theorem cycleType_prodO {α : Type*} [DecidableEq α] [Fintype α] (O : List (List α))
    (h : O.flatten.Nodup) (hl : ∀ c ∈ O, 2 ≤ c.length) :
    (O.map List.formPerm).prod.cycleType = ((O.map List.length : List ℕ) : Multiset ℕ) := by
  induction O with
  | nil => simp
  | cons c O ih =>
    simp only [List.flatten_cons] at h
    have hO := List.nodup_append.1 h
    have hc2 := hl c List.mem_cons_self
    simp only [List.map_cons, List.prod_cons]
    have hd : (c.formPerm).Disjoint (O.map List.formPerm).prod := by
      intro x
      by_cases hx : x ∈ c
      · right
        apply prodO_apply
        intro hx2
        exact hO.2.2 x hx x hx2 rfl
      · left
        exact List.formPerm_apply_of_notMem hx
    rw [hd.cycleType_mul, ih hO.2.1 (fun d hd => hl d (List.mem_cons_of_mem _ hd)),
      (List.isCycle_formPerm hO.1 hc2).cycleType, List.support_formPerm_of_nodup _ hO.1,
      List.toFinset_card_of_nodup hO.1]
    · simp
    · intro x hx
      rw [hx] at hc2
      simp at hc2

/-- The partitions with parts in `[2, p]` and sum at most `b`, as nonincreasing lists: first the
number `k` of parts `p`, then a partition with parts at most `p - 1`. -/
def parts : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | 1, _ => [[]]
  | p + 2, b => (List.range (b / (p + 2) + 1)).flatMap
      (fun k => (parts (p + 1) (b - k * (p + 2))).map (fun r => List.replicate k (p + 2) ++ r))


/-- The lists of `parts p b` are partitions with parts in `[2, p]` and sum at most `b`. -/
theorem parts_mem (p b : ℕ) (l : List ℕ) (h : l ∈ parts p b) :
    (∀ x ∈ l, 2 ≤ x ∧ x ≤ p) ∧ l.sum ≤ b := by
  induction p generalizing b l with
  | zero => simp [parts] at h; subst h; simp
  | succ p ih =>
    cases p with
    | zero => simp [parts] at h; subst h; simp
    | succ p =>
      simp only [parts, List.mem_flatMap, List.mem_map, List.mem_range] at h
      obtain ⟨k, hk, r, hr, rfl⟩ := h
      obtain ⟨h1, h2⟩ := ih _ r hr
      have hk' : k * (p + 2) ≤ b := by
        have := Nat.lt_succ_iff.1 hk
        exact (Nat.le_div_iff_mul_le (by omega)).1 this
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · have := List.eq_of_mem_replicate hx; omega
        · have := h1 x hx; omega
      · rw [List.sum_append, List.sum_replicate]; simp; omega

/-- Every such multiset is listed. -/
theorem parts_complete (p b : ℕ) (μ : Multiset ℕ) (h1 : ∀ x ∈ μ, 2 ≤ x ∧ x ≤ p)
    (h2 : μ.sum ≤ b) : ∃ l ∈ parts p b, (l : Multiset ℕ) = μ := by
  induction p generalizing b μ with
  | zero =>
    have : μ = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]; intro x hx; have := h1 x hx; omega
    subst this; exact ⟨[], by simp [parts], rfl⟩
  | succ p ih =>
    cases p with
    | zero =>
      have : μ = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]; intro x hx; have := h1 x hx; omega
      subst this; exact ⟨[], by simp [parts], rfl⟩
    | succ p =>
      set k := μ.count (p + 2) with hkdef
      set μ' := μ.filter (· ≠ p + 2) with hμ'
      have hsplit : μ = Multiset.replicate k (p + 2) + μ' := by
        have : μ.filter (· = p + 2) = Multiset.replicate k (p + 2) := by
          rw [Multiset.filter_eq']
        rw [← this]; exact (Multiset.filter_add_not _ μ).symm
      have hsum : μ.sum = k * (p + 2) + μ'.sum := by
        conv_lhs => rw [hsplit]
        rw [Multiset.sum_add, Multiset.sum_replicate]; simp
      have hkb : k ≤ b / (p + 2) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      have h1' : ∀ x ∈ μ', 2 ≤ x ∧ x ≤ p + 1 := by
        intro x hx
        rw [hμ', Multiset.mem_filter] at hx
        have := h1 x hx.1; have := hx.2; omega
      obtain ⟨l, hl, hlμ⟩ := ih (b - k * (p + 2)) μ' h1' (by omega)
      refine ⟨List.replicate k (p + 2) ++ l, ?_, ?_⟩
      · simp only [parts, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨k, by omega, l, hl, rfl⟩
      · rw [← Multiset.coe_add, hlμ, Multiset.coe_replicate]; exact hsplit.symm

/-- The product of the cycles given by a list of lists. -/
def prodO (O : List (List (Fin 9))) : Perm (Fin 9) := (O.map List.formPerm).prod

/-- One row per cycle type of `Fin 9`: a permutation of that type as a list of disjoint cycles,
and a factorization of it into at most three permutations (each again a list of cycles) that move
exactly four points. Found by computer search. -/
def tab : List (List (List (Fin 9)) × List (List (List (Fin 9)))) :=
  [
    ([],
      []),
    ([[0, 1]],
      [[[0, 2], [1, 3]], [[0, 3, 1, 2]]]),
    ([[0, 1], [2, 3]],
      [[[0, 1], [2, 3]]]),
    ([[0, 1], [2, 3], [4, 5]],
      [[[0, 1, 2, 3]], [[1, 3], [4, 5]]]),
    ([[0, 1], [2, 3], [4, 5], [6, 7]],
      [[[0, 1], [2, 3]], [[4, 5], [6, 7]]]),
    ([[0, 1, 2]],
      [[[0, 2, 3, 1]], [[0, 3, 2, 1]]]),
    ([[0, 1, 2], [3, 4]],
      [[[0, 1], [2, 3]], [[1, 3, 4, 2]]]),
    ([[0, 1, 2], [3, 4], [5, 6]],
      [[[0, 1], [3, 4]], [[1, 2], [5, 6]]]),
    ([[0, 1, 2], [3, 4], [5, 6], [7, 8]],
      [[[0, 1], [2, 3]], [[1, 3, 4, 2]], [[5, 6], [7, 8]]]),
    ([[0, 1, 2], [3, 4, 5]],
      [[[0, 1, 2, 3]], [[2, 3, 4, 5]]]),
    ([[0, 1, 2], [3, 4, 5], [6, 7]],
      [[[0, 1], [2, 3]], [[1, 3, 4, 2]], [[4, 5], [6, 7]]]),
    ([[0, 1, 2], [3, 4, 5], [6, 7, 8]],
      [[[0, 1], [3, 4]], [[1, 2], [6, 7]], [[4, 5], [7, 8]]]),
    ([[0, 1, 2, 3]],
      [[[0, 1, 2, 3]]]),
    ([[0, 1, 2, 3], [4, 5]],
      [[[0, 1], [2, 3]], [[1, 3], [4, 5]]]),
    ([[0, 1, 2, 3], [4, 5], [6, 7]],
      [[[0, 1, 2, 3]], [[4, 5], [6, 7]]]),
    ([[0, 1, 2, 3], [4, 5, 6]],
      [[[0, 1], [2, 3]], [[0, 4], [1, 3]], [[0, 4, 5, 6]]]),
    ([[0, 1, 2, 3], [4, 5, 6], [7, 8]],
      [[[0, 1], [2, 3]], [[1, 3], [4, 5]], [[5, 6], [7, 8]]]),
    ([[0, 1, 2, 3], [4, 5, 6, 7]],
      [[[0, 1, 2, 3]], [[4, 5, 6, 7]]]),
    ([[0, 1, 2, 3, 4]],
      [[[0, 1, 3, 2]], [[1, 3, 4, 2]]]),
    ([[0, 1, 2, 3, 4], [5, 6]],
      [[[0, 1, 2, 3]], [[3, 4], [5, 6]]]),
    ([[0, 1, 2, 3, 4], [5, 6], [7, 8]],
      [[[0, 1], [2, 3]], [[1, 3], [5, 6]], [[3, 4], [7, 8]]]),
    ([[0, 1, 2, 3, 4], [5, 6, 7]],
      [[[0, 1], [2, 3]], [[1, 3, 4, 5]], [[4, 5, 6, 7]]]),
    ([[0, 1, 2, 3, 4], [5, 6, 7, 8]],
      [[[0, 1, 2, 3]], [[3, 4, 5, 6]], [[4, 6, 7, 8]]]),
    ([[0, 1, 2, 3, 4, 5]],
      [[[0, 1], [2, 3]], [[1, 3, 4, 5]]]),
    ([[0, 1, 2, 3, 4, 5], [6, 7]],
      [[[0, 1], [2, 3]], [[1, 3], [4, 5]], [[3, 5], [6, 7]]]),
    ([[0, 1, 2, 3, 4, 5], [6, 7, 8]],
      [[[0, 1, 2, 3]], [[3, 4, 5, 6]], [[5, 6, 7, 8]]]),
    ([[0, 1, 2, 3, 4, 5, 6]],
      [[[0, 1, 2, 3]], [[3, 4, 5, 6]]]),
    ([[0, 1, 2, 3, 4, 5, 6], [7, 8]],
      [[[0, 1], [2, 3]], [[1, 3, 4, 5]], [[5, 6], [7, 8]]]),
    ([[0, 1, 2, 3, 4, 5, 6, 7]],
      [[[0, 1], [2, 3]], [[1, 3], [4, 5]], [[3, 5, 6, 7]]]),
    ([[0, 1, 2, 3, 4, 5, 6, 7, 8]],
      [[[0, 1], [2, 3]], [[1, 3, 4, 5]], [[5, 6, 7, 8]]])]

/-- The property of a row that is checked by evaluation. -/
def RowOK (e : List (List (Fin 9)) × List (List (List (Fin 9)))) : Prop :=
  e.1.flatten.Nodup ∧ (∀ c ∈ e.1, 2 ≤ c.length) ∧ e.2.length ≤ 3 ∧
    (∀ g ∈ e.2, (prodO g).support.card = 4) ∧ prodO e.1 = (e.2.map prodO).prod

instance (e : List (List (Fin 9)) × List (List (List (Fin 9)))) : Decidable (RowOK e) := by
  unfold RowOK; infer_instance

theorem tab_ok : ∀ e ∈ tab, RowOK e := by
  decide +kernel

theorem tab_complete : ∀ l ∈ parts 9 9, ∃ e ∈ tab, e.1.map List.length = l := by
  decide +kernel

/-- Every permutation of nine points is a product of at most three permutations each moving
exactly four points. -/
theorem supp_four_nine_le (w : Perm (Fin 9)) : ∃ j, j ≤ 3 ∧ ReachIn (suppGens 9 4) j w := by
  have h1 : ∀ x ∈ w.cycleType, 2 ≤ x ∧ x ≤ 9 := by
    intro x hx
    refine ⟨Perm.two_le_of_mem_cycleType hx, ?_⟩
    have h := Multiset.le_sum_of_mem hx
    rw [Perm.sum_cycleType] at h
    have := Finset.card_le_univ w.support
    rw [Fintype.card_fin] at this
    omega
  have h2 : w.cycleType.sum ≤ 9 := by
    rw [Perm.sum_cycleType]
    have := Finset.card_le_univ w.support
    rwa [Fintype.card_fin] at this
  obtain ⟨l, hl, hlw⟩ := parts_complete 9 9 w.cycleType h1 h2
  obtain ⟨e, he, hel⟩ := tab_complete l hl
  obtain ⟨c1, c2, c3, c4, c5⟩ := tab_ok e he
  have hct : (prodO e.1).cycleType = w.cycleType := by
    unfold prodO
    rw [cycleType_prodO e.1 c1 c2, hel, hlw]
  obtain ⟨c, hc⟩ := isConj_iff.1 (Perm.isConj_iff_cycleType_eq.2 hct)
  refine ⟨e.2.length, c3, ?_⟩
  have hr : ReachIn (suppGens 9 4) (e.2.map prodO).length (e.2.map prodO).prod := by
    apply reach_list
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact c4 g0 hg0
  rw [List.length_map, ← c5] at hr
  rw [← hc]
  exact reach_conj suppGens_conj c _ _ hr

lemma card_support_le_of_reach {n : ℕ} : ∀ (j : ℕ) (w : Perm (Fin n)),
    ReachIn (suppGens n 4) j w → w.support.card ≤ 4 * j
  | 0, w, h => by
    have hw : w = 1 := h
    rw [hw]; simp
  | j + 1, w, h => by
    obtain ⟨v, hv, g, hg, e⟩ := h
    have h1 := card_support_le_of_reach j v hv
    have h2 : g.support.card = 4 := hg
    have h3 := Finset.card_le_card (Perm.support_mul_le v g)
    have h4 := Finset.card_union_le v.support g.support
    rw [e]
    simp only [Finset.sup_eq_union] at h3
    omega

/-- The diameter of the Cayley graph of `S_9` with respect to the permutations supported on
exactly four letters is `3`. -/
theorem supp_four_nine : IsDiameter (suppGens 9 4) 3 := by
  apply isDiameter_of supp_four_nine_le
  refine ⟨finRotate 9, fun j hr => ?_⟩
  have h := card_support_le_of_reach j _ hr
  rw [support_finRotate_of_le (by omega)] at h
  simp at h
  omega

/-- The formula printed in bullet (i) for the permutations supported on exactly `k` letters:
`⌈n/(k-1)⌉` for odd `k`, and `⌈n/(k-1)⌉ + [n ≡ k-1 mod 2(k-1)]` for even `k`. -/
def printedSupp (k n : ℕ) : ℕ :=
  if k % 2 = 1 then (n + (k - 2)) / (k - 1)
  else (n + (k - 2)) / (k - 1) + (if n % (2 * (k - 1)) = k - 1 then 1 else 0)

theorem printedSupp_four_nine : printedSupp 4 9 = 4 := by decide

lemma isDiameter_unique {n : ℕ} {S : Set (Perm (Fin n))} {D D' : ℕ} (h : IsDiameter S D)
    (h' : IsDiameter S D') : D = D' := by
  obtain ⟨-, h1, w, hw⟩ := h
  obtain ⟨-, h1', w', hw'⟩ := h'
  have a := h1 w'
  have b := h1' w
  omega

/-- Bullet (i) as printed is false at `k = 4`, `n = 9`: the printed value is `4`, the diameter
is `3`. -/
theorem printed_supp_formula_fails : ¬ IsDiameter (suppGens 9 4) (printedSupp 4 9) := by
  intro h
  have := isDiameter_unique h supp_four_nine
  rw [printedSupp_four_nine] at this
  omega

end SuppFour




end SmolenskyExplicitDiameters
