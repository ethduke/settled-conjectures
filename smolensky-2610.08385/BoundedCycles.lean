import Mathlib

/-!
# Cycles of bounded length on the symmetric group

Smolensky, arXiv:2610.08385v1, Section 3, second family of explicit
diameters. Every cycle of length 2 through k is allowed, on any letters.

* `word_metric` characterizes the exact distance of every permutation by
  partitioning its disjoint cycles into blocks (k ≥ 2).
* `bounded_cycle_diameter` gives a single formula for all k ≥ 4 and n ≥ 4.
  With h = floor(2k/3), the diameter is the first d ≥ 2 with n ≤ capacity k d.
  For k mod 3 equal to 0, 1, 2 respectively, the capacities are
  d h - (d mod 2), d h + 1, d h + 1 - (d mod 2).
* `closed_diameter` computes the same value using division and a parity test.
* `diameter_five` through `diameter_eight` are the four conjectural formulas
  of Section 3. The ceilings are written using natural number division.

The rank lemmas and the definitions of word distance and diameter are
from ExplicitDiameters.lean, repeated here to keep the proof standalone.
-/

namespace BoundedCycles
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
end Reach

/-! ## Weight and overlapping supports -/

section

variable {n : ℕ}

def wt (p : Perm (Fin n)) := p.support.card + Multiset.card p.cycleType

lemma wt_add {f g : Perm (Fin n)} (hd : f.Disjoint g) : wt (f * g) = wt f + wt g := by
  unfold wt
  rw [hd.card_support_mul, hd.cycleType_mul, Multiset.card_add]
  omega

lemma wt_rk (f : Perm (Fin n)) : wt f + rk f = 2 * f.support.card := by
  have := rk_add f
  unfold wt
  omega

/-- An overlap saves at least two units of weight. We count the full
union of the supports, including points fixed by the product. -/
lemma overlap_aux (g : Perm (Fin n)) : ∀ N (f : Perm (Fin n)), f.support.card ≤ N → ¬ f.Disjoint g →
    2 * (f.support ∪ g.support).card + 2 ≤ wt f + wt g + rk (f * g) := by
  intro N
  induction N with
  | zero =>
    intro f hf hd
    rw [Perm.card_support_eq_zero.mp (by omega : f.support.card = 0)] at hd
    exact (hd (Perm.disjoint_one_left g)).elim
  | succ N ih =>
    intro f hf hd
    have h1 := wt_rk f
    have h2 := wt_rk g
    by_cases hs : f.support ⊆ g.support
    · rw [Finset.union_eq_right.mpr hs]
      have h3 := rk_mul f⁻¹ (f * g)
      rw [inv_mul_cancel_left, rk_inv] at h3
      have h4 := Perm.card_cycleType_pos.mpr (show f ≠ 1 from
        fun e => hd (e.symm ▸ Perm.disjoint_one_left g))
      have := rk_add f
      omega
    obtain ⟨x, hx, hg⟩ := Finset.not_subset.mp hs
    have hfx := Perm.mem_support.mp hx
    have hgx : g x = x := not_not.mp (mt Perm.mem_support.mpr hg)
    let r := swap x (f x) * f
    have hr : rk r + 1 = rk f := rk_cut f x hfx
    have hrx : r x = x := cut_apply_self f x
    have hr' : rk (f * g) = rk (r * g) + 1 := by
      have h := rk_join (r * g) x (f x) hfx.symm (by simp [hgx, hrx])
      simpa [r, ← mul_assoc] using h
    have hsub : r.support ⊆ f.support := (support_cut f x).trans (Finset.erase_subset _ _)
    have hi : (r.support ∩ g.support).card ≤ (f.support ∩ g.support).card :=
      Finset.card_le_card (Finset.inter_subset_inter hsub (Finset.Subset.refl _))
    have hc := Finset.card_union_add_card_inter f.support g.support
    have hc' := Finset.card_union_add_card_inter r.support g.support
    have h3 := wt_rk r
    by_cases hdis : r.Disjoint g
    · have ha := wt_add hdis
      have hb := wt_rk (r * g)
      rw [hdis.card_support_mul] at hb
      have hp : 0 < (f.support ∩ g.support).card := by
        rw [Finset.card_pos, ← Finset.not_disjoint_iff_nonempty_inter]
        exact mt Perm.disjoint_iff_disjoint_support.mpr hd
      omega
    · have hlt : r.support.card < f.support.card := card_support_cut_lt f x hfx
      have := ih r (by omega) hdis
      omega

lemma overlap {f g : Perm (Fin n)} (hd : ¬ f.Disjoint g) : wt (f * g) + 2 ≤ wt f + wt g := by
  have := overlap_aux g _ f le_rfl hd
  have := wt_rk (f * g)
  have h : (f * g).support.card ≤ (f.support ∪ g.support).card :=
    Finset.card_le_card (Perm.support_mul_le _ _)
  omega

def gens (n k : ℕ) : Set (Perm (Fin n)) := {p | p.IsCycle ∧ p.support.card ≤ k}

def AtMost (k d : ℕ) (p : Perm (Fin n)) : Prop := ∃ j, j ≤ d ∧ ReachIn (gens n k) j p

variable {k d e : ℕ} {p q : Perm (Fin n)}

lemma AtMost.mono (h : AtMost k d p) (he : d ≤ e) : AtMost k e p := by
  obtain ⟨j, hj, hp⟩ := h
  exact ⟨j, hj.trans he, hp⟩

lemma AtMost.mul (hp : AtMost k d p) (hq : AtMost k e q) : AtMost k (d + e) (p * q) := by
  obtain ⟨i, hi, hi'⟩ := hp
  obtain ⟨j, hj, hj'⟩ := hq
  refine ⟨i + j, by omega, ?_⟩
  clear hj
  induction j generalizing q with
  | zero =>
    have : q = 1 := hj'
    simpa [this] using hi'
  | succ j ih =>
    obtain ⟨v, hv, g, hg, rfl⟩ := hj'
    exact ⟨p * v, ih hv, g, hg, (mul_assoc ..).symm⟩

lemma atOne (hp : p ∈ gens n k) : AtMost k 1 p :=
  ⟨1, le_rfl, 1, rfl, p, hp, (one_mul p).symm⟩

end

/-! ## Decomposing words into blocks -/

section

variable {n k d e : ℕ}
variable {p q : Perm (Fin n)}

/-- A block is allowed one move for a generator. For two or more
moves only its total weight is constrained. -/
def Block (k d : ℕ) (p : Perm (Fin n)) : Prop :=
  (d = 1 ∧ p ∈ gens n k) ∨ (2 ≤ d ∧ wt p ≤ d * (k - 1) + 2)

/-- A partition of the nontrivial cycles into blocks of total budget d.
Empty blocks with unused budget may be discarded when minimizing. -/
inductive Blocks (k : ℕ) : ℕ → Perm (Fin n) → Prop
  | empty : Blocks k 0 1
  | single {d : ℕ} {p : Perm (Fin n)} : Block k d p → Blocks k d p
  | pair {d e : ℕ} {p q : Perm (Fin n)} : p.Disjoint q → Blocks k d p → Blocks k e q → Blocks k (d + e) (p * q)

lemma Block.bound (hp : Block k d p) : 1 ≤ d ∧ wt p ≤ d * (k - 1) + 2 := by
  rcases hp with ⟨rfl, hc, hs⟩ | ⟨hd, hw⟩
  · unfold wt
    rw [Perm.card_cycleType_eq_one.mpr hc, one_mul]
    omega
  · exact ⟨by omega, hw⟩

lemma Block.merge (hp : Block k d p) (hq : Block k e q) (h : ¬p.Disjoint q) :
    Block k (d + e) (p * q) := by
  have := overlap h
  have := hp.bound
  have := hq.bound
  right
  rw [add_mul]
  omega

/-- Merge q with every block whose support meets it. The product x of those
blocks is disjoint from the remaining product y. -/
lemma Blocks.insert (hp : Blocks k d p) (hq : Block k e q) :
    ∃ x y : Perm (Fin n), ∃ a b : ℕ, p = x * y ∧ x.Disjoint y ∧ q.Disjoint y ∧
      Block k a (q * x) ∧ Blocks k b y ∧ a + b = e + d := by
  induction hp generalizing e q with
  | empty =>
    exact ⟨1, 1, e, 0, by simp, Perm.disjoint_one_left _, Perm.disjoint_one_right _,
      by simpa using hq, .empty, rfl⟩
  | @single i p h =>
    by_cases hd : q.Disjoint p
    · exact ⟨1, p, e, i, by simp, Perm.disjoint_one_left _, hd, by simpa using hq, .single h, rfl⟩
    exact ⟨p, 1, e + i, 0, by simp, Perm.disjoint_one_right _, Perm.disjoint_one_right _,
      hq.merge h hd, .empty, by omega⟩
  | @pair i j f g h hf hg ihf ihg =>
    obtain ⟨x, y, a, b, rfl, hxy, hqy, hx, hy, hab⟩ := ihf hq
    obtain ⟨z, t, c, l, rfl, hzt, hxt, hz, ht, hcl⟩ := ihg hx
    have hxx : x.Disjoint (z * t) := h.mono
      (by rw [hxy.support_mul]; exact Finset.subset_union_left) (Finset.Subset.refl _)
    have hyy : y.Disjoint (z * t) := h.mono
      (by rw [hxy.support_mul]; exact Finset.subset_union_right) (Finset.Subset.refl _)
    have hyt : y.Disjoint t := hyy.mono (Finset.Subset.refl _)
      (by rw [hzt.support_mul]; exact Finset.subset_union_right)
    have hyz : y.Disjoint z := hyy.mono (Finset.Subset.refl _)
      (by rw [hzt.support_mul]; exact Finset.subset_union_left)
    have hxt' : x.Disjoint t := hxx.mono (Finset.Subset.refl _)
      (by rw [hzt.support_mul]; exact Finset.subset_union_right)
    have hqt : q.Disjoint t := by
      simpa using hxt.mul_left hxt'.inv_left
    refine ⟨x * z, y * t, c, b + l, ?_, (hxy.mul_left hyz.symm).mul_right
      (hxt'.mul_left hzt), hqy.mul_right hqt, ?_, .pair hyt hy ht, by omega⟩
    · rw [mul_assoc, ← mul_assoc y z, hyz.commute.eq, mul_assoc, mul_assoc]
    · rwa [← mul_assoc]

lemma blocks_of_reach (h : ReachIn (gens n k) d p) : Blocks k d p := by
  induction d generalizing p with
  | zero =>
    have : p = 1 := h
    rw [this]; exact .empty
  | succ d ih =>
    obtain ⟨v, hv, g, hg, rfl⟩ := h
    obtain ⟨x, y, a, b, rfl, hxy, hgy, hx, hy, hab⟩ :=
      (ih hv).insert (show Block k 1 g from Or.inl ⟨rfl, hg⟩)
    have hc : Block k a (x * g) := by
      have he : (x * g).cycleType = (g * x).cycleType := by
        simpa [mul_assoc] using (Perm.cycleType_conj (σ := g * x) (τ := x))
      have hs : (x * g).support.card = (g * x).support.card := by
        rw [← Perm.sum_cycleType, ← Perm.sum_cycleType, he]
      simpa only [Block, gens, Set.mem_ofPred_eq, wt, ← Perm.card_cycleType_eq_one, he, hs] using hx
    rw [show d + 1 = a + b by omega, mul_assoc, hgy.symm.commute.eq, ← mul_assoc]
    exact .pair (hxy.mul_left hgy) (.single hc) hy

end

/-! ## Joining two marked cycles -/

section

variable {n : ℕ} {f g : Perm (Fin n)} {x y : Fin n}

/-- A cycle with a distinguished letter. A singleton represents the identity. -/
def Marked (f : Perm (Fin n)) (x : Fin n) := f = 1 ∨ (f.IsCycle ∧ x ∈ f.support)
def pts (f : Perm (Fin n)) (x : Fin n) := insert x f.support

lemma markmem (f : Perm (Fin n)) (x : Fin n) : x ∈ pts f x := Finset.mem_insert_self ..

lemma Marked.inv (hf : Marked f x) : Marked f⁻¹ x := by
  rcases hf with rfl | ⟨h, hx⟩
  · left; simp
  exact .inr ⟨h.inv, by rwa [Perm.support_inv]⟩

lemma Marked.cost (hf : Marked f x) (hg : g x ≠ x) :
    wt (g * f) + 1 ≤ wt g + (pts f x).card := by
  rcases hf with rfl | ⟨hc, hx⟩
  · simp [pts]
  have h := overlap (f := g) (g := f) (fun hd =>
    (Perm.mem_support.mp hx) ((hd x).resolve_left hg))
  rw [show wt f = (pts f x).card + 1 by
    simp [wt, pts, Finset.insert_eq_of_mem hx, hc.cycleType]] at h
  omega

lemma join_left (hf : Marked f x) (hg : Marked g y) (hd : Disjoint (pts f x) (pts g y)) :
    (swap x y * (f * g)).IsCycle ∧ (swap x y * (f * g)).support = pts f x ∪ pts g y := by
  have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hd (markmem _ _) (h ▸ markmem g y)
  have hx : g x = x := Perm.notMem_support.mp fun h =>
    Finset.disjoint_left.mp hd (markmem _ _) (Finset.mem_insert_of_mem h)
  have hy : f y = y := Perm.notMem_support.mp fun h =>
    Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem h) (markmem _ _)
  have hfg : f.Disjoint g := Perm.disjoint_iff_disjoint_support.mpr
    (hd.mono (Finset.subset_insert ..) (Finset.subset_insert ..))
  let p := swap x y * (f * g)
  have hpx : p x ≠ x := by
    intro h
    have he : f x = y := by
      simpa [p, Perm.mul_apply, hx] using congrArg (swap x y) h
    exact hxy (f.injective (he.trans hy.symm))
  have hpy : p y ≠ y := by
    intro h
    have he : g y = x := by
      simpa [p, hfg.commute.eq, Perm.mul_apply, hy] using congrArg (swap x y) h
    exact hxy (g.injective (hx.trans he.symm))
  have hs : p.support = pts f x ∪ pts g y := by
    ext a
    by_cases ha : a = x
    · subst a; simp [pts, Perm.mem_support, hpx]
    by_cases hb : a = y
    · subst a; simp [pts, Perm.mem_support, hpy]
    have hh : p a = a ↔ (f * g) a = a := by
      change swap x y ((f * g) a) = a ↔ _
      rw [← (swap x y).injective.eq_iff]
      simp [swap_apply_of_ne_of_ne ha hb]
    simp only [pts, Finset.mem_union, Finset.mem_insert, Perm.mem_support, Ne, hh,
      hfg.mul_apply_eq_iff, ha, hb, false_or, not_and_or]
  refine ⟨Perm.card_cycleType_eq_one.mp ?_, hs⟩
  have h1 := hf.cost (g := swap x y) (by simpa using hxy.symm)
  have h2 := hg.cost (g := swap x y * f) (by simpa [hy] using hxy)
  rw [mul_assoc] at h2
  have h3 : wt (swap x y) = 3 := by
    rw [wt, Perm.card_support_swap hxy, Perm.card_cycleType_eq_one.mpr (Perm.isCycle_swap hxy)]
  have h4 : p.support.card = (pts f x).card + (pts g y).card := by
    rw [hs, Finset.card_union_of_disjoint hd]
  have h5 := Perm.card_cycleType_pos.mpr (show p ≠ 1 from fun h => hpx (by rw [h]; rfl))
  change Multiset.card p.cycleType = 1
  change wt p + 1 ≤ _ at h2
  unfold wt at h2
  unfold wt at h1 h3
  omega

lemma join_right (hf : Marked f x) (hg : Marked g y) (hd : Disjoint (pts f x) (pts g y)) :
    (f * g * swap x y).IsCycle ∧ (f * g * swap x y).support = pts f x ∪ pts g y := by
  obtain ⟨hc, hs⟩ := join_left hg.inv hf.inv (by simpa [pts] using hd.symm)
  rw [swap_comm y x] at hc hs
  have h := hc.inv
  rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, swap_inv] at h
  refine ⟨h, ?_⟩
  rw [← Perm.support_inv, mul_inv_rev, mul_inv_rev, swap_inv, hs, Finset.union_comm]
  simp only [pts, Perm.support_inv]

end

/-! ## Splitting a permutation into two cycles -/

section

variable {n t : ℕ} {p q : Perm (Fin n)} {x : Fin n}

/-- Two cycles, allowing singletons, with common mark and prescribed first size. -/
def SplitAt (p : Perm (Fin n)) (t : ℕ) (x : Fin n) : Prop :=
  ∃ a b : Perm (Fin n), p = a * b ∧ Marked a x ∧ Marked b x ∧
    pts a x ⊆ p.support ∧ pts b x ⊆ p.support ∧
    (pts a x).card = t ∧ (pts b x).card + t = wt p

lemma wt_cycle (h : p.IsCycle) : wt p = p.support.card + 1 := by
  simp [wt, h.cycleType]

lemma split_cycle : ∀ t : ℕ, ∀ {p : Perm (Fin n)} {x : Fin n}, p.IsCycle →
    x ∈ p.support → 1 ≤ t → t ≤ p.support.card → SplitAt p t x := by
  intro t
  induction t with
  | zero => intros; omega
  | succ t ih =>
    intro p x hc hx ht hl
    by_cases h : t = 0
    · subst t
      exact ⟨1, p, (one_mul _).symm, .inl rfl, .inr ⟨hc, hx⟩, by simpa [pts] using hx,
        by simp [pts, hx], by simp [pts], by simp [pts, hx, wt_cycle hc]⟩
    by_cases he : t + 1 = p.support.card
    · exact ⟨p, 1, (mul_one _).symm, .inr ⟨hc, hx⟩, .inl rfl, by simp [pts, hx],
        by simpa [pts] using hx, by simp [pts, hx, he], by simp [pts, wt_cycle hc, he, add_comm]⟩
    let y := p⁻¹ x
    have hpy : p y = x := by simp [y]
    have hy : p y ≠ y := by
      intro hh
      have hyx := hh.symm.trans hpy
      exact Perm.mem_support.mp hx (by rwa [hyx] at hpy)
    have hxy : x ≠ y := hpy ▸ hy
    have hh : p (p y) ≠ y := by
      intro h2
      have heq := hc.eq_swap_of_apply_apply_eq_self hy h2
      have hm := congrArg (fun a : Perm (Fin n) => a.support.card) heq
      simp only [Perm.card_support_swap hy.symm] at hm
      omega
    let r := swap y (p y) * p
    have hr : r.IsCycle := hc.swap_mul hy hh
    have hs : r.support = p.support.erase y := by
      unfold r
      rw [Perm.support_swap_mul_eq p y hh, Finset.sdiff_singleton_eq_erase]
    have hlen : r.support.card + 1 = p.support.card := (step_long p y hy hh).1
    obtain ⟨a, b, hp, ha, hb, hsa, hsb, hla, hlb⟩ :=
      ih hr (show x ∈ r.support by rw [hs]; exact Finset.mem_erase.mpr ⟨hxy, hx⟩)
        (by omega) (by omega)
    have hny : y ∉ pts a x := fun hm => (Finset.mem_erase.mp (hs ▸ hsa hm : y ∈ p.support.erase y)).1 rfl
    obtain ⟨hca, hsp⟩ := join_left (show Marked 1 y from .inl rfl) ha (by simpa [pts] using hny)
    simp only [one_mul] at hca hsp
    let u := swap y x * a
    have hu : u.support = insert y (pts a x) := by simpa [pts, u, Finset.insert_comm] using hsp
    have hxu : x ∈ u.support := by rw [hu]; exact Finset.mem_insert_of_mem (markmem a x)
    have huu : pts u x = insert y (pts a x) := (Finset.insert_eq_of_mem hxu).trans hu
    refine ⟨u, b, ?_, .inr ⟨hca, hxu⟩, hb, ?_, ?_, ?_, ?_⟩
    · change p = swap y x * a * b
      rw [mul_assoc, ← hp]
      simp [r, hpy]
    · rw [huu]
      exact Finset.insert_subset (Perm.mem_support.mpr hy) (hsa.trans (support_cut p y |>.trans (Finset.erase_subset ..)))
    · exact hsb.trans ((support_cut p y).trans (Finset.erase_subset ..))
    · rw [huu, Finset.card_insert_of_notMem hny, hla]
    · rw [wt_cycle hc]; rw [wt_cycle hr] at hlb; omega

lemma combine (hp : SplitAt p t x) {u : ℕ} {y : Fin n} (hq : SplitAt q u y)
    (hd : p.Disjoint q) : SplitAt (p * q) (t + u) x := by
  obtain ⟨a, b, hp, ha, hb, sa, sb, la, lb⟩ := hp
  obtain ⟨c, d, hq, hc, hd', sc, sd, lc, ld⟩ := hq
  have hac := hd.disjoint_support.mono sa sc
  have hbd := hd.disjoint_support.mono sb sd
  have hbc : b.Disjoint c := hd.mono ((Finset.subset_insert ..).trans sb)
    ((Finset.subset_insert ..).trans sc)
  obtain ⟨hf, sf⟩ := join_right ha hc hac
  obtain ⟨hg, sg⟩ := join_left hb hd' hbd
  have hx := Finset.mem_union_left (pts c y) (markmem a x)
  have hy := Finset.mem_union_left (pts d y) (markmem b x)
  refine ⟨a * c * swap x y, swap x y * (b * d), ?_, .inr ⟨hf, sf.symm ▸ hx⟩,
    .inr ⟨hg, sg.symm ▸ hy⟩, ?_, ?_, ?_, ?_⟩
  · rw [hp, hq, mul_assoc (a * c), ← mul_assoc (swap x y), show swap x y * swap x y = 1 by simp, one_mul,
      mul_assoc a b, ← mul_assoc b c, hbc.commute.eq, mul_assoc, mul_assoc]
  · rw [pts, sf, Finset.insert_eq_of_mem hx, hd.support_mul]
    exact Finset.union_subset_union sa sc
  · rw [pts, sg, Finset.insert_eq_of_mem hy, hd.support_mul]
    exact Finset.union_subset_union sb sd
  · rw [pts, sf, Finset.insert_eq_of_mem hx, Finset.card_union_of_disjoint hac, la, lc]
  · rw [pts, sg, Finset.insert_eq_of_mem hy, Finset.card_union_of_disjoint hbd, wt_add hd]
    omega

end

/-! ## The exact word metric -/

section

variable {n t k d : ℕ} {p q : Perm (Fin n)}

/-- Extract a prescribed part of the cycle type. -/
lemma extract_cycle {l : ℕ} (hl : l ∈ p.cycleType) :
    ∃ a b : Perm (Fin n), p = a * b ∧ a.Disjoint b ∧ a.IsCycle ∧ a.support.card = l := by
  rw [Perm.cycleType_def] at hl
  obtain ⟨a, ha, he⟩ := Multiset.mem_map.mp hl
  have hm : a ∈ p.cycleFactorsFinset := ha
  have hd := Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hm
  exact ⟨a, p * a⁻¹, by rw [← hd.commute.eq]; simp, hd.symm,
    (Perm.mem_cycleFactorsFinset_iff.mp hm).1, he⟩

lemma count_add (hd : p.Disjoint q) :
    Multiset.card (p * q).cycleType = Multiset.card p.cycleType + Multiset.card q.cycleType := by
  rw [hd.cycleType_mul, Multiset.card_add]

lemma select_cycles : ∀ t : ℕ, ∀ p : Perm (Fin n), t ≤ Multiset.card p.cycleType →
    ∃ a b : Perm (Fin n), p = a * b ∧ a.Disjoint b ∧ Multiset.card a.cycleType = t := by
  intro t
  induction t with
  | zero => intro p _; exact ⟨1, p, by simp, Perm.disjoint_one_left _, by simp⟩
  | succ t ih =>
    intro p ht
    obtain ⟨l, hl⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < Multiset.card p.cycleType by omega)
    obtain ⟨a, b, rfl, hd, hc, -⟩ := extract_cycle hl
    rw [count_add hd, Perm.card_cycleType_eq_one.mpr hc] at ht
    obtain ⟨v, w, rfl, hvw, hv⟩ := ih b (by omega)
    have hav : a.Disjoint v := hd.mono (Finset.Subset.refl _)
      (by rw [hvw.support_mul]; exact Finset.subset_union_left)
    have haw : a.Disjoint w := hd.mono (Finset.Subset.refl _)
      (by rw [hvw.support_mul]; exact Finset.subset_union_right)
    exact ⟨a * v, w, (mul_assoc ..).symm, haw.mul_left hvw, by
      rw [count_add hav, Perm.card_cycleType_eq_one.mpr hc, hv, add_comm]⟩

lemma split_all : ∀ N : ℕ, ∀ (p : Perm (Fin n)) (t : ℕ), Multiset.card p.cycleType ≤ N →
    p ≠ 1 → Multiset.card p.cycleType ≤ t → t ≤ p.support.card → ∃ x, SplitAt p t x := by
  intro N
  induction N with
  | zero =>
    intro p t h hp
    have := Perm.card_cycleType_pos.mpr hp
    omega
  | succ N ih =>
    intro p t h hp ht hm
    have hc := Perm.card_cycleType_pos.mpr hp
    by_cases hs : Multiset.card p.cycleType = 1
    · obtain ⟨x, hx⟩ := exists_moved hp
      exact ⟨x, split_cycle _ (Perm.card_cycleType_eq_one.mp hs)
        (Perm.mem_support.mpr hx) (by omega) hm⟩
    obtain ⟨l, hl⟩ := Multiset.card_pos_iff_exists_mem.mp hc
    obtain ⟨a, b, rfl, hd, ha, -⟩ := extract_cycle hl
    rw [count_add hd, Perm.card_cycleType_eq_one.mpr ha] at h ht hs
    rw [hd.card_support_mul] at hm
    have hb := two_card_le b
    let u := max 1 (t - b.support.card)
    obtain ⟨y, hy⟩ := ih b (t - u) (by omega) (Perm.card_cycleType_pos.mp (by omega))
      (by unfold u; omega) (by unfold u; omega)
    obtain ⟨x, hx⟩ := exists_moved ha.ne_one
    have hu := split_cycle u ha (Perm.mem_support.mpr hx) (by unfold u; omega)
      (by have := ha.two_le_card_support; unfold u; omega)
    have hz := combine hu hy hd
    rw [Nat.add_sub_of_le (show u ≤ t by unfold u; omega)] at hz
    exact ⟨x, hz⟩


lemma Marked.small {x : Fin n} (hp : Marked p x) (h : (pts p x).card ≤ k) :
    AtMost k 1 p := by
  rcases hp with rfl | ⟨hc, hx⟩
  · exact ⟨0, by omega, rfl⟩
  exact atOne ⟨hc, by simpa [pts, hx] using h⟩

lemma Marked.weight {x : Fin n} (hp : Marked p x) : wt p ≤ (pts p x).card + 1 := by
  rcases hp with rfl | ⟨hc, hx⟩
  · simp [wt]
  rw [wt_cycle hc, pts, Finset.insert_eq_of_mem hx]

lemma two_moves (hw : wt p ≤ 2 * k) : AtMost k 2 p := by
  by_cases hp : p = 1
  · exact ⟨0, by omega, hp⟩
  have hu := two_card_le p
  unfold wt at hw
  obtain ⟨x, a, b, rfl, ha, hb, -, -, la, lb⟩ := split_all _ p (min k p.support.card)
    le_rfl hp (by omega) (by omega)
  unfold wt at lb
  exact (ha.small (by omega : (pts a x).card ≤ k)).mul (hb.small (by omega))

/-- Choose up to k disjoint cycles and split their product with one factor
of length k. The other factor and the untouched cycles form the remainder. -/
lemma take_move (hk : 2 ≤ k) (hm : k ≤ p.support.card) :
    ∃ a b : Perm (Fin n), p = a * b ∧ a ∈ gens n k ∧ wt b + (k - 1) ≤ wt p := by
  obtain ⟨v, w, rfl, hd, hv⟩ := select_cycles (min k (Multiset.card p.cycleType)) p (min_le_right ..)
  rw [count_add hd] at hv
  rw [hd.card_support_mul] at hm
  have ht := two_card_le v
  have ht' := two_card_le w
  have hzero : Multiset.card w.cycleType = 0 → w.support.card = 0 :=
    fun h => Perm.card_support_eq_zero.mpr (Perm.card_cycleType_eq_zero.mp h)
  have hzero' : Multiset.card v.cycleType = 0 → v.support.card = 0 :=
    fun h => Perm.card_support_eq_zero.mpr (Perm.card_cycleType_eq_zero.mp h)
  obtain ⟨x, a, b, he, ha, hb, -, hs, la, lb⟩ := split_all _ v k le_rfl
    (Perm.card_cycleType_pos.mp (by omega)) (by omega) (by omega)
  have hbw : b.Disjoint w := hd.mono ((Finset.subset_insert ..).trans hs) (Finset.Subset.refl _)
  refine ⟨a, b * w, by rw [he, mul_assoc], ?_, ?_⟩
  · rcases ha with rfl | ⟨hc, hx⟩
    · simp [pts] at la; omega
    exact ⟨hc, by simp [pts, hx] at la; omega⟩
  · rw [wt_add hd, wt_add hbw]
    have := hb.weight
    omega

lemma many_moves (hk : 2 ≤ k) : ∀ d : ℕ, 2 ≤ d → ∀ p : Perm (Fin n),
    wt p ≤ d * (k - 1) + 2 → AtMost k d p := by
  intro d
  induction d with
  | zero => omega
  | succ d ih =>
    intro hd p hw
    rw [Nat.succ_mul] at hw
    by_cases he : d = 1
    · subst d; rw [one_mul] at hw; exact two_moves (by omega)
    by_cases hm : k ≤ p.support.card
    · obtain ⟨a, b, rfl, ha, hb⟩ := take_move hk hm
      exact ((atOne ha).mul (ih (by omega) b (by omega))).mono (by omega)
    have := two_card_le p
    exact (two_moves (p := p) (k := k) (by unfold wt; omega)).mono hd

lemma Blocks.realize (hk : 2 ≤ k) (h : Blocks k d p) : AtMost k d p := by
  induction h with
  | empty => exact ⟨0, le_rfl, rfl⟩
  | single hb =>
    rcases hb with ⟨rfl, h⟩ | ⟨hd, hw⟩
    · exact atOne h
    · exact many_moves hk _ hd _ hw
  | pair _ _ _ ih jh => exact ih.mul jh

/-- The least total block budget is the word length. The block condition
uses only cycle sizes, and disjoint products partition the target cycles. -/
theorem word_metric (hk : 2 ≤ k) (p : Perm (Fin n)) :
    IsLeast {d | Blocks k d p} (dist (gens n k) p) := by
  have h := many_moves hk (wt p + 2) (by omega) p
    (by have := Nat.mul_le_mul_left (wt p + 2) (show 1 ≤ k - 1 by omega); omega)
  obtain ⟨j, -, hj⟩ := h
  refine ⟨blocks_of_reach (Nat.sInf_mem (s := {d | ReachIn (gens n k) d p}) ⟨j, hj⟩), ?_⟩
  intro d hd
  obtain ⟨i, hi, hr⟩ := Blocks.realize hk (show Blocks k d p from hd)
  exact (Nat.sInf_le (s := {d | ReachIn (gens n k) d p}) hr).trans hi

end

/-! ## Removing two moves at a time -/

section

variable {n r b : ℕ} {p q : Perm (Fin n)}

/-- Remove at least r moved points at weight cost at most r + b. -/
def Peel (p : Perm (Fin n)) (r b : ℕ) : Prop :=
  ∃ a v : Perm (Fin n), p = a * v ∧ wt a ≤ r + b ∧ v.support.card + r ≤ p.support.card

lemma peel_cycle (hc : p.IsCycle) (hd : p.Disjoint q) (hr : 1 ≤ r)
    (hl : r ≤ p.support.card) (hb : 2 ≤ b) : Peel (p * q) r b := by
  by_cases he : r = p.support.card
  · exact ⟨p, q, rfl, by rw [wt_cycle hc]; omega, by rw [hd.card_support_mul]; omega⟩
  obtain ⟨x, hx⟩ := exists_moved hc.ne_one
  obtain ⟨a, v, heq, ha, hv, -, hs, la, lv⟩ :=
    split_cycle (r + 1) hc (Perm.mem_support.mpr hx) (by omega) (by omega)
  have hvq : v.Disjoint q := hd.mono ((Finset.subset_insert ..).trans hs) (Finset.Subset.refl _)
  refine ⟨a, v * q, by rw [heq, mul_assoc], by have := ha.weight; omega, ?_⟩
  rw [hd.card_support_mul, hvq.card_support_mul]
  rw [wt_cycle hc] at lv
  have : v.support.card ≤ (pts v x).card := Finset.card_le_card (Finset.subset_insert ..)
  omega

lemma peel_cons (hc : p.IsCycle) (hd : p.Disjoint q)
    (hl : p.support.card < r) (hb : 1 ≤ b)
    (h : Peel q (r - p.support.card) (b - 1)) : Peel (p * q) r b := by
  obtain ⟨a, v, rfl, hw, hs⟩ := h
  have hpa : wt (p * a) ≤ wt p + wt a := by
    by_cases ha : p.Disjoint a
    · exact (wt_add ha).le
    have := overlap ha
    omega
  exact ⟨p * a, v, mul_assoc .., by rw [wt_cycle hc] at hpa; omega,
    by rw [hd.card_support_mul]; omega⟩

lemma long_exists (h : 2 * Multiset.card p.cycleType < p.support.card) :
    ∃ l ∈ p.cycleType, 3 ≤ l := by
  by_contra hn
  push Not at hn
  have he : p.cycleType = Multiset.replicate (Multiset.card p.cycleType) 2 := by
    rw [Multiset.eq_replicate_card]
    intro a ha
    have := Perm.two_le_of_mem_cycleType ha
    have := hn a ha
    omega
  have hs := Perm.sum_cycleType p
  conv_lhs at hs => rw [he]
  simp [mul_comm] at hs
  omega

/-- Spend one unit of the allowance for each complete cycle and reserve
two for a possible split of the final cycle. Take long cycles first. -/
lemma peel_aux : ∀ b : ℕ, ∀ (p : Perm (Fin n)) (r : ℕ),
    1 ≤ r → r ≤ p.support.card → r ≤ 2 * b →
    (2 * b < r + 2 → r + 4 ≤ 3 * b ∧ r + 2 + 2 * Multiset.card p.cycleType ≤ 2 * b + p.support.card) →
    Peel p r b := by
  intro b
  induction b with
  | zero => intros; omega
  | succ b ih =>
    intro p r hr hm hb hex
    have hp : p ≠ 1 := fun h => by rw [h, Perm.support_one, Finset.card_empty] at hm; omega
    have hpos := Perm.card_cycleType_pos.mpr hp
    have hlarge : ∃ l ∈ p.cycleType, 2 * (b + 1) < r + 2 → 3 ≤ l := by
      by_cases h : 2 * (b + 1) < r + 2
      · obtain ⟨l, hl, h3⟩ := long_exists (p := p) (by have := hex h; omega)
        exact ⟨l, hl, fun _ => h3⟩
      obtain ⟨l, hl⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
      exact ⟨l, hl, fun hh => (h hh).elim⟩
    obtain ⟨l, hl, hbig⟩ := hlarge
    obtain ⟨a, q, rfl, hd, hc, he⟩ := extract_cycle hl
    rw [hd.card_support_mul] at hm hex
    rw [count_add hd, Perm.card_cycleType_eq_one.mpr hc] at hex
    have h2 := hc.two_le_card_support
    have hbb : 2 ≤ b + 1 := by omega
    by_cases h : r ≤ a.support.card
    · exact peel_cycle hc hd hr h hbb
    apply peel_cons hc hd (by omega) (by omega)
    apply ih q _ (by omega) (by omega) (by omega)
    intro hn
    have := hex (by omega)
    omega

lemma peel_twos {h : ℕ} (ht : 2 * Multiset.card p.cycleType = p.support.card)
    (hm : 2 * h ≤ p.support.card) :
    ∃ a v : Perm (Fin n), p = a * v ∧ a.Disjoint v ∧ wt a ≤ 3 * h ∧ v.support.card + 2 * h ≤ p.support.card := by
  obtain ⟨a, v, rfl, hd, ha⟩ := select_cycles h p (by omega)
  rw [count_add hd, hd.card_support_mul] at ht
  have := two_card_le a
  have := two_card_le v
  exact ⟨a, v, rfl, hd, by unfold wt; omega, by rw [hd.card_support_mul]; omega⟩

def stride (k : ℕ) := 2 * k / 3

/-- A pair of generators can remove twice the stride. When there is at
most one letter in excess of two per cycle, take just transpositions. -/
lemma peel_two_moves {k : ℕ} (hk : 4 ≤ k) (hm : 2 * stride k + 2 ≤ p.support.card) :
    ∃ a v : Perm (Fin n), p = a * v ∧ wt a ≤ 2 * k ∧ v.support.card + 2 * stride k ≤ p.support.card := by
  unfold stride at *
  by_cases h : 2 * Multiset.card p.cycleType + 2 ≤ p.support.card
  · obtain ⟨a, v, he, hw, hr⟩ := peel_aux (2 * k - 2 * (2 * k / 3)) p (2 * (2 * k / 3))
      (by omega) (by omega) (by omega) (by intro; constructor <;> omega)
    exact ⟨a, v, he, by omega, hr⟩
  have := two_card_le p
  by_cases he : 2 * Multiset.card p.cycleType = p.support.card
  · obtain ⟨a, v, hp, -, hw, hr⟩ := peel_twos (h := 2 * k / 3) he (by omega)
    exact ⟨a, v, hp, by omega, hr⟩
  obtain ⟨l, hl, h3⟩ := long_exists (p := p) (by omega)
  obtain ⟨a, v, rfl, hd, hc, ha⟩ := extract_cycle hl
  rw [hd.card_support_mul, count_add hd, Perm.card_cycleType_eq_one.mpr hc] at h
  rw [hd.card_support_mul] at hm
  have := two_card_le v
  obtain ⟨b, w, rfl, hbw, hw, hr⟩ := peel_twos (p := v) (h := 2 * k / 3) (by omega) (by omega)
  have hab : a.Disjoint b := hd.mono (Finset.Subset.refl _)
    (by rw [hbw.support_mul]; exact Finset.subset_union_left)
  have haw : a.Disjoint w := hd.mono (Finset.Subset.refl _)
    (by rw [hbw.support_mul]; exact Finset.subset_union_right)
  exact ⟨b, a * w, by rw [← mul_assoc, hab.commute.eq, mul_assoc], by omega, by
    rw [hd.card_support_mul, haw.card_support_mul]; omega⟩

end

/-! ## Sharp lower bounds -/

section

variable {n k d : ℕ} {p : Perm (Fin n)}

lemma stride_mul (k d : ℕ) : d * stride k = 2 * (d * (k / 3)) + if k % 3 = 2 then d else 0 := by
  have he : stride k = 2 * (k / 3) + if k % 3 = 2 then 1 else 0 := by
    unfold stride; split <;> omega
  rw [he, mul_add, mul_left_comm d]
  split <;> simp

lemma budget_mul (hk : 4 ≤ k) (d : ℕ) :
    d * (k - 1) + d = 3 * (d * (k / 3)) + (if k % 3 = 0 then 0 else if k % 3 = 1 then d else 2 * d) := by
  have h : d * (k - 1) + d = d * k := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have he : k = 3 * (k / 3) + k % 3 := by omega
  rw [h]
  conv_lhs => rw [he, mul_add, mul_left_comm d]
  split
  · rename_i h0; rw [h0, mul_zero]
  split
  · rename_i h1; rw [h1, mul_one]
  rw [show k % 3 = 2 by omega, mul_comm d 2]

lemma blocks_twos (hk : 4 ≤ k) (h : Blocks k d p)
    (ht : p.support.card = 2 * Multiset.card p.cycleType) :
    p.support.card + (if k % 3 = 0 then d % 2 else 0) ≤ d * stride k := by
  induction h with
  | empty => simp
  | @single i g hb =>
    rcases hb with ⟨rfl, hc, -⟩ | ⟨hi, hw⟩
    · rw [Perm.card_cycleType_eq_one.mpr hc] at ht
      rw [one_mul]
      unfold stride; split <;> omega
    unfold wt at hw
    have := budget_mul hk i
    rw [stride_mul]
    rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h0|h0|h0 <;> simp [h0] at this ⊢ <;> omega
  | @pair i j f g hd _ _ ih jh =>
    rw [count_add hd, hd.card_support_mul] at ht
    rw [hd.card_support_mul, add_mul]
    have := two_card_le f
    have := two_card_le g
    have := ih (by omega)
    have := jh (by omega)
    split_ifs at * <;> omega

lemma blocks_short (hk : 6 ≤ k) (h : Blocks k d p)
    (ht : p.support.card ≤ 2 * Multiset.card p.cycleType + 1) : wt p ≤ d * k := by
  induction h with
  | empty => simp [wt]
  | @single i g hb =>
    rcases hb with ⟨rfl, hc, -⟩ | ⟨hi, hw⟩
    · rw [one_mul, wt_cycle hc]
      rw [Perm.card_cycleType_eq_one.mpr hc] at ht
      omega
    have he : i * (k - 1) + i = i * k := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  | @pair i j f g hd _ _ ih jh =>
    rw [count_add hd, hd.card_support_mul] at ht
    rw [wt_add hd, add_mul]
    have := two_card_le f
    have := two_card_le g
    exact Nat.add_le_add (ih (by omega)) (jh (by omega))

def capacity (k d : ℕ) := d * stride k + (if k % 3 = 0 then 0 else 1) -
  (if k % 3 = 1 then 0 else d % 2)

lemma matching (t : ℕ) (ht : 2 * t ≤ n) :
    ∃ p : Perm (Fin n), p.support.card = 2 * t ∧ Multiset.card p.cycleType = t := by
  obtain ⟨p, hp⟩ := (Perm.exists_with_cycleType_iff (Fin n) (m := Multiset.replicate t 2)).mpr
    ⟨by simpa [mul_comm] using ht, by
      intro a ha; have := Multiset.eq_of_mem_replicate ha; omega⟩
  exact ⟨p, by rw [← Perm.sum_cycleType, hp]; simp [mul_comm], by simp [hp]⟩

lemma mixed (t : ℕ) (ht : 2 * t + 3 ≤ n) :
    ∃ p : Perm (Fin n), p.support.card = 2 * t + 3 ∧ Multiset.card p.cycleType = t + 1 := by
  obtain ⟨p, hp⟩ := (Perm.exists_with_cycleType_iff (Fin n)
    (m := {3} + Multiset.replicate t 2)).mpr
    ⟨by simpa [mul_comm, add_comm] using ht, by
      intro a ha
      rcases Multiset.mem_add.mp ha with h | h
      · simp at h; omega
      · have := Multiset.eq_of_mem_replicate h; omega⟩
  exact ⟨p, by rw [← Perm.sum_cycleType, hp]; simp [mul_comm, add_comm], by simp [hp, add_comm]⟩

/-- Witnesses beyond capacity. When k is divisible by three and d is even
we need a 3-cycle alongside the transpositions. -/
lemma obstruction (hk : 4 ≤ k) (hn : 4 ≤ n) (hd : 1 ≤ d)
    (h : d = 1 ∨ capacity k d < n) :
    ∃ p : Perm (Fin n), ∀ i, ReachIn (gens n k) i p → d < i := by
  by_cases h1 : d = 1
  · obtain ⟨p, hm, hc⟩ := matching 2 (by omega : 2 * 2 ≤ n)
    refine ⟨p, fun i hi => ?_⟩
    by_contra hh
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · have he : p = 1 := hi
      simp [he] at hm
    obtain ⟨v, hv, g, ⟨hg, -⟩, e⟩ := hi
    have he : v = 1 := hv
    rw [e, he, one_mul, Perm.card_cycleType_eq_one.mpr hg] at hc
    omega
  have hcap := h.resolve_left h1
  unfold capacity at hcap
  rw [stride_mul] at hcap
  have ha := Nat.mul_le_mul_left d (show 1 ≤ k / 3 by omega)
  rw [mul_one] at ha
  by_cases hex : k % 3 = 0 ∧ d % 2 = 0
  · obtain ⟨hk0, hd0⟩ := hex
    simp [hk0, hd0] at hcap
    obtain ⟨p, hm, hc⟩ := mixed (d * (k / 3) - 1) (by omega : 2 * (d * (k / 3) - 1) + 3 ≤ n)
    refine ⟨p, fun i hi => ?_⟩
    have hb := blocks_short (by omega : 6 ≤ k) (blocks_of_reach hi) (by omega)
    unfold wt at hb
    by_contra hh
    have hu := Nat.mul_le_mul_right k (show i ≤ d by omega)
    have he : d * k = 3 * (d * (k / 3)) := by
      conv_lhs => rw [show k = 3 * (k / 3) by omega, mul_left_comm]
    omega
  let t := (d * stride k + (if k % 3 = 0 then 0 else 1)) / 2 +
    (if k % 3 = 0 ∨ (k % 3 = 2 ∧ d % 2 = 1) then 0 else 1)
  have ht : 2 * t ≤ n := by
    unfold t
    rw [stride_mul]
    split_ifs at * <;> omega
  obtain ⟨p, hm, hc⟩ := matching _ ht
  refine ⟨p, fun i hi => ?_⟩
  have hb := blocks_twos hk (blocks_of_reach hi) (by omega)
  rw [hm] at hb
  by_contra hh
  have hu := Nat.mul_le_mul_right (stride k) (show i ≤ d by omega)
  have he : i < d → i * stride k + stride k ≤ d * stride k := fun hlt =>
    by simpa [Nat.succ_mul] using Nat.mul_le_mul_right (stride k) (Nat.succ_le_of_lt hlt)
  have hs : 2 ≤ stride k := by unfold stride; omega
  unfold t at hb
  rw [stride_mul k d] at hu he hb
  split_ifs at * <;> omega

end

/-! ## Diameter and the four formulas of Section 3 -/

section

variable {n k d : ℕ}

lemma cap_step (hk : 4 ≤ k) (hd : 2 ≤ d) :
    capacity k (d + 2) = capacity k d + 2 * stride k := by
  have hs : 2 ≤ stride k := by unfold stride; omega
  have hp := Nat.mul_le_mul_left d hs
  unfold capacity
  rw [add_mul]
  split_ifs <;> omega

lemma cap_small (hk : 4 ≤ k) (hd : d = 2 ∨ d = 3) (p : Perm (Fin n))
    (hm : p.support.card ≤ capacity k d) : AtMost k d p := by
  apply many_moves (by omega) d (by omega)
  have := two_card_le p
  unfold wt
  unfold capacity stride at hm
  rcases hd with rfl | rfl <;> split_ifs at hm <;> omega

lemma upper (hk : 4 ≤ k) : ∀ d : ℕ, 2 ≤ d → ∀ p : Perm (Fin n),
    p.support.card ≤ capacity k d → AtMost k d p := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd p hm
    by_cases h : d ≤ 3
    · exact cap_small hk (by omega) p hm
    by_cases ht : 2 * stride k + 2 ≤ p.support.card
    · obtain ⟨a, v, rfl, hw, hs⟩ := peel_two_moves hk ht
      have he := cap_step hk (d := d - 2) (by omega)
      rw [Nat.sub_add_cancel hd] at he
      have hv := ih (d - 2) (by omega) (by omega) v (by omega)
      exact ((two_moves hw).mul hv).mono (by omega)
    have h3 : p.support.card ≤ capacity k 3 := by
      unfold capacity
      have hs : 2 ≤ stride k := by unfold stride; omega
      split_ifs <;> omega
    exact (cap_small hk (Or.inr rfl) p h3).mono (by omega)

theorem diameter_of_bounds (hk : 4 ≤ k) (hn : 4 ≤ n) (hd : 2 ≤ d)
    (hu : n ≤ capacity k d) (hl : d = 2 ∨ capacity k (d - 1) < n) :
    IsDiameter (gens n k) d := by
  apply isDiameter_of
  · intro p
    apply upper hk d hd
    have hs := Finset.card_le_univ p.support
    rw [Fintype.card_fin] at hs
    omega
  obtain ⟨p, hp⟩ := obstruction hk hn (d := d - 1) (by omega) (by omega)
  exact ⟨p, fun j hj => by have := hp j hj; omega⟩

/-- Least number of moves whose capacity is at least n, with a minimum of two. -/
noncomputable def formula (n k : ℕ) := sInf {d : ℕ | 2 ≤ d ∧ n ≤ capacity k d}

/-- The full symmetric group, with every cycle of length 2 through k as a move. -/
theorem bounded_cycle_diameter (hk : 4 ≤ k) (hn : 4 ≤ n) :
    IsDiameter (gens n k) (formula n k) := by
  have hs : 2 ≤ stride k := by unfold stride; omega
  have hu : n ≤ capacity k n := by
    have := Nat.mul_le_mul_left n hs
    unfold capacity; split_ifs <;> omega
  have hf : 2 ≤ formula n k ∧ n ≤ capacity k (formula n k) :=
    Nat.sInf_mem (s := {d : ℕ | 2 ≤ d ∧ n ≤ capacity k d}) ⟨n, by omega, hu⟩
  apply diameter_of_bounds hk hn hf.1 hf.2
  by_contra h
  have hh : formula n k ≤ formula n k - 1 :=
    Nat.sInf_le (s := {d : ℕ | 2 ≤ d ∧ n ≤ capacity k d}) ⟨by omega, by omega⟩
  omega

/-- Section 3, cycles of length at most five. -/
theorem diameter_five (hn : 5 ≤ n) :
    IsDiameter (gens n 5) ((n + 1) / 3 + if n % 6 = 4 then 1 else 0) := by
  apply diameter_of_bounds (by decide) (by omega) (by omega)
  all_goals simp [capacity, stride]; split_ifs <;> omega

/-- Section 3, cycles of length at most six. -/
theorem diameter_six (hn : 6 ≤ n) :
    IsDiameter (gens n 6) ((n + 3) / 4 + if n % 8 = 4 then 1 else 0) := by
  apply diameter_of_bounds (by decide) (by omega) (by omega)
  all_goals simp [capacity, stride]; split_ifs <;> omega

/-- Section 3, cycles of length at most seven. -/
theorem diameter_seven (hn : 7 ≤ n) :
    IsDiameter (gens n 7) ((n + 2) / 4) := by
  apply diameter_of_bounds (by decide) (by omega) (by omega)
  all_goals simp [capacity, stride]; omega

/-- Section 3, cycles of length at most eight. -/
theorem diameter_eight (hn : 8 ≤ n) :
    IsDiameter (gens n 8) ((n + 3) / 5 + if n % 10 = 6 then 1 else 0) := by
  apply diameter_of_bounds (by decide) (by omega) (by omega)
  all_goals simp [capacity, stride]; split_ifs <;> omega

end

/-! ## Closed form for arbitrary k -/

section

variable {n k : ℕ}

/-- Subtract one letter from the numerator unless k is divisible by three. -/
def offset (k : ℕ) := if k % 3 = 0 then 0 else 1

/-- Round up (n - offset) / stride. An exact odd multiple can require
one further move. The minimum of two covers k larger than n as well. -/
def closed (n k : ℕ) :=
  let h := stride k
  let m := n - offset k
  let q := (m + h - 1) / h
  max 2 (q + if k % 3 ≠ 1 ∧ q % 2 = 1 ∧ q * h = m then 1 else 0)

lemma cap_iff (hn : 4 ≤ n) (k d : ℕ) :
    n ≤ capacity k d ↔ n - offset k + (if k % 3 = 1 then 0 else d % 2) ≤ d * stride k := by
  unfold capacity offset
  split_ifs <;> omega

theorem closed_diameter (hk : 4 ≤ k) (hn : 4 ≤ n) :
    IsDiameter (gens n k) (closed n k) := by
  let h := stride k
  let m := n - offset k
  let q := (m + h - 1) / h
  have hs : 2 ≤ h := by unfold h stride; omega
  have hm : 0 < m := by unfold m offset; split <;> omega
  have hdiv : q * h ≤ m + h - 1 := Nat.div_mul_le_self _ _
  have hnext : m + h - 1 < (q + 1) * h := by
    rw [← Nat.div_lt_iff_lt_mul (by omega : 0 < h)]
    exact Nat.lt_succ_self q
  rw [Nat.succ_mul] at hnext
  let r := if k % 3 ≠ 1 ∧ q % 2 = 1 ∧ q * h = m then 1 else 0
  change IsDiameter _ (max 2 (q + r))
  apply diameter_of_bounds hk hn (by omega)
  · rw [cap_iff hn]
    change m + (if k % 3 = 1 then 0 else (max 2 (q + r)) % 2) ≤ max 2 (q + r) * h
    by_cases he : max 2 (q + r) = q
    · rw [he]
      unfold r at he
      split_ifs at * <;> omega
    have hl : q + 1 ≤ max 2 (q + r) := by omega
    have := Nat.mul_le_mul_right h hl
    rw [Nat.succ_mul] at this
    split <;> omega
  · by_cases he : q + r ≤ 2
    · left; omega
    right
    rw [max_eq_right (by omega : 2 ≤ q + r), ← not_le, cap_iff hn]
    change ¬ m + (if k % 3 = 1 then 0 else (q + r - 1) % 2) ≤ (q + r - 1) * h
    by_cases heq : r = 0
    · rw [heq, add_zero, Nat.sub_mul, one_mul]
      omega
    have hc : k % 3 ≠ 1 ∧ q % 2 = 1 ∧ q * h = m := by
      by_contra hbad; exact heq (if_neg hbad)
    have hr : r = 1 := if_pos hc
    rw [hr, Nat.add_sub_cancel, if_neg hc.1, hc.2.1, hc.2.2]
    omega

end

#print axioms word_metric
#print axioms bounded_cycle_diameter
#print axioms closed_diameter
#print axioms diameter_five
#print axioms diameter_six
#print axioms diameter_seven
#print axioms diameter_eight

end BoundedCycles
