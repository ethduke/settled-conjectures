import Mathlib

/-!
# The diameter for permutations moving exactly k points

Smolensky, arXiv:2610.08385v1, Section 3, first family of explicit diameters.
The parity cases in the displayed conjecture are reversed relative to Table 2.
For n ≥ k ≥ 4, write r = k - 1. The diameter is ceil(n / r), plus one
when k is odd and n is an odd multiple of r.

* `two_exact` covers every permutation moving at most 2r points in two moves.
* `support_boundary` characterizes reachability in at most d moves for every
  permutation moving at most dr points, d ≥ 2.
* `exception_distance` gives the exact distance in the exceptional case.
* `supp_diameter` proves the corrected formula.

The definitions of distance and diameter and the rank argument are adapted
from ExplicitDiameters.lean. The lemmas on splitting cycles are shared with
the bounded-cycle argument. They are included here for standalone checking.
-/

namespace SmolenskyExactSupport
open Equiv

/-! ## Rank, word distance and diameter -/

section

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

end

/-! ## Weight of overlapping cycles -/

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

end

/-! ## Joining marked cycles -/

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

/-! ## Splitting cycles at a common point -/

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

/-! ## Selecting and splitting disjoint cycles -/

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

end

/-! ## Moves of exact support size -/

section

variable {n k d e : ℕ} {p q : Perm (Fin n)}

def suppGens (n k : ℕ) : Set (Perm (Fin n)) := {g | g.support.card = k}

def Cost (k d : ℕ) (p : Perm (Fin n)) : Prop := ∃ j, j ≤ d ∧ ReachIn (suppGens n k) j p

lemma Cost.mono (h : Cost k d p) (he : d ≤ e) : Cost k e p := by
  obtain ⟨j, hj, hp⟩ := h
  exact ⟨j, hj.trans he, hp⟩

lemma Cost.mul (hp : Cost k d p) (hq : Cost k e q) : Cost k (d + e) (p * q) := by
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

lemma cost_one (hp : p ∈ suppGens n k) : Cost k 1 p :=
  ⟨1, le_rfl, 1, rfl, p, hp, (one_mul p).symm⟩

lemma Marked.real {x : Fin n} (hp : Marked p x) (h : 2 ≤ (pts p x).card) :
    p.IsCycle ∧ p.support = pts p x := by
  rcases hp with rfl | ⟨hc, hx⟩
  · simp [pts] at h
  exact ⟨hc, by simp [pts, hx]⟩

lemma nonempty_support (h : 0 < p.support.card) : p ≠ 1 :=
  fun e => by simp [e] at h

lemma dleft {a b : Perm (Fin n)} (h : p.Disjoint (a * b)) (hd : a.Disjoint b) :
    p.Disjoint a := h.mono (Finset.Subset.refl _) (by rw [hd.support_mul]; exact Finset.subset_union_left)

lemma dright {a b : Perm (Fin n)} (h : p.Disjoint (a * b)) (hd : a.Disjoint b) :
    p.Disjoint b := h.mono (Finset.Subset.refl _) (by rw [hd.support_mul]; exact Finset.subset_union_right)

lemma take_type {s t : Multiset ℕ} (h : p.cycleType = s + t) :
    ∃ a b : Perm (Fin n), p = a * b ∧ a.Disjoint b ∧ a.cycleType = s ∧ b.cycleType = t := by
  induction s using Multiset.induction_on generalizing p with
  | empty => exact ⟨1, p, by simp, Perm.disjoint_one_left _, by simp, by simpa using h⟩
  | @cons l s ih =>
    rw [Multiset.cons_add] at h
    obtain ⟨a, b, rfl, hd, hc, he⟩ := extract_cycle (p := p) (l := l) (by rw [h]; simp)
    rw [hd.cycleType_mul, hc.cycleType, he, Multiset.singleton_add, Multiset.cons_inj_right] at h
    obtain ⟨u, v, rfl, hu, h1, h2⟩ := ih h
    exact ⟨a * u, v, (mul_assoc ..).symm, (dright hd hu).mul_left hu, by
      rw [(dleft hd hu).cycleType_mul, hc.cycleType, h1, he, Multiset.singleton_add], h2⟩

end

/-! ## Balancing whole cycles and split cycles -/

section

variable {n k s : ℕ} {p : Perm (Fin n)}

/-- Split s cycles between the two factors. Whole cycles outside that group
are assigned to the larger remaining budget, shortest first. -/
lemma balanced : ∀ N, ∀ (p : Perm (Fin n)) (a b : ℕ), Multiset.card p.cycleType ≤ N →
    2 ≤ s → s ≤ Multiset.card p.cycleType → s ≤ a → s ≤ b →
    a + b = p.support.card + s →
    ∃ f g : Perm (Fin n), p = f * g ∧ f.support.card = a ∧ g.support.card = b ∧
      f.support ⊆ p.support ∧ g.support ⊆ p.support := by
  intro N
  induction N with
  | zero => intros; omega
  | succ N ih =>
    intro p a b hN hs hc ha hb hab
    by_cases he : Multiset.card p.cycleType = s
    · obtain ⟨x, f, g, hp, hf, hg, sf, sg, lf, lg⟩ := split_all _ p a le_rfl
        (Perm.card_cycleType_pos.mp (by omega)) (by omega) (by omega)
      unfold wt at lg
      have ef := (hf.real (by omega)).2
      have eg := (hg.real (by omega)).2
      exact ⟨f, g, hp, by rw [ef, lf], by rw [eg]; omega,
        (Finset.subset_insert ..).trans sf, (Finset.subset_insert ..).trans sg⟩
    obtain ⟨l, hl, hmin⟩ := Multiset.exists_min_image id
      (show p.cycleType ≠ 0 from fun e => by simp [e] at hc; omega)
    have h2 := Perm.two_le_of_mem_cycleType hl
    have hu : (s + 1) * l ≤ p.support.card := by
      rw [← Perm.sum_cycleType]
      apply (Nat.mul_le_mul_right l (show s + 1 ≤ Multiset.card p.cycleType by omega)).trans
      simpa using (Multiset.card_nsmul_le_sum (s := p.cycleType) (a := l) (fun i hi => hmin i hi))
    rw [Nat.succ_mul] at hu
    have hsl : s + l ≤ s * l := by
      have := Nat.mul_le_mul_right l hs
      have := Nat.mul_le_mul_left s h2
      omega
    obtain ⟨u, v, rfl, hd, hu', hl'⟩ := extract_cycle hl
    rw [count_add hd, Perm.card_cycleType_eq_one.mpr hu'] at hN hc he
    rw [hd.card_support_mul] at hab hu
    by_cases h : s + l ≤ a
    · obtain ⟨f, g, rfl, hf, hg, sf, sg⟩ := ih v (a - l) b (by omega) hs (by omega) (by omega) hb (by omega)
      have hd' := hd.mono (Finset.Subset.refl _) sf
      refine ⟨u * f, g, (mul_assoc ..).symm, by rw [hd'.card_support_mul]; omega, hg, ?_, ?_⟩
      · rw [hd'.support_mul, hd.support_mul]
        exact Finset.union_subset_union (Finset.Subset.refl _) sf
      · rw [hd.support_mul]; exact sg.trans Finset.subset_union_right
    · obtain ⟨f, g, rfl, hf, hg, sf, sg⟩ := ih v a (b - l) (by omega) hs (by omega) ha (by omega) (by omega)
      have hd' := hd.mono (Finset.Subset.refl _) sg
      refine ⟨f, u * g, by rw [← mul_assoc, (hd.mono (Finset.Subset.refl _) sf).commute.eq, mul_assoc],
        hf, by rw [hd'.card_support_mul]; omega, ?_, ?_⟩
      · rw [hd.support_mul]; exact sf.trans Finset.subset_union_right
      · rw [hd'.support_mul, hd.support_mul]
        exact Finset.union_subset_union (Finset.Subset.refl _) sg

end

/-! ## Extending factors by swaps -/

section

variable {n k : ℕ} {a b : Perm (Fin n)} {x y : Fin n}

lemma swap_left_supp (_h : x ≠ y) (h1 : b x ≠ y) (h2 : b y ≠ x) :
    (swap x y * b).support = insert x (insert y b.support) := by
  ext z
  rw [Perm.mem_support, Perm.mul_apply]
  have he : swap x y (b z) = z ↔ b z = swap x y z := by
    rw [← (swap x y).injective.eq_iff]; simp
  by_cases hx : z = x
  · subst z; simp [Ne, he, h1]
  by_cases hy : z = y
  · subst z; simp [Ne, he, h2]
  simp [Ne, he, swap_apply_of_ne_of_ne hx hy, hx, hy, Perm.mem_support]

lemma swap_right_supp (h : x ≠ y) (h1 : a x ≠ y) (h2 : a y ≠ x) :
    (a * swap x y).support = insert x (insert y a.support) := by
  rw [← Perm.support_inv, mul_inv_rev, swap_inv, swap_left_supp h, Perm.support_inv]
  · intro he; exact h2 (by rw [← he]; simp)
  · intro he; exact h1 (by rw [← he]; simp)

lemma avoid (hk : 4 ≤ a.support.card) (x : Fin n) :
    ∃ y ∈ a.support, x ≠ y ∧ a x ≠ y ∧ a y ≠ x := by
  by_contra hn
  have h : a.support ⊆ {x, a x, a⁻¹ x} := by
    intro y hy
    by_cases h1 : x = y
    · simp [h1]
    by_cases h2 : a x = y
    · simp [h2]
    have h3 : a y = x := by_contra fun h3 => hn ⟨y, hy, h1, h2, h3⟩
    simp [← h3]
  have := Finset.card_le_card h
  have := Finset.card_insert_le x ({a x, a⁻¹ x} : Finset (Fin n))
  have := Finset.card_insert_le (a x) ({a⁻¹ x} : Finset (Fin n))
  simp only [Finset.card_singleton] at *
  omega

lemma grow (hx : x ∈ a.support) (hy : y ∈ a.support) (hn : x ∉ b.support)
    (h : x ≠ y) (h1 : a x ≠ y) (h2 : a y ≠ x) :
    ∃ f g : Perm (Fin n), a * b = f * g ∧ f.support = a.support ∧
      g.support = insert x (insert y b.support) := by
  have hx' := Perm.notMem_support.mp hn
  exact ⟨a * swap x y, swap x y * b, by simp [mul_assoc],
    by rw [swap_right_supp h h1 h2, Finset.insert_eq_of_mem hy, Finset.insert_eq_of_mem hx],
    swap_left_supp h (by rwa [hx']) (fun e => h (b.injective (hx'.trans e.symm)))⟩

lemma small_pad : ∀ N, ∀ (a b : Perm (Fin n)), 4 ≤ a.support.card →
    b.support ⊆ a.support → a.support.card ≤ b.support.card + N →
    Cost a.support.card 2 (a * b) := by
  intro N
  induction N with
  | zero =>
    intro a b _ hs he
    have := Finset.card_le_card hs
    exact (cost_one (k := a.support.card) (p := a) rfl).mul
      (cost_one (show b.support.card = a.support.card by omega))
  | succ N ih =>
    intro a b hk hs he
    by_cases h : a.support ⊆ b.support
    · exact ih a b hk hs (by have := Finset.card_le_card h; omega)
    obtain ⟨x, hx, hn⟩ := Finset.not_subset.mp h
    obtain ⟨y, hy, h0, h1, h2⟩ := avoid hk x
    obtain ⟨f, g, hp, hf, hg⟩ := grow hx hy hn h0 h1 h2
    rw [hp, ← hf]
    apply ih
    · rwa [hf]
    · rw [hf, hg]; exact Finset.insert_subset hx (Finset.insert_subset hy hs)
    · have hl : insert x b.support ⊆ g.support := by
        rw [hg]; exact Finset.insert_subset (by simp) ((Finset.subset_insert ..).trans (Finset.subset_insert ..))
      have := Finset.card_le_card hl
      rw [Finset.card_insert_of_notMem hn] at this
      rw [hf]; omega

lemma small_two (hk : 4 ≤ k) (hn : k ≤ n) (hp : a.support.card ≤ k) : Cost k 2 a := by
  obtain ⟨s, hs, -, he⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) hp (by simpa using hn)
  let f := s.toList.formPerm
  have hf : f.support = s := by
    unfold f
    rw [List.support_formPerm_of_nodup _ (Finset.nodup_toList _), Finset.toList_toFinset]
    intro x h
    have := congrArg List.length h
    simp only [Finset.length_toList, List.length_singleton] at this
    omega
  have hsub : (f⁻¹ * a).support ⊆ f.support := by
    apply (Perm.support_mul_le ..).trans
    rw [Perm.support_inv, hf]; exact Finset.union_subset (Finset.Subset.refl _) hs
  have h := small_pad k f (f⁻¹ * a) (by rw [hf, he]; omega) hsub (by rw [hf, he]; omega)
  rwa [mul_inv_cancel_left, hf, he] at h

end

/-! ## Extending a factor across the common support -/

section

variable {n k : ℕ} {a b : Perm (Fin n)} {x y z : Fin n}

lemma cross_bound {X Y : Finset (Fin n)} (hY : Y.Nonempty)
    (h : ∀ x ∈ X, ∀ y ∈ Y, a x = y ∨ a y = x) :
    X.card ≤ 2 ∧ (2 ≤ X.card → ∀ y ∈ Y, a y ∈ X ∧ a (a y) ≠ y) := by
  have hs (y) (hy : y ∈ Y) : X ⊆ {a y, a⁻¹ y} := by
    intro x hx
    rcases h x hx y hy with h'|h'
    · rw [← h']; simp
    simp [h']
  have hb (y) : ({a y, a⁻¹ y} : Finset (Fin n)).card ≤ 2 := by
    simpa using Finset.card_insert_le (a y) ({a⁻¹ y} : Finset (Fin n))
  obtain ⟨u, hu⟩ := hY
  refine ⟨(Finset.card_le_card (hs u hu)).trans (hb u), ?_⟩
  intro hc y hy
  have e := Finset.eq_of_subset_of_card_le (hs y hy) ((hb y).trans hc)
  refine ⟨by rw [e]; simp, ?_⟩
  intro he
  have he' : a⁻¹ y = a y := by apply a.injective; simp [he]
  simp [e, he'] at hc

lemma grow_three (hy : y ∈ a.support) (hz : z ∈ a.support) (hyz : y ≠ z)
    (hby : y ∈ b.support) (hbz : z ∈ b.support)
    (hn : a y ∉ b.support) (haa : a (a y) ≠ y) (hb : b z ≠ y) :
    ∃ f g : Perm (Fin n), a * b = f * g ∧ f.support = a.support ∧
      g.support = insert (a y) b.support := by
  let x := a y
  have hxy : x ≠ y := Perm.mem_support.mp hy
  have hxz : x ≠ z := fun e => hn (show x ∈ b.support by rw [e]; exact hbz)
  have hbx : b x = x := Perm.notMem_support.mp hn
  let u := a * swap x y
  let v := swap x y * b
  have hu : u.support = a.support.erase x := by
    ext i
    by_cases hi : i = x
    · subst i; simp [u, Perm.mem_support, x]
    by_cases hj : i = y
    · subst i; simp [u, Perm.mem_support, x, haa, Ne.symm hxy] at *; simp_all
    simp [u, Perm.mem_support, swap_apply_of_ne_of_ne hi hj, hi]
  have hv : v.support = insert x b.support := by
    unfold v
    rw [swap_left_supp hxy (by rwa [hbx])
      (fun e => hxy (b.injective (hbx.trans e.symm))), Finset.insert_eq_of_mem hby]
  have hux : u x = x := by simp [u, x]
  have hvx : v x = y := by simp [v, hbx]
  have hvz : v z ≠ x := by
    intro h
    exact hb (by simpa [v] using congrArg (swap x y) h)
  refine ⟨u * swap x z, swap x z * v, by simp [u, v, mul_assoc], ?_, ?_⟩
  · rw [swap_right_supp hxz (by rwa [hux]) (fun e => hxz (u.injective (hux.trans e.symm))), hu,
      Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨hxz.symm, hz⟩),
      Finset.insert_erase (Perm.apply_mem_support.mpr hy)]
  · rw [swap_left_supp hxz (by rwa [hvx]) hvz, hv, Finset.insert_eq_of_mem
      (Finset.mem_insert_of_mem hbz), Finset.insert_idem]

lemma grow_step (hk : 4 ≤ a.support.card) (hl : b.support.card < a.support.card)
    (hi : (a.support ∩ b.support).Nonempty) (ho : ¬ b.support ⊆ a.support) :
    ∃ f g : Perm (Fin n), a * b = f * g ∧ f.support = a.support ∧
      g.support.card = b.support.card + 1 ∧ (f.support ∩ g.support).Nonempty ∧
      ¬ g.support ⊆ f.support := by
  let X := a.support \ b.support
  let Y := a.support ∩ b.support
  have hsum : X.card + Y.card = a.support.card := Finset.card_sdiff_add_card_inter ..
  have hyb : Y.card < b.support.card := Finset.card_lt_card
    ⟨Finset.inter_subset_right, fun e => ho (e.trans Finset.inter_subset_left)⟩
  have hx : X.Nonempty := Finset.card_pos.mp (by omega)
  suffices ∃ x ∈ X, ∃ f g : Perm (Fin n), a * b = f * g ∧ f.support = a.support ∧
      g.support = insert x b.support by
    obtain ⟨x, hx, f, g, hp, hf, hg⟩ := this
    obtain ⟨hxa, hxb⟩ := Finset.mem_sdiff.mp hx
    refine ⟨f, g, hp, hf, by rw [hg, Finset.card_insert_of_notMem hxb], ?_, ?_⟩
    · rw [hf, hg]; exact ⟨x, Finset.mem_inter.mpr ⟨hxa, by simp⟩⟩
    · rw [hf, hg]; exact fun h => ho ((Finset.subset_insert ..).trans h)
  by_cases h : ∀ x ∈ X, ∀ y ∈ Y, a x = y ∨ a y = x
  · obtain ⟨h1, h2⟩ := cross_bound hi h
    have h3 := (cross_bound hx (a := a) (Y := X) (X := Y) (fun y hy x hx => (h x hx y hy).symm)).1
    obtain ⟨t, ht, ht'⟩ := Finset.not_subset.mp ho
    have hsub : b.support ⊆ insert t Y := by
      refine (Finset.eq_of_subset_of_card_le (s := insert t Y) (t := b.support)
        (Finset.insert_subset ht Finset.inter_subset_right) ?_).symm.subset
      rw [Finset.card_insert_of_notMem (show t ∉ Y from fun e => ht' (Finset.mem_inter.mp e).1)]
      omega
    have hby := Finset.mem_insert.mp (hsub (Perm.apply_mem_support.mpr ht))
    have hy := hby.resolve_left (Perm.mem_support.mp ht)
    obtain ⟨z, hz, hzy⟩ : ∃ z ∈ Y, z ≠ b t := by
      by_contra hn
      have hs : Y ⊆ {b t} := fun i he => Finset.mem_singleton.mpr (by_contra fun e => hn ⟨i, he, e⟩)
      have := Finset.card_le_card hs
      rw [Finset.card_singleton] at this; omega
    obtain ⟨hxy, haa⟩ := h2 (by omega) _ hy
    refine ⟨_, hxy, grow_three (Finset.mem_inter.mp hy).1 (Finset.mem_inter.mp hz).1 hzy.symm
      (Finset.mem_inter.mp hy).2 (Finset.mem_inter.mp hz).2 (Finset.mem_sdiff.mp hxy).2 haa
      (fun e => ht' (b.injective e ▸ (Finset.mem_inter.mp hz).1))⟩
  push Not at h
  obtain ⟨x, hx, y, hy, h1, h2⟩ := h
  obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hc, hd⟩ := Finset.mem_inter.mp hy
  obtain ⟨f, g, hp, hf, hg⟩ := grow ha hc hb (fun e => hb (e.symm ▸ hd)) h1 h2
  rw [Finset.insert_eq_of_mem hd] at hg
  exact ⟨x, hx, f, g, hp, hf, hg⟩

end

/-! ## The two-move bound -/

section

variable {n k : ℕ} {p : Perm (Fin n)}

lemma finish_pad : ∀ N, ∀ (a b : Perm (Fin n)), a.support.card = k → 4 ≤ k →
    b.support.card ≤ k → k ≤ b.support.card + N →
    (a.support ∩ b.support).Nonempty → ¬ b.support ⊆ a.support → Cost k 2 (a * b) := by
  intro N
  induction N with
  | zero =>
    intro a b ha _ hb hl _ _
    exact (cost_one (p := a) (k := k) ha).mul (cost_one (p := b) (show b.support.card = k by omega))
  | succ N ih =>
    intro a b ha hk hb hl hi ho
    by_cases h : b.support.card = k
    · exact (cost_one (p := a) (k := k) ha).mul (cost_one (p := b) h)
    obtain ⟨f, g, hp, hf, hg, hfg, hng⟩ := grow_step (a := a) (b := b) (by omega) (by omega) hi ho
    rw [hp]
    exact ih f g (by rwa [hf]) hk (by omega) (by omega) hfg hng

theorem two_exact (hk : 4 ≤ k) (hn : k ≤ n) (hm : p.support.card ≤ 2 * (k - 1)) :
    Cost k 2 p := by
  by_cases h : p.support.card ≤ k
  · exact small_two hk hn h
  by_cases hc : 2 * k - p.support.card ≤ Multiset.card p.cycleType
  · obtain ⟨a, b, rfl, ha, hb, -, -⟩ := balanced (s := 2 * k - p.support.card) _ p k k le_rfl
      (by omega) hc (by omega) (by omega) (by omega)
    exact (cost_one (p := a) (k := k) ha).mul (cost_one (p := b) hb)
  have hp := nonempty_support (p := p) (by omega)
  have ht := Perm.card_cycleType_pos.mpr hp
  obtain ⟨x, a, b, he, ha, hb, sa, sb, la, lb⟩ := split_all _ p k le_rfl hp (by omega) (by omega)
  unfold wt at lb
  have ea := (ha.real (by omega)).2
  have eb := (hb.real (by omega)).2
  rw [he]
  refine finish_pad k a b (by rw [ea, la]) hk
    (by rw [eb]; omega) (by omega) ?_ ?_
  · rw [ea, eb]; exact ⟨x, Finset.mem_inter.mpr ⟨markmem .., markmem ..⟩⟩
  intro hs
  have hu : p.support ⊆ a.support := by
    rw [he]
    exact (Perm.support_mul_le ..).trans (Finset.union_subset (Finset.Subset.refl _) hs)
  have := Finset.card_le_card hu
  rw [ea, la] at this; omega

end

/-! ## Removing one exact move -/

section

variable {k l n r : ℕ} {p : Perm (Fin n)}

def Cuttable (r : ℕ) (m : Multiset ℕ) : Prop :=
  ∃ s t : Multiset ℕ, ∃ l : ℕ, m = s + (l ::ₘ t) ∧ s.sum < r ∧ r < s.sum + l

lemma boundary (m : Multiset ℕ) (h : r ≤ m.sum) (hn : ¬ Cuttable r m) :
    ∃ s t : Multiset ℕ, m = s + t ∧ s.sum = r := by
  induction m using Multiset.induction_on generalizing r with
  | empty => exact ⟨0, 0, by simp, by simp at h; simp [h]⟩
  | @cons l m ih =>
    by_cases hz : r = 0
    · exact ⟨0, _, (zero_add _).symm, by simp [hz]⟩
    have hl : l ≤ r := by
      by_contra h'
      exact hn ⟨0, m, l, by simp, by simp; omega, by simp; omega⟩
    rw [Multiset.sum_cons] at h
    have hn' : ¬ Cuttable (r - l) m := by
      rintro ⟨s, t, b, e, u, v⟩
      exact hn ⟨l ::ₘ s, t, b, by rw [e, Multiset.cons_add], by rw [Multiset.sum_cons]; omega,
        by rw [Multiset.sum_cons]; omega⟩
    obtain ⟨s, t, rfl, he⟩ := ih (r := r - l) (by omega) hn'
    exact ⟨l ::ₘ s, t, Multiset.cons_add .. |>.symm, by rw [Multiset.sum_cons]; omega⟩

lemma uniform_of_no_cut (hr : 0 < r) (hm : r < p.support.card) (hn : ¬ Cuttable r p.cycleType) :
    ∃ l q : ℕ, 2 ≤ l ∧ r = q * l ∧ p.cycleType = Multiset.replicate (Multiset.card p.cycleType) l := by
  rw [← Perm.sum_cycleType] at hm
  obtain ⟨s, t, he, hs⟩ := boundary _ hm.le hn
  rw [he, Multiset.sum_add] at hm
  have cross : ∀ a ∈ s, ∀ b ∈ t, a = b := by
    intro a ha b hb
    have h1 := Perm.two_le_of_mem_cycleType (σ := p) (n := a) (by rw [he]; exact Multiset.mem_add.mpr (.inl ha))
    have h2 := Perm.two_le_of_mem_cycleType (σ := p) (n := b) (by rw [he]; exact Multiset.mem_add.mpr (.inr hb))
    obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem ha
    obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem hb
    rw [Multiset.sum_cons] at hs
    rcases lt_trichotomy a b with h|h|h
    · exact (hn ⟨u, a ::ₘ v, b, by simp only [he, Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap],
        by omega, by omega⟩).elim
    · exact h
    exact (hn ⟨b ::ₘ u, v, a, by simp only [he, Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap],
      by rw [Multiset.sum_cons]; omega, by rw [Multiset.sum_cons]; omega⟩).elim
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < s.card by
    by_contra! h; have := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h); simp [this] at hs; omega)
  obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < t.card by
    by_contra! h; have := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h); simp [this] at hm; omega)
  have hsa : ∀ i ∈ s, i = a := fun i hi => (cross i hi b hb).trans (cross a ha b hb).symm
  refine ⟨a, s.card, Perm.two_le_of_mem_cycleType (by rw [he]; exact Multiset.mem_add.mpr (.inl ha)), ?_, ?_⟩
  · conv_lhs => rw [← hs, Multiset.eq_replicate_card.mpr hsa]
    simp
  rw [Multiset.eq_replicate_card, he]
  intro i hi
  exact (Multiset.mem_add.mp hi).elim (hsa i) (fun h => (cross a ha i h).symm)

lemma cut_move (h : Cuttable r p.cycleType) :
    ∃ a b c : Perm (Fin n), p = a * (b * c) ∧ b.Disjoint c ∧ a.Disjoint c ∧
      a.support.card = r + 1 ∧ Multiset.card b.cycleType ≤ 1 ∧
      (b * c).support.card + r ≤ p.support.card := by
  obtain ⟨s, t, l, he, hl, hu⟩ := h
  obtain ⟨u, v, rfl, hd, hs, ht⟩ := take_type he
  obtain ⟨w, c, rfl, hw, hc, hw'⟩ := extract_cycle (p := v) (l := l) (by rw [ht]; simp)
  obtain ⟨x, hx⟩ := exists_moved hc.ne_one
  obtain ⟨f, b, he, hf, hb, sf, sb, lf, lb⟩ :=
    split_cycle (r + 1 - s.sum) hc (Perm.mem_support.mpr hx) (by omega) (by omega)
  have ef := (hf.real (by omega)).2
  have hu' : u.support.card = s.sum := by rw [← Perm.sum_cycleType, hs]
  have huf := (dleft hd hw).mono (Finset.Subset.refl _) ((Finset.subset_insert ..).trans sf)
  have hfc := hw.mono ((Finset.subset_insert ..).trans sf) (Finset.Subset.refl _)
  have hbc := hw.mono ((Finset.subset_insert ..).trans sb) (Finset.Subset.refl _)
  refine ⟨u * f, b, c, by rw [he, mul_assoc, mul_assoc], hbc, (dright hd hw).mul_left hfc,
    by rw [huf.card_support_mul, ef, lf]; omega, ?_, ?_⟩
  · rcases hb with rfl|⟨h, -⟩
    · simp
    rw [Perm.card_cycleType_eq_one.mpr h]
  rw [hd.card_support_mul, hw.card_support_mul, hbc.card_support_mul]
  rw [wt_cycle hc] at lb
  have : b.support.card ≤ (pts b x).card := Finset.card_le_card (Finset.subset_insert ..)
  omega

end

/-! ## Three moves for cycles of equal length -/

section

variable {n r q l : ℕ} {p : Perm (Fin n)}

lemma take_equal (he : p.cycleType = Multiset.replicate (Multiset.card p.cycleType) l)
    (hl : 2 ≤ l) (hm : q * l ≤ p.support.card) :
    ∃ a b : Perm (Fin n), p = a * b ∧ a.Disjoint b ∧
      a.support.card = q * l ∧ a.cycleType = Multiset.replicate q l ∧
      b.cycleType = Multiset.replicate (Multiset.card b.cycleType) l := by
  have hs := Perm.sum_cycleType p
  conv_lhs at hs => rw [he]
  simp at hs
  have hq := Nat.le_of_mul_le_mul_right (hm.trans hs.ge) (by omega)
  have ht : p.cycleType = Multiset.replicate q l +
      Multiset.replicate (Multiset.card p.cycleType - q) l := by
    rw [← Multiset.replicate_add, Nat.add_sub_of_le hq]; exact he
  obtain ⟨a, b, rfl, hd, ha, hb⟩ := take_type ht
  refine ⟨a, b, rfl, hd, by rw [← Perm.sum_cycleType, ha]; simp, ha, ?_⟩
  conv_rhs => rw [hb, Multiset.card_replicate]
  exact hb

lemma split_pair (hm : p.support.card = r) (ht : p.cycleType = Multiset.replicate q l)
    (hl : 3 ≤ l) (hr : 3 ≤ r) :
    ∃ x y : Perm (Fin n), p = x * y ∧ x.support.card = 2 ∧ y.support.card = r - 1 ∧
      x.support ⊆ p.support ∧ y.support ⊆ p.support := by
  obtain ⟨i, hi⟩ := Multiset.card_pos_iff_exists_mem.mp
    (Perm.card_cycleType_pos.mpr (nonempty_support (p := p) (by omega)))
  have he := Multiset.eq_of_mem_replicate (ht ▸ hi : i ∈ Multiset.replicate q l)
  obtain ⟨u, v, rfl, hd, hc, hu⟩ := extract_cycle hi
  obtain ⟨z, hz⟩ := exists_moved hc.ne_one
  obtain ⟨x, y, hxy, hx, hy, sx, sy, lx, ly⟩ :=
    split_cycle 2 hc (Perm.mem_support.mpr hz) (by omega) (by omega)
  rw [wt_cycle hc] at ly
  have ex := (hx.real (by omega)).2
  have ey := (hy.real (by omega)).2
  have sy' := (Finset.subset_insert ..).trans sy
  have dy := hd.mono sy' (Finset.Subset.refl _)
  rw [hd.card_support_mul] at hm
  refine ⟨x, y * v, by rw [hxy, mul_assoc], by rw [ex, lx],
    by rw [dy.card_support_mul, ey]; omega, ?_, ?_⟩
  · rw [hd.support_mul, ex]; exact sx.trans Finset.subset_union_left
  rw [hd.support_mul, dy.support_mul]
  exact Finset.union_subset_union sy' (Finset.Subset.refl _)

lemma triple (hr : 3 ≤ r) (hl : 3 ≤ l) (hq : r = q * l)
    (hm : p.support.card = 3 * r)
    (he : p.cycleType = Multiset.replicate (Multiset.card p.cycleType) l) :
    Cost (r + 1) 3 p := by
  obtain ⟨u, s, rfl, hd, hu, tu, ts⟩ := take_equal (q := q) he (by omega) (by omega)
  rw [hd.card_support_mul] at hm
  obtain ⟨v, w, rfl, hvw, hv, tv, tw⟩ := take_equal (q := q) ts (by omega) (by omega)
  rw [hvw.card_support_mul] at hm
  have hw : w.support.card = r := by omega
  have hw' : w.cycleType = Multiset.replicate q l := by
    have h := Perm.sum_cycleType w
    conv_lhs at h => rw [tw]
    simp at h
    have hh := Nat.eq_of_mul_eq_mul_right (show 0 < l by omega) (h.trans (hw.trans hq))
    conv_lhs => rw [tw, hh]
  obtain ⟨a, b, hab, ha, hb, sa, sb⟩ := split_pair (r := r) (by omega : u.support.card = r) tu hl hr
  obtain ⟨c, d, hcd, hc, hd', sc, sd⟩ := split_pair (p := v⁻¹) (r := r) (by rw [Perm.support_inv]; omega)
    (by rw [Perm.cycleType_inv]; exact tv) hl hr
  have hv' : v = d⁻¹ * c⁻¹ := by rw [← mul_inv_rev, ← hcd, inv_inv]
  obtain ⟨e, f, hef, he', hf, se, sf⟩ := split_pair hw hw' hl hr
  rw [Perm.support_inv] at sc sd
  have had := (dleft hd hvw).mono sa sd
  have hbe := (dright hd hvw).mono sb se
  have hcf := hvw.mono sc sf
  have hbd := (dleft hd hvw).mono sb sd
  have hce := hvw.mono sc se
  have hprod : u * (v * w) = (a * d⁻¹) * (b * e) * (c⁻¹ * f) := by
    rw [hab, hv', hef, mul_assoc (a * d⁻¹) (b * e), mul_assoc a d⁻¹, mul_assoc b e, ← mul_assoc d⁻¹ b,
      ← hbd.inv_right.commute.eq]
    simp only [mul_assoc]
    rw [← mul_assoc c⁻¹ e, hce.inv_left.commute.eq, mul_assoc]
  rw [hprod]
  exact ((cost_one (k := r + 1) (p := a * d⁻¹) (by change (a * d⁻¹).support.card = _; rw [had.inv_right.card_support_mul, Perm.support_inv]; omega)).mul
    (cost_one (p := b * e) (by change (b * e).support.card = _; rw [hbe.card_support_mul]; omega))).mul
    (cost_one (p := c⁻¹ * f) (by change (c⁻¹ * f).support.card = _; rw [hcf.inv_left.card_support_mul, Perm.support_inv]; omega))

end

/-! ## Upper bound by induction on the number of moves -/

section

variable {n r d l q : ℕ} {p : Perm (Fin n)}

def Except (r d : ℕ) (p : Perm (Fin n)) : Prop :=
  r % 2 = 0 ∧ d % 2 = 1 ∧ p.support.card = d * r ∧ ∀ i ∈ p.cycleType, i = 2

lemma uniform_short (hr : 3 ≤ r) (hn : r + 1 ≤ n) (hm : 2 * r < p.support.card)
    (hu : p.support.card < 3 * r) (hl : 2 ≤ l) (hq : r = q * l)
    (he : p.cycleType = Multiset.replicate (Multiset.card p.cycleType) l) : Cost (r + 1) 3 p := by
  obtain ⟨a, b, rfl, hd, ha, -, -⟩ := take_equal (q := q) he hl (by omega)
  rw [hd.card_support_mul] at hm hu
  obtain ⟨x, hx⟩ := exists_moved (nonempty_support (p := a) (by omega))
  obtain ⟨y, hy⟩ := exists_moved (nonempty_support (p := b) (by omega))
  have hay := (hd y).resolve_right hy
  have hxy : x ≠ y := fun e => hx (e.symm ▸ hay)
  have hf : (a * swap x y).support.card = r + 1 := by
    rw [swap_right_supp hxy (fun e => hxy (a.injective (e.trans hay.symm))) (by rwa [hay, ne_comm]),
      Finset.insert_comm, Finset.insert_eq_of_mem (Perm.mem_support.mpr hx),
      Finset.card_insert_of_notMem (Perm.notMem_support.mpr hay)]
    omega
  have hg : (swap x y * b).support.card ≤ 2 * ((r + 1) - 1) := by
    have hsub := Finset.card_le_card (Perm.support_mul_le (swap x y) b)
    rw [Perm.support_swap hxy, Finset.sup_eq_union, Finset.insert_union, Finset.singleton_union,
      Finset.insert_eq_of_mem (Perm.mem_support.mpr hy)] at hsub
    have := Finset.card_insert_le x b.support
    omega
  have hh := (cost_one (k := r + 1) (p := a * swap x y) hf).mul (two_exact (by omega) hn hg)
  simpa [mul_assoc] using hh

lemma upper_aux (hr : 3 ≤ r) (hn : r + 1 ≤ n) : ∀ d : ℕ, 2 ≤ d →
    ∀ p : Perm (Fin n), p.support.card ≤ d * r → ¬ Except r d p → Cost (r + 1) d p := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd p hm hnex
    by_cases hsmall : p.support.card ≤ 2 * r
    · exact (two_exact (by omega) hn (p := p) (by omega)).mono hd
    have hd3 : 3 ≤ d := by
      by_contra h; rw [show d = 2 by omega] at hm; omega
    have hd1 : (d - 1) * r + r = d * r := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have hd2 : (d - 2) * r + 2 * r = d * r := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    by_cases hc : Cuttable r p.cycleType
    · obtain ⟨a, b, c, hp, hbc, hac, ha, hb, hs⟩ := cut_move hc
      by_cases h : Except r (d - 1) (b * c)
      · obtain ⟨-, hod, hsize, ht⟩ := h
        have hd4 : 4 ≤ d := by omega
        have h3 := Nat.mul_le_mul_right r (show 3 ≤ d - 1 by omega)
        have htw : b.support.card = 2 * Multiset.card b.cycleType := by
          have e := Multiset.eq_replicate_card.mpr (show ∀ i ∈ b.cycleType, i = 2 from
            fun i hi => ht i (by rw [hbc.cycleType_mul]; exact Multiset.mem_add.mpr (.inl hi)))
          rw [← Perm.sum_cycleType]
          conv_lhs => rw [e]
          simp [mul_comm]
        have htc := Multiset.eq_replicate_card.mpr (show ∀ i ∈ c.cycleType, i = 2 from
          fun i hi => ht i (by rw [hbc.cycleType_mul]; exact Multiset.mem_add.mpr (.inr hi)))
        rw [hbc.card_support_mul] at hsize
        obtain ⟨f, g, hc', hfg, hf, -, -⟩ := take_equal (q := r) htc (by omega) (by omega)
        rw [hc', hfg.card_support_mul] at hsize
        have hu : (a * (b * g)).support.card ≤ (d - 2) * r := by
          rw [hc'] at hac hbc
          have hdf := (dleft hac hfg).mul_left ((dleft hbc hfg).mul_left hfg.symm)
          rw [hp, hc', hfg.commute.eq, ← mul_assoc b, ← mul_assoc, hdf.card_support_mul] at hm
          omega
        have hcf := ih (d - 2) (by omega) (by omega) (a * (b * g)) hu (fun e => by
          obtain ⟨-, he, -⟩ := e; omega)
        have hf' := two_exact (by omega) hn (p := f) (by omega)
        rw [hp, hc', hfg.commute.eq, ← mul_assoc b, ← mul_assoc]
        exact (hcf.mul hf').mono (by omega)
      have hu := ih (d - 1) (by omega) (by omega) (b * c) (by omega) h
      rw [hp]
      exact ((cost_one (k := r + 1) (p := a) ha).mul hu).mono (by omega)
    obtain ⟨l, q, hl, hq, he⟩ := uniform_of_no_cut (by omega) (by omega) hc
    by_cases h3 : d = 3
    · subst d
      by_cases h : p.support.card < 3 * r
      · exact uniform_short hr hn (by omega) h hl hq he
      have hne : l ≠ 2 := by
        intro heq
        subst l
        exact hnex ⟨by omega, by decide, by omega, Multiset.eq_replicate_card.mp he⟩
      exact triple hr (by omega) hq (by omega) he
    obtain ⟨a, b, hp, hab, ha, hta, htb⟩ := take_equal (q := 2 * q) he hl
      (by rw [mul_assoc, ← hq]; omega)
    rw [mul_assoc, ← hq] at ha
    rw [hp, hab.card_support_mul] at hm
    have hne : ¬ Except r (d - 2) b := by
      rintro ⟨hr', hd', hm', ht'⟩
      have hb : 0 < b.support.card := by
        have := Nat.mul_le_mul_right r (show 2 ≤ d - 2 by omega); omega
      obtain ⟨i, hi⟩ := Multiset.card_pos_iff_exists_mem.mp
        (Perm.card_cycleType_pos.mpr (nonempty_support hb))
      have heq := ht' i hi
      rw [htb] at hi
      have h2 := Multiset.eq_of_mem_replicate hi
      subst i
      have : l = 2 := by omega
      subst l
      exact hnex ⟨hr', by omega, by rw [hp, hab.card_support_mul]; omega, Multiset.eq_replicate_card.mp he⟩
    rw [hp]
    exact ((two_exact (by omega) hn (p := a) (by omega)).mul
      (ih (d - 2) (by omega) (by omega) b (by omega) hne)).mono (by omega)

end

/-! ## Private letters in products yielding involutions -/

section

variable {n : ℕ} {p f g : Perm (Fin n)} {S : Finset (Fin n)}

/-- Letters outside S are private. A private-to-private edge must be a swap. -/
def Paired (p : Perm (Fin n)) (S : Finset (Fin n)) :=
  ∀ x, x ∉ S → p x ∉ S → p (p x) = x

lemma Paired.left (h : Paired (f * g) S) : Paired f (S ∪ g.support) := by
  intro x hx hy
  simp only [Finset.mem_union, not_or] at hx hy
  have e := Perm.notMem_support.mp hx.2
  have h' := h x hx.1 (by simpa [e] using hy.1)
  simpa [e, Perm.notMem_support.mp hy.2] using h'

lemma Paired.right (h : Paired (f * g) S) : Paired g (S ∪ f.support) := by
  intro x hx hy
  simp only [Finset.mem_union, not_or] at hx hy
  have e := Perm.notMem_support.mp hy.2
  have h' := h x hx.1 (by simpa [e] using hy.1)
  apply f.injective
  rw [Perm.notMem_support.mp hx.2]
  simpa [e] using h'

/-- Remove private pairs. With at most two shared letters the residual
odd support has size three, which fixes the number of cycles. -/
lemma private_pairs : ∀ N, ∀ (p : Perm (Fin n)), p.support.card ≤ N →
    p.support.card % 2 = 1 → Paired p S → (p.support ∩ S).card ≤ 2 →
    (p.support ∩ S).card = 2 ∧ p.support.card = 2 * Multiset.card p.cycleType + 1 := by
  intro N
  induction N with
  | zero => intros; omega
  | succ N ih =>
    intro p hN ho hp hs
    by_cases h : ∃ x ∈ p.support, x ∉ S ∧ p x ∉ S
    · obtain ⟨x, hx, h1, h2⟩ := h
      have hxx := Perm.mem_support.mp hx
      have he := hp x h1 h2
      let u := swap x (p x)
      let v := u * p
      have hsub : v.support ⊆ p.support := (support_cut ..).trans (Finset.erase_subset ..)
      have hc : v.support.card + 2 = p.support.card ∧
          Multiset.card v.cycleType + 1 = Multiset.card p.cycleType := step_two p x hxx he
      have he' : v.support ∩ S = p.support ∩ S := by
        ext z
        rw [Finset.mem_inter, Finset.mem_inter]
        refine ⟨fun h => ⟨hsub h.1, h.2⟩, ?_⟩
        rintro ⟨hz, hz'⟩
        have hzx : z ≠ x := fun e => h1 (e ▸ hz')
        have hzy : z ≠ p x := fun e => h2 (e ▸ hz')
        refine ⟨Perm.mem_support.mpr ?_, hz'⟩
        intro eq
        exact Perm.mem_support.mp hz (by simpa [v, u, swap_apply_of_ne_of_ne hzx hzy] using congrArg u eq)
      have hp' : Paired v S := by
        intro z hz hw
        by_cases hzx : z = x
        · subst z; simp [v, u]
        by_cases hzy : z = p x
        · subst z; simp [v, u, he]
        have hw' : p z = v z := by
          have hn : p z ≠ x := fun e => hzy (p.injective (e.trans he.symm))
          simp [v, u, swap_apply_of_ne_of_ne hn (show p z ≠ p x from fun e => hzx (p.injective e))]
        have hr := hp z hz (by rw [hw']; exact hw)
        rw [← hw']
        change u (p (p z)) = z
        rw [hr]
        exact swap_apply_of_ne_of_ne hzx hzy
      have hi := ih v (by omega) (by omega) hp' (by rw [he']; omega)
      rw [he'] at hi
      omega
    have hi : (p.support \ S).card ≤ (p.support ∩ S).card := by
      apply Finset.card_le_card_of_injOn p _ p.injective.injOn
      intro x hx
      obtain ⟨hx, hx'⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_inter.mpr ⟨Perm.apply_mem_support.mpr hx, by_contra fun hn => h ⟨x, hx, hx', hn⟩⟩
    have := Finset.card_sdiff_add_card_inter p.support S
    have := two_card_le p
    have := Perm.card_cycleType_pos.mpr (nonempty_support (p := p) (by omega))
    omega

end

/-! ## The matching obstruction -/

section

variable {n d r j : ℕ} {p f g : Perm (Fin n)} {S : Finset (Fin n)}

lemma sign_rank (p : Perm (Fin n)) : (Perm.sign p : ℤ) = (-1 : ℤ) ^ rk p := by
  rw [Perm.sign_of_cycleType, Perm.sum_cycleType, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (rk p)]
  have := rk_add p
  congr 1
  omega

lemma sign_parity {a b : ℕ} (h : (-1 : ℤ)^a = (-1 : ℤ)^b) : a % 2 = b % 2 := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two b] at h
  rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with h1|h1 <;>
    rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with h2|h2 <;> simp [h1, h2] at h ⊢

/-- Count each private letter twice, and each shared letter once. -/
def loadPts (p : Perm (Fin n)) (S : Finset (Fin n)) :=
  p.support.card + (p.support \ S).card

lemma load_mul (f g : Perm (Fin n)) (S : Finset (Fin n)) :
    loadPts (f * g) S ≤ loadPts f (S ∪ g.support) + loadPts g (S ∪ f.support) := by
  let A := f.support
  let B := g.support
  have hs : (f * g).support ⊆ A ∪ B := Perm.support_mul_le ..
  have ht : (f * g).support \ S ⊆ (A \ (S ∪ B)) ∪ (B \ (S ∪ A)) ∪ (A ∩ B) := by
    intro i hi
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hi
    have hh := Finset.mem_union.mp (hs hm)
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have := Finset.card_le_card hs
  have := Finset.card_le_card ht
  have := Finset.card_union_add_card_inter A B
  have := Finset.card_union_le ((A \ (S ∪ B)) ∪ (B \ (S ∪ A))) (A ∩ B)
  have := Finset.card_union_le (A \ (S ∪ B)) (B \ (S ∪ A))
  unfold loadPts
  dsimp [A, B] at *
  omega

lemma load_one (hr : r % 2 = 0) (hg : g.support.card = r + 1) (hp : Paired g S) :
    loadPts g S ≤ 2 * r ∧ (loadPts g S = 2 * r → (Perm.sign g : ℤ) = (-1 : ℤ)^(r / 2 + 1)) := by
  have := Finset.card_sdiff_add_card_inter g.support S
  unfold loadPts
  by_cases h : (g.support ∩ S).card ≤ 2
  · obtain ⟨he, hc⟩ := private_pairs _ g le_rfl (by omega) hp h
    rw [sign_rank, show rk g = r / 2 + 1 by have := rk_add g; omega]
    exact ⟨by omega, fun _ => rfl⟩
  omega

lemma load_word (hr : r % 2 = 0) (h : ReachIn (suppGens n (r + 1)) j p) (hp : Paired p S) :
    loadPts p S ≤ 2 * (j * r) ∧
    (loadPts p S = 2 * (j * r) → (Perm.sign p : ℤ) = (-1 : ℤ)^(j * (r / 2 + 1))) := by
  induction j generalizing p S with
  | zero =>
    have he : p = 1 := h
    simp [he, loadPts]
  | succ j ih =>
    obtain ⟨f, hf, g, hg, rfl⟩ := h
    have hl := load_mul f g S
    obtain ⟨u, hu⟩ := ih hf hp.left
    obtain ⟨v, hv⟩ := load_one hr hg hp.right
    rw [Nat.succ_mul j r, Nat.succ_mul j (r / 2 + 1)]
    refine ⟨by omega, fun he => ?_⟩
    rw [map_mul, Units.val_mul, hu (by omega), hv (by omega), pow_add (-1 : ℤ) (j * (r / 2 + 1))]

theorem exception_lower (hr : 3 ≤ r) (he : Except r d p)
    (h : ReachIn (suppGens n (r + 1)) j p) : d < j := by
  obtain ⟨he, hd, hm, ht⟩ := he
  have h2 : p^2 = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← Perm.lcm_cycleType, Multiset.lcm_dvd]
    intro i hi; rw [ht i hi]
  have hp : Paired p ∅ := by
    intro x _ _
    rw [sq] at h2
    exact congrArg (fun u : Perm (Fin n) => u x) h2
  obtain ⟨hu, hs⟩ := load_word he h hp
  simp only [loadPts, Finset.sdiff_empty, hm] at hu hs
  have hle := Nat.le_of_mul_le_mul_right (show d * r ≤ j * r by omega) (by omega)
  by_contra hne
  have hj : j = d := by omega
  subst j
  have hsign := hs (by omega)
  rw [sign_rank] at hsign
  have hpar := sign_parity hsign
  have hsum := Perm.sum_cycleType p
  conv_lhs at hsum => rw [Multiset.eq_replicate_card.mpr ht]
  simp at hsum
  have hm' : d * r = 2 * (d * (r / 2)) := by
    rw [mul_left_comm 2 d, show 2 * (r / 2) = r by omega]
  rw [Nat.mul_add, mul_one] at hpar
  have := rk_add p
  omega

end

/-! ## Propagation of a rank bound through a word -/

section

variable {n r j : ℕ} {p f g : Perm (Fin n)} {A : Finset (Fin n)}

lemma move_rank (hg : g.support.card = r + 1) : rk g ≤ r := by
  have := rk_add g
  have := Perm.card_cycleType_pos.mpr (nonempty_support (p := g) (by omega))
  omega

lemma word_rank (h : ReachIn (suppGens n (r + 1)) j p) : rk p ≤ j * r := by
  induction j generalizing p with
  | zero =>
    have he : p = 1 := h
    simp [he, rk_one]
  | succ j ih =>
    obtain ⟨u, hu, v, hv, rfl⟩ := h
    rw [Nat.succ_mul]
    exact (rk_mul ..).trans (Nat.add_le_add (ih hu) (move_rank hv))

/-- A move preserving an r-set can never move every point in that set.
If its rank is maximal it fixes the set pointwise. -/
lemma preserve_move (hA : A.card = r) (hg : g.support.card = r + 1)
    (h : ∀ x ∈ A, g x ∈ A) :
    (∃ x ∈ A, g x = x) ∧ (rk g = r → ∀ x ∈ A, g x = x) := by
  obtain ⟨y, hy, hy'⟩ := Finset.not_subset.mp
    (show ¬g.support ⊆ A from fun hs => by have := Finset.card_le_card hs; omega)
  constructor
  · by_contra hn
    have hs : A ⊆ g.support := fun x hx => Perm.mem_support.mpr (fun e => hn ⟨x, hx, e⟩)
    have ht : g.support = insert y A := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hy hs) (by rw [Finset.card_insert_of_notMem hy']; omega)).symm
    have hu : A.image g = A := Finset.eq_of_subset_of_card_le
      (by intro i hi; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi; exact h z hz)
      (by rw [Finset.card_image_of_injective _ g.injective])
    have hm := Perm.apply_mem_support.mpr hy
    rw [ht, Finset.mem_insert] at hm
    have hgy := hm.resolve_left (Perm.mem_support.mp hy)
    rw [← hu] at hgy
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hgy
    exact hy' (g.injective he ▸ hz)
  intro hr x hx
  by_contra hne
  have hc := Perm.card_cycleType_eq_one.mp (show Multiset.card g.cycleType = 1 by
    have := rk_add g; omega)
  obtain ⟨i, hi⟩ := hc.exists_pow_eq hne (Perm.mem_support.mp hy)
  have hh : ∀ t : ℕ, (g^t) x ∈ A := by
    intro t
    induction t with
    | zero => simpa using hx
    | succ t ih => rw [pow_succ', Perm.mul_apply]; exact h _ ih
  exact hy' (hi ▸ hh i)

/-- A transposition across the cut raises target rank. Under a tight
budget the same lower bound propagates backwards through the word. -/
lemma tight (hA : A.card = r) (hr : 0 < r) (hw : ReachIn (suppGens n (r + 1)) j p)
    (ht : ∀ x ∈ A, ∀ y ∉ A, j * r ≤ rk (swap x y * p)) :
    (rk p = j * r → ∀ x ∈ A, p x = x) ∧
    (j * r ≤ rk p + 1 → ∃ x ∈ A, p x = x) := by
  induction j generalizing p with
  | zero =>
    have he : p = 1 := hw
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    exact ⟨by simp [he], fun _ => ⟨x, hx, by simp [he]⟩⟩
  | succ j ih =>
    obtain ⟨f, hf, g, hg, rfl⟩ := hw
    change g.support.card = r + 1 at hg
    have hfr := word_rank hf
    have hgr := move_rank hg
    have hfg := rk_mul f g
    simp only [Nat.succ_mul] at ht ⊢
    have hi := ih hf (by
      intro x hx y hy
      have hl := ht x hx y hy
      rw [← mul_assoc] at hl
      have := rk_mul (swap x y * f) g
      omega)
    have hpres : ∀ x ∈ A, g x ∈ A := by
      intro x hx
      by_contra hn
      have hne : g x ≠ x := fun e => hn (e.symm ▸ hx)
      have hcut := rk_cut g x hne
      have hc : rk (g⁻¹ * f * g) = rk f := by
        have he : (g⁻¹ * f * g).cycleType = f.cycleType := by
          simpa using (Perm.cycleType_conj (τ := g⁻¹) (σ := f))
        unfold rk
        rw [← Perm.sum_cycleType, ← Perm.sum_cycleType, he]
      have hl := rk_mul (swap x (g x) * g) (g⁻¹ * f * g)
      rw [hc, mul_assoc, mul_assoc g⁻¹, ← mul_assoc g g⁻¹, mul_inv_cancel, one_mul] at hl
      have := ht x hx (g x) hn
      omega
    obtain ⟨⟨z, hz, hez⟩, hu⟩ := preserve_move hA hg hpres
    constructor
    · intro he x hx
      rw [Perm.mul_apply, hu (by omega) x hx, hi.1 (by omega) x hx]
    intro hl
    by_cases he : rk g = r
    · obtain ⟨x, hx, hfx⟩ := hi.2 (by omega)
      exact ⟨x, hx, by rw [Perm.mul_apply, hu he x hx, hfx]⟩
    exact ⟨z, hz, by rw [Perm.mul_apply, hez, hi.1 (by omega) z hz]⟩

end

/-! ## Sharp examples -/

section

variable {n r d : ℕ}

lemma beyond (hr : 3 ≤ r) (hn : r + 1 ≤ n) (hd : 2 ≤ d) (hl : n + r > d * r) :
    ∃ p : Perm (Fin n), ∀ j, ReachIn (suppGens n (r + 1)) j p → d ≤ j := by
  by_cases he : d = 2
  · obtain ⟨p, hp⟩ := (Perm.exists_with_cycleType_iff (Fin n) (m := {2})).mpr
      ⟨by simp; omega, by simp⟩
    have hs : p.support.card = 2 := by rw [← Perm.sum_cycleType, hp]; simp
    refine ⟨p, ?_⟩
    intro j hw
    match j with
    | 0 =>
      have h0 : p = 1 := hw
      simp [h0] at hs
    | 1 =>
      obtain ⟨v, hv, g, hg, hp'⟩ := hw
      have hv' : v = 1 := hv
      change g.support.card = r + 1 at hg
      rw [hp', hv', one_mul] at hs
      omega
    | _ + 2 => omega
  have h3 := Nat.mul_le_mul_right r (show 3 ≤ d by omega)
  obtain ⟨p, hp⟩ := (Perm.exists_with_cycleType_iff (Fin n) (m := {r} + {n - r})).mpr
    ⟨by simp; omega, by simp; omega⟩
  have hs : p.support.card = n := by rw [← Perm.sum_cycleType, hp]; simp; omega
  have hrk : rk p + 2 = n := by
    have := rk_add p
    rw [hp, Multiset.card_add, Multiset.card_singleton, Multiset.card_singleton] at this
    omega
  obtain ⟨a, b, rfl, hab, ha, hb⟩ := take_type hp
  have hA : a.support.card = r := by rw [← Perm.sum_cycleType, ha]; simp
  have hc := Perm.card_cycleType_eq_one.mp (show Multiset.card a.cycleType = 1 by simp [ha])
  have hc' := Perm.card_cycleType_eq_one.mp (show Multiset.card b.cycleType = 1 by simp [hb])
  have hu : a.support ∪ b.support = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [← hab.support_mul, hs, Fintype.card_fin])
  refine ⟨a * b, ?_⟩
  intro j hw
  by_contra hne
  have hh := Nat.mul_le_mul_right r (show j + 1 ≤ d by omega)
  rw [Nat.succ_mul] at hh
  have hu' : ∀ x ∈ a.support, ∀ y ∉ a.support, j * r ≤ rk (swap x y * (a * b)) := by
    intro x hx y hy
    have hy' : y ∈ b.support := (Finset.mem_union.mp (show y ∈ a.support ∪ b.support by
      rw [hu]; simp)).resolve_left hy
    have hd' : Disjoint (pts a x) (pts b y) := by simpa [pts, hx, hy'] using hab.disjoint_support
    obtain ⟨hc'', hsp⟩ := join_left (show Marked a x from .inr ⟨hc, hx⟩)
      (show Marked b y from .inr ⟨hc', hy'⟩) hd'
    rw [rk, Perm.card_cycleType_eq_one.mpr hc'', hsp, pts, pts, Finset.insert_eq_of_mem hx,
      Finset.insert_eq_of_mem hy', hu, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨x, hx, heq⟩ := (tight hA (by omega) hw hu').2 (by omega)
  rw [Perm.mul_apply, (hab x).resolve_left (Perm.mem_support.mp hx)] at heq
  exact Perm.mem_support.mp hx heq

lemma match_exists (hr : r % 2 = 0) (hd : d % 2 = 1) (hn : n = d * r) :
    ∃ p : Perm (Fin n), Except r d p := by
  have he : n = d * (r / 2) * 2 := by rw [mul_assoc, show r / 2 * 2 = r by omega, hn]
  obtain ⟨p, hp⟩ := (Perm.exists_with_cycleType_iff (Fin n)
    (m := Multiset.replicate (d * (r / 2)) 2)).mpr
    ⟨by simp; omega, by intro i hi; have := Multiset.eq_of_mem_replicate hi; omega⟩
  exact ⟨p, hr, hd, by rw [← Perm.sum_cycleType, hp]; simp; omega,
    fun i hi => Multiset.eq_of_mem_replicate (hp ▸ hi : i ∈ Multiset.replicate (d * (r / 2)) 2)⟩

end

/-! ## The corrected formula -/

section

variable {n k d r : ℕ}

/-- Within the support bound, the only obstruction to d moves is a
matching on exactly d(k - 1) points, with both k and d odd. -/
theorem support_boundary (hk : 4 ≤ k) (hn : k ≤ n) (hd : 2 ≤ d)
    (p : Perm (Fin n)) (hm : p.support.card ≤ d * (k - 1)) :
    Cost k d p ↔ ¬ Except (k - 1) d p := by
  have he : k - 1 + 1 = k := by omega
  constructor
  · rintro ⟨j, hj, hp⟩ hex
    have h := exception_lower (r := k - 1) (j := j) (by omega) hex (by rwa [he])
    omega
  intro h
  have hb := upper_aux (r := k - 1) (by omega) (by omega : k - 1 + 1 ≤ n) d hd p hm h
  rwa [he] at hb

theorem exception_distance (hk : 4 ≤ k) (hn : k ≤ n) (hd : 2 ≤ d)
    (p : Perm (Fin n)) (h : Except (k - 1) d p) :
    dist (suppGens n k) p = d + 1 := by
  have ho := h.2.1
  have hm := h.2.2.1
  obtain ⟨j, hj, hp⟩ := (support_boundary hk hn (d := d + 1) (by omega) p
    (by rw [Nat.succ_mul]; omega)).mpr (fun e => by obtain ⟨-, he, -⟩ := e; omega)
  apply le_antisymm ((Nat.sInf_le (s := {i | ReachIn (suppGens n k) i p}) hp).trans hj)
  by_contra he
  have hle : dist (suppGens n k) p ≤ d := Nat.le_of_lt_succ (Nat.lt_of_not_ge he)
  exact (support_boundary hk hn hd p hm.le).mp
    ⟨_, hle, Nat.sInf_mem (s := {i | ReachIn (suppGens n k) i p}) ⟨j, hp⟩⟩ h

lemma odd_multiple (hr : 0 < r) (hu : n ≤ d * r) (hl : d * r < n + r) :
    n % (2 * r) = r ↔ d % 2 = 1 ∧ n = d * r := by
  constructor
  · intro h
    let t := n / (2 * r)
    have he : n = (1 + 2 * t) * r := by
      have hh := Nat.mod_add_div n (2 * r)
      rw [h, mul_comm (2 * r), ← mul_assoc, mul_comm t 2] at hh
      rw [add_mul, one_mul]; exact hh.symm
    have h1 := Nat.le_of_mul_le_mul_right (he.symm.le.trans hu) hr
    have h2 : d ≤ 1 + 2 * t := by
      by_contra h'
      have := Nat.mul_le_mul_right r (show (1 + 2 * t) + 1 ≤ d by omega)
      rw [Nat.succ_mul] at this
      omega
    rw [show d = 1 + 2 * t by omega]
    exact ⟨by omega, he⟩
  rintro ⟨hd, he⟩
  rw [he, Nat.mul_mod_mul_right, hd, one_mul]

/-- Exact diameter for all permutations moving precisely k letters.
The correction to the ceiling occurs for odd k at an odd multiple of k - 1. -/
theorem supp_diameter (hk : 4 ≤ k) (hn : k ≤ n) :
    IsDiameter (suppGens n k)
      ((n + (k - 2)) / (k - 1) + if k % 2 = 1 ∧ n % (2 * (k - 1)) = k - 1 then 1 else 0) := by
  let r := k - 1
  let d := (n + (k - 2)) / r
  have hr : 3 ≤ r := by unfold r; omega
  have he : k = r + 1 := by unfold r; omega
  have hl : d * r < n + r := by
    have h : d * r ≤ n + (k - 2) := Nat.div_mul_le_self ..
    omega
  have hu : n ≤ d * r := by
    have hh : n + (k - 2) < (d + 1) * r := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mp (Nat.lt_succ_self d)
    rw [Nat.succ_mul] at hh
    omega
  have hd : 2 ≤ d := by
    by_contra h
    have := Nat.mul_le_mul_right r (show d ≤ 1 by omega)
    rw [one_mul] at this; omega
  change IsDiameter (suppGens n k) (d + if k % 2 = 1 ∧ n % (2 * r) = r then 1 else 0)
  simp only [odd_multiple (by omega) hu hl]
  split
  · rename_i h
    obtain ⟨ho, hod, hm⟩ := h
    apply isDiameter_of
    · intro p
      have hs : p.support.card ≤ n := by simpa using p.support.card_le_univ
      apply (support_boundary hk hn (by omega : 2 ≤ d + 1) p (by
        change p.support.card ≤ (d + 1) * r
        rw [Nat.succ_mul]; omega)).mpr
      rintro ⟨-, h', -⟩; omega
    obtain ⟨p, hp⟩ := match_exists (r := r) (by omega) hod hm
    refine ⟨p, fun j hj => ?_⟩
    rw [he] at hj
    exact exception_lower hr hp hj
  · rename_i h
    rw [add_zero]
    apply isDiameter_of
    · intro p
      have hs : p.support.card ≤ n := by simpa using p.support.card_le_univ
      apply (support_boundary hk hn hd p (hs.trans hu)).mpr
      rintro ⟨h1, h2, h3, -⟩
      change r % 2 = 0 at h1
      change p.support.card = d * r at h3
      exact h ⟨by omega, h2, by omega⟩
    rw [he]
    exact beyond hr (by omega) hd hl
#print axioms support_boundary
#print axioms exception_distance
#print axioms supp_diameter

end

end SmolenskyExactSupport
