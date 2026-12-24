import BoundedCycles

/-!
# Writing a permutation with few short cycles encodes 3-PARTITION

Both theorems are many-one reductions from 3-PARTITION. An instance is a multiset `A` of
`3 * m` natural numbers with sum `m * B`.

* `threePartition_reduction` (main result): the generators are all cycles of length 2
  through k on `Fin n`. Put `T = 2 * m * B + 3` and `k = B + 3 * T`. A permutation with one
  cycle of length `2 * a + 2 * T - 1` for each `a` in `A` has word length at least `2 * m`,
  with equality exactly when `A` splits into triples of sum `B`.
* `support_reduction`: the generators are all permutations that move at most k letters.
  This hardness result is due to Rutter (M. Mohr, thesis, KIT 2018, Appendix A.3,
  Theorem 4). Only the formalization is new.

The degree and k are polynomial in `m` and `B`. NP-completeness then follows from the strong
NP-completeness of 3-PARTITION (Garey and Johnson). That theorem, the running time of the
reduction and membership in NP are not formalized here.
The file imports `BoundedCycles.lean` for `word_metric`.
-/

namespace BoundedCycles
open Equiv

/-- `A` splits into triples, each of sum `B`. -/
def ThreePartition (A : Multiset ℕ) (B : ℕ) : Prop :=
  ∃ P : Multiset (Multiset ℕ), P.sum = A ∧ ∀ x ∈ P, Multiset.card x = 3 ∧ x.sum = B

def shift (m B : ℕ) := 2 * m * B + 3
def bound (m B : ℕ) := B + 3 * shift m B
def len (m B a : ℕ) := 2 * a + 2 * shift m B - 1

section
variable {n k d : ℕ} {p : Perm (Fin n)}

lemma wt_type (p : Perm (Fin n)) : wt p = p.cycleType.sum + Multiset.card p.cycleType := by
  rw [wt, Perm.sum_cycleType]

lemma split_type {s t : Multiset ℕ} (h : p.cycleType = s + t) :
    ∃ a b : Perm (Fin n), p = a * b ∧ a.Disjoint b ∧ a.cycleType = s ∧ b.cycleType = t := by
  induction s using Multiset.induction_on generalizing p t with
  | empty => exact ⟨1, p, by simp, Perm.disjoint_one_left _, by simp, by simpa using h⟩
  | cons l s ih =>
    obtain ⟨c, q, rfl, hd, hc, hl⟩ := extract_cycle (p := p) (l := l) (by simp [h])
    have hct : c.cycleType = {l} := by rw [hc.cycleType, hl]
    have hq : q.cycleType = s + t := by
      rw [hd.cycleType_mul, hct, Multiset.cons_add, ← Multiset.singleton_add] at h
      exact add_left_cancel h
    obtain ⟨a, b, rfl, hab, ha, hb⟩ := ih hq
    have hca : c.Disjoint a := hd.mono (Finset.Subset.refl _)
      (by rw [hab.support_mul]; exact Finset.subset_union_left)
    have hcb : c.Disjoint b := hd.mono (Finset.Subset.refl _)
      (by rw [hab.support_mul]; exact Finset.subset_union_right)
    exact ⟨c * a, b, (mul_assoc ..).symm, hcb.mul_left hab, by
      rw [hca.cycleType_mul, hct, ha, Multiset.singleton_add], hb⟩

/-- The block partition seen on cycle lengths only. -/
lemma Blocks.parts (h : Blocks k d p) : ∃ P : Multiset (ℕ × Multiset ℕ),
    (P.map Prod.fst).sum = d ∧ (P.map Prod.snd).sum = p.cycleType ∧
    ∀ x ∈ P, 1 ≤ x.1 ∧ x.2.sum + Multiset.card x.2 ≤ x.1 * (k - 1) + 2 := by
  induction h with
  | empty => exact ⟨0, by simp⟩
  | @single d p h =>
    refine ⟨{(d, p.cycleType)}, by simp, by simp, ?_⟩
    intro x hx
    rw [Multiset.mem_singleton] at hx
    subst hx
    have := h.bound
    rwa [wt_type] at this
  | pair hd _ _ ih jh =>
    obtain ⟨P, h1, h2, h3⟩ := ih
    obtain ⟨Q, g1, g2, g3⟩ := jh
    refine ⟨P + Q, by simp [h1, g1], by simp [h2, g2, hd.cycleType_mul], ?_⟩
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact h3 x hx
    · exact g3 x hx
end

/-- Termwise inequality with equal totals is termwise equality. -/
lemma sum_tight {α : Type*} (P : Multiset α) (f g : α → ℕ) (h : ∀ x ∈ P, f x ≤ g x) :
    (P.map f).sum ≤ (P.map g).sum ∧
      ((P.map g).sum ≤ (P.map f).sum → ∀ x ∈ P, f x = g x) := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a P ih =>
    obtain ⟨i, j⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have ha := h a (Multiset.mem_cons_self a P)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨by omega, fun hs x hx => ?_⟩
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · omega
    · exact j (by omega) x hx

lemma sum_len (m B : ℕ) (x : Multiset ℕ) :
    (x.map (len m B)).sum + Multiset.card x = 2 * x.sum + 2 * shift m B * Multiset.card x := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons a x ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, mul_add, mul_one]
    have : 3 ≤ shift m B := by unfold shift; omega
    unfold len at *
    omega

/-- Two moves handle at most three elements: `2 s ≤ 3 c` for a block of `s` cycles and cost `c`. -/
lemma block_ratio {m B s c S : ℕ} (hs : s ≤ 3 * m) (hc : 1 ≤ c)
    (h : 2 * S + 2 * shift m B * s ≤ c * (bound m B - 1) + 2) : 2 * s ≤ 3 * c := by
  by_contra hn
  push Not at hn
  obtain ⟨u, hu⟩ : ∃ u, 2 * s = 3 * c + 1 + u := ⟨2 * s - 3 * c - 1, by omega⟩
  have hb : bound m B - 1 = B + 3 * shift m B - 1 := rfl
  have hT : shift m B = 2 * m * B + 3 := rfl
  generalize shift m B = T at *
  have e1 : 2 * T * s = T * (3 * c + 1 + u) := by rw [← hu]; ring
  have e2 : c * (bound m B - 1) + c = c * B + 3 * (T * c) := by
    rw [hb]
    obtain ⟨v, hv⟩ : ∃ v, B + 3 * T = v + 1 := ⟨B + 3 * T - 1, by omega⟩
    rw [hv, Nat.add_sub_cancel]
    calc c * v + c = c * (v + 1) := by ring
      _ = c * B + 3 * (T * c) := by rw [← hv]; ring
  have e3 : c * B ≤ 2 * m * B := Nat.mul_le_mul_right B (by omega)
  have e4 : T * (3 * c + 1 + u) = 3 * (T * c) + T + T * u := by ring
  omega

section
variable {n : ℕ} {p : Perm (Fin n)} {m B : ℕ} {A : Multiset ℕ}

lemma bound_ge : 9 ≤ bound m B := by unfold bound shift; omega

lemma parts_analysis (hA : Multiset.card A = 3 * m) (hS : A.sum = m * B)
    (hp : p.cycleType = A.map (len m B)) {d : ℕ} (h : Blocks (bound m B) d p) :
    2 * m ≤ d ∧ (d ≤ 2 * m → ThreePartition A B) := by
  obtain ⟨P, h1, h2, h3⟩ := h.parts
  -- recover the numbers from the lengths
  let g : ℕ → ℕ := fun l => (l + 1 - 2 * shift m B) / 2
  have hg : ∀ a, g (len m B a) = a := by
    intro a
    have : 3 ≤ shift m B := by unfold shift; omega
    simp only [g, len]; omega
  have hPA : (P.map fun x => x.2.map g).sum = A := by
    have e : (P.map fun x => x.2.map g) = (P.map Prod.snd).map (Multiset.mapAddMonoidHom g) := by
      rw [Multiset.map_map]; rfl
    rw [e, ← map_multiset_sum, h2, hp]
    simp [Multiset.map_map, hg]
  have hback : ∀ x ∈ P, x.2 = (x.2.map g).map (len m B) := by
    intro x hx
    have hle : x.2 ≤ p.cycleType := by
      rw [← h2]; exact Multiset.single_le_sum (fun _ _ => Multiset.zero_le _) _
        (Multiset.mem_map_of_mem _ hx)
    rw [Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id x.2]
    refine Multiset.map_congr rfl fun l hl => ?_
    have := Multiset.mem_of_le hle hl
    rw [hp] at this
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp this
    simp [hg]
  have hwt : ∀ x ∈ P, x.2.sum + Multiset.card x.2 =
      2 * (x.2.map g).sum + 2 * shift m B * Multiset.card x.2 := by
    intro x hx
    have := sum_len m B (x.2.map g)
    rwa [← hback x hx, Multiset.card_map] at this
  have hcard : (P.map fun x => Multiset.card x.2).sum = 3 * m := by
    have e : (P.map fun x => Multiset.card x.2) = (P.map Prod.snd).map Multiset.cardHom := by
      rw [Multiset.map_map]; rfl
    rw [e, ← map_multiset_sum, h2, hp]
    simp [hA]
  have hsum : (P.map fun x => (x.2.map g).sum).sum = m * B := by
    have e : (P.map fun x => (x.2.map g).sum) =
        (P.map fun x => x.2.map g).map Multiset.sumAddMonoidHom := by
      rw [Multiset.map_map]; rfl
    rw [e, ← map_multiset_sum, hPA]
    simpa using hS
  have hsmall : ∀ x ∈ P, Multiset.card x.2 ≤ 3 * m := by
    intro x hx
    rw [← hcard]
    exact Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hx)
  have hratio : ∀ x ∈ P, 2 * Multiset.card x.2 ≤ 3 * x.1 := by
    intro x hx
    have h4 := (h3 x hx).2
    rw [hwt x hx] at h4
    exact block_ratio (hsmall x hx) (h3 x hx).1 h4
  obtain ⟨t1, t2⟩ := sum_tight P (fun x => 2 * Multiset.card x.2) (fun x => 3 * x.1) hratio
  have s1 : (P.map fun x => 2 * Multiset.card x.2).sum = 2 * (3 * m) := by
    rw [Multiset.sum_map_mul_left, hcard]
  have s2 : (P.map fun x => 3 * x.1).sum = 3 * d := by
    rw [Multiset.sum_map_mul_left, ← h1]
  rw [s1, s2] at t1 t2
  refine ⟨by omega, fun hd => ?_⟩
  have heq := t2 (by omega)
  have hdm : d = 2 * m := by omega
  have hge : ∀ x ∈ P, 3 ≤ Multiset.card x.2 := by
    intro x hx
    have a1 := heq x hx
    have a2 := (h3 x hx).1
    omega
  obtain ⟨u1, u2⟩ := sum_tight P (fun _ => 3) (fun x => Multiset.card x.2) hge
  have s3 : (P.map fun _ => 3).sum = 3 * Multiset.card P := by simp [mul_comm]
  rw [s3, hcard] at u1 u2
  -- the weights force at least m blocks
  obtain ⟨v1, -⟩ := sum_tight P (fun x => x.2.sum + Multiset.card x.2)
    (fun x => x.1 * (bound m B - 1) + 2) fun x hx => (h3 x hx).2
  have s4 : (P.map fun x => x.2.sum + Multiset.card x.2).sum =
      2 * (m * B) + 2 * shift m B * (3 * m) := by
    rw [Multiset.map_congr rfl hwt, Multiset.sum_map_add, Multiset.sum_map_mul_left,
      Multiset.sum_map_mul_left, hsum, hcard]
  have s5 : (P.map fun x => x.1 * (bound m B - 1) + 2).sum =
      d * (bound m B - 1) + 2 * Multiset.card P := by
    rw [Multiset.sum_map_add, Multiset.sum_map_mul_right, ← h1]
    simp [mul_comm]
  rw [s4, s5, hdm] at v1
  have hk := bound_ge (m := m) (B := B)
  have e : 2 * m * (bound m B - 1) + 2 * m = 2 * (m * B) + 2 * shift m B * (3 * m) := by
    calc 2 * m * (bound m B - 1) + 2 * m = 2 * m * (bound m B - 1 + 1) := by ring
      _ = 2 * m * bound m B := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by unfold bound; ring
  have hP : Multiset.card P = m := by omega
  have h33 := u2 (by omega)
  have hBle : ∀ x ∈ P, (x.2.map g).sum ≤ B := by
    intro x hx
    have a1 : 2 * Multiset.card x.2 = 3 * x.1 := heq x hx
    have a2 : 3 = Multiset.card x.2 := h33 x hx
    have a3 := (h3 x hx).2
    rw [hwt x hx, ← a2, show x.1 = 2 by omega] at a3
    have hk9 := hk
    unfold bound at a3 hk9
    omega
  obtain ⟨-, w2⟩ := sum_tight P (fun x => (x.2.map g).sum) (fun _ => B) hBle
  have hB := w2 (by rw [hsum]; simp [hP])
  refine ⟨P.map fun x => x.2.map g, hPA, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
  exact ⟨by rw [Multiset.card_map]; exact (h33 x hx).symm, hB x hx⟩

lemma triples_reach {k : ℕ} (Q : Multiset (Multiset ℕ)) : ∀ p : Perm (Fin n),
    p.cycleType = Q.sum → (∀ x ∈ Q, x.sum + Multiset.card x ≤ 2 * k) →
    AtMost k (2 * Multiset.card Q) p := by
  induction Q using Multiset.induction_on with
  | empty =>
    intro p hp _
    exact ⟨0, by simp, Perm.cycleType_eq_zero.mp (by simpa using hp)⟩
  | cons x Q ih =>
    intro p hp hx
    rw [Multiset.sum_cons] at hp
    obtain ⟨a, b, rfl, -, ha, hb⟩ := split_type hp
    have h2 : AtMost k 2 a := two_moves (by
      rw [wt_type, ha]; exact hx x (Multiset.mem_cons_self x Q))
    have := h2.mul (ih b hb fun y hy => hx y (Multiset.mem_cons_of_mem hy))
    exact this.mono (by rw [Multiset.card_cons]; omega)

/-- Every instance permutation needs at least `2 * m` cycles. -/
theorem two_mul_le_dist (hA : Multiset.card A = 3 * m) (hS : A.sum = m * B)
    (hp : p.cycleType = A.map (len m B)) : 2 * m ≤ dist (gens n (bound m B)) p :=
  (parts_analysis hA hS hp (word_metric (by have := bound_ge (m := m) (B := B); omega) p).1).1

/-- The reduction: `2 * m` cycles of length at most `bound m B` suffice exactly for the
yes-instances of 3-PARTITION. -/
theorem dist_le_iff_threePartition (hA : Multiset.card A = 3 * m) (hS : A.sum = m * B)
    (hp : p.cycleType = A.map (len m B)) :
    dist (gens n (bound m B)) p ≤ 2 * m ↔ ThreePartition A B := by
  have hk : 2 ≤ bound m B := by have := bound_ge (m := m) (B := B); omega
  refine ⟨(parts_analysis hA hS hp (word_metric hk p).1).2, ?_⟩
  rintro ⟨P, hP, hx⟩
  have hc : Multiset.card P = m := by
    have e : (P.map Multiset.card).sum = 3 * m := by
      rw [← hA, ← hP]; exact (map_multiset_sum Multiset.cardHom P).symm
    rw [Multiset.map_congr rfl fun x h => (hx x h).1] at e
    simp at e
    omega
  have := triples_reach (k := bound m B) (P.map (Multiset.map (len m B))) p
    (by rw [hp, ← hP]; exact map_multiset_sum (Multiset.mapAddMonoidHom (len m B)) P)
    (by
      intro y hy
      obtain ⟨x, h, rfl⟩ := Multiset.mem_map.mp hy
      rw [Multiset.card_map, sum_len, (hx x h).1, (hx x h).2]
      unfold bound; omega)
  rw [Multiset.card_map, hc] at this
  obtain ⟨j, hj, hr⟩ := this
  exact (Nat.sInf_le (s := {j | ReachIn (gens n (bound m B)) j p}) hr).trans hj

/-- The degree of the instance. -/
def degree (m B : ℕ) := 2 * m * B + 6 * m * shift m B - 3 * m

/-- The instance permutation exists at a degree polynomial in `m` and `B`. -/
theorem instance_exists (hA : Multiset.card A = 3 * m) (hS : A.sum = m * B) :
    ∃ p : Perm (Fin (degree m B)), p.cycleType = A.map (len m B) := by
  have h3 : 3 ≤ shift m B := by unfold shift; omega
  have hs := sum_len m B A
  rw [hA, hS] at hs
  apply (Perm.exists_with_cycleType_iff _).mpr
  refine ⟨?_, ?_⟩
  · rw [Fintype.card_fin]
    have e1 : 2 * shift m B * (3 * m) = 6 * m * shift m B := by ring
    have e2 : 2 * (m * B) = 2 * m * B := by ring
    unfold degree
    omega
  · intro l hl
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hl
    unfold len
    omega

/-- Many-one reduction from 3-PARTITION to exact distance, in one statement. -/
theorem threePartition_reduction (m B : ℕ) (A : Multiset ℕ)
    (hA : Multiset.card A = 3 * m) (hS : A.sum = m * B) :
    ∃ p : Perm (Fin (degree m B)), p.cycleType = A.map (len m B) ∧
      (ThreePartition A B ↔ dist (gens (degree m B) (bound m B)) p = 2 * m) := by
  obtain ⟨p, hp⟩ := instance_exists hA hS
  have h1 := two_mul_le_dist hA hS hp
  have h2 := dist_le_iff_threePartition hA hS hp
  exact ⟨p, hp, by rw [← h2]; omega⟩
end

/-! ## Factors that move at most k letters

Here a factor is any permutation of at most `k` letters. This hardness result is due to Rutter:
M. Mohr, thesis, KIT 2018, Appendix A.3, Theorem 4. Only the formalization is ours. -/

section
variable {n k : ℕ}

def suppLe (n k : ℕ) : Set (Perm (Fin n)) := {g | g.support.card ≤ k}

lemma support_reach {j : ℕ} {p : Perm (Fin n)} (h : ReachIn (suppLe n k) j p) :
    p.support.card ≤ j * k := by
  induction j generalizing p with
  | zero => have : p = 1 := h; simp [this]
  | succ j ih =>
    obtain ⟨v, hv, g, hg, rfl⟩ := h
    have h1 := Finset.card_le_card (Perm.support_mul_le v g)
    have h2 := Finset.card_union_le v.support g.support
    have h3 := ih hv
    have h4 : g.support.card ≤ k := hg
    rw [Nat.succ_mul]
    simp only [Finset.sup_eq_union] at h1
    omega

/-- With no slack, the factors are disjoint, so they partition the cycles into full bins. -/
lemma full_bins {j : ℕ} {p : Perm (Fin n)} (h : ReachIn (suppLe n k) j p)
    (hp : p.support.card = j * k) : ∃ P : Multiset (Multiset ℕ),
      P.sum = p.cycleType ∧ ∀ x ∈ P, x.sum = k := by
  induction j generalizing p with
  | zero => have : p = 1 := h; exact ⟨0, by simp [this]⟩
  | succ j ih =>
    obtain ⟨v, hv, g, hg, rfl⟩ := h
    have h1 := Finset.card_le_card (Perm.support_mul_le v g)
    have h2 := Finset.card_union_add_card_inter v.support g.support
    have h3 := support_reach hv
    have h4 : g.support.card ≤ k := hg
    rw [Nat.succ_mul] at hp
    simp only [Finset.sup_eq_union] at h1
    have hd : v.Disjoint g := Perm.disjoint_iff_disjoint_support.mpr
      (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega)))
    obtain ⟨P, hP, hx⟩ := ih hv (by omega)
    refine ⟨g.cycleType ::ₘ P, by rw [Multiset.sum_cons, hP, hd.cycleType_mul, add_comm], ?_⟩
    intro x h
    rcases Multiset.mem_cons.mp h with rfl | h
    · rw [Perm.sum_cycleType]; omega
    · exact hx x h

lemma bins_reach (Q : Multiset (Multiset ℕ)) : ∀ p : Perm (Fin n),
    p.cycleType = Q.sum → (∀ x ∈ Q, x.sum ≤ k) →
    ReachIn (suppLe n k) (Multiset.card Q) p := by
  induction Q using Multiset.induction_on with
  | empty => intro p hp _; exact Perm.cycleType_eq_zero.mp (by simpa using hp)
  | cons x Q ih =>
    intro p hp hx
    rw [Multiset.sum_cons, add_comm] at hp
    obtain ⟨a, b, rfl, -, ha, hb⟩ := split_type hp
    rw [Multiset.card_cons]
    exact ⟨a, ih a ha fun y hy => hx y (Multiset.mem_cons_of_mem hy), b, by
      change b.support.card ≤ k
      rw [← Perm.sum_cycleType, hb]; exact hx x (Multiset.mem_cons_self x Q), rfl⟩

lemma sum_pad (t : ℕ) (x : Multiset ℕ) :
    (x.map (· + t)).sum = x.sum + t * Multiset.card x := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons a x ih => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]; ring

/-- For factors moving at most `k = 4 * B + 6` letters, every permutation with cycles of
lengths `a + B + 2` has word length `m` exactly for the yes-instances of 3-PARTITION. -/
theorem dist_suppLe_eq_iff_threePartition {m B : ℕ} {A : Multiset ℕ} {p : Perm (Fin n)}
    (hA : Multiset.card A = 3 * m) (hS : A.sum = m * B)
    (hp : p.cycleType = A.map (· + (B + 2))) :
    dist (suppLe n (4 * B + 6)) p = m ↔ ThreePartition A B := by
  have hsum : (A.map (· + (B + 2))).sum = m * (4 * B + 6) := by
    rw [sum_pad, hA, hS]; ring
  have hs : p.support.card = m * (4 * B + 6) := by rw [← Perm.sum_cycleType, hp, hsum]
  have hlow : ∀ j, ReachIn (suppLe n (4 * B + 6)) j p → m ≤ j := by
    intro j hj
    have := support_reach hj
    rw [hs] at this
    exact Nat.le_of_mul_le_mul_right this (by omega)
  refine Iff.symm ⟨?_, ?_⟩
  · rintro ⟨P, hP, hx⟩
    have hc : Multiset.card P = m := by
      have e : (P.map Multiset.card).sum = 3 * m := by
        rw [← hA, ← hP]; exact (map_multiset_sum Multiset.cardHom P).symm
      rw [Multiset.map_congr rfl fun x h => (hx x h).1] at e
      simp at e
      omega
    have := bins_reach (k := 4 * B + 6) (P.map (Multiset.map (· + (B + 2)))) p
      (by rw [hp, ← hP]; exact map_multiset_sum (Multiset.mapAddMonoidHom (· + (B + 2))) P)
      (by
        intro y hy
        obtain ⟨x, h, rfl⟩ := Multiset.mem_map.mp hy
        rw [sum_pad, (hx x h).1, (hx x h).2]
        omega)
    rw [Multiset.card_map, hc] at this
    exact le_antisymm (Nat.sInf_le this) (hlow _ (Nat.sInf_mem (s := {j | ReachIn _ j p}) ⟨m, this⟩))
  · intro hd
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, by simpa [eq_comm] using hA, by simp⟩
    have hr : ReachIn (suppLe n (4 * B + 6)) m p := by
      have := Nat.sInf_mem (s := {j | ReachIn (suppLe n (4 * B + 6)) j p})
        (Nat.nonempty_of_pos_sInf (by unfold dist at hd; omega))
      unfold dist at hd
      rwa [hd] at this
    obtain ⟨P, hP, hx⟩ := full_bins hr hs
    let g : ℕ → ℕ := fun l => l - (B + 2)
    have hle : ∀ x ∈ P, x ≤ A.map (· + (B + 2)) := fun x h => by
      rw [← hp, ← hP]; exact Multiset.single_le_sum (fun _ _ => Multiset.zero_le _) _ h
    have hpad : ∀ x ∈ P, (x.map g).sum + (B + 2) * Multiset.card x = 4 * B + 6 := by
      intro x h
      have hb : x = (x.map g).map (· + (B + 2)) := by
        rw [Multiset.map_map]
        conv_lhs => rw [← Multiset.map_id x]
        refine Multiset.map_congr rfl fun l hl => ?_
        obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le (hle x h) hl)
        simp [g]
      have he := sum_pad (B + 2) (x.map g)
      rw [← hb, Multiset.card_map, hx x h] at he
      exact he.symm
    have h4 : ∀ x ∈ P, Multiset.card x ≤ 3 := by
      intro x h
      by_contra hn
      have h5 := hpad x h
      have h6 := Nat.mul_le_mul_left (B + 2) (show 4 ≤ Multiset.card x by omega)
      omega
    have hc : Multiset.card P = m := by
      have e : (P.map Multiset.sum).sum = m * (4 * B + 6) := by
        rw [← hsum, ← hp, ← hP]
        exact (map_multiset_sum Multiset.sumAddMonoidHom P).symm
      rw [Multiset.map_congr rfl hx, Multiset.map_const', Multiset.sum_replicate,
        smul_eq_mul] at e
      exact Nat.eq_of_mul_eq_mul_right (by omega) e
    have hcs : (P.map Multiset.card).sum = 3 * m := by
      have e : Multiset.card P.sum = 3 * m := by rw [hP, hp, Multiset.card_map, hA]
      rw [← e]; exact (map_multiset_sum Multiset.cardHom P).symm
    -- m bins of at most three cycles hold 3 * m cycles, so every bin holds three
    have h33 := (sum_tight P Multiset.card (fun _ => 3) h4).2 (by
      rw [hcs, Multiset.map_const', Multiset.sum_replicate, hc, smul_eq_mul, mul_comm])
    refine ⟨P.map (Multiset.map g), ?_, ?_⟩
    · have : (P.map (Multiset.map g)).sum = P.sum.map g :=
        (map_multiset_sum (Multiset.mapAddMonoidHom g) P).symm
      rw [this, hP, hp, Multiset.map_map]
      simp [g]
    · intro y hy
      obtain ⟨x, h, rfl⟩ := Multiset.mem_map.mp hy
      have h5 := hpad x h
      have h6 : Multiset.card x = 3 := h33 x h
      rw [h6] at h5
      exact ⟨by rw [Multiset.card_map, h6], by omega⟩

/-- The same reduction in one statement. The degree is `m * k`. -/
theorem support_reduction (m B : ℕ) (A : Multiset ℕ)
    (hA : Multiset.card A = 3 * m) (hS : A.sum = m * B) :
    ∃ p : Perm (Fin (m * (4 * B + 6))), p.cycleType = A.map (· + (B + 2)) ∧
      (ThreePartition A B ↔ dist (suppLe (m * (4 * B + 6)) (4 * B + 6)) p = m) := by
  obtain ⟨p, hp⟩ := (Perm.exists_with_cycleType_iff (α := Fin (m * (4 * B + 6)))
    (m := A.map (· + (B + 2)))).mpr ⟨by
      rw [sum_pad, hA, hS, Fintype.card_fin]; exact le_of_eq (by ring), by
      intro l hl
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hl
      omega⟩
  exact ⟨p, hp, (dist_suppLe_eq_iff_threePartition hA hS hp).symm⟩
end

-- A yes-instance and a no-instance, so neither side of the equivalence is vacuous.
example : ThreePartition {0, 1, 2, 1, 1, 1} 3 := ⟨{{0, 1, 2}, {1, 1, 1}}, by decide, by decide⟩
example : ¬ ThreePartition {1, 1, 1, 1, 1, 7} 6 := by
  rintro ⟨P, hP, h⟩
  have key : ∀ Q : Multiset (Multiset ℕ), (∀ x ∈ Q, x.sum = 6) → 7 ∉ Q.sum := by
    intro Q
    induction Q using Multiset.induction_on with
    | empty => simp
    | cons x Q ih =>
      intro hQ h7
      rw [Multiset.sum_cons] at h7
      rcases Multiset.mem_add.mp h7 with h7 | h7
      · have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ h7
        have := hQ x (Multiset.mem_cons_self x Q)
        omega
      · exact ih (fun y hy => hQ y (Multiset.mem_cons_of_mem hy)) h7
  exact key P (fun x hx => (h x hx).2) (by rw [hP]; decide)

end BoundedCycles
#print axioms BoundedCycles.threePartition_reduction
#print axioms BoundedCycles.dist_le_iff_threePartition
#print axioms BoundedCycles.support_reduction
#print axioms BoundedCycles.two_mul_le_dist
#print axioms BoundedCycles.dist_suppLe_eq_iff_threePartition
