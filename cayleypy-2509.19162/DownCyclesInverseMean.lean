import Mathlib

/-!
The Mean cell of the row Down.cyc+I in Table 4 of arXiv 2509.19162v2 (Chervov et al., the
CayleyPy growth paper), table tab:long1, Summary of properties of Cayley graphs.

The printed row (arXiv HTML rendering of v2, cells in order Generators, Group, Diameter, PDF,
F-la, Mean, Mode, Var, Skew, Kurt, Antipodes, ...; a diamond marks a conjecture of the CayleyPy
project):
    Down.cyc+I | S_n | n-1 (diamond) | ? | ? | approx 0.75n (diamond) | approx Mean (diamond) | ...

Generator names in the paper: Down.cyc is the set of downcycles (i, i+1, ..., j), i < j, and a
final I in a generator name means that inverses are added. The text before the table says that
the fits are obtained for small values of n and can be considered as conjectures for large values,
and that the fits are expected to give approximations to the leading terms.

Definitions in the CayleyPy library (cayleypy/graphs_lib.py, function down_cycles): the down
cycles (i, i+1, ..., j) for 0 <= i < j < n, each built by permutation_from_cycles
(perm[c_i] = c_(i+1), cyclically); a generator acts by new[k] = old[perm[k]]; the growth is the
list of BFS layer sizes from the central state [0, 1, ..., n-1]. Here the generator set is the
down cycles together with their inverses.

Setting here (the same as in PrefixDownCyclesGrowth.lean of this repository). A state is a
permutation `w` of `Fin n`, read as the array `k ↦ w k`. The generator `cyc n a b` is the cycle
`(a, a+1, ..., b)` in the CayleyPy convention; applying it to `w` gives `w * cyc n a b`.
`downIGens n` is the set of down cycles and their inverses. `ReachIn S k w` says that `w` is
reached from the identity by a word of `k` generators, `dist S w` is the least such `k`,
`growth S d` is the number of states at distance `d`, and `mean S` is the mean of the growth
distribution, as a real number.

Results (all proved).
* `downI_dist`: the exact metric, `dist w = n - lis w`, where `lis w` is the length of a longest
  increasing subsequence of the array `w` (the Ulam distance). `downI_dist_ge` is the lower bound
  alone, which is all that the mean bounds use. `downI_growth`: the layer `d ≤ n` is the set of
  arrays with `lis w = n - d`.
* `card_incOn_mul_le`, `card_lis_ge_mul_le`: for a fixed set `s` of `k` positions at most
  `n!/k!` arrays increase on `s`; so at most `C(n, K) n!/K!` arrays have `lis w ≥ K`.
* `expected_lis_le`: the mean of `lis` over all `n!` arrays is at most `6 ⌊√n⌋ + 7`.
* `downI_mean_ge`, `downI_mean_le`: `n - 6 ⌊√n⌋ - 7 ≤ Mean ≤ n`; `downI_mean_div_ge`:
  `Mean / n ≥ 0.9` for every `n ≥ 10000`.
* `downI_mean_div_tendsto`: `Mean / n → 1`; hence `downI_mean_not_tendsto`: `Mean / n` does not
  tend to `0.75`. The printed cell `≈ 0.75 n` is wrong for the leading term. If the increments
  `Mean(n+1) - Mean(n)` tended to `0.75`, then `Mean / n` would tend to `0.75` too (Stolz-Cesaro),
  so a slope reading of the cell fails as well; this is not stated separately here.
Numerical only (not proved here): by the hook length formula the exact mean is `n - E[LIS]` with
`Mean / n = 0.567` at `n = 10`, `0.629` at `n = 15`, `0.751` at `n = 40`; the increments of the mean
are `0.72 - 0.77` for `n = 10 - 15`, close to the printed `0.75`.

Method. A generator of Down.cyc+I moves one entry to another position and keeps the relative
order of the other entries, so it changes `lis` by at most one (`lis_mul_le`,
`lis_le_lis_mul_add_one`); this gives `dist ≥ n - lis`. Conversely, an entry that is not on a
longest increasing subsequence can be moved into its place in that subsequence by one generator
(`downI_step_up`), which gives the exact metric. Every state is reached already by the down
cycles alone (`down_reach`, from the metric of Down.cyc). The count uses the action of the
permutations of `s` on the positions in `s`: for an array `w`, at most one of the arrays `w * σ`
increases on `s` (`perm_subtype_eq_one`). Then `lis w ≤ K + n [lis w ≥ K]` with
`K = 6 (⌊√n⌋ + 1)` and `n C(n, K) ≤ K!` (`choose_mul_le`, from `K^K ≤ 3^K K!`) give the bound on
the mean of `lis`. `downI_diameter`: the Diameter cell `n - 1` of the row is true (the reversed
array has `lis = 1`).

The facts used are classical: the distance `n - lis` is Ulam's metric (Ulam 1972; Ulam 1961 posed
the problem of the longest increasing subsequence), the first moment bound on longest increasing
subsequences goes back to Hammersley (1972), and the mean of `lis` is `2 √n + O(n^(1/6))`
(Logan-Shepp and Vershik-Kerov 1977, Baik-Deift-Johansson 1999). A Lean proof of the much stronger
limit `E[LIS] / (2 √n) → 1` already exists in the google-deepmind/formal-papers repository
(`Equiv.Perm.vershikKerov_uniformExpectedLis_tendsto`, 2026-12-04); the bound `expected_lis_le`
here is a short self-contained first moment bound. The new point is the comparison with the
printed cell.
-/
namespace DownCyclesInverseMean

open Finset Filter Topology Equiv

/-! Setting: generators, word distance, growth and its statistics -/

/-- The map `k ↦ k+1` for `a ≤ k < b`, `b ↦ a`, identity elsewhere (on natural numbers). -/
def cycNat (a b k : ℕ) : ℕ :=
  if a ≤ k ∧ k < b then k + 1 else if k = b then a else k

/-- The inverse map `k ↦ k-1` for `a < k ≤ b`, `a ↦ b`, identity elsewhere. -/
def cycNatInv (a b k : ℕ) : ℕ :=
  if a < k ∧ k ≤ b then k - 1 else if k = a then b else k

lemma cycNat_lt {n a b k : ℕ} (hab : a ≤ b) (hb : b < n) (hk : k < n) : cycNat a b k < n := by
  unfold cycNat; split_ifs <;> omega

lemma cycNatInv_lt {n a b k : ℕ} (hb : b < n) (hk : k < n) : cycNatInv a b k < n := by
  unfold cycNatInv; split_ifs <;> omega

lemma cycNatInv_cycNat {a b : ℕ} (hab : a ≤ b) (k : ℕ) : cycNatInv a b (cycNat a b k) = k := by
  unfold cycNat cycNatInv; split_ifs <;> omega

lemma cycNat_cycNatInv {a b : ℕ} (hab : a ≤ b) (k : ℕ) : cycNat a b (cycNatInv a b k) = k := by
  unfold cycNat cycNatInv; split_ifs <;> omega

/-- The cycle `(a, a+1, ..., b)` of `Fin n` for `a ≤ b < n`, written as CayleyPy writes
`permutation_from_cycles(n, [[a, a+1, ..., b]])`: `perm[k] = k+1` for `a ≤ k < b`, `perm[b] = a`,
every other point fixed. (For other `a, b` it is the identity; that case is never used.) -/
def cyc (n a b : ℕ) : Perm (Fin n) :=
  if h : a ≤ b ∧ b < n then
    { toFun := fun k => ⟨cycNat a b k.val, cycNat_lt h.1 h.2 k.isLt⟩
      invFun := fun k => ⟨cycNatInv a b k.val, cycNatInv_lt h.2 k.isLt⟩
      left_inv := fun k => Fin.ext (cycNatInv_cycNat h.1 k.val)
      right_inv := fun k => Fin.ext (cycNat_cycNatInv h.1 k.val) }
  else 1

/-- The generators Down.cyc of CayleyPy (`down_cycles`): the cycles `(i, i+1, ..., j)` for
`0 ≤ i < j < n`. -/
def downGens (n : ℕ) : Set (Perm (Fin n)) :=
  {g | ∃ i j, i < j ∧ j < n ∧ g = cyc n i j}

/-- `ReachIn S k w`: the state `w` is reached from the identity (the central state
`[0, 1, ..., n-1]`) by a word of exactly `k` generators from `S`. A state is the array
`k ↦ w k`; applying the generator `g` gives the array `k ↦ w (g k)`, the CayleyPy action
`new[k] = old[g[k]]`, which is the product `w * g`. -/
def ReachIn {n : ℕ} (S : Set (Perm (Fin n))) : ℕ → Perm (Fin n) → Prop
  | 0, w => w = 1
  | k + 1, w => ∃ v, ReachIn S k v ∧ ∃ g ∈ S, w = v * g

/-- The word distance of `w` from the identity: the least length of a word reaching `w`. -/
noncomputable def dist {n : ℕ} (S : Set (Perm (Fin n))) (w : Perm (Fin n)) : ℕ :=
  sInf {k | ReachIn S k w}

/-- The growth: the number of vertices at distance `d` from the identity. -/
noncomputable def growth {n : ℕ} (S : Set (Perm (Fin n))) (d : ℕ) : ℕ :=
  Set.ncard {w : Perm (Fin n) | dist S w = d}

/-- The number of vertices, as the total mass of the growth sequence. The sums run over
`d ≤ n`; for the down cycles and for Down.cyc+I every distance is at most `n` (`down_dist`,
`downI_dist_le` below), so no layer is left out. -/
noncomputable def total {n : ℕ} (S : Set (Perm (Fin n))) : ℝ :=
  ∑ d ∈ range (n + 1), (growth S d : ℝ)

/-- The mean of the growth distribution. -/
noncomputable def mean {n : ℕ} (S : Set (Perm (Fin n))) : ℝ :=
  (∑ d ∈ range (n + 1), (d : ℝ) * growth S d) / total S

/-- `IsRecord w x`: position `x` is a left-to-right maximum of the array `w`. -/
def IsRecord {n : ℕ} (w : Perm (Fin n)) (x : Fin n) : Prop :=
  ∀ y, y < x → w y < w x

instance {n : ℕ} (w : Perm (Fin n)) (x : Fin n) : Decidable (IsRecord w x) := by
  unfold IsRecord; infer_instance

/-- The number of left-to-right maxima (records) of the array `w`. -/
def records {n : ℕ} (w : Perm (Fin n)) : ℕ :=
  (univ.filter (fun x => IsRecord w x)).card

/-! The cycles `cyc n a b` -/

section Cyc

variable {n a b : ℕ}

/-- The value of `cyc n a b` at `k`. -/
lemma cyc_val (hab : a ≤ b) (hb : b < n) (k : Fin n) : (cyc n a b k).val = cycNat a b k.val := by
  unfold cyc; rw [dif_pos ⟨hab, hb⟩]; rfl

/-- The value of `(cyc n a b)⁻¹` at `k`. -/
lemma cyc_symm_val (hab : a ≤ b) (hb : b < n) (k : Fin n) :
    ((cyc n a b)⁻¹ k).val = cycNatInv a b k.val := by
  unfold cyc; rw [dif_pos ⟨hab, hb⟩]; rfl

/-- `cyc n a b` is the cycle `[a, a+1, ..., b]` in the CayleyPy convention
`perm[c_i] = c_((i+1) mod len)`. -/
lemma cyc_apply_cycle (hab : a ≤ b) (hb : b < n) (i : ℕ) (hi : i ≤ b - a) :
    (cyc n a b ⟨a + i, by omega⟩).val = a + (i + 1) % (b - a + 1) := by
  rw [cyc_val hab hb]
  unfold cycNat
  rcases Nat.lt_or_ge i (b - a) with h | h
  · rw [Nat.mod_eq_of_lt (by omega), if_pos (by simp only; omega)]
    simp only
    omega
  · have hi' : i = b - a := by omega
    subst hi'
    rw [Nat.mod_self, if_neg (by simp only; omega), if_pos (by simp only; omega)]
    simp

lemma cyc_apply_outside (hab : a ≤ b) (hb : b < n) (k : Fin n) (hk : k.val < a ∨ b < k.val) :
    cyc n a b k = k := by
  apply Fin.ext
  rw [cyc_val hab hb]
  unfold cycNat
  split_ifs <;> omega

/-- Old position `y` goes to new position `(cyc n a b)⁻¹ y` under the move `w ↦ w * cyc n a b`;
this map is strictly increasing away from the moved position `a`. -/
lemma cyc_symm_lt (hab : a ≤ b) (hb : b < n) {x y : Fin n} (hx : x.val ≠ a) (hy : y.val ≠ a)
    (hxy : x < y) : (cyc n a b)⁻¹ x < (cyc n a b)⁻¹ y := by
  rw [Fin.lt_def, cyc_symm_val hab hb, cyc_symm_val hab hb]
  rw [Fin.lt_def] at hxy
  unfold cycNatInv; split_ifs <;> omega

/-- Under the move `w ↦ w * cyc n a b`, a position that lands in front of the new position
of `x ≠ a` was in front of `x`. -/
lemma cyc_symm_lt_imp (hab : a ≤ b) (hb : b < n) {x y : Fin n} (hx : x.val ≠ a)
    (h : (cyc n a b)⁻¹ y < (cyc n a b)⁻¹ x) : y < x := by
  rw [Fin.lt_def, cyc_symm_val hab hb, cyc_symm_val hab hb] at h
  rw [Fin.lt_def]
  unfold cycNatInv at h; split_ifs at h <;> omega

lemma cyc_apply_right' {n b : ℕ} (hb : b < n) (k : Fin n) (hk : k.val = b) :
    (cyc n 0 b k).val = 0 := by
  rw [cyc_val (Nat.zero_le b) hb]; unfold cycNat; split_ifs <;> omega

/-- `cyc n a b` is strictly increasing away from `b`. -/
lemma cyc_lt (hab : a ≤ b) (hb : b < n) {x y : Fin n} (hx : x.val ≠ b) (hy : y.val ≠ b)
    (hxy : x < y) : cyc n a b x < cyc n a b y := by
  rw [Fin.lt_def, cyc_val hab hb, cyc_val hab hb]
  rw [Fin.lt_def] at hxy
  unfold cycNat; split_ifs <;> omega

lemma cyc_lt_imp (hab : a ≤ b) (hb : b < n) {x y : Fin n} (hx : x.val ≠ b) (hy : y.val ≠ b)
    (h : cyc n a b y < cyc n a b x) : y < x := by
  rw [Fin.lt_def, cyc_val hab hb, cyc_val hab hb] at h
  rw [Fin.lt_def]
  unfold cycNat at h; split_ifs at h <;> omega

end Cyc

/-! Words, distance: general tools -/

section Reach

variable {n : ℕ} {S : Set (Perm (Fin n))}

lemma reachIn_succ {k : ℕ} {v g : Perm (Fin n)} (hv : ReachIn S k v) (hg : g ∈ S) :
    ReachIn S (k + 1) (v * g) :=
  ⟨v, hv, g, hg, rfl⟩

lemma dist_le {k : ℕ} {w : Perm (Fin n)} (h : ReachIn S k w) : dist S w ≤ k :=
  Nat.sInf_le h

lemma reachIn_dist {w : Perm (Fin n)} (h : ∃ k, ReachIn S k w) : ReachIn S (dist S w) w :=
  Nat.sInf_mem h

/-- Lower bound by a potential that drops by at most one per generator. -/
lemma reachIn_potential (φ : Perm (Fin n) → ℕ) (hφ : ∀ v g, g ∈ S → φ v ≤ φ (v * g) + 1) :
    ∀ {k : ℕ} {w : Perm (Fin n)}, ReachIn S k w → φ 1 ≤ φ w + k
  | 0, w, h => by
    have h' : w = 1 := h
    subst h'
    omega
  | k + 1, w, ⟨v, hv, g, hg, hw⟩ => by
    have h1 := reachIn_potential φ hφ hv
    have h2 := hφ v g hg
    subst hw
    omega

/-- Upper bound by descent: from every `w` with `φ w < N` one generator leads back to a state
with a larger potential, and only the identity has potential `N`. -/
lemma reach_of_descent (φ : Perm (Fin n) → ℕ) (N : ℕ) (htop : ∀ w, φ w = N → w = 1)
    (hstep : ∀ w, φ w < N → ∃ v, ∃ g ∈ S, w = v * g ∧ φ w < φ v) (hle : ∀ w, φ w ≤ N) :
    ∀ w, ∃ k, k ≤ N - φ w ∧ ReachIn S k w := by
  intro w
  induction hm : N - φ w using Nat.strong_induction_on generalizing w with
  | _ m ih =>
    by_cases hw : φ w = N
    · exact ⟨0, Nat.zero_le _, htop w hw⟩
    · have hlt : φ w < N := lt_of_le_of_ne (hle w) hw
      obtain ⟨v, g, hg, rfl, hv⟩ := hstep w hlt
      obtain ⟨k, hk, hr⟩ := ih (N - φ v) (by have := hle v; omega) v rfl
      exact ⟨k + 1, by have := hle v; omega, reachIn_succ hr hg⟩

/-- The word distance equals `N - φ` for a potential with both properties. -/
lemma dist_eq_of_potential (φ : Perm (Fin n) → ℕ) (N : ℕ) (h1 : φ 1 = N)
    (htop : ∀ w, φ w = N → w = 1)
    (hstep : ∀ w, φ w < N → ∃ v, ∃ g ∈ S, w = v * g ∧ φ w < φ v) (hle : ∀ w, φ w ≤ N)
    (hφ : ∀ v g, g ∈ S → φ v ≤ φ (v * g) + 1) (w : Perm (Fin n)) :
    dist S w = N - φ w := by
  obtain ⟨k, hk, hr⟩ := reach_of_descent φ N htop hstep hle w
  have hd := dist_le hr
  have hlow := reachIn_potential φ hφ (reachIn_dist ⟨k, hr⟩)
  omega

end Reach

lemma perm_apply_inv {α : Type*} (σ : Perm α) (x : α) : σ (σ⁻¹ x) = x := σ.apply_symm_apply x

lemma perm_inv_apply {α : Type*} (σ : Perm α) (x : α) : σ⁻¹ (σ x) = x := σ.symm_apply_apply x

/-- A strictly increasing permutation of `Fin n` is the identity. -/
lemma perm_eq_one_of_strictMono {n : ℕ} (σ : Perm (Fin n)) (h : StrictMono σ) : σ = 1 := by
  have h2 : StrictMono (σ⁻¹ : Perm (Fin n)) := by
    intro x y hxy
    by_contra hc
    have := h.monotone (not_lt.1 hc)
    simp only [perm_apply_inv] at this
    exact absurd hxy (not_lt.2 this)
  ext k
  have a1 : k ≤ σ k := h.id_le k
  have a2 : σ k ≤ σ⁻¹ (σ k) := h2.id_le (σ k)
  simp only [perm_inv_apply] at a2
  simp [le_antisymm a2 a1]

/-! The metric of Down.cyc -/

section Down

variable {n : ℕ}

lemma mem_recs {w : Perm (Fin n)} {x : Fin n} :
    x ∈ univ.filter (fun x => IsRecord w x) ↔ IsRecord w x := by
  simp

lemma records_le (w : Perm (Fin n)) : records w ≤ n := by
  unfold records
  calc _ ≤ (univ : Finset (Fin n)).card := card_filter_le _ _
    _ = n := by simp

lemma records_one : records (1 : Perm (Fin n)) = n := by
  unfold records
  have h : ∀ x ∈ (univ : Finset (Fin n)), IsRecord (1 : Perm (Fin n)) x :=
    fun x _ y hy => by simpa using hy
  rw [filter_true_of_mem h]
  simp

lemma records_eq_n {w : Perm (Fin n)} (h : records w = n) : w = 1 := by
  unfold records at h
  have hall : univ.filter (fun x => IsRecord w x) = univ := by
    apply eq_univ_of_card
    rw [h]; simp
  apply perm_eq_one_of_strictMono
  intro x y hxy
  have : y ∈ univ.filter (fun x => IsRecord w x) := by rw [hall]; exact mem_univ y
  exact (mem_recs.1 this) x hxy

/-- A down cycle destroys at most one record. -/
lemma down_step_down (v g : Perm (Fin n)) (hg : g ∈ downGens n) :
    records v ≤ records (v * g) + 1 := by
  obtain ⟨i, j, hij, hjn, rfl⟩ := hg
  let x0 : Fin n := ⟨i, by omega⟩
  have hsub : ((univ.filter (fun x => IsRecord v x)).erase x0).image ⇑((cyc n i j)⁻¹) ⊆
      univ.filter (fun x => IsRecord (v * cyc n i j) x) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    have hx0 : x ≠ x0 := ne_of_mem_erase hx
    have hxr : IsRecord v x := mem_recs.1 (mem_of_mem_erase hx)
    apply mem_recs.2
    intro y' hy'
    simp only [Perm.mul_apply]
    rw [perm_apply_inv]
    have hxa : x.val ≠ i := fun h' => hx0 (Fin.ext h')
    apply hxr
    apply cyc_symm_lt_imp hij.le hjn hxa
    rwa [perm_inv_apply]
  have h1 := card_le_card hsub
  rw [card_image_of_injective _ (cyc n i j)⁻¹.injective] at h1
  have h2 := pred_card_le_card_erase (s := univ.filter (fun x => IsRecord v x)) (a := x0)
  unfold records
  omega

/-- If `w` is not the identity, some down cycle comes from a state with one more record. -/
lemma down_step_up (w : Perm (Fin n)) (hw : records w < n) :
    ∃ v, ∃ g ∈ downGens n, w = v * g ∧ records w < records v := by
  obtain ⟨q, hq⟩ : ∃ q, ¬ IsRecord w q := by
    by_contra hc
    push Not at hc
    unfold records at hw
    rw [filter_true_of_mem (fun x _ => hc x)] at hw
    simp at hw
  have hA : (univ.filter (fun y => w q < w y)).Nonempty := by
    unfold IsRecord at hq
    push Not at hq
    obtain ⟨y, hyq, hy⟩ := hq
    have hne : w y ≠ w q := fun h' => (ne_of_lt hyq) (w.injective h')
    exact ⟨y, by simp only [mem_filter, mem_univ, true_and]; exact lt_of_le_of_ne hy hne.symm⟩
  set a := (univ.filter (fun y => w q < w y)).min' hA with ha
  have haA : w q < w a := by
    have := min'_mem _ hA
    rw [← ha] at this
    simpa using this
  have hmin : ∀ z, z < a → ¬ w q < w z := by
    intro z hz hc
    have : a ≤ z := by
      rw [ha]; exact min'_le _ z (by simp [hc])
    exact absurd hz (not_lt.2 this)
  have haq : a < q := by
    unfold IsRecord at hq
    push Not at hq
    obtain ⟨y, hyq, hy⟩ := hq
    have hne : w y ≠ w q := fun h' => (ne_of_lt hyq) (w.injective h')
    have hyA : w q < w y := lt_of_le_of_ne hy hne.symm
    have : a ≤ y := by rw [ha]; exact min'_le _ y (by simp [hyA])
    exact lt_of_le_of_lt this hyq
  have haqv : a.val < q.val := haq
  have hqn : q.val < n := q.isLt
  set g := cyc n a.val q.val with hg
  have hgq : g q = a := Fin.ext (by rw [hg, cyc_val haqv.le hqn]; unfold cycNat; split_ifs <;> omega)
  have hginv_a : g⁻¹ a = q := by rw [← hgq, perm_inv_apply]
  have hginv_lt : ∀ z : Fin n, z < a → g⁻¹ z = z := by
    intro z hz
    apply Fin.ext
    rw [hg, cyc_symm_val haqv.le hqn]
    rw [Fin.lt_def] at hz
    unfold cycNatInv; split_ifs <;> omega
  have hg_lt : ∀ z : Fin n, z < a → g z = z := by
    intro z hz
    apply Fin.ext
    rw [hg, cyc_val haqv.le hqn]
    rw [Fin.lt_def] at hz
    unfold cycNat; split_ifs <;> omega
  refine ⟨w * g⁻¹, g, ⟨a.val, q.val, haqv, hqn, hg⟩, by simp, ?_⟩
  have hnotin : a ∉ (univ.filter (fun x => IsRecord w x)).image g := by
    intro h'
    obtain ⟨y, hy, hya⟩ := mem_image.1 h'
    have : y = q := g.injective (by rw [hya, hgq])
    subst this
    exact hq (mem_recs.1 hy)
  have hsub : insert a ((univ.filter (fun x => IsRecord w x)).image g) ⊆
      univ.filter (fun x => IsRecord (w * g⁻¹) x) := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · apply mem_recs.2
      intro z' hz'
      simp only [Perm.mul_apply, hginv_a, hginv_lt z' hz']
      have h1 := hmin z' hz'
      have hne : w z' ≠ w q := by
        intro he
        have := w.injective he
        subst this
        exact absurd (hz'.trans haq) (lt_irrefl _)
      exact lt_of_le_of_ne (not_lt.1 h1) hne
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
      have hyr : IsRecord w y := mem_recs.1 hy
      have hyq : y ≠ q := fun h' => hq (h' ▸ hyr)
      apply mem_recs.2
      intro z' hz'
      simp only [Perm.mul_apply, perm_inv_apply]
      set z := g⁻¹ z' with hz
      have hz'' : z' = g z := by rw [hz, perm_apply_inv]
      rw [hz''] at hz'
      by_cases hzq : z = q
      · rw [hzq]
        rw [hzq, hgq] at hz'
        -- now a < g y, so y is at or after a
        have hya : a ≤ y := by
          by_contra hc
          push Not at hc
          rw [hg_lt y hc] at hz'
          exact absurd (hz'.trans hc) (lt_irrefl _)
        rcases eq_or_lt_of_le hya with h' | h'
        · rw [← h']; exact haA
        · exact haA.trans (hyr a h')
      · have hyq' : y.val ≠ q.val := fun h' => hyq (Fin.ext h')
        have hzq' : z.val ≠ q.val := fun h' => hzq (Fin.ext h')
        exact hyr z (cyc_lt_imp haqv.le hqn hyq' hzq' hz')
  have h1 := card_le_card hsub
  rw [card_insert_of_notMem hnotin, card_image_of_injective _ g.injective] at h1
  unfold records
  omega

/-- The exact metric of Down.cyc: the distance of `w` from the identity is `n` minus the number
of left-to-right maxima of `w`. -/
theorem down_dist (w : Perm (Fin n)) : dist (downGens n) w = n - records w :=
  dist_eq_of_potential records n records_one (fun _ h => records_eq_n h) down_step_up
    records_le down_step_down w

end Down

/-! Growth and its statistics as sums over all vertices -/

section Stats

variable {n : ℕ} (S : Set (Perm (Fin n)))

lemma growth_eq_card (d : ℕ) : growth S d = (univ.filter (fun w => dist S w = d)).card := by
  unfold growth
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext w
  simp

lemma sum_growth (N : ℕ) (h : ∀ w, dist S w ≤ N) (f : ℕ → ℝ) :
    ∑ d ∈ range (N + 1), f d * growth S d = ∑ w, f (dist S w) := by
  rw [← Finset.sum_fiberwise_of_maps_to' (s := univ) (t := range (N + 1)) (g := dist S)
    (fun w _ => mem_range.2 (Nat.lt_succ_of_le (h w))) f]
  apply sum_congr rfl
  intro d _
  rw [growth_eq_card, sum_const, nsmul_eq_mul, mul_comm]

lemma total_eq (h : ∀ w, dist S w ≤ n) : total S = n.factorial := by
  unfold total
  have := sum_growth S n h (fun _ => 1)
  simp only [one_mul] at this
  rw [this]
  simp [Fintype.card_perm]

lemma mean_eq (h : ∀ w, dist S w ≤ n) : mean S = (∑ w, (dist S w : ℝ)) / n.factorial := by
  unfold mean
  rw [total_eq S h, sum_growth S n h (fun d => (d : ℝ))]

end Stats

/-! Down.cyc+I: the generators and the longest increasing subsequence -/

/-- The generators Down.cyc+I: the down cycles `(i, i+1, ..., j)` for `0 ≤ i < j < n`
(CayleyPy `down_cycles`) together with their inverses. -/
def downIGens (n : ℕ) : Set (Perm (Fin n)) :=
  {g | ∃ i j, i < j ∧ j < n ∧ (g = cyc n i j ∨ g = (cyc n i j)⁻¹)}

/-- `IncOn w s`: the entries of the array `w` at the positions in `s` increase from left to
right. -/
def IncOn {n : ℕ} (w : Perm (Fin n)) (s : Finset (Fin n)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x < y → w x < w y

instance {n : ℕ} (w : Perm (Fin n)) (s : Finset (Fin n)) : Decidable (IncOn w s) := by
  unfold IncOn; infer_instance

/-- The length of a longest increasing subsequence of the array `w`. -/
def lis {n : ℕ} (w : Perm (Fin n)) : ℕ :=
  ((univ : Finset (Finset (Fin n))).filter (fun s => IncOn w s)).sup card

/-! The lower bound `dist ≥ n - lis` -/

section Metric

variable {n : ℕ}

lemma incOn_subset {w : Perm (Fin n)} {s t : Finset (Fin n)} (h : t ⊆ s) (hs : IncOn w s) :
    IncOn w t := by
  intro x hx y hy hxy
  exact hs x (h hx) y (h hy) hxy

lemma le_lis {w : Perm (Fin n)} {s : Finset (Fin n)} (h : IncOn w s) : s.card ≤ lis w := by
  unfold lis
  exact Finset.le_sup (f := card) (mem_filter.2 ⟨mem_univ _, h⟩)

lemma exists_lis (w : Perm (Fin n)) : ∃ s, IncOn w s ∧ s.card = lis w := by
  have h0 : IncOn w ∅ := by
    intro x hx
    simp at hx
  have hne : ((univ : Finset (Finset (Fin n))).filter (fun s => IncOn w s)).Nonempty :=
    ⟨∅, mem_filter.2 ⟨mem_univ _, h0⟩⟩
  obtain ⟨s, hs, heq⟩ := Finset.exists_mem_eq_sup _ hne card
  exact ⟨s, (mem_filter.1 hs).2, by unfold lis; rw [heq]⟩

lemma lis_le (w : Perm (Fin n)) : lis w ≤ n := by
  obtain ⟨s, _, hcard⟩ := exists_lis w
  rw [← hcard]
  calc s.card ≤ (univ : Finset (Fin n)).card := card_le_univ s
    _ = n := by simp

lemma lis_one : lis (1 : Perm (Fin n)) = n := by
  apply le_antisymm (lis_le 1)
  have h : IncOn (1 : Perm (Fin n)) univ := by
    intro x _ y _ hxy
    simpa using hxy
  have := le_lis h
  simpa using this

/-- If `g` reflects the order of positions away from one position `p`, then `w ↦ w * g`
shortens a longest increasing subsequence by at most one. -/
lemma lis_mul_le_of_reflect (v g : Perm (Fin n)) (p : Fin n)
    (hg : ∀ x y : Fin n, x ≠ p → y ≠ p → g x < g y → x < y) : lis (v * g) ≤ lis v + 1 := by
  obtain ⟨s, hs, hcard⟩ := exists_lis (v * g)
  have ht : IncOn v ((s.erase p).image g) := by
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
    have hxy := hg x y (ne_of_mem_erase hx) (ne_of_mem_erase hy) hab
    exact hs x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy
  have h1 := le_lis ht
  rw [card_image_of_injective _ g.injective] at h1
  have h2 := pred_card_le_card_erase (s := s) (a := p)
  omega

/-- A generator of Down.cyc+I moves one entry and keeps the relative order of the others, so
it shortens a longest increasing subsequence by at most one. -/
lemma lis_mul_le (v g : Perm (Fin n)) (hg : g ∈ downIGens n) : lis (v * g) ≤ lis v + 1 := by
  obtain ⟨i, j, hij, hjn, h | h⟩ := hg
  · subst h
    apply lis_mul_le_of_reflect v (cyc n i j) ⟨j, hjn⟩
    intro x y hx hy hxy
    have hx' : x.val ≠ j := fun e => hx (Fin.ext e)
    have hy' : y.val ≠ j := fun e => hy (Fin.ext e)
    exact cyc_lt_imp hij.le hjn hy' hx' hxy
  · subst h
    apply lis_mul_le_of_reflect v (cyc n i j)⁻¹ ⟨i, by omega⟩
    intro x y hx hy hxy
    have hy' : y.val ≠ i := fun e => hy (Fin.ext e)
    exact cyc_symm_lt_imp hij.le hjn hy' hxy

/-- The generator set Down.cyc+I is closed under inverses. -/
lemma downIGens_inv_mem {g : Perm (Fin n)} (hg : g ∈ downIGens n) : g⁻¹ ∈ downIGens n := by
  obtain ⟨i, j, hij, hjn, h | h⟩ := hg
  · exact ⟨i, j, hij, hjn, Or.inr (by rw [h])⟩
  · exact ⟨i, j, hij, hjn, Or.inl (by rw [h, inv_inv])⟩

/-- One generator of Down.cyc+I lengthens a longest increasing subsequence by at most one. -/
lemma lis_le_lis_mul_add_one (v g : Perm (Fin n)) (hg : g ∈ downIGens n) :
    lis v ≤ lis (v * g) + 1 := by
  have h := lis_mul_le (v * g) g⁻¹ (downIGens_inv_mem hg)
  rwa [mul_inv_cancel_right] at h

lemma downGens_subset : downGens n ⊆ downIGens n := by
  rintro g ⟨i, j, hij, hjn, rfl⟩
  exact ⟨i, j, hij, hjn, Or.inl rfl⟩

lemma reachIn_mono {S T : Set (Perm (Fin n))} (h : S ⊆ T) :
    ∀ {k : ℕ} {w : Perm (Fin n)}, ReachIn S k w → ReachIn T k w := by
  intro k
  induction k with
  | zero =>
    intro w hw
    exact hw
  | succ k ih =>
    rintro w ⟨v, hv, g, hg, hw⟩
    exact ⟨v, ih hv, g, h hg, hw⟩

lemma down_reach (w : Perm (Fin n)) : ∃ k, ReachIn (downGens n) k w := by
  obtain ⟨k, _, hk⟩ :=
    reach_of_descent records n (fun _ h => records_eq_n h) down_step_up records_le w
  exact ⟨k, hk⟩

/-- Every state is within distance `n` (already through the down cycles alone). -/
lemma downI_dist_le (w : Perm (Fin n)) : dist (downIGens n) w ≤ n := by
  obtain ⟨k, hk, hr⟩ :=
    reach_of_descent records n (fun _ h => records_eq_n h) down_step_up records_le w
  exact (dist_le (reachIn_mono downGens_subset hr)).trans (hk.trans (Nat.sub_le _ _))

/-- Down.cyc+I, the lower bound: the distance is at least `n - lis w`. -/
theorem downI_dist_ge (w : Perm (Fin n)) : n - lis w ≤ dist (downIGens n) w := by
  obtain ⟨k, hk⟩ := down_reach w
  have hr := reachIn_dist ⟨k, reachIn_mono downGens_subset hk⟩
  have h := reachIn_potential lis lis_le_lis_mul_add_one hr
  rw [lis_one] at h
  omega

end Metric

/-! The exact metric (the Ulam distance) -/

section Exact

variable {n : ℕ}

lemma lis_eq_n {w : Perm (Fin n)} (h : lis w = n) : w = 1 := by
  obtain ⟨s, hs, hcard⟩ := exists_lis w
  have hu : s = univ := eq_univ_of_card s (by rw [hcard, h, Fintype.card_fin])
  apply perm_eq_one_of_strictMono
  intro x y hxy
  exact hs x (by rw [hu]; exact mem_univ x) y (by rw [hu]; exact mem_univ y) hxy

/-- The entry at a position `p` off the increasing set `s` is smaller than some entry of `s`
to its right: moving it to just after the last entry of `s` below it gives a longer increasing
subsequence. -/
lemma downI_step_up_left (w : Perm (Fin n)) (s : Finset (Fin n)) (hs : IncOn w s) (p : Fin n)
    (hp : p ∉ s) (hA : ∃ q ∈ s, w q < w p ∧ p < q) :
    ∃ v, ∃ g ∈ downIGens n, w = v * g ∧ s.card < lis v := by
  have hne : (s.filter (fun y => w y < w p)).Nonempty := by
    obtain ⟨q, hq, hqw, _⟩ := hA
    exact ⟨q, mem_filter.2 ⟨hq, hqw⟩⟩
  obtain ⟨q, hqmem, hqmax⟩ : ∃ q ∈ s.filter (fun y => w y < w p),
      ∀ y ∈ s.filter (fun y => w y < w p), y ≤ q :=
    ⟨_, max'_mem _ hne, fun y hy => le_max' _ y hy⟩
  have hqs : q ∈ s := (mem_filter.1 hqmem).1
  have hqw : w q < w p := (mem_filter.1 hqmem).2
  have hqmax' : ∀ y ∈ s, w y < w p → y ≤ q := fun y hy hyw => hqmax y (mem_filter.2 ⟨hy, hyw⟩)
  have hpq : p < q := by
    obtain ⟨q0, hq0, hq0w, hpq0⟩ := hA
    exact lt_of_lt_of_le hpq0 (hqmax' q0 hq0 hq0w)
  have hpqv : p.val < q.val := hpq
  have hqn : q.val < n := q.isLt
  obtain ⟨c, hc⟩ : ∃ c, c = cyc n p.val q.val := ⟨_, rfl⟩
  have hcval : ∀ y : Fin n, (c y).val = cycNat p.val q.val y.val := by
    intro y; rw [hc]; exact cyc_val hpqv.le hqn y
  have hcinv : ∀ y : Fin n, (c⁻¹ y).val = cycNatInv p.val q.val y.val := by
    intro y; rw [hc]; exact cyc_symm_val hpqv.le hqn y
  have hcq : c q = p := Fin.ext (by rw [hcval]; unfold cycNat; split_ifs <;> omega)
  have hsp : ∀ y ∈ s, y ≠ p := fun y hy e => hp (by rw [← e]; exact hy)
  have hkey : ∀ y ∈ s, (c⁻¹ y < q ↔ w y < w p) := by
    intro y hy
    have hyp' : y.val ≠ p.val := fun e => hsp y hy (Fin.ext e)
    constructor
    · intro hlt
      by_contra hc'
      have hne' : w y ≠ w p := fun e => hsp y hy (w.injective e)
      have hgt : w p < w y := lt_of_le_of_ne (not_lt.1 hc') hne'.symm
      have hqy : q < y := by
        rcases lt_trichotomy q y with h1 | h1 | h1
        · exact h1
        · exact absurd hqw (by rw [h1]; exact not_lt.2 hgt.le)
        · exact absurd (hs y hy q hqs h1) (not_lt.2 (hqw.trans hgt).le)
      rw [Fin.lt_def, hcinv] at hlt
      rw [Fin.lt_def] at hqy
      unfold cycNatInv at hlt; split_ifs at hlt <;> omega
    · intro hlt
      have hyq := hqmax' y hy hlt
      rw [Fin.lt_def, hcinv]
      rw [Fin.le_def] at hyq
      unfold cycNatInv; split_ifs <;> omega
  refine ⟨w * c, c⁻¹, ⟨p.val, q.val, hpqv, hqn, Or.inr (by rw [hc])⟩,
    (mul_inv_cancel_right w c).symm, ?_⟩
  have hval : ∀ y, (w * c) (c⁻¹ y) = w y := fun y => by
    simp only [Perm.mul_apply, perm_apply_inv]
  have hvq : (w * c) q = w p := by simp only [Perm.mul_apply, hcq]
  have hqT : q ∉ s.image ⇑(c⁻¹) := by
    intro h
    obtain ⟨y, hy, hyq⟩ := mem_image.1 h
    have hyp : y = p := by
      calc y = c (c⁻¹ y) := (perm_apply_inv c y).symm
        _ = c q := by rw [hyq]
        _ = p := hcq
    exact hsp y hy hyp
  have hT : IncOn (w * c) (insert q (s.image ⇑(c⁻¹))) := by
    intro a ha b hb hab
    rcases mem_insert.1 ha with ha' | ha'
    · rw [ha'] at hab ⊢
      rcases mem_insert.1 hb with hb' | hb'
      · rw [hb'] at hab
        exact absurd hab (lt_irrefl _)
      · obtain ⟨z, hz, rfl⟩ := mem_image.1 hb'
        rw [hvq, hval]
        have h1 : ¬ w z < w p := fun h' => absurd ((hkey z hz).2 h') (not_lt.2 hab.le)
        have hne' : w z ≠ w p := fun e => hsp z hz (w.injective e)
        exact lt_of_le_of_ne (not_lt.1 h1) hne'.symm
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 ha'
      rcases mem_insert.1 hb with hb' | hb'
      · rw [hb'] at hab ⊢
        rw [hvq, hval]
        exact (hkey y hy).1 hab
      · obtain ⟨z, hz, rfl⟩ := mem_image.1 hb'
        rw [hval, hval]
        have hz' : z.val ≠ p.val := fun e => hsp z hz (Fin.ext e)
        exact hs y hy z hz (cyc_symm_lt_imp hpqv.le hqn hz' (by rw [← hc]; exact hab))
  have h1 := le_lis hT
  rw [card_insert_of_notMem hqT, card_image_of_injective _ (c⁻¹).injective] at h1
  omega

/-- The entry at a position `p` off the increasing set `s` is larger than some entry of `s`
to its left: moving it to the place of the first entry of `s` above it gives a longer
increasing subsequence. -/
lemma downI_step_up_right (w : Perm (Fin n)) (s : Finset (Fin n)) (hs : IncOn w s) (p : Fin n)
    (hp : p ∉ s) (hB : ∃ r ∈ s, w p < w r ∧ r < p) :
    ∃ v, ∃ g ∈ downIGens n, w = v * g ∧ s.card < lis v := by
  have hne : (s.filter (fun y => w p < w y)).Nonempty := by
    obtain ⟨r, hr, hrw, _⟩ := hB
    exact ⟨r, mem_filter.2 ⟨hr, hrw⟩⟩
  obtain ⟨r, hrmem, hrmin⟩ : ∃ r ∈ s.filter (fun y => w p < w y),
      ∀ y ∈ s.filter (fun y => w p < w y), r ≤ y :=
    ⟨_, min'_mem _ hne, fun y hy => min'_le _ y hy⟩
  have hrs : r ∈ s := (mem_filter.1 hrmem).1
  have hrw : w p < w r := (mem_filter.1 hrmem).2
  have hrmin' : ∀ y ∈ s, w p < w y → r ≤ y := fun y hy hyw => hrmin y (mem_filter.2 ⟨hy, hyw⟩)
  have hrp : r < p := by
    obtain ⟨r0, hr0, hr0w, hr0p⟩ := hB
    exact lt_of_le_of_lt (hrmin' r0 hr0 hr0w) hr0p
  have hrpv : r.val < p.val := hrp
  have hpn : p.val < n := p.isLt
  obtain ⟨c, hc⟩ : ∃ c, c = cyc n r.val p.val := ⟨_, rfl⟩
  have hcval : ∀ y : Fin n, (c y).val = cycNat r.val p.val y.val := by
    intro y; rw [hc]; exact cyc_val hrpv.le hpn y
  have hcp : c p = r := Fin.ext (by rw [hcval]; unfold cycNat; split_ifs <;> omega)
  have hsp : ∀ y ∈ s, y ≠ p := fun y hy e => hp (by rw [← e]; exact hy)
  have hkey : ∀ y ∈ s, (c y < r ↔ w y < w p) := by
    intro y hy
    have hyp' : y.val ≠ p.val := fun e => hsp y hy (Fin.ext e)
    constructor
    · intro hlt
      by_contra hc'
      have hne' : w y ≠ w p := fun e => hsp y hy (w.injective e)
      have hgt : w p < w y := lt_of_le_of_ne (not_lt.1 hc') hne'.symm
      have hry := hrmin' y hy hgt
      rw [Fin.lt_def, hcval] at hlt
      rw [Fin.le_def] at hry
      unfold cycNat at hlt; split_ifs at hlt <;> omega
    · intro hlt
      have hyr : y < r := by
        rcases lt_trichotomy y r with h1 | h1 | h1
        · exact h1
        · exact absurd hrw (by rw [← h1]; exact not_lt.2 hlt.le)
        · exact absurd (hs r hrs y hy h1) (not_lt.2 (hlt.trans hrw).le)
      rw [Fin.lt_def, hcval]
      rw [Fin.lt_def] at hyr
      unfold cycNat; split_ifs <;> omega
  refine ⟨w * c⁻¹, c, ⟨r.val, p.val, hrpv, hpn, Or.inl hc⟩,
    (inv_mul_cancel_right w c).symm, ?_⟩
  have hval : ∀ y, (w * c⁻¹) (c y) = w y := fun y => by
    simp only [Perm.mul_apply, perm_inv_apply]
  have hvr : (w * c⁻¹) r = w p := by rw [← hcp]; exact hval p
  have hrT : r ∉ s.image ⇑c := by
    intro h
    obtain ⟨y, hy, hyr⟩ := mem_image.1 h
    have hyp : y = p := c.injective (by rw [hyr, hcp])
    exact hsp y hy hyp
  have hT : IncOn (w * c⁻¹) (insert r (s.image ⇑c)) := by
    intro a ha b hb hab
    rcases mem_insert.1 ha with ha' | ha'
    · rw [ha'] at hab ⊢
      rcases mem_insert.1 hb with hb' | hb'
      · rw [hb'] at hab
        exact absurd hab (lt_irrefl _)
      · obtain ⟨z, hz, rfl⟩ := mem_image.1 hb'
        rw [hvr, hval]
        have h1 : ¬ w z < w p := fun h' => absurd ((hkey z hz).2 h') (not_lt.2 hab.le)
        have hne' : w z ≠ w p := fun e => hsp z hz (w.injective e)
        exact lt_of_le_of_ne (not_lt.1 h1) hne'.symm
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 ha'
      rcases mem_insert.1 hb with hb' | hb'
      · rw [hb'] at hab ⊢
        rw [hvr, hval]
        exact (hkey y hy).1 hab
      · obtain ⟨z, hz, rfl⟩ := mem_image.1 hb'
        rw [hval, hval]
        have hy' : y.val ≠ p.val := fun e => hsp y hy (Fin.ext e)
        have hz' : z.val ≠ p.val := fun e => hsp z hz (Fin.ext e)
        exact hs y hy z hz (cyc_lt_imp hrpv.le hpn hz' hy' (by rw [← hc]; exact hab))
  have h1 := le_lis hT
  rw [card_insert_of_notMem hrT, card_image_of_injective _ c.injective] at h1
  omega

/-- If `w` is not the identity, one generator comes from a state with a longer increasing
subsequence: move an entry that is not on a longest increasing subsequence to its place in it. -/
lemma downI_step_up (w : Perm (Fin n)) (hw : lis w < n) :
    ∃ v, ∃ g ∈ downIGens n, w = v * g ∧ lis w < lis v := by
  obtain ⟨s, hs, hcard⟩ := exists_lis w
  obtain ⟨p, hp⟩ : ∃ p, p ∉ s := by
    by_contra hc
    push Not at hc
    have hu : s = univ := eq_univ_of_forall hc
    rw [hu, card_univ, Fintype.card_fin] at hcard
    omega
  rw [← hcard]
  by_cases hA : ∃ q ∈ s, w q < w p ∧ p < q
  · exact downI_step_up_left w s hs p hp hA
  by_cases hB : ∃ r ∈ s, w p < w r ∧ r < p
  · exact downI_step_up_right w s hs p hp hB
  exfalso
  have hsp : ∀ y ∈ s, w y ≠ w p := fun y hy e => hp (by rw [← w.injective e]; exact hy)
  have hT : IncOn w (insert p s) := by
    intro a ha b hb hab
    rcases mem_insert.1 ha with ha' | ha'
    · rw [ha'] at hab ⊢
      rcases mem_insert.1 hb with hb' | hb'
      · rw [hb'] at hab
        exact absurd hab (lt_irrefl _)
      · rcases lt_or_gt_of_ne (hsp b hb') with h | h
        · exact absurd ⟨b, hb', h, hab⟩ hA
        · exact h
    · rcases mem_insert.1 hb with hb' | hb'
      · rw [hb'] at hab ⊢
        rcases lt_or_gt_of_ne (hsp a ha') with h | h
        · exact h
        · exact absurd ⟨a, ha', h, hab⟩ hB
      · exact hs a ha' b hb' hab
  have h1 := le_lis hT
  rw [card_insert_of_notMem hp] at h1
  omega

/-- Down.cyc+I, the exact metric: the distance of `w` from the identity is `n - lis w`, the
Ulam distance. -/
theorem downI_dist (w : Perm (Fin n)) : dist (downIGens n) w = n - lis w := by
  exact dist_eq_of_potential lis n lis_one (fun _ h => lis_eq_n h) downI_step_up lis_le
    lis_le_lis_mul_add_one w

/-- Down.cyc+I, layer sizes: the layer `d ≤ n` is the set of arrays with a longest increasing
subsequence of length `n - d`. -/
theorem downI_growth {d : ℕ} (hd : d ≤ n) :
    growth (downIGens n) d = (univ.filter (fun w : Perm (Fin n) => lis w = n - d)).card := by
  rw [growth_eq_card]
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and, downI_dist]
  have := lis_le w
  omega

lemma one_le_lis (hn : 1 ≤ n) (w : Perm (Fin n)) : 1 ≤ lis w := by
  have h0 : IncOn w {(⟨0, hn⟩ : Fin n)} := by
    intro x hx y hy hxy
    rw [Finset.mem_singleton] at hx hy
    rw [hx, hy] at hxy
    exact absurd hxy (lt_irrefl _)
  simpa using le_lis h0

lemma lis_revPerm : lis (Fin.revPerm : Perm (Fin n)) ≤ 1 := by
  obtain ⟨s, hs, hc⟩ := exists_lis (Fin.revPerm : Perm (Fin n))
  rw [← hc, Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  rcases lt_or_gt_of_ne hab with h | h
  · have h1 := hs a ha b hb h
    rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev] at h1
    exact lt_asymm h h1
  · have h1 := hs b hb a ha h
    rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev] at h1
    exact lt_asymm h h1

/-- Down.cyc+I, the Diameter cell `n - 1`: every distance is at most `n - 1`, and the reversed
array is at distance `n - 1`. -/
theorem downI_diameter (hn : 1 ≤ n) :
    (∀ w : Perm (Fin n), dist (downIGens n) w ≤ n - 1) ∧
      dist (downIGens n) (Fin.revPerm : Perm (Fin n)) = n - 1 := by
  refine ⟨fun w => ?_, ?_⟩
  · rw [downI_dist]
    have := one_le_lis hn w
    omega
  · rw [downI_dist]
    have h1 := lis_revPerm (n := n)
    have h2 := one_le_lis hn (Fin.revPerm : Perm (Fin n))
    omega

end Exact

/-! Counting arrays with a long increasing subsequence -/

section Count

variable {n : ℕ}

/-- A permutation of the positions in `s` that keeps an array increasing on `s` is the
identity. -/
lemma perm_subtype_eq_one {w : Perm (Fin n)} {s : Finset (Fin n)} (ρ : Perm {x // x ∈ s})
    (hw : IncOn w s) (hw' : IncOn (w * Perm.ofSubtype ρ) s) : ρ = 1 := by
  have h : StrictMono ρ := by
    intro x y hxy
    have h1 := hw' x.val x.2 y.val y.2 hxy
    simp only [Perm.mul_apply, Perm.ofSubtype_apply_coe] at h1
    by_contra hc
    rcases eq_or_lt_of_le (not_lt.1 hc) with he | hlt
    · rw [he] at h1
      exact lt_irrefl _ h1
    · exact lt_asymm h1 (hw _ (ρ y).2 _ (ρ x).2 hlt)
  have h2 : StrictMono (ρ⁻¹ : Perm {x // x ∈ s}) := by
    intro x y hxy
    by_contra hc
    have := h.monotone (not_lt.1 hc)
    simp only [perm_apply_inv] at this
    exact absurd hxy (not_lt.2 this)
  ext k
  have a1 : k ≤ ρ k := h.id_le k
  have a2 : ρ k ≤ ρ⁻¹ (ρ k) := h2.id_le (ρ k)
  simp only [perm_inv_apply] at a2
  rw [le_antisymm a2 a1]
  rfl

/-- For a fixed set `s` of positions, at most `n! / |s|!` arrays increase on `s`. -/
lemma card_incOn_mul_le (s : Finset (Fin n)) :
    (univ.filter (fun w : Perm (Fin n) => IncOn w s)).card * s.card.factorial ≤
      n.factorial := by
  let f : Perm {x // x ∈ s} × {w : Perm (Fin n) // IncOn w s} → Perm (Fin n) :=
    fun p => p.2.val * Perm.ofSubtype p.1
  have hf : Function.Injective f := by
    rintro ⟨σ1, w1, h1⟩ ⟨σ2, w2, h2⟩ he
    simp only [f] at he
    have hw : w1 = w2 * Perm.ofSubtype (σ2 * σ1⁻¹) := by
      rw [map_mul, map_inv, ← mul_assoc, ← he, mul_inv_cancel_right]
    have hρ : σ2 * σ1⁻¹ = 1 := perm_subtype_eq_one _ h2 (hw ▸ h1)
    have hσ : σ2 = σ1 := mul_inv_eq_one.1 hρ
    subst hσ
    have : w1 = w2 := by rw [hw, mul_inv_cancel, map_one, mul_one]
    subst this
    rfl
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_coe,
    Fintype.card_subtype, Fintype.card_fin] at hc
  rw [mul_comm]
  exact hc

/-- At most `C(n, K) n! / K!` arrays have an increasing subsequence of length `K`. -/
lemma card_lis_ge_mul_le (K : ℕ) :
    (univ.filter (fun w : Perm (Fin n) => K ≤ lis w)).card * K.factorial ≤
      n.choose K * n.factorial := by
  have hsub : univ.filter (fun w : Perm (Fin n) => K ≤ lis w) ⊆
      (powersetCard K (univ : Finset (Fin n))).biUnion
        (fun s => univ.filter (fun w : Perm (Fin n) => IncOn w s)) := by
    intro w hw
    have hK : K ≤ lis w := (mem_filter.1 hw).2
    obtain ⟨s, hs, hsc⟩ := exists_lis w
    obtain ⟨t, hts, htc⟩ := exists_subset_card_eq (s := s) (n := K) (by omega)
    apply mem_biUnion.2
    refine ⟨t, mem_powersetCard.2 ⟨subset_univ t, htc⟩, ?_⟩
    exact mem_filter.2 ⟨mem_univ w, incOn_subset hts hs⟩
  have h1 := card_le_card hsub
  have h2 := card_biUnion_le (s := powersetCard K (univ : Finset (Fin n)))
    (t := fun s => univ.filter (fun w : Perm (Fin n) => IncOn w s))
  have h3 : (∑ s ∈ powersetCard K (univ : Finset (Fin n)),
      (univ.filter (fun w : Perm (Fin n) => IncOn w s)).card) * K.factorial ≤
      ∑ _s ∈ powersetCard K (univ : Finset (Fin n)), n.factorial := by
    rw [sum_mul]
    apply sum_le_sum
    intro s hs
    have := card_incOn_mul_le s
    rw [(mem_powersetCard.1 hs).2] at this
    exact this
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul] at h3
  calc _ ≤ (∑ s ∈ powersetCard K (univ : Finset (Fin n)),
      (univ.filter (fun w : Perm (Fin n) => IncOn w s)).card) * K.factorial :=
        Nat.mul_le_mul_right _ (h1.trans h2)
    _ ≤ _ := h3

end Count

/-! The expected length of a longest increasing subsequence and the mean -/

section Analysis

lemma sum_lis_le (n K : ℕ) :
    (∑ w : Perm (Fin n), (lis w : ℝ)) ≤
      K * n.factorial + n * (univ.filter (fun w : Perm (Fin n) => K ≤ lis w)).card := by
  have h : ∀ w : Perm (Fin n), (lis w : ℝ) ≤ K + n * (if K ≤ lis w then (1 : ℝ) else 0) := by
    intro w
    have := lis_le w
    split_ifs with hK
    · have : (lis w : ℝ) ≤ n := by exact_mod_cast this
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      linarith
    · have : lis w < K := by omega
      have : (lis w : ℝ) ≤ K := by exact_mod_cast this.le
      linarith
  calc (∑ w : Perm (Fin n), (lis w : ℝ))
      ≤ ∑ w : Perm (Fin n), ((K : ℝ) + n * (if K ≤ lis w then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum (fun w _ => h w)
    _ = K * n.factorial + n * (univ.filter (fun w : Perm (Fin n) => K ≤ lis w)).card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
        simp [Fintype.card_perm]
        ring

lemma pow_le_three_pow_mul_factorial (K : ℕ) : (K : ℝ) ^ K ≤ 3 ^ K * K.factorial := by
  have h1 := Real.pow_div_factorial_le_exp (K : ℝ) (Nat.cast_nonneg K) K
  have hf : (0 : ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
  have h2 : Real.exp K ≤ 3 ^ K := by
    have : Real.exp (K : ℝ) = (Real.exp 1) ^ K := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [this]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) K
  rw [div_le_iff₀ hf] at h1
  calc (K : ℝ) ^ K ≤ Real.exp K * K.factorial := h1
    _ ≤ 3 ^ K * K.factorial := by gcongr

lemma choose_mul_le (n : ℕ) :
    (n : ℝ) * n.choose (6 * (Nat.sqrt n + 1)) ≤ (6 * (Nat.sqrt n + 1)).factorial := by
  set m := Nat.sqrt n with hm
  set K := 6 * (m + 1) with hK
  have hf : (0 : ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
  by_cases hnK : n < K
  · rw [Nat.choose_eq_zero_of_lt hnK]; simp
  rw [not_lt] at hnK
  have hlt : n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt n
  have hc := Nat.choose_le_pow_div (α := ℝ) K n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h4 : (n : ℝ) ≤ 4 ^ K := by
    have h2 : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
    have h3 : (m + 1) * (m + 1) ≤ 4 ^ K := by
      calc (m + 1) * (m + 1) ≤ 2 ^ (m + 1) * 2 ^ (m + 1) := Nat.mul_le_mul h2.le h2.le
        _ = 4 ^ (m + 1) := by rw [← mul_pow]; norm_num
        _ ≤ 4 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast (hlt.le.trans h3)
  have hKK : (4 : ℝ) * n ≤ (K : ℝ) ^ 2 / 9 := by
    have : (n : ℝ) < ((m : ℝ) + 1) * ((m : ℝ) + 1) := by exact_mod_cast hlt
    have hK' : (K : ℝ) = 6 * ((m : ℝ) + 1) := by rw [hK]; push_cast; ring
    rw [hK']; nlinarith
  have hfac := pow_le_three_pow_mul_factorial K
  have hfac2 : ((K : ℝ) ^ 2 / 9) ^ K ≤ (K.factorial : ℝ) ^ 2 := by
    have h3 : (0 : ℝ) < 3 ^ K := by positivity
    have : ((K : ℝ) ^ K / 3 ^ K) ≤ K.factorial := by
      rw [div_le_iff₀ h3]; linarith
    have h0 : (0 : ℝ) ≤ (K : ℝ) ^ K / 3 ^ K := by positivity
    calc ((K : ℝ) ^ 2 / 9) ^ K = ((K : ℝ) ^ K / 3 ^ K) ^ 2 := by
          have e : (K : ℝ) ^ 2 / 9 = ((K : ℝ) / 3) ^ 2 := by ring
          rw [e, ← pow_mul, mul_comm, pow_mul, div_pow]
      _ ≤ (K.factorial : ℝ) ^ 2 := pow_le_pow_left₀ h0 this 2
  have hmain : (n : ℝ) * (n : ℝ) ^ K ≤ (K.factorial : ℝ) ^ 2 := by
    calc (n : ℝ) * (n : ℝ) ^ K ≤ 4 ^ K * (n : ℝ) ^ K := by gcongr
      _ = (4 * (n : ℝ)) ^ K := by rw [mul_pow]
      _ ≤ ((K : ℝ) ^ 2 / 9) ^ K := pow_le_pow_left₀ (by positivity) hKK K
      _ ≤ _ := hfac2
  calc (n : ℝ) * n.choose K ≤ n * ((n : ℝ) ^ K / K.factorial) := by gcongr
    _ = (n * (n : ℝ) ^ K) / K.factorial := by ring
    _ ≤ (K.factorial : ℝ) ^ 2 / K.factorial := by gcongr
    _ = K.factorial := by field_simp

/-- The expected length of a longest increasing subsequence of a uniform random permutation of
`n` points is at most `6 ⌊√n⌋ + 7`. -/
theorem expected_lis_le (n : ℕ) :
    (∑ w : Perm (Fin n), (lis w : ℝ)) / n.factorial ≤ 6 * (Nat.sqrt n : ℝ) + 7 := by
  set m := Nat.sqrt n with hm
  set K := 6 * (m + 1) with hK
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hKf : (0 : ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
  have h1 := sum_lis_le n K
  have h2 : ((univ.filter (fun w : Perm (Fin n) => K ≤ lis w)).card : ℝ) * K.factorial ≤
      n.choose K * n.factorial := by exact_mod_cast card_lis_ge_mul_le (n := n) K
  have h3 := choose_mul_le n
  have h4 : (n : ℝ) * (univ.filter (fun w : Perm (Fin n) => K ≤ lis w)).card ≤ n.factorial := by
    have h5 : (n : ℝ) * (univ.filter (fun w : Perm (Fin n) => K ≤ lis w)).card * K.factorial ≤
        K.factorial * n.factorial := by
      calc (n : ℝ) * (univ.filter (fun w : Perm (Fin n) => K ≤ lis w)).card * K.factorial
          = n * (((univ.filter (fun w : Perm (Fin n) => K ≤ lis w)).card : ℝ) * K.factorial) := by
            ring
        _ ≤ n * (n.choose K * n.factorial) := by gcongr
        _ = (n * n.choose K) * n.factorial := by ring
        _ ≤ K.factorial * n.factorial := by gcongr
    nlinarith
  rw [div_le_iff₀ hf]
  have hK' : (K : ℝ) = 6 * (m : ℝ) + 6 := by rw [hK]; push_cast; ring
  nlinarith

/-- Down.cyc+I: the mean is at least `n - 6 ⌊√n⌋ - 7`. -/
theorem downI_mean_ge (n : ℕ) : (n : ℝ) - (6 * (Nat.sqrt n : ℝ) + 7) ≤ mean (downIGens n) := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [mean_eq (downIGens n) downI_dist_le]
  have h1 := expected_lis_le n
  rw [div_le_iff₀ hf] at h1
  have h2 : ∀ w : Perm (Fin n), (n : ℝ) - lis w ≤ dist (downIGens n) w := by
    intro w
    have := downI_dist_ge w
    have h3 := lis_le w
    have : ((n - lis w : ℕ) : ℝ) ≤ dist (downIGens n) w := by exact_mod_cast this
    rwa [Nat.cast_sub h3] at this
  have h4 : ∑ w : Perm (Fin n), ((n : ℝ) - lis w) ≤ ∑ w : Perm (Fin n), (dist (downIGens n) w : ℝ) :=
    Finset.sum_le_sum (fun w _ => h2 w)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul] at h4
  rw [le_div_iff₀ hf]
  nlinarith

/-- Down.cyc+I: the mean is at most `n`. -/
theorem downI_mean_le (n : ℕ) : mean (downIGens n) ≤ n := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [mean_eq (downIGens n) downI_dist_le, div_le_iff₀ hf]
  calc ∑ w : Perm (Fin n), (dist (downIGens n) w : ℝ) ≤ ∑ w : Perm (Fin n), (n : ℝ) :=
        Finset.sum_le_sum (fun w _ => by exact_mod_cast downI_dist_le w)
    _ = n * n.factorial := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]; ring

/-- Down.cyc+I: `Mean / n ≥ 0.9` for every `n ≥ 10000`. -/
theorem downI_mean_div_ge (n : ℕ) (hn : 10000 ≤ n) : (9 / 10 : ℝ) ≤ mean (downIGens n) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := downI_mean_ge n
  have hm : 100 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
  have hm2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hm' : (100 : ℝ) ≤ Nat.sqrt n := by exact_mod_cast hm
  have hm2' : (Nat.sqrt n : ℝ) * Nat.sqrt n ≤ n := by exact_mod_cast hm2
  rw [le_div_iff₀ hn']
  nlinarith

/-- Down.cyc+I: `Mean / n → 1`. -/
theorem downI_mean_div_tendsto :
    Tendsto (fun n : ℕ => mean (downIGens n) / n) atTop (𝓝 1) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h6 : Tendsto (fun n : ℕ => (6 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have h7 : Tendsto (fun n : ℕ => (7 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h8 : Tendsto (fun n : ℕ => 1 - ((6 : ℝ) / Real.sqrt n + 7 / n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h6.add h7)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h8 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
    have h1 := downI_mean_ge n
    have h2 := Real.nat_sqrt_le_real_sqrt (a := n)
    have e : 1 - ((6 : ℝ) / Real.sqrt n + 7 / n) = ((n : ℝ) - (6 * Real.sqrt n + 7)) / n := by
      have : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn'.le).symm
      field_simp
      nlinarith
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_one hn']
    exact downI_mean_le n

/-- Down.cyc+I: the printed Mean cell `≈ 0.75 n` is wrong for the leading term: `Mean / n` does
not tend to `0.75`. -/
theorem downI_mean_not_tendsto :
    ¬ Tendsto (fun n : ℕ => mean (downIGens n) / n) atTop (𝓝 (3 / 4)) := by
  intro h
  have := tendsto_nhds_unique h downI_mean_div_tendsto
  norm_num at this

end Analysis

end DownCyclesInverseMean
