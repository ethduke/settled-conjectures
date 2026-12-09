import Mathlib

/-!
The Mean cell of the row (0ij) in Table 4 of arXiv 2509.19162v2 (Chervov et al., the CayleyPy
growth paper), table tab:long1, Summary of properties of Cayley graphs.

The printed row (cells in order Generators, Group, Diameter, PDF, F-la, Mean, Mode, ...; a
diamond marks a conjecture of the CayleyPy project):
    (0ij) | A_n | floor(3(n-1)/4) | ? | ? | approx 0.55n (diamond) | approx Mean (diamond) | ...

The text before the table says that the fits are obtained for small values of n and can be
considered as conjectures for large values, and that the fits are expected to give
approximations to the leading terms.

Definitions in the CayleyPy library (cayleypy/graphs_lib.py, function three_cycles_0ij): the
generators are the 3-cycles (0 i j) for all ordered pairs of distinct nonzero i, j, that is, all
3-cycles that move the point 0; a generator acts by new[k] = old[perm[k]]; the growth is the list
of BFS layer sizes from the central state [0, 1, ..., n-1]. The generators are even, so the graph
is a Cayley graph of the alternating group A_n, and the Mean is taken over its n!/2 vertices.

Setting here. A state is a permutation `w` of `Fin n`, read as the array `k ↦ w k`; applying a
generator `g` gives `w * g`. `zeroijGens n` is the set of 3-cycles moving the point `0`.
`ReachIn S k w` says that `w` is reached from the identity by a word of `k` generators,
`dist S w` is the least such `k`, `growth S d` is the number of states reached by a word of
length `d` and by no shorter word (so the odd permutations, which are not reached, are in no
layer), and `mean S` is the mean of the growth distribution, as a real number. The sums in
`mean` run over `d ≤ n`; `zeroij_growth_eq_zero` shows that no layer is left out.

Results (all proved).
* `zeroij_reach`, `reach_iff`: exactly the even permutations are reached.
* `mean_eq`: the mean is the sum of the distances of the even permutations divided by `n!/2`.
* `zeroij_dist_le`: for an even `w`, `2 dist w ≤ m + c - 2 [w 0 ≠ 0]`, where `m` is the number of
  moved points and `c` is the number of nontrivial cycles of `w`.
* `zeroij_dist_ge`: `2 dist w` is at least the number of moved points other than `0`.
* `sum_cyc`: the total number of cycles of all permutations of `n` points is `n! H_n`
  (`H_n` the harmonic number, Mathlib `harmonic`).
* `zeroij_mean_le`, `zeroij_mean_ge`: `(n - 1)/2 - H_n ≤ Mean ≤ n/2 - 1 + H_n` for `n ≥ 2`.
* `zeroij_mean_div_le`: `Mean / n ≤ 0.54` for every `n ≥ 130`.
* `zeroij_mean_div_tendsto`: `Mean / n → 1/2`; hence `zeroij_mean_not_tendsto`: `Mean / n` does
  not tend to `0.55`. The printed cell `≈ 0.55 n` is wrong for the leading term, which is `n/2`.

Not claimed. The exact metric is not proved in Lean (only the two bounds above, which differ by
the number of cycles). It follows from `zeroij_dist_le` and the star graph formula of Akers and
Krishnamurthy, which is not formalized here. Nothing is claimed about the printed cell as a fit on the small values of
`n` where it was obtained, and nothing about the other cells of the row. The slope reading of
the cell is not stated separately: if the increments `Mean(n+1) - Mean(n)` tended to `0.55`,
then `Mean / n` would tend to `0.55` too (Stolz-Cesaro), so it fails as well, but this step is
not formalized. The constant `130` is not sharp.
Not formalized, checked by breadth first search for `n ≤ 10`: the exact distance is
`dist w = (m + c - 2 [w 0 ≠ 0]) / 2` on every even `w`, and
`Mean = 4/3, 109/60, 289/120, 2459/840, 489/140, 10127/2520` for `n = 4, ..., 9`, with
`Mean / n = 0.333, 0.363, 0.401, 0.418, 0.437, 0.447`; the increments of the mean are
`0.48 - 0.59` there, close to the printed `0.55`. Given this exact distance, a sum over cycle types gives
`Mean = (n + H_n - 4 + 2/n)/2 + (-1)^n / (2n(n-1))` (not formalized; checked exactly for `n ≤ 400`),
so `Mean / n` is below `0.507` for every `n`, with maximum `0.5062` at `n = 78`.

Method. Left multiplication of `f` by the transposition `(x, f x)` cuts the point `x` out of
its cycle; this lowers `m + c` by `1`, or by `3` when the cycle of `x` is a transposition
(`step_long`, `step_two`, from Mathlib `IsCycle.swap_mul` and the cycle of `x`). A product of two
such transpositions with a common point is a 3-cycle; `descent` finds, for every even `f ≠ 1`, a
3-cycle through the special point that lowers `m + c - 2 [f 0 ≠ 0]` by at least `2`. This gives
the upper bound on the distance. The lower bound only uses that a generator changes at most two
nonzero points. For the mean, `m ≤ n` and the number of cycles is summed over all permutations
with the insertion bijection `Equiv.Perm.decomposeFin` (`cyc_decompose_zero`,
`cyc_decompose_ne`): inserting the new point into a cycle keeps the number of cycles and making
it a fixed point adds one, so the sum is `n! H_n`; the sum over the even permutations is at most
the sum over all of them, which costs a factor `2` only in the `H_n` term.

Prior work. The graph is the extended alternating group graph EAG_n of Huang and Huang
(J. Algebraic Combin. 2019, arXiv:1711.08944). The star graph (generators the transpositions
`(0 i)`) and its distance formula `m + c - 2 [w 0 ≠ 0]` are due to Akers, Harel and Krishnamurthy
(ICPP 1987) and Akers and Krishnamurthy (IEEE Trans. Comput. 38 (1989), 555-566). A 3-cycle
`(0 i j)` is a product of two star transpositions, so the distance here is at least half the star
distance; with `zeroij_dist_le` it is exactly half the star distance on even permutations. The mean
number of cycles `H_n` is classical, and the average distance of the star graph,
`n + H_n - 4 + 2/n` (checked here by enumeration for `n ≤ 8`), is of the same kind; the leading
term `n/2` of this row follows from it. The distance bounds and the leading term are therefore
not new. The new point is only the comparison with the printed fitted cell.
-/

namespace ZeroIJThreeCyclesMean

open Finset Filter Topology Equiv

/-! Setting: generators, word distance, growth and its statistics -/

/-- The generators of the row `(0ij)`: all 3-cycles that move the point `0`, that is, the cycles
`(0 i j)` with `i`, `j` distinct and nonzero. The set is closed under inverses. -/
def zeroijGens (n : ℕ) : Set (Perm (Fin n)) :=
  {g | g.IsThreeCycle ∧ ∃ h : 0 < n, g ⟨0, h⟩ ≠ ⟨0, h⟩}

/-- `ReachIn S k w`: the state `w` is reached from the identity (the central state
`[0, 1, ..., n-1]`) by a word of exactly `k` generators from `S`. A state is the array
`k ↦ w k`; applying the generator `g` gives the array `k ↦ w (g k)`, the CayleyPy action
`new[k] = old[g[k]]`, which is the product `w * g`. -/
def ReachIn {n : ℕ} (S : Set (Perm (Fin n))) : ℕ → Perm (Fin n) → Prop
  | 0, w => w = 1
  | k + 1, w => ∃ v, ReachIn S k v ∧ ∃ g ∈ S, w = v * g

/-- The word distance of `w` from the identity: the least length of a word reaching `w`
(only meaningful for reachable `w`; it is `0` by convention for unreachable `w`). -/
noncomputable def dist {n : ℕ} (S : Set (Perm (Fin n))) (w : Perm (Fin n)) : ℕ :=
  sInf {k | ReachIn S k w}

/-- The growth: the number of vertices at distance exactly `d` from the identity, that is, the
states reached by a word of length `d` and by no shorter word. Unreachable states (here the odd
permutations) are in no layer. -/
noncomputable def growth {n : ℕ} (S : Set (Perm (Fin n))) (d : ℕ) : ℕ :=
  Set.ncard {w : Perm (Fin n) | ReachIn S d w ∧ ∀ k, ReachIn S k w → d ≤ k}

/-- The number of vertices, as the total mass of the growth sequence. The sums run over
`d ≤ n`; for the row `(0ij)` no layer is left out (`zeroij_growth_eq_zero` below). -/
noncomputable def total {n : ℕ} (S : Set (Perm (Fin n))) : ℝ :=
  ∑ d ∈ range (n + 1), (growth S d : ℝ)

/-- The mean of the growth distribution. -/
noncomputable def mean {n : ℕ} (S : Set (Perm (Fin n))) : ℝ :=
  (∑ d ∈ range (n + 1), (d : ℝ) * growth S d) / total S

section Generic

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Moved points plus nontrivial cycles. -/
def E (f : Perm α) : ℕ := f.support.card + Multiset.card f.cycleType

/-- The correction term: `2` if the special point `o` is moved, else `0`. -/
def dl (o : α) (f : Perm α) : ℕ := if f o = o then 0 else 2

/-- The number of all cycles, fixed points included. -/
def cyc (f : Perm α) : ℕ := Multiset.card f.cycleType + (Fintype.card α - f.support.card)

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
      exact (Perm.disjoint_iff_disjoint_support.1 hd.symm).mono_left sdiff_subset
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

lemma E_step (f : Perm α) (x : α) (hx : f x ≠ x) :
    (f (f x) ≠ x → E (swap x (f x) * f) + 1 = E f) ∧
    (f (f x) = x → E (swap x (f x) * f) + 3 = E f) := by
  constructor
  · intro h
    have := step_long f x hx h
    unfold E; omega
  · intro h
    have := step_two f x hx h
    unfold E; omega

lemma E_insert (g : Perm α) (a b : α) (hab : a ≠ b) (hga : g a = a) :
    (g b ≠ b → E (swap a b * g) = E g + 1) ∧ E (swap a b * g) ≤ E g + 3 := by
  have h2a : (swap a b * g) a = b := by simp [hga]
  have hg : g = swap a ((swap a b * g) a) * (swap a b * g) := by rw [h2a]; simp
  have hne : (swap a b * g) a ≠ a := by rw [h2a]; exact Ne.symm hab
  have hs := E_step (swap a b * g) a hne
  rw [← hg] at hs
  have key : g b ≠ b → (swap a b * g) ((swap a b * g) a) ≠ a := by
    intro hb
    rw [h2a, Perm.mul_apply]
    have hgb : g b ≠ a := fun e => hab (g.injective (hga.trans e.symm))
    rw [swap_apply_of_ne_of_ne hgb hb]
    exact hgb
  constructor
  · intro hb
    have := hs.1 (key hb)
    omega
  · by_cases h : (swap a b * g) ((swap a b * g) a) = a
    · have := hs.2 h; omega
    · have := hs.1 h; omega

omit [Fintype α] in
lemma dl_le (o : α) (f : Perm α) : dl o f ≤ 2 := by
  unfold dl; split_ifs <;> omega

lemma E_inv (f : Perm α) : E f⁻¹ = E f := by
  unfold E; rw [Perm.support_inv, Perm.cycleType_inv]

omit [Fintype α] in
lemma dl_inv (o : α) (f : Perm α) : dl o f⁻¹ = dl o f := by
  unfold dl
  have : f⁻¹ o = o ↔ f o = o := by
    rw [Perm.inv_eq_iff_eq]; exact eq_comm
  simp only [this]

lemma cyc_step (f : Perm α) (x : α) (hx : f x ≠ x) : cyc (swap x (f x) * f) = cyc f + 1 := by
  have hle : f.support.card ≤ Fintype.card α := Finset.card_le_univ _
  unfold cyc
  by_cases h : f (f x) = x
  · have := step_two f x hx h
    omega
  · have := step_long f x hx h
    omega

/-- Descent: every even `f ≠ 1` has a 3-cycle `h` moving `o` with `ψ (h * f) + 2 ≤ ψ f`,
where `ψ = E - dl o`. -/
lemma descent (o : α) (f : Perm α) (hs : Perm.sign f = 1) (hf : f ≠ 1) :
    ∃ h : Perm α, h.IsThreeCycle ∧ h o ≠ o ∧ E (h * f) + 2 + dl o f ≤ E f + dl o (h * f) := by
  by_cases ho : f o = o
  · -- the point o is fixed: take any moved j and i = f j
    obtain ⟨j, hj⟩ : ∃ j, f j ≠ j := by
      by_contra hc
      push Not at hc
      exact hf (Perm.ext hc)
    have hjo : j ≠ o := fun e => hj (e ▸ ho)
    have hio : f j ≠ o := fun e => hjo (f.injective (e.trans ho.symm))
    have hfi : f (f j) ≠ f j := fun e => hj (f.injective e)
    have hst := E_step f j hj
    generalize hi : f j = i at *
    generalize hf1 : swap j i * f = f1 at hst
    have h1o : f1 o = o := by
      rw [← hf1, Perm.mul_apply, ho, swap_apply_of_ne_of_ne (Ne.symm hjo) (Ne.symm hio)]
    have hins := E_insert f1 o i (Ne.symm hio) h1o
    have e : swap i o * swap i j * f = swap o i * f1 := by
      rw [← hf1, swap_comm i o, swap_comm i j, mul_assoc]
    refine ⟨swap i o * swap i j, Perm.isThreeCycle_swap_mul_swap_same hio hj (Ne.symm hjo), ?_, ?_⟩
    · rw [Perm.mul_apply, swap_apply_of_ne_of_ne (Ne.symm hio) (Ne.symm hjo), swap_apply_right]
      exact hio
    · rw [e]
      have hd1 : dl o f = 0 := by unfold dl; rw [if_pos ho]
      have hd2 : dl o (swap o i * f1) = 2 := by
        unfold dl
        rw [if_neg]
        rw [Perm.mul_apply, h1o, swap_apply_left]
        exact hio
      rw [hd1, hd2]
      by_cases hc : f i = j
      · have := hst.2 hc
        have := hins.2
        omega
      · have h1i : f1 i ≠ i := by
          rw [← hf1, Perm.mul_apply, swap_apply_of_ne_of_ne hc hfi]
          exact hfi
        have := hst.1 hc
        have := hins.1 h1i
        omega
  · -- the point o is moved
    have hd1 : dl o f = 2 := by unfold dl; rw [if_neg ho]
    by_cases h2 : f (f o) = o
    · -- the cycle of o is a transposition (o u)
      obtain ⟨j, hjo, hju, hj⟩ : ∃ j, j ≠ o ∧ j ≠ f o ∧ f j ≠ j := by
        by_contra hc
        push Not at hc
        have : f = swap o (f o) := by
          ext t
          by_cases h1 : t = o
          · rw [h1, swap_apply_left]
          by_cases h3 : t = f o
          · rw [h3, swap_apply_right, h2]
          rw [swap_apply_of_ne_of_ne h1 h3]
          exact hc t h1 h3
        rw [this, Perm.sign_swap (Ne.symm ho)] at hs
        exact absurd hs (by decide)
      have hst := (E_step f o ho).2 h2
      have hfjo : f j ≠ o := fun e => hju (f.injective (e.trans h2.symm))
      have hfju : f j ≠ f o := fun e => hjo (f.injective e)
      generalize hu : f o = u at *
      generalize hf1 : swap o u * f = f1 at hst
      have h1o : f1 o = o := by rw [← hf1, Perm.mul_apply, hu, swap_apply_right]
      have h1j : f1 j ≠ j := by
        rw [← hf1, Perm.mul_apply, swap_apply_of_ne_of_ne hfjo hfju]
        exact hj
      have hins := (E_insert f1 o j (Ne.symm hjo) h1o).1 h1j
      have e : swap o j * swap o u * f = swap o j * f1 := by rw [← hf1, mul_assoc]
      refine ⟨swap o j * swap o u,
        Perm.isThreeCycle_swap_mul_swap_same (Ne.symm hjo) (Ne.symm ho) hju, ?_, ?_⟩
      · rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne ho (Ne.symm hju)]
        exact ho
      · rw [e]
        have hd2 : dl o (swap o j * f1) = 2 := by
          unfold dl
          rw [if_neg]
          rw [Perm.mul_apply, h1o, swap_apply_left]
          exact hjo
        rw [hd1, hd2]
        omega
    · -- the cycle of o has length at least three: u = f⁻¹ o, t = f⁻¹ u
      have hfu : f (f⁻¹ o) = o := f.apply_symm_apply o
      have huo : f⁻¹ o ≠ o := fun e => ho (by rw [e] at hfu; exact hfu)
      have hft : f (f⁻¹ (f⁻¹ o)) = f⁻¹ o := f.apply_symm_apply _
      have hou : f o ≠ f⁻¹ o := fun e => h2 (by rw [e]; exact hfu)
      generalize hu : f⁻¹ o = u at *
      have htu : f⁻¹ u ≠ u := fun e => huo (by rw [e, hfu] at hft; exact hft.symm)
      have hto : f⁻¹ u ≠ o := fun e => hou (by rw [e] at hft; exact hft)
      generalize ht : f⁻¹ u = t at *
      have hst := (E_step f u (by rw [hfu]; exact Ne.symm huo)).1 (by rw [hfu]; exact hou)
      rw [hfu] at hst
      generalize hf1 : swap u o * f = f1 at hst
      have h1t : f1 t = o := by rw [← hf1, Perm.mul_apply, hft, swap_apply_left]
      have h1o : f1 o = f o := by
        rw [← hf1, Perm.mul_apply, swap_apply_of_ne_of_ne hou ho]
      have hst2 := E_step f1 t (by rw [h1t]; exact Ne.symm hto)
      rw [h1t, h1o] at hst2
      have e : swap o t * swap o u * f = swap t o * f1 := by
        rw [← hf1, swap_comm o t, swap_comm o u, mul_assoc]
      refine ⟨swap o t * swap o u,
        Perm.isThreeCycle_swap_mul_swap_same (Ne.symm hto) (Ne.symm huo) htu, ?_, ?_⟩
      · rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne huo (Ne.symm htu)]
        exact huo
      · rw [e, hd1]
        by_cases hc : f o = t
        · have := hst2.2 hc
          omega
        · have := hst2.1 hc
          have hd2 : dl o (swap t o * f1) = 2 := by
            unfold dl
            rw [if_neg]
            rw [Perm.mul_apply, h1o, swap_apply_of_ne_of_ne hc ho]
            exact ho
          rw [hd2]
          omega

end Generic

/-! Word distance: reachability and the two bounds -/

section Reach

variable {n : ℕ} {S : Set (Perm (Fin n))}

lemma reachIn_succ {k : ℕ} {v g : Perm (Fin n)} (hv : ReachIn S k v) (hg : g ∈ S) :
    ReachIn S (k + 1) (v * g) :=
  ⟨v, hv, g, hg, rfl⟩

lemma dist_le {k : ℕ} {w : Perm (Fin n)} (h : ReachIn S k w) : dist S w ≤ k :=
  Nat.sInf_le h

lemma reachIn_dist {w : Perm (Fin n)} (h : ∃ k, ReachIn S k w) : ReachIn S (dist S w) w :=
  Nat.sInf_mem h

/-- Only even permutations are reached. -/
lemma reachIn_sign : ∀ {k : ℕ} {w : Perm (Fin n)}, ReachIn (zeroijGens n) k w → Perm.sign w = 1
  | 0, w, h => by
    have h' : w = 1 := h
    subst h'
    simp
  | k + 1, w, ⟨v, hv, g, hg, hw⟩ => by
    subst hw
    rw [Perm.sign_mul, reachIn_sign hv, hg.1.sign, one_mul]

lemma reach_inv (h0 : 0 < n) : ∀ (N : ℕ) (f : Perm (Fin n)), Perm.sign f = 1 →
    E f + 2 ≤ N + dl (⟨0, h0⟩ : Fin n) f →
    ∃ k, 2 * k + dl (⟨0, h0⟩ : Fin n) f ≤ E f ∧ ReachIn (zeroijGens n) k f⁻¹ := by
  intro N
  induction N with
  | zero =>
    intro f hs hN
    by_cases hf : f = 1
    · subst hf
      refine ⟨0, ?_, ?_⟩
      · simp [dl]
      · show (1 : Perm (Fin n))⁻¹ = 1
        simp
    · obtain ⟨h, -, -, hE⟩ := descent (⟨0, h0⟩ : Fin n) f hs hf
      have := dl_le (⟨0, h0⟩ : Fin n) (h * f)
      have := dl_le (⟨0, h0⟩ : Fin n) f
      omega
  | succ N ih =>
    intro f hs hN
    by_cases hf : f = 1
    · subst hf
      refine ⟨0, ?_, ?_⟩
      · simp [dl]
      · show (1 : Perm (Fin n))⁻¹ = 1
        simp
    · obtain ⟨h, h3, hh, hE⟩ := descent (⟨0, h0⟩ : Fin n) f hs hf
      have hs' : Perm.sign (h * f) = 1 := by rw [Perm.sign_mul, h3.sign, hs, one_mul]
      obtain ⟨k, hk, hr⟩ := ih (h * f) hs' (by omega)
      refine ⟨k + 1, by omega, (h * f)⁻¹, hr, h, ⟨h3, h0, hh⟩, ?_⟩
      simp [mul_inv_rev]

/-- Every even permutation is reached, by a word of length at most `(E w - dl w) / 2`. -/
theorem zeroij_reach (h0 : 0 < n) (w : Perm (Fin n)) (hw : Perm.sign w = 1) :
    ∃ k, 2 * k + dl (⟨0, h0⟩ : Fin n) w ≤ E w ∧ ReachIn (zeroijGens n) k w := by
  have hs : Perm.sign w⁻¹ = 1 := by rw [Perm.sign_inv]; exact hw
  obtain ⟨k, hk, hr⟩ := reach_inv h0 (E w⁻¹ + 2) w⁻¹ hs (by omega)
  rw [E_inv, dl_inv] at hk
  rw [inv_inv] at hr
  exact ⟨k, hk, hr⟩

/-- Upper bound on the distance (the upper half of the star graph formula of Akers and
Krishnamurthy, halved): for an even `w`, twice the distance is at most the number of moved points
plus the number of nontrivial cycles, minus `2` if `w` moves the point `0`. -/
theorem zeroij_dist_le (h0 : 0 < n) (w : Perm (Fin n)) (hw : Perm.sign w = 1) :
    2 * dist (zeroijGens n) w + (if w ⟨0, h0⟩ = ⟨0, h0⟩ then 0 else 2) ≤
      w.support.card + Multiset.card w.cycleType := by
  obtain ⟨k, hk, hr⟩ := zeroij_reach h0 w hw
  have := dist_le hr
  unfold dl E at hk
  omega

/-- Lower bound: a generator changes the set of moved nonzero points by at most two points. -/
lemma reach_lower (h0 : 0 < n) : ∀ {k : ℕ} {w : Perm (Fin n)}, ReachIn (zeroijGens n) k w →
    (w.support.erase ⟨0, h0⟩).card ≤ 2 * k
  | 0, w, h => by
    have h' : w = 1 := h
    subst h'
    simp
  | k + 1, w, ⟨v, hv, g, hg, hw⟩ => by
    have ih := reach_lower h0 hv
    subst hw
    obtain ⟨h3, h0', hg0⟩ := hg
    have hsub : (v * g).support.erase ⟨0, h0⟩ ⊆
        v.support.erase ⟨0, h0⟩ ∪ g.support.erase ⟨0, h0⟩ := by
      intro x hx
      rw [mem_erase] at hx
      have := Perm.support_mul_le v g hx.2
      rw [Finset.sup_eq_union, mem_union] at this
      rw [mem_union, mem_erase, mem_erase]
      tauto
    have hg2 : (g.support.erase ⟨0, h0⟩).card = 2 := by
      rw [card_erase_of_mem (Perm.mem_support.2 hg0), h3.card_support]
    have h1 := card_le_card hsub
    have h2 := card_union_le (v.support.erase ⟨0, h0⟩) (g.support.erase ⟨0, h0⟩)
    omega

/-- Lower bound on the distance: twice the distance is at least the number of moved points
other than `0`. -/
theorem zeroij_dist_ge (h0 : 0 < n) (w : Perm (Fin n)) (hw : Perm.sign w = 1) :
    (w.support.erase ⟨0, h0⟩).card ≤ 2 * dist (zeroijGens n) w := by
  obtain ⟨k, -, hr⟩ := zeroij_reach h0 w hw
  exact reach_lower h0 (reachIn_dist ⟨k, hr⟩)

lemma reach_iff (h0 : 0 < n) (w : Perm (Fin n)) :
    (∃ k, ReachIn (zeroijGens n) k w) ↔ Perm.sign w = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    exact reachIn_sign hk
  · intro hw
    obtain ⟨k, -, hk⟩ := zeroij_reach h0 w hw
    exact ⟨k, hk⟩

lemma dist_le_n (h0 : 0 < n) (w : Perm (Fin n)) (hw : Perm.sign w = 1) :
    dist (zeroijGens n) w ≤ n := by
  have h1 := zeroij_dist_le h0 w hw
  have h2 : Multiset.card w.cycleType • 2 ≤ w.cycleType.sum :=
    Multiset.card_nsmul_le_sum (fun x hx => Perm.two_le_of_mem_cycleType hx)
  rw [Perm.sum_cycleType, smul_eq_mul] at h2
  have h3 : w.support.card ≤ n := by
    have := Finset.card_le_univ w.support
    rwa [Fintype.card_fin] at this
  split_ifs at h1 <;> omega

/-- The two bounds in terms of the number of all cycles. -/
lemma dist_cyc_bounds (h0 : 0 < n) (w : Perm (Fin n)) (hw : Perm.sign w = 1) :
    2 * dist (zeroijGens n) w + 2 ≤ n + cyc w ∧ n ≤ 2 * dist (zeroijGens n) w + cyc w + 1 := by
  have h1 := zeroij_dist_le h0 w hw
  have h2 := zeroij_dist_ge h0 w hw
  have h3 : w.support.card ≤ n := by
    have := Finset.card_le_univ w.support
    rwa [Fintype.card_fin] at this
  have h4 : w.support.card ≤ (w.support.erase ⟨0, h0⟩).card + 1 := by
    have := Finset.pred_card_le_card_erase (s := w.support) (a := ⟨0, h0⟩)
    omega
  have h5 : w ⟨0, h0⟩ = ⟨0, h0⟩ → w.support.card + 1 ≤ n := by
    intro h
    have hsub : w.support ⊆ univ.erase (⟨0, h0⟩ : Fin n) := by
      intro x hx
      rw [mem_erase]
      refine ⟨fun e => ?_, mem_univ _⟩
      rw [e] at hx
      exact (Perm.mem_support.1 hx) h
    have := card_le_card hsub
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    omega
  unfold cyc
  rw [Fintype.card_fin]
  constructor
  · split_ifs at h1 with h
    · have := h5 h
      omega
    · omega
  · omega

end Reach

/-! Growth and its statistics as sums over the even permutations -/

section Stats

variable {n : ℕ}

lemma growth_eq_card (h0 : 0 < n) (d : ℕ) : growth (zeroijGens n) d =
    (univ.filter (fun w : Perm (Fin n) =>
      Perm.sign w = 1 ∧ dist (zeroijGens n) w = d)).card := by
  classical
  unfold growth
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext w
  simp only [Set.mem_toFinset, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hr, hmin⟩
    exact ⟨reachIn_sign hr, le_antisymm (dist_le hr) (hmin _ (reachIn_dist ⟨d, hr⟩))⟩
  · rintro ⟨hs, rfl⟩
    exact ⟨reachIn_dist ((reach_iff h0 w).2 hs), fun k hk => dist_le hk⟩

/-- No layer is left out by the sums over `d ≤ n`. -/
theorem zeroij_growth_eq_zero (h0 : 0 < n) (d : ℕ) (hd : n < d) :
    growth (zeroijGens n) d = 0 := by
  rw [growth_eq_card h0, card_eq_zero, filter_eq_empty_iff]
  rintro w - ⟨hs, rfl⟩
  have := dist_le_n h0 w hs
  omega

lemma sum_growth (h0 : 0 < n) (f : ℕ → ℝ) :
    ∑ d ∈ range (n + 1), f d * growth (zeroijGens n) d =
      ∑ w ∈ univ.filter (fun w : Perm (Fin n) => Perm.sign w = 1),
        f (dist (zeroijGens n) w) := by
  rw [← Finset.sum_fiberwise_of_maps_to'
    (s := univ.filter (fun w : Perm (Fin n) => Perm.sign w = 1)) (t := range (n + 1))
    (g := dist (zeroijGens n))
    (fun w hw => mem_range.2 (Nat.lt_succ_of_le (dist_le_n h0 w (mem_filter.1 hw).2))) f]
  apply sum_congr rfl
  intro d _
  rw [growth_eq_card h0, sum_const, nsmul_eq_mul, mul_comm, Finset.filter_filter]

lemma card_even (hn : 2 ≤ n) :
    2 * (univ.filter (fun w : Perm (Fin n) => Perm.sign w = 1)).card = n.factorial := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have h := two_mul_card_alternatingGroup (α := Fin n)
  rw [Fintype.card_perm, Fintype.card_fin] at h
  rw [← h]
  congr 1
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Perm.mem_alternatingGroup.symm))

lemma mean_eq (hn : 2 ≤ n) : mean (zeroijGens n) =
    (∑ w ∈ univ.filter (fun w : Perm (Fin n) => Perm.sign w = 1),
      (dist (zeroijGens n) w : ℝ)) / ((n.factorial : ℝ) / 2) := by
  have h0 : 0 < n := by omega
  unfold mean total
  have h1 := sum_growth h0 (fun _ => (1 : ℝ))
  simp only [one_mul] at h1
  rw [h1, sum_growth h0 (fun d => (d : ℝ))]
  congr 1
  rw [sum_const, nsmul_eq_mul, mul_one]
  have := card_even hn
  have h2 : (2 : ℝ) * ((univ.filter (fun w : Perm (Fin n) => Perm.sign w = 1)).card : ℝ) =
      n.factorial := by exact_mod_cast this
  linarith

end Stats

/-! The total number of cycles of all permutations is `n! H_n` -/

section Count

lemma decompose_zero (n : ℕ) (e : Perm (Fin n)) :
    Perm.decomposeFin.symm ((0 : Fin (n + 1)), e) = e.extendDomain (finSuccAboveEquiv 0) := by
  apply Perm.ext
  intro x
  refine Fin.cases ?_ (fun i => ?_) x
  · rw [Perm.decomposeFin_symm_apply_zero, Perm.extendDomain_apply_not_subtype]
    simp
  · rw [Perm.decomposeFin_symm_apply_succ]
    have hi : i.succ = ((finSuccAboveEquiv (0 : Fin (n + 1))) i : Fin (n + 1)) := by
      simp [finSuccAboveEquiv_apply]
    have hi2 : (e i).succ = ((finSuccAboveEquiv (0 : Fin (n + 1))) (e i) : Fin (n + 1)) := by
      simp [finSuccAboveEquiv_apply]
    rw [hi, Perm.extendDomain_apply_image, ← hi2]
    simp

lemma decompose_swap (n : ℕ) (p : Fin (n + 1)) (e : Perm (Fin n)) :
    Perm.decomposeFin.symm (p, e) = swap 0 p * Perm.decomposeFin.symm ((0 : Fin (n + 1)), e) := by
  apply Perm.ext
  intro x
  refine Fin.cases ?_ (fun i => ?_) x
  · rw [Perm.mul_apply, Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_zero,
      swap_apply_left]
  · rw [Perm.mul_apply, Perm.decomposeFin_symm_apply_succ, Perm.decomposeFin_symm_apply_succ]
    simp

lemma cyc_decompose_zero (n : ℕ) (e : Perm (Fin n)) :
    cyc (Perm.decomposeFin.symm ((0 : Fin (n + 1)), e)) = cyc e + 1 := by
  have hle : e.support.card ≤ n := by
    have := Finset.card_le_univ e.support
    rwa [Fintype.card_fin] at this
  rw [decompose_zero]
  unfold cyc
  rw [Perm.cycleType_extendDomain, Perm.card_support_extend_domain, Fintype.card_fin,
    Fintype.card_fin]
  omega

lemma cyc_decompose_ne (n : ℕ) (p : Fin (n + 1)) (e : Perm (Fin n)) (hp : p ≠ 0) :
    cyc (Perm.decomposeFin.symm (p, e)) = cyc e := by
  have h1 := cyc_decompose_zero n e
  have hp0 : Perm.decomposeFin.symm (p, e) 0 = p := Perm.decomposeFin_symm_apply_zero p e
  have h2 := cyc_step (Perm.decomposeFin.symm (p, e)) 0 (by rw [hp0]; exact hp)
  rw [hp0] at h2
  have h3 : swap 0 p * Perm.decomposeFin.symm (p, e) =
      Perm.decomposeFin.symm ((0 : Fin (n + 1)), e) := by
    rw [decompose_swap n p e, ← mul_assoc, swap_mul_self, one_mul]
  rw [h3] at h2
  omega

lemma sum_cyc_succ (n : ℕ) : ∑ σ : Perm (Fin (n + 1)), cyc σ =
    (n + 1) * ∑ e : Perm (Fin n), cyc e + n.factorial := by
  rw [← Equiv.sum_comp (Perm.decomposeFin (n := n)).symm, Fintype.sum_prod_type,
    Fin.sum_univ_succ]
  have h0 : ∑ e : Perm (Fin n), cyc (Perm.decomposeFin.symm ((0 : Fin (n + 1)), e)) =
      ∑ e : Perm (Fin n), cyc e + n.factorial := by
    simp_rw [cyc_decompose_zero]
    rw [sum_add_distrib]
    simp [Fintype.card_perm]
  have h1 : ∀ i : Fin n, ∑ e : Perm (Fin n), cyc (Perm.decomposeFin.symm (i.succ, e)) =
      ∑ e : Perm (Fin n), cyc e :=
    fun i => sum_congr rfl (fun e _ => cyc_decompose_ne n _ e (Fin.succ_ne_zero i))
  rw [h0]
  simp_rw [h1]
  simp
  ring

/-- The total number of cycles (fixed points included) of all permutations of `n` points is
`n! H_n`. -/
theorem sum_cyc (n : ℕ) :
    ((∑ σ : Perm (Fin n), cyc σ : ℕ) : ℚ) = n.factorial * harmonic n := by
  induction n with
  | zero => simp [cyc]
  | succ n ih =>
    rw [sum_cyc_succ, harmonic_succ, Nat.factorial_succ]
    push_cast
    push_cast at ih
    rw [ih]
    have : ((n : ℚ) + 1) ≠ 0 := by positivity
    field_simp

end Count

/-! The mean -/

section Analysis

lemma sum_cyc_even_le (n : ℕ) :
    ∑ w ∈ univ.filter (fun w : Perm (Fin n) => Perm.sign w = 1), (cyc w : ℝ) ≤
      n.factorial * (harmonic n : ℝ) := by
  have h := sum_cyc n
  have h' : ((∑ σ : Perm (Fin n), cyc σ : ℕ) : ℝ) = (n.factorial : ℝ) * (harmonic n : ℝ) := by
    rw [← Rat.cast_natCast (α := ℝ), h]
    push_cast
    ring
  rw [← h']
  push_cast
  exact Finset.sum_le_univ_sum_of_nonneg (fun w => by positivity)

/-- The row `(0ij)`: `Mean ≤ n/2 - 1 + H_n`. -/
theorem zeroij_mean_le (n : ℕ) (hn : 2 ≤ n) :
    mean (zeroijGens n) ≤ (n : ℝ) / 2 - 1 + (harmonic n : ℝ) := by
  have h0 : 0 < n := by omega
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [mean_eq hn, div_le_iff₀ (by positivity)]
  have hc : (2 : ℝ) * ((univ.filter (fun w : Perm (Fin n) => Perm.sign w = 1)).card : ℝ) =
      n.factorial := by exact_mod_cast card_even hn
  have hsum := sum_cyc_even_le n
  have hpt : ∑ w ∈ univ.filter (fun w : Perm (Fin n) => Perm.sign w = 1),
      (2 * (dist (zeroijGens n) w : ℝ)) ≤
      ∑ w ∈ univ.filter (fun w : Perm (Fin n) => Perm.sign w = 1), (((n : ℝ) - 2) + cyc w) := by
    apply sum_le_sum
    intro w hw
    have := (dist_cyc_bounds h0 w (mem_filter.1 hw).2).1
    have h' : (2 * (dist (zeroijGens n) w : ℝ)) + 2 ≤ n + cyc w := by exact_mod_cast this
    linarith
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at hpt
  have hK : ((univ.filter (fun w : Perm (Fin n) => Perm.sign w = 1)).card : ℝ) =
      n.factorial / 2 := by linarith
  rw [hK] at hpt
  have e : ((n : ℝ) / 2 - 1 + (harmonic n : ℝ)) * ((n.factorial : ℝ) / 2) =
      ((n.factorial : ℝ) / 2 * ((n : ℝ) - 2) + n.factorial * (harmonic n : ℝ)) / 2 := by ring
  rw [e]
  linarith

/-- The row `(0ij)`: `Mean ≥ (n - 1)/2 - H_n`. -/
theorem zeroij_mean_ge (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℝ) - 1) / 2 - (harmonic n : ℝ) ≤ mean (zeroijGens n) := by
  have h0 : 0 < n := by omega
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [mean_eq hn, le_div_iff₀ (by positivity)]
  have hc : (2 : ℝ) * ((univ.filter (fun w : Perm (Fin n) => Perm.sign w = 1)).card : ℝ) =
      n.factorial := by exact_mod_cast card_even hn
  have hsum := sum_cyc_even_le n
  have hpt : ∑ w ∈ univ.filter (fun w : Perm (Fin n) => Perm.sign w = 1),
      (((n : ℝ) - 1) - cyc w) ≤
      ∑ w ∈ univ.filter (fun w : Perm (Fin n) => Perm.sign w = 1),
        (2 * (dist (zeroijGens n) w : ℝ)) := by
    apply sum_le_sum
    intro w hw
    have := (dist_cyc_bounds h0 w (mem_filter.1 hw).2).2
    have h' : (n : ℝ) ≤ 2 * (dist (zeroijGens n) w : ℝ) + cyc w + 1 := by exact_mod_cast this
    linarith
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at hpt
  have hK : ((univ.filter (fun w : Perm (Fin n) => Perm.sign w = 1)).card : ℝ) =
      n.factorial / 2 := by linarith
  rw [hK] at hpt
  have e : (((n : ℝ) - 1) / 2 - (harmonic n : ℝ)) * ((n.factorial : ℝ) / 2) =
      ((n.factorial : ℝ) / 2 * ((n : ℝ) - 1) - n.factorial * (harmonic n : ℝ)) / 2 := by ring
  rw [e]
  linarith

lemma harmonic_le_sqrt (n : ℕ) (hn : 1 ≤ n) : (harmonic n : ℝ) ≤ 2 * Real.sqrt n := by
  have h1 := harmonic_le_one_add_log n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hn')
  rw [Real.log_sqrt hn'.le] at h2
  linarith

/-- The row `(0ij)`: `Mean / n ≤ 0.54` for every `n ≥ 130`. -/
theorem zeroij_mean_div_le (n : ℕ) (hn : 130 ≤ n) : mean (zeroijGens n) / n ≤ 27 / 50 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := zeroij_mean_le n (by omega)
  have h2 := harmonic_le_one_add_log n
  have h3 : Real.log n ≤ n / 64 - 1 + 6 * Real.log 2 := by
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 64 by positivity)
    have h5 : Real.log ((n : ℝ) / 64) = Real.log n - 6 * Real.log 2 := by
      rw [Real.log_div hn'.ne' (by norm_num), show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num,
        Real.log_pow]
      norm_num
    linarith
  have h6 := Real.log_two_lt_d9
  have hn130 : (130 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ hn']
  linarith

/-- The row `(0ij)`: `Mean / n → 1/2`. -/
theorem zeroij_mean_div_tendsto :
    Tendsto (fun n : ℕ => mean (zeroijGens n) / n) atTop (𝓝 (1 / 2)) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h6 : Tendsto (fun n : ℕ => (2 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have h7 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h8 : Tendsto (fun n : ℕ => 1 / 2 - ((2 : ℝ) / Real.sqrt n + 1 / n)) atTop
      (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (h6.add h7)
  have h9 : Tendsto (fun n : ℕ => 1 / 2 + (2 : ℝ) / Real.sqrt n) atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add h6
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h8 h9 ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
    have h1 := zeroij_mean_ge n hn
    have h2 := harmonic_le_sqrt n (by omega)
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
    have e1 : (2 : ℝ) / Real.sqrt n = 2 * Real.sqrt n / n := by
      rw [div_eq_div_iff hq.ne' hn'.ne']
      nlinarith
    have e : 1 / 2 - ((2 : ℝ) / Real.sqrt n + 1 / n) =
        ((n : ℝ) / 2 - 2 * Real.sqrt n - 1) / n := by
      rw [e1]
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
    have h1 := zeroij_mean_le n hn
    have h2 := harmonic_le_sqrt n (by omega)
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
    have e1 : (2 : ℝ) / Real.sqrt n = 2 * Real.sqrt n / n := by
      rw [div_eq_div_iff hq.ne' hn'.ne']
      nlinarith
    have e : 1 / 2 + (2 : ℝ) / Real.sqrt n = ((n : ℝ) / 2 + 2 * Real.sqrt n) / n := by
      rw [e1]
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le

/-- The row `(0ij)`: the printed Mean cell `≈ 0.55 n` is wrong for the leading term: `Mean / n`
does not tend to `0.55`. -/
theorem zeroij_mean_not_tendsto :
    ¬ Tendsto (fun n : ℕ => mean (zeroijGens n) / n) atTop (𝓝 (11 / 20)) := by
  intro h
  have := tendsto_nhds_unique h zeroij_mean_div_tendsto
  norm_num at this

end Analysis

end ZeroIJThreeCyclesMean
