import Mathlib

/-!
A coset graph of consecutive 3-cycles without inverses, with `D` coinciding letters at the end.

Source: arXiv 2603.22195 (CayleyPy-4), table `tab:coset-without-inverses`, the rows `k = 3`.

States are words in `List ℕ`. The central state `central n D` is `0, 1, ..., n-D-1` followed by
`D` copies of `n-D`. The generators are the consecutive 3-cycles `(i, i+1, i+2)` of CayleyPy
(`consecutive_k_cycles`, no inverses added), acting on a state by `new[j] = state[perm[j]]`; on
three adjacent letters this is `x y z ↦ y z x` (`FMove`). God's number `godNumber n D` is the
largest forward distance from the central state, over the states reachable from it.

Main result (`godNumber_eq`): for `3 ≤ n` and `2 ≤ D ≤ n - 1`,
`godNumber n D = n*n/4 - D*D/4 + 1` (Nat division, i.e. `floor(n^2/4) - floor(D^2/4) + 1`;
`godNumber_eq_floor` states it with the integer floor of rational numbers; `godNumber_eq_sq`
with squares). The table prints these values for `n ≤ 14` and states no formula. Also
`godNumber_self`: `godNumber n n = 0` (the table prints no value there), and `reach_iff_perm`: for
`2 ≤ D ≤ n - 1` every rearrangement of the central state is reachable.

Scope. For `D = 1` (the column without coinciding letters, the alternating group `A_n`) the value
is `floor(n^2/4)`, one less than the formula. For `D = 2` the coset graph is isomorphic to the
Cayley graph of `A_n`, so that column also equals `floor(n^2/4)`; this value is a conjecture of
arXiv 2509.19162 (Table 4) and has an earlier Lean proof (repository cayley-adj3). The new part is
`3 ≤ D ≤ n - 1`.

Proof outline.
* Bridge (`freach_iff`): a forward path from `c` to `w` reversed is a sorting path from `w` to `c`
  with the inverse move `x y z ↦ z x y` (`Move`). So the forward distance from `c` to `w` is the
  sorting distance from `w` to `c` (`fdist_eq`).
* Lower bound: `Psi w = Phi w + (inv w mod 2)`, where `Phi w = Σ ceil(r_x/2)` over the letters,
  `r_x` the number of strictly larger letters before `x`, and `inv` counts strict inversions. A
  sorting move lowers `Psi` by at most one when ties occur only at the largest letter
  (`psi_step`, `psi_move`); `Psi c = 0`. A far word (`exists_far`, three shapes by parity) has
  `Psi = B n - B D + 1`, where `B L = floor(L^2/4)`.
* Upper bound (`upper`): peel the smallest letter to the front. The cost from position `p` is `p/2`
  (`p` even) or `(p+1)/2 + 1` (`p` odd, with one adjacent pair of the other letters transposed,
  chosen freely). The budget is `B L - B D + 1` for length `L ≥ D + 1`; slack classes `S1`, `S2`
  as in the case of distinct letters, with one spare move at the base length `D + 1`. One strong
  induction on the length (`main_ind`).
-/

namespace DirCoset

/-! The statement -/

/-- The CayleyPy forward move of the generator `(i, i+1, i+2)` (without inverses): three adjacent
letters `x y z` become `y z x`. -/
def FMove (w w' : List ℕ) : Prop :=
  ∃ (u v : List ℕ) (x y z : ℕ), w = u ++ [x, y, z] ++ v ∧ w' = u ++ [y, z, x] ++ v

/-- `FReachIn m w w'`: the state `w'` is obtained from `w` by exactly `m` forward moves. -/
def FReachIn : ℕ → List ℕ → List ℕ → Prop
  | 0, w, w' => w = w'
  | m + 1, w, w' => ∃ x, FMove w x ∧ FReachIn m x w'

/-- The forward distance from `s` to `w` (an infimum in `ℕ`). -/
noncomputable def fdist (s w : List ℕ) : ℕ :=
  sInf {m | FReachIn m s w}

/-- The central state: `0, 1, ..., n-D-1` followed by `D` copies of `n-D`. -/
def central (n D : ℕ) : List ℕ :=
  List.range (n - D) ++ List.replicate D (n - D)

/-- God's number: the largest forward distance from the central state, over the states that are
reachable from it. -/
noncomputable def godNumber (n D : ℕ) : ℕ :=
  sSup ((fun w => fdist (central n D) w) '' {w | ∃ m, FReachIn m (central n D) w})

/-! The sorting move (the inverse of the forward move) -/

/-- One sorting move: three adjacent letters `x y z` become `z x y`. -/
def Move (w w' : List ℕ) : Prop :=
  ∃ (u v : List ℕ) (x y z : ℕ), w = u ++ [x, y, z] ++ v ∧ w' = u ++ [z, x, y] ++ v

/-- `ReachIn m w w'`: the word `w'` is obtained from `w` by exactly `m` sorting moves. -/
def ReachIn : ℕ → List ℕ → List ℕ → Prop
  | 0, w, w' => w = w'
  | m + 1, w, w' => ∃ x, Move w x ∧ ReachIn m x w'

/-- `ReachLe m w w'`: the word `w'` is obtained from `w` by at most `m` sorting moves. -/
def ReachLe (m : ℕ) (w w' : List ℕ) : Prop :=
  ∃ k, k ≤ m ∧ ReachIn k w w'

/-- The sorting distance from `s` to `w`. -/
noncomputable def dist (s w : List ℕ) : ℕ :=
  sInf {m | ReachIn m s w}

lemma move_perm {w w' : List ℕ} (h : Move w w') : List.Perm w w' := by
  obtain ⟨u, v, x, y, z, rfl, rfl⟩ := h
  exact List.Perm.append_right _ (List.Perm.append_left _
    (List.perm_append_singleton z [x, y]))

lemma move_append {w w' : List ℕ} (h : Move w w') (p q : List ℕ) :
    Move (p ++ w ++ q) (p ++ w' ++ q) := by
  obtain ⟨u, v, x, y, z, rfl, rfl⟩ := h
  exact ⟨p ++ u, v ++ q, x, y, z, by simp, by simp⟩

lemma reachIn_zero {w w' : List ℕ} : ReachIn 0 w w' ↔ w = w' := Iff.rfl

lemma reachIn_one {w w' : List ℕ} : ReachIn 1 w w' ↔ Move w w' := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro h
    exact ⟨w', h, rfl⟩

lemma reachIn_trans : ∀ {m k : ℕ} {x y z : List ℕ}, ReachIn m x y → ReachIn k y z →
    ReachIn (m + k) x z
  | 0, k, x, y, z, h1, h2 => by
    rw [reachIn_zero] at h1
    subst h1
    simpa using h2
  | m + 1, k, x, y, z, ⟨t, ht, h1⟩, h2 => by
    rw [show m + 1 + k = (m + k) + 1 by omega]
    exact ⟨t, ht, reachIn_trans h1 h2⟩

lemma reachIn_trans' {m k : ℕ} {x y y' z : List ℕ} (h1 : ReachIn m x y) (hy : y = y')
    (h2 : ReachIn k y' z) : ReachIn (m + k) x z := by
  subst hy
  exact reachIn_trans h1 h2

lemma reachIn_append : ∀ {m : ℕ} {x y : List ℕ}, ReachIn m x y → ∀ p q : List ℕ,
    ReachIn m (p ++ x ++ q) (p ++ y ++ q)
  | 0, x, y, h, p, q => by
    rw [reachIn_zero] at h ⊢
    rw [h]
  | m + 1, x, y, ⟨t, ht, h⟩, p, q => ⟨p ++ t ++ q, move_append ht p q, reachIn_append h p q⟩

lemma reachIn_perm : ∀ {m : ℕ} {x y : List ℕ}, ReachIn m x y → List.Perm x y
  | 0, x, y, h => by
    rw [reachIn_zero] at h
    rw [h]
  | m + 1, x, y, ⟨t, ht, h⟩ => (move_perm ht).trans (reachIn_perm h)

lemma mv (u v : List ℕ) (x y z : ℕ) : ReachIn 1 (u ++ [x, y, z] ++ v) (u ++ [z, x, y] ++ v) :=
  reachIn_one.2 ⟨u, v, x, y, z, rfl, rfl⟩

/-- A letter jumps `2k` places to the left in `k` moves; the block it crosses keeps its order. -/
lemma jumpsL : ∀ (k : ℕ) (p x q : List ℕ) (z : ℕ), x.length = 2 * k →
    ReachIn k (p ++ x ++ z :: q) (p ++ z :: (x ++ q))
  | 0, p, x, q, z, h => by
    obtain rfl : x = [] := List.length_eq_zero_iff.1 (by omega)
    simp [reachIn_zero]
  | k + 1, p, x, q, z, h => by
    match x, h with
    | a :: b :: x', h =>
      have h1 := jumpsL k (p ++ [a, b]) x' q z (by simp at h; omega)
      have h2 := mv p (x' ++ q) a b z
      have h3 := reachIn_trans' h1 (by simp) h2
      simpa using h3

/-! The bridge: forward paths reversed are sorting paths -/

lemma fmove_iff {w w' : List ℕ} : FMove w w' ↔ Move w' w := by
  constructor
  · rintro ⟨u, v, x, y, z, rfl, rfl⟩
    exact ⟨u, v, y, z, x, rfl, rfl⟩
  · rintro ⟨u, v, x, y, z, rfl, rfl⟩
    exact ⟨u, v, z, x, y, rfl, rfl⟩

lemma freachIn_trans : ∀ {m k : ℕ} {x y z : List ℕ}, FReachIn m x y → FReachIn k y z →
    FReachIn (m + k) x z
  | 0, k, x, y, z, h1, h2 => by
    have h1' : x = y := h1
    subst h1'
    simpa using h2
  | m + 1, k, x, y, z, ⟨t, ht, h1⟩, h2 => by
    rw [show m + 1 + k = (m + k) + 1 by omega]
    exact ⟨t, ht, freachIn_trans h1 h2⟩

/-- The bridge: `m` forward moves from `a` to `b` are `m` sorting moves from `b` to `a`. -/
theorem freach_iff : ∀ {m : ℕ} {a b : List ℕ}, FReachIn m a b ↔ ReachIn m b a
  | 0, a, b => by
    show a = b ↔ b = a
    exact eq_comm
  | m + 1, a, b => by
    constructor
    · rintro ⟨x, hx, h⟩
      have h1 : ReachIn m b x := (freach_iff (m := m)).1 h
      have h2 : ReachIn 1 x a := reachIn_one.2 (fmove_iff.1 hx)
      exact reachIn_trans h1 h2
    · rintro ⟨x, hx, h⟩
      have h1 : FReachIn m a x := (freach_iff (m := m)).2 h
      have h2 : FReachIn 1 x b := ⟨b, fmove_iff.2 hx, rfl⟩
      exact freachIn_trans h1 h2

/-- The forward distance from `s` to `w` is the sorting distance from `w` to `s`. -/
theorem fdist_eq (s w : List ℕ) : fdist s w = dist w s := by
  unfold fdist dist
  congr 1
  ext m
  exact freach_iff

lemma freach_perm {k : ℕ} {a b : List ℕ} (h : FReachIn k a b) : List.Perm a b :=
  (reachIn_perm (freach_iff.1 h)).symm

lemma reach_finite (c : List ℕ) : {w | ∃ m, FReachIn m c w}.Finite := by
  apply (List.permutations c).toFinset.finite_toSet.subset
  intro w hw
  obtain ⟨m, hm⟩ := hw
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_permutations]
  exact (freach_perm hm).symm

/-- The set of distances is bounded above. -/
lemma reach_bdd (c : List ℕ) :
    BddAbove ((fun w => fdist c w) '' {w | ∃ m, FReachIn m c w}) :=
  ((reach_finite c).image _).bddAbove

/-- The set of distances is nonempty (the central state reaches itself). -/
lemma reach_nonempty (c : List ℕ) :
    ((fun w => fdist c w) '' {w | ∃ m, FReachIn m c w}).Nonempty :=
  ⟨_, c, ⟨0, rfl⟩, rfl⟩

/-! The potential `Phi` and the inversion count -/

/-- `PhiAux pre w`: the sum over the letters `a` of `w` of `ceil(r_a / 2)`, where `r_a` is the
number of letters larger than `a` among `pre` and the letters of `w` before `a`. -/
def PhiAux : List ℕ → List ℕ → ℕ
  | _, [] => 0
  | pre, a :: l => (pre.countP (fun b => decide (a < b)) + 1) / 2 + PhiAux (a :: pre) l

/-- `Phi(w) = sum_x ceil(r_x / 2)`, `r_x` the number of strictly larger letters before `x`. -/
def Phi (w : List ℕ) : ℕ := PhiAux [] w

/-- The number of strict inversions. -/
def inv : List ℕ → ℕ
  | [] => 0
  | a :: l => l.countP (fun b => decide (b < a)) + inv l

/-- The potential of the lower bound. -/
def Psi (w : List ℕ) : ℕ := Phi w + inv w % 2

lemma phiAux_perm : ∀ (l pre pre' : List ℕ), List.Perm pre pre' → PhiAux pre l = PhiAux pre' l
  | [], _, _, _ => rfl
  | a :: l, pre, pre', h => by
    simp only [PhiAux]
    rw [h.countP_eq, phiAux_perm l (a :: pre) (a :: pre') (List.Perm.cons a h)]

lemma phiAux_append : ∀ (u v pre : List ℕ),
    PhiAux pre (u ++ v) = PhiAux pre u + PhiAux (u.reverse ++ pre) v
  | [], v, pre => by simp [PhiAux]
  | a :: u, v, pre => by
    have ih := phiAux_append u v (a :: pre)
    have key : (a :: u).reverse ++ pre = u.reverse ++ a :: pre := by simp
    rw [List.cons_append, key]
    simp only [PhiAux, ih]
    omega

lemma phiAux_sorted : ∀ (l pre : List ℕ), l.Pairwise (· ≤ ·) →
    (∀ b ∈ pre, ∀ a ∈ l, b ≤ a) → PhiAux pre l = 0
  | [], _, _, _ => rfl
  | a :: l, pre, hl, hpre => by
    rw [List.pairwise_cons] at hl
    have h0 : pre.countP (fun b => decide (a < b)) = 0 := by
      rw [List.countP_eq_zero]
      intro b hb
      have := hpre b hb a (by simp)
      simp only [decide_eq_true_eq]
      omega
    simp only [PhiAux, h0]
    rw [phiAux_sorted l (a :: pre) hl.2 (by
      intro b hb a' ha'
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hl.1 a' ha'
      · exact hpre b hb a' (List.mem_cons_of_mem _ ha'))]

def crossLt (u v : List ℕ) : ℕ :=
  (u.map (fun a => v.countP (fun b => decide (b < a)))).sum

lemma inv_append : ∀ u v : List ℕ, inv (u ++ v) = inv u + inv v + crossLt u v
  | [], v => by simp [inv, crossLt]
  | a :: u, v => by
    have ih := inv_append u v
    simp only [crossLt] at ih
    simp only [List.cons_append, inv, crossLt, List.map_cons, List.sum_cons, List.countP_append]
    omega

lemma crossLt_perm (u : List ℕ) {v v' : List ℕ} (h : List.Perm v v') :
    crossLt u v = crossLt u v' := by
  unfold crossLt
  congr 1
  exact List.map_congr_left (fun a _ => h.countP_eq _)

lemma crossLt_perm_left {u u' : List ℕ} (v : List ℕ) (h : List.Perm u u') :
    crossLt u v = crossLt u' v := by
  unfold crossLt
  exact (h.map _).sum_eq

lemma inv_sorted : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → inv l = 0
  | [], _ => rfl
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    have h0 : l.countP (fun b => decide (b < a)) = 0 := by
      rw [List.countP_eq_zero]
      intro b hb
      have := h.1 b hb
      simp only [decide_eq_true_eq]
      omega
    simp [inv, h0, inv_sorted l h.2]

/-- Swapping an adjacent pair `a b` with `b < a` removes one inversion. -/
lemma inv_swap_lt (A C : List ℕ) {a b : ℕ} (h : b < a) :
    inv (A ++ a :: b :: C) = inv (A ++ b :: a :: C) + 1 := by
  have hp : List.Perm (a :: b :: C) (b :: a :: C) := List.Perm.swap b a C
  rw [inv_append, inv_append, crossLt_perm A hp]
  have h' : ¬ a < b := by omega
  have : inv (a :: b :: C) = inv (b :: a :: C) + 1 := by
    simp only [inv, List.countP_cons]
    simp [h, h']
    omega
  omega

/-! Words of the type: distinct small letters and `D` copies of the top letter `t` -/

/-- `Good D t x`: `x` is a rearrangement of a list of distinct letters below `t` followed by `D`
copies of `t`. -/
def Good (D t : ℕ) (x : List ℕ) : Prop :=
  ∃ l : List ℕ, List.Perm x (l ++ List.replicate D t) ∧ l.Nodup ∧ ∀ a ∈ l, a < t

lemma good_perm {D t : ℕ} {x y : List ℕ} (hg : Good D t x) (h : List.Perm x y) : Good D t y := by
  obtain ⟨l, hp, hl, hlt⟩ := hg
  exact ⟨l, h.symm.trans hp, hl, hlt⟩

lemma good_le {D t : ℕ} {x : List ℕ} (hg : Good D t x) : ∀ a ∈ x, a ≤ t := by
  obtain ⟨l, hp, hl, hlt⟩ := hg
  intro a ha
  rcases List.mem_append.1 (hp.subset ha) with h | h
  · exact le_of_lt (hlt a h)
  · exact le_of_eq (List.eq_of_mem_replicate h)

lemma good_count {D t : ℕ} {x : List ℕ} (hg : Good D t x) (a : ℕ) (h : 2 ≤ x.count a) :
    a = t := by
  obtain ⟨l, hp, hl, hlt⟩ := hg
  by_contra hne
  rw [hp.count_eq, List.count_append, List.count_replicate] at h
  have h1 : l.count a ≤ 1 := List.nodup_iff_count_le_one.1 hl a
  have h2 : (t == a) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact fun h' => hne h'.symm
  rw [h2] at h
  simp at h
  omega

lemma good_small {D t : ℕ} {x : List ℕ} (hg : Good D t x) (hlen : x.length ≤ D) :
    ∀ a ∈ x, a = t := by
  obtain ⟨l, hp, hl, hlt⟩ := hg
  have h1 := hp.length_eq
  simp only [List.length_append, List.length_replicate] at h1
  have hl0 : l = [] := List.length_eq_zero_iff.1 (by omega)
  subst hl0
  intro a ha
  exact List.eq_of_mem_replicate (by simpa using hp.subset ha)

lemma good_sorted {D t : ℕ} {x : List ℕ} (hg : Good D t x) (hlen : x.length ≤ D) :
    x.Pairwise (· ≤ ·) := by
  have h := good_small hg hlen
  have hx : x = List.replicate x.length t := List.eq_replicate_iff.2 ⟨rfl, h⟩
  rw [hx]
  exact List.pairwise_replicate.2 (Or.inr le_rfl)

lemma mem_of_mem_rest {X Y : List ℕ} {z y : ℕ} (hy : y ∈ X ++ Y) : y ∈ X ++ z :: Y := by
  rw [List.mem_append] at hy ⊢
  rcases hy with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_cons_of_mem _ h)

/-- Removing the smallest letter (when it is not the only letter) keeps the type. -/
lemma good_rest {D t : ℕ} {X Y : List ℕ} {z : ℕ} (hg : Good D t (X ++ z :: Y))
    (hz : ∀ y ∈ X ++ Y, z < y) (hne : X ++ Y ≠ []) : Good D t (X ++ Y) := by
  have hle := good_le hg
  obtain ⟨l, hp, hl, hlt⟩ := hg
  have hzt : z < t := by
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
    have h1 := hz y hy
    have h2 := hle y (mem_of_mem_rest hy)
    omega
  have hzl : z ∈ l := by
    have : z ∈ l ++ List.replicate D t := hp.subset (by simp)
    rcases List.mem_append.1 this with h | h
    · exact h
    · exact absurd (List.eq_of_mem_replicate h) (by omega)
  have hp2 : List.Perm (X ++ Y) (l.erase z ++ List.replicate D t) := by
    have h1 : List.Perm (z :: (X ++ Y)) (z :: (l.erase z ++ List.replicate D t)) :=
      (List.perm_middle.symm.trans hp).trans ((List.perm_cons_erase hzl).append_right _)
    exact h1.cons_inv
  exact ⟨l.erase z, hp2, hl.erase z, fun a ha => hlt a (List.mem_of_mem_erase ha)⟩

/-- A word of the type with at least one small letter splits at its smallest letter. -/
lemma split_min_good {D t : ℕ} {x : List ℕ} (hg : Good D t x) (hlen : D + 1 ≤ x.length) :
    ∃ X Y z, x = X ++ z :: Y ∧ (∀ y ∈ X ++ Y, z < y) ∧ Good D t (X ++ Y) := by
  obtain ⟨l, hp, hl, hlt⟩ := hg
  have hlen' : x.length = l.length + D := by simpa using hp.length_eq
  have hne : l ≠ [] := by
    intro h
    subst h
    simp at hlen'
    omega
  obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨z, hzl, hzmin⟩ := Finset.exists_min_image l.toFinset id ⟨a0, List.mem_toFinset.2 ha0⟩
  have hzl' : z ∈ l := List.mem_toFinset.1 hzl
  have hzx : z ∈ x := hp.symm.subset (List.mem_append_left _ hzl')
  obtain ⟨X, Y, rfl⟩ := List.append_of_mem hzx
  have hp2 : List.Perm (X ++ Y) (l.erase z ++ List.replicate D t) := by
    have h1 : List.Perm (z :: (X ++ Y)) (z :: (l.erase z ++ List.replicate D t)) :=
      (List.perm_middle.symm.trans hp).trans ((List.perm_cons_erase hzl').append_right _)
    exact h1.cons_inv
  refine ⟨X, Y, z, rfl, ?_, l.erase z, hp2, hl.erase z,
    fun a ha => hlt a (List.mem_of_mem_erase ha)⟩
  intro y hy
  rcases List.mem_append.1 (hp2.subset hy) with h | h
  · have hyz : y ≠ z := ((List.Nodup.mem_erase_iff hl).1 h).1
    have := hzmin y (List.mem_toFinset.2 (List.mem_of_mem_erase h))
    simp only [id] at this
    omega
  · rw [List.eq_of_mem_replicate h]
    exact hlt z hzl'

/-! The lower bound -/

/-- One sorting move on a window lowers `Psi` by at most one, provided that a letter equal to the
moving letter `z` is never larger than `z`. -/
lemma psi_step (P : List ℕ) (I x y z : ℕ) (hx : x ≠ z ∨ y ≤ z) (hy : y ≠ z ∨ x ≤ z) :
    PhiAux P [x, y, z] + (I + inv [x, y, z]) % 2 ≤
      PhiAux P [z, x, y] + (I + inv [z, x, y]) % 2 + 1 := by
  simp only [PhiAux, inv, List.countP_cons, List.countP_nil]
  split_ifs <;> simp_all <;> omega

lemma psi_move {D t : ℕ} {w w' : List ℕ} (h : Move w w') (hg : Good D t w) :
    Psi w ≤ Psi w' + 1 := by
  obtain ⟨u, v, x, y, z, rfl, rfl⟩ := h
  have hle := good_le hg
  have hc := good_count hg
  have hyt : y ≤ t := hle y (by simp)
  have hxt : x ≤ t := hle x (by simp)
  have hx : x ≠ z ∨ y ≤ z := by
    by_cases hxz : x = z
    · right
      subst hxz
      have h2 : 2 ≤ (u ++ [x, y, x] ++ v).count x := by
        simp [List.count_append, List.count_cons]
        omega
      have := hc x h2
      omega
    · exact Or.inl hxz
  have hy : y ≠ z ∨ x ≤ z := by
    by_cases hyz : y = z
    · right
      subst hyz
      have h2 : 2 ≤ (u ++ [x, y, y] ++ v).count y := by
        simp [List.count_append, List.count_cons]
        omega
      have := hc y h2
      omega
    · exact Or.inl hyz
  have hp3 : List.Perm [x, y, z] [z, x, y] := List.perm_append_singleton z [x, y]
  have e1 : Phi (u ++ [x, y, z] ++ v) = PhiAux [] u + (PhiAux (u.reverse ++ []) [x, y, z] +
      PhiAux ([x, y, z].reverse ++ (u.reverse ++ [])) v) := by
    unfold Phi
    rw [List.append_assoc, phiAux_append, phiAux_append]
  have e2 : Phi (u ++ [z, x, y] ++ v) = PhiAux [] u + (PhiAux (u.reverse ++ []) [z, x, y] +
      PhiAux ([z, x, y].reverse ++ (u.reverse ++ [])) v) := by
    unfold Phi
    rw [List.append_assoc, phiAux_append, phiAux_append]
  have e3 : PhiAux ([x, y, z].reverse ++ (u.reverse ++ [])) v =
      PhiAux ([z, x, y].reverse ++ (u.reverse ++ [])) v :=
    phiAux_perm v _ _ (List.Perm.append_right _
      ((List.reverse_perm _).trans (hp3.trans (List.reverse_perm _).symm)))
  have e4 : inv (u ++ [x, y, z] ++ v) =
      inv u + (inv [x, y, z] + inv v + crossLt [x, y, z] v) + crossLt u ([x, y, z] ++ v) := by
    rw [List.append_assoc, inv_append, inv_append]
  have e5 : inv (u ++ [z, x, y] ++ v) =
      inv u + (inv [z, x, y] + inv v + crossLt [z, x, y] v) + crossLt u ([z, x, y] ++ v) := by
    rw [List.append_assoc, inv_append, inv_append]
  have e6 : crossLt [x, y, z] v = crossLt [z, x, y] v := crossLt_perm_left v hp3
  have e7 : crossLt u ([x, y, z] ++ v) = crossLt u ([z, x, y] ++ v) :=
    crossLt_perm u (List.Perm.append_right _ hp3)
  have key := psi_step (u.reverse ++ [])
    (inv u + inv v + crossLt [z, x, y] v + crossLt u ([z, x, y] ++ v)) x y z hx hy
  unfold Psi
  rw [e1, e2, e3, e4, e5, e6, e7]
  have k1 : (inv u + (inv [x, y, z] + inv v + crossLt [z, x, y] v) + crossLt u ([z, x, y] ++ v)) % 2
      = (inv u + inv v + crossLt [z, x, y] v + crossLt u ([z, x, y] ++ v) + inv [x, y, z]) % 2 := by
    ring_nf
  have k2 : (inv u + (inv [z, x, y] + inv v + crossLt [z, x, y] v) + crossLt u ([z, x, y] ++ v)) % 2
      = (inv u + inv v + crossLt [z, x, y] v + crossLt u ([z, x, y] ++ v) + inv [z, x, y]) % 2 := by
    ring_nf
  rw [k1, k2]
  omega

lemma psi_reachIn {D t : ℕ} : ∀ {k : ℕ} {w w' : List ℕ}, ReachIn k w w' → Good D t w →
    Psi w ≤ Psi w' + k
  | 0, w, w', h, _ => by
    rw [reachIn_zero] at h
    rw [h]
    omega
  | k + 1, w, w', ⟨x, hx, h⟩, hg => by
    have h1 := psi_move hx hg
    have h2 := psi_reachIn h (good_perm hg (move_perm hx))
    omega

/-- The words of the type `(m, D)`: `0, 1, ..., m-1` followed by `D` copies of `m`. -/
def cw (D m : ℕ) : List ℕ := List.range m ++ List.replicate D m

lemma cw_good (D m : ℕ) : Good D m (cw D m) :=
  ⟨List.range m, List.Perm.refl _, List.nodup_range, fun _ ha => List.mem_range.1 ha⟩

lemma cw_length (D m : ℕ) : (cw D m).length = m + D := by
  simp [cw]

lemma cw_sorted (D m : ℕ) : (cw D m).Pairwise (· ≤ ·) := by
  unfold cw
  rw [List.pairwise_append]
  refine ⟨List.pairwise_lt_range.imp le_of_lt, List.pairwise_replicate.2 (Or.inr le_rfl), ?_⟩
  intro a ha b hb
  rw [List.eq_of_mem_replicate hb]
  exact le_of_lt (List.mem_range.1 ha)

lemma psi_cw (D m : ℕ) : Psi (cw D m) = 0 := by
  unfold Psi Phi
  rw [phiAux_sorted _ _ (cw_sorted D m) (by simp), inv_sorted _ (cw_sorted D m)]

/-- `Psi` is a lower bound for the sorting distance to `cw D m`. -/
lemma psi_le_dist {D m : ℕ} {w : List ℕ} (hw : List.Perm w (cw D m))
    (h : ∃ k, ReachIn k w (cw D m)) : Psi w ≤ dist w (cw D m) := by
  have h0 : ReachIn (dist w (cw D m)) w (cw D m) := Nat.sInf_mem h
  have h1 := psi_reachIn h0 (good_perm (cw_good D m) hw.symm)
  rw [psi_cw] at h1
  omega

/-- The budget `floor(L^2/4)`. -/
def B (L : ℕ) : ℕ := L * L / 4

lemma B_succ (L : ℕ) : B (L + 1) = B L + (L + 1) / 2 := by
  unfold B
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' L
  · have h1 : (2 * t + 1) * (2 * t + 1) = 4 * (t * t + t) + 1 := by ring
    have h2 : 2 * t * (2 * t) = 4 * (t * t) := by ring
    rw [h1, h2]
    omega
  · have h1 : (2 * t + 1 + 1) * (2 * t + 1 + 1) = 4 * (t * t + 2 * t + 1) := by ring
    have h2 : (2 * t + 1) * (2 * t + 1) = 4 * (t * t + t) + 1 := by ring
    rw [h1, h2]
    omega

lemma B_mono {a b : ℕ} (h : a ≤ b) : B a ≤ B b :=
  Nat.div_le_div_right (Nat.mul_le_mul h h)

/-- The descending word `k-1, ..., 1, 0`. -/
def desc : ℕ → List ℕ
  | 0 => []
  | k + 1 => k :: desc k

lemma desc_perm : ∀ k, List.Perm (desc k) (List.range k)
  | 0 => by simp [desc]
  | k + 1 => by
    rw [List.range_succ]
    exact ((desc_perm k).cons k).trans (List.perm_append_singleton k (List.range k)).symm

lemma phiAux_desc : ∀ (k : ℕ) (pre : List ℕ), (∀ b ∈ pre, k ≤ b) →
    PhiAux pre (desc k) + B pre.length = B (pre.length + k)
  | 0, pre, _ => by simp [desc, PhiAux]
  | k + 1, pre, h => by
    have hc : pre.countP (fun b => decide (k < b)) = pre.length :=
      List.countP_eq_length.2 (fun b hb => by
        have := h b hb
        simp only [decide_eq_true_eq]
        omega)
    have ih := phiAux_desc k (k :: pre) (fun b hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact le_refl _
      · have := h b hb
        omega)
    simp only [desc, PhiAux, hc]
    simp only [List.length_cons] at ih
    have := B_succ pre.length
    rw [show pre.length + (k + 1) = pre.length + 1 + k by omega]
    omega

lemma phiAux_rep (D t : ℕ) : PhiAux [] (List.replicate D t) = 0 :=
  phiAux_sorted _ _ (List.pairwise_replicate.2 (Or.inr le_rfl)) (by simp)

lemma inv_rep (D t : ℕ) : inv (List.replicate D t) = 0 :=
  inv_sorted _ (List.pairwise_replicate.2 (Or.inr le_rfl))

/-- The reversal `t^D (m-1) ... 1 0` has `Phi = B (m + D) - B D`. -/
lemma phi_far1 (D m : ℕ) : Phi (List.replicate D m ++ desc m) + B D = B (m + D) := by
  unfold Phi
  rw [phiAux_append, phiAux_rep, List.reverse_replicate, List.append_nil]
  have := phiAux_desc m (List.replicate D m) (by
    intro b hb
    rw [List.eq_of_mem_replicate hb])
  simp only [List.length_replicate] at this
  rw [show m + D = D + m by omega]
  omega

/-- The variant `t^(D-1) (m-1) t (m-2) ... 0`, `t = m`. -/
lemma phi_far2 (D' m' : ℕ) (hD : D' % 2 = 1) :
    Phi (List.replicate D' (m' + 1) ++ m' :: (m' + 1) :: desc m') + B (D' + 1) =
      B (m' + 1 + (D' + 1)) := by
  unfold Phi
  have e : List.replicate D' (m' + 1) ++ m' :: (m' + 1) :: desc m' =
      List.replicate D' (m' + 1) ++ ([m', m' + 1] ++ desc m') := by simp
  rw [e, phiAux_append, phiAux_rep, List.reverse_replicate, List.append_nil, phiAux_append]
  have h1 : PhiAux (List.replicate D' (m' + 1)) [m', m' + 1] = (D' + 1) / 2 := by
    have c1 : (List.replicate D' (m' + 1)).countP (fun b => decide (m' < b)) = D' := by
      rw [List.countP_replicate]
      simp
    have c2 : (m' :: List.replicate D' (m' + 1)).countP (fun b => decide (m' + 1 < b)) = 0 := by
      rw [List.countP_eq_zero]
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · simp
      · rw [List.eq_of_mem_replicate hb]
        simp
    simp only [PhiAux, c1, c2]
    omega
  have h2 := phiAux_desc m' ([m', m' + 1].reverse ++ List.replicate D' (m' + 1)) (by
    intro b hb
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · omega
    · omega
    · rw [List.eq_of_mem_replicate hb]
      omega)
  have hl : ([m', m' + 1].reverse ++ List.replicate D' (m' + 1)).length = D' + 2 := by simp
  rw [hl] at h2
  rw [h1]
  have b1 := B_succ (D' + 1)
  rw [show D' + 1 + 1 = D' + 2 by omega] at b1
  rw [show m' + 1 + (D' + 1) = D' + 2 + m' by omega]
  omega

/-- The variant `t^D (m-2) (m-1) (m-3) ... 0`, `t = m`. -/
lemma phi_far3 (D m'' : ℕ) (hD : D % 2 = 1) :
    Phi (List.replicate D (m'' + 2) ++ m'' :: (m'' + 1) :: desc m'') + B D =
      B (m'' + 2 + D) := by
  unfold Phi
  have e : List.replicate D (m'' + 2) ++ m'' :: (m'' + 1) :: desc m'' =
      List.replicate D (m'' + 2) ++ ([m'', m'' + 1] ++ desc m'') := by simp
  rw [e, phiAux_append, phiAux_rep, List.reverse_replicate, List.append_nil, phiAux_append]
  have h1 : PhiAux (List.replicate D (m'' + 2)) [m'', m'' + 1] = 2 * ((D + 1) / 2) := by
    have c1 : (List.replicate D (m'' + 2)).countP (fun b => decide (m'' < b)) = D := by
      rw [List.countP_replicate]
      simp
    have c2 : (m'' :: List.replicate D (m'' + 2)).countP (fun b => decide (m'' + 1 < b)) = D := by
      rw [List.countP_cons, List.countP_replicate]
      simp
    simp only [PhiAux, c1, c2]
    omega
  have h2 := phiAux_desc m'' ([m'', m'' + 1].reverse ++ List.replicate D (m'' + 2)) (by
    intro b hb
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · omega
    · omega
    · rw [List.eq_of_mem_replicate hb]
      omega)
  have hl : ([m'', m'' + 1].reverse ++ List.replicate D (m'' + 2)).length = D + 2 := by simp
  rw [hl] at h2
  rw [h1]
  have b1 := B_succ D
  have b2 := B_succ (D + 1)
  rw [show D + 1 + 1 = D + 2 by omega] at b2
  rw [show m'' + 2 + D = D + 2 + m'' by omega]
  omega

lemma far1_perm (D m : ℕ) : List.Perm (List.replicate D m ++ desc m) (cw D m) :=
  List.perm_append_comm.trans (List.Perm.append_right _ (desc_perm m))

/-- A far word: a rearrangement of `cw D m` with `Psi = B (m + D) - B D + 1`. -/
theorem exists_far {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) :
    ∃ F, List.Perm F (cw D m) ∧ Psi F + B D = B (m + D) + 1 := by
  by_cases hI : inv (List.replicate D m ++ desc m) % 2 = 1
  · refine ⟨_, far1_perm D m, ?_⟩
    unfold Psi
    have := phi_far1 D m
    omega
  · rcases Nat.mod_two_eq_zero_or_one D with hDe | hDo
    · -- `D` even
      obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have e1 : List.replicate (D' + 1) (m' + 1) ++ desc (m' + 1) =
          List.replicate D' (m' + 1) ++ (m' + 1) :: m' :: desc m' := by
        rw [List.replicate_succ']
        simp [desc]
      have hinv := inv_swap_lt (List.replicate D' (m' + 1)) (desc m') (show m' < m' + 1 by omega)
      rw [← e1] at hinv
      refine ⟨List.replicate D' (m' + 1) ++ m' :: (m' + 1) :: desc m', ?_, ?_⟩
      · refine List.Perm.trans ?_ (far1_perm (D' + 1) (m' + 1))
        rw [e1]
        exact List.Perm.append_left _ (List.Perm.swap (m' + 1) m' _)
      · unfold Psi
        have := phi_far2 D' m' (by omega)
        omega
    · -- `D` odd
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm1 : m = 1 := by omega
        subst hm1
        apply hI
        have : inv (List.replicate D 1 ++ desc 1) = D := by
          rw [inv_append, inv_rep]
          simp [desc, inv, crossLt, List.map_replicate, List.sum_replicate]
        omega
      obtain ⟨m'', rfl⟩ : ∃ m'', m = m'' + 2 := ⟨m - 2, by omega⟩
      have e1 : List.replicate D (m'' + 2) ++ desc (m'' + 2) =
          List.replicate D (m'' + 2) ++ (m'' + 1) :: m'' :: desc m'' := by
        simp [desc]
      have hinv := inv_swap_lt (List.replicate D (m'' + 2)) (desc m'')
        (show m'' < m'' + 1 by omega)
      rw [← e1] at hinv
      refine ⟨List.replicate D (m'' + 2) ++ m'' :: (m'' + 1) :: desc m'', ?_, ?_⟩
      · refine List.Perm.trans ?_ (far1_perm D (m'' + 2))
        rw [e1]
        exact List.Perm.append_left _ (List.Perm.swap (m'' + 1) m'' _)
      · unfold Psi
        have := phi_far3 D m'' hDo
        omega

/-! The upper bound -/

/-- `Sorts m x`: the word `x` reaches a weakly increasing word in at most `m` sorting moves. -/
def Sorts (m : ℕ) (x : List ℕ) : Prop :=
  ∃ v, ReachLe m x v ∧ v.Pairwise (· ≤ ·)

/-- The cost of moving the smallest letter from position `p` to the front. -/
def cost (p : ℕ) : ℕ := if p % 2 = 0 then p / 2 else (p + 1) / 2 + 1

/-- The budget for length `L ≥ D + 1`: `B L - B D + 1`. -/
def U (D L : ℕ) : ℕ := B L + 1 - B D

/-- Slack class S1: the smallest letter stands where its peel gains at least one move (at the
base length `D + 1`, where the budget has one spare move, at least zero moves). -/
def S1 (D : ℕ) (x : List ℕ) : Prop :=
  ∃ X Y z, x = X ++ z :: Y ∧ (∀ y ∈ X ++ Y, z < y) ∧
    cost X.length + 1 ≤ x.length / 2 + (if x.length = D + 1 then 1 else 0)

/-- Slack class S2: odd length at least `D + 2`, the smallest letter is last, and the rest is
in S1. -/
def S2 (D : ℕ) (x : List ℕ) : Prop :=
  ∃ u z, x = u ++ [z] ∧ (∀ y ∈ u, z < y) ∧ x.length % 2 = 1 ∧ D + 2 ≤ x.length ∧ S1 D u

/-- The induction hypothesis below length `L`. -/
def IndHyp (D t L : ℕ) : Prop :=
  ∀ x : List ℕ, x.length < L → Good D t x → D + 1 ≤ x.length →
    Sorts (U D x.length) x ∧ (S1 D x → Sorts (U D x.length - 1) x) ∧
      (S2 D x → Sorts (U D x.length - 1) x)

lemma U_base (D : ℕ) : U D (D + 1) = (D + 1) / 2 + 1 := by
  unfold U
  have := B_succ D
  omega

lemma U_succ {D L : ℕ} (h : D + 1 ≤ L - 1) : U D L = U D (L - 1) + L / 2 := by
  unfold U
  have h1 := B_succ (L - 1)
  rw [show L - 1 + 1 = L by omega] at h1
  have h2 := B_mono h
  have h3 := B_mono (show D ≤ D + 1 by omega)
  omega

lemma U_pos {D L : ℕ} (h : D ≤ L) : 1 ≤ U D L := by
  unfold U
  have := B_mono h
  omega

lemma sorts_mono {m m' : ℕ} {x : List ℕ} (h : Sorts m x) (hm : m ≤ m') : Sorts m' x := by
  obtain ⟨v, ⟨k, hk, hr⟩, hv⟩ := h
  exact ⟨v, ⟨k, hk.trans hm, hr⟩, hv⟩

/-- Lifting: after the smallest letter `z` is at the front, sort the rest. -/
lemma sorts_lift {c m : ℕ} {x rest : List ℕ} {z : ℕ} (h : ReachIn c x (z :: rest))
    (hz : ∀ y ∈ rest, z < y) (hs : Sorts m rest) : Sorts (c + m) x := by
  obtain ⟨v, ⟨k, hk, hr⟩, hv⟩ := hs
  have h1 := reachIn_append hr [z] []
  simp only [List.append_nil, List.singleton_append] at h1
  refine ⟨z :: v, ⟨c + k, by omega, reachIn_trans h h1⟩, ?_⟩
  rw [List.pairwise_cons]
  exact ⟨fun y hy => le_of_lt (hz y ((reachIn_perm hr).symm.subset hy)), hv⟩

/-- Peel step, even position: the letter `z` reaches the front in `X.length / 2` moves. -/
lemma peel_even (X Y : List ℕ) (z k : ℕ) (h : X.length = 2 * k) :
    ReachIn k (X ++ z :: Y) (z :: (X ++ Y)) := by
  simpa using jumpsL k [] X Y z h

/-- Peel step, odd position: `(X.length + 1)/2 + 1` moves, and one chosen adjacent pair of the
rest, starting at index at most `X.length`, is transposed. -/
lemma peel_odd (X Y A C : List ℕ) (z a b k : ℕ) (h : X.length = 2 * k + 1)
    (hXY : X ++ Y = A ++ a :: b :: C) (hA : A.length ≤ X.length) :
    ReachIn (k + 2) (X ++ z :: Y) (z :: (A ++ b :: a :: C)) := by
  have key : ∃ c', X = A ++ c' ∧ a :: b :: C = c' ++ Y := by
    rcases List.append_eq_append_iff.1 hXY with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · have : a'.length = 0 := by
        have := congrArg List.length h1
        simp at this
        omega
      obtain rfl : a' = [] := List.length_eq_zero_iff.1 this
      exact ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
    · exact ⟨c', h1, h2⟩
  obtain ⟨c', rfl, hc'⟩ := key
  simp only [List.length_append] at h hA
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' A.length
  · have hc : c'.length = 2 * (k - t) + 1 := by omega
    match c', hc, hc' with
    | a0 :: c'', hc, hc' =>
      simp only [List.cons_append, List.cons.injEq] at hc'
      obtain ⟨h0, hc'⟩ := hc'
      subst h0
      simp only [List.length_cons] at hc
      have h1 := jumpsL (k - t) (A ++ [a]) c'' Y z (by omega)
      rw [← hc'] at h1
      have h2 := mv A C a z b
      have h3 := jumpsL (t + 1) [] (A ++ [b, a]) C z (by simp; omega)
      have h4 := reachIn_trans' (reachIn_trans' h1 (by simp) h2) (by simp) h3
      rw [show k - t + 1 + (t + 1) = k + 2 by omega] at h4
      simpa using h4
  · have hc : c'.length = 2 * (k - t) := by omega
    have h1 := jumpsL (k - t) A c' Y z hc
    rw [← hc'] at h1
    have h2 := mv A C z a b
    have h3 := jumpsL (t + 1) [] (A ++ [b]) (a :: C) z (by simp; omega)
    have h4 := reachIn_trans' (reachIn_trans' h1 (by simp) h2) (by simp) h3
    rw [show k - t + 1 + (t + 1) = k + 2 by omega] at h4
    simpa using h4

lemma hC_cost_even {p : ℕ} (h : p % 2 = 0) : cost p = p / 2 := by
  simp [cost, h]

lemma hC_cost_odd {p : ℕ} (h : p % 2 = 1) : cost p = (p + 1) / 2 + 1 := by
  simp [cost, h]

lemma cost_le {p L : ℕ} (h : p + 1 ≤ L) : cost p ≤ L / 2 + 1 := by
  unfold cost
  split_ifs <;> omega

lemma hC_sorts_refl {x : List ℕ} (m : ℕ) (h : x.Pairwise (· ≤ ·)) : Sorts m x :=
  ⟨x, ⟨0, Nat.zero_le _, reachIn_zero.2 rfl⟩, h⟩

lemma hC_two {l : List ℕ} (h : 2 ≤ l.length) : ∃ a b C, l = a :: b :: C := by
  rcases l with _ | ⟨a, _ | ⟨b, C⟩⟩
  · simp at h
  · simp at h
  · exact ⟨a, b, C, rfl⟩

lemma hC_swap_perm (A C : List ℕ) (a b : ℕ) :
    List.Perm (A ++ b :: a :: C) (A ++ a :: b :: C) :=
  List.Perm.append_left A (List.Perm.swap a b C)

/-- Peel at an even position. -/
lemma hC_peelE {X Y : List ℕ} {z m : ℕ} (hz : ∀ y ∈ X ++ Y, z < y) (hp : X.length % 2 = 0)
    (hs : Sorts m (X ++ Y)) : Sorts (X.length / 2 + m) (X ++ z :: Y) :=
  sorts_lift (peel_even X Y z (X.length / 2) (by omega)) hz hs

/-- Peel at an odd position, with the swap of one adjacent pair of the rest. -/
lemma hC_peelO {X Y A C : List ℕ} {z a b m : ℕ} (hz : ∀ y ∈ X ++ Y, z < y)
    (hp : X.length % 2 = 1) (hXY : X ++ Y = A ++ a :: b :: C) (hA : A.length ≤ X.length)
    (hs : Sorts m (A ++ b :: a :: C)) : Sorts ((X.length + 1) / 2 + 1 + m) (X ++ z :: Y) := by
  have h1 := peel_odd X Y A C z a b (X.length / 2) (by omega) hXY hA
  rw [show (X.length + 1) / 2 + 1 = X.length / 2 + 2 by omega]
  refine sorts_lift h1 ?_ hs
  intro y hy
  apply hz
  rw [hXY]
  exact (hC_swap_perm A C a b).subset hy

/-- The base length `D + 1`: after the peel the rest is `t^D`, already sorted. -/
lemma base_peel {D t : ℕ} (hD : 2 ≤ D) {X Y : List ℕ} {z : ℕ} (hz : ∀ y ∈ X ++ Y, z < y)
    (hg : Good D t (X ++ Y)) (hlen : (X ++ Y).length = D) :
    Sorts (cost X.length) (X ++ z :: Y) := by
  rcases Nat.mod_two_eq_zero_or_one X.length with hp | hp
  · rw [hC_cost_even hp]
    have := hC_peelE (m := 0) hz hp (hC_sorts_refl 0 (good_sorted hg (by omega)))
    simpa using this
  · rw [hC_cost_odd hp]
    obtain ⟨a, b, C, hab⟩ := hC_two (l := X ++ Y) (by omega)
    have hXY : X ++ Y = [] ++ a :: b :: C := hab
    have hg2 : Good D t ([] ++ b :: a :: C) :=
      good_perm hg (by rw [hXY]; exact (hC_swap_perm [] C a b).symm)
    have hlen2 : ([] ++ b :: a :: C).length ≤ D := by
      rw [← hlen, hab]
      simp
    have := hC_peelO (m := 0) hz hp hXY (by simp) (hC_sorts_refl 0 (good_sorted hg2 hlen2))
    simpa using this

lemma s1_intro {D : ℕ} {x X Y : List ℕ} {z : ℕ} (hx : x = X ++ z :: Y)
    (hz : ∀ y ∈ X ++ Y, z < y) (hc : cost X.length + 1 ≤ x.length / 2) : S1 D x :=
  ⟨X, Y, z, hx, hz, by split_ifs <;> omega⟩

/-- Even peel, then the budget on the rest. -/
lemma hC_T_even {D t L : ℕ} (ih : IndHyp D t L) {X Y : List ℕ} {z : ℕ}
    (hz : ∀ y ∈ X ++ Y, z < y) (hL : (X ++ z :: Y).length = L) (hgr : Good D t (X ++ Y))
    (hL2 : D + 2 ≤ L) (hp : X.length % 2 = 0) :
    Sorts (X.length / 2 + U D (L - 1)) (X ++ z :: Y) := by
  have hL' : X.length + Y.length + 1 = L := by simp at hL; omega
  have hlen : (X ++ Y).length = L - 1 := by rw [List.length_append]; omega
  have hr := (ih (X ++ Y) (by omega) hgr (by omega)).1
  rw [hlen] at hr
  exact hC_peelE hz hp hr

/-- Odd peel with the default swap `j = 0`, then the budget on the rest. -/
lemma hC_T_odd {D t L : ℕ} (ih : IndHyp D t L) {X Y : List ℕ} {z : ℕ}
    (hz : ∀ y ∈ X ++ Y, z < y) (hL : (X ++ z :: Y).length = L) (hgr : Good D t (X ++ Y))
    (hL2 : D + 2 ≤ L) (hp : X.length % 2 = 1) (h3 : 3 ≤ L) :
    Sorts ((X.length + 1) / 2 + 1 + U D (L - 1)) (X ++ z :: Y) := by
  have hL' : X.length + Y.length + 1 = L := by simp at hL; omega
  have hlen : (X ++ Y).length = L - 1 := by rw [List.length_append]; omega
  obtain ⟨a, b, C, hab⟩ := hC_two (l := X ++ Y) (by omega)
  have hXY : X ++ Y = [] ++ a :: b :: C := hab
  have hg2 : Good D t ([] ++ b :: a :: C) :=
    good_perm hgr (by rw [hXY]; exact (hC_swap_perm [] C a b).symm)
  have hlen2 : ([] ++ b :: a :: C).length = L - 1 := by
    rw [← hlen, hab]
    simp
  have hr := (ih ([] ++ b :: a :: C) (by omega) hg2 (by omega)).1
  rw [hlen2] at hr
  exact hC_peelO hz hp hXY (by simp) hr

/-- Case (a): the min of the rest at an odd position `p1`; swap at `p1 - 1`. -/
lemma hC_caseA {D : ℕ} (X1 Y1 : List ℕ) (z1 : ℕ) (hz : ∀ y ∈ X1 ++ Y1, z1 < y)
    (hp : X1.length % 2 = 1) :
    ∃ A C a b, X1 ++ z1 :: Y1 = A ++ a :: b :: C ∧ S1 D (A ++ b :: a :: C) := by
  rcases List.eq_nil_or_concat' X1 with h | ⟨A, a, rfl⟩
  · subst h
    simp at hp
  · refine ⟨A, Y1, a, z1, by simp, s1_intro (X := A) (Y := a :: Y1) (z := z1) rfl ?_ ?_⟩
    · intro y hy
      apply hz
      simp at hy ⊢
      tauto
    · have hA : A.length % 2 = 0 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hp
        omega
      rw [hC_cost_even hA]
      simp only [List.length_append, List.length_cons]
      omega

/-- Case (b), `p1 ≥ 2`: swap at `0`. -/
lemma hC_caseB1 {D : ℕ} (a b : ℕ) (X1 Y1 : List ℕ) (z1 : ℕ)
    (hz : ∀ y ∈ (a :: b :: X1) ++ Y1, z1 < y)
    (hp : (a :: b :: X1).length % 2 = 0) (hY : 1 ≤ Y1.length) :
    S1 D (b :: a :: (X1 ++ z1 :: Y1)) := by
  refine s1_intro (X := b :: a :: X1) (Y := Y1) (z := z1) (by simp) ?_ ?_
  · intro y hy
    apply hz
    simp at hy ⊢
    tauto
  · have hA : (b :: a :: X1).length % 2 = 0 := by
      simp only [List.length_cons] at hp ⊢
      omega
    rw [hC_cost_even hA]
    simp only [List.length_append, List.length_cons]
    omega

/-- Case (b), `p1 = 0`: swap at `1`. -/
lemma hC_caseB0 {D : ℕ} (a b z1 : ℕ) (C : List ℕ) (hz : ∀ y ∈ a :: b :: C, z1 < y) :
    S1 D ([z1] ++ b :: a :: C) := by
  refine s1_intro (X := []) (Y := b :: a :: C) (z := z1) (by simp) ?_ ?_
  · intro y hy
    apply hz
    simp at hy ⊢
    tauto
  · rw [hC_cost_even (by simp)]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- Case (c): the rest is `v ++ [z1]`, with `z1` its min and `v` of even length. -/
lemma hC_caseC {D t : ℕ} (hD : 2 ≤ D) (X1 : List ℕ) (z1 : ℕ) (hz1 : ∀ y ∈ X1 ++ [], z1 < y)
    (hp : X1.length % 2 = 0) (hm : D + 1 ≤ (X1 ++ [z1]).length) (hg : Good D t (X1 ++ [])) :
    ∃ A C a b, X1 ++ [z1] = A ++ a :: b :: C ∧
      (S1 D (A ++ b :: a :: C) ∨ S2 D (A ++ b :: a :: C)) := by
  have hz1' : ∀ y ∈ X1, z1 < y := by simpa using hz1
  have hg1 : Good D t X1 := by simpa using hg
  have hX1 : D ≤ X1.length := by simp at hm; omega
  by_cases hXD : X1.length = D
  · -- `v = t^D`: any swap keeps the min last, at the even position `D` of the base length
    obtain ⟨a, b, C, rfl⟩ := hC_two (l := X1) (by omega)
    refine ⟨[], C ++ [z1], a, b, by simp, Or.inl ?_⟩
    refine ⟨b :: a :: C, [], z1, by simp, ?_, ?_⟩
    · intro y hy
      apply hz1'
      simp at hy ⊢
      tauto
    · have hlen : ([] ++ b :: a :: (C ++ [z1])).length = D + 1 := by
        simp only [List.length_cons] at hXD
        simp
        omega
      rw [hlen, if_pos rfl]
      have hlen' : (b :: a :: C).length = D := by
        simp only [List.length_cons] at hXD ⊢
        omega
      rw [hlen', hC_cost_even (by omega)]
      omega
  · obtain ⟨X2, Y2, z2, rfl, hz2, -⟩ := split_min_good hg1 (by omega)
    rcases Nat.mod_two_eq_zero_or_one X2.length with hq | hq
    · rcases X2 with _ | ⟨a, _ | ⟨b, X2'⟩⟩
      · rcases Y2 with _ | ⟨c, _ | ⟨d, C⟩⟩
        · simp at hX1 hXD
          omega
        · simp at hX1 hXD
          omega
        · refine ⟨[z2], C ++ [z1], c, d, by simp, Or.inr ?_⟩
          refine ⟨z2 :: d :: c :: C, z1, by simp, ?_, ?_, ?_, ?_⟩
          · intro y hy
            apply hz1'
            simp at hy ⊢
            tauto
          · simp only [List.length_append, List.length_cons, List.length_nil, List.nil_append]
              at hp ⊢
            omega
          · simp only [List.length_append, List.length_cons, List.length_nil, List.nil_append]
              at hX1 hXD ⊢
            omega
          · refine s1_intro (X := []) (Y := d :: c :: C) (z := z2) rfl ?_ ?_
            · intro y hy
              apply hz2
              simp at hy ⊢
              tauto
            · rw [hC_cost_even (by simp)]
              simp only [List.length_cons, List.length_nil]
              omega
      · simp at hq
      · refine ⟨[], X2' ++ z2 :: Y2 ++ [z1], a, b, by simp, Or.inr ?_⟩
        refine ⟨(b :: a :: X2') ++ z2 :: Y2, z1, by simp, ?_, ?_, ?_, ?_⟩
        · intro y hy
          apply hz1'
          simp at hy ⊢
          tauto
        · simp only [List.length_append, List.length_cons, List.length_nil, List.nil_append]
            at hp ⊢
          omega
        · simp only [List.length_append, List.length_cons, List.length_nil, List.nil_append]
            at hX1 hXD ⊢
          omega
        · refine s1_intro (X := b :: a :: X2') (Y := Y2) (z := z2) rfl ?_ ?_
          · intro y hy
            apply hz2
            simp at hy ⊢
            tauto
          · have hA : (b :: a :: X2').length % 2 = 0 := by
              simp only [List.length_cons] at hq ⊢
              omega
            rw [hC_cost_even hA]
            simp only [List.length_append, List.length_cons] at hp ⊢
            omega
    · rcases List.eq_nil_or_concat' X2 with h | ⟨A, a, rfl⟩
      · subst h
        simp at hq
      · refine ⟨A, Y2 ++ [z1], a, z2, by simp, Or.inr ?_⟩
        refine ⟨A ++ z2 :: a :: Y2, z1, by simp, ?_, ?_, ?_, ?_⟩
        · intro y hy
          apply hz1'
          simp at hy ⊢
          tauto
        · simp only [List.length_append, List.length_cons, List.length_nil] at hp ⊢
          omega
        · simp only [List.length_append, List.length_cons, List.length_nil] at hX1 hXD ⊢
          omega
        · refine s1_intro (X := A) (Y := a :: Y2) (z := z2) rfl ?_ ?_
          · intro y hy
            apply hz2
            simp at hy ⊢
            tauto
          · have hA : A.length % 2 = 0 := by
              simp only [List.length_append, List.length_cons, List.length_nil] at hq
              omega
            rw [hC_cost_even hA]
            simp only [List.length_append, List.length_cons]
            omega

/-- The harmful case: some swap puts the rest into `S1` or `S2`. -/
lemma hC_harm {D t : ℕ} (hD : 2 ≤ D) (u : List ℕ) (hg : Good D t u) (hm : D + 1 ≤ u.length) :
    ∃ A C a b, u = A ++ a :: b :: C ∧ (S1 D (A ++ b :: a :: C) ∨ S2 D (A ++ b :: a :: C)) := by
  obtain ⟨X1, Y1, z1, rfl, hz1, hg1⟩ := split_min_good hg hm
  rcases Nat.mod_two_eq_zero_or_one X1.length with hp | hp
  · rcases Nat.eq_zero_or_pos Y1.length with hY | hY
    · have hY0 : Y1 = [] := List.length_eq_zero_iff.1 hY
      subst hY0
      exact hC_caseC hD X1 z1 hz1 hp hm hg1
    · rcases X1 with _ | ⟨a, _ | ⟨b, X1'⟩⟩
      · rcases Y1 with _ | ⟨c, _ | ⟨d, C⟩⟩
        · simp at hY
        · simp at hm
          omega
        · exact ⟨[z1], C, c, d, by simp, Or.inl (hC_caseB0 c d z1 C (by simpa using hz1))⟩
      · simp at hp
      · exact ⟨[], X1' ++ z1 :: Y1, a, b, by simp,
          Or.inl (hC_caseB1 a b X1' Y1 z1 hz1 hp hY)⟩
  · obtain ⟨A, C, a, b, h1, h2⟩ := hC_caseA (D := D) X1 Y1 z1 hz1 hp
    exact ⟨A, C, a, b, h1, Or.inl h2⟩

/-- Harmful peel (`L` even with `p = L - 1`, or `L` odd with `p = L - 2`). -/
lemma hC_T_harm {D t L : ℕ} (hD : 2 ≤ D) (ih : IndHyp D t L) {X Y : List ℕ} {z : ℕ}
    (hz : ∀ y ∈ X ++ Y, z < y) (hL : (X ++ z :: Y).length = L) (hgr : Good D t (X ++ Y))
    (hL2 : D + 2 ≤ L) (hp : X.length % 2 = 1) (hpos : L - 2 ≤ X.length) :
    Sorts ((X.length + 1) / 2 + 1 + (U D (L - 1) - 1)) (X ++ z :: Y) := by
  have hL' : X.length + Y.length + 1 = L := by simp at hL; omega
  have hlen : (X ++ Y).length = L - 1 := by rw [List.length_append]; omega
  obtain ⟨A, C, a, b, hXY, hS⟩ := hC_harm hD (X ++ Y) hgr (by omega)
  have hg2 : Good D t (A ++ b :: a :: C) :=
    good_perm hgr (by rw [hXY]; exact (hC_swap_perm A C a b).symm)
  have hlen2 : (A ++ b :: a :: C).length = L - 1 := by
    rw [← hlen, hXY]
    simp
  have hA : A.length ≤ X.length := by
    have := congrArg List.length hXY
    simp only [List.length_append, List.length_cons] at this
    omega
  have hr : Sorts (U D (L - 1) - 1) (A ++ b :: a :: C) := by
    have h := ih (A ++ b :: a :: C) (by omega) hg2 (by omega)
    rw [hlen2] at h
    rcases hS with hS | hS
    · exact h.2.1 hS
    · exact h.2.2 hS
  exact hC_peelO hz hp hXY hA hr

lemma rest_ne {X Y : List ℕ} (h : 1 ≤ X.length + Y.length) : X ++ Y ≠ [] := by
  intro h0
  have := congrArg List.length h0
  simp only [List.length_append, List.length_nil] at this
  omega

lemma stepS1 {D t L : ℕ} (hD : 2 ≤ D) (ih : IndHyp D t L) {x : List ℕ} (hL : x.length = L)
    (hg : Good D t x) (hL1 : D + 1 ≤ L) (hs : S1 D x) : Sorts (U D L - 1) x := by
  obtain ⟨X, Y, z, rfl, hz, hc⟩ := hs
  have hL' : X.length + Y.length + 1 = L := by simp at hL; omega
  rw [hL] at hc
  have hgr : Good D t (X ++ Y) := good_rest hg hz (rest_ne (by omega))
  by_cases hbase : L = D + 1
  · rw [if_pos hbase] at hc
    have h1 := base_peel hD hz hgr (by simp; omega)
    subst hbase
    rw [U_base]
    exact sorts_mono h1 (by omega)
  · rw [if_neg hbase] at hc
    have hU := U_succ (D := D) (L := L) (by omega)
    rcases Nat.mod_two_eq_zero_or_one X.length with hp | hp
    · rw [hC_cost_even hp] at hc
      exact sorts_mono (hC_T_even ih hz hL hgr (by omega) hp) (by omega)
    · rw [hC_cost_odd hp] at hc
      exact sorts_mono (hC_T_odd ih hz hL hgr (by omega) hp (by omega)) (by omega)

lemma stepS2 {D t L : ℕ} (hD : 2 ≤ D) (ih : IndHyp D t L) {x : List ℕ} (hL : x.length = L)
    (hg : Good D t x) (hs : S2 D x) : Sorts (U D L - 1) x := by
  obtain ⟨u, z, rfl, hz, hodd, hL2, hu⟩ := hs
  have hL' : u.length + 1 = L := by simp at hL; omega
  have hodd' : u.length % 2 = 0 := by simp at hodd; omega
  have hz' : ∀ y ∈ u ++ [], z < y := by simpa using hz
  have hgu : Good D t u := by
    have := good_rest (X := u) (Y := []) (z := z) (by simpa using hg) hz'
      (rest_ne (by simp; omega))
    simpa using this
  have hr := (ih u (by omega) hgu (by omega)).2.1 hu
  have h1 := peel_even u [] z (u.length / 2) (by omega)
  rw [List.append_nil] at h1
  have h2 := sorts_lift h1 hz hr
  have hU := U_succ (D := D) (L := L) (by omega)
  have hU1 := U_pos (D := D) (L := L - 1) (by omega)
  have hBu : U D u.length = U D (L - 1) := by rw [show u.length = L - 1 by omega]
  exact sorts_mono h2 (by omega)

lemma stepT {D t L : ℕ} (hD : 2 ≤ D) (ih : IndHyp D t L) {x : List ℕ} (hL : x.length = L)
    (hg : Good D t x) (hL1 : D + 1 ≤ L) : Sorts (U D L) x := by
  obtain ⟨X, Y, z, rfl, hz, hgr⟩ := split_min_good hg (by omega)
  have hL' : X.length + Y.length + 1 = L := by simp at hL; omega
  by_cases hbase : L = D + 1
  · have h1 := base_peel hD hz hgr (by simp; omega)
    subst hbase
    rw [U_base]
    exact sorts_mono h1 (cost_le (L := D + 1) (by omega))
  · have hU := U_succ (D := D) (L := L) (by omega)
    have hU1 := U_pos (D := D) (L := L - 1) (by omega)
    rcases Nat.mod_two_eq_zero_or_one X.length with hp | hp
    · exact sorts_mono (hC_T_even ih hz hL hgr (by omega) hp) (by omega)
    · by_cases hh : L - 2 ≤ X.length
      · exact sorts_mono (hC_T_harm hD ih hz hL hgr (by omega) hp hh) (by omega)
      · exact sorts_mono (hC_T_odd ih hz hL hgr (by omega) hp (by omega)) (by omega)

theorem main_ind {D t : ℕ} (hD : 2 ≤ D) : ∀ (L : ℕ) (x : List ℕ), x.length = L → Good D t x →
    D + 1 ≤ L → Sorts (U D x.length) x ∧ (S1 D x → Sorts (U D x.length - 1) x) ∧
      (S2 D x → Sorts (U D x.length - 1) x) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ihL =>
    intro x hL hg hL1
    have ih : IndHyp D t L := fun y hy hgy hy1 => ihL y.length hy y rfl hgy hy1
    subst hL
    exact ⟨stepT hD ih rfl hg hL1, fun hs => stepS1 hD ih rfl hg hL1 hs,
      fun hs => stepS2 hD ih rfl hg hs⟩

/-- The upper bound: every rearrangement of `cw D m` is sorted in at most `B (m + D) - B D + 1`
sorting moves. -/
theorem upper {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) (w : List ℕ) (hw : List.Perm w (cw D m)) :
    ReachLe (B (m + D) + 1 - B D) w (cw D m) := by
  have hg : Good D m w := good_perm (cw_good D m) hw.symm
  have hlen : w.length = m + D := by rw [hw.length_eq, cw_length]
  obtain ⟨v, ⟨k, hk, hv⟩, hs⟩ := (main_ind (t := m) hD w.length w rfl hg (by omega)).1
  have hvp : List.Perm v (cw D m) := (reachIn_perm hv).symm.trans hw
  have hveq : v = cw D m := List.Perm.eq_of_pairwise' (r := (· ≤ ·)) hs (cw_sorted D m) hvp
  subst hveq
  refine ⟨k, ?_, hv⟩
  unfold U at hk
  rw [hlen] at hk
  exact hk

/-! The main theorem -/

lemma central_eq (m D : ℕ) : central (m + D) D = cw D m := by
  simp [central, cw]

/-- God's number in terms of `B`. -/
theorem godNumber_eq_B {n D : ℕ} (hD : 2 ≤ D) (hDn : D ≤ n - 1) :
    godNumber n D = B n + 1 - B D := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + D := ⟨n - D, by omega⟩
  have hm : 1 ≤ m := by omega
  unfold godNumber
  rw [central_eq]
  apply le_antisymm
  · apply csSup_le (reach_nonempty _)
    rintro _ ⟨w, ⟨k, hk⟩, rfl⟩
    have hw : List.Perm w (cw D m) := (freach_perm hk).symm
    obtain ⟨j, hj, hr⟩ := upper hD hm w hw
    have : fdist (cw D m) w ≤ j := Nat.sInf_le (freach_iff.2 hr)
    show fdist (cw D m) w ≤ B (m + D) + 1 - B D
    omega
  · obtain ⟨F, hFp, hFpsi⟩ := exists_far hD hm
    obtain ⟨j, hj, hr⟩ := upper hD hm F hFp
    have hreach : ∃ k, FReachIn k (cw D m) F := ⟨j, freach_iff.2 hr⟩
    have h1 : Psi F ≤ fdist (cw D m) F := by
      rw [fdist_eq]
      exact psi_le_dist hFp ⟨j, hr⟩
    have h2 : fdist (cw D m) F ≤
        sSup ((fun w => fdist (cw D m) w) '' {w | ∃ m', FReachIn m' (cw D m) w}) :=
      le_csSup (reach_bdd _) ⟨F, hreach, rfl⟩
    omega

/-- For `2 ≤ D ≤ n - 1` the states reachable from the central state are exactly its
rearrangements. -/
theorem reach_iff_perm {n D : ℕ} (hD : 2 ≤ D) (hDn : D ≤ n - 1) (w : List ℕ) :
    (∃ k, FReachIn k (central n D) w) ↔ List.Perm w (central n D) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + D := ⟨n - D, by omega⟩
  rw [central_eq]
  constructor
  · rintro ⟨k, hk⟩
    exact (freach_perm hk).symm
  · intro hw
    obtain ⟨j, -, hr⟩ := upper hD (by omega) w hw
    exact ⟨j, freach_iff.2 hr⟩

/-- The main theorem: for `3 ≤ n` and `2 ≤ D ≤ n - 1`, God's number of the coset graph is
`floor(n^2/4) - floor(D^2/4) + 1`. -/
theorem godNumber_eq {n D : ℕ} (hn : 3 ≤ n) (hD : 2 ≤ D) (hDn : D ≤ n - 1) :
    godNumber n D = n * n / 4 - D * D / 4 + 1 := by
  rw [godNumber_eq_B hD hDn]
  have := B_mono (show D ≤ n by omega)
  unfold B at this ⊢
  omega

/-- The same with squares. -/
theorem godNumber_eq_sq {n D : ℕ} (hn : 3 ≤ n) (hD : 2 ≤ D) (hDn : D ≤ n - 1) :
    godNumber n D = n ^ 2 / 4 - D ^ 2 / 4 + 1 := by
  rw [godNumber_eq hn hD hDn, sq, sq]

/-- The same with the floor of rational numbers, in `ℤ` (no truncated subtraction). -/
theorem godNumber_eq_floor {n D : ℕ} (hn : 3 ≤ n) (hD : 2 ≤ D) (hDn : D ≤ n - 1) :
    (godNumber n D : ℤ) = ⌊((n : ℚ) ^ 2 / 4)⌋ - ⌊((D : ℚ) ^ 2 / 4)⌋ + 1 := by
  have hf : ∀ k : ℕ, ⌊((k : ℚ) ^ 2 / 4)⌋ = ((k ^ 2 / 4 : ℕ) : ℤ) := by
    intro k
    have e : ((k : ℚ) ^ 2 / 4) = (((k ^ 2 : ℕ) : ℤ) : ℚ) / ((4 : ℕ) : ℚ) := by
      push_cast
      ring
    rw [e, Rat.floor_intCast_div_natCast]
    push_cast
    rfl
  rw [hf n, hf D, godNumber_eq_sq hn hD hDn]
  have := B_mono (show D ≤ n by omega)
  unfold B at this
  rw [← sq, ← sq] at this
  rw [Nat.cast_add, Nat.cast_sub this, Nat.cast_one]

/-- The end case `D = n`: the central state is constant, and God's number is `0`. -/
theorem godNumber_self (n : ℕ) : godNumber n n = 0 := by
  unfold godNumber
  apply Nat.eq_zero_of_le_zero
  apply csSup_le (reach_nonempty _)
  rintro _ ⟨w, ⟨k, hk⟩, rfl⟩
  have hw : List.Perm (central n n) w := freach_perm hk
  have hc : central n n = List.replicate n 0 := by simp [central]
  have hweq : w = central n n := by
    rw [hc] at hw ⊢
    exact List.eq_replicate_iff.2 ⟨by simpa using hw.length_eq.symm,
      fun b hb => List.eq_of_mem_replicate (hw.symm.subset hb)⟩
  show fdist (central n n) w ≤ 0
  rw [hweq]
  exact Nat.sInf_le (show FReachIn 0 (central n n) (central n n) from rfl)

end DirCoset
