import Mathlib

/-!
Conjecture 13 of arXiv 2603.22195v1 (CayleyPy-4), subsection Schreier coset graph
`S_n / (S_{⌊n/2⌋} × S_{n-⌊n/2⌋})` (not inverse-closed).

Paraphrase of the conjecture. The vertices are the binary words of length `n` with exactly
`⌊n/2⌋` zeros and `n - ⌊n/2⌋` ones; the start word (the CayleyPy central state) is
`0^{⌊n/2⌋} 1^{n-⌊n/2⌋}`. The generators are the consecutive `k`-cycles `(i, i+1, ..., i+k-1)`,
`0 ≤ i ≤ n-k`, without their inverses. The paper says that it obtained an explicit formula for
all values of `k`, valid for `n` large enough, namely that the diameter `D_k(n)` is
* `(n^2 + 4(k-1)) / (4(k-1))` if `n ≡ 0 (mod 2k-2)`,
* `(n^2 + 4(k-1) - 1) / (4(k-1))` if `n ≡ -1 (mod 2k-2)`,
* otherwise, with `p = n mod (2k-2)`, `n(n+2k-p-2) / (4(k-1))` if `p` is even and
  `(n-1)(n+2k-p-2) / (4(k-1))` if `p` is odd.

What is formalized.
* Words are `List Bool` (`false` is 0, `true` is 1); `IsCosetWord n w` says that `w` has length
  `n` and exactly `⌊n/2⌋` zeros; `start n` is the start word.
* `Move k w w'`: one generator step. CayleyPy builds the cycle `(i, ..., i+k-1)` as the array
  `perm` with `perm[i+t] = i+t+1` for `t < k-1` and `perm[i+k-1] = i`, and applies it to a state
  by `new[j] = old[perm[j]]` (`torch.gather`). So the window `a_i a_{i+1} ... a_{i+k-1}` becomes
  `a_{i+1} ... a_{i+k-1} a_i`. In list form: `w = u ++ v ++ x` with `v.length = k` (and
  `u.length = i`), and `w' = u ++ v.rotate 1 ++ x`. Only these moves are used (not inverse-closed).
* `ReachIn k m a b`: `b` is obtained from `a` by exactly `m` moves (a directed walk in the
  Schreier graph). `dist k n w` is the least such `m` from `start n` (as an infimum in `ℕ`), and
  `D k n` is the largest distance of a vertex (as a supremum in `ℕ`): the diameter as computed
  by CayleyPy, the number of the last breadth-first layer from the central state.
* `formula k n` is the printed case split, as a rational number, copied case by case (the case
  `n ≡ -1` is `(n + 1) % (2k-2) = 0`, and the remaining case uses `p = n % (2k-2)`).
* `Conjecture13`: for every `k ≥ 2` there is `N` with `D k n = formula k n` for all `n ≥ N`.
  This is the weakest reading of valid for `n` large enough; the paper also names the starting
  points `4, 4, 7, 16, 31` for `k = 2, ..., 6`, which are not needed here.

What is proved. `conjecture13_false : ¬ Conjecture13`. At `k = 2` the modulus `2k-2` is `2`, so
the first two cases cover every `n` and both give `⌊n/2⌋⌈n/2⌉ + 1` (`formula_two`). A move at
`k = 2` swaps two adjacent letters, and every vertex `w` is reached from the start in exactly
`inv w` moves, where `inv w` counts the pairs (a 1 before a 0); since
`inv w ≤ ⌊n/2⌋⌈n/2⌉`, we get `D 2 n ≤ ⌊n/2⌋⌈n/2⌉ < formula 2 n` for every `n` (`D_two_lt`).
(The same subsection of the paper states that the `k = 2` diameter is exactly `⌊n/2⌋⌈n/2⌉`;
the lower bound is not needed here.)
-/

namespace CayleyPy4Conj13

/-! The statement -/

/-- A vertex of the coset graph: a binary word of length `n` with exactly `⌊n/2⌋` zeros
(`false` is 0, `true` is 1). -/
def IsCosetWord (n : ℕ) (w : List Bool) : Prop :=
  w.length = n ∧ w.count false = n / 2

/-- The start word `0^{⌊n/2⌋} 1^{n-⌊n/2⌋}`. -/
def start (n : ℕ) : List Bool :=
  List.replicate (n / 2) false ++ List.replicate (n - n / 2) true

/-- One move by a consecutive `k`-cycle `(i, i+1, ..., i+k-1)`, `0 ≤ i ≤ n-k`, in the CayleyPy
convention: with `w = u ++ v ++ x`, `u.length = i`, `v.length = k`, the window `v` is rotated
left by one place. -/
def Move (k : ℕ) (w w' : List Bool) : Prop :=
  ∃ u v x : List Bool, v.length = k ∧ w = u ++ v ++ x ∧ w' = u ++ v.rotate 1 ++ x

/-- `ReachIn k m a b`: the word `b` is obtained from `a` by exactly `m` moves. -/
def ReachIn (k : ℕ) : ℕ → List Bool → List Bool → Prop
  | 0, a, b => a = b
  | m + 1, a, c => ∃ b, ReachIn k m a b ∧ Move k b c

/-- The distance of `w` from the start word in the directed Schreier graph. -/
noncomputable def dist (k n : ℕ) (w : List Bool) : ℕ :=
  sInf {m | ReachIn k m (start n) w}

/-- The diameter `D_k(n)`: the largest distance from the start word of a vertex. -/
noncomputable def D (k n : ℕ) : ℕ :=
  sSup {d | ∃ w, IsCosetWord n w ∧ dist k n w = d}

/-- The printed formula of Conjecture 13, case by case. -/
def formula (k n : ℕ) : ℚ :=
  if n % (2 * k - 2) = 0 then ((n : ℚ) ^ 2 + 4 * ((k : ℚ) - 1)) / (4 * ((k : ℚ) - 1))
  else if (n + 1) % (2 * k - 2) = 0 then
    ((n : ℚ) ^ 2 + 4 * ((k : ℚ) - 1) - 1) / (4 * ((k : ℚ) - 1))
  else if n % (2 * k - 2) % 2 = 0 then
    (n : ℚ) * ((n : ℚ) + 2 * k - ((n % (2 * k - 2) : ℕ) : ℚ) - 2) / (4 * ((k : ℚ) - 1))
  else
    ((n : ℚ) - 1) * ((n : ℚ) + 2 * k - ((n % (2 * k - 2) : ℕ) : ℚ) - 2) / (4 * ((k : ℚ) - 1))

/-- Conjecture 13 as printed: for every `k ≥ 2`, the diameter equals the formula for all large
`n`. -/
def Conjecture13 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (D k n : ℚ) = formula k n


/-! Walks -/

lemma reachIn_trans {k : ℕ} : ∀ {m m' : ℕ} {a b c : List Bool},
    ReachIn k m a b → ReachIn k m' b c → ReachIn k (m + m') a c
  | m, 0, a, b, c, h1, h2 => by
    simp only [ReachIn] at h2
    subst h2
    simpa using h1
  | _, _ + 1, _, _, _, h1, ⟨d, h2, h3⟩ => ⟨d, reachIn_trans h1 h2, h3⟩

lemma move_cons {k : ℕ} {a b : List Bool} (y : Bool) (h : Move k a b) :
    Move k (y :: a) (y :: b) := by
  obtain ⟨u, v, x, hv, rfl, rfl⟩ := h
  exact ⟨y :: u, v, x, hv, rfl, rfl⟩

lemma reachIn_cons {k : ℕ} (y : Bool) : ∀ {m : ℕ} {a b : List Bool},
    ReachIn k m a b → ReachIn k m (y :: a) (y :: b)
  | 0, a, b, h => by
    simp only [ReachIn] at h ⊢
    rw [h]
  | _ + 1, _, _, ⟨b, h1, h2⟩ => ⟨y :: b, reachIn_cons y h1, move_cons y h2⟩

/-- At `k = 2` a move swaps two adjacent letters. -/
lemma swap_move (u x : List Bool) (a b : Bool) :
    Move 2 (u ++ a :: b :: x) (u ++ b :: a :: x) :=
  ⟨u, [a, b], x, rfl, by simp, by simp [List.rotate]⟩

/-- A `1` behind `a` zeros moves to the front in `a` moves. -/
lemma bubble (r : List Bool) : ∀ a : ℕ,
    ReachIn 2 a (List.replicate a false ++ true :: r) (true :: (List.replicate a false ++ r))
  | 0 => rfl
  | a + 1 => by
    refine ⟨false :: true :: (List.replicate a false ++ r), ?_, ?_⟩
    · have h := reachIn_cons false (bubble r a)
      simpa [List.replicate_succ] using h
    · have h := swap_move [] (List.replicate a false ++ r) false true
      simpa [List.replicate_succ] using h


/-! Inversions -/

/-- The number of inversions of a word: pairs of positions with a `1` before a `0`. -/
def inv : List Bool → ℕ
  | [] => 0
  | false :: l => inv l
  | true :: l => l.count false + inv l

/-- The sorted rearrangement `0…01…1` of a word. -/
def sortW (w : List Bool) : List Bool :=
  List.replicate (w.count false) false ++ List.replicate (w.count true) true

/-- Every word is reached from its sorted rearrangement in exactly `inv w` moves at `k = 2`. -/
lemma reach_sortW : ∀ w : List Bool, ReachIn 2 (inv w) (sortW w) w
  | [] => rfl
  | false :: l => by
    have e1 : sortW (false :: l) = false :: sortW l := by
      simp [sortW, List.replicate_succ]
    have e2 : inv (false :: l) = inv l := rfl
    rw [e1, e2]
    exact reachIn_cons false (reach_sortW l)
  | true :: l => by
    have e1 : sortW (true :: l) =
        List.replicate (l.count false) false ++ true :: List.replicate (l.count true) true := by
      simp [sortW, List.replicate_succ]
    have e2 : inv (true :: l) = l.count false + inv l := rfl
    rw [e1, e2]
    exact reachIn_trans (bubble _ _) (reachIn_cons true (reach_sortW l))

lemma inv_le : ∀ w : List Bool, inv w ≤ w.count true * w.count false
  | [] => le_refl _
  | false :: l => by
    have h := inv_le l
    simp only [inv, List.count_cons]
    simp
    nlinarith
  | true :: l => by
    have h := inv_le l
    simp only [inv, List.count_cons]
    simp
    nlinarith


/-! The refutation -/

lemma sortW_eq (n : ℕ) (w : List Bool) (hw : IsCosetWord n w) : sortW w = start n := by
  have h := List.count_true_add_count_false w
  have hl := hw.1
  have hc := hw.2
  have ht : w.count true = n - n / 2 := by omega
  unfold sortW start
  rw [hw.2, ht]

lemma dist_le (n : ℕ) (w : List Bool) (hw : IsCosetWord n w) :
    dist 2 n w ≤ (n - n / 2) * (n / 2) := by
  have hmem : inv w ∈ {m | ReachIn 2 m (start n) w} := by
    show ReachIn 2 (inv w) (start n) w
    rw [← sortW_eq n w hw]
    exact reach_sortW w
  have h1 := Nat.sInf_le hmem
  have h2 := inv_le w
  have h3 := List.count_true_add_count_false w
  have hl := hw.1
  have hc := hw.2
  have ht : w.count true = n - n / 2 := by omega
  rw [ht, hw.2] at h2
  exact h1.trans h2

/-- At `k = 2` the diameter is at most `⌊n/2⌋⌈n/2⌉`. -/
theorem D_two_le (n : ℕ) : D 2 n ≤ (n - n / 2) * (n / 2) := by
  apply csSup_le'
  rintro d ⟨w, hw, rfl⟩
  exact dist_le n w hw

/-- At `k = 2` the printed formula is `⌊n/2⌋⌈n/2⌉ + 1` for every `n`. -/
theorem formula_two (n : ℕ) : formula 2 n = (((n - n / 2) * (n / 2) : ℕ) : ℚ) + 1 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h1 : 2 * m % (2 * 2 - 2) = 0 := by omega
    have h2 : 2 * m / 2 = m := by omega
    have h3 : 2 * m - m = m := by omega
    rw [formula, if_pos h1, h2, h3]
    push_cast
    ring
  · have h1 : ¬ (2 * m + 1) % (2 * 2 - 2) = 0 := by omega
    have h1' : (2 * m + 1 + 1) % (2 * 2 - 2) = 0 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    have h3 : 2 * m + 1 - m = m + 1 := by omega
    rw [formula, if_neg h1, if_pos h1', h2, h3]
    push_cast
    ring

/-- At `k = 2` the diameter is strictly below the printed formula, for every `n`. -/
theorem D_two_lt (n : ℕ) : (D 2 n : ℚ) < formula 2 n := by
  rw [formula_two]
  have h : (D 2 n : ℚ) ≤ (((n - n / 2) * (n / 2) : ℕ) : ℚ) := by exact_mod_cast D_two_le n
  linarith

/-- Conjecture 13 of arXiv 2603.22195v1, as printed, is false. -/
theorem conjecture13_false : ¬ Conjecture13 := by
  intro h
  obtain ⟨N, hN⟩ := h 2 le_rfl
  have h1 := hN N le_rfl
  have h2 := D_two_lt N
  linarith

end CayleyPy4Conj13
