import Mathlib

/-!
Wrapped 4-cycles on binary words: the `k = 4` clause of Conjecture 26 of arXiv 2603.22195
(CayleyPy-4) is false.

The clause. Conjecture 26 is in the subsection on the Schreier coset graph
`S_n / (S_⌊n/2⌋ × S_(n-⌊n/2⌋))` with inverse-closed generators. Its second clause, verbatim from
the LaTeX source (lines 7015-7026 of main_holography.tex; `D_6` is the name in the source):

    \textbf{Case $k=4$ from $n=12$}
    \[
    \begin{aligned}
    n&\equiv 0 \pmod{12}: & D_6(n)&=\frac{n^2-2n+48}{24}=\frac{(n-1)^2+47}{24},\\[4pt]
    n&\equiv 1,11 \pmod{12}: & D_6(n)&=\frac{n^2-1}{24},\\[4pt]
    n&\equiv 2,10 \pmod{12}: & D_6(n)&=\frac{n^2+20}{24},\\[4pt]
    n&\equiv 3,9 \pmod{12}: & D_6(n)&=\frac{n^2+15}{24},\\[4pt]
    n&\equiv 4,8 \pmod{12}: & D_6(n)&=\frac{n^2+32}{24},\\[4pt]
    n&\equiv 5,7 \pmod{12}: & D_6(n)&=\frac{n^2+23}{24},\\[4pt]
    n&\equiv 6 \pmod{12}: & D_6(n)&=\frac{n^2+36}{24}.
    \end{aligned}
    \]

The clause ends with a generating function `H(x)/(1-x^{12})^3` with an explicit polynomial `H`.
A numerical check (not part of this file) shows that it gives the same values as the formulas.
The first clause of the conjecture (`k = 3`) is true: for `n ≥ 4` it is our file `Conjecture24.lean` with
`l = n / 2`, and for `n = 3` the graph is a triangle with diameter `1`, the printed value.

Setting. Words are `List ℕ` with the letters `0` and `1`. The word has length `n`, with `l = n / 2`
zeros and `n - l` ones. A move (`CMove4`) rotates four cyclically consecutive letters (positions
`i`, `i + 1`, `i + 2`, `i + 3` mod `n`) to the left or to the right. These are the generators
`wrapped_k_cycles(n, 4)` of CayleyPy with their inverses. CayleyPy acts by `new[i] = old[g[i]]`.
On a window this is a rotation of the four letters. The inverse is the rotation in the other
direction. `start n l` is the central state `0^l 1^(n-l)` of CayleyPy. CayleyPy computes the
diameter by a breadth-first search from the central state. So the computed value is the
eccentricity `ecc4 n l` of `start n l`. We also define the largest distance over all pairs
(`diam4 n l`). `D4 n` is the printed value. The graph is undirected, so the direction of the
distance does not matter.

Main theorems.
* `lower36`: every path from `start 36 18` to `w36 = 1^18 0^18` has at least `54` moves.
* `reach36`: there is a path of `108` moves from `start 36 18` to `w36`.
* `conjecture26_false`: `D4 36 = 53`, `54 ≤ ecc4 36 18` and `ecc4 36 18 ≠ D4 36`.
* `diam4_36`: the same for the diameter over all pairs.
* `conjecture26_k4_false`: the `k = 4` clause (for all `n ≥ 12`) is false, for the eccentricity
  and for the diameter over all pairs.
* `ecc4_family`: for `n = 12q` with `q ≥ 3`, `D4 n < 6q^2 ≤ ecc4 n (n / 2)` and
  `6q^2 ≤ diam4 n (n / 2)`. Here `D4 n = 6q^2 - q + 2`.

Proof. For each start `t`, `Z w t` counts the zeros in the half-circle window `[t, t + n/2)`.
`V u w` is the sum over `t` of `|Z w t - Z u t|`. A swap of two adjacent letters changes only the
windows that start or end at the swap, so the sum changes by at most `2`. A rotation of a window of
four letters is three adjacent swaps. So `V` changes by at most `6` in one move (`V_cmove4`). The
far word `wstar n l` is the start word turned by half a turn (`w36` at `n = 36`). Its potential is
at least `l(n-l)` (`vw_V_even_lo`, from `Conjecture24.lean`). At `n = 36` this is `324 = 6 * 54`.
For the path, each zero jumps over three ones with `0111` to `1110`.
-/

namespace CayleyPy4Conj26

/-- One move: rotate a window of four consecutive letters to the left (`abcd` to `bcda`) or to
the right (`abcd` to `dabc`). -/
def Move4 (w w' : List ℕ) : Prop :=
  ∃ (u v : List ℕ) (a b c d : ℕ), w = u ++ [a, b, c, d] ++ v ∧
    (w' = u ++ [b, c, d, a] ++ v ∨ w' = u ++ [d, a, b, c] ++ v)

/-- One move of the wrapped consecutive 4-cycles with their inverses: for some `k`, rotate the word
by `k` and then rotate one window of four consecutive letters to the left or to the right. The
windows of the rotated words are the cyclic windows `(i, i+1, i+2, i+3 mod n)` of the word. -/
def CMove4 (w w' : List ℕ) : Prop :=
  ∃ k, k < w.length ∧ Move4 (w.rotate k) (w'.rotate k)

/-- `CReachIn4 m w w'`: the word `w'` is obtained from `w` by exactly `m` wrapped moves. -/
def CReachIn4 : ℕ → List ℕ → List ℕ → Prop
  | 0, w, w' => w = w'
  | m + 1, w, w' => ∃ x, CMove4 w x ∧ CReachIn4 m x w'

/-- The distance in the wrapped graph (an infimum in `ℕ`). -/
noncomputable def cdist4 (u w : List ℕ) : ℕ :=
  sInf {m | CReachIn4 m u w}

/-- The start word `0^l 1^(n-l)` (the central state of CayleyPy). -/
def start (n l : ℕ) : List ℕ :=
  List.replicate l 0 ++ List.replicate (n - l) 1

/-- The eccentricity of the start word: the largest distance from `start n l` to a
rearrangement. -/
noncomputable def ecc4 (n l : ℕ) : ℕ :=
  sSup {k | ∃ w, List.Perm w (start n l) ∧ cdist4 (start n l) w = k}

/-- The diameter: the largest distance between two rearrangements of the start word. -/
noncomputable def diam4 (n l : ℕ) : ℕ :=
  sSup {k | ∃ u w, List.Perm u (start n l) ∧ List.Perm w (start n l) ∧ cdist4 u w = k}

/-- The printed value of the `k = 4` clause of Conjecture 26 (all residue classes mod `12`). -/
def D4 (n : ℕ) : ℕ :=
  if n % 12 = 0 then (n * n + 48 - 2 * n) / 24
  else if n % 12 = 1 ∨ n % 12 = 11 then (n * n - 1) / 24
  else if n % 12 = 2 ∨ n % 12 = 10 then (n * n + 20) / 24
  else if n % 12 = 3 ∨ n % 12 = 9 then (n * n + 15) / 24
  else if n % 12 = 4 ∨ n % 12 = 8 then (n * n + 32) / 24
  else if n % 12 = 5 ∨ n % 12 = 7 then (n * n + 23) / 24
  else (n * n + 36) / 24

/-- The far word at `n = 36`: `1^18 0^18`. -/
def w36 : List ℕ :=
  List.replicate 18 1 ++ List.replicate 18 0

/-- The number of zeros of `w` on the cyclic arc of length `L` that starts at position `x`. -/
def arc (w : List ℕ) (x L : ℕ) : ℕ :=
  (List.range L).countP (fun j => w.getD ((x + j) % w.length) 1 = 0)

/-- The number of zeros in the half-circle window that starts at `t`. -/
def Z (w : List ℕ) (t : ℕ) : ℕ :=
  arc w t (w.length / 2)

/-- The window potential: the sum over all windows of the change of the zero count from `u`. -/
def V (u w : List ℕ) : ℕ :=
  ∑ t ∈ Finset.range w.length, ((Z w t : ℤ) - (Z u t : ℤ)).natAbs

/-- The far word: the start word rotated by half a turn (zeros at `[n/2, n/2 + l)`). -/
def wstar (n l : ℕ) : List ℕ :=
  (start n l).rotate (n - n / 2)

/-! Basic facts on moves -/

lemma move4_length {w w' : List ℕ} (h : Move4 w w') : w'.length = w.length := by
  obtain ⟨u, v, a, b, c, d, rfl, rfl | rfl⟩ := h <;> simp

lemma cmove4_length {w w' : List ℕ} (h : CMove4 w w') : w'.length = w.length := by
  obtain ⟨k, _, hm⟩ := h
  have := move4_length hm
  rw [List.length_rotate, List.length_rotate] at this
  exact this

lemma creachIn4_trans : ∀ {m k : ℕ} {x y z : List ℕ}, CReachIn4 m x y → CReachIn4 k y z →
    CReachIn4 (m + k) x z
  | 0, k, x, y, z, h1, h2 => by
    rw [CReachIn4] at h1
    subst h1
    simpa using h2
  | m + 1, k, x, y, z, ⟨t, ht, h1⟩, h2 => by
    rw [show m + 1 + k = (m + k) + 1 by omega]
    exact ⟨t, ht, creachIn4_trans h1 h2⟩

lemma creachIn4_cast {m m' : ℕ} {x y x' y' : List ℕ} (h : CReachIn4 m x y) (hm : m = m')
    (hx : x = x') (hy : y = y') : CReachIn4 m' x' y' := by
  subst hm hx hy
  exact h

/-! Group V: the lower bound by half-circle windows. -/

lemma vw_arc_succ (w : List ℕ) (x L : ℕ) :
    arc w x (L + 1) = arc w x L + if w.getD ((x + L) % w.length) 1 = 0 then 1 else 0 := by
  unfold arc
  rw [List.range_succ, List.countP_append]
  simp

lemma vw_arc_sum (w : List ℕ) (x L : ℕ) :
    (arc w x L : ℤ) = ∑ j ∈ Finset.range L,
      (if w.getD ((x + j) % w.length) 1 = 0 then (1 : ℤ) else 0) := by
  induction L with
  | zero => simp [arc]
  | succ L ih =>
    rw [vw_arc_succ, Finset.sum_range_succ, ← ih]
    split_ifs <;> simp

lemma vw_getD_rotate' (w : List ℕ) (k i : ℕ) (hi : i < w.length) :
    (w.rotate k).getD i 1 = w.getD ((i + k) % w.length) 1 := by
  have h1 : i < (w.rotate k).length := by simpa using hi
  have h2 : (i + k) % w.length < w.length := Nat.mod_lt _ (by omega)
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, List.getElem_rotate]

lemma vw_Z_rotate (w : List ℕ) (k t : ℕ) (hn : 0 < w.length) :
    Z (w.rotate k) t = Z w ((t + k) % w.length) := by
  unfold Z arc
  rw [List.length_rotate]
  congr 1
  funext j
  rw [vw_getD_rotate' w k _ (Nat.mod_lt _ hn)]
  congr 3
  rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]

lemma vw_sum_rot (n k : ℕ) (hn : 0 < n) (F : ℕ → ℕ) :
    ∑ t ∈ Finset.range n, F ((t + k) % n) = ∑ t ∈ Finset.range n, F t := by
  have : NeZero n := ⟨by omega⟩
  rw [← Fin.sum_univ_eq_sum_range (fun t => F ((t + k) % n)),
    ← Fin.sum_univ_eq_sum_range F]
  exact Fintype.sum_equiv (Equiv.addRight (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n)) _ _ (fun i => by
    simp [Fin.val_add])

lemma vw_mod_lt2 (a n : ℕ) (h : a < n + n) : a % n = if a < n then a else a - n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma vw_getD_mid (u v : List ℕ) (a b i : ℕ) :
    (u ++ a :: b :: v).getD i 1 = if i < u.length then u.getD i 1 else if i = u.length then a
      else if i = u.length + 1 then b else v.getD (i - u.length - 2) 1 := by
  by_cases h : i < u.length
  · rw [List.getD_append _ _ _ _ h]
    simp [h]
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, i = u.length + k := ⟨i - u.length, by omega⟩
    rcases k with _ | _ | k
    · simp
    · simp
    · simp only [Nat.add_sub_cancel_left]
      rw [if_neg h, if_neg (by omega), if_neg (by omega)]
      simp only [List.getD_cons_succ]
      congr 1

lemma vw_ind_swap (u v : List ℕ) (a b i : ℕ) :
    ((if (u ++ b :: a :: v).getD i 1 = 0 then (1 : ℤ) else 0) -
      (if (u ++ a :: b :: v).getD i 1 = 0 then (1 : ℤ) else 0)) =
    ((if a = 0 then (1 : ℤ) else 0) - (if b = 0 then (1 : ℤ) else 0)) *
      ((if i = u.length + 1 then (1 : ℤ) else 0) - (if i = u.length then (1 : ℤ) else 0)) := by
  rw [vw_getD_mid, vw_getD_mid]
  by_cases h1 : i < u.length
  · simp [h1, show i ≠ u.length + 1 by omega, show i ≠ u.length by omega]
  · by_cases h2 : i = u.length
    · subst h2
      simp
    · by_cases h3 : i = u.length + 1
      · subst h3
        simp
      · simp [h1, h2, h3]

lemma vw_C_eq (n h t y : ℕ) (ht : t < n) (hy : y < n) (hh : h ≤ n) :
    ∑ j ∈ Finset.range h, (if (t + j) % n = y then (1 : ℤ) else 0) =
      if (if t ≤ y then y - t else y + n - t) < h then 1 else 0 := by
  have key : ∀ j ∈ Finset.range h, ((if (t + j) % n = y then (1 : ℤ) else 0) =
      if j = (if t ≤ y then y - t else y + n - t) then 1 else 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [vw_mod_lt2 (t + j) n (by omega)]
    congr 1
    apply propext
    split_ifs <;> omega
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  simp

lemma vw_Zdiff (u v : List ℕ) (a b t : ℕ) :
    (Z (u ++ b :: a :: v) t : ℤ) - Z (u ++ a :: b :: v) t =
    ((if a = 0 then (1 : ℤ) else 0) - (if b = 0 then (1 : ℤ) else 0)) *
      (∑ j ∈ Finset.range ((u ++ a :: b :: v).length / 2),
          (if (t + j) % (u ++ a :: b :: v).length = u.length + 1 then (1 : ℤ) else 0) -
        ∑ j ∈ Finset.range ((u ++ a :: b :: v).length / 2),
          (if (t + j) % (u ++ a :: b :: v).length = u.length then (1 : ℤ) else 0)) := by
  have hl : (u ++ b :: a :: v).length = (u ++ a :: b :: v).length := by simp
  unfold Z
  rw [vw_arc_sum, vw_arc_sum, hl, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact vw_ind_swap u v a b _

lemma vw_C_diff (n x t : ℕ) (hx : x + 1 < n) (ht : t < n) :
    ((∑ j ∈ Finset.range (n / 2), (if (t + j) % n = x + 1 then (1 : ℤ) else 0)) -
      ∑ j ∈ Finset.range (n / 2), (if (t + j) % n = x then (1 : ℤ) else 0)).natAbs ≤
      if (t = x + 1 ∨ t + n / 2 = x + 1 ∨ t + n / 2 = x + 1 + n) then 1 else 0 := by
  rw [vw_C_eq n _ t (x + 1) ht hx (Nat.div_le_self _ _),
    vw_C_eq n _ t x ht (by omega) (Nat.div_le_self _ _)]
  split_ifs <;> omega

lemma vw_swap_win (u v : List ℕ) (a b : ℕ) (A : Finset ℕ)
    (hA : ∀ t ∈ A, t < (u ++ a :: b :: v).length) :
    ∑ t ∈ A, ((Z (u ++ b :: a :: v) t : ℤ) - Z (u ++ a :: b :: v) t).natAbs ≤
      (A.filter (fun t => t = u.length + 1 ∨ t + (u ++ a :: b :: v).length / 2 = u.length + 1 ∨
        t + (u ++ a :: b :: v).length / 2 = u.length + 1 + (u ++ a :: b :: v).length)).card := by
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro t ht
  rw [vw_Zdiff, Int.natAbs_mul]
  have h1 : ((if a = 0 then (1 : ℤ) else 0) - (if b = 0 then (1 : ℤ) else 0)).natAbs ≤ 1 := by
    split_ifs <;> simp
  have h2 := vw_C_diff _ u.length t (by simp) (hA t ht)
  calc _ ≤ 1 * _ := Nat.mul_le_mul_right _ h1
    _ ≤ _ := by rw [one_mul]; exact h2

lemma vw_card_S_le (n x : ℕ) (A : Finset ℕ) (hA : ∀ t ∈ A, t < n) :
    (A.filter (fun t => t = x + 1 ∨ t + n / 2 = x + 1 ∨ t + n / 2 = x + 1 + n)).card ≤ 2 := by
  have hsub : A.filter (fun t => t = x + 1 ∨ t + n / 2 = x + 1 ∨ t + n / 2 = x + 1 + n) ⊆
      {x + 1, if n / 2 ≤ x + 1 then x + 1 - n / 2 else x + 1 + n - n / 2} := by
    intro t ht
    rw [Finset.mem_filter] at ht
    have := hA t ht.1
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_le_two

/-- One swap of two adjacent letters changes the window sum by at most `2`. -/
lemma vw_swap2 (u v : List ℕ) (a b N : ℕ) (x y : List ℕ) (hN : (u ++ a :: b :: v).length = N)
    (hx : x = u ++ a :: b :: v) (hy : y = u ++ b :: a :: v) :
    ∑ t ∈ Finset.range N, ((Z y t : ℤ) - Z x t).natAbs ≤ 2 := by
  subst hN hx hy
  exact le_trans (vw_swap_win u v a b _ (fun t ht => Finset.mem_range.1 ht))
    (vw_card_S_le _ u.length _ (fun t ht => Finset.mem_range.1 ht))

lemma vw_tri (N : ℕ) (x y z : List ℕ) :
    ∑ t ∈ Finset.range N, ((Z z t : ℤ) - Z x t).natAbs ≤
      ∑ t ∈ Finset.range N, ((Z y t : ℤ) - Z x t).natAbs +
        ∑ t ∈ Finset.range N, ((Z z t : ℤ) - Z y t).natAbs := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  have : ((Z z t : ℤ) - Z x t) = ((Z y t : ℤ) - Z x t) + ((Z z t : ℤ) - Z y t) := by ring
  rw [this]
  exact Int.natAbs_add_le _ _

/-- Three swaps change the window sum by at most `6`. -/
lemma vw_three (N : ℕ) (r m1 m2 r' : List ℕ)
    (h1 : ∑ t ∈ Finset.range N, ((Z m1 t : ℤ) - Z r t).natAbs ≤ 2)
    (h2 : ∑ t ∈ Finset.range N, ((Z m2 t : ℤ) - Z m1 t).natAbs ≤ 2)
    (h3 : ∑ t ∈ Finset.range N, ((Z r' t : ℤ) - Z m2 t).natAbs ≤ 2) :
    ∑ t ∈ Finset.range N, ((Z r' t : ℤ) - Z r t).natAbs ≤ 6 := by
  have t1 := vw_tri N r m1 r'
  have t2 := vw_tri N m1 m2 r'
  omega

/-- A rotation of a window of four letters changes the window sum by at most `6`. -/
lemma vw_move4_win (r r' : List ℕ) (hmv : Move4 r r') :
    ∑ t ∈ Finset.range r.length, ((Z r' t : ℤ) - Z r t).natAbs ≤ 6 := by
  obtain ⟨u, v, a, b, c, d, rfl, h | h⟩ := hmv
  · subst h
    apply vw_three _ _ (u ++ [b, a, c, d] ++ v) (u ++ [b, c, a, d] ++ v)
    · exact vw_swap2 u (c :: d :: v) a b _ _ _ (by simp) (by simp) (by simp)
    · exact vw_swap2 (u ++ [b]) (d :: v) a c _ _ _ (by simp) (by simp) (by simp)
    · exact vw_swap2 (u ++ [b, c]) v a d _ _ _ (by simp) (by simp) (by simp)
  · subst h
    apply vw_three _ _ (u ++ [a, b, d, c] ++ v) (u ++ [a, d, b, c] ++ v)
    · exact vw_swap2 (u ++ [a, b]) v c d _ _ _ (by simp) (by simp) (by simp)
    · exact vw_swap2 (u ++ [a]) (c :: v) b d _ _ _ (by simp) (by simp) (by simp)
    · exact vw_swap2 u (b :: c :: v) a d _ _ _ (by simp) (by simp) (by simp)

/-- One wrapped move changes the window potential by at most `6`. -/
theorem V_cmove4 {u w w' : List ℕ} (h : CMove4 w w') : V u w' ≤ V u w + 6 := by
  have hlen : w'.length = w.length := cmove4_length h
  obtain ⟨k, hk, hm⟩ := h
  have hn0 : 0 < w.length := by omega
  have key : ∑ t ∈ Finset.range w.length, ((Z w' t : ℤ) - Z w t).natAbs ≤ 6 := by
    rw [← vw_sum_rot w.length k hn0 (fun s => ((Z w' s : ℤ) - Z w s).natAbs)]
    have e : ∀ t ∈ Finset.range w.length,
        ((Z w' ((t + k) % w.length) : ℤ) - Z w ((t + k) % w.length)).natAbs =
          ((Z (w'.rotate k) t : ℤ) - Z (w.rotate k) t).natAbs := by
      intro t _
      rw [vw_Z_rotate w k t hn0, vw_Z_rotate w' k t (by omega), hlen]
    rw [Finset.sum_congr rfl e]
    have := vw_move4_win _ _ hm
    rw [List.length_rotate] at this
    exact this
  unfold V
  rw [hlen]
  calc _ ≤ ∑ t ∈ Finset.range w.length,
        (((Z w t : ℤ) - Z u t).natAbs + ((Z w' t : ℤ) - Z w t).natAbs) := by
        apply Finset.sum_le_sum
        intro t _
        have : ((Z w' t : ℤ) - Z u t) = ((Z w t : ℤ) - Z u t) + ((Z w' t : ℤ) - Z w t) := by
          ring
        rw [this]
        exact Int.natAbs_add_le _ _
    _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        omega

/-! Group S: the window potential of the far word. -/

lemma vw_start_length (n l : ℕ) (hl : l ≤ n) : (start n l).length = n := by
  simp [start]
  omega

lemma vw_getD_start (n l i : ℕ) : (start n l).getD i 1 = if i < l then 0 else 1 := by
  unfold start
  by_cases h : i < l
  · rw [List.getD_append _ _ _ _ (by simpa using h)]
    simp [h]
  · rw [List.getD_append_right _ _ _ _ (by simpa using h)]
    simp [h]

lemma vw_arc_start (n l t L : ℕ) (hl : l ≤ n) (ht : t < n) (hL : L ≤ n) :
    arc (start n l) t L = (min (t + L) l - t) + (min (t + L) (n + l) - n) := by
  induction L with
  | zero =>
    simp only [arc, List.range_zero, List.countP_nil]
    omega
  | succ L ih =>
    have ih' := ih (by omega)
    rw [vw_arc_succ, ih', vw_getD_start, vw_start_length n l hl]
    have hm : (t + L) % n = if t + L < n then t + L else t + L - n := vw_mod_lt2 (t + L) n (by omega)
    by_cases h1 : (t + L) % n < l
    · rw [if_pos h1, if_pos rfl]
      rw [hm] at h1
      split_ifs at h1 <;> omega
    · rw [if_neg h1, if_neg (by norm_num)]
      rw [hm] at h1
      split_ifs at h1 <;> omega

lemma vw_Zs_eq (n l t : ℕ) (hl : l ≤ n) (ht : t < n) :
    Z (start n l) t = (min (t + n / 2) l - t) + (min (t + n / 2) (n + l) - n) := by
  unfold Z
  rw [vw_start_length n l hl]
  exact vw_arc_start n l t _ hl ht (by omega)

lemma vw_Zw_eq (n l t : ℕ) (hl : l ≤ n) (ht : t < n) :
    Z (wstar n l) t = Z (start n l) (if t < n / 2 then t + (n - n / 2) else t - n / 2) := by
  unfold wstar
  rw [vw_Z_rotate _ _ _ (by rw [vw_start_length n l hl]; omega), vw_start_length n l hl,
    vw_mod_lt2 _ n (by omega)]
  split_ifs <;> first | rfl | (congr 1; omega)

lemma vw_Zw_lo (n l t : ℕ) (hl : l ≤ n) (ht : t < n / 2) :
    Z (wstar n l) t = (min (t + n) l - (t + (n - n / 2))) + (min (t + n) (n + l) - n) := by
  rw [vw_Zw_eq n l t hl (by omega), if_pos ht, vw_Zs_eq n l _ hl (by omega)]
  congr 2 <;> omega

lemma vw_Zw_hi (n l t : ℕ) (hl : l ≤ n) (ht : n / 2 ≤ t) (ht' : t < n) :
    Z (wstar n l) t = min t l - (t - n / 2) := by
  rw [vw_Zw_eq n l t hl (by omega), if_neg (by omega), vw_Zs_eq n l _ hl (by omega)]
  omega

lemma vw_T_rec0 (L : ℕ) :
    ∑ r ∈ Finset.range (L + 2), (2 * (r : ℤ) - ((L + 2 : ℕ) : ℤ)).natAbs =
      ∑ r ∈ Finset.range L, (2 * (r : ℤ) - (L : ℤ)).natAbs + 2 * L + 2 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have e : ∀ r ∈ Finset.range L,
      (2 * ((r + 1 : ℕ) : ℤ) - ((L + 2 : ℕ) : ℤ)).natAbs = (2 * (r : ℤ) - (L : ℤ)).natAbs := by
    intro r _
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl e]
  push_cast
  omega

lemma vw_T_rec1 (L : ℕ) :
    ∑ r ∈ Finset.range (L + 2), (2 * (r : ℤ) + 1 - ((L + 2 : ℕ) : ℤ)).natAbs =
      ∑ r ∈ Finset.range L, (2 * (r : ℤ) + 1 - (L : ℤ)).natAbs + 2 * L + 2 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have e : ∀ r ∈ Finset.range L,
      (2 * ((r + 1 : ℕ) : ℤ) + 1 - ((L + 2 : ℕ) : ℤ)).natAbs =
        (2 * (r : ℤ) + 1 - (L : ℤ)).natAbs := by
    intro r _
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl e]
  push_cast
  omega

lemma vw_T_bound (L : ℕ) :
    (L * L + L % 2 ≤ 2 * ∑ r ∈ Finset.range L, (2 * (r : ℤ) - (L : ℤ)).natAbs) ∧
      (L * L ≤ 2 * ∑ r ∈ Finset.range L, (2 * (r : ℤ) + 1 - (L : ℤ)).natAbs + L % 2) := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    match L with
    | 0 => simp
    | 1 => simp
    | L + 2 =>
      rw [vw_T_rec0, vw_T_rec1]
      have := ih L (by omega)
      have hsq : (L + 2) * (L + 2) = L * L + 4 * L + 4 := by ring
      rw [hsq]
      omega

lemma vw_Zw_eq2 (n l t : ℕ) (hl : l ≤ n) (ht : t < n) :
    Z (wstar n l) t = if t < n / 2 then
      (min (t + n) l - (t + (n - n / 2))) + (min (t + n) (n + l) - n)
      else min t l - (t - n / 2) := by
  split_ifs with h1
  · exact vw_Zw_lo n l t hl h1
  · exact vw_Zw_hi n l t hl (by omega) ht

lemma vw_F_of (n l t a b : ℕ) (hs : Z (start n l) t = a) (hw : Z (wstar n l) t = b) :
    ((Z (wstar n l) t : ℤ) - Z (start n l) t).natAbs =
      ((b : ℤ) - (a : ℤ)).natAbs := by
  rw [hs, hw]

lemma vw_V_eq_sum (n l : ℕ) (hl : l ≤ n) : V (start n l) (wstar n l) =
    ∑ t ∈ Finset.range n, ((Z (wstar n l) t : ℤ) - Z (start n l) t).natAbs := by
  unfold V wstar
  rw [List.length_rotate, vw_start_length n l hl]

lemma vw_V_even_lo (n l : ℕ) (he : n % 2 = 0) (hl : l ≤ n / 2) :
    l * (n - l) ≤ V (start n l) (wstar n l) := by
  have hln : l ≤ n := by omega
  rw [vw_V_eq_sum n l hln]
  rw [show Finset.range n = Finset.range (l + (n / 2 - l) + l + (n / 2 - l)) by congr 1; omega]
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have e1 : ∀ r ∈ Finset.range (l),
      ((Z (wstar n l) r : ℤ) - Z (start n l) r).natAbs =
      (2 * (r : ℤ) - (l : ℤ)).natAbs := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [vw_F_of n l _ (l - r) (r)]
    · omega
    · rw [vw_Zs_eq n l _ hln (by omega)]
      omega
    · rw [vw_Zw_eq2 n l _ hln (by omega)]
      split_ifs <;> omega
  have e2 : ∀ r ∈ Finset.range (n / 2 - l),
      ((Z (wstar n l) (l + r) : ℤ) - Z (start n l) (l + r)).natAbs =
      l := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [vw_F_of n l _ (0) (l)]
    · omega
    · rw [vw_Zs_eq n l _ hln (by omega)]
      omega
    · rw [vw_Zw_eq2 n l _ hln (by omega)]
      split_ifs <;> omega
  have e3 : ∀ r ∈ Finset.range (l),
      ((Z (wstar n l) (l + (n / 2 - l) + r) : ℤ) -
        Z (start n l) (l + (n / 2 - l) + r)).natAbs =
      (2 * (r : ℤ) - (l : ℤ)).natAbs := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [vw_F_of n l _ (r) (l - r)]
    · omega
    · rw [vw_Zs_eq n l _ hln (by omega)]
      omega
    · rw [vw_Zw_eq2 n l _ hln (by omega)]
      split_ifs <;> omega
  have e4 : ∀ r ∈ Finset.range (n / 2 - l),
      ((Z (wstar n l) (l + (n / 2 - l) + l + r) : ℤ) -
        Z (start n l) (l + (n / 2 - l) + l + r)).natAbs =
      l := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [vw_F_of n l _ (l) (0)]
    · omega
    · rw [vw_Zs_eq n l _ hln (by omega)]
      omega
    · rw [vw_Zw_eq2 n l _ hln (by omega)]
      split_ifs <;> omega
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3,
    Finset.sum_congr rfl e4]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hT := (vw_T_bound l).1
  obtain ⟨d, hd⟩ : ∃ d, n / 2 = l + d := ⟨n / 2 - l, by omega⟩
  rw [show n - l = l + 2 * d by omega, show n / 2 - l = d by omega]
  have : l * (l + 2 * d) = l * l + 2 * (d * l) := by ring
  omega

/-! Group P: the lower bound and the path. -/

/-- Along a path of `m` moves the window potential grows by at most `6 m`. -/
lemma V_reach (s : List ℕ) : ∀ (m : ℕ) (x y : List ℕ), CReachIn4 m x y → V s y ≤ V s x + 6 * m
  | 0, x, y, h => by
    rw [CReachIn4] at h
    subst h
    simp
  | m + 1, x, y, ⟨z, hxz, hz⟩ => by
    have h1 := V_reach s m z y hz
    have h2 := V_cmove4 (u := s) hxz
    omega

lemma V_self (s : List ℕ) : V s s = 0 := by
  simp [V]

/-- Lower bound: every path from the start word to the far word has at least `l(n-l)/6` moves
(here for even `n` and `l ≤ n/2`). -/
theorem lower (n l : ℕ) (he : n % 2 = 0) (hl : l ≤ n / 2) :
    ∀ m, CReachIn4 m (start n l) (wstar n l) → l * (n - l) ≤ 6 * m := by
  intro m hm
  have h1 := V_reach (start n l) m _ _ hm
  have h2 := vw_V_even_lo n l he hl
  rw [V_self] at h1
  omega

lemma cmove4_of_move4 {w w' : List ℕ} (h : Move4 w w') : CMove4 w w' := by
  have hpos : 0 < w.length := by
    obtain ⟨u, v, a, b, c, d, rfl, _⟩ := h
    simp
  exact ⟨0, hpos, by rw [List.rotate_zero, List.rotate_zero]; exact h⟩

/-- A zero jumps over three ones: `0111` to `1110`. -/
lemma jump (p q : List ℕ) : CMove4 (p ++ 0 :: 1 :: 1 :: 1 :: q) (p ++ 1 :: 1 :: 1 :: 0 :: q) :=
  cmove4_of_move4 ⟨p, q, 0, 1, 1, 1, by simp, Or.inl (by simp)⟩

lemma rep3 (j : ℕ) (q : List ℕ) :
    List.replicate (3 * (j + 1)) 1 ++ q = 1 :: 1 :: 1 :: (List.replicate (3 * j) 1 ++ q) := by
  rw [show 3 * (j + 1) = 3 + 3 * j by ring, List.replicate_add, List.append_assoc]
  rfl

/-- A zero moves over `3 j` ones in `j` moves. -/
lemma jumps : ∀ (j : ℕ) (p q : List ℕ),
    CReachIn4 j (p ++ 0 :: (List.replicate (3 * j) 1 ++ q))
      (p ++ List.replicate (3 * j) 1 ++ 0 :: q)
  | 0, p, q => by simp [CReachIn4]
  | j + 1, p, q => by
    refine ⟨p ++ 1 :: 1 :: 1 :: 0 :: (List.replicate (3 * j) 1 ++ q), ?_, ?_⟩
    · rw [rep3]
      exact jump p _
    · refine creachIn4_cast (jumps j (p ++ [1, 1, 1]) q) rfl (by simp) ?_
      rw [show 3 * (j + 1) = 3 + 3 * j by ring, List.replicate_add]
      simp only [List.append_assoc]
      rfl

/-- The block `0^a` moves over `3 j` ones in `a j` moves. -/
lemma zeros : ∀ (a j : ℕ) (q : List ℕ),
    CReachIn4 (a * j) (List.replicate a 0 ++ (List.replicate (3 * j) 1 ++ q))
      (List.replicate (3 * j) 1 ++ (List.replicate a 0 ++ q))
  | 0, j, q => by simp [CReachIn4]
  | a + 1, j, q => by
    have h1 := jumps j (List.replicate a 0) q
    have h2 := zeros a j (0 :: q)
    refine creachIn4_cast (creachIn4_trans h1 (creachIn4_cast h2 rfl (by simp) rfl))
      (by ring) ?_ ?_
    · rw [List.replicate_succ', List.append_assoc]
      rfl
    · rw [List.replicate_succ', List.append_assoc]
      rfl

lemma start_twelve (q : ℕ) :
    start (12 * q) (6 * q) = List.replicate (6 * q) 0 ++ List.replicate (6 * q) 1 := by
  unfold start
  rw [show 12 * q - 6 * q = 6 * q by omega]

lemma wstar_twelve (q : ℕ) :
    wstar (12 * q) (6 * q) = List.replicate (6 * q) 1 ++ List.replicate (6 * q) 0 := by
  unfold wstar
  rw [start_twelve, show 12 * q - 12 * q / 2 = (List.replicate (6 * q) 0).length by
    simp; omega, List.rotate_append_length_eq]

/-- The far word is reached in `12 q^2` moves. -/
theorem reach_star (q : ℕ) :
    CReachIn4 (12 * q * q) (start (12 * q) (6 * q)) (wstar (12 * q) (6 * q)) := by
  have h := zeros (6 * q) (2 * q) []
  rw [List.append_nil, List.append_nil, show 3 * (2 * q) = 6 * q by ring] at h
  rw [start_twelve, wstar_twelve]
  exact creachIn4_cast h (by ring) rfl rfl

/-- The distance from the start word to the far word is at least `6 q^2`. -/
theorem cdist4_star (q : ℕ) :
    6 * q ^ 2 ≤ cdist4 (start (12 * q) (6 * q)) (wstar (12 * q) (6 * q)) := by
  have hm := Nat.sInf_mem
    (s := {m | CReachIn4 m (start (12 * q) (6 * q)) (wstar (12 * q) (6 * q))}) ⟨_, reach_star q⟩
  have h := lower (12 * q) (6 * q) (by omega) (by omega) _ hm
  unfold cdist4
  rw [show 12 * q - 6 * q = 6 * q by omega, show 6 * q * (6 * q) = 36 * (q * q) by ring] at h
  rw [pow_two]
  generalize q * q = Q at *
  omega

/-! Group E: eccentricity and diameter. -/

lemma perm_finite (s : List ℕ) : Set.Finite {w | List.Perm w s} :=
  Set.Finite.subset (List.finite_toSet s.permutations) (fun _ hw => List.mem_permutations.2 hw)

lemma ecc4_bdd (n l : ℕ) :
    BddAbove {k | ∃ w, List.Perm w (start n l) ∧ cdist4 (start n l) w = k} := by
  apply Set.Finite.bddAbove
  apply Set.Finite.subset ((perm_finite (start n l)).image (fun w => cdist4 (start n l) w))
  rintro k ⟨w, hw, rfl⟩
  exact ⟨w, hw, rfl⟩

lemma diam4_bdd (n l : ℕ) :
    BddAbove {k | ∃ u w, List.Perm u (start n l) ∧ List.Perm w (start n l) ∧ cdist4 u w = k} := by
  apply Set.Finite.bddAbove
  apply Set.Finite.subset ((perm_finite (start n l)).image2 (fun u w => cdist4 u w)
    (perm_finite (start n l)))
  rintro k ⟨u, w, hu, hw, rfl⟩
  exact ⟨u, hu, w, hw, rfl⟩

lemma le_ecc4 (n l : ℕ) (w : List ℕ) (hw : List.Perm w (start n l)) :
    cdist4 (start n l) w ≤ ecc4 n l :=
  le_csSup (ecc4_bdd n l) ⟨w, hw, rfl⟩

lemma le_diam4 (n l : ℕ) (u w : List ℕ) (hu : List.Perm u (start n l))
    (hw : List.Perm w (start n l)) : cdist4 u w ≤ diam4 n l :=
  le_csSup (diam4_bdd n l) ⟨u, w, hu, hw, rfl⟩

lemma wstar_perm (n l : ℕ) : List.Perm (wstar n l) (start n l) :=
  List.rotate_perm _ _

lemma D4_twelve (q : ℕ) (hq : 3 ≤ q) : D4 (12 * q) < 6 * q ^ 2 := by
  unfold D4
  rw [if_pos (by omega), Nat.div_lt_iff_lt_mul (by norm_num),
    show 12 * q * (12 * q) = 144 * (q * q) by ring, pow_two]
  have : q ≤ q * q := Nat.le_mul_self q
  generalize q * q = Q at *
  omega

/-- The family: for `n = 12 q` with `q ≥ 3`, the printed value is less than `6 q^2`, and the
eccentricity and the diameter are at least `6 q^2`. -/
theorem ecc4_family (q : ℕ) (hq : 3 ≤ q) :
    D4 (12 * q) < 6 * q ^ 2 ∧ 6 * q ^ 2 ≤ ecc4 (12 * q) (12 * q / 2) ∧
      6 * q ^ 2 ≤ diam4 (12 * q) (12 * q / 2) := by
  rw [show 12 * q / 2 = 6 * q by omega]
  refine ⟨D4_twelve q hq, ?_, ?_⟩
  · exact le_trans (cdist4_star q) (le_ecc4 _ _ _ (wstar_perm _ _))
  · exact le_trans (cdist4_star q) (le_diam4 _ _ _ _ (List.Perm.refl _) (wstar_perm _ _))

/-! Group M: the main theorems at `n = 36`. -/

lemma w36_eq : w36 = wstar (12 * 3) (6 * 3) := by
  rw [wstar_twelve]
  rfl

/-- (a) Every path from `start 36 18` to `w36 = 1^18 0^18` has at least `54` moves. -/
theorem lower36 : ∀ m, CReachIn4 m (start 36 18) w36 → 54 ≤ m := by
  intro m hm
  rw [w36_eq] at hm
  have := lower (12 * 3) (6 * 3) (by norm_num) (by norm_num) m hm
  norm_num at this
  omega

/-- (b) The word `w36` is reached from `start 36 18` in `108` moves. -/
theorem reach36 : CReachIn4 108 (start 36 18) w36 := by
  rw [w36_eq]
  exact reach_star 3

/-- The printed value at `n = 36`. -/
theorem D4_36 : D4 36 = 53 := by
  decide

/-- (c) Conjecture 26, `k = 4`, fails at `n = 36`: the eccentricity of the central state is at
least `54`, and the printed value is `53`. -/
theorem conjecture26_false : D4 36 = 53 ∧ 54 ≤ ecc4 36 18 ∧ ecc4 36 18 ≠ D4 36 := by
  have h : 54 ≤ ecc4 36 18 := (ecc4_family 3 (le_refl 3)).2.1
  exact ⟨D4_36, h, by rw [D4_36]; omega⟩

/-- The same at `n = 36` for the diameter over all pairs of words. -/
theorem diam4_36 : 54 ≤ diam4 36 18 ∧ diam4 36 18 ≠ D4 36 := by
  have h : 54 ≤ diam4 36 18 := (ecc4_family 3 (le_refl 3)).2.2
  exact ⟨h, by rw [D4_36]; omega⟩

/-- The `k = 4` clause of Conjecture 26 (from `n = 12`) is false, under both readings. -/
theorem conjecture26_k4_false :
    ¬ (∀ n, 12 ≤ n → ecc4 n (n / 2) = D4 n) ∧ ¬ (∀ n, 12 ≤ n → diam4 n (n / 2) = D4 n) :=
  ⟨fun h => conjecture26_false.2.2 (h 36 (by norm_num)),
    fun h => diam4_36.2 (h 36 (by norm_num))⟩

/-- The clause also fails if it is read as holding only for all large `n`. -/
theorem conjecture26_k4_false_eventually :
    (¬ ∃ N, ∀ n, N ≤ n → ecc4 n (n / 2) = D4 n) ∧
      (¬ ∃ N, ∀ n, N ≤ n → diam4 n (n / 2) = D4 n) := by
  constructor
  · rintro ⟨N, hN⟩
    obtain ⟨h1, h2, -⟩ := ecc4_family (N + 3) (by omega)
    rw [hN (12 * (N + 3)) (by omega)] at h2
    exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
  · rintro ⟨N, hN⟩
    obtain ⟨h1, -, h3⟩ := ecc4_family (N + 3) (by omega)
    rw [hN (12 * (N + 3)) (by omega)] at h3
    exact absurd (lt_of_lt_of_le h1 h3) (lt_irrefl _)

end CayleyPy4Conj26
