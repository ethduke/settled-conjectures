import Mathlib

/-!
Conjecture 17 of arXiv 2603.22195v1 (CayleyPy-4), subsection Schreier coset graph few coincide,
inverse closed case: a complete proof (`conjecture17`), together with the diameter `ceil(M/2)` for
every type `(1, ..., 1, D)` with `2 ≤ D ≤ n` (`diam_eq`), including `D = 2` (`diam_two`).

Setting. Words are `List ℕ`. A move (`Move`) rotates three consecutive letters to the left
(`u ++ [a,b,c] ++ v` to `u ++ [b,c,a] ++ v`) or to the right (to `u ++ [c,a,b] ++ v`); the
moves are their own inverses as a set. `ReachIn m w w'` means exactly `m` moves, `ReachLe m`
at most `m`. `dist s w` is the least `m` with `ReachIn m s w`, `d w` the distance of `w` from
its sorted rearrangement `sortW w` (merge sort). The start word is
`start D n = [0, 1, ..., n-D-1] ++ [n-D]^D` (the central state of the paper), and `diam D n`
is the largest `dist (start D n) w` over the rearrangements `w` of the start word.
`M D n = C(n,2) - C(D,2)`.

Proved here (no gaps).
* `reach_sorted`, `reach_start`: a word with a repeated letter reaches its sorted
  rearrangement, so every distance in `diam` is finite.
* `diam_ge` (L1, lower bound for all `n`): `ceil(M/2) ≤ diam D n` for `2 ≤ D ≤ n`; a move changes
  the inversion count by at most `2` (`inv_move`) and the reversed start word has `M`
  inversions (`inv_start_reverse`).
* L2, the peel step: `jump`, `oddR`, `oddL`, `peel_even`, `peel_odd`, `peel_step`, `peel_bound`,
  and the mirror image `peelL_step`, `peelL_bound`; L5, the pair slide: `pairSlide_one`,
  `pairSlide`, `pairSlide_bound`; L3, the cost identity per peel step: `Mw_remove`, `peel_cost`.
* `printed_four`, `printed_three`: the printed formulas equal `ceil(M/2)`, and
  `conjecture17_iff`: `Conjecture17` holds exactly when `diam D n = ceil(M/2)` in its range.
* The reduction: `diam_eq_of_upperBound`, `conjecture17_of_upperBound` (from `UpperBound 4 n`
  for `n ≥ 5` and `UpperBound 3 n` for `n ≥ 3`), and `conjecture17_of_all` (from the
  generalisation `UpperBoundAll` to all types with a repeated letter).
* A kernel check (breadth-first layers, proved sound): `UpperBound 3 n` for `3 ≤ n ≤ 8` and
  `UpperBound 4 n` for `4 ≤ n ≤ 8`, hence `diam_small` and `conjecture17_upTo_eight`.

* The upper bound for every `D ≥ 2` and `n ≥ D` (`upperBound_all`), by min-letter insertion
  analysed in blocks of four letters. `stepK` is the peel step L2 (Lemma P) with the choice of
  the transposed pair by rule N, including step (K): after a tight odd peel the next letter is not
  the last letter of the rest. `block4` (Lemma B) peels four letters in at most `2n - 5` moves,
  where the parity argument is a single `omega`; `block1`, `block2`, `block3` are the base cases.
  `upper_gen` is the induction `k` to `k - 4` in relabelled form: the letters `l` in front may be
  arbitrary, the rest is `D` copies of one letter.
* `diam_eq`: `diam D n = ceil(M/2)` for `2 ≤ D ≤ n`; `diam_two`: for `D = 2` this is
  `floor(n(n-1)/4)`; `conjecture17`: Conjecture 17 as printed.
The kernel check below is kept from the base development; the main proof does not use it.

Reading of the paper. The clause for `3` coinciding letters is printed as correct from
`n = 2`; there is no word of length `2` with `3` equal letters (the printed value at `n = 2` is
`-1`), so that clause is stated from `n = 3`, where both sides are `0`.
-/

namespace CayleyPy4Conj17

/-- One move: rotate a window of three consecutive letters to the left (`abc` to `bca`) or to
the right (`abc` to `cab`). -/
def Move (w w' : List ℕ) : Prop :=
  ∃ (u v : List ℕ) (a b c : ℕ), w = u ++ [a, b, c] ++ v ∧
    (w' = u ++ [b, c, a] ++ v ∨ w' = u ++ [c, a, b] ++ v)

/-- `ReachIn m w w'`: the word `w'` is obtained from `w` by exactly `m` moves. -/
def ReachIn : ℕ → List ℕ → List ℕ → Prop
  | 0, w, w' => w = w'
  | m + 1, w, w' => ∃ x, Move w x ∧ ReachIn m x w'

/-- `ReachLe m w w'`: the word `w'` is obtained from `w` by at most `m` moves. -/
def ReachLe (m : ℕ) (w w' : List ℕ) : Prop :=
  ∃ k, k ≤ m ∧ ReachIn k w w'

/-- The distance from `s` to `w`: the least number of moves (an infimum in `ℕ`). -/
noncomputable def dist (s w : List ℕ) : ℕ :=
  sInf {m | ReachIn m s w}

/-- The sorted rearrangement of a word. -/
def sortW (w : List ℕ) : List ℕ :=
  w.mergeSort (fun a b => decide (a ≤ b))

/-- The distance of a word from its sorted rearrangement. -/
noncomputable def d (w : List ℕ) : ℕ :=
  dist w (sortW w)

/-- The start word of Conjecture 17: `0, 1, ..., n-D-1` followed by `D` copies of `n-D`. -/
def start (D n : ℕ) : List ℕ :=
  List.range (n - D) ++ List.replicate D (n - D)

/-- The diameter (eccentricity of the start word): the largest distance from `start D n` to a
rearrangement of `start D n`. -/
noncomputable def diam (D n : ℕ) : ℕ :=
  sSup {k | ∃ w, List.Perm w (start D n) ∧ dist (start D n) w = k}

/-- `M = C(n,2) - C(D,2)`, the largest inversion count of the type `(1, ..., 1, D)`. -/
def M (D n : ℕ) : ℕ :=
  n.choose 2 - D.choose 2

/-! Basic facts on moves -/

lemma move_symm {w w' : List ℕ} (h : Move w w') : Move w' w := by
  obtain ⟨u, v, a, b, c, rfl, h | h⟩ := h
  · exact ⟨u, v, b, c, a, h, Or.inr rfl⟩
  · exact ⟨u, v, c, a, b, h, Or.inl rfl⟩

lemma move_perm {w w' : List ℕ} (h : Move w w') : List.Perm w w' := by
  obtain ⟨u, v, a, b, c, rfl, h | h⟩ := h
  · subst h
    refine List.Perm.append_right _ (List.Perm.append_left _ ?_)
    exact List.Perm.trans (List.Perm.swap b a [c]) (List.Perm.cons b (List.Perm.swap c a []))
  · subst h
    refine List.Perm.append_right _ (List.Perm.append_left _ ?_)
    exact List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _)

lemma move_append {w w' : List ℕ} (h : Move w w') (p q : List ℕ) :
    Move (p ++ w ++ q) (p ++ w' ++ q) := by
  obtain ⟨u, v, a, b, c, rfl, h | h⟩ := h
  · subst h
    exact ⟨p ++ u, v ++ q, a, b, c, by simp, Or.inl (by simp)⟩
  · subst h
    exact ⟨p ++ u, v ++ q, a, b, c, by simp, Or.inr (by simp)⟩

lemma move_reverse {w w' : List ℕ} (h : Move w w') : Move w.reverse w'.reverse := by
  obtain ⟨u, v, a, b, c, rfl, h | h⟩ := h
  · subst h
    exact ⟨v.reverse, u.reverse, c, b, a, by simp, Or.inr (by simp)⟩
  · subst h
    exact ⟨v.reverse, u.reverse, c, b, a, by simp, Or.inl (by simp)⟩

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

lemma reachIn_cast {m : ℕ} {x y x' y' : List ℕ} (h : ReachIn m x y) (hx : x = x')
    (hy : y = y') : ReachIn m x' y' := by
  subst hx hy
  exact h

/-- Composition, with the middle word matched up to an equation. -/
lemma reachIn_trans' {m k : ℕ} {x y y' z : List ℕ} (h1 : ReachIn m x y) (hy : y = y')
    (h2 : ReachIn k y' z) : ReachIn (m + k) x z := by
  subst hy
  exact reachIn_trans h1 h2

lemma reachIn_symm : ∀ {m : ℕ} {x y : List ℕ}, ReachIn m x y → ReachIn m y x
  | 0, x, y, h => by
    rw [reachIn_zero] at h ⊢
    exact h.symm
  | m + 1, x, y, ⟨t, ht, h⟩ => by
    have h1 : ReachIn m y t := reachIn_symm h
    have h2 : ReachIn 1 t x := reachIn_one.2 (move_symm ht)
    exact reachIn_trans h1 h2

lemma reachIn_append : ∀ {m : ℕ} {x y : List ℕ}, ReachIn m x y → ∀ p q : List ℕ,
    ReachIn m (p ++ x ++ q) (p ++ y ++ q)
  | 0, x, y, h, p, q => by
    rw [reachIn_zero] at h ⊢
    rw [h]
  | m + 1, x, y, ⟨t, ht, h⟩, p, q => ⟨p ++ t ++ q, move_append ht p q, reachIn_append h p q⟩

lemma reachIn_reverse : ∀ {m : ℕ} {x y : List ℕ}, ReachIn m x y →
    ReachIn m x.reverse y.reverse
  | 0, x, y, h => by
    rw [reachIn_zero] at h ⊢
    rw [h]
  | m + 1, x, y, ⟨t, ht, h⟩ => ⟨t.reverse, move_reverse ht, reachIn_reverse h⟩

lemma reachIn_perm : ∀ {m : ℕ} {x y : List ℕ}, ReachIn m x y → List.Perm x y
  | 0, x, y, h => by
    rw [reachIn_zero] at h
    rw [h]
  | m + 1, x, y, ⟨t, ht, h⟩ => (move_perm ht).trans (reachIn_perm h)

lemma reachLe_mono {m m' : ℕ} {x y : List ℕ} (h : ReachLe m x y) (hm : m ≤ m') :
    ReachLe m' x y := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨k, le_trans hk hm, h⟩

lemma reachLe_of_reachIn {m : ℕ} {x y : List ℕ} (h : ReachIn m x y) : ReachLe m x y :=
  ⟨m, le_rfl, h⟩

lemma reachLe_trans {m k : ℕ} {x y z : List ℕ} (h1 : ReachLe m x y) (h2 : ReachLe k y z) :
    ReachLe (m + k) x z := by
  obtain ⟨m', hm, h1⟩ := h1
  obtain ⟨k', hk, h2⟩ := h2
  exact ⟨m' + k', by omega, reachIn_trans h1 h2⟩

lemma reachLe_symm {m : ℕ} {x y : List ℕ} (h : ReachLe m x y) : ReachLe m y x := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨k, hk, reachIn_symm h⟩

lemma reachLe_append {m : ℕ} {x y : List ℕ} (h : ReachLe m x y) (p q : List ℕ) :
    ReachLe m (p ++ x ++ q) (p ++ y ++ q) := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨k, hk, reachIn_append h p q⟩

lemma reachLe_reverse {m : ℕ} {x y : List ℕ} (h : ReachLe m x y) :
    ReachLe m x.reverse y.reverse := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨k, hk, reachIn_reverse h⟩


/-! L2: the peel step -/

/-- One jump: a letter moves two places to the right in one move (`z a b` to `a b z`). -/
lemma jump (p q : List ℕ) (z a b : ℕ) :
    ReachIn 1 (p ++ z :: a :: b :: q) (p ++ a :: b :: z :: q) :=
  reachIn_one.2 ⟨p, q, z, a, b, by simp, Or.inl (by simp)⟩

/-- The odd step to the right: `z a b` to `b z a` (the letter `z` moves one place to the
right and the pair `a b` of the other letters is transposed). -/
lemma oddR (p q : List ℕ) (z a b : ℕ) :
    ReachIn 1 (p ++ z :: a :: b :: q) (p ++ b :: z :: a :: q) :=
  reachIn_one.2 ⟨p, q, z, a, b, by simp, Or.inr (by simp)⟩

/-- The odd step around `z`: `x z y` to `y x z` (the letter `z` moves one place to the right
and its two neighbours are transposed). -/
lemma oddL (p q : List ℕ) (x z y : ℕ) :
    ReachIn 1 (p ++ x :: z :: y :: q) (p ++ y :: x :: z :: q) :=
  reachIn_one.2 ⟨p, q, x, z, y, by simp, Or.inr (by simp)⟩

/-- `k` jumps: a letter crosses a block of length `2k` in `k` moves, and the block keeps its
order. -/
lemma jumps : ∀ (k : ℕ) (p x q : List ℕ) (z : ℕ), x.length = 2 * k →
    ReachIn k (p ++ z :: (x ++ q)) (p ++ x ++ z :: q)
  | 0, p, x, q, z, h => by
    obtain rfl : x = [] := List.length_eq_zero_iff.1 (by omega)
    simp [reachIn_zero]
  | k + 1, p, x, q, z, h => by
    match x, h with
    | a :: b :: x', h =>
      have h1 := jump p (x' ++ q) z a b
      have h2 := jumps k (p ++ [a, b]) x' q z (by simp at h; omega)
      have h3 := reachIn_trans' h1 (by simp) h2
      rw [show 1 + k = k + 1 by omega] at h3
      simpa using h3

/-- L2, even case: if `r` has even length `2k`, the letter `z` reaches the end in `k` moves and
the other letters keep their order. -/
theorem peel_even (p r : List ℕ) (z k : ℕ) (h : r.length = 2 * k) :
    ReachIn k (p ++ z :: r) (p ++ r ++ [z]) := by
  simpa using jumps k p r [] z h

/-- L2, odd case: if `r` has odd length `2k+1`, the letter `z` reaches the end in `k+1` moves,
and the other letters `p ++ r` keep their order except one adjacent pair `a b`, which is
transposed. The pair may be any adjacent pair of `p ++ r` that starts at position
`p.length - 1` or later (the left neighbour of `z` and the letters after it). -/
theorem peel_odd (p r X Y : List ℕ) (z a b k : ℕ) (hr : r.length = 2 * k + 1)
    (hpr : p ++ r = X ++ a :: b :: Y) (hX : p.length ≤ X.length + 1) :
    ReachIn (k + 1) (p ++ z :: r) (X ++ b :: a :: Y ++ [z]) := by
  have key : (∃ a', X = p ++ a' ∧ r = a' ++ a :: b :: Y) ∨ (p = X ++ [a] ∧ r = b :: Y) := by
    rcases List.append_eq_append_iff.1 hpr with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · exact Or.inl ⟨a', h1, h2⟩
    · match c', h1, h2 with
      | [], h1, h2 => exact Or.inl ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
      | [x], h1, h2 =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
        obtain ⟨rfl, h2⟩ := h2
        exact Or.inr ⟨h1, h2.symm⟩
      | x :: y :: c'', h1, h2 =>
        have := congrArg List.length h1
        simp at this
        omega
  rcases key with ⟨a', rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [List.length_append, List.length_cons] at hr
    rcases Nat.even_or_odd a'.length with ⟨i, hi⟩ | ⟨i, hi⟩
    · -- jump over `a'`, odd step to the right, jump over `a :: Y`
      have h1 := jumps i p a' (a :: b :: Y) z (by omega)
      have h2 := oddR (p ++ a') Y z a b
      have h3 := jumps (k - i) (p ++ a' ++ [b]) (a :: Y) [] z (by simp; omega)
      have h4 := reachIn_trans' (reachIn_trans h1 h2) (by simp) h3
      rw [show i + 1 + (k - i) = k + 1 by omega] at h4
      simpa using h4
    · -- jump over `a' ++ [a]`, odd step around `z`, jump over `Y`
      have h1 := jumps (i + 1) p (a' ++ [a]) (b :: Y) z (by simp; omega)
      have h2 := oddL (p ++ a') Y a z b
      have h3 := jumps (k - i - 1) (p ++ a' ++ [b, a]) Y [] z (by omega)
      have h1' : ReachIn (i + 1) (p ++ z :: (a' ++ a :: b :: Y)) (p ++ a' ++ a :: z :: b :: Y) := by
        simpa using h1
      have h4 := reachIn_trans' (reachIn_trans h1' h2) (by simp) h3
      rw [show i + 1 + 1 + (k - i - 1) = k + 1 by omega] at h4
      simpa using h4
  · simp only [List.length_cons] at hr
    have h2 := oddL X Y a z b
    have h3 := jumps k (X ++ [b, a]) Y [] z (by omega)
    have h4 := reachIn_trans' h2 (by simp) h3
    rw [show 1 + k = k + 1 by omega] at h4
    simpa using h4

/-- The rest left by an R-peel of the letter `z` at position `p.length` with the letters `r`
after it: `p ++ r` if `r` has even length; `p ++ r` with one adjacent pair of the stretch
transposed if `r` has odd length. -/
def PeelRest (p r rest : List ℕ) : Prop :=
  (r.length % 2 = 0 ∧ rest = p ++ r) ∨
  (r.length % 2 = 1 ∧ ∃ (X Y : List ℕ) (a b : ℕ), p ++ r = X ++ a :: b :: Y ∧
    p.length ≤ X.length + 1 ∧ rest = X ++ b :: a :: Y)

/-- L2 (peel step): moving the letter `z` to the end costs `ceil(r.length / 2)` moves. -/
theorem peel_step {p r rest : List ℕ} (z : ℕ) (h : PeelRest p r rest) :
    ReachIn ((r.length + 1) / 2) (p ++ z :: r) (rest ++ [z]) := by
  rcases h with ⟨h0, rfl⟩ | ⟨h1, X, Y, a, b, hpr, hX, rfl⟩
  · have := peel_even p r z (r.length / 2) (by omega)
    rwa [show (r.length + 1) / 2 = r.length / 2 by omega]
  · have := peel_odd p r X Y z a b (r.length / 2) (by omega) hpr hX
    rwa [show (r.length + 1) / 2 = r.length / 2 + 1 by omega]

/-- L2 in the form of a distance bound: `d(w) ≤ ceil(r/2) + d(w')`. -/
theorem peel_bound {p r rest s : List ℕ} {z m : ℕ} (h : PeelRest p r rest)
    (hs : ReachLe m rest s) : ReachLe ((r.length + 1) / 2 + m) (p ++ z :: r) (s ++ [z]) :=
  reachLe_trans (reachLe_of_reachIn (peel_step z h)) (by simpa using reachLe_append hs [] [z])

/-- The rest is a rearrangement of the word with `z` removed. -/
lemma PeelRest.perm {p r rest : List ℕ} (h : PeelRest p r rest) : List.Perm rest (p ++ r) := by
  rcases h with ⟨_, rfl⟩ | ⟨_, X, Y, a, b, hpr, _, rfl⟩
  · exact List.Perm.refl _
  · rw [hpr]
    exact List.Perm.append_left X (List.Perm.swap a b Y)

/-- The rest left by an L-peel (the mirror image): the letter `a` at position `r.length` moves
to the front past the letters `r` before it. -/
def PeelRestL (r p rest : List ℕ) : Prop :=
  (r.length % 2 = 0 ∧ rest = r ++ p) ∨
  (r.length % 2 = 1 ∧ ∃ (X Y : List ℕ) (c e : ℕ), r ++ p = X ++ c :: e :: Y ∧
    X.length + 1 ≤ r.length ∧ rest = X ++ e :: c :: Y)

lemma PeelRestL.reverse {r p rest : List ℕ} (h : PeelRestL r p rest) :
    PeelRest p.reverse r.reverse rest.reverse := by
  rcases h with ⟨h0, rfl⟩ | ⟨h1, X, Y, c, e, hrp, hX, rfl⟩
  · left
    exact ⟨by simpa using h0, by simp⟩
  · right
    refine ⟨by simpa using h1, Y.reverse, X.reverse, e, c, ?_, ?_, by simp⟩
    · rw [← List.reverse_append, hrp]
      simp
    · have := congrArg List.length hrp
      simp at this ⊢
      omega

/-- L-peel step (mirror image of `peel_step`): moving the letter `a` to the front costs
`ceil(r.length / 2)` moves. -/
theorem peelL_step {r p rest : List ℕ} (a : ℕ) (h : PeelRestL r p rest) :
    ReachIn ((r.length + 1) / 2) (r ++ a :: p) (a :: rest) := by
  have h1 := reachIn_reverse (peel_step a h.reverse)
  simp only [List.length_reverse, List.reverse_append, List.reverse_cons, List.reverse_reverse,
    List.reverse_nil, List.nil_append, List.append_assoc, List.singleton_append] at h1
  simpa using h1

/-- L-peel step in the form of a distance bound. -/
theorem peelL_bound {r p rest s : List ℕ} {a m : ℕ} (h : PeelRestL r p rest)
    (hs : ReachLe m rest s) : ReachLe ((r.length + 1) / 2 + m) (r ++ a :: p) (a :: s) :=
  reachLe_trans (reachLe_of_reachIn (peelL_step a h)) (by simpa using reachLe_append hs [a] [])

/-! L5: the pair slide -/

/-- `z z x` to `x z z` in one move. -/
lemma pairSlide_one (p q : List ℕ) (z x : ℕ) :
    ReachIn 1 (p ++ z :: z :: x :: q) (p ++ x :: z :: z :: q) :=
  reachIn_one.2 ⟨p, q, z, z, x, by simp, Or.inr (by simp)⟩

/-- A pair `z z` crosses a block `u` in `u.length` moves, and the block keeps its order. -/
lemma pairSlide : ∀ (u p q : List ℕ) (z : ℕ),
    ReachIn u.length (p ++ z :: z :: (u ++ q)) (p ++ u ++ z :: z :: q)
  | [], p, q, z => by simp [reachIn_zero]
  | x :: u, p, q, z => by
    have h1 := pairSlide_one p (u ++ q) z x
    have h2 := pairSlide u (p ++ [x]) q z
    have h3 := reachIn_trans' h1 (by simp) h2
    rw [show 1 + u.length = (x :: u).length by simp; omega] at h3
    simpa using h3

/-- L5 in the form of a distance bound: `d(v z z u) ≤ |u| + d(v u)`. -/
theorem pairSlide_bound {v u s : List ℕ} {z m : ℕ} (hs : ReachLe m (v ++ u) s) :
    ReachLe (u.length + m) (v ++ z :: z :: u) (s ++ [z, z]) :=
  reachLe_trans (reachLe_of_reachIn (by simpa using pairSlide u v [] z))
    (by simpa using reachLe_append hs [] [z, z])


/-! Every rearrangement of a word with a repeated letter is reachable -/

/-- Any letter can be moved to the end, leaving a rearrangement of the other letters. -/
lemma move_to_end_any (p q : List ℕ) (z : ℕ) (h : ¬ (p = [] ∧ q.length = 1)) :
    ∃ r m, List.Perm r (p ++ q) ∧ ReachIn m (p ++ z :: q) (r ++ [z]) := by
  rcases Nat.mod_two_eq_zero_or_one q.length with h0 | h1
  · exact ⟨p ++ q, _, List.Perm.refl _, peel_step z (Or.inl ⟨h0, rfl⟩)⟩
  · rcases List.eq_nil_or_concat' p with rfl | ⟨X, a, rfl⟩
    · match q, h, h1 with
      | b :: c :: q'', _, h1 =>
        refine ⟨c :: b :: q'', _, ?_,
          peel_step z (Or.inr ⟨h1, [], q'', b, c, by simp, by simp, by simp⟩)⟩
        simpa using List.Perm.swap b c q''
      | [b], h, _ => exact absurd ⟨rfl, rfl⟩ h
      | [], _, h1 => simp at h1
    · match q, h1 with
      | b :: q', h1 =>
        refine ⟨X ++ b :: a :: q', _, ?_,
          peel_step z (Or.inr ⟨h1, X, q', a, b, by simp, by simp, rfl⟩)⟩
        simpa using List.Perm.append_left X (List.Perm.swap a b q')
      | [], h1 => simp at h1

/-- Any letter can be moved to the front, leaving a rearrangement of the other letters. -/
lemma move_to_front_any (p q : List ℕ) (a : ℕ) (h : ¬ (q = [] ∧ p.length = 1)) :
    ∃ r m, List.Perm r (p ++ q) ∧ ReachIn m (p ++ a :: q) (a :: r) := by
  obtain ⟨r, m, hr, hm⟩ := move_to_end_any q.reverse p.reverse a (by simpa using h)
  refine ⟨r.reverse, m, ?_, ?_⟩
  · refine (List.reverse_perm r).trans (hr.trans ?_)
    rw [← List.reverse_append]
    exact List.reverse_perm _
  · simpa using reachIn_reverse hm

/-- If some letter of `w` is repeated, `w` reaches its sorted rearrangement `w'`. -/
theorem reach_sorted : ∀ (n : ℕ) (w w' : List ℕ), w.length = n → List.Perm w w' →
    w'.Pairwise (· ≤ ·) → ¬ w.Nodup → ∃ m, ReachIn m w w'
  | 0, w, w', hn, _, _, hd => by
    rw [List.length_eq_zero_iff] at hn
    subst hn
    exact absurd List.nodup_nil hd
  | n + 1, w, w', hn, hp, hs, hd => by
    by_cases hall : ∃ c, ∀ x ∈ w, x = c
    · obtain ⟨c, hc⟩ := hall
      have hw : w = List.replicate w.length c := List.eq_replicate_iff.2 ⟨rfl, hc⟩
      have hw' : w' = List.replicate w.length c := by
        rw [hw] at hp
        simpa using (List.perm_replicate.1 hp.symm)
      exact ⟨0, by rw [reachIn_zero, hw', ← hw]⟩
    · have hne : w' ≠ [] := by
        intro h
        rw [h] at hp
        have := hp.length_eq
        rw [hn] at this
        simp at this
      obtain ⟨s', z, hws⟩ := (List.eq_nil_or_concat' w').resolve_left hne
      obtain ⟨a, s2, hwa⟩ : ∃ a s2, w' = a :: s2 := by
        cases w' with
        | nil => exact absurd rfl hne
        | cons a s2 => exact ⟨a, s2, rfl⟩
      have hzw : z ∈ w := hp.symm.subset (by rw [hws]; simp)
      have haw : a ∈ w := hp.symm.subset (by rw [hwa]; simp)
      -- the sorted word lies between `a` and `z`
      have hbetween : ∀ y ∈ w, a ≤ y ∧ y ≤ z := by
        intro y hy
        have hy' : y ∈ w' := hp.subset hy
        constructor
        · rw [hwa] at hy' hs
          rcases List.mem_cons.1 hy' with rfl | hy''
          · exact le_rfl
          · exact (List.pairwise_cons.1 hs).1 y hy''
        · rw [hws] at hy' hs
          rcases List.mem_append.1 hy' with hy'' | hy''
          · exact (List.pairwise_append.1 hs).2.2 y hy'' z (by simp)
          · simp at hy''
            omega
      -- some letter occurs twice
      obtain ⟨x, hx⟩ : ∃ x, 2 ≤ w.count x := by
        by_contra hcon
        push Not at hcon
        exact hd (List.nodup_iff_count_le_one.2 (fun x => by have := hcon x; omega))
      obtain ⟨p, q, hw⟩ := List.append_of_mem hzw
      have hcond : ¬ (p = [] ∧ q.length = 1) := by
        rintro ⟨rfl, hq⟩
        match q, hq with
        | [b], _ =>
          apply hall
          refine ⟨z, ?_⟩
          rw [hw] at hd ⊢
          simp at hd
          simp [hd]
      obtain ⟨r, m1, hr, hm1⟩ := move_to_end_any p q z hcond
      rw [← hw] at hm1
      have hrs : List.Perm r s' :=
        (List.perm_append_right_iff [z]).1 (((reachIn_perm hm1).symm.trans hp).trans
          (by rw [hws]))
      have hrlen : r.length = n := by
        have := (reachIn_perm hm1).length_eq
        simp at this
        omega
      by_cases hrd : r.Nodup
      · -- L-peel of the first letter of the sorted word
        obtain ⟨p2, q2, hw2⟩ := List.append_of_mem haw
        have hcond2 : ¬ (q2 = [] ∧ p2.length = 1) := by
          rintro ⟨rfl, hp2⟩
          match p2, hp2 with
          | [b], _ =>
            apply hall
            refine ⟨a, ?_⟩
            rw [hw2] at hd ⊢
            simp at hd
            simp [hd]
        obtain ⟨r2, m2, hr2, hm2⟩ := move_to_front_any p2 q2 a hcond2
        rw [← hw2] at hm2
        have hrs2 : List.Perm r2 s2 :=
          (List.perm_cons a).1 (((reachIn_perm hm2).symm.trans hp).trans (by rw [hwa]))
        have hr2d : ¬ r2.Nodup := by
          intro hr2d
          apply hall
          refine ⟨a, fun y hy => ?_⟩
          have e1 := (reachIn_perm hm1).count_eq x
          have e2 := (reachIn_perm hm2).count_eq x
          have c1 := List.nodup_iff_count_le_one.1 hrd x
          have c2 := List.nodup_iff_count_le_one.1 hr2d x
          simp only [List.count_append, List.count_cons, List.count_nil, beq_iff_eq] at e1 e2
          have hxz : z = x := by
            by_contra hne
            simp [hne] at e1
            omega
          have hxa : a = x := by
            by_contra hne
            simp [hne] at e2
            omega
          have := hbetween y hy
          omega
        have hr2len : r2.length = n := by
          have := (reachIn_perm hm2).length_eq
          simp at this
          omega
        have hs2 : s2.Pairwise (· ≤ ·) := by
          rw [hwa] at hs
          exact hs.of_cons
        obtain ⟨m3, hm3⟩ := reach_sorted n r2 s2 hr2len hrs2 hs2 hr2d
        refine ⟨m2 + m3, reachIn_trans' hm2 rfl ?_⟩
        rw [hwa]
        simpa using reachIn_append hm3 [a] []
      · have hs' : s'.Pairwise (· ≤ ·) := by
          rw [hws] at hs
          exact (List.pairwise_append.1 hs).1
        obtain ⟨m3, hm3⟩ := reach_sorted n r s' hrlen hrs hs' hrd
        refine ⟨m1 + m3, reachIn_trans' hm1 rfl ?_⟩
        rw [hws]
        simpa using reachIn_append hm3 [] [z]


/-! The start word -/

lemma start_sorted (D n : ℕ) : (start D n).Pairwise (· ≤ ·) := by
  unfold start
  rw [List.pairwise_append]
  refine ⟨List.pairwise_lt_range.imp (fun h => le_of_lt h),
    List.pairwise_replicate.2 (Or.inr le_rfl), ?_⟩
  intro a ha b hb
  simp at ha hb
  omega

lemma start_not_nodup {D : ℕ} (n : ℕ) (hD : 2 ≤ D) : ¬ (start D n).Nodup := by
  unfold start
  intro h
  have := (List.nodup_append.1 h).2.1
  rw [List.nodup_replicate] at this
  omega

lemma start_length {D n : ℕ} (hn : D ≤ n) : (start D n).length = n := by
  simp [start]
  omega

/-- Every rearrangement of the start word reaches the start word (`D ≥ 2`), so the distances
in the definition of `diam` are finite. -/
theorem reach_start {D n : ℕ} (hD : 2 ≤ D) {w : List ℕ} (hw : List.Perm w (start D n)) :
    ∃ m, ReachIn m w (start D n) :=
  reach_sorted _ w _ rfl hw (start_sorted D n) (fun h => start_not_nodup n hD (hw.nodup_iff.1 h))

/-- The sorted rearrangement of a word of the type is the start word. -/
lemma sortW_eq {D n : ℕ} {w : List ℕ} (hw : List.Perm w (start D n)) : sortW w = start D n :=
  List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (List.pairwise_mergeSort' (· ≤ ·) w)
    (start_sorted D n) ((List.mergeSort_perm w _).trans hw)

/-! Distances and the diameter -/

lemma dist_le {s w : List ℕ} {m : ℕ} (h : ReachLe m s w) : dist s w ≤ m := by
  obtain ⟨k, hk, h⟩ := h
  exact le_trans (Nat.sInf_le h) hk

lemma reachIn_dist {s w : List ℕ} (h : ∃ m, ReachIn m s w) : ReachIn (dist s w) s w :=
  Nat.sInf_mem h

lemma le_dist {s w : List ℕ} {L : ℕ} (h : ∃ m, ReachIn m s w)
    (hL : ∀ m, ReachIn m s w → L ≤ m) : L ≤ dist s w :=
  le_csInf h hL

lemma dist_symm (s w : List ℕ) : dist s w = dist w s := by
  unfold dist
  congr 1
  ext m
  exact ⟨reachIn_symm, reachIn_symm⟩

/-- For a word of the type, the distance from the sorted word is the distance from the start. -/
lemma d_eq_dist {D n : ℕ} {w : List ℕ} (hw : List.Perm w (start D n)) :
    d w = dist (start D n) w := by
  unfold d
  rw [sortW_eq hw, dist_symm]

lemma diam_set_bdd (D n : ℕ) :
    BddAbove {k | ∃ w, List.Perm w (start D n) ∧ dist (start D n) w = k} := by
  apply Set.Finite.bddAbove
  apply Set.Finite.subset ((List.finite_toSet (start D n).permutations).image
    (fun w => dist (start D n) w))
  rintro k ⟨w, hw, rfl⟩
  exact ⟨w, List.mem_permutations.2 hw, rfl⟩

lemma dist_le_diam {D n : ℕ} {w : List ℕ} (hw : List.Perm w (start D n)) :
    dist (start D n) w ≤ diam D n :=
  le_csSup (diam_set_bdd D n) ⟨w, hw, rfl⟩

lemma diam_le {D n B : ℕ} (h : ∀ w, List.Perm w (start D n) → dist (start D n) w ≤ B) :
    diam D n ≤ B :=
  csSup_le ⟨_, start D n, List.Perm.refl _, rfl⟩ (by
    rintro k ⟨w, hw, rfl⟩
    exact h w hw)

/-! Inversions and L1, the lower bound -/

/-- The number of inversions of a word: pairs of positions `i < j` with `w_i > w_j`. -/
def inv : List ℕ → ℕ
  | [] => 0
  | a :: l => l.countP (fun b => decide (b < a)) + inv l

/-- The inversions across two blocks. -/
def crossLt (u v : List ℕ) : ℕ :=
  (u.map (fun a => v.countP (fun b => decide (b < a)))).sum

lemma inv_append : ∀ u v : List ℕ, inv (u ++ v) = inv u + inv v + crossLt u v
  | [], v => by simp [inv, crossLt]
  | a :: u, v => by
    have ih := inv_append u v
    simp only [crossLt] at ih
    simp only [List.cons_append, inv, crossLt, List.map_cons, List.sum_cons, List.countP_append]
    omega

lemma crossLt_perm_right (u : List ℕ) {v v' : List ℕ} (h : List.Perm v v') :
    crossLt u v = crossLt u v' := by
  unfold crossLt
  congr 1
  exact List.map_congr_left (fun a _ => h.countP_eq _)

/-- L1: a move changes the number of inversions by at most `2`. -/
lemma inv_move {w w' : List ℕ} (h : Move w w') : inv w' ≤ inv w + 2 := by
  obtain ⟨u, v, a, b, c, rfl, h | h⟩ := h <;> subst h
  · have hp : List.Perm ([b, c, a] ++ v) ([a, b, c] ++ v) :=
      (move_perm ⟨[], v, a, b, c, by simp, Or.inl (by simp)⟩).symm
    rw [List.append_assoc, List.append_assoc, inv_append u, inv_append u,
      crossLt_perm_right u hp, inv_append _ v, inv_append _ v]
    simp only [inv, crossLt, List.countP_cons, List.countP_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    split_ifs <;> simp_all <;> omega
  · have hp : List.Perm ([c, a, b] ++ v) ([a, b, c] ++ v) :=
      (move_perm ⟨[], v, a, b, c, by simp, Or.inr (by simp)⟩).symm
    rw [List.append_assoc, List.append_assoc, inv_append u, inv_append u,
      crossLt_perm_right u hp, inv_append _ v, inv_append _ v]
    simp only [inv, crossLt, List.countP_cons, List.countP_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    split_ifs <;> simp_all <;> omega

lemma inv_reachIn : ∀ {m : ℕ} {w w' : List ℕ}, ReachIn m w w' → inv w' ≤ inv w + 2 * m
  | 0, w, w', h => by
    rw [reachIn_zero] at h
    rw [h]
    omega
  | m + 1, w, w', ⟨x, hx, h⟩ => by
    have h1 := inv_move hx
    have h2 := inv_reachIn h
    omega

lemma inv_sorted : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → inv l = 0
  | [], _ => rfl
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    simp only [inv, inv_sorted l h.2, add_zero]
    rw [List.countP_eq_zero]
    intro b hb
    have := h.1 b hb
    simp
    omega

lemma inv_range_reverse : ∀ k : ℕ, inv (List.range k).reverse = k.choose 2
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, inv,
      inv_range_reverse k]
    rw [List.countP_eq_length.2 (by intro b hb; simpa using hb), List.length_reverse,
      List.length_range, Nat.choose_succ_succ, Nat.choose_one_right]

lemma crossLt_replicate (D c : ℕ) (l : List ℕ) :
    crossLt (List.replicate D c) l = D * l.countP (fun b => decide (b < c)) := by
  simp [crossLt, List.map_replicate, List.sum_replicate]

lemma choose_two_add (k D : ℕ) : (k + D).choose 2 = k.choose 2 + k * D + D.choose 2 := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ, ih, Nat.choose_one_right,
      Nat.choose_succ_succ D 1, Nat.choose_one_right]
    ring

lemma inv_start (D n : ℕ) : inv (start D n) = 0 :=
  inv_sorted _ (start_sorted D n)

/-- The reversed start word has `M` inversions. -/
lemma inv_start_reverse {D n : ℕ} (hn : D ≤ n) : inv (start D n).reverse = M D n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + D := ⟨n - D, by omega⟩
  unfold start M
  rw [show k + D - D = k by omega, List.reverse_append, List.reverse_replicate, inv_append,
    inv_sorted _ (List.pairwise_replicate.2 (Or.inr le_rfl)), inv_range_reverse,
    crossLt_replicate, List.countP_eq_length.2 (by intro b hb; simpa using hb),
    List.length_reverse, List.length_range, choose_two_add, Nat.mul_comm D k]
  omega

/-- L1 for the start word: a walk from the start word to its reversal has at least `M/2`
moves. -/
theorem lower_bound_walk {D n m : ℕ} (hn : D ≤ n)
    (h : ReachIn m (start D n) (start D n).reverse) : M D n ≤ 2 * m := by
  have := inv_reachIn h
  rw [inv_start, inv_start_reverse hn] at this
  omega

/-- The lower bound, for all `n`: the diameter is at least `ceil(M/2)`. -/
theorem diam_ge {D n : ℕ} (hD : 2 ≤ D) (hn : D ≤ n) : (M D n + 1) / 2 ≤ diam D n := by
  have hrev : List.Perm (start D n).reverse (start D n) := List.reverse_perm _
  refine le_trans ?_ (dist_le_diam hrev)
  apply le_dist
  · obtain ⟨m, hm⟩ := reach_start hD hrev
    exact ⟨m, reachIn_symm hm⟩
  · intro m hm
    have := lower_bound_walk hn hm
    omega

/-! The upper bound hypothesis and the reduction -/

/-- The upper bound that remains open: every word of the type `(1, ..., 1, D)` (a
rearrangement of `start D n`) is sorted by at most `ceil(M/2)` moves. -/
def UpperBound (D n : ℕ) : Prop :=
  ∀ w : List ℕ, List.Perm w (start D n) → ReachLe ((M D n + 1) / 2) w (start D n)

/-- `UpperBound D n` says `d(w) ≤ ceil(M/2)` for every word `w` of the type. -/
theorem upperBound_iff {D n : ℕ} (hD : 2 ≤ D) :
    UpperBound D n ↔ ∀ w, List.Perm w (start D n) → d w ≤ (M D n + 1) / 2 := by
  constructor
  · intro h w hw
    rw [d_eq_dist hw]
    exact dist_le (reachLe_symm (h w hw))
  · intro h w hw
    have h1 := h w hw
    rw [d_eq_dist hw] at h1
    obtain ⟨m, hm⟩ := reach_start hD hw
    exact reachLe_symm ⟨dist (start D n) w, h1, reachIn_dist ⟨m, reachIn_symm hm⟩⟩

/-- With the upper bound, the diameter is exactly `ceil(M/2)`. -/
theorem diam_eq_of_upperBound {D n : ℕ} (hD : 2 ≤ D) (hn : D ≤ n) (h : UpperBound D n) :
    diam D n = (M D n + 1) / 2 :=
  le_antisymm (diam_le (fun w hw => dist_le (reachLe_symm (h w hw)))) (diam_ge hD hn)

/-! Conjecture 17 as printed -/

/-- Conjecture 17 of arXiv 2603.22195v1 (Schreier coset graph, few coincide, inverse closed,
consecutive 3-cycles), as printed: for `D = 4` coinciding letters from `n = 5`,
`(n^2-n-12)/4` for `n = 0, 1 mod 4` and `(n^2-n-10)/4` for `n = 2, 3 mod 4`; for `D = 3`
coinciding letters, `(n^2-n-4)/4` for `n = 0, 1 mod 4` and `(n^2-n-6)/4` for `n = 2, 3 mod 4`.
The paper says from `n = 2` for `D = 3`; there is no word of length `2` with `3` coinciding
letters (the printed value there is `-1`), so the clause is stated from `n = 3`. -/
def Conjecture17 : Prop :=
  (∀ n : ℕ, 5 ≤ n → (n % 4 = 0 ∨ n % 4 = 1) → (diam 4 n : ℚ) = ((n : ℚ) ^ 2 - n - 12) / 4) ∧
  (∀ n : ℕ, 5 ≤ n → (n % 4 = 2 ∨ n % 4 = 3) → (diam 4 n : ℚ) = ((n : ℚ) ^ 2 - n - 10) / 4) ∧
  (∀ n : ℕ, 3 ≤ n → (n % 4 = 0 ∨ n % 4 = 1) → (diam 3 n : ℚ) = ((n : ℚ) ^ 2 - n - 4) / 4) ∧
  (∀ n : ℕ, 3 ≤ n → (n % 4 = 2 ∨ n % 4 = 3) → (diam 3 n : ℚ) = ((n : ℚ) ^ 2 - n - 6) / 4)

lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)

lemma cast_formula {x n t : ℕ} (hn : 1 ≤ n) (h : 4 * x + t = n * (n - 1)) :
    (x : ℚ) = ((n : ℚ) ^ 2 - n - t) / 4 := by
  have h1 : ((4 * x + t : ℕ) : ℚ) = ((n * (n - 1) : ℕ) : ℚ) := by rw [h]
  rw [Nat.cast_mul, Nat.cast_sub hn] at h1
  push_cast at h1
  linarith

lemma mul_pred_mod_four {n : ℕ} (hn : 1 ≤ n) :
    ((n % 4 = 0 ∨ n % 4 = 1) → n * (n - 1) % 4 = 0) ∧
    ((n % 4 = 2 ∨ n % 4 = 3) → n * (n - 1) % 4 = 2) := by
  rw [Nat.mul_mod]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · rw [h, Nat.zero_mul]
    · rw [h, show (n - 1) % 4 = 0 by omega]
  · rcases h with h | h
    · rw [h, show (n - 1) % 4 = 1 by omega]
    · rw [h, show (n - 1) % 4 = 2 by omega]

/-- The printed formulas equal `ceil(M/2)` with `M = C(n,2) - C(D,2)`, `D = 4`. -/
theorem printed_four {n : ℕ} (hn : 4 ≤ n) :
    ((n % 4 = 0 ∨ n % 4 = 1) → (((M 4 n + 1) / 2 : ℕ) : ℚ) = ((n : ℚ) ^ 2 - n - 12) / 4) ∧
    ((n % 4 = 2 ∨ n % 4 = 3) → (((M 4 n + 1) / 2 : ℕ) : ℚ) = ((n : ℚ) ^ 2 - n - 10) / 4) := by
  have hT := two_mul_choose_two n
  have hP := mul_pred_mod_four (n := n) (by omega)
  have h12 : 12 ≤ n * (n - 1) := le_trans (by norm_num) (Nat.mul_le_mul hn (by omega : 3 ≤ n - 1))
  have hM : M 4 n = n.choose 2 - 6 := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hP.1 h
    exact_mod_cast cast_formula (t := 12) (by omega) (by rw [hM]; omega)
  · have := hP.2 h
    exact_mod_cast cast_formula (t := 10) (by omega) (by rw [hM]; omega)

/-- The printed formulas equal `ceil(M/2)` with `M = C(n,2) - C(D,2)`, `D = 3`. -/
theorem printed_three {n : ℕ} (hn : 3 ≤ n) :
    ((n % 4 = 0 ∨ n % 4 = 1) → (((M 3 n + 1) / 2 : ℕ) : ℚ) = ((n : ℚ) ^ 2 - n - 4) / 4) ∧
    ((n % 4 = 2 ∨ n % 4 = 3) → (((M 3 n + 1) / 2 : ℕ) : ℚ) = ((n : ℚ) ^ 2 - n - 6) / 4) := by
  have hT := two_mul_choose_two n
  have hP := mul_pred_mod_four (n := n) (by omega)
  have h6 : 6 ≤ n * (n - 1) := le_trans (by norm_num) (Nat.mul_le_mul hn (by omega : 2 ≤ n - 1))
  have hM : M 3 n = n.choose 2 - 3 := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hP.1 h
    exact_mod_cast cast_formula (t := 4) (by omega) (by rw [hM]; omega)
  · have := hP.2 h
    exact_mod_cast cast_formula (t := 6) (by omega) (by rw [hM]; omega)

/-- Conjecture 17 says exactly: the diameter is `ceil(M/2)` for `D = 4`, `n ≥ 5` and for
`D = 3`, `n ≥ 3`. -/
theorem conjecture17_iff : Conjecture17 ↔
    (∀ n : ℕ, 5 ≤ n → diam 4 n = (M 4 n + 1) / 2) ∧
    (∀ n : ℕ, 3 ≤ n → diam 3 n = (M 3 n + 1) / 2) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · have hp := printed_four (n := n) (by omega)
      have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases this with h | h | h | h
      · exact_mod_cast (h1 n hn (Or.inl h)).trans (hp.1 (Or.inl h)).symm
      · exact_mod_cast (h1 n hn (Or.inr h)).trans (hp.1 (Or.inr h)).symm
      · exact_mod_cast (h2 n hn (Or.inl h)).trans (hp.2 (Or.inl h)).symm
      · exact_mod_cast (h2 n hn (Or.inr h)).trans (hp.2 (Or.inr h)).symm
    · have hp := printed_three (n := n) hn
      have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases this with h | h | h | h
      · exact_mod_cast (h3 n hn (Or.inl h)).trans (hp.1 (Or.inl h)).symm
      · exact_mod_cast (h3 n hn (Or.inr h)).trans (hp.1 (Or.inr h)).symm
      · exact_mod_cast (h4 n hn (Or.inl h)).trans (hp.2 (Or.inl h)).symm
      · exact_mod_cast (h4 n hn (Or.inr h)).trans (hp.2 (Or.inr h)).symm
  · rintro ⟨h4, h3⟩
    refine ⟨fun n hn h => ?_, fun n hn h => ?_, fun n hn h => ?_, fun n hn h => ?_⟩
    · rw [h4 n hn]
      exact (printed_four (n := n) (by omega)).1 h
    · rw [h4 n hn]
      exact (printed_four (n := n) (by omega)).2 h
    · rw [h3 n hn]
      exact (printed_three (n := n) hn).1 h
    · rw [h3 n hn]
      exact (printed_three (n := n) hn).2 h

/-- The reduction: the upper bound for the two types implies Conjecture 17. -/
theorem conjecture17_of_upperBound (h4 : ∀ n : ℕ, 5 ≤ n → UpperBound 4 n)
    (h3 : ∀ n : ℕ, 3 ≤ n → UpperBound 3 n) : Conjecture17 :=
  conjecture17_iff.2 ⟨fun n hn => diam_eq_of_upperBound (by norm_num) (by omega) (h4 n hn),
    fun n hn => diam_eq_of_upperBound (by norm_num) hn (h3 n hn)⟩


/-! L3: the cost identity, and words of every type -/

/-- `Mw w`: the number of pairs of positions of `w` holding different letters. For a word of
type `c` this is `M(c) = C(n,2) - Σ_x C(m_x,2)`, the largest inversion count of the type. -/
def Mw : List ℕ → ℕ
  | [] => 0
  | a :: l => l.countP (fun b => decide (b ≠ a)) + Mw l

lemma Mw_perm {l l' : List ℕ} (h : List.Perm l l') : Mw l = Mw l' := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [Mw, ih, h.countP_eq]
  | swap x y l =>
    simp only [Mw, List.countP_cons]
    by_cases hxy : x = y
    · subst hxy
      simp
    · have hyx : y ≠ x := fun h => hxy h.symm
      simp [hxy, hyx]
      omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- L3, one step: removing one letter `z` lowers `Mw` by the number of other letters that
differ from `z`. -/
theorem Mw_remove (p r : List ℕ) (z : ℕ) :
    Mw (p ++ z :: r) = Mw (p ++ r) + (p ++ r).countP (fun b => decide (b ≠ z)) := by
  rw [Mw_perm List.perm_middle, Mw]
  omega

/-- L3 for an R-peel of the rightmost copy of `z`: `M(w) = M(w') + r + s`, with `r` the
number of letters after `z` and `s` the number of letters before `z` that differ from `z`.
Summed over a peeling that sorts `w`, the `r + s` add up to `M(w)`. -/
theorem peel_cost {p r rest : List ℕ} {z : ℕ} (hz : z ∉ r) (h : PeelRest p r rest) :
    Mw (p ++ z :: r) = Mw rest + r.length + p.countP (fun b => decide (b ≠ z)) := by
  rw [Mw_remove, Mw_perm h.perm, List.countP_append,
    (List.countP_eq_length (l := r)).2 (by
      intro b hb
      simp only [ne_eq, decide_eq_true_eq]
      rintro rfl
      exact hz hb)]
  omega

lemma Mw_replicate_append (D c : ℕ) (l : List ℕ) (hc : c ∉ l) :
    Mw (List.replicate D c ++ l) = D * l.length + Mw l := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [List.replicate_succ, List.cons_append, Mw, ih, List.countP_append,
      List.countP_eq_zero.2 (by intro b hb; simp at hb; simp [hb]),
      List.countP_eq_length.2 (by
        intro b hb
        simp only [ne_eq, decide_eq_true_eq]
        rintro rfl
        exact hc hb)]
    ring

lemma Mw_range_reverse : ∀ k : ℕ, Mw (List.range k).reverse = k.choose 2
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, Mw,
      Mw_range_reverse k]
    rw [List.countP_eq_length.2 (by intro b hb; simp at hb; simp; omega), List.length_reverse,
      List.length_range, Nat.choose_succ_succ, Nat.choose_one_right]

/-- `Mw` of the start word is `M = C(n,2) - C(D,2)`. -/
theorem Mw_start {D n : ℕ} (hn : D ≤ n) : Mw (start D n) = M D n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + D := ⟨n - D, by omega⟩
  have hp : List.Perm (start D (k + D)) (List.replicate D k ++ (List.range k).reverse) := by
    unfold start
    rw [show k + D - D = k by omega]
    exact List.perm_append_comm.trans (List.Perm.append_left _ (List.reverse_perm _).symm)
  rw [Mw_perm hp, Mw_replicate_append _ _ _ (by simp), Mw_range_reverse, List.length_reverse,
    List.length_range]
  unfold M
  rw [choose_two_add, Nat.mul_comm D k]
  omega

lemma sortW_perm (w : List ℕ) : List.Perm (sortW w) w :=
  List.mergeSort_perm w _

lemma sortW_sorted (w : List ℕ) : (sortW w).Pairwise (· ≤ ·) :=
  List.pairwise_mergeSort' (· ≤ ·) w

/-- Every word with a repeated letter reaches its sorted rearrangement. -/
theorem reach_sortW {w : List ℕ} (hw : ¬ w.Nodup) : ∃ m, ReachIn m w (sortW w) :=
  reach_sorted _ w _ rfl (sortW_perm w).symm (sortW_sorted w) hw

/-- The generalisation (every type with a repeated letter): `d(w) ≤ ceil(M(w)/2)`. -/
def UpperBoundAll : Prop :=
  ∀ w : List ℕ, ¬ w.Nodup → ReachLe ((Mw w + 1) / 2) w (sortW w)

/-- The generalisation implies the upper bound for the types of Conjecture 17. -/
theorem upperBound_of_all (h : UpperBoundAll) {D n : ℕ} (hD : 2 ≤ D) (hn : D ≤ n) :
    UpperBound D n := by
  intro w hw
  have := h w (fun hnd => start_not_nodup n hD (hw.nodup_iff.1 hnd))
  rwa [Mw_perm hw, Mw_start hn, sortW_eq hw] at this

/-- The generalisation implies Conjecture 17. -/
theorem conjecture17_of_all (h : UpperBoundAll) : Conjecture17 :=
  conjecture17_of_upperBound (fun n hn => upperBound_of_all h (by norm_num) (by omega))
    (fun n hn => upperBound_of_all h (by norm_num) hn)


/-! A kernel check for small `n`: breadth-first layers, proved sound -/

/-- The words one move away from `w`. -/
def nbrs : List ℕ → List (List ℕ)
  | [] => []
  | a :: t => (match t with
      | b :: c :: v => [b :: c :: a :: v, c :: a :: b :: v]
      | _ => []) ++ (nbrs t).map (List.cons a)

lemma move_of_mem_nbrs : ∀ {x y : List ℕ}, y ∈ nbrs x → Move x y
  | [], y, h => by simp [nbrs] at h
  | a :: t, y, h => by
    simp only [nbrs, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨y', hy', rfl⟩
    · rcases t with _ | ⟨b, _ | ⟨c, v⟩⟩
      · simp at h
      · simp at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact ⟨[], v, a, b, c, by simp, Or.inl (by simp)⟩
        · exact ⟨[], v, a, b, c, by simp, Or.inr (by simp)⟩
    · simpa using move_append (move_of_mem_nbrs hy') [a] []

/-- The base-`b` code of a word. -/
def code (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: w => a + b * code b w

lemma code_inj (b : ℕ) : ∀ x y : List ℕ, x.length = y.length → (∀ a ∈ x, a < b) →
    (∀ a ∈ y, a < b) → code b x = code b y → x = y
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | a :: x, a' :: y, hl, hx, hy, h => by
    simp only [code] at h
    have ha : a < b := hx a (by simp)
    have ha' : a' < b := hy a' (by simp)
    have h1 : a = a' := by
      have := congrArg (· % b) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at this
      exact this
    subst h1
    have h2 : code b x = code b y :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) (by omega : b * code b x = b * code b y)
    rw [code_inj b x y (by simpa using hl) (fun c hc => hx c (by simp [hc]))
      (fun c hc => hy c (by simp [hc])) h2]

/-- Adds the words of `l` whose code bit is not yet set in `vis` to the frontier `fr`, and
sets their bits. -/
def nubStep (b : ℕ) : ℕ → List (List ℕ) → List (List ℕ) → ℕ × List (List ℕ)
  | vis, fr, [] => (vis, fr)
  | vis, fr, x :: l =>
    if vis.testBit (code b x) then nubStep b vis fr l
    else nubStep b (vis ||| 2 ^ code b x) (x :: fr) l

/-- `k` breadth-first layers from the state `(visited bits, frontier)`; returns the visited
bits. -/
def bfs (b : ℕ) : ℕ → ℕ × List (List ℕ) → ℕ
  | 0, st => st.1
  | k + 1, st => bfs b k (nubStep b st.1 [] (st.2.flatMap nbrs))

/-- The check: every rearrangement of `s` has its bit set after `K` layers from `s`. -/
def check (b K : ℕ) (s : List ℕ) : Bool :=
  (s.permutations').all (fun w => (bfs b K (2 ^ code b s, [s])).testBit (code b w))

/-- Every set bit is the code of a word within `K` moves of `s`. -/
def Good (b : ℕ) (s : List ℕ) (K vis : ℕ) : Prop :=
  ∀ c, vis.testBit c = true → ∃ x, code b x = c ∧ ReachLe K s x

lemma nubStep_good (b : ℕ) (P : List ℕ → Prop) : ∀ (l fr : List (List ℕ)) (vis : ℕ),
    (∀ c, vis.testBit c = true → ∃ x, code b x = c ∧ P x) → (∀ x ∈ fr, P x) →
    (∀ x ∈ l, P x) →
    (∀ c, (nubStep b vis fr l).1.testBit c = true → ∃ x, code b x = c ∧ P x) ∧
    (∀ x ∈ (nubStep b vis fr l).2, P x)
  | [], fr, vis, hv, hf, _ => ⟨hv, hf⟩
  | x :: l, fr, vis, hv, hf, hl => by
    have hl' : ∀ y ∈ l, P y := fun y hy => hl y (by simp [hy])
    unfold nubStep
    split
    · exact nubStep_good b P l fr vis hv hf hl'
    · refine nubStep_good b P l (x :: fr) _ ?_ ?_ hl'
      · intro c hc
        rw [Nat.testBit_or, Nat.testBit_two_pow] at hc
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
        rcases hc with hc | rfl
        · exact hv c hc
        · exact ⟨x, rfl, hl x (by simp)⟩
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hl _ (by simp)
        · exact hf y hy

lemma bfs_good (b : ℕ) (s : List ℕ) : ∀ (k K : ℕ) (st : ℕ × List (List ℕ)),
    Good b s K st.1 → (∀ x ∈ st.2, ReachLe K s x) → Good b s (K + k) (bfs b k st)
  | 0, K, st, hv, _ => by simpa [bfs] using hv
  | k + 1, K, st, hv, hf => by
    have hstep := nubStep_good b (ReachLe (K + 1) s) (st.2.flatMap nbrs) [] st.1
      (fun c hc => (hv c hc).imp (fun x hx => ⟨hx.1, reachLe_mono hx.2 (by omega)⟩))
      (by simp) (by
        intro y hy
        rw [List.mem_flatMap] at hy
        obtain ⟨x, hx, hy⟩ := hy
        obtain ⟨j, hj, hr⟩ := hf x hx
        exact ⟨j + 1, by omega, reachIn_trans hr (reachIn_one.2 (move_of_mem_nbrs hy))⟩)
    have := bfs_good b s k (K + 1) _ hstep.1 hstep.2
    rw [show K + 1 + k = K + (k + 1) by omega] at this
    exact this

/-- A successful check proves the upper bound. -/
theorem upperBound_of_check {D n b K : ℕ} (hb : n - D < b) (hK : K ≤ (M D n + 1) / 2)
    (h : check b K (start D n) = true) : UpperBound D n := by
  intro w hw
  set s := start D n with hs
  have hg : Good b s (0 + K) (bfs b K (2 ^ code b s, [s])) := by
    apply bfs_good
    · intro c hc
      rw [Nat.testBit_two_pow] at hc
      simp only [decide_eq_true_eq] at hc
      exact ⟨s, hc, reachLe_of_reachIn (reachIn_zero.2 rfl)⟩
    · intro x hx
      rw [List.mem_singleton.1 hx]
      exact reachLe_of_reachIn (reachIn_zero.2 rfl)
  have hbit := List.all_eq_true.1 h w (List.mem_permutations'.2 hw)
  obtain ⟨x, hx, hxr⟩ := hg _ hbit
  have hxs : List.Perm s x := by
    obtain ⟨j, _, hj⟩ := hxr
    exact reachIn_perm hj
  have hlet : ∀ a ∈ s, a < b := by
    intro a ha
    rw [hs] at ha
    unfold start at ha
    simp at ha
    omega
  have hxw : x = w := code_inj b x w ((hxs.symm.trans hw.symm).length_eq)
    (fun a ha => hlet a (hxs.symm.subset ha)) (fun a ha => hlet a (hw.subset ha)) hx
  rw [hxw, Nat.zero_add] at hxr
  exact reachLe_mono (reachLe_symm hxr) hK

theorem upperBound_three_three : UpperBound 3 3 :=
  upperBound_of_check (b := 1) (K := 0) (by norm_num) (by decide) (by decide +kernel)

theorem upperBound_three_four : UpperBound 3 4 :=
  upperBound_of_check (b := 2) (K := 2) (by norm_num) (by decide) (by decide +kernel)

theorem upperBound_three_five : UpperBound 3 5 :=
  upperBound_of_check (b := 3) (K := 4) (by norm_num) (by decide) (by decide +kernel)

theorem upperBound_three_six : UpperBound 3 6 :=
  upperBound_of_check (b := 4) (K := 6) (by norm_num) (by decide) (by decide +kernel)

theorem upperBound_three_seven : UpperBound 3 7 :=
  upperBound_of_check (b := 5) (K := 9) (by norm_num) (by decide) (by decide +kernel)

theorem upperBound_three_eight : UpperBound 3 8 :=
  upperBound_of_check (b := 6) (K := 13) (by norm_num) (by decide) (by decide +kernel)

theorem upperBound_four_four : UpperBound 4 4 :=
  upperBound_of_check (b := 1) (K := 0) (by norm_num) (by decide) (by decide +kernel)

theorem upperBound_four_five : UpperBound 4 5 :=
  upperBound_of_check (b := 2) (K := 2) (by norm_num) (by decide) (by decide +kernel)

theorem upperBound_four_six : UpperBound 4 6 :=
  upperBound_of_check (b := 3) (K := 5) (by norm_num) (by decide) (by decide +kernel)

theorem upperBound_four_seven : UpperBound 4 7 :=
  upperBound_of_check (b := 4) (K := 8) (by norm_num) (by decide) (by decide +kernel)

theorem upperBound_four_eight : UpperBound 4 8 :=
  upperBound_of_check (b := 5) (K := 11) (by norm_num) (by decide) (by decide +kernel)

/-- The diameters for `n ≤ 8`. -/
theorem diam_small :
    diam 3 3 = 0 ∧ diam 3 4 = 2 ∧ diam 3 5 = 4 ∧ diam 3 6 = 6 ∧ diam 3 7 = 9 ∧
    diam 3 8 = 13 ∧ diam 4 4 = 0 ∧ diam 4 5 = 2 ∧ diam 4 6 = 5 ∧ diam 4 7 = 8 ∧
    diam 4 8 = 11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [diam_eq_of_upperBound (by norm_num) (by norm_num) upperBound_three_three]; decide
  · rw [diam_eq_of_upperBound (by norm_num) (by norm_num) upperBound_three_four]; decide
  · rw [diam_eq_of_upperBound (by norm_num) (by norm_num) upperBound_three_five]; decide
  · rw [diam_eq_of_upperBound (by norm_num) (by norm_num) upperBound_three_six]; decide
  · rw [diam_eq_of_upperBound (by norm_num) (by norm_num) upperBound_three_seven]; decide
  · rw [diam_eq_of_upperBound (by norm_num) (by norm_num) upperBound_three_eight]; decide
  · rw [diam_eq_of_upperBound (by norm_num) (by norm_num) upperBound_four_four]; decide
  · rw [diam_eq_of_upperBound (by norm_num) (by norm_num) upperBound_four_five]; decide
  · rw [diam_eq_of_upperBound (by norm_num) (by norm_num) upperBound_four_six]; decide
  · rw [diam_eq_of_upperBound (by norm_num) (by norm_num) upperBound_four_seven]; decide
  · rw [diam_eq_of_upperBound (by norm_num) (by norm_num) upperBound_four_eight]; decide

/-- Conjecture 17 holds as printed for `n ≤ 8` (both clauses, all residues). -/
theorem conjecture17_upTo_eight :
    (∀ n : ℕ, 5 ≤ n → n ≤ 8 → (n % 4 = 0 ∨ n % 4 = 1) →
      (diam 4 n : ℚ) = ((n : ℚ) ^ 2 - n - 12) / 4) ∧
    (∀ n : ℕ, 5 ≤ n → n ≤ 8 → (n % 4 = 2 ∨ n % 4 = 3) →
      (diam 4 n : ℚ) = ((n : ℚ) ^ 2 - n - 10) / 4) ∧
    (∀ n : ℕ, 3 ≤ n → n ≤ 8 → (n % 4 = 0 ∨ n % 4 = 1) →
      (diam 3 n : ℚ) = ((n : ℚ) ^ 2 - n - 4) / 4) ∧
    (∀ n : ℕ, 3 ≤ n → n ≤ 8 → (n % 4 = 2 ∨ n % 4 = 3) →
      (diam 3 n : ℚ) = ((n : ℚ) ^ 2 - n - 6) / 4) := by
  obtain ⟨h33, h34, h35, h36, h37, h38, _, h45, h46, h47, h48⟩ := diam_small
  refine ⟨fun n h1 h2 h => ?_, fun n h1 h2 h => ?_, fun n h1 h2 h => ?_, fun n h1 h2 h => ?_⟩ <;>
    interval_cases n <;> simp_all <;> norm_num

/-! The upper bound for all types `(1, ..., 1, D)`, `D ≥ 2` (branch B: min-letter insertion in
blocks of four letters) -/

/-- Moves on a word lift to the word with one more letter in front. -/
lemma reachIn_cons {m : ℕ} {x y : List ℕ} (h : ReachIn m x y) (a : ℕ) :
    ReachIn m (a :: x) (a :: y) := by
  simpa using reachIn_append h [a] []

/-- Lemma P with the choice of rule N. The letter `a` at position `r.length` moves to the front
in `ceil(r.length / 2)` moves; the other letters `r ++ p` are rearranged (at most one adjacent
pair of the stretch transposed), and `b` is one of them. If the step is tight and odd (the
position of `a` is odd and at least `|u| - 2`, with `|u| ≥ 4`), the chosen occurrence of `b` is
not the last letter of the rest (step (K)). -/
theorem stepK (r p s : List ℕ) (a b : ℕ) (hp : List.Perm (r ++ p) (b :: s))
    (h2 : 2 ≤ r.length + p.length) :
    ∃ P Q : List ℕ, List.Perm (P ++ Q) s ∧
      ReachIn ((r.length + 1) / 2) (r ++ a :: p) (a :: (P ++ b :: Q)) ∧
      (r.length % 2 = 1 → p.length ≤ 1 → 3 ≤ r.length + p.length → 1 ≤ Q.length) := by
  have hb : b ∈ r ++ p := hp.symm.subset (List.mem_cons_self ..)
  obtain ⟨P0, Q0, hPQ⟩ := List.append_of_mem hb
  have key : ∀ P Q : List ℕ, List.Perm (P ++ b :: Q) (r ++ p) → List.Perm (P ++ Q) s :=
    fun P Q h => (List.perm_cons b).1 (List.perm_middle.symm.trans (h.trans hp))
  have hlen : P0.length + Q0.length + 1 = r.length + p.length := by
    have := congrArg List.length hPQ
    simp at this
    omega
  rcases Nat.mod_two_eq_zero_or_one r.length with he | ho
  · -- even position: no transposition
    refine ⟨P0, Q0, key P0 Q0 (by rw [hPQ]), ?_, fun h _ _ => by omega⟩
    rw [← hPQ]
    exact peelL_step a (Or.inl ⟨he, rfl⟩)
  · by_cases hq : 1 ≤ P0.length ∧ P0.length ≤ r.length
    · -- `b` lies in the stretch at a position `q ≥ 1`: transpose the pair `(q-1, q)`
      obtain ⟨P', x, rfl⟩ := (List.eq_nil_or_concat' P0).resolve_left (by
        rintro rfl
        simp at hq)
      refine ⟨P', x :: Q0, ?_, ?_, fun _ _ _ => by simp⟩
      · apply key
        rw [hPQ]
        simpa using List.Perm.append_left P' (List.Perm.swap x b Q0)
      · refine peelL_step a (Or.inr ⟨ho, P', Q0, x, b, by rw [hPQ]; simp, ?_, rfl⟩)
        simp at hq
        omega
    · by_cases h0 : P0.length = 0 ∧ 3 ≤ r.length
      · -- `b` is the first letter: transpose the pair `(1, 2)`
        obtain ⟨hP0, hr3⟩ := h0
        obtain rfl : P0 = [] := List.length_eq_zero_iff.1 hP0
        match Q0, hlen, hPQ with
        | x :: y :: Q', _, hPQ =>
          refine ⟨[], y :: x :: Q', ?_, ?_, fun _ _ _ => by simp⟩
          · apply key
            rw [hPQ]
            exact List.Perm.cons b (List.Perm.swap x y Q')
          · refine peelL_step a (Or.inr ⟨ho, [b], Q', x, y, by rw [hPQ]; simp, ?_, by simp⟩)
            simp
            omega
        | [], hlen, _ => simp at hlen; omega
        | [x], hlen, _ => simp at hlen; omega
      · -- the step is not tight: transpose the first pair
        obtain ⟨x, y, R, hxy⟩ : ∃ x y R, r ++ p = x :: y :: R := by
          match h : r ++ p with
          | x :: y :: R => exact ⟨x, y, R, rfl⟩
          | [] =>
            have := congrArg List.length h
            simp only [List.length_append, List.length_nil] at this
            omega
          | [x] =>
            have := congrArg List.length h
            simp only [List.length_append, List.length_cons, List.length_nil] at this
            omega
        have hb' : b ∈ y :: x :: R := by
          rw [hxy] at hb
          simp only [List.mem_cons] at hb ⊢
          tauto
        obtain ⟨P, Q, hPQ'⟩ := List.append_of_mem hb'
        refine ⟨P, Q, key P Q ?_, ?_, ?_⟩
        · rw [← hPQ', hxy]
          exact List.Perm.swap x y R
        · rw [← hPQ']
          refine peelL_step a (Or.inr ⟨ho, [], R, x, y, by simpa using hxy, ?_, by simp⟩)
          simp
          omega
        · intro _ _ _
          exfalso
          omega

/-- Lemma P for the last letter of a block (no choice needed). -/
theorem stepLast (r p s : List ℕ) (a : ℕ) (hp : List.Perm (r ++ p) s)
    (h2 : 2 ≤ r.length + p.length) :
    ∃ v, List.Perm v s ∧ ReachIn ((r.length + 1) / 2) (r ++ a :: p) (a :: v) := by
  obtain ⟨b, s', rfl⟩ : ∃ b s', s = b :: s' := by
    cases s with
    | nil =>
      have := hp.length_eq
      simp only [List.length_append, List.length_nil] at this
      omega
    | cons b s' => exact ⟨b, s', rfl⟩
  obtain ⟨P, Q, h1, h3, _⟩ := stepK r p s' a b hp h2
  exact ⟨P ++ b :: Q, List.perm_middle.trans (List.Perm.cons b h1), h3⟩

/-- The first letter of a word, located. -/
lemma split_first {u t : List ℕ} {a : ℕ} (hu : List.Perm u (a :: t)) :
    ∃ r p, u = r ++ a :: p ∧ List.Perm (r ++ p) t := by
  obtain ⟨r, p, rfl⟩ := List.append_of_mem (hu.symm.subset (List.mem_cons_self ..))
  exact ⟨r, p, rfl, (List.perm_cons a).1 (List.perm_middle.symm.trans hu)⟩

/-- One peel: `ceil(|t|/2)` moves bring `a0` to the front. -/
theorem block1 (u t : List ℕ) (a0 : ℕ) (hu : List.Perm u (a0 :: t)) (ht : 2 ≤ t.length) :
    ∃ v, List.Perm v t ∧ ReachLe ((t.length + 1) / 2) u (a0 :: v) := by
  obtain ⟨r0, p0, rfl, h0⟩ := split_first hu
  have l0 := h0.length_eq
  simp only [List.length_append] at l0
  obtain ⟨v, hv, m⟩ := stepLast r0 p0 t a0 h0 (by omega)
  exact ⟨v, hv, _, by omega, m⟩

/-- Two peels: `|t| + 1` moves. -/
theorem block2 (u t : List ℕ) (a0 a1 : ℕ) (hu : List.Perm u (a0 :: a1 :: t))
    (ht : 2 ≤ t.length) :
    ∃ v, List.Perm v t ∧ ReachLe (t.length + 1) u (a0 :: a1 :: v) := by
  obtain ⟨r0, p0, rfl, h0⟩ := split_first hu
  have l0 := h0.length_eq
  simp only [List.length_append, List.length_cons] at l0
  obtain ⟨P1, Q1, h1, m1, _⟩ := stepK r0 p0 _ a0 a1 h0 (by omega)
  have l1 := h1.length_eq
  simp only [List.length_append] at l1
  obtain ⟨v, hv, m2⟩ := stepLast P1 Q1 t a1 h1 (by omega)
  exact ⟨v, hv, _, by omega, reachIn_trans m1 (reachIn_cons m2 a0)⟩

/-- Three peels with rule N: `ceil((3|t| + 3)/2)` moves (Lemma B, `n` even part, for `|t|`
odd). -/
theorem block3 (u t : List ℕ) (a0 a1 a2 : ℕ) (hu : List.Perm u (a0 :: a1 :: a2 :: t))
    (ht : 2 ≤ t.length) :
    ∃ v, List.Perm v t ∧ ReachLe ((3 * t.length + 4) / 2) u (a0 :: a1 :: a2 :: v) := by
  obtain ⟨r0, p0, rfl, h0⟩ := split_first hu
  have l0 := h0.length_eq
  simp only [List.length_append, List.length_cons] at l0
  obtain ⟨P1, Q1, h1, m1, k1⟩ := stepK r0 p0 _ a0 a1 h0 (by omega)
  have l1 := h1.length_eq
  simp only [List.length_append, List.length_cons] at l1
  obtain ⟨P2, Q2, h2, m2, k2⟩ := stepK P1 Q1 _ a1 a2 h1 (by omega)
  have l2 := h2.length_eq
  simp only [List.length_append] at l2
  obtain ⟨v, hv, m3⟩ := stepLast P2 Q2 t a2 h2 (by omega)
  refine ⟨v, hv, _, ?_,
    reachIn_trans m1 (reachIn_trans (reachIn_cons m2 a0) (reachIn_cons (reachIn_cons m3 a1) a0))⟩
  omega

/-- Lemma B: four peels with rule N cost at most `2n - 5` moves, `n = |t| + 4`. -/
theorem block4 (u t : List ℕ) (a0 a1 a2 a3 : ℕ) (hu : List.Perm u (a0 :: a1 :: a2 :: a3 :: t))
    (ht : 2 ≤ t.length) :
    ∃ v, List.Perm v t ∧ ReachLe (2 * t.length + 3) u (a0 :: a1 :: a2 :: a3 :: v) := by
  obtain ⟨r0, p0, rfl, h0⟩ := split_first hu
  have l0 := h0.length_eq
  simp only [List.length_append, List.length_cons] at l0
  obtain ⟨P1, Q1, h1, m1, k1⟩ := stepK r0 p0 _ a0 a1 h0 (by omega)
  have l1 := h1.length_eq
  simp only [List.length_append, List.length_cons] at l1
  obtain ⟨P2, Q2, h2, m2, k2⟩ := stepK P1 Q1 _ a1 a2 h1 (by omega)
  have l2 := h2.length_eq
  simp only [List.length_append, List.length_cons] at l2
  obtain ⟨P3, Q3, h3, m3, k3⟩ := stepK P2 Q2 _ a2 a3 h2 (by omega)
  have l3 := h3.length_eq
  simp only [List.length_append] at l3
  obtain ⟨v, hv, m4⟩ := stepLast P3 Q3 t a3 h3 (by omega)
  refine ⟨v, hv, _, ?_,
    reachIn_trans m1 (reachIn_trans (reachIn_cons m2 a0) (reachIn_trans
      (reachIn_cons (reachIn_cons m3 a1) a0)
      (reachIn_cons (reachIn_cons (reachIn_cons m4 a2) a1) a0)))⟩
  omega

lemma bound_step (k D : ℕ) :
    2 * (k + D) + 3 + (k.choose 2 + k * D + 1) / 2 = ((k + 4).choose 2 + (k + 4) * D + 1) / 2 := by
  have h := choose_two_add k 4
  have h4 : (4 : ℕ).choose 2 = 6 := by decide
  rw [h4] at h
  rw [h, Nat.add_mul]
  omega

/-- The upper bound in relabelled form: for any letters `l` (in this order) and `D ≥ 2` copies
of `z`, every rearrangement of `l ++ z^D` reaches `l ++ z^D` within
`ceil((C(k,2) + k D)/2)` moves, `k = |l|`. Induction in steps of four letters. -/
theorem upper_gen {D : ℕ} (hD : 2 ≤ D) (z : ℕ) : ∀ (l w : List ℕ),
    List.Perm w (l ++ List.replicate D z) →
    ReachLe ((l.length.choose 2 + l.length * D + 1) / 2) w (l ++ List.replicate D z)
  | [], w, hw => by
    have hw' : w = List.replicate D z := List.perm_replicate.1 (by simpa using hw)
    exact ⟨0, Nat.zero_le _, by rw [hw']; rfl⟩
  | [a0], w, hw => by
    obtain ⟨v, hv, hm⟩ := block1 w (List.replicate D z) a0 (by simpa using hw) (by simp; omega)
    rw [List.perm_replicate.1 hv] at hm
    refine reachLe_mono hm ?_
    simp
  | [a0, a1], w, hw => by
    obtain ⟨v, hv, hm⟩ := block2 w (List.replicate D z) a0 a1 (by simpa using hw)
      (by simp; omega)
    rw [List.perm_replicate.1 hv] at hm
    refine reachLe_mono hm ?_
    simp
    omega
  | [a0, a1, a2], w, hw => by
    obtain ⟨v, hv, hm⟩ := block3 w (List.replicate D z) a0 a1 a2 (by simpa using hw)
      (by simp; omega)
    rw [List.perm_replicate.1 hv] at hm
    refine reachLe_mono hm ?_
    simp
    omega
  | a0 :: a1 :: a2 :: a3 :: l, w, hw => by
    obtain ⟨v, hv, hm⟩ := block4 w (l ++ List.replicate D z) a0 a1 a2 a3 (by simpa using hw)
      (by simp; omega)
    have ih := reachLe_append (upper_gen hD z l v hv) [a0, a1, a2, a3] []
    simp only [List.append_nil, List.cons_append, List.nil_append] at ih
    have h5 := reachLe_trans hm ih
    have hb := bound_step l.length D
    simp only [List.length_append, List.length_replicate] at h5
    simp only [List.length_cons, List.cons_append]
    refine reachLe_mono h5 ?_
    rw [show l.length + 1 + 1 + 1 + 1 = l.length + 4 by omega]
    omega

/-- The upper bound for every type `(1, ..., 1, D)`, `D ≥ 2`. -/
theorem upperBound_all {D n : ℕ} (hD : 2 ≤ D) (hn : D ≤ n) : UpperBound D n := by
  intro w hw
  have h := upper_gen hD (n - D) (List.range (n - D)) w hw
  have hM : M D n = (n - D).choose 2 + (n - D) * D := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + D := ⟨n - D, by omega⟩
    unfold M
    rw [show k + D - D = k by omega, choose_two_add]
    omega
  rw [List.length_range] at h
  rw [hM]
  exact h

/-- The diameter for every type `(1, ..., 1, D)`, `2 ≤ D ≤ n`: `ceil(M/2)`. -/
theorem diam_eq {D n : ℕ} (hD : 2 ≤ D) (hn : D ≤ n) : diam D n = (M D n + 1) / 2 :=
  diam_eq_of_upperBound hD hn (upperBound_all hD hn)

/-- `D = 2` (the alternating group with consecutive `3`-cycles, in the word model): the diameter
is `ceil(M/2) = floor(n(n-1)/4)`. -/
theorem diam_two {n : ℕ} (hn : 2 ≤ n) :
    diam 2 n = (M 2 n + 1) / 2 ∧ diam 2 n = n * (n - 1) / 4 := by
  refine ⟨diam_eq (le_refl 2) hn, ?_⟩
  rw [diam_eq (le_refl 2) hn]
  unfold M
  have h1 := two_mul_choose_two n
  have h2 : 1 ≤ n.choose 2 := Nat.choose_pos hn
  rw [Nat.choose_self]
  omega

/-- Conjecture 17 of arXiv 2603.22195v1, as printed (the `D = 3` clause from `n = 3`). -/
theorem conjecture17 : Conjecture17 :=
  conjecture17_of_upperBound (fun n hn => upperBound_all (by norm_num) (by omega))
    (fun n hn => upperBound_all (by norm_num) hn)

end CayleyPy4Conj17
