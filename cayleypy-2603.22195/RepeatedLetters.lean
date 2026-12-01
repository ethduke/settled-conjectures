import Mathlib

/-!
Sorting words with a repeated letter by rotations of three adjacent letters.

Setting. Words are `List ℕ`. A move (`Move`) rotates three consecutive letters to the left
(`abc` to `bca`) or to the right (`abc` to `cab`). For a word `s`, `ecc s` is the largest number
of moves needed to reach a rearrangement of `s` from the sorted word `sortW s` (the eccentricity
of the sorted word in the Schreier graph of the rearrangements of `s` under the consecutive
3-cycles). `Mw s` is the number of position pairs of `s` holding different letters; for the type
with multiplicities `m_x` and length `n` this is `M = C(n,2) - Σ_x C(m_x,2)`, the largest
inversion count of the type.

Main theorem (`ecc_eq`). If some letter of `s` is repeated, then `ecc s = ceil(M/2)`.

* Lower bound (`ecc_ge`): a move changes the inversion count by at most `2`, and the reversed
  sorted word has `M` inversions.
* Upper bound (`upperBoundAll`): every word `w` with a repeated letter reaches `sortW w` in at most
  `ceil(M(w)/2)` moves. The proof follows an explicit peeling rule. While the largest letter is
  single, it is moved to the right end; then the leftmost smallest letter is moved to the front,
  repeatedly. A letter moves two places per move; when it must move an odd distance, one move
  moves it one place and transposes an adjacent pair of the other letters, and the pair can be
  chosen. In a step whose cost exceeds the drop of `ceil(M/2)` by one (a harmful step), the
  transposed pair is chosen so that the rest is in a slack class (`Slack`: `S1`, `SR`, and the
  front case), where the bound `ceil(M/2) - 1` holds. `main_ind` proves both bounds together by strong
  induction on the length (`stepP`, `stepQ`). The combinatorial core is the plus class `c` of a
  word (the smallest letter with an odd number of larger letters, `PlusClass`), the patterns
  `PatI`, `PatJ` (as sublists), and the facts `patK_swap01`, `patK_delete`, `patK_create`,
  `krule`, `harm_front`.

Special cases proved earlier elsewhere: the types where only the largest letter repeats and all
other letters are single (Conjecture 17 of arXiv 2603.22195; with the largest letter twice this is
the Cayley graph of the alternating group with consecutive 3-cycles), and binary words (the k = 3
case of Conjecture 16 of the same paper). For permutations with adjacent transpositions also allowed (short block-moves), the
diameter `ceil(C(n,2)/2)` is due to Heath and Vergara.
-/

namespace CayleyPy4Multiset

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

lemma sortW_perm (w : List ℕ) : List.Perm (sortW w) w :=
  List.mergeSort_perm w _

lemma sortW_sorted (w : List ℕ) : (sortW w).Pairwise (· ≤ ·) :=
  List.pairwise_mergeSort' (· ≤ ·) w

/-- Every word with a repeated letter reaches its sorted rearrangement. -/
theorem reach_sortW {w : List ℕ} (hw : ¬ w.Nodup) : ∃ m, ReachIn m w (sortW w) :=
  reach_sorted _ w _ rfl (sortW_perm w).symm (sortW_sorted w) hw

/-! The general theorem: definitions -/

/-- `gt u x`: the number of letters of `u` larger than `x`. -/
def gt (u : List ℕ) (x : ℕ) : ℕ :=
  u.countP (fun y => decide (x < y))

/-- `SortsIn m u`: the word `u` reaches a sorted word in at most `m` moves. -/
def SortsIn (m : ℕ) (u : List ℕ) : Prop :=
  ∃ v, ReachLe m u v ∧ v.Pairwise (· ≤ ·)

/-- Pattern I for the class `c`: a copy of `c` with a larger letter after it. -/
def PatI (u : List ℕ) (c : ℕ) : Prop :=
  ∃ h, c < h ∧ List.Sublist [c, h] u

/-- Pattern J for the class `c`: a letter `s < c` with a letter larger than `c` after it and
a copy of `c` after it. -/
def PatJ (u : List ℕ) (c : ℕ) : Prop :=
  ∃ s h, s < c ∧ c < h ∧ List.Sublist [s, h] u ∧ List.Sublist [s, c] u

/-- Pattern K: pattern I or pattern J. -/
def PatK (u : List ℕ) (c : ℕ) : Prop :=
  PatI u c ∨ PatJ u c

/-- `c` is the plus class of `u`: the smallest letter of `u` with an odd number of larger
letters. -/
def PlusClass (u : List ℕ) (c : ℕ) : Prop :=
  c ∈ u ∧ gt u c % 2 = 1 ∧ ∀ b ∈ u, b < c → gt u b % 2 = 0

/-- Slack case S1: `M` odd, the plus class `c`, a repeated letter `z > c`, and pattern K. -/
def S1 (u : List ℕ) : Prop :=
  Mw u % 2 = 1 ∧ ∃ c z, PlusClass u c ∧ c < z ∧ 2 ≤ u.count z ∧ PatK u c

/-- Slack cases S2 and S3: a single largest letter `z` with at least two letters before it
(odd length), or at least one letter before it (even length and `M` odd). -/
def SR (u : List ℕ) : Prop :=
  ∃ r p z, u = r ++ z :: p ∧ (∀ y ∈ r ++ p, y < z) ∧ ¬ (r ++ p).Nodup ∧
    ((u.length % 2 = 1 ∧ 2 ≤ r.length) ∨ (u.length % 2 = 0 ∧ Mw u % 2 = 1 ∧ 1 ≤ r.length))

/-- The words with slack: S1, S2, S3, and S4 (a single largest letter in front of a word of
even length with slack). -/
inductive Slack : List ℕ → Prop
  | s1 {u : List ℕ} : S1 u → Slack u
  | sr {u : List ℕ} : SR u → Slack u
  | s4 {z : ℕ} {v : List ℕ} : (∀ y ∈ v, y < z) → v.length % 2 = 0 → Slack v → Slack (z :: v)

/-- The induction hypothesis below length `n`: the bound `ceil(M/2)` for every word with a
repeated letter, and `ceil(M/2) - 1` for every such word with slack. -/
def IndHyp (n : ℕ) : Prop :=
  ∀ u : List ℕ, u.length < n → ¬ u.Nodup →
    SortsIn ((Mw u + 1) / 2) u ∧ (Slack u → SortsIn ((Mw u + 1) / 2 - 1) u)


lemma PeelRestL.perm {r p rest : List ℕ} (h : PeelRestL r p rest) :
    List.Perm rest (r ++ p) := by
  rcases h with ⟨_, rfl⟩ | ⟨_, X, Y, c, e, hrp, _, rfl⟩
  · exact List.Perm.refl _
  · rw [hrp]
    exact List.Perm.append_left X (List.Perm.swap c e Y)

lemma sortsIn_mono {m m' : ℕ} {u : List ℕ} (h : SortsIn m u) (hm : m ≤ m') : SortsIn m' u := by
  obtain ⟨v, hr, hv⟩ := h
  exact ⟨v, reachLe_mono hr hm, hv⟩

lemma hA_reachLe_perm {m : ℕ} {x y : List ℕ} (h : ReachLe m x y) : List.Perm x y := by
  obtain ⟨k, _, h⟩ := h
  exact reachIn_perm h

lemma sortsIn_peelL {r p rest : List ℕ} {a m : ℕ} (h : PeelRestL r p rest)
    (ha : ∀ y ∈ r ++ p, a ≤ y) (hs : SortsIn m rest) :
    SortsIn ((r.length + 1) / 2 + m) (r ++ a :: p) := by
  obtain ⟨v, hr, hv⟩ := hs
  refine ⟨a :: v, peelL_bound h hr, ?_⟩
  rw [List.pairwise_cons]
  refine ⟨fun y hy => ha y ?_, hv⟩
  exact h.perm.subset ((hA_reachLe_perm hr).symm.subset hy)

lemma sortsIn_peelR {p r rest : List ℕ} {z m : ℕ} (h : PeelRest p r rest)
    (hz : ∀ y ∈ p ++ r, y ≤ z) (hs : SortsIn m rest) :
    SortsIn ((r.length + 1) / 2 + m) (p ++ z :: r) := by
  obtain ⟨v, hr, hv⟩ := hs
  refine ⟨v ++ [z], peel_bound h hr, ?_⟩
  rw [List.pairwise_append]
  refine ⟨hv, List.pairwise_singleton _ _, ?_⟩
  intro y hy y' hy'
  rw [List.mem_singleton] at hy'
  subst hy'
  exact hz y (h.perm.subset ((hA_reachLe_perm hr).symm.subset hy))

lemma sortsIn_const {u : List ℕ} {a : ℕ} (h : ∀ y ∈ u, y = a) : SortsIn 0 u := by
  have hw : u = List.replicate u.length a := List.eq_replicate_iff.2 ⟨rfl, h⟩
  refine ⟨u, ⟨0, le_rfl, rfl⟩, ?_⟩
  rw [hw]
  simp [List.pairwise_replicate]

/-- `M` drops by the number of letters different from `a` when the leftmost copy of `a` is
peeled to the front. -/
lemma Mw_peelL {r p rest : List ℕ} {a : ℕ} (h : PeelRestL r p rest) (har : a ∉ r) :
    Mw (r ++ a :: p) = Mw rest + r.length + p.countP (fun y => decide (y ≠ a)) := by
  rw [Mw_remove, Mw_perm h.perm, List.countP_append,
    (List.countP_eq_length (l := r)).2 (by
      intro b hb
      simp only [ne_eq, decide_eq_true_eq]
      rintro rfl
      exact har hb)]
  omega

/-- `M` drops by the length of the rest when a single letter `z` is peeled to the end. -/
lemma Mw_peelR {p r rest : List ℕ} {z : ℕ} (h : PeelRest p r rest) (hz : z ∉ p ++ r) :
    Mw (p ++ z :: r) = Mw rest + p.length + r.length := by
  rw [Mw_remove, Mw_perm h.perm, (List.countP_eq_length (l := p ++ r)).2 (by
      intro b hb
      simp only [ne_eq, decide_eq_true_eq]
      rintro rfl
      exact hz hb)]
  simp
  omega

lemma Mw_cons_max {z : ℕ} {v : List ℕ} (hz : ∀ y ∈ v, y < z) :
    Mw (z :: v) = Mw v + v.length := by
  rw [Mw, (List.countP_eq_length (l := v)).2 (by
      intro b hb
      simp only [ne_eq, decide_eq_true_eq]
      have := hz b hb
      omega)]
  omega

lemma gt_perm {u u' : List ℕ} (h : List.Perm u u') (x : ℕ) : gt u x = gt u' x := by
  unfold gt
  exact h.countP_eq _

/-- Removing a letter `a ≤ x` does not change the number of letters larger than `x`. -/
lemma gt_remove (r p : List ℕ) {a x : ℕ} (hax : a ≤ x) : gt (r ++ a :: p) x = gt (r ++ p) x := by
  have : ¬ x < a := by omega
  simp [gt, List.countP_append, this]

/-- For a smallest letter `a`, the letters different from `a` are the letters larger than `a`. -/
lemma gt_min {u : List ℕ} {a : ℕ} (ha : ∀ y ∈ u, a ≤ y) :
    gt u a = u.countP (fun y => decide (y ≠ a)) := by
  unfold gt
  apply List.countP_congr
  intro y hy
  have := ha y hy
  simp only [ne_eq, decide_eq_true_eq]
  omega

/-- No letter is larger than a largest letter. -/
lemma gt_max {u : List ℕ} {z : ℕ} (hz : ∀ y ∈ u, y ≤ z) : gt u z = 0 := by
  unfold gt
  rw [List.countP_eq_zero]
  intro y hy
  have := hz y hy
  simp only [decide_eq_true_eq]
  omega

lemma exists_max {u : List ℕ} (hu : u ≠ []) : ∃ z ∈ u, ∀ y ∈ u, y ≤ z := by
  obtain ⟨z, hz, h⟩ := Finset.exists_max_image u.toFinset id
    ⟨u.head hu, List.mem_toFinset.2 (List.head_mem hu)⟩
  exact ⟨z, List.mem_toFinset.1 hz, fun y hy => h y (List.mem_toFinset.2 hy)⟩

lemma exists_min {u : List ℕ} (hu : u ≠ []) : ∃ a ∈ u, ∀ y ∈ u, a ≤ y := by
  obtain ⟨z, hz, h⟩ := Finset.exists_min_image u.toFinset id
    ⟨u.head hu, List.mem_toFinset.2 (List.head_mem hu)⟩
  exact ⟨z, List.mem_toFinset.1 hz, fun y hy => h y (List.mem_toFinset.2 hy)⟩

lemma split_first {u : List ℕ} {a : ℕ} (h : a ∈ u) : ∃ r p, u = r ++ a :: p ∧ a ∉ r := by
  induction u with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x = a
    · subst hx
      exact ⟨[], xs, rfl, by simp⟩
    · have hxs : a ∈ xs := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hx
        · exact h
      obtain ⟨r, p, rfl, har⟩ := ih hxs
      refine ⟨x :: r, p, rfl, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => hx h.symm, har⟩

lemma split_single {u : List ℕ} {z : ℕ} (h : u.count z = 1) :
    ∃ r p, u = r ++ z :: p ∧ z ∉ r ++ p := by
  have hm : z ∈ u := List.count_pos_iff.1 (by omega)
  obtain ⟨r, p, rfl⟩ := List.append_of_mem hm
  refine ⟨r, p, rfl, ?_⟩
  simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at h
  intro hz
  rcases List.mem_append.1 hz with hz | hz
  · have := List.count_pos_iff.2 hz
    omega
  · have := List.count_pos_iff.2 hz
    omega

/-- If `M(u)` is even, ... contrapositive form: if every letter has an even number of larger
letters, then `M(u)` is even. -/
lemma Mw_even_of_gt_even : ∀ (n : ℕ) (u : List ℕ), u.length = n →
    (∀ x ∈ u, gt u x % 2 = 0) → Mw u % 2 = 0 := by
  intro n
  induction n with
  | zero =>
    intro u hu _
    rw [List.length_eq_zero_iff] at hu
    subst hu
    rfl
  | succ n ih =>
    intro u hu hg
    have hne : u ≠ [] := by
      rintro rfl
      simp at hu
    obtain ⟨a, ha, hmin⟩ := exists_min hne
    obtain ⟨r, p, rfl, har⟩ := split_first ha
    have hlen : (r ++ p).length = n := by
      simp at hu ⊢
      omega
    have h1 : Mw (r ++ p) % 2 = 0 := by
      apply ih _ hlen
      intro x hx
      have hx' : x ∈ r ++ a :: p := by
        rcases List.mem_append.1 hx with h | h
        · exact List.mem_append.2 (Or.inl h)
        · exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ h))
      rw [← gt_remove r p (hmin x hx')]
      exact hg x hx'
    have h2 := hg a ha
    have h3 : r.countP (fun y => decide (y ≠ a)) = r.length :=
      (List.countP_eq_length).2 (by
        intro b hb
        simp only [ne_eq, decide_eq_true_eq]
        rintro rfl
        exact har hb)
    have h4 : (r ++ a :: p).countP (fun y => decide (y ≠ a)) =
        r.length + p.countP (fun y => decide (y ≠ a)) := by
      rw [List.countP_append, List.countP_cons, h3]
      simp
    rw [gt_min hmin, h4] at h2
    rw [Mw_remove, List.countP_append, h3]
    omega

/-- Parity: if `M(u)` is odd, the plus class exists. -/
lemma exists_plusClass {u : List ℕ} (hM : Mw u % 2 = 1) : ∃ c, PlusClass u c := by
  by_contra hno
  push Not at hno
  have hall : ∀ x ∈ u, gt u x % 2 = 0 := by
    intro x hx
    by_contra hodd
    have ex : ∃ x, x ∈ u ∧ gt u x % 2 = 1 := ⟨x, hx, by omega⟩
    refine hno (Nat.find ex) ⟨(Nat.find_spec ex).1, (Nat.find_spec ex).2, fun b hb hbc => ?_⟩
    by_contra hb2
    exact Nat.find_min ex hbc ⟨hb, by omega⟩
  have := Mw_even_of_gt_even _ u rfl hall
  omega

lemma PlusClass.perm {u u' : List ℕ} {c : ℕ} (h : PlusClass u c) (hp : List.Perm u u') :
    PlusClass u' c := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hp.subset h1, by rw [← gt_perm hp]; exact h2, fun b hb hbc => ?_⟩
  rw [← gt_perm hp]
  exact h3 b (hp.symm.subset hb) hbc

/-- After the removal of a smallest letter `b < c`, the plus class is still `c`. -/
lemma PlusClass.remove {r p : List ℕ} {b c : ℕ} (h : PlusClass (r ++ b :: p) c) (hbc : b < c)
    (hb : ∀ y ∈ r ++ p, b ≤ y) : PlusClass (r ++ p) c := by
  obtain ⟨h1, h2, h3⟩ := h
  have hup : ∀ y, y ∈ r ++ p → y ∈ r ++ b :: p := by
    intro y hy
    rcases List.mem_append.1 hy with h | h
    · exact List.mem_append.2 (Or.inl h)
    · exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ h))
  have hdown : ∀ y, y ∈ r ++ b :: p → y ≠ b → y ∈ r ++ p := by
    intro y hy hyb
    rcases List.mem_append.1 hy with h | h
    · exact List.mem_append.2 (Or.inl h)
    · rcases List.mem_cons.1 h with h | h
      · exact absurd h hyb
      · exact List.mem_append.2 (Or.inr h)
  refine ⟨hdown c h1 (by omega), by rw [← gt_remove r p (le_of_lt hbc)]; exact h2,
    fun y hy hyc => ?_⟩
  rw [← gt_remove r p (hb y hy)]
  exact h3 y (hup y hy) hyc

lemma hA_crossLt_single : ∀ (L : List ℕ) (a : ℕ),
    crossLt L [a] = L.countP (fun y => decide (a < y))
  | [], a => by simp [crossLt]
  | x :: L, a => by
    have ih := hA_crossLt_single L a
    unfold crossLt at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases h : a < x <;> simp [h] <;> omega

/-- The reversed sorted word has `M` inversions. -/
lemma inv_reverse_sorted : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → inv l.reverse = Mw l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    rw [List.pairwise_cons] at h
    rw [List.reverse_cons, inv_append, ih h.2, hA_crossLt_single, Mw]
    have e1 : (l.reverse).countP (fun y => decide (a < y)) = l.countP (fun y => decide (a < y)) :=
      (List.reverse_perm l).countP_eq _
    have e2 : l.countP (fun y => decide (a < y)) = l.countP (fun y => decide (y ≠ a)) := by
      apply List.countP_congr
      intro y hy
      have := h.1 y hy
      simp only [ne_eq, decide_eq_true_eq]
      omega
    rw [e1, e2]
    simp [inv]
    omega



lemma hB_pair_swap {a b x y : ℕ} {Y : List ℕ} (h : List.Sublist [a, b] (x :: y :: Y)) :
    List.Sublist [a, b] (y :: x :: Y) ∨ (a = x ∧ b = y) := by
  rw [List.sublist_cons_iff] at h
  rcases h with h | ⟨r, hr, h⟩
  · rw [List.sublist_cons_iff] at h
    rcases h with h | ⟨r, hr, h⟩
    · exact Or.inl ((h.cons x).cons y)
    · injection hr with h1 h2
      subst h1 h2
      exact Or.inl (List.Sublist.cons_cons a (h.cons x))
  · injection hr with h1 h2
    subst h1 h2
    rw [List.sublist_cons_iff] at h
    rcases h with h | ⟨r', hr', h'⟩
    · exact Or.inl ((List.Sublist.cons_cons a h).cons y)
    · injection hr' with h3 h4
      exact Or.inr ⟨rfl, h3⟩

lemma hB_pair_of_mem {a b : ℕ} (X Y : List ℕ) (hb : b ∈ Y) :
    List.Sublist [a, b] (X ++ a :: Y) :=
  (List.Sublist.cons_cons a (List.singleton_sublist.2 hb)).trans (List.sublist_append_right X _)

lemma hB_pair_mid {a h : ℕ} {r p : List ℕ} (hs : List.Sublist [a, h] (r ++ a :: p))
    (har : a ∉ r) : h ∈ p := by
  obtain ⟨l1, l2, hl, h1, h2⟩ := List.sublist_append_iff.1 hs
  rcases l1 with _ | ⟨b, l1⟩
  · simp only [List.nil_append] at hl
    subst hl
    rw [List.sublist_cons_iff] at h2
    rcases h2 with h2 | ⟨r', hr', h2⟩
    · exact h2.subset (by simp)
    · injection hr' with _ h3
      subst h3
      exact List.singleton_sublist.1 h2
  · injection hl with hb _
    subst hb
    exact absurd (h1.subset (by simp)) har

lemma hB_sub_del {l r p : List ℕ} {b : ℕ} (hs : List.Sublist l (r ++ b :: p)) (hb : b ∉ l) :
    List.Sublist l (r ++ p) := by
  obtain ⟨l1, l2, rfl, h1, h2⟩ := List.sublist_append_iff.1 hs
  rw [List.sublist_cons_iff] at h2
  rcases h2 with h2 | ⟨r', rfl, _⟩
  · exact h1.append h2
  · exact absurd (by simp) hb

lemma hB_two_count {p : List ℕ} {b h c : ℕ} (hh : h ∈ p) (hc : c ∈ p) (hhc : h ≠ c)
    (hhb : h ≠ b) (hcb : c ≠ b) : 2 ≤ p.countP (fun y => decide (y ≠ b)) := by
  rw [List.countP_eq_length_filter]
  have hh' : h ∈ p.filter (fun y => decide (y ≠ b)) := List.mem_filter.2 ⟨hh, by simpa using hhb⟩
  have hc' : c ∈ p.filter (fun y => decide (y ≠ b)) := List.mem_filter.2 ⟨hc, by simpa using hcb⟩
  generalize p.filter (fun y => decide (y ≠ b)) = f at hh' hc'
  rcases f with _ | ⟨a, _ | ⟨a', f⟩⟩
  · simp at hh'
  · simp at hh' hc'
    exact absurd (hh'.trans hc'.symm) hhc
  · simp

lemma hB_mem_of_count2 {x y z : ℕ} {Y : List ℕ} (h : 2 ≤ (x :: y :: Y).count z) (hx : z ≠ x) :
    z ∈ Y := by
  by_contra hY
  rw [List.count_cons, List.count_cons, List.count_eq_zero_of_not_mem hY] at h
  have hxz : (x == z) = false := by simpa using Ne.symm hx
  simp only [hxz] at h
  split_ifs at h <;> omega

lemma hB_first_le (c : ℕ) : ∀ (l : List ℕ) (x0 : ℕ), c < x0 → (∃ y ∈ l, y ≤ c) →
    ∃ X x y Y, x0 :: l = X ++ x :: y :: Y ∧ (∀ w ∈ X, c < w) ∧ c < x ∧ y ≤ c := by
  intro l
  induction l with
  | nil => intro x0 _ h; simp at h
  | cons a l ih =>
    intro x0 hx0 h
    by_cases ha : a ≤ c
    · exact ⟨[], x0, a, l, rfl, by simp, hx0, ha⟩
    · replace ha : c < a := not_le.1 ha
      have h' : ∃ y ∈ l, y ≤ c := by
        obtain ⟨y, hy, hyc⟩ := h
        rcases List.mem_cons.1 hy with rfl | hy
        · omega
        · exact ⟨y, hy, hyc⟩
      obtain ⟨X, x, y, Y, hl, hX, hx, hy⟩ := ih a ha h'
      refine ⟨x0 :: X, x, y, Y, by rw [hl]; rfl, ?_, hx, hy⟩
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hx0
      · exact hX w hw

lemma hB_perm_swap (X : List ℕ) (x y : ℕ) (Y : List ℕ) :
    List.Perm (X ++ x :: y :: Y) (X ++ y :: x :: Y) :=
  List.Perm.append_left X (List.Perm.swap y x Y)

/-- Swapping the first two letters keeps pattern K, if some letter `z > c` occurs twice. -/
lemma patK_swap01 {x y c z : ℕ} {Y : List ℕ} (hcz : c < z) (hz : 2 ≤ (x :: y :: Y).count z)
    (hK : PatK (x :: y :: Y) c) : PatK (y :: x :: Y) c := by
  rcases hK with ⟨h, hch, hs⟩ | ⟨s, h, hsc, hch, hsh, hsc'⟩
  · rcases hB_pair_swap hs with hs' | ⟨hx, hy⟩
    · exact Or.inl ⟨h, hch, hs'⟩
    · subst hx hy
      have hzY : z ∈ Y := hB_mem_of_count2 hz (by omega)
      exact Or.inl ⟨z, hcz, (hB_pair_of_mem [] Y hzY).cons h⟩
  · rcases hB_pair_swap hsh with hsh' | ⟨hx, hy⟩
    · rcases hB_pair_swap hsc' with hsc'' | ⟨hx, hy⟩
      · exact Or.inr ⟨s, h, hsc, hch, hsh', hsc''⟩
      · subst hx hy
        have hzY : z ∈ Y := hB_mem_of_count2 hz (by omega)
        exact Or.inl ⟨z, hcz, hB_pair_of_mem [] (s :: Y) (List.mem_cons_of_mem s hzY)⟩
    · subst hx hy
      have hzY : z ∈ Y := hB_mem_of_count2 hz (by omega)
      have hcY : c ∈ Y := by
        have hc1 := hsc'.subset (by simp : c ∈ [s, c])
        simp only [List.mem_cons] at hc1
        rcases hc1 with hc1 | hc1 | hc1
        · omega
        · omega
        · exact hc1
      exact Or.inr ⟨s, z, hsc, hcz, (hB_pair_of_mem [] Y hzY).cons h,
        (hB_pair_of_mem [] Y hcY).cons h⟩

/-- Deleting the leftmost copy of a letter `b < c` keeps pattern K, if at most one letter
different from `b` follows it. -/
lemma patK_delete {r p : List ℕ} {b c : ℕ} (hbc : b < c) (hbr : b ∉ r)
    (hs : p.countP (fun y => decide (y ≠ b)) ≤ 1) (hK : PatK (r ++ b :: p) c) :
    PatK (r ++ p) c := by
  rcases hK with ⟨h, hch, hs'⟩ | ⟨s, h, hsc, hch, hsh, hsc'⟩
  · exact Or.inl ⟨h, hch, hB_sub_del hs' (by simp; omega)⟩
  · by_cases hsb : s = b
    · subst hsb
      have hh := hB_pair_mid hsh hbr
      have hc := hB_pair_mid hsc' hbr
      have := hB_two_count (b := s) hh hc (by omega) (by omega) (by omega)
      omega
    · exact Or.inr ⟨s, h, hsc, hch, hB_sub_del hsh (by simp; omega),
        hB_sub_del hsc' (by simp; omega)⟩

/-- If `c` is the smallest letter and pattern K holds, a letter larger than `c` follows the
leftmost `c`. -/
lemma patK_min {r p : List ℕ} {c : ℕ} (hcr : c ∉ r) (hmin : ∀ y ∈ r ++ p, c ≤ y)
    (hK : PatK (r ++ c :: p) c) : 1 ≤ p.countP (fun y => decide (y ≠ c)) := by
  rcases hK with ⟨h, hch, hs⟩ | ⟨s, h, hsc, hch, hsh, hsc'⟩
  · have hh := hB_pair_mid hs hcr
    exact List.countP_pos_iff.2 ⟨h, hh, by simp; omega⟩
  · exfalso
    have hs : s ∈ r ++ c :: p := hsh.subset (by simp)
    simp only [List.mem_append, List.mem_cons] at hs
    rcases hs with hs | hs | hs
    · have := hmin s (by simp [hs]); omega
    · omega
    · have := hmin s (by simp [hs]); omega

/-- Without pattern K, one adjacent swap creates it. -/
lemma patK_create {v : List ℕ} {c z : ℕ} (hc : c ∈ v) (hz : z ∈ v) (hcz : c < z)
    (hK : ¬ PatK v c) : ∃ X x y Y, v = X ++ x :: y :: Y ∧ PatK (X ++ y :: x :: Y) c := by
  obtain ⟨v0, v', rfl⟩ : ∃ v0 v', v = v0 :: v' := by
    cases v with
    | nil => simp at hc
    | cons a l => exact ⟨a, l, rfl⟩
  have hz' : z ∈ v0 :: v' := hz
  have hv0 : c < v0 := by
    rcases Nat.lt_or_ge c v0 with hlt0 | hle
    · exact hlt0
    exfalso
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hc' : c ∈ v' := by
        rcases List.mem_cons.1 hc with h | h
        · omega
        · exact h
      have hz'' : z ∈ v' := by
        rcases List.mem_cons.1 hz with h | h
        · omega
        · exact h
      exact hK (Or.inr ⟨v0, z, hlt, hcz, hB_pair_of_mem [] v' hz'', hB_pair_of_mem [] v' hc'⟩)
    · subst heq
      have hz'' : z ∈ v' := by
        rcases List.mem_cons.1 hz with h | h
        · omega
        · exact h
      exact hK (Or.inl ⟨z, hcz, hB_pair_of_mem [] v' hz''⟩)
  have hcv' : ∃ y ∈ v', y ≤ c := by
    rcases List.mem_cons.1 hc with h | h
    · omega
    · exact ⟨c, h, le_refl c⟩
  obtain ⟨X, x, y, Y, hv, hX, hx, hy⟩ := hB_first_le c v' v0 hv0 hcv'
  refine ⟨X, x, y, Y, hv, ?_⟩
  rcases lt_or_eq_of_le hy with hlt | heq
  · have hcY : c ∈ Y := by
      have h1 : c ∈ X ++ x :: y :: Y := hv ▸ hc
      simp only [List.mem_append, List.mem_cons] at h1
      rcases h1 with h1 | h1 | h1 | h1
      · have := hX c h1; omega
      · omega
      · omega
      · exact h1
    exact Or.inr ⟨y, x, hlt, hx, hB_pair_of_mem X (x :: Y) (by simp),
      hB_pair_of_mem X (x :: Y) (List.mem_cons_of_mem x hcY)⟩
  · subst heq
    exact Or.inl ⟨x, hx, hB_pair_of_mem X (x :: Y) (by simp)⟩

/-- Rule K: a word with `M` odd and a repeated largest letter becomes an S1 word by one
adjacent swap. -/
lemma krule {v : List ℕ} {z : ℕ} (hM : Mw v % 2 = 1) (hz : 2 ≤ v.count z)
    (hmax : ∀ y ∈ v, y ≤ z) : ∃ X x y Y, v = X ++ x :: y :: Y ∧ S1 (X ++ y :: x :: Y) := by
  obtain ⟨c, hcP⟩ := exists_plusClass hM
  have hzv : z ∈ v := List.count_pos_iff.1 (by omega)
  have hcz : c < z := by
    rcases lt_or_eq_of_le (hmax c hcP.1) with h | h
    · exact h
    · exfalso
      have h0 := gt_max hmax
      have h1 := hcP.2.1
      rw [h] at h1
      omega
  have hsw : ∃ X x y Y, v = X ++ x :: y :: Y ∧ PatK (X ++ y :: x :: Y) c := by
    by_cases hK : PatK v c
    · obtain ⟨x, y, Y, rfl⟩ : ∃ x y Y, v = x :: y :: Y := by
        have hlen := (List.count_le_length (a := z) (l := v))
        rcases v with _ | ⟨x, _ | ⟨y, Y⟩⟩
        · simp at hz
        · simp at hlen; omega
        · exact ⟨x, y, Y, rfl⟩
      exact ⟨[], x, y, Y, rfl, patK_swap01 hcz hz hK⟩
    · exact patK_create hcP.1 hzv hcz hK
  obtain ⟨X, x, y, Y, rfl, hK'⟩ := hsw
  have hp := hB_perm_swap X x y Y
  refine ⟨X, x, y, Y, rfl, ?_, c, z, hcP.perm hp, hcz, ?_, hK'⟩
  · rw [← Mw_perm hp]; exact hM
  · rw [← hp.count_eq]; exact hz

/-- The harmful R-peel (a single largest letter in front of an odd-length rest `v` with `M(v)`
odd): one adjacent swap of `v` gives a word with slack. -/
lemma harm_front {v : List ℕ} (hv : ¬ v.Nodup) (hodd : v.length % 2 = 1)
    (hM : Mw v % 2 = 1) : ∃ X x y Y, v = X ++ x :: y :: Y ∧ Slack (X ++ y :: x :: Y) := by
  have hne : v ≠ [] := by rintro rfl; simp at hodd
  obtain ⟨t, htv, htmax⟩ := exists_max hne
  by_cases ht2 : 2 ≤ v.count t
  · obtain ⟨X, x, y, Y, hv, hS⟩ := krule hM ht2 htmax
    exact ⟨X, x, y, Y, hv, Slack.s1 hS⟩
  have ht1 : v.count t = 1 := by have := List.count_pos_iff.2 htv; omega
  obtain ⟨r1, p1, rfl, ht⟩ := split_single ht1
  have hlt : ∀ y ∈ r1 ++ p1, y < t := fun y hy =>
    lt_of_le_of_ne (htmax y (by simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto))
      (by rintro rfl; exact ht hy)
  have hnd : ¬ (r1 ++ p1).Nodup := fun h =>
    hv ((List.perm_middle.nodup_iff).2 (List.nodup_cons.2 ⟨ht, h⟩))
  rcases r1 with _ | ⟨x1, _ | ⟨x2, r1'⟩⟩
  · -- the largest letter is in front: work in the rest `p1` (even length, `M` odd)
    have hlt' : ∀ y ∈ p1, y < t := by simpa using hlt
    have hnd' : ¬ p1.Nodup := by simpa using hnd
    have hev : p1.length % 2 = 0 := by simp at hodd; omega
    have hM' : Mw p1 % 2 = 1 := by
      have h1 := Mw_cons_max hlt'
      have h2 : Mw (t :: p1) % 2 = 1 := hM
      omega
    suffices hsuf : ∃ X x y Y, p1 = X ++ x :: y :: Y ∧ Slack (X ++ y :: x :: Y) by
      obtain ⟨X, x, y, Y, hp, hS⟩ := hsuf
      refine ⟨t :: X, x, y, Y, by rw [hp]; rfl, ?_⟩
      have hperm : List.Perm (X ++ y :: x :: Y) p1 := by
        rw [hp]; exact (hB_perm_swap X x y Y).symm
      show Slack (t :: (X ++ y :: x :: Y))
      exact Slack.s4 (fun w hw => hlt' w (hperm.subset hw)) (by rw [hperm.length_eq]; exact hev) hS
    have hne' : p1 ≠ [] := by rintro rfl; simp at hnd'
    obtain ⟨t3, ht3v, ht3max⟩ := exists_max hne'
    by_cases ht32 : 2 ≤ p1.count t3
    · obtain ⟨X, x, y, Y, hv, hS⟩ := krule hM' ht32 ht3max
      exact ⟨X, x, y, Y, hv, Slack.s1 hS⟩
    have ht31 : p1.count t3 = 1 := by have := List.count_pos_iff.2 ht3v; omega
    obtain ⟨r2, p2, rfl, ht3⟩ := split_single ht31
    have hlt3 : ∀ y ∈ r2 ++ p2, y < t3 := fun y hy =>
      lt_of_le_of_ne (ht3max y (by simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto))
        (by rintro rfl; exact ht3 hy)
    have hnd3 : ¬ (r2 ++ p2).Nodup := fun h =>
      hnd' ((List.perm_middle.nodup_iff).2 (List.nodup_cons.2 ⟨ht3, h⟩))
    rcases r2 with _ | ⟨x1, _ | ⟨x2, r2'⟩⟩
    · rcases p2 with _ | ⟨y, p2'⟩
      · simp at hnd3
      · refine ⟨[], t3, y, p2', rfl, Slack.sr ⟨[y], p2', t3, rfl, ?_, ?_, Or.inr ⟨?_, ?_, by simp⟩⟩⟩
        · simpa using hlt3
        · simpa using hnd3
        · simp at hev ⊢; omega
        · show Mw ([] ++ y :: t3 :: p2') % 2 = 1
          rw [← Mw_perm (hB_perm_swap [] t3 y p2')]; exact hM'
    · rcases p2 with _ | ⟨y, p2'⟩
      · simp at hnd3
      · refine ⟨[x1], t3, y, p2', rfl,
          Slack.sr ⟨[x1, y], p2', t3, rfl, ?_, ?_, Or.inr ⟨?_, ?_, by simp⟩⟩⟩
        · simpa using hlt3
        · simpa using hnd3
        · simp at hev ⊢; omega
        · show Mw ([x1] ++ y :: t3 :: p2') % 2 = 1
          rw [← Mw_perm (hB_perm_swap [x1] t3 y p2')]; exact hM'
    · refine ⟨[], x1, x2, r2' ++ t3 :: p2, rfl,
        Slack.sr ⟨x2 :: x1 :: r2', p2, t3, rfl, ?_, ?_, Or.inr ⟨?_, ?_, by simp⟩⟩⟩
      · intro w hw
        apply hlt3
        simp only [List.mem_append, List.mem_cons] at hw ⊢
        tauto
      · intro h
        exact hnd3 ((List.Perm.swap x1 x2 (r2' ++ p2)).nodup_iff.1 h)
      · simp at hev ⊢; omega
      · show Mw ([] ++ x2 :: x1 :: (r2' ++ t3 :: p2)) % 2 = 1
        rw [← Mw_perm (hB_perm_swap [] x1 x2 (r2' ++ t3 :: p2))]; exact hM'
  · rcases p1 with _ | ⟨y, p1'⟩
    · simp at hodd
    · refine ⟨[x1], t, y, p1', rfl,
        Slack.sr ⟨[x1, y], p1', t, rfl, ?_, ?_, Or.inl ⟨?_, by simp⟩⟩⟩
      · simpa using hlt
      · simpa using hnd
      · simp at hodd ⊢; omega
  · refine ⟨[], x1, x2, r1' ++ t :: p1, rfl,
      Slack.sr ⟨x2 :: x1 :: r1', p1, t, rfl, ?_, ?_, Or.inl ⟨?_, by simp⟩⟩⟩
    · intro w hw
      apply hlt
      simp only [List.mem_append, List.mem_cons] at hw ⊢
      tauto
    · intro h
      exact hnd ((List.Perm.swap x1 x2 (r1' ++ p1)).nodup_iff.1 h)
    · simp at hodd ⊢; omega



lemma hC_not_nodup_of_count {u : List ℕ} {z : ℕ} (h : 2 ≤ u.count z) : ¬ u.Nodup := by
  intro hd
  have := List.nodup_iff_count_le_one.1 hd z
  omega

lemma hC_two_le_length {l : List ℕ} (h : ¬ l.Nodup) : 2 ≤ l.length := by
  match l with
  | [] => exact absurd List.nodup_nil h
  | [x] => exact absurd (List.nodup_singleton x) h
  | x :: y :: Y => simp

lemma hC_two {l : List ℕ} (h : 2 ≤ l.length) : ∃ x y Y, l = x :: y :: Y := by
  match l, h with
  | x :: y :: Y, _ => exact ⟨x, y, Y, rfl⟩
  | [x], h => simp at h
  | [], h => simp at h

lemma hC_mem_mid {r p : List ℕ} {a y : ℕ} (hy : y ∈ r ++ p) : y ∈ r ++ a :: p := by
  rcases List.mem_append.1 hy with h | h
  · exact List.mem_append.2 (Or.inl h)
  · exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ h))

lemma hC_count_mid {r p : List ℕ} {a z : ℕ} (h : a ≠ z) :
    (r ++ a :: p).count z = (r ++ p).count z := by
  have e := (List.perm_middle : List.Perm (r ++ a :: p) (a :: (r ++ p))).count_eq z
  rw [e, List.count_cons]
  simp [h]

lemma hC_countP_ne {r : List ℕ} {a : ℕ} (har : a ∉ r) :
    r.countP (fun y => decide (y ≠ a)) = r.length :=
  List.countP_eq_length.2 (by
    intro b hb
    simp only [ne_eq, decide_eq_true_eq]
    rintro rfl
    exact har hb)

lemma hC_gt_split {r p : List ℕ} {a : ℕ} (har : a ∉ r) (hmin : ∀ y ∈ r ++ p, a ≤ y) :
    gt (r ++ a :: p) a = r.length + p.countP (fun y => decide (y ≠ a)) := by
  rw [gt_remove r p le_rfl, gt_min hmin, List.countP_append, hC_countP_ne har]

/-- The default rest of an L-peel: no swap if `r` has even length, else the first two letters
of `r ++ p` are swapped. -/
lemma hC_defL (r p : List ℕ) (h2 : 2 ≤ (r ++ p).length) :
    ∃ rest, PeelRestL r p rest ∧ (r.length % 2 = 0 → rest = r ++ p) ∧
      (r.length % 2 = 1 → ∃ x y Y, r ++ p = x :: y :: Y ∧ rest = y :: x :: Y) := by
  rcases Nat.mod_two_eq_zero_or_one r.length with h0 | h1
  · exact ⟨r ++ p, Or.inl ⟨h0, rfl⟩, fun _ => rfl, fun h => absurd h (by omega)⟩
  · obtain ⟨x, y, Y, hxy⟩ := hC_two h2
    refine ⟨y :: x :: Y, Or.inr ⟨h1, [], Y, x, y, hxy, ?_, rfl⟩,
      fun h => absurd h (by omega), fun _ => ⟨x, y, Y, hxy, rfl⟩⟩
    simp only [List.length_nil]
    omega

/-- The default rest of an R-peel. -/
lemma hC_defR (L T : List ℕ) (h : T.length % 2 = 1 → 1 ≤ L.length ∨ 2 ≤ T.length) :
    ∃ rest, PeelRest L T rest := by
  rcases Nat.mod_two_eq_zero_or_one T.length with h0 | h1
  · exact ⟨L ++ T, Or.inl ⟨h0, rfl⟩⟩
  · rcases List.eq_nil_or_concat' L with rfl | ⟨L', x, rfl⟩
    · obtain ⟨x, y, Y, rfl⟩ := hC_two ((h h1).resolve_left (by simp))
      exact ⟨y :: x :: Y, Or.inr ⟨h1, [], Y, x, y, rfl, by simp, rfl⟩⟩
    · obtain ⟨y, T', rfl⟩ : ∃ y T', T = y :: T' := by
        cases T with
        | nil => simp at h1
        | cons y T' => exact ⟨y, T', rfl⟩
      exact ⟨L' ++ y :: x :: T', Or.inr ⟨h1, L', T', x, y, by simp, by simp, rfl⟩⟩

lemma hC_peelL_P {n : ℕ} (ih : IndHyp n) {r p rest : List ℕ} {a B : ℕ}
    (hn : (r ++ a :: p).length = n) (h : PeelRestL r p rest) (ha : ∀ y ∈ r ++ p, a ≤ y)
    (hrd : ¬ rest.Nodup) (hB : (r.length + 1) / 2 + (Mw rest + 1) / 2 ≤ B) :
    SortsIn B (r ++ a :: p) := by
  have hlen : rest.length < n := by
    have := h.perm.length_eq
    simp only [List.length_append, List.length_cons] at hn this
    omega
  exact sortsIn_mono (sortsIn_peelL h ha (ih rest hlen hrd).1) hB

lemma hC_peelL_Q {n : ℕ} (ih : IndHyp n) {r p rest : List ℕ} {a B : ℕ}
    (hn : (r ++ a :: p).length = n) (h : PeelRestL r p rest) (ha : ∀ y ∈ r ++ p, a ≤ y)
    (hrd : ¬ rest.Nodup) (hs : Slack rest)
    (hB : (r.length + 1) / 2 + ((Mw rest + 1) / 2 - 1) ≤ B) :
    SortsIn B (r ++ a :: p) := by
  have hlen : rest.length < n := by
    have := h.perm.length_eq
    simp only [List.length_append, List.length_cons] at hn this
    omega
  exact sortsIn_mono (sortsIn_peelL h ha ((ih rest hlen hrd).2 hs)) hB

lemma hC_peelR_P {n : ℕ} (ih : IndHyp n) {p r rest : List ℕ} {z B : ℕ}
    (hn : (p ++ z :: r).length = n) (h : PeelRest p r rest) (hz : ∀ y ∈ p ++ r, y ≤ z)
    (hrd : ¬ rest.Nodup) (hB : (r.length + 1) / 2 + (Mw rest + 1) / 2 ≤ B) :
    SortsIn B (p ++ z :: r) := by
  have hlen : rest.length < n := by
    have := h.perm.length_eq
    simp only [List.length_append, List.length_cons] at hn this
    omega
  exact sortsIn_mono (sortsIn_peelR h hz (ih rest hlen hrd).1) hB

lemma hC_peelR_Q {n : ℕ} (ih : IndHyp n) {p r rest : List ℕ} {z B : ℕ}
    (hn : (p ++ z :: r).length = n) (h : PeelRest p r rest) (hz : ∀ y ∈ p ++ r, y ≤ z)
    (hrd : ¬ rest.Nodup) (hs : Slack rest)
    (hB : (r.length + 1) / 2 + ((Mw rest + 1) / 2 - 1) ≤ B) :
    SortsIn B (p ++ z :: r) := by
  have hlen : rest.length < n := by
    have := h.perm.length_eq
    simp only [List.length_append, List.length_cons] at hn this
    omega
  exact sortsIn_mono (sortsIn_peelR h hz ((ih rest hlen hrd).2 hs)) hB

/-- A word with slack has `M ≥ 1`. -/
lemma slack_Mw_pos {u : List ℕ} (h : Slack u) : 1 ≤ Mw u := by
  induction h with
  | s1 h =>
    have := h.1
    omega
  | sr h =>
    obtain ⟨r, p, z, rfl, hlt, hnd, _⟩ := h
    have hne : r ++ p ≠ [] := by
      intro h
      rw [h] at hnd
      exact hnd List.nodup_nil
    have hc : (r ++ p).countP (fun b => decide (b ≠ z)) = (r ++ p).length :=
      List.countP_eq_length.2 (by
        intro b hb
        have := hlt b hb
        simp only [ne_eq, decide_eq_true_eq]
        omega)
    have hl : 0 < (r ++ p).length := List.length_pos_iff.2 hne
    rw [Mw_remove, hc]
    omega
  | s4 hz _ _ ih =>
    rw [Mw_cons_max hz]
    omega

/-- Phase 2 of rule G, harmful, `p = []`: rule K on `r`. -/
lemma hC_P2_harm_nil {n : ℕ} (ih : IndHyp n) {r : List ℕ} {a z : ℕ}
    (hn : (r ++ a :: []).length = n) (har : a ∉ r) (hmin : ∀ y ∈ r ++ [], a ≤ y)
    (hmax : ∀ y ∈ r ++ [], y ≤ z) (hz : 2 ≤ (r ++ []).count z)
    (hR : r.length % 2 = 1) (hM : Mw (r ++ a :: []) % 2 = 0) :
    SortsIn ((Mw (r ++ a :: []) + 1) / 2) (r ++ a :: []) := by
  have hMr : Mw (r ++ a :: []) = Mw r + r.length := by
    rw [Mw_remove, List.append_nil, hC_countP_ne har]
  rw [List.append_nil] at hz
  obtain ⟨X, x, y, Y, hX, hS⟩ := krule (v := r) (z := z) (by omega) hz
    (fun y hy => hmax y (by rw [List.append_nil]; exact hy))
  have hrest : PeelRestL r [] (X ++ y :: x :: Y) := by
    refine Or.inr ⟨hR, X, Y, x, y, by rw [List.append_nil]; exact hX, ?_, rfl⟩
    rw [hX]
    simp only [List.length_append, List.length_cons]
    omega
  have hrd : ¬ (X ++ y :: x :: Y).Nodup := by
    apply hC_not_nodup_of_count (z := z)
    rw [hrest.perm.count_eq, List.append_nil]
    exact hz
  have hM' := Mw_peelL hrest har
  simp only [List.countP_nil] at hM'
  exact hC_peelL_Q ih hn hrest hmin hrd (Slack.s1 hS) (by omega)

/-- Phase 2 of rule G, harmful, `p = a :: p'`: the swap of `y a` gives an S1 word. -/
lemma hC_P2_harm_cons {n : ℕ} (ih : IndHyp n) {r' p' : List ℕ} {y a z : ℕ}
    (hn : ((r' ++ [y]) ++ a :: a :: p').length = n) (har : a ∉ r' ++ [y])
    (hmin : ∀ x ∈ (r' ++ [y]) ++ a :: p', a ≤ x) (haz : a < z)
    (hz : 2 ≤ ((r' ++ [y]) ++ a :: p').count z)
    (hR : (r' ++ [y]).length % 2 = 1) (hs : (a :: p').countP (fun x => decide (x ≠ a)) = 0)
    (hM : Mw ((r' ++ [y]) ++ a :: a :: p') % 2 = 0) :
    SortsIn ((Mw ((r' ++ [y]) ++ a :: a :: p') + 1) / 2) ((r' ++ [y]) ++ a :: a :: p') := by
  have hrest : PeelRestL (r' ++ [y]) (a :: p') (r' ++ a :: y :: p') :=
    Or.inr ⟨hR, r', p', y, a, by simp, by simp, rfl⟩
  have hcnt : (r' ++ a :: y :: p').count z = ((r' ++ [y]) ++ a :: p').count z :=
    hrest.perm.count_eq z
  have hrd : ¬ (r' ++ a :: y :: p').Nodup := hC_not_nodup_of_count (z := z) (by omega)
  have hM' := Mw_peelL hrest har
  have hgt : gt (r' ++ a :: y :: p') a = (r' ++ [y]).length := by
    rw [gt_perm hrest.perm a, gt_min hmin, List.countP_append, hC_countP_ne har, hs,
      Nat.add_zero]
  have hya : a < y := by
    have h1 := hmin y (by simp)
    have h2 : a ≠ y := by
      rintro rfl
      exact har (by simp)
    omega
  have hS : S1 (r' ++ a :: y :: p') := by
    refine ⟨by omega, a, z, ⟨by simp, by omega, ?_⟩, haz, by omega, Or.inl ⟨y, hya, ?_⟩⟩
    · intro b hb hba
      have := hmin b (hrest.perm.subset hb)
      omega
    · exact (List.Sublist.cons_cons a (List.Sublist.cons_cons y (List.nil_sublist p'))).trans
        (List.sublist_append_right r' _)
  exact hC_peelL_Q ih hn hrest hmin hrd (Slack.s1 hS) (by omega)

/-- Phase 2 of rule G: the largest letter `z` is repeated; L-peel of the leftmost smallest
letter `a`. -/
lemma hC_P_phase2 {n : ℕ} (ih : IndHyp n) {r p : List ℕ} {a z : ℕ}
    (hn : (r ++ a :: p).length = n) (har : a ∉ r) (hmin : ∀ y ∈ r ++ p, a ≤ y)
    (hmax : ∀ y ∈ r ++ p, y ≤ z) (haz : a < z) (hz : 2 ≤ (r ++ p).count z) :
    SortsIn ((Mw (r ++ a :: p) + 1) / 2) (r ++ a :: p) := by
  by_cases harm : r.length % 2 = 1 ∧ p.countP (fun y => decide (y ≠ a)) = 0 ∧
      Mw (r ++ a :: p) % 2 = 0
  · obtain ⟨hR, hs, hM⟩ := harm
    rcases p with _ | ⟨b, p'⟩
    · exact hC_P2_harm_nil ih hn har hmin hmax hz hR hM
    · have hb : b = a := by
        have := List.countP_eq_zero.1 hs b (by simp)
        simpa using this
      subst hb
      obtain ⟨r', y, rfl⟩ := (List.eq_nil_or_concat' r).resolve_left (by
        rintro rfl
        simp at hR)
      exact hC_P2_harm_cons ih hn har hmin haz hz hR hs hM
  · obtain ⟨rest, hrest, -, -⟩ := hC_defL r p (le_trans hz List.count_le_length)
    have hM := Mw_peelL hrest har
    have hrd : ¬ rest.Nodup :=
      hC_not_nodup_of_count (z := z) (by rw [hrest.perm.count_eq]; exact hz)
    exact hC_peelL_P ih hn hrest hmin hrd (by omega)

/-- Phase 1 of rule G: the largest letter `z` is single; R-peel of `z`. -/
lemma hC_P_phase1 {n : ℕ} (ih : IndHyp n) {L T : List ℕ} {z : ℕ}
    (hn : (L ++ z :: T).length = n) (hzLT : z ∉ L ++ T) (hle : ∀ y ∈ L ++ T, y ≤ z)
    (hnd : ¬ (L ++ T).Nodup) :
    SortsIn ((Mw (L ++ z :: T) + 1) / 2) (L ++ z :: T) := by
  by_cases harm : L.length = 0 ∧ T.length % 2 = 1 ∧ Mw (L ++ z :: T) % 2 = 0
  · obtain ⟨hL, hT, hM⟩ := harm
    rw [List.length_eq_zero_iff] at hL
    subst hL
    have hlt : ∀ y ∈ T, y < z := by
      intro y hy
      have h1 := hle y (by simpa using hy)
      have h2 : y ≠ z := by
        rintro rfl
        exact hzLT (by simpa using hy)
      omega
    have hMT : Mw ([] ++ z :: T) = Mw T + T.length := Mw_cons_max hlt
    obtain ⟨X, x, y, Y, hX, hS⟩ := harm_front (v := T) (by simpa using hnd) hT (by omega)
    have hrest : PeelRest [] T (X ++ y :: x :: Y) :=
      Or.inr ⟨hT, X, Y, x, y, by rw [List.nil_append]; exact hX, by simp, rfl⟩
    have hrd : ¬ (X ++ y :: x :: Y).Nodup := fun hd => hnd (hrest.perm.nodup_iff.1 hd)
    have hM' := Mw_peelR hrest hzLT
    simp only [List.length_nil] at hM'
    exact hC_peelR_Q ih hn hrest hle hrd hS (by omega)
  · obtain ⟨rest, hrest⟩ := hC_defR L T (fun _ => by
      have := hC_two_le_length hnd
      simp only [List.length_append] at this
      omega)
    have hrd : ¬ rest.Nodup := fun hd => hnd (hrest.perm.nodup_iff.1 hd)
    have hM := Mw_peelR hrest hzLT
    exact hC_peelR_P ih hn hrest hle hrd (by omega)

/-- The bound `ceil(M/2)` at length `n` (Rule G), from the hypothesis below `n`. -/
lemma stepP {n : ℕ} (ih : IndHyp n) {u : List ℕ} (hn : u.length = n) (hu : ¬ u.Nodup) :
    SortsIn ((Mw u + 1) / 2) u := by
  have hne : u ≠ [] := by
    rintro rfl
    exact hu List.nodup_nil
  obtain ⟨z, hzu, hmax⟩ := exists_max hne
  by_cases hz2 : 2 ≤ u.count z
  · obtain ⟨a, hau, hmin⟩ := exists_min hne
    by_cases haz : a = z
    · subst haz
      exact sortsIn_mono (sortsIn_const (fun y hy => le_antisymm (hmax y hy) (hmin y hy)))
        (Nat.zero_le _)
    · obtain ⟨r, p, rfl, har⟩ := split_first hau
      have haz' : a < z := lt_of_le_of_ne (hmin z hzu) haz
      rw [hC_count_mid haz] at hz2
      exact hC_P_phase2 ih hn har (fun y hy => hmin y (hC_mem_mid hy))
        (fun y hy => hmax y (hC_mem_mid hy)) haz' hz2
  · have h1 : u.count z = 1 := by
      have := List.count_pos_iff.2 hzu
      omega
    obtain ⟨L, T, rfl, hzLT⟩ := split_single h1
    have hnd : ¬ (L ++ T).Nodup := fun hd =>
      hu (List.nodup_middle.2 (List.nodup_cons.2 ⟨hzLT, hd⟩))
    exact hC_P_phase1 ih hn hzLT (fun y hy => hmax y (hC_mem_mid hy)) hnd

/-- Slack S1, the smallest letter is the plus class `c`. -/
lemma hC_Q_s1_eq {n : ℕ} (ih : IndHyp n) {r p : List ℕ} {c z : ℕ}
    (hn : (r ++ c :: p).length = n) (hcr : c ∉ r) (hmin : ∀ y ∈ r ++ p, c ≤ y)
    (hz : 2 ≤ (r ++ p).count z) (hM : Mw (r ++ c :: p) % 2 = 1)
    (hgt : gt (r ++ c :: p) c % 2 = 1) (hK : PatK (r ++ c :: p) c) :
    SortsIn ((Mw (r ++ c :: p) + 1) / 2 - 1) (r ++ c :: p) := by
  have hs := patK_min hcr hmin hK
  rw [hC_gt_split hcr hmin] at hgt
  obtain ⟨rest, hrest, -, -⟩ := hC_defL r p (le_trans hz List.count_le_length)
  have hM' := Mw_peelL hrest hcr
  have hrd : ¬ rest.Nodup :=
    hC_not_nodup_of_count (z := z) (by rw [hrest.perm.count_eq]; exact hz)
  exact hC_peelL_P ih hn hrest hmin hrd (by omega)

/-- Slack S1, the smallest letter `a` is below the plus class `c`. -/
lemma hC_Q_s1_lt {n : ℕ} (ih : IndHyp n) {r p : List ℕ} {a c z : ℕ}
    (hn : (r ++ a :: p).length = n) (har : a ∉ r) (hmin : ∀ y ∈ r ++ p, a ≤ y)
    (hac : a < c) (hcz : c < z) (hz : 2 ≤ (r ++ p).count z) (hM : Mw (r ++ a :: p) % 2 = 1)
    (hpc : PlusClass (r ++ a :: p) c) (hK : PatK (r ++ a :: p) c) :
    SortsIn ((Mw (r ++ a :: p) + 1) / 2 - 1) (r ++ a :: p) := by
  have hev : gt (r ++ a :: p) a % 2 = 0 := hpc.2.2 a (by simp) hac
  rw [hC_gt_split har hmin] at hev
  obtain ⟨rest, hrest, hr0, hr1⟩ := hC_defL r p (le_trans hz List.count_le_length)
  have hM' := Mw_peelL hrest har
  have hcnt : rest.count z = (r ++ p).count z := hrest.perm.count_eq z
  have hrd : ¬ rest.Nodup := hC_not_nodup_of_count (z := z) (by omega)
  by_cases hs : 2 ≤ p.countP (fun y => decide (y ≠ a))
  · exact hC_peelL_P ih hn hrest hmin hrd (by omega)
  · have hK' : PatK (r ++ p) c := patK_delete hac har (by omega) hK
    have hKr : PatK rest c := by
      rcases Nat.mod_two_eq_zero_or_one r.length with h0 | h1
      · rw [hr0 h0]
        exact hK'
      · obtain ⟨x, y, Y, hxy, hre⟩ := hr1 h1
        rw [hre]
        rw [hxy] at hK' hz
        exact patK_swap01 hcz hz hK'
    have hS : S1 rest := ⟨by omega, c, z,
      (PlusClass.remove hpc hac hmin).perm hrest.perm.symm, hcz, by omega, hKr⟩
    exact hC_peelL_Q ih hn hrest hmin hrd (Slack.s1 hS) (by omega)

lemma hC_Q_s1 {n : ℕ} (ih : IndHyp n) {u : List ℕ} (hn : u.length = n) (h : S1 u) :
    SortsIn ((Mw u + 1) / 2 - 1) u := by
  obtain ⟨hM, c, z, hpc, hcz, hz2, hK⟩ := h
  have hne : u ≠ [] := by
    rintro rfl
    simp at hz2
  obtain ⟨a, hau, hmin⟩ := exists_min hne
  have hac : a ≤ c := hmin c hpc.1
  obtain ⟨r, p, rfl, har⟩ := split_first hau
  have hmin' : ∀ y ∈ r ++ p, a ≤ y := fun y hy => hmin y (hC_mem_mid hy)
  have haz : a ≠ z := by omega
  rw [hC_count_mid haz] at hz2
  rcases Nat.lt_or_eq_of_le hac with hlt | rfl
  · exact hC_Q_s1_lt ih hn har hmin' hlt hcz hz2 hM hpc hK
  · exact hC_Q_s1_eq ih hn har hmin' hz2 hM hpc.2.1 hK

lemma hC_Q_sr {n : ℕ} (ih : IndHyp n) {u : List ℕ} (hn : u.length = n) (h : SR u) :
    SortsIn ((Mw u + 1) / 2 - 1) u := by
  obtain ⟨L, T, z, rfl, hlt, hnd, hcase⟩ := h
  have hlen : (L ++ z :: T).length = L.length + T.length + 1 := by
    simp only [List.length_append, List.length_cons]
    omega
  have hL1 : 1 ≤ L.length := by omega
  obtain ⟨rest, hrest⟩ := hC_defR L T (fun _ => Or.inl hL1)
  have hrd : ¬ rest.Nodup := fun hd => hnd (hrest.perm.nodup_iff.1 hd)
  have hzLT : z ∉ L ++ T := fun hm => lt_irrefl z (hlt z hm)
  have hM := Mw_peelR hrest hzLT
  exact hC_peelR_P ih hn hrest (fun y hy => le_of_lt (hlt y hy)) hrd (by omega)

lemma hC_Q_s4 {n : ℕ} (ih : IndHyp n) {z : ℕ} {v : List ℕ} (hn : (z :: v).length = n)
    (hu : ¬ (z :: v).Nodup) (hz : ∀ y ∈ v, y < z) (hev : v.length % 2 = 0) (hv : Slack v) :
    SortsIn ((Mw (z :: v) + 1) / 2 - 1) (z :: v) := by
  have hvd : ¬ v.Nodup := fun hd =>
    hu (List.nodup_cons.2 ⟨fun hm => lt_irrefl z (hz z hm), hd⟩)
  have hrest : PeelRest [] v v := Or.inl ⟨hev, rfl⟩
  have hM := Mw_cons_max hz
  have hpos := slack_Mw_pos hv
  have hn' : ([] ++ z :: v).length = n := hn
  have key := hC_peelR_Q (p := []) (r := v) (z := z)
    (B := (Mw (z :: v) + 1) / 2 - 1) ih hn' hrest (fun y hy => le_of_lt (hz y (by simpa using hy)))
    hvd hv (by omega)
  exact key

/-- The bound `ceil(M/2) - 1` for words with slack at length `n`. -/
lemma stepQ {n : ℕ} (ih : IndHyp n) {u : List ℕ} (hn : u.length = n) (hu : ¬ u.Nodup)
    (hs : Slack u) : SortsIn ((Mw u + 1) / 2 - 1) u := by
  cases hs with
  | s1 h => exact hC_Q_s1 ih hn h
  | sr h => exact hC_Q_sr ih hn h
  | s4 hz hev hv => exact hC_Q_s4 ih hn hu hz hev hv

theorem main_ind : ∀ (n : ℕ) (u : List ℕ), u.length = n → ¬ u.Nodup →
    SortsIn ((Mw u + 1) / 2) u ∧ (Slack u → SortsIn ((Mw u + 1) / 2 - 1) u) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro u hn hu
    have ih : IndHyp n := fun v hv hvd => IH v.length hv v rfl hvd
    exact ⟨stepP ih hn hu, fun hs => stepQ ih hn hu hs⟩

/-- The upper bound for every word with a repeated letter: `d(w) ≤ ceil(M(w)/2)`. -/
theorem upperBoundAll (w : List ℕ) (hw : ¬ w.Nodup) :
    ReachLe ((Mw w + 1) / 2) w (sortW w) := by
  obtain ⟨v, hr, hv⟩ := (main_ind _ w rfl hw).1
  have hp : List.Perm v (sortW w) := by
    obtain ⟨k, _, hk⟩ := hr
    exact (reachIn_perm hk).symm.trans (sortW_perm w).symm
  have heq : v = sortW w := hp.eq_of_pairwise' hv (sortW_sorted w)
  rw [← heq]
  exact hr



/-- The eccentricity of the sorted word in the graph of the rearrangements of `s`. -/
noncomputable def ecc (s : List ℕ) : ℕ :=
  sSup {k | ∃ w, List.Perm w s ∧ dist (sortW s) w = k}

lemma hA_sortW_eq {w s : List ℕ} (hw : List.Perm w s) : sortW w = sortW s :=
  List.Perm.eq_of_pairwise' (sortW_sorted w) (sortW_sorted s)
    ((sortW_perm w).trans (hw.trans (sortW_perm s).symm))

lemma hA_dist_le {s w : List ℕ} (hs : ¬ s.Nodup) (hw : List.Perm w s) :
    dist (sortW s) w ≤ (Mw s + 1) / 2 := by
  have hnd : ¬ w.Nodup := fun h => hs (hw.nodup_iff.1 h)
  have h := upperBoundAll w hnd
  rw [hA_sortW_eq hw, Mw_perm hw] at h
  rw [dist_symm]
  exact dist_le h

lemma hA_bdd {s : List ℕ} (hs : ¬ s.Nodup) :
    BddAbove {k | ∃ w, List.Perm w s ∧ dist (sortW s) w = k} := by
  refine ⟨(Mw s + 1) / 2, ?_⟩
  rintro k ⟨w, hw, rfl⟩
  exact hA_dist_le hs hw

/-- The lower bound: the reversed sorted word is at distance at least `ceil(M/2)`. -/
theorem ecc_ge {s : List ℕ} (hs : ¬ s.Nodup) : (Mw s + 1) / 2 ≤ ecc s := by
  obtain ⟨w, hwdef⟩ : ∃ w, w = (sortW s).reverse := ⟨_, rfl⟩
  have hw : List.Perm w s := by
    rw [hwdef]
    exact (List.reverse_perm _).trans (sortW_perm s)
  have hnd : ¬ w.Nodup := fun h => hs (hw.nodup_iff.1 h)
  obtain ⟨m, hm⟩ := reach_sortW hnd
  rw [hA_sortW_eq hw] at hm
  have hm' : ∃ m, ReachIn m (sortW s) w := ⟨m, reachIn_symm hm⟩
  have hk := reachIn_dist hm'
  have h1 := inv_reachIn hk
  have e0 := inv_sorted _ (sortW_sorted s)
  have e1 : inv w = Mw s := by
    rw [hwdef, inv_reverse_sorted _ (sortW_sorted s), Mw_perm (sortW_perm s)]
  have h2 : dist (sortW s) w ≤ ecc s := le_csSup (hA_bdd hs) ⟨w, hw, rfl⟩
  omega

theorem ecc_le {s : List ℕ} (hs : ¬ s.Nodup) : ecc s ≤ (Mw s + 1) / 2 := by
  have hne : Set.Nonempty {k | ∃ w, List.Perm w s ∧ dist (sortW s) w = k} :=
    ⟨_, s, List.Perm.refl _, rfl⟩
  apply csSup_le hne
  rintro k ⟨w, hw, rfl⟩
  exact hA_dist_le hs hw

/-- Main theorem: for every word `s` with a repeated letter, the largest distance from the
sorted word to a rearrangement of `s` is `ceil(M/2)`, `M` the largest inversion count. -/
theorem ecc_eq {s : List ℕ} (hs : ¬ s.Nodup) : ecc s = (Mw s + 1) / 2 :=
  le_antisymm (ecc_le hs) (ecc_ge hs)


end CayleyPy4Multiset
