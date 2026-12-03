import Mathlib

/-!
Wrapped 3-cycles on binary words: Conjecture 24 of arXiv 2603.22195 (CayleyPy-4).

Setting. Words are `List ℕ` with the letters `0` and `1`. The word has length `n`, with `l` zeros
and `n - l` ones. A move (`CMove`) rotates three cyclically consecutive letters (positions `i`,
`i + 1`, `i + 2` mod `n`) to the left or to the right. These are the generators
`wrapped_k_cycles(n, 3)` of CayleyPy with their inverses, which act on the cosets
`S_n / (S_l × S_(n-l))`. `start n l` is the central state `0^l 1^(n-l)` of CayleyPy. `cdist` is the
distance in this graph, `ecc n l` is the largest distance from `start n l`, and `diam n l` is the
largest distance between two words.

Conjecture 24 says that for `k = 3`, inverse closed, the diameter is
`ceil(l(n-l)/4) + [n = 0 mod 4 and l = 2 mod 4]` (here `f n l`).

Main theorems. For `n ≥ 4` and `l ≤ n`:
* `conjecture24`: `ecc n l = f n l` (the value that CayleyPy computes by BFS from the central state).
* `diam_eq`: `diam n l = f n l` (the largest distance over all pairs of words).

Proof.
* Lower bound (`lower`). On binary words, a move is a swap of two different letters at cyclic
  distance `1` or `2`. For each start `t`, `Z w t` counts the zeros in the half-circle window
  `[t, t + n/2)`. The sum `V` of the changes of these counts from the start word changes by at most
  `4` in one move (`V_cmove`). The word `wstar` (the start word turned by half a turn) has
  `V ≥ l(n-l)` (`V_star`). When `n = 0 mod 4` and `l = 2 mod 4`, the same sum over the even starts
  changes by at most `2` in one move (`Ve_cmove`) and is at least `l(n-l)/2 + 2` at `wstar`
  (`Ve_star`). This gives the extra `1`.
* Upper bound (`upper_all`). For any two words there is a cyclic arc on which both words have the
  same number of zeros, such that the two linear bounds below sum to at most `f n l` (`comb_all`).
  On a line, two arrangements with `a` zeros and `b` ones are at most `ceil(ab/2)` swaps apart
  (`lin_all`); each swap at distance `1` or `2` is one move (`smove_move`). The arc and its
  complement are sorted separately.
-/

namespace CayleyPy4Wrapped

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


/-! Binary words on a circle -/

/-- A binary word: every letter is `0` or `1`. -/
def Bin (w : List ℕ) : Prop := ∀ x ∈ w, x ≤ 1

/-- One move of the wrapped consecutive 3-cycles with their inverses: for some `k`, rotate the word
by `k` and then rotate one window of three consecutive letters to the left or to the right. The
windows of the rotated words are the cyclic windows `(i, i+1, i+2 mod n)` of the word. -/
def CMove (w w' : List ℕ) : Prop :=
  ∃ k, k < w.length ∧ Move (w.rotate k) (w'.rotate k)

/-- `CReachIn m w w'`: the word `w'` is obtained from `w` by exactly `m` wrapped moves. -/
def CReachIn : ℕ → List ℕ → List ℕ → Prop
  | 0, w, w' => w = w'
  | m + 1, w, w' => ∃ x, CMove w x ∧ CReachIn m x w'

/-- `CReachLe m w w'`: at most `m` wrapped moves. -/
def CReachLe (m : ℕ) (w w' : List ℕ) : Prop :=
  ∃ k, k ≤ m ∧ CReachIn k w w'

/-- The distance in the wrapped graph (an infimum in `ℕ`). -/
noncomputable def cdist (u w : List ℕ) : ℕ :=
  sInf {m | CReachIn m u w}

/-- The start word `0^l 1^(n-l)` (the central state of CayleyPy). -/
def start (n l : ℕ) : List ℕ :=
  List.replicate l 0 ++ List.replicate (n - l) 1

/-- The conjectured value `ceil(l(n-l)/4) + [n = 0 mod 4 and l = 2 mod 4]`. -/
def f (n l : ℕ) : ℕ :=
  (l * (n - l) + 3) / 4 + if n % 4 = 0 ∧ l % 4 = 2 then 1 else 0

/-- The eccentricity of the start word: the largest distance from `start n l` to a rearrangement. -/
noncomputable def ecc (n l : ℕ) : ℕ :=
  sSup {k | ∃ w, List.Perm w (start n l) ∧ cdist (start n l) w = k}

/-- The diameter: the largest distance between two rearrangements of the start word. -/
noncomputable def diam (n l : ℕ) : ℕ :=
  sSup {k | ∃ u w, List.Perm u (start n l) ∧ List.Perm w (start n l) ∧ cdist u w = k}

/-- Swap model on a line: swap two different letters at distance `1` or `2`. -/
def SMove (w w' : List ℕ) : Prop :=
  ∃ (p q : List ℕ) (a b : ℕ), a ≠ b ∧
    ((w = p ++ [a, b] ++ q ∧ w' = p ++ [b, a] ++ q) ∨
      ∃ c, w = p ++ [a, c, b] ++ q ∧ w' = p ++ [b, c, a] ++ q)

/-- `SReachIn m w w'`: exactly `m` swaps. -/
def SReachIn : ℕ → List ℕ → List ℕ → Prop
  | 0, w, w' => w = w'
  | m + 1, w, w' => ∃ x, SMove w x ∧ SReachIn m x w'

/-- `SReachLe m w w'`: at most `m` swaps. -/
def SReachLe (m : ℕ) (w w' : List ℕ) : Prop :=
  ∃ k, k ≤ m ∧ SReachIn k w w'

/-- The number of zeros of `w` on the cyclic arc of length `L` that starts at position `x`. -/
def arc (w : List ℕ) (x L : ℕ) : ℕ :=
  (List.range L).countP (fun j => w.getD ((x + j) % w.length) 1 = 0)

/-- The number of zeros in the half-circle window that starts at `t`. -/
def Z (w : List ℕ) (t : ℕ) : ℕ :=
  arc w t (w.length / 2)

/-- The window potential: the sum over all windows of the change of the zero count from `u`. -/
def V (u w : List ℕ) : ℕ :=
  ∑ t ∈ Finset.range w.length, ((Z w t : ℤ) - (Z u t : ℤ)).natAbs

/-- The same sum over the windows with an even start only. -/
def Ve (u w : List ℕ) : ℕ :=
  ∑ t ∈ (Finset.range w.length).filter (fun t => t % 2 = 0), ((Z w t : ℤ) - (Z u t : ℤ)).natAbs

/-- The far word: the start word rotated by half a turn (zeros at `[n/2, n/2 + l)`). -/
def wstar (n l : ℕ) : List ℕ :=
  (start n l).rotate (n - n / 2)

/-! Group B: tools for wrapped moves, swaps and arcs -/

lemma bin_perm {w w' : List ℕ} (h : List.Perm w w') (hb : Bin w) : Bin w' :=
  fun x hx => hb x (h.mem_iff.2 hx)

lemma cmove_perm {w w' : List ℕ} (h : CMove w w') : List.Perm w w' := by
  obtain ⟨k, _, hm⟩ := h
  exact (List.rotate_perm w k).symm.trans ((move_perm hm).trans (List.rotate_perm w' k))

lemma cmove_symm {w w' : List ℕ} (h : CMove w w') : CMove w' w := by
  have hp := cmove_perm h
  obtain ⟨k, hk, hm⟩ := h
  exact ⟨k, by rw [← hp.length_eq]; exact hk, move_symm hm⟩

lemma creachIn_perm : ∀ {m : ℕ} {w w' : List ℕ}, CReachIn m w w' → List.Perm w w'
  | 0, w, w', h => by
    rw [CReachIn] at h
    rw [h]
  | m + 1, w, w', ⟨t, ht, h⟩ => (cmove_perm ht).trans (creachIn_perm h)

lemma creachIn_trans : ∀ {m k : ℕ} {x y z : List ℕ}, CReachIn m x y → CReachIn k y z →
    CReachIn (m + k) x z
  | 0, k, x, y, z, h1, h2 => by
    rw [CReachIn] at h1
    subst h1
    simpa using h2
  | m + 1, k, x, y, z, ⟨t, ht, h1⟩, h2 => by
    rw [show m + 1 + k = (m + k) + 1 by omega]
    exact ⟨t, ht, creachIn_trans h1 h2⟩

lemma creachIn_symm : ∀ {m : ℕ} {x y : List ℕ}, CReachIn m x y → CReachIn m y x
  | 0, x, y, h => by
    rw [CReachIn] at h ⊢
    exact h.symm
  | m + 1, x, y, ⟨t, ht, h⟩ => by
    have h1 : CReachIn m y t := creachIn_symm h
    have h2 : CReachIn 1 t x := ⟨x, cmove_symm ht, rfl⟩
    exact creachIn_trans h1 h2

lemma creachLe_trans {m k : ℕ} {x y z : List ℕ} (h1 : CReachLe m x y) (h2 : CReachLe k y z) :
    CReachLe (m + k) x z := by
  obtain ⟨m', hm, h1⟩ := h1
  obtain ⟨k', hk, h2⟩ := h2
  exact ⟨m' + k', by omega, creachIn_trans h1 h2⟩

lemma creachLe_mono {m m' : ℕ} {x y : List ℕ} (h : CReachLe m x y) (hm : m ≤ m') :
    CReachLe m' x y := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨k, le_trans hk hm, h⟩

/-- Linear moves of a rotated pair of words are wrapped moves of the words. -/
lemma reachIn_rotate_creachIn : ∀ {m : ℕ} {u v : List ℕ} (x : ℕ),
    ReachIn m (u.rotate x) (v.rotate x) → CReachIn m u v
  | 0, u, v, x, h => by
    rw [reachIn_zero] at h
    exact List.rotate_injective x h
  | m + 1, u, v, x, ⟨y, hy, h⟩ => by
    have hyl : y.length = u.length := by
      have := (move_perm hy).length_eq
      simpa using this.symm
    have hpos : 0 < u.length := by
      obtain ⟨p, q, a, b, c, hw, _⟩ := hy
      have := congrArg List.length hw
      simp at this
      omega
    set n := u.length with hn
    have hxn : x ≤ n * x := Nat.le_mul_of_pos_left x hpos
    set y' := y.rotate (n * x - x) with hy'
    have hy'l : y'.length = n := by simp [hy', hyl]
    have hyy : y'.rotate x = y := by
      rw [hy', List.rotate_rotate, show n * x - x + x = n * x by omega, ← hyl,
        List.rotate_length_mul]
    have hrec : CReachIn m y' v := by
      apply reachIn_rotate_creachIn x
      rw [hyy]
      exact h
    refine ⟨y', ⟨x % n, Nat.mod_lt _ hpos, ?_⟩, hrec⟩
    have e : y'.rotate (x % n) = y'.rotate x := by
      rw [← hy'l]; exact List.rotate_mod _ _
    rw [List.rotate_mod, e, hyy]
    exact hy

lemma smove_perm {w w' : List ℕ} (h : SMove w w') : List.Perm w w' := by
  obtain ⟨p, q, a, b, _, ⟨rfl, rfl⟩ | ⟨c, rfl, rfl⟩⟩ := h
  · exact List.Perm.append_right _ (List.Perm.append_left _ (List.Perm.swap _ _ _))
  · refine List.Perm.append_right _ (List.Perm.append_left _ ?_)
    rw [List.perm_iff_count]
    intro z
    simp [List.count_cons]
    omega

lemma move_swap_aux (u v : List ℕ) (a b c : ℕ) (hab : a ≠ b) (hc : c = a ∨ c = b) :
    Move (u ++ [a, b, c] ++ v) (u ++ [b, a, c] ++ v) := by
  refine ⟨u, v, a, b, c, rfl, ?_⟩
  rcases hc with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma move_swap_aux' (u v : List ℕ) (a b c : ℕ) (hab : a ≠ b) (hc : c = a ∨ c = b) :
    Move (u ++ [c, a, b] ++ v) (u ++ [c, b, a] ++ v) := by
  refine ⟨u, v, c, a, b, rfl, ?_⟩
  rcases hc with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma move_swap_aux'' (u v : List ℕ) (a b c : ℕ) (hab : a ≠ b) (hc : c = a ∨ c = b) :
    Move (u ++ [a, c, b] ++ v) (u ++ [b, c, a] ++ v) := by
  refine ⟨u, v, a, c, b, rfl, ?_⟩
  rcases hc with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- On a binary word of length at least `3`, every swap at distance `1` or `2` is one move. -/
lemma smove_move {w w' : List ℕ} (hb : Bin w) (hl : 3 ≤ w.length) (h : SMove w w') :
    Move w w' := by
  obtain ⟨p, q, a, b, hab, ⟨rfl, rfl⟩ | ⟨c, rfl, rfl⟩⟩ := h
  · have ha : a ≤ 1 := hb a (by simp)
    have hb' : b ≤ 1 := hb b (by simp)
    rcases q with _ | ⟨c, q'⟩
    · rcases List.eq_nil_or_concat p with rfl | ⟨p', c, rfl⟩
      · simp at hl
      · have hc : c ≤ 1 := hb c (by simp)
        have := move_swap_aux' p' [] a b c hab (by omega)
        simpa using this
    · have hc : c ≤ 1 := hb c (by simp)
      have := move_swap_aux p [] a b c hab (by omega)
      have h2 := move_append this [] q'
      simpa using h2
  · have ha : a ≤ 1 := hb a (by simp)
    have hb' : b ≤ 1 := hb b (by simp)
    have hc : c ≤ 1 := hb c (by simp)
    exact move_swap_aux'' p q a b c hab (by omega)

lemma sreachIn_append : ∀ {m : ℕ} {x y : List ℕ}, SReachIn m x y → ∀ p q : List ℕ,
    SReachIn m (p ++ x ++ q) (p ++ y ++ q)
  | 0, x, y, h, p, q => by
    rw [SReachIn] at h ⊢
    rw [h]
  | m + 1, x, y, ⟨t, ht, h⟩, p, q => by
    refine ⟨p ++ t ++ q, ?_, sreachIn_append h p q⟩
    obtain ⟨p', q', a, b, hab, ⟨rfl, rfl⟩ | ⟨c, rfl, rfl⟩⟩ := ht
    · exact ⟨p ++ p', q' ++ q, a, b, hab, Or.inl ⟨by simp, by simp⟩⟩
    · exact ⟨p ++ p', q' ++ q, a, b, hab, Or.inr ⟨c, by simp, by simp⟩⟩

lemma sreachIn_trans : ∀ {m k : ℕ} {x y z : List ℕ}, SReachIn m x y → SReachIn k y z →
    SReachIn (m + k) x z
  | 0, k, x, y, z, h1, h2 => by
    rw [SReachIn] at h1
    subst h1
    simpa using h2
  | m + 1, k, x, y, z, ⟨t, ht, h1⟩, h2 => by
    rw [show m + 1 + k = (m + k) + 1 by omega]
    exact ⟨t, ht, sreachIn_trans h1 h2⟩

lemma sreachIn_reachIn : ∀ {m : ℕ} {w w' : List ℕ}, Bin w → 3 ≤ w.length →
    SReachIn m w w' → ReachIn m w w'
  | 0, w, w', _, _, h => by
    rw [SReachIn] at h
    exact h
  | m + 1, w, w', hb, hl, ⟨t, ht, h⟩ => by
    have hp := smove_perm ht
    refine ⟨t, smove_move hb hl ht, ?_⟩
    exact sreachIn_reachIn (bin_perm hp hb) (by rw [← hp.length_eq]; exact hl) h

lemma arc_eq (w : List ℕ) (x L : ℕ) (_hx : x < w.length) (hL : L ≤ w.length) :
    arc w x L = ((w.rotate x).take L).count 0 := by
  have hlist : (w.rotate x).take L =
      (List.range L).map (fun j => w.getD ((x + j) % w.length) 1) := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp at h1 h2
      simp [List.getElem_rotate, List.getD_eq_getElem?_getD]
      have : (i + x) % w.length < w.length := Nat.mod_lt _ (by omega)
      rw [Nat.add_comm x i, List.getElem?_eq_getElem this]
      rfl
  rw [hlist, List.count_eq_countP, List.countP_map]
  unfold arc
  congr 1

lemma cdist_le {u w : List ℕ} {m : ℕ} (h : CReachLe m u w) : cdist u w ≤ m := by
  obtain ⟨k, hk, h⟩ := h
  exact le_trans (Nat.sInf_le h) hk

lemma le_cdist {u w : List ℕ} {L : ℕ} (h : ∃ m, CReachIn m u w)
    (hL : ∀ m, CReachIn m u w → L ≤ m) : L ≤ cdist u w :=
  hL _ (Nat.sInf_mem (s := {m | CReachIn m u w}) h)

/-! Group L: the linear swap model. Two rearrangements of a binary word with `a` zeros and `b`
ones are at most `ceil(ab/2)` swaps apart. -/

/-- A swap is undone by the reverse swap. -/
lemma lin_smove_symm {w w' : List ℕ} (h : SMove w w') : SMove w' w := by
  obtain ⟨p, q, a, b, hab, ⟨rfl, rfl⟩ | ⟨c, rfl, rfl⟩⟩ := h
  · exact ⟨p, q, b, a, Ne.symm hab, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨p, q, b, a, Ne.symm hab, Or.inr ⟨c, rfl, rfl⟩⟩

/-- Swap sequences can be run backwards. -/
lemma sreachIn_symm : ∀ {m : ℕ} {x y : List ℕ}, SReachIn m x y → SReachIn m y x
  | 0, x, y, h => by
    have h' : x = y := h
    show y = x
    exact h'.symm
  | m + 1, x, y, ⟨t, ht, h⟩ => by
    have h1 : SReachIn m y t := sreachIn_symm h
    have h2 : SReachIn 1 t x := ⟨x, lin_smove_symm ht, rfl⟩
    exact sreachIn_trans h1 h2

lemma lin_le_mono {m m' : ℕ} {x y : List ℕ} (h : SReachLe m x y) (hm : m ≤ m') :
    SReachLe m' x y := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨k, le_trans hk hm, h⟩

lemma lin_le_symm {m : ℕ} {x y : List ℕ} (h : SReachLe m x y) : SReachLe m y x := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨k, hk, sreachIn_symm h⟩

/-- One jump: the letter `z` moves two places to the right over two copies of `g`. -/
lemma lin_jump (p q : List ℕ) (z g : ℕ) (h : z ≠ g) :
    SMove (p ++ z :: g :: g :: q) (p ++ g :: g :: z :: q) :=
  ⟨p, q, z, g, h, Or.inr ⟨g, by simp, by simp⟩⟩

/-- One step: the letter `z` moves one place to the right over a copy of `g`. -/
lemma lin_step (p q : List ℕ) (z g : ℕ) (h : z ≠ g) :
    SMove (p ++ z :: g :: q) (p ++ g :: z :: q) :=
  ⟨p, q, z, g, h, Or.inl ⟨by simp, by simp⟩⟩

/-- `k` jumps: the letter `z` crosses `2k` copies of `g` in `k` swaps. -/
lemma lin_jumps (z g : ℕ) (h : z ≠ g) : ∀ (k : ℕ) (p q : List ℕ),
    SReachIn k (p ++ z :: (List.replicate (2 * k) g ++ q))
      (p ++ List.replicate (2 * k) g ++ z :: q)
  | 0, p, q => by
    show _ = _
    simp
  | k + 1, p, q => by
    have e : List.replicate (2 * (k + 1)) g = g :: g :: List.replicate (2 * k) g := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
      rfl
    refine ⟨(p ++ [g, g]) ++ z :: (List.replicate (2 * k) g ++ q), ?_, ?_⟩
    · have := lin_jump p (List.replicate (2 * k) g ++ q) z g h
      rw [e]
      simpa using this
    · have := lin_jumps z g h k (p ++ [g, g]) q
      rw [e]
      simpa using this

/-- The peel: the letter `z` followed by `ρ` copies of `g` reaches the end in `ceil(ρ/2)`
swaps, and the other letters keep their order. -/
lemma lin_peel (z g : ℕ) (h : z ≠ g) (p : List ℕ) (ρ : ℕ) :
    SReachIn ((ρ + 1) / 2) (p ++ z :: List.replicate ρ g) (p ++ List.replicate ρ g ++ [z]) := by
  rcases Nat.even_or_odd' ρ with ⟨k, rfl | rfl⟩
  · have := lin_jumps z g h k p []
    rw [show (2 * k + 1) / 2 = k by omega]
    simpa using this
  · have h1 := lin_jumps z g h k p [g]
    have h2 : SReachIn 1 (p ++ List.replicate (2 * k) g ++ [z, g])
        (p ++ (List.replicate (2 * k) g ++ [g]) ++ [z]) := by
      refine ⟨_, ?_, rfl⟩
      have := lin_step (p ++ List.replicate (2 * k) g) [] z g h
      simpa using this
    have h3 := sreachIn_trans h1 h2
    rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, List.replicate_succ']
    exact h3

/-- The last occurrence of a letter. -/
lemma lin_last_split (z : ℕ) : ∀ x : List ℕ, z ∈ x → ∃ p r, x = p ++ z :: r ∧ z ∉ r
  | [], h => absurd h List.not_mem_nil
  | c :: x', h => by
    by_cases hz : z ∈ x'
    · obtain ⟨p, r, rfl, hr⟩ := lin_last_split z x' hz
      exact ⟨c :: p, r, rfl, hr⟩
    · have hzc : z = c := by
        rcases List.mem_cons.1 h with h | h
        · exact h
        · exact absurd h hz
      exact ⟨[], x', by simp [hzc], hz⟩

/-- A binary word without the letter `z` is constant, equal to the other letter. -/
lemma lin_rep {z : ℕ} {r : List ℕ} (hz : z ≤ 1) (hb : Bin r) (hr : z ∉ r) :
    r = List.replicate r.length (1 - z) :=
  List.eq_replicate_iff.2 ⟨rfl, fun v hv => by
    have h1 := hb v hv
    have h2 : v ≠ z := fun e => hr (e ▸ hv)
    omega⟩

lemma lin_count01 : ∀ x : List ℕ, Bin x → x.count 0 + x.count 1 = x.length
  | [], _ => by simp
  | c :: x, hb => by
    have hc : c ≤ 1 := hb c (by simp)
    have ih := lin_count01 x (fun v hv => hb v (by simp [hv]))
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> simp <;> omega

/-- The budget check: if the peel of `x` does not fit, then `ρ ≥ 1` and the peel of `y` fits. -/
lemma lin_arith (B' G ρ σ : ℕ) (hρ : ρ ≤ G) (hσ : σ ≤ B' + 1)
    (h : ¬ ((ρ + 1) / 2 + (B' * G + 1) / 2 ≤ ((B' + 1) * G + 1) / 2)) :
    1 ≤ ρ ∧ (σ + 1) / 2 + ((B' + 1) * (G - 1) + 1) / 2 ≤ ((B' + 1) * G + 1) / 2 := by
  have e1 : (B' + 1) * G = B' * G + G := by ring
  have e2 : 1 ≤ G → (B' + 1) * G = (B' + 1) * (G - 1) + (B' + 1) := by
    intro hG
    obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have hX : B' % 2 = 0 → (B' * G) % 2 = 0 := fun hb =>
    Nat.even_iff.1 (Nat.even_mul.2 (Or.inl (Nat.even_iff.2 hb)))
  have hY : (G - 1) % 2 = 0 → ((B' + 1) * (G - 1)) % 2 = 0 := fun hg =>
    Nat.even_iff.1 (Nat.even_mul.2 (Or.inr (Nat.even_iff.2 hg)))
  omega

/-- One peel step of the induction: if `y` ends in `z` and the last `z` of `x` is followed by
`ρ` copies of the other letter `g`, move it to the end and recurse on the prefixes. -/
lemma lin_route (n : ℕ) (ih : ∀ x y : List ℕ, x.length = n → Bin x → List.Perm x y →
      SReachLe ((x.count 0 * x.count 1 + 1) / 2) x y)
    (p y' : List ℕ) (z g ρ : ℕ) (hzg : z ≠ g)
    (hx : (p ++ z :: List.replicate ρ g).length = n + 1)
    (hb : Bin (p ++ z :: List.replicate ρ g))
    (hxy : List.Perm (p ++ z :: List.replicate ρ g) (y' ++ [z])) :
    SReachLe ((ρ + 1) / 2 + ((p ++ List.replicate ρ g).count 0 *
      (p ++ List.replicate ρ g).count 1 + 1) / 2) (p ++ z :: List.replicate ρ g) (y' ++ [z]) := by
  have h1 := lin_peel z g hzg p ρ
  have hperm : List.Perm (p ++ List.replicate ρ g) y' := by
    have : List.Perm (p ++ List.replicate ρ g ++ [z]) (y' ++ [z]) :=
      (List.perm_append_comm.trans
        (List.perm_middle (l₁ := p) (l₂ := List.replicate ρ g) (a := z)).symm).trans hxy
    exact (List.perm_append_right_iff [z]).1 this
  have hb' : Bin (p ++ List.replicate ρ g) := by
    intro v hv
    apply hb v
    rcases List.mem_append.1 hv with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  obtain ⟨k, hk, h2⟩ := ih (p ++ List.replicate ρ g) y' (by simp at hx ⊢; omega) hb' hperm
  have h3 := sreachIn_append h2 [] [z]
  simp only [List.nil_append] at h3
  exact ⟨(ρ + 1) / 2 + k, by omega, sreachIn_trans h1 h3⟩

/-- The induction on the length. -/
lemma lin_aux (n : ℕ) : ∀ x y : List ℕ, x.length = n → Bin x → List.Perm x y →
    SReachLe ((x.count 0 * x.count 1 + 1) / 2) x y := by
  induction n with
  | zero =>
    intro x y hx _ hxy
    have hx0 : x = [] := List.length_eq_zero_iff.1 hx
    subst hx0
    have hy0 : y = [] := (List.Perm.nil_eq hxy).symm
    subst hy0
    exact ⟨0, Nat.zero_le _, rfl⟩
  | succ n ih =>
    intro x y hx hb hxy
    rcases List.eq_nil_or_concat' y with hy | ⟨y', z, rfl⟩
    · subst hy
      have h0 := hxy.length_eq
      simp only [List.length_nil] at h0
      omega
    have hzx : z ∈ x := hxy.symm.subset (List.mem_append_right _ (List.mem_singleton_self z))
    have hz1 : z ≤ 1 := hb z hzx
    have hzg : z ≠ 1 - z := by omega
    have hc : ∀ w : List ℕ, w.count 0 * w.count 1 = w.count z * w.count (1 - z) := by
      intro w
      rcases (show z = 0 ∨ z = 1 by omega) with h | h <;> subst h <;> simp [Nat.mul_comm]
    obtain ⟨p, r, rfl, hr⟩ := lin_last_split z x hzx
    obtain ⟨ρ, rfl⟩ : ∃ ρ, r = List.replicate ρ (1 - z) :=
      ⟨_, lin_rep hz1 (fun v hv => hb v (List.mem_append_right _ (List.mem_cons_of_mem _ hv))) hr⟩
    have hBx : (p ++ z :: List.replicate ρ (1 - z)).count z = p.count z + 1 := by
      simp [List.count_append, List.count_replicate, hzg.symm]
    have hGx : (p ++ z :: List.replicate ρ (1 - z)).count (1 - z) = p.count (1 - z) + ρ := by
      simp [List.count_append, hzg]
    rw [hc, hBx, hGx]
    by_cases h1 : (ρ + 1) / 2 + (p.count z * (p.count (1 - z) + ρ) + 1) / 2 ≤
        ((p.count z + 1) * (p.count (1 - z) + ρ) + 1) / 2
    · have hR := lin_route n ih p y' z (1 - z) ρ hzg hx hb hxy
      rw [hc] at hR
      have e1 : (p ++ List.replicate ρ (1 - z)).count z = p.count z := by
        simp [List.count_append, List.count_replicate, hzg.symm]
      have e2 : (p ++ List.replicate ρ (1 - z)).count (1 - z) = p.count (1 - z) + ρ := by
        simp [List.count_append]
      rw [e1, e2] at hR
      exact lin_le_mono hR h1
    · obtain ⟨hρ1, -⟩ := lin_arith (p.count z) (p.count (1 - z) + ρ) ρ 0 (by omega) (by omega) h1
      obtain ⟨ρ', rfl⟩ : ∃ ρ', ρ = ρ' + 1 := ⟨ρ - 1, by omega⟩
      have hgx : 1 - z ∈ p ++ z :: List.replicate (ρ' + 1) (1 - z) :=
        List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_replicate.2 ⟨by omega, rfl⟩))
      have hgy : 1 - z ∈ y' ++ [z] := hxy.subset hgx
      have hby : Bin (y' ++ [z]) := bin_perm hxy hb
      obtain ⟨q, s, hqs, hs⟩ := lin_last_split (1 - z) (y' ++ [z]) hgy
      have hzz : 1 - (1 - z) = z := by omega
      obtain ⟨σ, rfl⟩ : ∃ σ, s = List.replicate σ z := by
        refine ⟨s.length, ?_⟩
        have := lin_rep (show 1 - z ≤ 1 by omega) (fun v hv => hby v (by
          rw [hqs]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hv))) hs
        rwa [hzz] at this
      rw [hqs] at hxy hby ⊢
      have hx0 : p ++ z :: List.replicate (ρ' + 1) (1 - z) =
          (p ++ z :: List.replicate ρ' (1 - z)) ++ [1 - z] := by
        rw [List.replicate_succ']
        simp
      have hcz := hxy.count_eq z
      have hcg := hxy.count_eq (1 - z)
      rw [hBx] at hcz
      rw [hGx] at hcg
      rw [hx0] at hxy hx ⊢
      have hR := lin_route n ih q (p ++ z :: List.replicate ρ' (1 - z)) (1 - z) z σ hzg.symm
        (by rw [← hxy.length_eq]; exact hx) hby hxy.symm
      have hR' := lin_le_symm hR
      rw [hc] at hR'
      simp [List.count_append, List.count_replicate, hzg, hzg.symm] at hcz hcg
      have e3 : (q ++ List.replicate σ z).count z = p.count z + 1 := by
        simp [List.count_append]
        omega
      have e4 : (q ++ List.replicate σ z).count (1 - z) = p.count (1 - z) + (ρ' + 1) - 1 := by
        simp [List.count_append, List.count_replicate, hzg]
        omega
      rw [e3, e4] at hR'
      have hσ : σ ≤ p.count z + 1 := by
        simp [List.count_append] at e3
        omega
      obtain ⟨-, h2⟩ :=
        lin_arith (p.count z) (p.count (1 - z) + (ρ' + 1)) (ρ' + 1) σ (by omega) hσ h1
      exact lin_le_mono hR' h2
/-- Two rearrangements of a binary word with `a` zeros and `b` ones are at most `ceil(ab/2)`
swaps apart. -/
theorem lin_all : ∀ x y : List ℕ, Bin x → List.Perm x y →
    SReachLe ((x.count 0 * (x.length - x.count 0) + 1) / 2) x y := by
  intro x y hb hxy
  have e : x.length - x.count 0 = x.count 1 := by
    have := lin_count01 x hb
    omega
  rw [e]
  exact lin_aux x.length x y rfl hb hxy

/-! Group K: a good arc. For two rearrangements `u`, `v` of a binary word there is a cyclic arc
on which they have the same number `a` of zeros, and the two linear budgets fit in `f n l`. -/

/-- The linear core of the budget arithmetic. -/
lemma k_core (a b c d : ℕ) (h1 : 2 * (a * b + c * d) ≤ (a + c) * (b + d) + 1)
    (h2 : 2 * (a * b + c * d) + 1 ≤ (a + c) * (b + d) ∨
      ((a * b) % 2 = 1 → (c * d) % 2 = 1 → ((a + b + c + d) % 4 = 0 ∧ (a + c) % 4 = 2))) :
    (a * b + 1) / 2 + (c * d + 1) / 2 ≤ f (a + b + c + d) (a + c) := by
  have h3 : 2 * (a * b + c * d) + 1 ≤ (a + c) * (b + d) ∨
      ¬((a * b) % 2 = 1 ∧ (c * d) % 2 = 1) ∨ ((a + b + c + d) % 4 = 0 ∧ (a + c) % 4 = 2) := by
    rcases h2 with h2 | h2
    · exact Or.inl h2
    · by_cases hP : (a * b) % 2 = 1 ∧ (c * d) % 2 = 1
      · exact Or.inr (Or.inr (h2 hP.1 hP.2))
      · exact Or.inr (Or.inl hP)
  clear h2
  unfold f
  rw [show a + b + c + d - (a + c) = b + d by omega]
  generalize a * b = P at *
  generalize c * d = Q at *
  generalize (a + c) * (b + d) = T at *
  split_ifs <;> omega

/-- An odd product has odd factors. -/
lemma k_odd2 {x y : ℕ} (h : (x * y) % 2 = 1) : x % 2 = 1 ∧ y % 2 = 1 := by
  have := Nat.odd_mul.mp (Nat.odd_iff.mpr h)
  exact ⟨Nat.odd_iff.mp this.1, Nat.odd_iff.mp this.2⟩

/-- Budget of a half arc, `n` even. -/
lemma k_even_abcd (a b c d : ℕ) (h : a + b = c + d) :
    (a * b + 1) / 2 + (c * d + 1) / 2 ≤ f (a + b + c + d) (a + c) := by
  rcases le_total a c with hac | hac
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hac
    obtain rfl : b = d + k := by omega
    apply k_core
    · nlinarith
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · right
        intro h1 _
        have := k_odd2 h1
        omega
      · left
        nlinarith [Nat.mul_pos hk hk]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hac
    obtain rfl : d = b + k := by omega
    apply k_core
    · nlinarith
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · right
        intro h1 _
        have := k_odd2 h1
        omega
      · left
        nlinarith [Nat.mul_pos hk hk]

/-- Budget of a half arc, `n` odd. -/
lemma k_odd_abcd (a b c d : ℕ) (h : a + b + 1 = c + d) :
    (a * b + 1) / 2 + (c * d + 1) / 2 ≤ f (a + b + c + d) (a + c) := by
  rcases le_or_gt c a with hca | hac
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hca
    obtain rfl : d = b + k + 1 := by omega
    apply k_core
    · nlinarith
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · right
        intro h1 h2
        have := k_odd2 h1
        have := k_odd2 h2
        omega
      · left
        nlinarith [Nat.mul_pos hk hk]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hac
    obtain rfl : b = d + k := by omega
    apply k_core
    · nlinarith
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · right
        intro h1 h2
        have := k_odd2 h1
        have := k_odd2 h2
        omega
      · left
        nlinarith [Nat.mul_pos hk hk]

/-- Budgets of the two arcs next to a jump of the window difference, `n` even. -/
lemma k_jump_abcd (a b c d : ℕ) (h : a + b = c + d) :
    (a * b + 1) / 2 + ((c + 1) * (d + 1) + 1) / 2 ≤ f (a + b + (c + 1) + (d + 1)) (a + (c + 1)) ∨
    ((a + 1) * (b + 1) + 1) / 2 + (c * d + 1) / 2 ≤ f ((a + 1) + (b + 1) + c + d) ((a + 1) + c) := by
  rcases (show c + 2 ≤ a ∨ a = c + 1 ∨ a = c ∨ c = a + 1 ∨ a + 2 ≤ c by omega) with
    h' | h' | h' | h' | h'
  · obtain ⟨k, rfl⟩ : ∃ k, a = c + k + 2 := ⟨a - c - 2, by omega⟩
    obtain rfl : d = b + k + 2 := by omega
    left
    apply k_core
    · nlinarith
    · left
      nlinarith
  · subst h'
    obtain rfl : d = b + 1 := by omega
    by_cases hp : c % 2 = 1 ∨ b % 2 = 0
    · left
      apply k_core
      · nlinarith
      · right
        intro h1 h2
        have := k_odd2 h1
        have := k_odd2 h2
        omega
    · right
      apply k_core
      · nlinarith
      · right
        intro h1 h2
        have := k_odd2 h1
        have := k_odd2 h2
        omega
  · obtain rfl : c = a := by omega
    obtain rfl : d = b := by omega
    left
    apply k_core
    · nlinarith
    · right
      intro h1 h2
      have := k_odd2 h1
      have := k_odd2 h2
      omega
  · subst h'
    obtain rfl : b = d + 1 := by omega
    by_cases hp : a % 2 = 0 ∨ d % 2 = 1
    · left
      apply k_core
      · nlinarith
      · right
        intro h1 h2
        have := k_odd2 h1
        have := k_odd2 h2
        omega
    · right
      apply k_core
      · nlinarith
      · right
        intro h1 h2
        have := k_odd2 h1
        have := k_odd2 h2
        omega
  · obtain ⟨k, rfl⟩ : ∃ k, c = a + k + 2 := ⟨c - a - 2, by omega⟩
    obtain rfl : b = d + k + 2 := by omega
    left
    apply k_core
    · nlinarith
    · left
      nlinarith

/-- Change of variables from `(n, l, a, L)` to the four block lengths. -/
lemma k_conv (a b c d n l L : ℕ) (hL : L = a + b) (hl : l = a + c) (hn : n = a + b + c + d)
    (hg : (a * b + 1) / 2 + (c * d + 1) / 2 ≤ f (a + b + c + d) (a + c)) :
    (a * (L - a) + 1) / 2 + ((l - a) * ((n - L) - (l - a)) + 1) / 2 ≤ f n l := by
  subst hL hl hn
  rw [show a + b - a = b by omega, show a + c - a = c by omega,
    show a + b + c + d - (a + b) - c = d by omega]
  exact hg

/-- Every half arc with the right counts meets the budget. -/
lemma k_win (n l a : ℕ) (hl : l ≤ n) (h1 : a ≤ n / 2) (h2 : a ≤ l) (h3 : n / 2 - a ≤ n - l) :
    (a * (n / 2 - a) + 1) / 2 + ((l - a) * ((n - n / 2) - (l - a)) + 1) / 2 ≤ f n l := by
  obtain ⟨b, hb⟩ : ∃ b, n / 2 = a + b := ⟨n / 2 - a, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, l = a + c := ⟨l - a, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, n = a + b + c + d := ⟨n - (a + b) - c, by omega⟩
  apply k_conv a b c d n l (n / 2) hb hc hd
  by_cases hp : n % 2 = 0
  · exact k_even_abcd a b c d (by omega)
  · exact k_odd_abcd a b c d (by omega)

/-- One of the two arcs next to a jump meets the budget (`n` even). -/
lemma k_jump (n l a : ℕ) (hn : n % 2 = 0) (h4 : 4 ≤ n) (hl : l ≤ n) (h1 : a ≤ n / 2 - 1)
    (h2 : a + 1 ≤ l) (h3 : n / 2 + 1 - (a + 1) ≤ n - l) :
    (a * (n / 2 - 1 - a) + 1) / 2 + ((l - a) * ((n - (n / 2 - 1)) - (l - a)) + 1) / 2 ≤ f n l ∨
    ((a + 1) * (n / 2 + 1 - (a + 1)) + 1) / 2 +
      ((l - (a + 1)) * ((n - (n / 2 + 1)) - (l - (a + 1))) + 1) / 2 ≤ f n l := by
  obtain ⟨β, hβ⟩ : ∃ β, n / 2 - 1 = a + β := ⟨n / 2 - 1 - a, by omega⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, l = a + 1 + γ := ⟨l - a - 1, by omega⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, n = a + β + (γ + 1) + (δ + 1) := ⟨n - (a + β) - (γ + 1) - 1, by omega⟩
  have hs : a + β = γ + δ := by omega
  rcases k_jump_abcd a β γ δ hs with h | h
  · left
    exact k_conv a β (γ + 1) (δ + 1) n l (n / 2 - 1) hβ (by omega) hδ h
  · right
    exact k_conv (a + 1) (β + 1) γ δ n l (n / 2 + 1) (by omega) (by omega) (by omega) h

lemma arc_zero (w : List ℕ) (x : ℕ) : arc w x 0 = 0 := by
  simp [arc]

lemma arc_succ (w : List ℕ) (x L : ℕ) :
    arc w x (L + 1) = arc w x L + arc w (x + L) 1 := by
  simp [arc, List.range_succ, List.countP_append]

/-- Splitting an arc into two consecutive arcs. -/
lemma arc_add (w : List ℕ) (x L1 : ℕ) :
    ∀ L2, arc w x (L1 + L2) = arc w x L1 + arc w (x + L1) L2
  | 0 => by simp [arc_zero]
  | L2 + 1 => by
    rw [← Nat.add_assoc, arc_succ, arc_add w x L1 L2, arc_succ w (x + L1) L2,
      Nat.add_assoc x L1 L2]
    ring

lemma arc_le (w : List ℕ) (x L : ℕ) : arc w x L ≤ L := by
  unfold arc
  exact List.countP_le_length.trans (by simp)

lemma arc_one_le (w : List ℕ) (x : ℕ) : arc w x 1 ≤ 1 :=
  arc_le w x 1

lemma arc_mod (w : List ℕ) (x L : ℕ) : arc w (x % w.length) L = arc w x L := by
  simp [arc, Nat.mod_add_mod]

lemma arc_len_add (w : List ℕ) (x L : ℕ) : arc w (x + w.length) L = arc w x L := by
  rw [← arc_mod, Nat.add_mod_right, arc_mod]

lemma arc_base_aux : ∀ w : List ℕ,
    (List.range w.length).countP (fun j => w.getD j 1 = 0) = w.count 0
  | [] => by simp
  | a :: w => by
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map,
      List.count_cons]
    have ih := arc_base_aux w
    simp only [Function.comp_def, List.getD_cons_succ, List.getD_cons_zero] at *
    rw [ih]
    simp

/-- The full circle holds all the zeros. -/
lemma arc_total (w : List ℕ) (x : ℕ) : arc w x w.length = w.count 0 := by
  have h1 := arc_add w 0 x w.length
  have h2 := arc_add w 0 w.length x
  have h4 := arc_len_add w 0 x
  rw [Nat.add_comm x w.length, h2] at h1
  simp only [Nat.zero_add] at h1 h4
  have h3 : arc w x w.length = arc w 0 w.length := by omega
  rw [h3, ← arc_base_aux w]
  unfold arc
  apply List.countP_congr
  intro j hj
  rw [List.mem_range] at hj
  simp [Nat.mod_eq_of_lt hj]

lemma arc_bounds (w : List ℕ) (n l : ℕ) (hw : w.length = n) (hl : w.count 0 = l) (x L : ℕ)
    (hL : L ≤ n) : arc w x L ≤ L ∧ arc w x L ≤ l ∧ L - arc w x L ≤ n - l := by
  have tot := arc_total w x
  rw [hw, hl] at tot
  have hs := arc_add w x L (n - L)
  rw [show L + (n - L) = n by omega, tot] at hs
  have h1 := arc_le w x L
  have h2 := arc_le w (x + L) (n - L)
  omega

/-- Output of a balanced arc that meets the budget. -/
lemma k_out (n l : ℕ) (hn : 0 < n) (u v : List ℕ) (hu : u.length = n) (hv : v.length = n)
    (hl : u.count 0 = l) (x L a : ℕ) (hL : L ≤ n) (hxu : arc u x L = a) (hxv : arc v x L = a)
    (hg : a ≤ L → a ≤ l → L - a ≤ n - l →
      (a * (L - a) + 1) / 2 + ((l - a) * ((n - L) - (l - a)) + 1) / 2 ≤ f n l) :
    ∃ x L a, x < n ∧ L ≤ n ∧ arc u x L = a ∧ arc v x L = a ∧ a ≤ L ∧ a ≤ l ∧ L - a ≤ n - l ∧
      (a * (L - a) + 1) / 2 + ((l - a) * ((n - L) - (l - a)) + 1) / 2 ≤ f n l := by
  obtain ⟨b1, b2, b3⟩ := arc_bounds u n l hu hl x L hL
  rw [hxu] at b1 b2 b3
  refine ⟨x % n, L, a, Nat.mod_lt _ hn, hL, ?_, ?_, b1, b2, b3, hg b1 b2 b3⟩
  · rw [← hu, arc_mod]
    exact hxu
  · rw [← hv, arc_mod]
    exact hxv

/-- Discrete intermediate value step. -/
lemma k_ivt (p : ℕ → Prop) : ∀ N, p 0 → ¬ p N → ∃ x, p x ∧ ¬ p (x + 1)
  | 0, h0, hN => absurd h0 hN
  | N + 1, h0, hN => by
    by_cases hp : p N
    · exact ⟨N, hp, hN⟩
    · exact k_ivt p N h0 hp

/-- The two half windows at `0` and `n / 2` hold all zeros but at most one. -/
lemma k_halves (w : List ℕ) (n l : ℕ) (hw : w.length = n) (hl : w.count 0 = l) :
    ∃ r, r ≤ n % 2 ∧ arc w 0 (n / 2) + arc w (n / 2) (n / 2) + r = l := by
  have h1 := arc_add w 0 (n / 2) (n / 2)
  have h2 := arc_add w 0 (n / 2 + n / 2) (n % 2)
  have h3 := arc_le w (0 + (n / 2 + n / 2)) (n % 2)
  have tot := arc_total w 0
  rw [hw, hl] at tot
  rw [show n / 2 + n / 2 + n % 2 = n by omega, tot] at h2
  simp only [Nat.zero_add] at h1 h2 h3
  exact ⟨_, h3, by omega⟩

/-- The jump case: the window difference changes sign from `x` to `x + 1`. -/
lemma k_jump_case (n l : ℕ) (hn : 4 ≤ n) (u v : List ℕ) (hu : u.length = n)
    (hv : v.length = n) (hl : u.count 0 = l) (hlv : v.count 0 = l) (hln : l ≤ n)
    (hz : ∀ x, arc u x (n / 2) ≠ arc v x (n / 2)) (x : ℕ)
    (h1 : arc v x (n / 2) < arc u x (n / 2)) (h2 : arc u (x + 1) (n / 2) < arc v (x + 1) (n / 2)) :
    ∃ x L a, x < n ∧ L ≤ n ∧ arc u x L = a ∧ arc v x L = a ∧ a ≤ L ∧ a ≤ l ∧ L - a ≤ n - l ∧
      (a * (L - a) + 1) / 2 + ((l - a) * ((n - L) - (l - a)) + 1) / 2 ≤ f n l := by
  have su := arc_add u x 1 (n / 2)
  have sv := arc_add v x 1 (n / 2)
  have su' := arc_add u x (n / 2) 1
  have sv' := arc_add v x (n / 2) 1
  rw [Nat.add_comm 1 (n / 2)] at su sv
  have e1 := arc_one_le u x
  have e2 := arc_one_le u (x + n / 2)
  have e3 := arc_one_le v x
  have e4 := arc_one_le v (x + n / 2)
  by_cases hpar : n % 2 = 0
  · have cu := arc_add u x 1 (n / 2 - 1)
    have cv := arc_add v x 1 (n / 2 - 1)
    rw [show 1 + (n / 2 - 1) = n / 2 by omega] at cu cv
    have b1 := arc_bounds u n l hu hl (x + 1) (n / 2 - 1) (by omega)
    have b2 := arc_bounds u n l hu hl x (n / 2 + 1) (by omega)
    rcases k_jump n l (arc u (x + 1) (n / 2 - 1)) hpar hn hln b1.1 (by omega) (by omega) with
      hg | hg
    · exact k_out n l (by omega) u v hu hv hl (x + 1) (n / 2 - 1) (arc u (x + 1) (n / 2 - 1))
        (by omega) rfl (by omega) (fun _ _ _ => hg)
    · exact k_out n l (by omega) u v hu hv hl x (n / 2 + 1) (arc u (x + 1) (n / 2 - 1) + 1)
        (by omega) (by omega) (by omega) (fun _ _ _ => hg)
  · have cu := arc_add u x (n / 2 + 1) (n / 2)
    have cv := arc_add v x (n / 2 + 1) (n / 2)
    have tu := arc_total u x
    have tv := arc_total v x
    rw [hu, hl] at tu
    rw [hv, hlv] at tv
    rw [show n / 2 + 1 + n / 2 = n by omega, tu] at cu
    rw [show n / 2 + 1 + n / 2 = n by omega, tv] at cv
    exact (hz (x + (n / 2 + 1)) (by omega)).elim

theorem comb_all (n l : ℕ) (hn : 4 ≤ n) (u v : List ℕ) (hu : u.length = n) (_hb : Bin u)
    (huv : List.Perm u v) (hl : u.count 0 = l) :
    ∃ x L a, x < n ∧ L ≤ n ∧ arc u x L = a ∧ arc v x L = a ∧ a ≤ L ∧ a ≤ l ∧ L - a ≤ n - l ∧
      (a * (L - a) + 1) / 2 + ((l - a) * ((n - L) - (l - a)) + 1) / 2 ≤ f n l := by
  have hv : v.length = n := huv.length_eq.symm.trans hu
  have hlv : v.count 0 = l := (huv.count_eq 0).symm.trans hl
  have hln : l ≤ n := by
    rw [← hl, ← hu]
    exact List.count_le_length
  by_cases hz : ∃ x, arc u x (n / 2) = arc v x (n / 2)
  · obtain ⟨x, hx⟩ := hz
    exact k_out n l (by omega) u v hu hv hl x (n / 2) (arc u x (n / 2)) (by omega) rfl hx.symm
      (k_win n l (arc u x (n / 2)) hln)
  · simp only [not_exists] at hz
    obtain ⟨ru, hru, tu⟩ := k_halves u n l hu hl
    obtain ⟨rv, hrv, tv⟩ := k_halves v n l hv hlv
    rcases lt_or_gt_of_ne (hz 0) with h0 | h0
    · obtain ⟨x, hx1, hx2⟩ := k_ivt (fun x => arc u x (n / 2) < arc v x (n / 2)) (n / 2) h0
        (show ¬ (arc u (n / 2) (n / 2) < arc v (n / 2) (n / 2)) by omega)
      have hx1' : arc u x (n / 2) < arc v x (n / 2) := hx1
      have hx2' : ¬ (arc u (x + 1) (n / 2) < arc v (x + 1) (n / 2)) := hx2
      have h3 := hz (x + 1)
      obtain ⟨y, L, a, h1, h2, h4, h5, rest⟩ := k_jump_case n l hn v u hv hu hlv hl hln
        (fun x h => hz x h.symm) x hx1' (by omega)
      exact ⟨y, L, a, h1, h2, h5, h4, rest⟩
    · obtain ⟨x, hx1, hx2⟩ := k_ivt (fun x => arc v x (n / 2) < arc u x (n / 2)) (n / 2) h0
        (show ¬ (arc v (n / 2) (n / 2) < arc u (n / 2) (n / 2)) by omega)
      have hx1' : arc v x (n / 2) < arc u x (n / 2) := hx1
      have hx2' : ¬ (arc v (x + 1) (n / 2) < arc u (x + 1) (n / 2)) := hx2
      have h3 := hz (x + 1)
      exact k_jump_case n l hn u v hu hv hl hlv hln hz x hx1' (by omega)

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
  rw [vw_arc_sum, vw_arc_sum, hl, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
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

lemma vw_two_swaps (r m r' : List ℕ) (A : Finset ℕ) (x y : ℕ)
    (hA : ∀ t ∈ A, t < r.length) (hxy : y % 2 ≠ x % 2)
    (h1 : ∑ t ∈ A, ((Z m t : ℤ) - Z r t).natAbs ≤
      (A.filter (fun t => t = x + 1 ∨ t + r.length / 2 = x + 1 ∨
        t + r.length / 2 = x + 1 + r.length)).card)
    (h2 : ∑ t ∈ A, ((Z r' t : ℤ) - Z m t).natAbs ≤
      (A.filter (fun t => t = y + 1 ∨ t + r.length / 2 = y + 1 ∨
        t + r.length / 2 = y + 1 + r.length)).card) :
    ∑ t ∈ A, ((Z r' t : ℤ) - Z r t).natAbs ≤ 4 ∧
      (r.length % 4 = 0 → (∀ s ∈ A, ∀ s' ∈ A, s % 2 = s' % 2) →
        ∑ t ∈ A, ((Z r' t : ℤ) - Z r t).natAbs ≤ 2) := by
  have htri : ∑ t ∈ A, ((Z r' t : ℤ) - Z r t).natAbs ≤
      ∑ t ∈ A, ((Z m t : ℤ) - Z r t).natAbs + ∑ t ∈ A, ((Z r' t : ℤ) - Z m t).natAbs := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t _
    have : ((Z r' t : ℤ) - Z r t) = ((Z m t : ℤ) - Z r t) + ((Z r' t : ℤ) - Z m t) := by ring
    rw [this]
    exact Int.natAbs_add_le _ _
  have c1 := vw_card_S_le r.length x A hA
  have c2 := vw_card_S_le r.length y A hA
  refine ⟨by omega, fun h4 hpar => ?_⟩
  rcases Finset.eq_empty_or_nonempty (A.filter (fun t => t = x + 1 ∨ t + r.length / 2 = x + 1 ∨
        t + r.length / 2 = x + 1 + r.length)) with he | ⟨t1, ht1⟩
  · rw [he, Finset.card_empty] at h1
    omega
  · have he : A.filter (fun t => t = y + 1 ∨ t + r.length / 2 = y + 1 ∨
        t + r.length / 2 = y + 1 + r.length) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t ht hS
      rw [Finset.mem_filter] at ht1
      have := hpar t ht t1 ht1.1
      have := ht1.2
      omega
    rw [he, Finset.card_empty] at h2
    omega

lemma vw_move_win (r r' : List ℕ) (hmv : Move r r') (hn : 4 ≤ r.length) (A : Finset ℕ)
    (hA : ∀ t ∈ A, t < r.length) :
    ∑ t ∈ A, ((Z r' t : ℤ) - Z r t).natAbs ≤ 4 ∧
      (r.length % 4 = 0 → (∀ s ∈ A, ∀ s' ∈ A, s % 2 = s' % 2) →
        ∑ t ∈ A, ((Z r' t : ℤ) - Z r t).natAbs ≤ 2) := by
  obtain ⟨u, v, a, b, c, rfl, h | h⟩ := hmv
  · subst h
    have e1 : u ++ [a, b, c] ++ v = u ++ a :: b :: (c :: v) := by simp
    have e2 : u ++ [b, c, a] ++ v = (u ++ [b]) ++ c :: a :: v := by simp
    have e3 : u ++ b :: a :: (c :: v) = (u ++ [b]) ++ a :: c :: v := by simp
    rw [e1] at hA hn ⊢
    rw [e2]
    apply vw_two_swaps _ (u ++ b :: a :: (c :: v)) _ A u.length (u.length + 1) hA
      (by omega)
    · exact vw_swap_win u (c :: v) a b A hA
    · rw [e3]
      have hl : (u ++ a :: b :: c :: v).length = (u ++ [b] ++ a :: c :: v).length := by simp
      have := vw_swap_win (u ++ [b]) v a c A (by rw [← hl]; exact hA)
      rw [← hl] at this
      simpa using this
  · subst h
    have e1 : u ++ [a, b, c] ++ v = (u ++ [a]) ++ b :: c :: v := by simp
    have e2 : u ++ [c, a, b] ++ v = u ++ c :: a :: (b :: v) := by simp
    have e3 : (u ++ [a]) ++ c :: b :: v = u ++ a :: c :: (b :: v) := by simp
    rw [e1] at hA hn ⊢
    rw [e2]
    have hl : (u ++ [a] ++ b :: c :: v).length = (u ++ a :: c :: b :: v).length := by simp
    apply vw_two_swaps _ ((u ++ [a]) ++ c :: b :: v) _ A (u.length + 1) u.length hA
      (by omega)
    · have := vw_swap_win (u ++ [a]) v b c A hA
      simpa using this
    · rw [e3]
      have := vw_swap_win u (b :: v) a c A (by rw [← hl]; exact hA)
      rw [← hl] at this
      exact this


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


theorem V_cmove {u w w' : List ℕ} (h : CMove w w') (_hb : Bin w) (hn : 4 ≤ w.length)
    (hu : u.length = w.length) : V u w' ≤ V u w + 4 := by
  obtain ⟨k, hk, hm⟩ := h
  have hlen : w'.length = w.length := by
    have := (move_perm hm).length_eq
    simpa using this.symm
  have hn0 : 0 < w.length := by omega
  have key : ∑ t ∈ Finset.range w.length, ((Z w' t : ℤ) - Z w t).natAbs ≤ 4 := by
    rw [← vw_sum_rot w.length k hn0 (fun s => ((Z w' s : ℤ) - Z w s).natAbs)]
    have e : ∀ t ∈ Finset.range w.length,
        ((Z w' ((t + k) % w.length) : ℤ) - Z w ((t + k) % w.length)).natAbs =
          ((Z (w'.rotate k) t : ℤ) - Z (w.rotate k) t).natAbs := by
      intro t _
      rw [vw_Z_rotate w k t hn0, vw_Z_rotate w' k t (by omega), hlen]
    rw [Finset.sum_congr rfl e]
    exact (vw_move_win _ _ hm (by simpa using hn) _ (by intro t ht; simpa using ht)).1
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

theorem Ve_cmove {u w w' : List ℕ} (h : CMove w w') (_hb : Bin w) (hn : 4 ≤ w.length)
    (h4 : w.length % 4 = 0) (_hu : u.length = w.length) : Ve u w' ≤ Ve u w + 2 := by
  obtain ⟨k, hk, hm⟩ := h
  have hlen : w'.length = w.length := by
    have := (move_perm hm).length_eq
    simpa using this.symm
  have hn0 : 0 < w.length := by omega
  have key : ∑ t ∈ (Finset.range w.length).filter (fun t => t % 2 = 0),
      ((Z w' t : ℤ) - Z w t).natAbs ≤ 2 := by
    rw [Finset.sum_filter]
    rw [← vw_sum_rot w.length k hn0
      (fun s => if s % 2 = 0 then ((Z w' s : ℤ) - Z w s).natAbs else 0)]
    have e : ∀ t ∈ Finset.range w.length,
        (if (t + k) % w.length % 2 = 0 then
          ((Z w' ((t + k) % w.length) : ℤ) - Z w ((t + k) % w.length)).natAbs else 0) =
          if (t + k) % 2 = 0 then ((Z (w'.rotate k) t : ℤ) - Z (w.rotate k) t).natAbs
          else 0 := by
      intro t _
      rw [Nat.mod_mod_of_dvd _ (by omega : 2 ∣ w.length), vw_Z_rotate w k t hn0,
        vw_Z_rotate w' k t (by omega), hlen]
    rw [Finset.sum_congr rfl e, ← Finset.sum_filter]
    refine (vw_move_win _ _ hm (by simpa using hn) _ ?_).2 (by simpa using h4) ?_
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_range] at ht
      simpa using ht.1
    · intro s hs s' hs'
      rw [Finset.mem_filter] at hs hs'
      omega
  unfold Ve
  rw [hlen]
  calc _ ≤ ∑ t ∈ (Finset.range w.length).filter (fun t => t % 2 = 0),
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

lemma vw_V_even_hi (n l : ℕ) (he : n % 2 = 0) (hl : n / 2 < l) (hln : l ≤ n) :
    l * (n - l) ≤ V (start n l) (wstar n l) := by
  rw [vw_V_eq_sum n l hln]
  rw [show Finset.range n = Finset.range ((l - n / 2) + (n - l) + (l - n / 2) + (n - l)) by
    congr 1; omega]
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have e1 : ∀ r ∈ Finset.range (l - n / 2),
      ((Z (wstar n l) r : ℤ) - Z (start n l) r).natAbs =
      n - l := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [vw_F_of n l _ (n / 2) (l - n / 2)]
    · omega
    · rw [vw_Zs_eq n l _ hln (by omega)]
      omega
    · rw [vw_Zw_eq2 n l _ hln (by omega)]
      split_ifs <;> omega
  have e2 : ∀ r ∈ Finset.range (n - l),
      ((Z (wstar n l) ((l - n / 2) + r) : ℤ) -
        Z (start n l) ((l - n / 2) + r)).natAbs =
      (2 * (r : ℤ) - (((n - l : ℕ) : ℤ) : ℤ)).natAbs := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [vw_F_of n l _ (n / 2 - r) (l - n / 2 + r)]
    · omega
    · rw [vw_Zs_eq n l _ hln (by omega)]
      omega
    · rw [vw_Zw_eq2 n l _ hln (by omega)]
      split_ifs <;> omega
  have e3 : ∀ r ∈ Finset.range (l - n / 2),
      ((Z (wstar n l) ((l - n / 2) + (n - l) + r) : ℤ) -
        Z (start n l) ((l - n / 2) + (n - l) + r)).natAbs =
      n - l := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [vw_F_of n l _ (l - n / 2) (n / 2)]
    · omega
    · rw [vw_Zs_eq n l _ hln (by omega)]
      omega
    · rw [vw_Zw_eq2 n l _ hln (by omega)]
      split_ifs <;> omega
  have e4 : ∀ r ∈ Finset.range (n - l),
      ((Z (wstar n l) ((l - n / 2) + (n - l) + (l - n / 2) + r) : ℤ) -
        Z (start n l) ((l - n / 2) + (n - l) + (l - n / 2) + r)).natAbs =
      (2 * (r : ℤ) - (((n - l : ℕ) : ℤ) : ℤ)).natAbs := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [vw_F_of n l _ (l + r - n / 2) (n / 2 - r)]
    · omega
    · rw [vw_Zs_eq n l _ hln (by omega)]
      omega
    · rw [vw_Zw_eq2 n l _ hln (by omega)]
      split_ifs <;> omega
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3,
    Finset.sum_congr rfl e4]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hT := (vw_T_bound (n - l)).1
  obtain ⟨e, he1⟩ : ∃ e, l - n / 2 = e := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, n - l = k := ⟨_, rfl⟩
  have hl' : l = k + 2 * e := by omega
  rw [hk] at hT
  rw [he1, hk, hl']
  have : (k + 2 * e) * k = k * k + 2 * (e * k) := by ring
  omega

lemma vw_V_odd_lo (n l : ℕ) (ho : n % 2 = 1) (hl : l ≤ n / 2) :
    l * (n - l) ≤ V (start n l) (wstar n l) := by
  have hln : l ≤ n := by omega
  rw [vw_V_eq_sum n l hln]
  rw [show Finset.range n = Finset.range (l + (n / 2 + 1 - l) + l + (n / 2 - l)) by
    congr 1; omega]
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
  have e2 : ∀ r ∈ Finset.range (n / 2 + 1 - l),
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
      ((Z (wstar n l) (l + (n / 2 + 1 - l) + r) : ℤ) -
        Z (start n l) (l + (n / 2 + 1 - l) + r)).natAbs =
      (2 * (r : ℤ) + 1 - (l : ℤ)).natAbs := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [vw_F_of n l _ (r) (l - (r + 1))]
    · omega
    · rw [vw_Zs_eq n l _ hln (by omega)]
      omega
    · rw [vw_Zw_eq2 n l _ hln (by omega)]
      split_ifs <;> omega
  have e4 : ∀ r ∈ Finset.range (n / 2 - l),
      ((Z (wstar n l) (l + (n / 2 + 1 - l) + l + r) : ℤ) -
        Z (start n l) (l + (n / 2 + 1 - l) + l + r)).natAbs =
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
  have hT := vw_T_bound l
  obtain ⟨d, hd⟩ : ∃ d, n / 2 = l + d := ⟨n / 2 - l, by omega⟩
  rw [show n - l = l + 2 * d + 1 by omega, show n / 2 + 1 - l = d + 1 by omega,
    show n / 2 - l = d by omega]
  have : l % 2 ≤ 1 := by omega
  nlinarith [hT.1, hT.2]

lemma vw_V_odd_hi (n l : ℕ) (ho : n % 2 = 1) (hl : n / 2 < l) (hln : l < n) :
    l * (n - l) ≤ V (start n l) (wstar n l) := by
  have hln' : l ≤ n := hln.le
  rw [vw_V_eq_sum n l hln']
  rw [show Finset.range n =
    Finset.range ((l - n / 2) + (n - l - 1) + 1 + (l - n / 2) + (n - l - 1)) by
    congr 1; omega]
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_range_one]
  have e1 : ∀ r ∈ Finset.range (l - n / 2),
      ((Z (wstar n l) r : ℤ) - Z (start n l) r).natAbs =
      n - l := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [vw_F_of n l _ (n / 2) (l - n / 2 - 1)]
    · omega
    · rw [vw_Zs_eq n l _ hln' (by omega)]
      omega
    · rw [vw_Zw_eq2 n l _ hln' (by omega)]
      split_ifs <;> omega
  have e2 : ∀ r ∈ Finset.range (n - l - 1),
      ((Z (wstar n l) ((l - n / 2) + r) : ℤ) -
        Z (start n l) ((l - n / 2) + r)).natAbs =
      (2 * (r : ℤ) - (((n - l - 1 : ℕ) : ℤ) : ℤ)).natAbs := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [vw_F_of n l _ (n / 2 - r) (l - n / 2 + r)]
    · omega
    · rw [vw_Zs_eq n l _ hln' (by omega)]
      omega
    · rw [vw_Zw_eq2 n l _ hln' (by omega)]
      split_ifs <;> omega
  have e0 : ((Z (wstar n l) ((l - n / 2) + (n - l - 1) + 0) : ℤ) -
      Z (start n l) ((l - n / 2) + (n - l - 1) + 0)).natAbs =
      n - l - 1 := by
    rw [vw_F_of n l _ (l - n / 2) (n / 2)]
    · omega
    · rw [vw_Zs_eq n l _ hln' (by omega)]
      omega
    · rw [vw_Zw_eq2 n l _ hln' (by omega)]
      split_ifs <;> omega
  have e3 : ∀ r ∈ Finset.range (l - n / 2),
      ((Z (wstar n l) ((l - n / 2) + (n - l - 1) + 1 + r) : ℤ) -
        Z (start n l) ((l - n / 2) + (n - l - 1) + 1 + r)).natAbs =
      n - l := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [vw_F_of n l _ (l - n / 2 - 1) (n / 2)]
    · omega
    · rw [vw_Zs_eq n l _ hln' (by omega)]
      omega
    · rw [vw_Zw_eq2 n l _ hln' (by omega)]
      split_ifs <;> omega
  have e4 : ∀ r ∈ Finset.range (n - l - 1),
      ((Z (wstar n l) ((l - n / 2) + (n - l - 1) + 1 + (l - n / 2) + r) : ℤ) -
        Z (start n l) ((l - n / 2) + (n - l - 1) + 1 + (l - n / 2) + r)).natAbs =
      (2 * (r : ℤ) + 1 - (((n - l - 1 : ℕ) : ℤ) : ℤ)).natAbs := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [vw_F_of n l _ (l - n / 2 + r) (n / 2 - 1 - r)]
    · omega
    · rw [vw_Zs_eq n l _ hln' (by omega)]
      omega
    · rw [vw_Zw_eq2 n l _ hln' (by omega)]
      split_ifs <;> omega
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, e0, Finset.sum_congr rfl e3,
    Finset.sum_congr rfl e4]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hT := vw_T_bound (n - l - 1)
  obtain ⟨e, he1⟩ : ∃ e, l - n / 2 = e := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, n - l - 1 = k := ⟨_, rfl⟩
  have hl' : l = k + 2 * e := by omega
  have hm : n - l = k + 1 := by omega
  rw [hk] at hT
  rw [he1, hk, hm, hl']
  have : (k + 2 * e) * (k + 1) = k * k + k + 2 * (e * k) + 2 * e := by ring
  have : e * (k + 1) = e * k + e := by ring
  omega

theorem V_star (n l : ℕ) (hn : 4 ≤ n) (hl : l ≤ n) :
    l * (n - l) ≤ V (start n l) (wstar n l) := by
  by_cases he : n % 2 = 0
  · by_cases hlh : l ≤ n / 2
    · exact vw_V_even_lo n l he hlh
    · exact vw_V_even_hi n l he (by omega) hl
  · by_cases hlh : l ≤ n / 2
    · exact vw_V_odd_lo n l (by omega) hlh
    · by_cases hln : l = n
      · subst hln
        simp
      · exact vw_V_odd_hi n l (by omega) (by omega) (by omega)


lemma vw_sum_even (N : ℕ) (G : ℕ → ℕ) :
    ∑ t ∈ (Finset.range (2 * N)).filter (fun t => t % 2 = 0), G t =
      ∑ i ∈ Finset.range N, G (2 * i) := by
  rw [Finset.sum_filter]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, if_pos (by omega), if_neg (by omega)]
    simp

lemma vw_Ve_eq_sum (n l : ℕ) (hl : l ≤ n) (he : n % 2 = 0) : Ve (start n l) (wstar n l) =
    ∑ i ∈ Finset.range (n / 2),
      ((Z (wstar n l) (2 * i) : ℤ) - Z (start n l) (2 * i)).natAbs := by
  unfold Ve wstar
  rw [List.length_rotate, vw_start_length n l hl]
  have := vw_sum_even (n / 2)
    (fun t => ((Z ((start n l).rotate (n - n / 2)) t : ℤ) - Z (start n l) t).natAbs)
  rw [show 2 * (n / 2) = n by omega] at this
  exact this

lemma vw_Ve_lo (n l : ℕ) (h4 : n % 4 = 0) (h2 : l % 4 = 2) (hl : l ≤ n / 2) :
    l * (n - l) / 2 + 2 ≤ Ve (start n l) (wstar n l) := by
  have hln : l ≤ n := by omega
  rw [vw_Ve_eq_sum n l hln (by omega)]
  rw [show Finset.range (n / 2) =
    Finset.range (l / 2 + (n / 4 - l / 2) + l / 2 + (n / 4 - l / 2)) by congr 1; omega]
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have e1 : ∀ r ∈ Finset.range (l / 2),
      ((Z (wstar n l) (2 * r) : ℤ) -
        Z (start n l) (2 * r)).natAbs =
      2 * (2 * (r : ℤ) - (((l / 2 : ℕ) : ℤ) : ℤ)).natAbs := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [vw_F_of n l _ (l - 2 * r) (2 * r)]
    · omega
    · rw [vw_Zs_eq n l _ hln (by omega)]
      omega
    · rw [vw_Zw_eq2 n l _ hln (by omega)]
      split_ifs <;> omega
  have e2 : ∀ r ∈ Finset.range (n / 4 - l / 2),
      ((Z (wstar n l) (2 * (l / 2 + r)) : ℤ) -
        Z (start n l) (2 * (l / 2 + r))).natAbs =
      l := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [vw_F_of n l _ (0) (l)]
    · omega
    · rw [vw_Zs_eq n l _ hln (by omega)]
      omega
    · rw [vw_Zw_eq2 n l _ hln (by omega)]
      split_ifs <;> omega
  have e3 : ∀ r ∈ Finset.range (l / 2),
      ((Z (wstar n l) (2 * (l / 2 + (n / 4 - l / 2) + r)) : ℤ) -
        Z (start n l) (2 * (l / 2 + (n / 4 - l / 2) + r))).natAbs =
      2 * (2 * (r : ℤ) - (((l / 2 : ℕ) : ℤ) : ℤ)).natAbs := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [vw_F_of n l _ (2 * r) (l - 2 * r)]
    · omega
    · rw [vw_Zs_eq n l _ hln (by omega)]
      omega
    · rw [vw_Zw_eq2 n l _ hln (by omega)]
      split_ifs <;> omega
  have e4 : ∀ r ∈ Finset.range (n / 4 - l / 2),
      ((Z (wstar n l) (2 * (l / 2 + (n / 4 - l / 2) + l / 2 + r)) : ℤ) -
        Z (start n l) (2 * (l / 2 + (n / 4 - l / 2) + l / 2 + r))).natAbs =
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
    Finset.sum_congr rfl e4, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hT := (vw_T_bound (l / 2)).1
  obtain ⟨a, d, ha, hd⟩ : ∃ a d, l / 2 = a ∧ n / 4 = a + d :=
    ⟨_, n / 4 - l / 2, rfl, by omega⟩
  rw [ha] at hT ⊢
  rw [show n / 4 - a = d by omega, show l = 2 * a by omega,
    show n - 2 * a = 2 * a + 4 * d by omega,
    show 2 * a * (2 * a + 4 * d) = 2 * (2 * a * a + 4 * a * d) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]
  have : a % 2 = 1 := by omega
  nlinarith

lemma vw_Ve_hi (n l : ℕ) (h4 : n % 4 = 0) (h2 : l % 4 = 2) (hl : n / 2 < l) (hln : l ≤ n) :
    l * (n - l) / 2 + 2 ≤ Ve (start n l) (wstar n l) := by
  rw [vw_Ve_eq_sum n l hln (by omega)]
  rw [show Finset.range (n / 2) =
    Finset.range ((l / 2 - n / 4) + (n - l) / 2 + (l / 2 - n / 4) + (n - l) / 2) by congr 1; omega]
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have e1 : ∀ r ∈ Finset.range (l / 2 - n / 4),
      ((Z (wstar n l) (2 * r) : ℤ) -
        Z (start n l) (2 * r)).natAbs =
      n - l := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [vw_F_of n l _ (n / 2) (l - n / 2)]
    · omega
    · rw [vw_Zs_eq n l _ hln (by omega)]
      omega
    · rw [vw_Zw_eq2 n l _ hln (by omega)]
      split_ifs <;> omega
  have e2 : ∀ r ∈ Finset.range ((n - l) / 2),
      ((Z (wstar n l) (2 * ((l / 2 - n / 4) + r)) : ℤ) -
        Z (start n l) (2 * ((l / 2 - n / 4) + r))).natAbs =
      2 * (2 * (r : ℤ) - ((((n - l) / 2 : ℕ) : ℤ) : ℤ)).natAbs := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [vw_F_of n l _ (n / 2 - 2 * r) (l - n / 2 + 2 * r)]
    · omega
    · rw [vw_Zs_eq n l _ hln (by omega)]
      omega
    · rw [vw_Zw_eq2 n l _ hln (by omega)]
      split_ifs <;> omega
  have e3 : ∀ r ∈ Finset.range (l / 2 - n / 4),
      ((Z (wstar n l) (2 * ((l / 2 - n / 4) + (n - l) / 2 + r)) : ℤ) -
        Z (start n l) (2 * ((l / 2 - n / 4) + (n - l) / 2 + r))).natAbs =
      n - l := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [vw_F_of n l _ (l - n / 2) (n / 2)]
    · omega
    · rw [vw_Zs_eq n l _ hln (by omega)]
      omega
    · rw [vw_Zw_eq2 n l _ hln (by omega)]
      split_ifs <;> omega
  have e4 : ∀ r ∈ Finset.range ((n - l) / 2),
      ((Z (wstar n l) (2 * ((l / 2 - n / 4) + (n - l) / 2 + (l / 2 - n / 4) + r)) : ℤ) -
        Z (start n l) (2 * ((l / 2 - n / 4) + (n - l) / 2 + (l / 2 - n / 4) + r))).natAbs =
      2 * (2 * (r : ℤ) - ((((n - l) / 2 : ℕ) : ℤ) : ℤ)).natAbs := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [vw_F_of n l _ (l + 2 * r - n / 2) (n / 2 - 2 * r)]
    · omega
    · rw [vw_Zs_eq n l _ hln (by omega)]
      omega
    · rw [vw_Zw_eq2 n l _ hln (by omega)]
      split_ifs <;> omega
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3,
    Finset.sum_congr rfl e4, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hT := (vw_T_bound ((n - l) / 2)).1
  obtain ⟨b, e, hb, he⟩ : ∃ b e, (n - l) / 2 = b ∧ l / 2 - n / 4 = e := ⟨_, _, rfl, rfl⟩
  rw [hb] at hT ⊢
  rw [he, show n - l = 2 * b by omega, show l = 2 * b + 4 * e by omega,
    show (2 * b + 4 * e) * (2 * b) = 2 * (2 * b * b + 4 * b * e) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]
  have : b % 2 = 1 := by omega
  nlinarith

theorem Ve_star (n l : ℕ) (_hn : 4 ≤ n) (hl : l ≤ n) (h4 : n % 4 = 0) (h2 : l % 4 = 2) :
    l * (n - l) / 2 + 2 ≤ Ve (start n l) (wstar n l) := by
  by_cases hlh : l ≤ n / 2
  · exact vw_Ve_lo n l h4 h2 hlh
  · exact vw_Ve_hi n l h4 h2 (by omega) hl

lemma vw_bin_start (n l : ℕ) : Bin (start n l) := by
  intro x hx
  unfold start at hx
  rw [List.mem_append, List.mem_replicate, List.mem_replicate] at hx
  omega

theorem lower (n l : ℕ) (hn : 4 ≤ n) (hl : l ≤ n) :
    ∀ m, CReachIn m (start n l) (wstar n l) → f n l ≤ m := by
  intro m hm
  have key : ∀ m x, CReachIn m x (wstar n l) → List.Perm x (start n l) →
      V (start n l) (wstar n l) ≤ V (start n l) x + 4 * m ∧
        (n % 4 = 0 → Ve (start n l) (wstar n l) ≤ Ve (start n l) x + 2 * m) := by
    intro m
    induction m with
    | zero =>
      intro x hx _
      rw [show x = wstar n l from hx]
      simp
    | succ m ih =>
      intro x hx hp
      obtain ⟨z, hxz, hz⟩ := hx
      have hpz : List.Perm z (start n l) := (cmove_perm hxz).symm.trans hp
      have hbx : Bin x := bin_perm hp.symm (vw_bin_start n l)
      have hlx : x.length = n := by rw [hp.length_eq, vw_start_length n l hl]
      obtain ⟨h1, h2⟩ := ih z hz hpz
      have hv := V_cmove (u := start n l) hxz hbx (by omega) (by rw [vw_start_length n l hl, hlx])
      refine ⟨by omega, fun h4 => ?_⟩
      have hve := Ve_cmove (u := start n l) hxz hbx (by omega) (by omega)
        (by rw [vw_start_length n l hl, hlx])
      have := h2 h4
      omega
  obtain ⟨h1, h2⟩ := key m _ hm (List.Perm.refl _)
  have V0 : V (start n l) (start n l) = 0 := by simp [V]
  have Ve0 : Ve (start n l) (start n l) = 0 := by simp [Ve]
  have hV := V_star n l hn hl
  unfold f
  split_ifs with hc
  · have hVe := Ve_star n l hn hl hc.1 hc.2
    have h3 := h2 hc.1
    have hmod : l * (n - l) % 4 = 0 := by
      rw [Nat.mul_mod, hc.2, show (n - l) % 4 = 2 by omega]
    generalize l * (n - l) = P at *
    omega
  · generalize l * (n - l) = P at *
    omega

/-! Group D: assembly. -/

lemma bin_count_one : ∀ {w : List ℕ}, Bin w → w.count 1 = w.length - w.count 0
  | [], _ => by simp
  | a :: t, hb => by
    have ht : Bin t := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    have ha : a ≤ 1 := hb a (by simp)
    have ih := bin_count_one ht
    have hle : t.count 0 ≤ t.length := List.count_le_length
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · simp
      omega
    · simp
      omega

lemma bin_perm_of_count {x y : List ℕ} (hx : Bin x) (hy : Bin y) (hc : x.count 0 = y.count 0)
    (hl : x.length = y.length) : List.Perm x y := by
  rw [List.perm_iff_count]
  intro z
  have h1 := bin_count_one hx
  have h2 := bin_count_one hy
  by_cases hz0 : z = 0
  · subst hz0; exact hc
  by_cases hz1 : z = 1
  · subst hz1; omega
  · have e1 : x.count z = 0 := List.count_eq_zero.2 (fun h => by
      have := hx z h; omega)
    have e2 : y.count z = 0 := List.count_eq_zero.2 (fun h => by
      have := hy z h; omega)
    rw [e1, e2]

lemma start_length (n l : ℕ) (hl : l ≤ n) : (start n l).length = n := by
  simp [start]; omega

lemma start_bin (n l : ℕ) : Bin (start n l) := by
  intro x hx
  simp [start] at hx
  rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

lemma start_count (n l : ℕ) : (start n l).count 0 = l := by
  simp [start, List.count_replicate]

lemma sreachLe_append {m1 m2 : ℕ} {x1 y1 x2 y2 : List ℕ} (h1 : SReachLe m1 x1 y1)
    (h2 : SReachLe m2 x2 y2) : ∃ k, k ≤ m1 + m2 ∧ SReachIn k (x1 ++ x2) (y1 ++ y2) := by
  obtain ⟨k1, hk1, h1⟩ := h1
  obtain ⟨k2, hk2, h2⟩ := h2
  refine ⟨k1 + k2, by omega, sreachIn_trans (sreachIn_append h1 [] x2) ?_⟩
  simpa using sreachIn_append h2 y1 []

theorem upper_all (n l : ℕ) (hn : 4 ≤ n) (hl : l ≤ n) (u v : List ℕ)
    (hu : List.Perm u (start n l)) (hv : List.Perm v (start n l)) : CReachLe (f n l) u v := by
  have hun : u.length = n := by rw [hu.length_eq, start_length n l hl]
  have hvn : v.length = n := by rw [hv.length_eq, start_length n l hl]
  have hbu : Bin u := bin_perm hu.symm (start_bin n l)
  have hbv : Bin v := bin_perm hv.symm (start_bin n l)
  have huv : List.Perm u v := hu.trans hv.symm
  have hcu : u.count 0 = l := by rw [hu.count_eq, start_count]
  obtain ⟨x, L, a, hx, hL, hau, hav, haL, hal, hLa, hbud⟩ := comb_all n l hn u v hun hbu huv hcu
  have hu' : (u.rotate x).length = n := by simp [hun]
  have hv' : (v.rotate x).length = n := by simp [hvn]
  have hbu' : Bin (u.rotate x) := bin_perm (List.rotate_perm u x).symm hbu
  have hbv' : Bin (v.rotate x) := bin_perm (List.rotate_perm v x).symm hbv
  have hcu' : (u.rotate x).count 0 = l := by rw [(List.rotate_perm u x).count_eq, hcu]
  have hcv' : (v.rotate x).count 0 = l := by
    rw [(List.rotate_perm v x).count_eq, ← huv.count_eq, hcu]
  have t1 : ((u.rotate x).take L).count 0 = a := by
    rw [← arc_eq u x L (by omega) (by omega)]; exact hau
  have t2 : ((v.rotate x).take L).count 0 = a := by
    rw [← arc_eq v x L (by omega) (by omega)]; exact hav
  have d1 : ((u.rotate x).drop L).count 0 = l - a := by
    have := @List.count_append _ _ 0 ((u.rotate x).take L) ((u.rotate x).drop L)
    rw [List.take_append_drop] at this
    omega
  have d2 : ((v.rotate x).drop L).count 0 = l - a := by
    have := @List.count_append _ _ 0 ((v.rotate x).take L) ((v.rotate x).drop L)
    rw [List.take_append_drop] at this
    omega
  have btu : Bin ((u.rotate x).take L) := fun z hz => hbu' z (List.mem_of_mem_take hz)
  have btv : Bin ((v.rotate x).take L) := fun z hz => hbv' z (List.mem_of_mem_take hz)
  have bdu : Bin ((u.rotate x).drop L) := fun z hz => hbu' z (List.mem_of_mem_drop hz)
  have bdv : Bin ((v.rotate x).drop L) := fun z hz => hbv' z (List.mem_of_mem_drop hz)
  have p1 : List.Perm ((u.rotate x).take L) ((v.rotate x).take L) :=
    bin_perm_of_count btu btv (by rw [t1, t2]) (by simp [hu', hv'])
  have p2 : List.Perm ((u.rotate x).drop L) ((v.rotate x).drop L) :=
    bin_perm_of_count bdu bdv (by rw [d1, d2]) (by simp [hu', hv'])
  have s1 := lin_all _ _ btu p1
  have s2 := lin_all _ _ bdu p2
  have e1 : ((u.rotate x).take L).length = L := by simp [hu']; omega
  have e2 : ((u.rotate x).drop L).length = n - L := by simp [hu']
  rw [t1, e1] at s1
  rw [d1, e2] at s2
  obtain ⟨k, hk, hs⟩ := sreachLe_append s1 s2
  rw [List.take_append_drop, List.take_append_drop] at hs
  have hr := sreachIn_reachIn hbu' (by omega) hs
  exact ⟨k, by omega, reachIn_rotate_creachIn x hr⟩

lemma wstar_perm (n l : ℕ) : List.Perm (wstar n l) (start n l) :=
  List.rotate_perm _ _

lemma cdist_star (n l : ℕ) (hn : 4 ≤ n) (hl : l ≤ n) : cdist (start n l) (wstar n l) = f n l := by
  have hup := upper_all n l hn hl (start n l) (wstar n l) (List.Perm.refl _) (wstar_perm n l)
  apply le_antisymm (cdist_le hup)
  obtain ⟨k, _, hk⟩ := hup
  exact le_cdist ⟨k, hk⟩ (lower n l hn hl)

lemma cdist_bound (n l : ℕ) (hn : 4 ≤ n) (hl : l ≤ n) (u w : List ℕ)
    (hu : List.Perm u (start n l)) (hw : List.Perm w (start n l)) : cdist u w ≤ f n l :=
  cdist_le (upper_all n l hn hl u w hu hw)

/-- Conjecture 24 of arXiv 2603.22195 (CayleyPy): for `k = 3`, inverse closed, the eccentricity of
the central state `0^l 1^(n-l)` is `ceil(l(n-l)/4) + [n = 0 mod 4, l = 2 mod 4]`. -/
theorem conjecture24 (n l : ℕ) (hn : 4 ≤ n) (hl : l ≤ n) : ecc n l = f n l := by
  unfold ecc
  apply le_antisymm
  · apply csSup_le (⟨cdist (start n l) (start n l), start n l, List.Perm.refl _, rfl⟩ : Set.Nonempty {k | ∃ w, List.Perm w (start n l) ∧ cdist (start n l) w = k})
    rintro k ⟨w, hw, rfl⟩
    exact cdist_bound n l hn hl _ _ (List.Perm.refl _) hw
  · have hmem : f n l ∈ {k | ∃ w, List.Perm w (start n l) ∧ cdist (start n l) w = k} :=
      ⟨wstar n l, wstar_perm n l, cdist_star n l hn hl⟩
    refine le_csSup ⟨f n l, ?_⟩ hmem
    rintro k ⟨w, hw, rfl⟩
    exact cdist_bound n l hn hl _ _ (List.Perm.refl _) hw

/-- The same value is the diameter of the graph (the largest distance over all pairs). -/
theorem diam_eq (n l : ℕ) (hn : 4 ≤ n) (hl : l ≤ n) : diam n l = f n l := by
  unfold diam
  apply le_antisymm
  · apply csSup_le (⟨cdist (start n l) (start n l), start n l, start n l, List.Perm.refl _, List.Perm.refl _, rfl⟩ : Set.Nonempty {k | ∃ u w, List.Perm u (start n l) ∧ List.Perm w (start n l) ∧ cdist u w = k})
    rintro k ⟨u, w, hu, hw, rfl⟩
    exact cdist_bound n l hn hl _ _ hu hw
  · have hmem : f n l ∈ {k | ∃ u w, List.Perm u (start n l) ∧ List.Perm w (start n l) ∧
        cdist u w = k} :=
      ⟨start n l, wstar n l, List.Perm.refl _, wstar_perm n l, cdist_star n l hn hl⟩
    refine le_csSup ⟨f n l, ?_⟩ hmem
    rintro k ⟨u, w, hu, hw, rfl⟩
    exact cdist_bound n l hn hl _ _ hu hw

end CayleyPy4Wrapped
