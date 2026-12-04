import Mathlib

/-!
Directed consecutive 3-cycles on binary words: the exact distance and God's number.

Claims (from the arXiv TeX sources; markup simplified).
* arXiv 2509.19162, Table 5 (Schreier coset graphs), row `(i,i+1,i+2)`, coset `Bin`, column
  God's number, the cell `$1/8n^2+I(\%4)$\ding{117}`. Legend: the black diamond marks a
  conjecture obtained by the CayleyPy project, and `$+I$ -- some quasi-polynomial typically of
  zero degree`. `Bin` is `S_n/(S_{floor(n/2)} x S_{n-floor(n/2)})`: binary vectors with
  `floor(n/2)` zeros. The legend of the Schreier table calls God's number the largest distance
  to some selected node, the initial state with the zeros first and then the ones; CayleyPy computes
  it as the number of breadth-first layers from that state minus one. The file proves both readings
  (distance from the start and, below, distance to the start).
* arXiv 2603.22195, Conjecture 13 (coset `S_n/(S_{floor(n/2)} x S_{n-floor(n/2)})`, central state
  `[0]^(n//2) + [1]^(n-n//2)`, consecutive `k`-cycles, not inverse closed): the diameter is
  `D_k(n) = (n^2+4(k-1))/(4(k-1))` for `n ≡ 0 (mod 2k-2)`, `(n^2+4(k-1)-1)/(4(k-1))` for
  `n ≡ -1 (mod 2k-2)`, and else, with `p = n mod (2k-2)`, `n(n+2k-p-2)/(4(k-1))` for `p` even and
  `(n-1)(n+2k-p-2)/(4(k-1))` for `p` odd. (The text after it: valid for `n` large enough, for
  `k = 3` from `n = 4`.)
* arXiv 2603.22195, Conjecture 15 (not inverse closed case; coset `S_n/(S_l x S_{n-l})`, central
  state `[0]^l + [1]^(n-l)`), the clause `k = 3`, period 2: `D_l(n) = l(floor(t/2)+1) + (t mod 2)`,
  `t = n-(l+1)`, `n ≥ l+1`, under the condition `l ≥ 3`; for `l = 2`, `D_2(n) = n-1`, `n ≥ 4`.

Setting and convention (checked in the CayleyPy source, github cayleypy/cayleypy, December 2026).
`PermutationGroups.consecutive_k_cycles(n, 3)` has the generators `(i, i+1, i+2)` for
`i = 0, ..., n-3`, built by `permutation_from_cycles`, so `perm[i] = i+1`, `perm[i+1] = i+2`,
`perm[i+2] = i`. A generator acts on a state by `new[j] = old[perm[j]]` (`torch.gather`, or its bit encoder
for binary states, with the same meaning): the window `a b c` becomes `b c a` (rotation to the left). No inverses
are added. The breadth-first search starts at the central state and applies the generators, so
the distance of `w` is the least number of left rotations that carry the start word to `w`.

Here words are `List Bool` (`false` is the letter `0`, `true` the letter `1`). `Move` rotates
three consecutive letters to the left (no wrap-around), `dist s w` is the least number of moves
from `s` to `w`, `start l m = 0^l 1^m`, `ecc l m` is the largest `dist (start l m) w` over the
rearrangements `w` of `start l m`, and `godNumber n = ecc (n/2) (n - n/2)`. For a word `w`,
`D w` lists `D_j = p_j - j`, where `p_j` is the position (from `0`) of the `j`-th zero.

Results (all proved, no gaps).
* Theorem 1, `dist_eq`: if `l ≠ 1` or `m ≠ 1` (that is `l + m ≥ 3`, `l = 0` or `m = 0`), every
  rearrangement `w` of `0^l 1^m` has
  `dist (start l m) w = Σ_j ceil(D_j/2) + [D_0 odd and (l = 1 or D_1 even)]`
  (the bracket is `ind (D w)`). Lower bound: `F_move`, one move from `w` to `w'` raises the
  formula by at most one, and `F_start`, the formula is `0` at the start. Upper bound: `upper`.
  `not_reach_one_one`: for `l = m = 1` the word `10` cannot be reached, so the case is excluded.
* Theorem 2: `ecc_eq`, for `l ≥ 2` and `m ≥ 1` the eccentricity is `l ceil(m/2) + [m even]`;
  `ecc_one`, for `l = 1`, `m ≥ 2` it is `ceil(m/2) + 1`; `ecc_zero_left`, `ecc_zero_right`: `0`.
* Theorem 3 (the table cell): `godNumber_eq`, for `n ≥ 3` God's number is `n^2/8 + 1`,
  `(n-1)(n+3)/8`, `n(n+2)/8`, `(n^2+7)/8` for `n ≡ 0, 1, 2, 3 (mod 4)`; `eight_mul_godNumber`:
  `8 G(n) = n^2 + 8`, `n^2 + 2n - 3`, `n^2 + 2n`, `n^2 + 7`. So `G(n) = n^2/8 + I(n)` with
  `I(n) = 1, (2n-3)/8, n/4, 7/8`: a quasi-polynomial of period 4, of degree one (not zero) in the
  classes `1` and `2 (mod 4)`. The cell holds if `I` may have degree one and fails if `I` must be
  periodic.
* Theorem 4: `conj13_k3`, Conjecture 13 for `k = 3` holds for every `n ≥ 3`; `conj15_k3` and
  `conj15_k3_two`, the clause `k = 3` of Conjecture 15 holds (the case `l = 2` from `n = 3`).
  Diameter is read as in CayleyPy, the eccentricity of the central state. The largest distance
  between two arbitrary words is larger (`n = 8`, `l = 3`: `10` against `9`, breadth-first
  search; not used here).
* The mirror reading (distance to the start word; the same as right rotations from the start):
  `distTo_eq` and `eccTo_eq` give the same results with `l` and `m` exchanged, through `mirror`
  (reverse a word and swap `0` and `1`); `eight_mul_godNumberTo`:
  `8 G'(n) = n^2 + 8`, `n^2 + 7`, `n^2 + 2n`, `(n+1)^2` for `n ≡ 0, 1, 2, 3 (mod 4)`, `n ≥ 3`.
  Both readings give a leading term `n^2/8` and a correction of degree one in two classes.

The upper bound, by the number of zeros. One zero (`ub1`): jumps `011 → 110` move the zero two
places; for odd `D` overshoot by one place and step back (`110 → 101`), or, if the zero ends last,
step back (`101 → 011`) and jump. Two zeros (`ub2`): first the last zero (`slide`: one move
`001 → 010` if needed, then jumps), then the first zero; if `D_0` and `D_1` are both odd, start
with `001 → 010 → 100` and reduce to the even case. At least three zeros (`ub_ge2`): move the last
zero to its place in `ceil(D/2)` moves (`slide`, `peel`), then use induction on the prefix; the
formula splits in the same way (`F_peel`).
-/


namespace DirectedBinaryThreeCycles

/-- One move: three consecutive letters `a b c` become `b c a` (rotation to the left). -/
def Move (w w' : List Bool) : Prop :=
  ∃ (u v : List Bool) (a b c : Bool), w = u ++ [a, b, c] ++ v ∧ w' = u ++ [b, c, a] ++ v

/-- `ReachIn k w w'`: the word `w'` is obtained from `w` by exactly `k` moves. -/
def ReachIn : ℕ → List Bool → List Bool → Prop
  | 0, w, w' => w = w'
  | k + 1, w, w' => ∃ x, Move w x ∧ ReachIn k x w'

/-- The distance from `s` to `w`: the least number of moves (an infimum in `ℕ`). -/
noncomputable def dist (s w : List Bool) : ℕ :=
  sInf {k | ReachIn k s w}

/-- The start word `0^l 1^m` (`false` is the letter `0`, `true` is the letter `1`). -/
def start (l m : ℕ) : List Bool :=
  List.replicate l false ++ List.replicate m true

/-- The eccentricity of the start word: the largest distance from `start l m` to a
rearrangement of `start l m`. -/
noncomputable def ecc (l m : ℕ) : ℕ :=
  sSup {k | ∃ w, List.Perm w (start l m) ∧ dist (start l m) w = k}

/-- `dv k w`: for each zero of `w`, in order, `k` plus the number of ones before it. -/
def dv : ℕ → List Bool → List ℕ
  | _, [] => []
  | k, false :: w => k :: dv k w
  | k, true :: w => dv (k + 1) w

/-- The sum of `ceil(d/2)` over a list. -/
def csum (L : List ℕ) : ℕ :=
  (L.map fun d => (d + 1) / 2).sum

/-- The correction term: `[D_0 odd and (l = 1 or D_1 even)]`. -/
def ind : List ℕ → ℕ
  | [] => 0
  | [d] => d % 2
  | d :: e :: _ => if d % 2 = 1 ∧ e % 2 = 0 then 1 else 0

/-- The distance formula on the list `D`. -/
def Fl (L : List ℕ) : ℕ :=
  csum L + ind L

/-- The distance formula of a word. -/
def F (w : List Bool) : ℕ :=
  Fl (dv 0 w)

/-! Basic facts on moves -/

lemma move_append {w w' : List Bool} (h : Move w w') (p q : List Bool) :
    Move (p ++ w ++ q) (p ++ w' ++ q) := by
  obtain ⟨u, v, a, b, c, rfl, rfl⟩ := h
  exact ⟨p ++ u, v ++ q, a, b, c, by simp, by simp⟩

lemma reachIn_zero {w w' : List Bool} : ReachIn 0 w w' ↔ w = w' := Iff.rfl

lemma reachIn_one {w w' : List Bool} : ReachIn 1 w w' ↔ Move w w' := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro h
    exact ⟨w', h, rfl⟩

lemma reachIn_trans : ∀ {m k : ℕ} {x y z : List Bool}, ReachIn m x y → ReachIn k y z →
    ReachIn (m + k) x z
  | 0, k, x, y, z, h1, h2 => by
    rw [reachIn_zero] at h1
    subst h1
    simpa using h2
  | m + 1, k, x, y, z, ⟨t, ht, h1⟩, h2 => by
    rw [show m + 1 + k = (m + k) + 1 by omega]
    exact ⟨t, ht, reachIn_trans h1 h2⟩

lemma reachIn_cast {m : ℕ} {x y x' y' : List Bool} (h : ReachIn m x y) (hx : x = x')
    (hy : y = y') : ReachIn m x' y' := by
  subst hx hy
  exact h

lemma reachIn_append : ∀ {m : ℕ} {x y : List Bool}, ReachIn m x y → ∀ p q : List Bool,
    ReachIn m (p ++ x ++ q) (p ++ y ++ q)
  | 0, x, y, h, p, q => by
    rw [reachIn_zero] at h ⊢
    rw [h]
  | m + 1, x, y, ⟨t, ht, h⟩, p, q => ⟨p ++ t ++ q, move_append ht p q, reachIn_append h p q⟩

lemma mv (u v : List Bool) (a b c : Bool) : ReachIn 1 (u ++ [a, b, c] ++ v) (u ++ [b, c, a] ++ v) :=
  reachIn_one.2 ⟨u, v, a, b, c, rfl, rfl⟩

/-! The list `dv` -/

lemma dv_append : ∀ (u x : List Bool) (k : ℕ), dv k (u ++ x) = dv k u ++ dv (k + u.count true) x
  | [], x, k => by simp [dv]
  | false :: u, x, k => by
    simp only [List.cons_append, dv, dv_append u x k, List.count_cons]
    simp
  | true :: u, x, k => by
    simp only [List.cons_append, dv, dv_append u x (k + 1), List.count_cons]
    simp only [beq_self_eq_true, if_true]
    congr 2
    omega

lemma dv_replicate_true (r k : ℕ) : dv k (List.replicate r true) = [] := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ, dv, ih]

lemma dv_length : ∀ (w : List Bool) (k : ℕ), (dv k w).length = w.count false
  | [], k => rfl
  | false :: w, k => by simp [dv, dv_length w k]
  | true :: w, k => by simp [dv, dv_length w (k + 1)]

lemma dv_le : ∀ (w : List Bool) (k : ℕ), ∀ d ∈ dv k w, d ≤ k + w.count true
  | [], k, d, h => by simp [dv] at h
  | false :: w, k, d, h => by
    simp only [dv, List.mem_cons] at h
    rcases h with rfl | h
    · omega
    · have := dv_le w k d h
      simp
      omega
  | true :: w, k, d, h => by
    simp only [dv] at h
    have := dv_le w (k + 1) d h
    simp
    omega

/-! The formula -/

lemma csum_append (A B : List ℕ) : csum (A ++ B) = csum A + csum B := by
  simp [csum]

lemma ind_le_one : ∀ L : List ℕ, ind L ≤ 1
  | [] => by simp [ind]
  | [d] => by simp [ind]; omega
  | d :: e :: _ => by simp only [ind]; split_ifs <;> omega

lemma ind_append_of_two : ∀ (A B : List ℕ), 2 ≤ A.length → ind (A ++ B) = ind A
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | d :: e :: A, B, _ => by simp [ind]

/-- The window lemma: one move raises the formula by at most one. -/
lemma Fl_window (A V : List ℕ) (k : ℕ) (a b c : Bool) :
    Fl (A ++ dv k [b, c, a] ++ V) ≤ Fl (A ++ dv k [a, b, c] ++ V) + 1 := by
  cases a <;> cases b <;> cases c <;> simp only [dv] <;>
    rcases A with _ | ⟨d, _ | ⟨e, A⟩⟩ <;> rcases V with _ | ⟨f, V⟩ <;>
    simp [Fl, csum, ind] <;> (try split_ifs) <;> omega

/-- The lower bound step: one move raises the formula `F` by at most one. -/
lemma F_move {w w' : List Bool} (h : Move w w') : F w' ≤ F w + 1 := by
  obtain ⟨u, v, a, b, c, rfl, rfl⟩ := h
  unfold F
  have key : ∀ x : List Bool, dv 0 (u ++ x ++ v) =
      dv 0 u ++ dv (0 + u.count true) x ++ dv (0 + u.count true + x.count true) v := by
    intro x
    rw [dv_append (u ++ x) v, dv_append u x, List.count_append, Nat.add_assoc]
  have hc : List.count true [b, c, a] = List.count true [a, b, c] := by
    cases a <;> cases b <;> cases c <;> rfl
  rw [key, key, hc]
  exact Fl_window _ _ _ a b c

lemma F_reachIn : ∀ {k : ℕ} {w w' : List Bool}, ReachIn k w w' → F w' ≤ F w + k
  | 0, w, w', h => by
    rw [reachIn_zero] at h
    rw [h]
    omega
  | k + 1, w, w', ⟨x, hx, h⟩ => by
    have h1 := F_move hx
    have h2 := F_reachIn h
    omega

lemma dv_replicate_false (l k : ℕ) : dv k (List.replicate l false) = List.replicate l k := by
  induction l with
  | zero => rfl
  | succ l ih => simp [List.replicate_succ, dv, ih]

/-- The formula `F` is `0` at the start word. -/
lemma F_start (l m : ℕ) : F (start l m) = 0 := by
  unfold F start
  rw [dv_append, dv_replicate_false, dv_replicate_true]
  simp only [List.append_nil]
  rcases l with _ | _ | l
  · simp [Fl, csum, ind]
  · simp [Fl, csum, ind]
  · simp [Fl, csum, ind, List.replicate_succ]

/-! The upper bound: explicit move sequences -/

/-- `ReachLe k w w'`: the word `w'` is obtained from `w` by at most `k` moves. -/
def ReachLe (k : ℕ) (w w' : List Bool) : Prop :=
  ∃ j, j ≤ k ∧ ReachIn j w w'

lemma reachIn_trans' {m k : ℕ} {x y y' z : List Bool} (h1 : ReachIn m x y) (hy : y = y')
    (h2 : ReachIn k y' z) : ReachIn (m + k) x z := by
  subst hy
  exact reachIn_trans h1 h2

/-! Normal form of words: blocks of ones as `List.replicate` -/

lemma nf1 (L : List Bool) : true :: L = List.replicate 1 true ++ L := rfl

lemma nf3 (a b : ℕ) (L : List Bool) :
    List.replicate a true ++ (List.replicate b true ++ L) = List.replicate (a + b) true ++ L := by
  rw [← List.append_assoc, List.replicate_append_replicate]

lemma nf4 (a b : ℕ) :
    List.replicate a true ++ List.replicate b true = List.replicate (a + b) true :=
  List.replicate_append_replicate

/-- A zero jumps `2j` places to the right over ones in `j` moves (`011` to `110`). -/
lemma jump : ∀ (j : ℕ) (P Z : List Bool),
    ReachIn j (P ++ false :: (List.replicate (2 * j) true ++ Z))
      (P ++ (List.replicate (2 * j) true ++ false :: Z))
  | 0, P, Z => by simp [reachIn_zero]
  | j + 1, P, Z => by
    have h1 := mv P (List.replicate (2 * j) true ++ Z) false true true
    have h2 := jump j (P ++ [true, true]) Z
    have h3 := reachIn_trans' h1 (by simp) h2
    rw [Nat.add_comm j 1]
    refine reachIn_cast h3 ?_ ?_
    · simp only [List.append_assoc, List.cons_append, List.nil_append, nf1, nf3]
      ring_nf
    · simp only [List.append_assoc, List.nil_append, nf1, nf3]
      ring_nf

/-- The last of two adjacent zeros moves `q` places to the right in `ceil(q/2)` moves. -/
lemma slide (q : ℕ) (P Z : List Bool) :
    ReachIn ((q + 1) / 2) (P ++ false :: false :: (List.replicate q true ++ Z))
      (P ++ false :: (List.replicate q true ++ false :: Z)) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' q
  · have h := jump j (P ++ [false]) Z
    rw [show (2 * j + 1) / 2 = j by omega]
    exact reachIn_cast h (by simp) (by simp)
  · have h1 := mv P (List.replicate (2 * j) true ++ Z) false false true
    have h2 := jump j (P ++ [false, true]) Z
    have h3 := reachIn_trans' h1 (by simp) h2
    rw [show (2 * j + 1 + 1) / 2 = 1 + j by omega]
    refine reachIn_cast h3 ?_ ?_
    · simp only [List.append_assoc, List.cons_append, List.nil_append, nf1, nf3]
      ring_nf
    · simp only [List.append_assoc, List.cons_append, List.nil_append, nf1, nf3]
      ring_nf

/-- The word `1^D 0 1^r` (one zero). -/
def w1 (D r : ℕ) : List Bool :=
  List.replicate D true ++ false :: List.replicate r true

/-- The word `1^D 0 1^g 0 1^r` (two zeros). -/
def w2 (D g r : ℕ) : List Bool :=
  List.replicate D true ++ false :: (List.replicate g true ++ false :: List.replicate r true)

lemma dv_replicate_true_append (D k : ℕ) (x : List Bool) :
    dv k (List.replicate D true ++ x) = dv (k + D) x := by
  rw [dv_append, dv_replicate_true]
  simp

lemma F_w1 (D r : ℕ) : F (w1 D r) = (D + 1) / 2 + D % 2 := by
  unfold F w1
  rw [dv_replicate_true_append]
  simp [dv, dv_replicate_true, Fl, csum, ind]

lemma F_w2 (D g r : ℕ) :
    F (w2 D g r) = (D + 1) / 2 + (D + g + 1) / 2 +
      (if D % 2 = 1 ∧ (D + g) % 2 = 0 then 1 else 0) := by
  unfold F w2
  rw [dv_replicate_true_append]
  simp only [dv]
  rw [dv_replicate_true_append]
  simp only [dv, dv_replicate_true]
  simp [Fl, csum, ind]

lemma start_one (m : ℕ) : start 1 m = false :: List.replicate m true := rfl

/-- One zero: `1^D 0 1^r` is reached in `F` moves, unless `D` is odd and `D + r = 1`. -/
lemma ub1 (D r : ℕ) (h : D % 2 = 0 ∨ 2 ≤ D + r) :
    ReachLe (F (w1 D r)) (start 1 (D + r)) (w1 D r) := by
  rw [F_w1]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' D
  · refine ⟨j, by omega, ?_⟩
    have h1 := jump j [] (List.replicate r true)
    refine reachIn_cast h1 ?_ ?_
    · simp only [start_one, List.nil_append, nf4]
    · simp [w1]
  · rcases r with _ | r
    · -- the zero ends last: jump to `D - 1`, step back, jump again
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine ⟨j + 3, by omega, ?_⟩
      have h1 := jump (j + 1) [] [true]
      have h2 := mv (List.replicate (2 * j + 1) true) [] true false true
      have h3 := mv (List.replicate (2 * j + 1) true) [] false true true
      have h12 := reachIn_trans' h1 (by
        simp only [List.append_assoc, List.cons_append, List.nil_append, nf1, nf3]
        ring_nf) h2
      have h123 := reachIn_trans h12 h3
      refine reachIn_cast h123 ?_ ?_
      · simp only [start_one, List.nil_append, List.append_nil, nf1, nf4]
      · simp only [w1, List.replicate_zero, List.append_nil, nf1, nf3]
        ring_nf
    · -- overshoot by one place and step back
      refine ⟨j + 2, by omega, ?_⟩
      have h1 := jump (j + 1) [] (List.replicate r true)
      have h2 := mv (List.replicate (2 * j) true) (List.replicate r true) true true false
      have h12 := reachIn_trans' h1 (by
        simp only [List.append_assoc, List.cons_append, List.nil_append, nf1, nf3]
        ring_nf) h2
      refine reachIn_cast h12 ?_ ?_
      · simp only [start_one, List.nil_append, nf4]
        ring_nf
      · simp only [w1, List.append_assoc, List.cons_append,
          List.append_nil, nf1, nf3, nf4]
        ring_nf

/-! Two zeros -/

lemma start_two (q r : ℕ) :
    start 2 (q + r) = [] ++ false :: false :: (List.replicate q true ++ List.replicate r true) := by
  rw [start, List.replicate_add]
  rfl

/-- Two zeros, not both `D_0` and `D_1` odd: move the last zero first. -/
lemma ub2a (D g r : ℕ) (h : ¬ (D % 2 = 1 ∧ (D + g) % 2 = 1)) :
    ReachLe (F (w2 D g r)) (start 2 (D + g + r)) (w2 D g r) := by
  have hs := slide (D + g) [] (List.replicate r true)
  obtain ⟨k, hk, h1⟩ := ub1 D g (by omega)
  have h2 := reachIn_append h1 [] (false :: List.replicate r true)
  have h3 := reachIn_trans' hs (by simp [start_one]) h2
  refine ⟨(D + g + 1) / 2 + k, ?_, reachIn_cast h3 (start_two _ _).symm (by simp [w1, w2])⟩
  rw [F_w2]
  rw [F_w1] at hk
  split_ifs with h4 <;> omega

/-- Two zeros, both `D_0` and `D_1` odd: interleave (`001` to `010` to `100`), then `ub2a`. -/
lemma ub2b (D g r : ℕ) (h : D % 2 = 1 ∧ (D + g) % 2 = 1) :
    ReachLe (F (w2 D g r)) (start 2 (D + g + r)) (w2 D g r) := by
  obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  have m1 := mv [] (List.replicate (D + g + r) true) false false true
  have m2 := mv [] (List.replicate (D + g + r) true) false true false
  obtain ⟨k, hk, h1⟩ := ub2a D g r (by omega)
  have h2 := reachIn_append h1 [true] []
  have h12 := reachIn_trans m1 m2
  have h3 := reachIn_trans' h12 (by simp [start]) h2
  refine ⟨1 + 1 + k, ?_, reachIn_cast h3 ?_ ?_⟩
  · rw [F_w2] at hk ⊢
    split_ifs at hk ⊢ <;> omega
  · rw [start, show D + 1 + g + r = (D + g + r) + 1 by omega, List.replicate_succ]
    rfl
  · simp [w2, List.replicate_succ]

lemma ub2 (D g r : ℕ) : ReachLe (F (w2 D g r)) (start 2 (D + g + r)) (w2 D g r) := by
  by_cases h : D % 2 = 1 ∧ (D + g) % 2 = 1
  · exact ub2b D g r h
  · exact ub2a D g r h

/-! Decomposition of words -/

lemma eq_replicate_true : ∀ w : List Bool, w.count false = 0 → w = List.replicate w.length true
  | [], _ => rfl
  | false :: w, h => by simp at h
  | true :: w, h => by
    simp only [List.count_cons] at h
    simp only [List.length_cons, List.replicate_succ]
    rw [← eq_replicate_true w (by simpa using h)]

lemma decomp : ∀ w : List Bool, 0 < w.count false →
    ∃ u r, w = u ++ false :: List.replicate r true
  | [], h => by simp at h
  | a :: w, h => by
    by_cases hw : 0 < w.count false
    · obtain ⟨u, r, rfl⟩ := decomp w hw
      exact ⟨a :: u, r, rfl⟩
    · have h0 : w.count false = 0 := by omega
      have ha : a = false := by
        cases a
        · rfl
        · simp [h0] at h
      refine ⟨[], w.length, ?_⟩
      rw [ha, List.nil_append, ← eq_replicate_true w h0]

lemma count_false_peel (u : List Bool) (r : ℕ) :
    (u ++ false :: List.replicate r true).count false = u.count false + 1 := by
  simp [List.count_replicate]

lemma count_true_peel (u : List Bool) (r : ℕ) :
    (u ++ false :: List.replicate r true).count true = u.count true + r := by
  simp

lemma w1_of_count (w : List Bool) (h : w.count false = 1) : ∃ D r, w = w1 D r := by
  obtain ⟨u, r, rfl⟩ := decomp w (by omega)
  rw [count_false_peel] at h
  refine ⟨u.length, r, ?_⟩
  rw [w1, ← eq_replicate_true u (by omega)]

lemma w2_of_count (w : List Bool) (h : w.count false = 2) : ∃ D g r, w = w2 D g r := by
  obtain ⟨u, r, rfl⟩ := decomp w (by omega)
  rw [count_false_peel] at h
  obtain ⟨D, g, rfl⟩ := w1_of_count u (by omega)
  exact ⟨D, g, r, by simp [w1, w2]⟩

lemma count_true_w1 (D r : ℕ) : (w1 D r).count true = D + r := by
  simp [w1]

lemma count_true_w2 (D g r : ℕ) : (w2 D g r).count true = D + g + r := by
  simp [w2]
  omega

/-! At least two zeros: induction on the number of zeros -/

lemma F_peel (u : List Bool) (r : ℕ) (h : 2 ≤ u.count false) :
    F (u ++ false :: List.replicate r true) = F u + (u.count true + 1) / 2 := by
  unfold F Fl
  rw [dv_append]
  simp only [dv, dv_replicate_true, Nat.zero_add]
  rw [csum_append, ind_append_of_two _ _ (by rw [dv_length]; exact h)]
  simp [csum]
  omega

lemma peel (l q r c : ℕ) (hl : 2 ≤ l) (u : List Bool) (h : ReachLe c (start l q) u) :
    ReachLe (c + (q + 1) / 2) (start (l + 1) (q + r)) (u ++ false :: List.replicate r true) := by
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  obtain ⟨k, hk, h1⟩ := h
  have hs := slide q (List.replicate l false) (List.replicate r true)
  have h2 := reachIn_append h1 [] (false :: List.replicate r true)
  have h3 := reachIn_trans' hs (by simp [start, List.replicate_succ']) h2
  refine ⟨(q + 1) / 2 + k, by omega, reachIn_cast h3 ?_ (by simp)⟩
  rw [start, List.replicate_add q r]
  simp [List.replicate_succ']

lemma ub_ge2 (l : ℕ) (hl : 2 ≤ l) :
    ∀ w : List Bool, w.count false = l → ReachLe (F w) (start l (w.count true)) w := by
  induction l, hl using Nat.le_induction with
  | base =>
    intro w hw
    obtain ⟨D, g, r, rfl⟩ := w2_of_count w hw
    rw [count_true_w2]
    exact ub2 D g r
  | succ l hl ih =>
    intro w hw
    obtain ⟨u, r, rfl⟩ := decomp w (by omega)
    rw [count_false_peel] at hw
    have h1 := peel l (u.count true) r (F u) hl u (ih u (by omega))
    rw [count_true_peel, F_peel u r (by omega)]
    exact h1

/-! The exact distance -/

lemma perm_start_iff (w : List Bool) (l m : ℕ) :
    List.Perm w (start l m) ↔ w.count false = l ∧ w.count true = m := by
  rw [List.perm_iff_count]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [h false]
      simp [start, List.count_replicate]
    · rw [h true]
      simp [start, List.count_replicate]
  · rintro ⟨h0, h1⟩ a
    cases a
    · rw [h0]
      simp [start, List.count_replicate]
    · rw [h1]
      simp [start, List.count_replicate]

/-- The upper bound: every rearrangement is reached in at most `F` moves. -/
lemma upper (l m : ℕ) (hlm : l ≠ 1 ∨ m ≠ 1) (w : List Bool) (hw : List.Perm w (start l m)) :
    ReachLe (F w) (start l m) w := by
  rw [perm_start_iff] at hw
  obtain ⟨h0, h1⟩ := hw
  rcases Nat.lt_or_ge l 2 with hl | hl
  · interval_cases l
    · have e := eq_replicate_true w h0
      have hlen : w.length = m := by
        rw [e, List.count_replicate] at h1
        simpa using h1
      have hs : w = start 0 m := by rw [e, hlen]; simp [start]
      subst hs
      exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨D, r, rfl⟩ := w1_of_count w h0
      rw [count_true_w1] at h1
      subst h1
      exact ub1 D r (by omega)
  · have := ub_ge2 l hl w h0
    rw [h1] at this
    exact this

lemma F_le_of_reachIn {l m k : ℕ} {w : List Bool} (h : ReachIn k (start l m) w) : F w ≤ k := by
  have := F_reachIn h
  rw [F_start] at this
  omega

/-- The exact distance, in terms of `F` (`dv` form). -/
theorem dist_eq_F (l m : ℕ) (hlm : l ≠ 1 ∨ m ≠ 1) (w : List Bool)
    (hw : List.Perm w (start l m)) : dist (start l m) w = F w := by
  obtain ⟨k, hk, h⟩ := upper l m hlm w hw
  have hne : ∃ j, ReachIn j (start l m) w := ⟨k, h⟩
  apply le_antisymm
  · exact le_trans (Nat.sInf_le h) hk
  · exact F_le_of_reachIn (Nat.sInf_mem hne)

/-! The list `D` from the positions of the zeros -/

/-- `zp i w`: the positions of the zeros of `w`, when `w` starts at position `i`. -/
def zp : ℕ → List Bool → List ℕ
  | _, [] => []
  | i, false :: w => i :: zp (i + 1) w
  | i, true :: w => zp (i + 1) w

/-- `D w`: the list `D_j = (position of the j-th zero of w) - j`, positions from `0`. -/
def D (w : List Bool) : List ℕ :=
  (zp 0 w).mapIdx fun j p => p - j

lemma zp_mapIdx : ∀ (w : List Bool) (i c : ℕ), c ≤ i →
    (zp i w).mapIdx (fun j p => p - (j + c)) = dv (i - c) w
  | [], i, c, _ => rfl
  | false :: w, i, c, h => by
    simp only [zp, dv, List.mapIdx_cons, Nat.zero_add]
    congr 1
    have ih := zp_mapIdx w (i + 1) (c + 1) (by omega)
    rw [show i + 1 - (c + 1) = i - c by omega] at ih
    rw [← ih]
    congr 1
    funext j p
    omega
  | true :: w, i, c, h => by
    simp only [zp, dv]
    rw [zp_mapIdx w (i + 1) c (by omega), show i + 1 - c = i - c + 1 by omega]

lemma D_eq_dv (w : List Bool) : D w = dv 0 w := by
  have h := zp_mapIdx w 0 0 le_rfl
  simpa [D] using h

/-- The exact distance (Theorem 1): for every rearrangement `w` of `0^l 1^m` with `l + m ≥ 3`
(or `l = 0` or `m = 0`), the distance is `Σ_j ceil(D_j/2) + [D_0 odd and (l = 1 or D_1 even)]`. -/
theorem dist_eq (l m : ℕ) (hlm : l ≠ 1 ∨ m ≠ 1) (w : List Bool)
    (hw : List.Perm w (start l m)) :
    dist (start l m) w = ((D w).map fun d => (d + 1) / 2).sum + ind (D w) := by
  rw [dist_eq_F l m hlm w hw, D_eq_dv]
  rfl

/-- The excluded case `l = m = 1` is needed: `10` cannot be reached from `01`. -/
theorem not_reach_one_one (k : ℕ) : ¬ ReachIn k (start 1 1) [true, false] := by
  have key : ∀ k, ∀ w, ReachIn k [false, true] w → w = [false, true] := by
    intro k
    induction k with
    | zero => intro w h; exact h.symm
    | succ k _ =>
      rintro w ⟨x, ⟨u, v, a, b, c, hu, _⟩, _⟩
      have := congrArg List.length hu
      simp at this
      omega
  intro h
  have := key k _ h
  simp at this

/-! The eccentricity -/

lemma csum_le (m : ℕ) : ∀ L : List ℕ, (∀ d ∈ L, d ≤ m) → csum L ≤ L.length * ((m + 1) / 2)
  | [], _ => by simp [csum]
  | d :: L, h => by
    have h1 := csum_le m L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have h2 := h d (by simp)
    simp only [csum, List.map_cons, List.sum_cons, List.length_cons] at h1 ⊢
    rw [Nat.succ_mul]
    have : (d + 1) / 2 ≤ (m + 1) / 2 := Nat.div_le_div_right (by omega)
    omega

lemma Fl_le (m : ℕ) (L : List ℕ) (h : ∀ d ∈ L, d ≤ m) (hL : 2 ≤ L.length) :
    Fl L ≤ L.length * ((m + 1) / 2) + (if m % 2 = 0 then 1 else 0) := by
  match L, h, hL with
  | d :: e :: R, h, _ =>
    have hR := csum_le m R (fun x hx => h x (by simp [hx]))
    have hd := h d (by simp)
    have he := h e (by simp)
    simp only [Fl, csum, ind, List.map_cons, List.sum_cons, List.length_cons] at hR ⊢
    rw [show (R.length + 1 + 1) * ((m + 1) / 2) = R.length * ((m + 1) / 2) + 2 * ((m + 1) / 2)
      by ring]
    generalize R.length * ((m + 1) / 2) = Y at hR ⊢
    split_ifs <;> omega

lemma F_le (w : List Bool) (hl : 2 ≤ w.count false) :
    F w ≤ w.count false * ((w.count true + 1) / 2) +
      (if w.count true % 2 = 0 then 1 else 0) := by
  have h := Fl_le (w.count true) (dv 0 w) (fun d hd => by
    have := dv_le w 0 d hd
    omega) (by rw [dv_length]; exact hl)
  rw [dv_length] at h
  exact h

lemma dist_self (s : List Bool) : dist s s = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (show ReachIn 0 s s from rfl))

lemma ecc_eq_of (l m e : ℕ) (hlm : l ≠ 1 ∨ m ≠ 1) (w0 : List Bool)
    (h0 : List.Perm w0 (start l m)) (hF0 : F w0 = e)
    (hle : ∀ w, List.Perm w (start l m) → F w ≤ e) : ecc l m = e := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨w0, h0, by rw [dist_eq_F l m hlm w0 h0, hF0]⟩, ?_⟩
  rintro k ⟨w, hw, rfl⟩
  rw [dist_eq_F l m hlm w hw]
  exact hle w hw

lemma csum_replicate (l d : ℕ) : csum (List.replicate l d) = l * ((d + 1) / 2) := by
  simp [csum, List.map_replicate, List.sum_replicate]

/-- Eccentricity (Theorem 2), `l ≥ 2` zeros and `m ≥ 1` ones: `l ceil(m/2) + [m even]`. -/
theorem ecc_eq (l m : ℕ) (hl : 2 ≤ l) (hm : 1 ≤ m) :
    ecc l m = l * ((m + 1) / 2) + (if m % 2 = 0 then 1 else 0) := by
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 2 := ⟨l - 2, by omega⟩
  have hle : ∀ w, List.Perm w (start (l + 2) m) →
      F w ≤ (l + 2) * ((m + 1) / 2) + (if m % 2 = 0 then 1 else 0) := by
    intro w hw
    rw [perm_start_iff] at hw
    have := F_le w (by omega)
    rw [hw.1, hw.2] at this
    exact this
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · -- `m = 2j` even: the word `1^(m-1) 0 1 0^(l-1)`
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    refine ecc_eq_of _ _ _ (by omega)
      (List.replicate (2 * j + 1) true ++ false :: true :: List.replicate (l + 1) false) ?_ ?_ hle
    · rw [perm_start_iff]
      simp [List.count_replicate]
      omega
    · unfold F
      rw [dv_replicate_true_append]
      simp only [dv, dv_replicate_false, Nat.zero_add, List.replicate_succ]
      simp only [Fl, csum, ind, List.map_cons, List.sum_cons]
      rw [← csum, csum_replicate]
      rw [if_pos (by omega), if_pos (by omega), show (2 * j + 1 + 1 + 1) / 2 = j + 1 by omega,
        show (2 * (j + 1) + 1) / 2 = j + 1 by omega, show (2 * j + 1 + 1) / 2 = j + 1 by omega]
      ring
  · -- `m = 2j+1` odd: the reversed start word `1^m 0^l`
    refine ecc_eq_of _ _ _ (by omega)
      (List.replicate (2 * j + 1) true ++ List.replicate (l + 2) false) ?_ ?_ hle
    · rw [perm_start_iff]
      simp [List.count_replicate]
    · unfold F
      rw [dv_replicate_true_append, dv_replicate_false, Nat.zero_add]
      simp only [Fl, List.replicate_succ, ind]
      rw [if_neg (by omega), if_neg (by omega), ← List.replicate_succ, ← List.replicate_succ,
        csum_replicate]

/-- Eccentricity (Theorem 2), one zero and `m ≥ 2` ones: `ceil(m/2) + 1`. -/
theorem ecc_one (m : ℕ) (hm : 2 ≤ m) : ecc 1 m = (m + 1) / 2 + 1 := by
  have hle : ∀ w, List.Perm w (start 1 m) → F w ≤ (m + 1) / 2 + 1 := by
    intro w hw
    rw [perm_start_iff] at hw
    obtain ⟨D, r, rfl⟩ := w1_of_count w hw.1
    rw [count_true_w1] at hw
    rw [F_w1]
    have : (D + 1) / 2 ≤ (m + 1) / 2 := Nat.div_le_div_right (by omega)
    omega
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    refine ecc_eq_of _ _ _ (by omega) (w1 (2 * j + 1) 1) ?_ ?_ hle
    · rw [perm_start_iff, count_true_w1]
      simp [w1, List.count_replicate]
      omega
    · rw [F_w1]
      omega
  · refine ecc_eq_of _ _ _ (by omega) (w1 (2 * j + 1) 0) ?_ ?_ hle
    · rw [perm_start_iff, count_true_w1]
      simp [w1, List.count_replicate]
    · rw [F_w1]
      omega

lemma eq_replicate_false : ∀ w : List Bool, w.count true = 0 → w = List.replicate w.length false
  | [], _ => rfl
  | true :: w, h => by simp at h
  | false :: w, h => by
    simp only [List.count_cons] at h
    simp only [List.length_cons, List.replicate_succ]
    rw [← eq_replicate_false w (by simpa using h)]

/-- No zeros: the eccentricity is `0`. -/
theorem ecc_zero_left (m : ℕ) : ecc 0 m = 0 := by
  refine ecc_eq_of 0 m 0 (by omega) (start 0 m) (List.Perm.refl _) (F_start 0 m) ?_
  intro w hw
  rw [perm_start_iff] at hw
  have e := eq_replicate_true w hw.1
  have h0 : dv 0 w = [] := by rw [e]; exact dv_replicate_true _ _
  simp [F, h0, Fl, csum, ind]

/-- No ones: the eccentricity is `0`. -/
theorem ecc_zero_right (l : ℕ) : ecc l 0 = 0 := by
  refine ecc_eq_of l 0 0 (by omega) (start l 0) (List.Perm.refl _) (F_start l 0) ?_
  intro w hw
  rw [perm_start_iff] at hw
  have e := eq_replicate_false w hw.2
  have hlen : w.length = l := by
    have h1 := hw.1
    rw [e] at h1
    simpa [List.count_replicate] using h1
  rw [e, hlen]
  simpa [start] using (F_start l 0).le

/-! The table cell of 2509.19162: `floor(n/2)` zeros -/

/-- God's number of the row `(i,i+1,i+2)`, coset `Bin`: `floor(n/2)` zeros, then ones. -/
noncomputable def godNumber (n : ℕ) : ℕ :=
  ecc (n / 2) (n - n / 2)

lemma godNumber_three : godNumber 3 = 2 := by
  rw [godNumber, show 3 / 2 = 1 by rfl, show 3 - 1 = 2 by rfl, ecc_one 2 le_rfl]

lemma godNumber_ge4 (n : ℕ) (hn : 4 ≤ n) :
    godNumber n = n / 2 * ((n - n / 2 + 1) / 2) + (if (n - n / 2) % 2 = 0 then 1 else 0) :=
  ecc_eq _ _ (by omega) (by omega)

/-- `8 G(n) - n^2` by the class of `n` mod `4` (Theorem 3, integer form). -/
theorem eight_mul_godNumber (n : ℕ) (hn : 3 ≤ n) :
    (n % 4 = 0 → 8 * godNumber n = n ^ 2 + 8) ∧
    (n % 4 = 1 → 8 * godNumber n + 3 = n ^ 2 + 2 * n) ∧
    (n % 4 = 2 → 8 * godNumber n = n ^ 2 + 2 * n) ∧
    (n % 4 = 3 → 8 * godNumber n = n ^ 2 + 7) := by
  rcases Nat.lt_or_ge n 4 with h3 | h4
  · obtain rfl : n = 3 := by omega
    rw [godNumber_three]
    norm_num
  · rw [godNumber_ge4 n h4]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q := ⟨n / 4, by omega⟩
      rw [show 4 * q / 2 = 2 * q by omega, show (4 * q - 2 * q + 1) / 2 = q by omega,
        if_pos (by omega)]
      ring
    · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 1 := ⟨n / 4, by omega⟩
      rw [show (4 * q + 1) / 2 = 2 * q by omega, show (4 * q + 1 - 2 * q + 1) / 2 = q + 1 by omega,
        if_neg (by omega)]
      ring
    · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 2 := ⟨n / 4, by omega⟩
      rw [show (4 * q + 2) / 2 = 2 * q + 1 by omega,
        show (4 * q + 2 - (2 * q + 1) + 1) / 2 = q + 1 by omega, if_neg (by omega)]
      ring
    · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 3 := ⟨n / 4, by omega⟩
      rw [show (4 * q + 3) / 2 = 2 * q + 1 by omega,
        show (4 * q + 3 - (2 * q + 1) + 1) / 2 = q + 1 by omega, if_pos (by omega)]
      ring

lemma sub_one_mul_add_three (n : ℕ) (hn : 1 ≤ n) : (n - 1) * (n + 3) + 3 = n ^ 2 + 2 * n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

/-- God's number for `floor(n/2)` zeros (Theorem 3): `n^2/8 + 1`, `(n-1)(n+3)/8`, `n(n+2)/8`,
`(n^2+7)/8` for `n ≡ 0, 1, 2, 3 (mod 4)`, every `n ≥ 3`. -/
theorem godNumber_eq (n : ℕ) (hn : 3 ≤ n) :
    godNumber n =
      if n % 4 = 0 then n ^ 2 / 8 + 1
      else if n % 4 = 1 then (n - 1) * (n + 3) / 8
      else if n % 4 = 2 then n * (n + 2) / 8
      else (n ^ 2 + 7) / 8 := by
  obtain ⟨h0, h1, h2, h3⟩ := eight_mul_godNumber n hn
  have e1 := sub_one_mul_add_three n (by omega)
  have e2 : n * (n + 2) = n ^ 2 + 2 * n := by ring
  split_ifs with c0 c1 c2
  · have := h0 c0
    omega
  · have := h1 c1
    omega
  · have := h2 c2
    omega
  · have := h3 (by omega)
    omega

/-! Conjecture 13 of 2603.22195, the case `k = 3` -/

/-- The right-hand side of 2603.22195 Conjecture 13 for consecutive `k`-cycles: with
`p = n mod (2k-2)`, it is `(n^2+4(k-1))/(4(k-1))` for `p = 0`, `(n^2+4(k-1)-1)/(4(k-1))` for
`n ≡ -1`, that is `p = 2k-3`, and else `n(n+2k-p-2)/(4(k-1))` (`p` even) or
`(n-1)(n+2k-p-2)/(4(k-1))` (`p` odd). -/
def conj13D (k n : ℕ) : ℕ :=
  if n % (2 * k - 2) = 0 then (n ^ 2 + 4 * (k - 1)) / (4 * (k - 1))
  else if n % (2 * k - 2) = 2 * k - 3 then (n ^ 2 + 4 * (k - 1) - 1) / (4 * (k - 1))
  else if n % (2 * k - 2) % 2 = 0 then n * (n + 2 * k - n % (2 * k - 2) - 2) / (4 * (k - 1))
  else (n - 1) * (n + 2 * k - n % (2 * k - 2) - 2) / (4 * (k - 1))

/-- Conjecture 13 of 2603.22195 for `k = 3` holds for every `n ≥ 3` (Theorem 4). -/
theorem conj13_k3 (n : ℕ) (hn : 3 ≤ n) : godNumber n = conj13D 3 n := by
  obtain ⟨h0, h1, h2, h3⟩ := eight_mul_godNumber n hn
  have e1 := sub_one_mul_add_three n (by omega)
  have e2 : n * (n + 2) = n ^ 2 + 2 * n := by ring
  simp only [conj13D, show 2 * 3 - 2 = 4 from rfl, show 4 * (3 - 1) = 8 from rfl,
    show 2 * 3 - 3 = 3 from rfl]
  split_ifs with c0 c3 c2
  · have := h0 c0
    omega
  · have := h3 c3
    omega
  · rw [show n + 2 * 3 - n % 4 - 2 = n + 2 by omega]
    have := h2 (by omega)
    omega
  · rw [show n + 2 * 3 - n % 4 - 2 = n + 3 by omega]
    have := h1 (by omega)
    omega

/-! Conjecture 15 of 2603.22195, the clause `k = 3` -/

/-- Conjecture 15 of 2603.22195, `k = 3`, `l ≥ 3` (Theorem 4): with `t = n - (l+1)`, the
eccentricity of `0^l 1^(n-l)` is `l (floor(t/2) + 1) + (t mod 2)` for `n ≥ l + 1`. -/
theorem conj15_k3 (l n : ℕ) (hl : 3 ≤ l) (hn : l + 1 ≤ n) :
    ecc l (n - l) = l * ((n - (l + 1)) / 2 + 1) + (n - (l + 1)) % 2 := by
  rw [ecc_eq l (n - l) (by omega) (by omega), show (n - l + 1) / 2 = (n - (l + 1)) / 2 + 1 by omega]
  congr 1
  split_ifs <;> omega

/-- Conjecture 15 of 2603.22195, `k = 3`, `l = 2`: the eccentricity is `n - 1` for `n ≥ 4`
(it holds from `n = 3`). -/
theorem conj15_k3_two (n : ℕ) (hn : 3 ≤ n) : ecc 2 (n - 2) = n - 1 := by
  rw [ecc_eq 2 (n - 2) le_rfl (by omega)]
  split_ifs <;> omega

/-! The mirror reading: distance to the start word -/

/-- Reverse a word and swap the letters `0` and `1`. -/
def mirror (w : List Bool) : List Bool :=
  (w.map not).reverse

lemma mirror_mirror (w : List Bool) : mirror (mirror w) = w := by
  have h : (not ∘ not) = id := by
    funext x
    cases x <;> rfl
  simp [mirror, List.map_reverse, h]

lemma mirror_start (l m : ℕ) : mirror (start l m) = start m l := by
  simp [mirror, start, List.map_replicate, List.reverse_replicate]

lemma move_mirror {w w' : List Bool} (h : Move w w') : Move (mirror w') (mirror w) := by
  obtain ⟨u, v, a, b, c, rfl, rfl⟩ := h
  exact ⟨mirror v, mirror u, !a, !c, !b, by simp [mirror], by simp [mirror]⟩

lemma reachIn_mirror : ∀ {k : ℕ} {w w' : List Bool}, ReachIn k w w' →
    ReachIn k (mirror w') (mirror w)
  | 0, w, w', h => by
    rw [reachIn_zero] at h ⊢
    rw [h]
  | k + 1, w, w', ⟨x, hx, h⟩ => reachIn_trans (reachIn_mirror h) (reachIn_one.2 (move_mirror hx))

lemma reachIn_mirror_iff {k : ℕ} {w w' : List Bool} :
    ReachIn k w w' ↔ ReachIn k (mirror w') (mirror w) := by
  constructor
  · exact reachIn_mirror
  · intro h
    have := reachIn_mirror h
    rwa [mirror_mirror, mirror_mirror] at this

lemma perm_mirror (w : List Bool) (l m : ℕ) :
    List.Perm w (start l m) ↔ List.Perm (mirror w) (start m l) := by
  have hf : (mirror w).count false = w.count true := by
    simp only [mirror, List.count_reverse]
    rw [List.count_eq_countP, List.count_eq_countP, List.countP_map]
    congr 1
    funext x
    cases x <;> rfl
  have ht : (mirror w).count true = w.count false := by
    simp only [mirror, List.count_reverse]
    rw [List.count_eq_countP, List.count_eq_countP, List.countP_map]
    congr 1
    funext x
    cases x <;> rfl
  rw [perm_start_iff, perm_start_iff, hf, ht]
  tauto

/-- The distance from `w` to `s` (moves applied to `w`). -/
noncomputable def distTo (s w : List Bool) : ℕ :=
  sInf {k | ReachIn k w s}

/-- The largest distance from a rearrangement of `start l m` to `start l m`. -/
noncomputable def eccTo (l m : ℕ) : ℕ :=
  sSup {k | ∃ w, List.Perm w (start l m) ∧ distTo (start l m) w = k}

/-- Mirror reading of Theorem 1: the distance to the start word. -/
theorem distTo_eq (l m : ℕ) (hlm : l ≠ 1 ∨ m ≠ 1) (w : List Bool)
    (hw : List.Perm w (start l m)) : distTo (start l m) w = F (mirror w) := by
  have hset : {k | ReachIn k w (start l m)} = {k | ReachIn k (start m l) (mirror w)} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    rw [reachIn_mirror_iff, mirror_start]
  rw [distTo, hset]
  exact dist_eq_F m l (by omega) (mirror w) ((perm_mirror w l m).1 hw)

/-- Mirror reading of Theorem 2: the eccentricity to the start word is `ecc m l`. -/
theorem eccTo_eq (l m : ℕ) (hlm : l ≠ 1 ∨ m ≠ 1) : eccTo l m = ecc m l := by
  unfold eccTo ecc
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨mirror w, (perm_mirror w l m).1 hw, ?_⟩
    rw [distTo_eq l m hlm w hw, dist_eq_F m l (by omega) _ ((perm_mirror w l m).1 hw)]
  · rintro ⟨w, hw, rfl⟩
    have hw' : List.Perm (mirror w) (start l m) := by
      rw [perm_mirror, mirror_mirror]
      exact hw
    refine ⟨mirror w, hw', ?_⟩
    rw [distTo_eq l m hlm _ hw', mirror_mirror, dist_eq_F m l (by omega) w hw]

/-- Mirror reading of Theorem 3: the largest distance to `0^(n/2) 1^(n - n/2)`, by the class of
`n` mod `4`: `8 G'(n) = n^2 + 8`, `n^2 + 7`, `n^2 + 2n`, `(n+1)^2`. -/
theorem eight_mul_godNumberTo (n : ℕ) (hn : 3 ≤ n) :
    (n % 4 = 0 → 8 * eccTo (n / 2) (n - n / 2) = n ^ 2 + 8) ∧
    (n % 4 = 1 → 8 * eccTo (n / 2) (n - n / 2) = n ^ 2 + 7) ∧
    (n % 4 = 2 → 8 * eccTo (n / 2) (n - n / 2) = n ^ 2 + 2 * n) ∧
    (n % 4 = 3 → 8 * eccTo (n / 2) (n - n / 2) = (n + 1) ^ 2) := by
  rw [eccTo_eq _ _ (by omega), ecc_eq _ _ (by omega) (by omega)]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q := ⟨n / 4, by omega⟩
    rw [show 4 * q / 2 = 2 * q by omega, show 4 * q - 2 * q = 2 * q by omega,
      show (2 * q + 1) / 2 = q by omega, if_pos (by omega)]
    ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 1 := ⟨n / 4, by omega⟩
    rw [show (4 * q + 1) / 2 = 2 * q by omega, show 4 * q + 1 - 2 * q = 2 * q + 1 by omega,
      show (2 * q + 1) / 2 = q by omega, if_pos (by omega)]
    ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 2 := ⟨n / 4, by omega⟩
    rw [show (4 * q + 2) / 2 = 2 * q + 1 by omega,
      show 4 * q + 2 - (2 * q + 1) = 2 * q + 1 by omega,
      show (2 * q + 1 + 1) / 2 = q + 1 by omega, if_neg (by omega)]
    ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 3 := ⟨n / 4, by omega⟩
    rw [show (4 * q + 3) / 2 = 2 * q + 1 by omega,
      show 4 * q + 3 - (2 * q + 1) = 2 * q + 2 by omega,
      show (2 * q + 1 + 1) / 2 = q + 1 by omega, if_neg (by omega)]
    ring

end DirectedBinaryThreeCycles
