import Mathlib

/-!
Conjecture 13 of Chervov et al., arXiv 2509.19162v2 (the CayleyPy growth paper)

Section: Growth of Reversals and Transposons on binary cosets.

Setting. A state is a binary word of length `n` (a `List Bool`; `false` is 0, `true` is 1) with
exactly `⌊n/2⌋` zeros. The initial state is the sorted word `0…01…1`. Two generator sets act on
states: all reversals of a contiguous segment of length at least 2, and all transposons (block
transpositions: cut a nonempty segment out and reinsert it elsewhere, which is the same as
swapping two adjacent nonempty blocks). The distance of a state is the least number of moves
taking the sorted word to it, and the growth `a(n,k)` is the number of states at distance `k`.

Results, for both generator sets:
* key fact: the distance of a state equals its number of descents (adjacent pairs `1,0`);
* part 1: the two growth functions coincide;
* part 2: God's number (the largest distance) is `⌊n/2⌋`;
* part 3: `a(n,k) = C(⌊n/2⌋,k) C(⌈n/2⌉,k)`, that is `C(m,k)^2` for `n = 2m` and
  `C(m,k) C(m+1,k)` for `n = 2m+1`;
* part 4: `⌊(n+1)/4⌋` is a mode; it is the only mode unless `n % 4 = 2`, in which case
  `⌊(n+1)/4⌋ + 1` is a second mode and there are no others;
* part 5: the mean is `⌊n/2⌋⌈n/2⌉/n` (exactly `n/4` for even `n`), `mean - n/4 → 0` and
  `mean / (n/4) → 1`;
* part 6: the only antipode for even `n = 2m` is `1010…10`; for odd `n = 2m+1` there are exactly
  `m+1` antipodes, the words `(10)^i 1 (10)^(m-i)` with `0 ≤ i ≤ m`;
* part 7: the skewness is `0` for every even `n`, has an explicit closed form for odd `n`, and
  tends to `0`;
* part 8: the excess kurtosis `μ4/σ^4 - 3` is an explicit rational function of `n` for `n ≥ 4`
  and tends to `0`.

* part 9: the distance distribution tends to a Gaussian law: for every real `x`, the proportion
  of states with `distance - mean ≤ x sqrt(variance)` tends to `Φ(x)`, the CDF of the standard
  Gaussian (`part9_gaussian`); equivalently, the normalized distance of a uniformly random state
  converges in distribution to `N(0,1)` (`part9_tendstoInDistribution`).

Proof of part 9 (at the end of the file). The weights `w(k) = C(A,k) C(B,k)`, `A = ⌊n/2⌋`,
`B = ⌈n/2⌉`, satisfy `(k+1)^2 w(k+1) = (A-k)(B-k) w(k)`; with `μ = AB/n` and
`σ^2 = A^2 B^2/(n^2 (n-1))` (the exact mean and variance) the bounds
`|log(1+y) - y| ≤ 2 y^2` give the local limit `|log w(k) - log w(⌊μ⌋) + (k-μ)^2/(2σ^2)| ≤
16 (L+1)^3 / σ` on every window `|k - μ| ≤ L σ` (`local_core`). Riemann sums of the Gaussian
density over lattice windows (`riemann_phi`) then give the mass of every window up to a common
factor (`window_tendsto`); this factor cancels in the ratio of two windows, Chebyshev's
inequality bounds the tails by `1/L^2`, and `L → ∞` finishes the proof (`cdf_tendsto`). The
Gaussian facts (`phi`, `riemann_phi`, `cdf_gaussian_sub'`, the bridge
`tendstoInDistribution_finiteLaw`) are in the section `PhiLemmas`.
-/

namespace CayleyPyConj13

open Finset Filter Topology

/-! The statement: states, moves, distance, growth and its statistics -/

/-- A state of the binary coset: a word of length `n` with exactly `⌊n/2⌋` zeros. -/
def IsCosetWord (n : ℕ) (w : List Bool) : Prop :=
  w.length = n ∧ w.count false = n / 2

/-- The initial state: `⌊n/2⌋` zeros followed by `n - ⌊n/2⌋` ones. -/
def start (n : ℕ) : List Bool :=
  List.replicate (n / 2) false ++ List.replicate (n - n / 2) true

/-- One reversal move: reverse a contiguous segment `v` of length at least 2
(the generator `r_{i,j}` with `i < j`). -/
def RevMove (w w' : List Bool) : Prop :=
  ∃ u v x : List Bool, 2 ≤ v.length ∧ w = u ++ v ++ x ∧ w' = u ++ v.reverse ++ x

/-- One transposon move (block transposition): the nonempty segment `v` is cut out and
reinserted after the nonempty segment `x` that followed it; equivalently `x` moves in front of
`v`. Every way of cutting a segment and reinserting it elsewhere has this form. -/
def TransMove (w w' : List Bool) : Prop :=
  ∃ u v x y : List Bool, v ≠ [] ∧ x ≠ [] ∧ w = u ++ v ++ x ++ y ∧ w' = u ++ x ++ v ++ y

/-- `ReachIn move k a b`: the word `b` is obtained from `a` by exactly `k` moves. -/
def ReachIn (move : List Bool → List Bool → Prop) : ℕ → List Bool → List Bool → Prop
  | 0, a, b => a = b
  | k + 1, a, c => ∃ b, ReachIn move k a b ∧ move b c

/-- The distance of `w` from the initial state: the least number of moves reaching `w`. -/
noncomputable def dist (move : List Bool → List Bool → Prop) (n : ℕ) (w : List Bool) : ℕ :=
  sInf {k | ReachIn move k (start n) w}

/-- The growth `a(n,k)`: the number of states at distance `k`. -/
noncomputable def growth (move : List Bool → List Bool → Prop) (n k : ℕ) : ℕ :=
  Set.ncard {w | IsCosetWord n w ∧ dist move n w = k}

/-- God's number: the largest distance of a state. -/
noncomputable def godNumber (move : List Bool → List Bool → Prop) (n : ℕ) : ℕ :=
  sSup {d | ∃ w, IsCosetWord n w ∧ dist move n w = d}

/-- The number of descents of a word: adjacent pairs `1,0` (`true` then `false`). -/
def descents : List Bool → ℕ
  | a :: b :: l => (if a = true ∧ b = false then 1 else 0) + descents (b :: l)
  | _ => 0

/-- `alt m` is `1010…10`, that is `m` copies of `1,0`. -/
def alt : ℕ → List Bool
  | 0 => []
  | m + 1 => true :: false :: alt m

/-- The word `(10)^i 1 (10)^(m-i)` of length `2m+1`. -/
def oddAntipode (m i : ℕ) : List Bool := alt i ++ true :: alt (m - i)

/-- The total mass of the growth sequence, `∑_{k ≤ n} a(n,k)` (the number of states;
every distance is at most `n`, in fact at most `⌊n/2⌋`). -/
noncomputable def total (move : List Bool → List Bool → Prop) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), (growth move n k : ℝ)

/-- The mean distance, `∑ k a(n,k) / ∑ a(n,k)`. -/
noncomputable def mean (move : List Bool → List Bool → Prop) (n : ℕ) : ℝ :=
  (∑ k ∈ range (n + 1), (k : ℝ) * growth move n k) / total move n

/-- The `r`-th central moment of the distance distribution. -/
noncomputable def centralMoment (move : List Bool → List Bool → Prop) (n r : ℕ) : ℝ :=
  (∑ k ∈ range (n + 1), ((k : ℝ) - mean move n) ^ r * growth move n k) / total move n

/-- The variance of the distance distribution. -/
noncomputable def variance (move : List Bool → List Bool → Prop) (n : ℕ) : ℝ :=
  centralMoment move n 2

/-- The skewness `μ3 / σ^3` of the distance distribution. -/
noncomputable def skewness (move : List Bool → List Bool → Prop) (n : ℕ) : ℝ :=
  centralMoment move n 3 / Real.sqrt (variance move n) ^ 3

/-- The excess kurtosis `μ4 / σ^4 - 3` of the distance distribution (it is `0` for a
Gaussian law). -/
noncomputable def kurtosis (move : List Bool → List Bool → Prop) (n : ℕ) : ℝ :=
  centralMoment move n 4 / variance move n ^ 2 - 3


/-! Descents and junctions -/

def J (x y : Option Bool) : ℕ := if x = some true ∧ y = some false then 1 else 0

def val (x : Option Bool) : ℕ := if x = some true then 1 else 0

lemma descents_nil : descents [] = 0 := rfl

lemma descents_cons (a : Bool) (l : List Bool) :
    descents (a :: l) = J (some a) l.head? + descents l := by
  cases l with
  | nil => simp [descents, J]
  | cons b l => simp [descents, J]

lemma descents_append (p q : List Bool) :
    descents (p ++ q) = descents p + descents q + J p.getLast? q.head? := by
  induction p with
  | nil => simp [descents_nil, J]
  | cons a p ih =>
    rw [List.cons_append, descents_cons, descents_cons, ih]
    cases p with
    | nil => simp [J, descents_nil]; omega
    | cons b p => simp; omega

lemma descents_replicate (k : ℕ) (b : Bool) : descents (List.replicate k b) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, descents_cons, ih]
    cases k <;> simp [J, List.replicate_succ]

lemma descents_false_cons (l : List Bool) : descents (false :: l) = descents l := by
  rw [descents_cons]; simp [J]

lemma descents_true_true (l : List Bool) :
    descents (true :: true :: l) = descents (true :: l) := by
  rw [descents_cons]; simp [J]

lemma descents_true_false (l : List Bool) :
    descents (true :: false :: l) = descents l + 1 := by
  rw [descents_cons, descents_false_cons]; simp [J]; omega

lemma descents_reverse (v : List Bool) :
    descents v.reverse + val v.head? = descents v + val v.getLast? := by
  induction v with
  | nil => simp
  | cons a v ih =>
    have h1 : descents [a] = 0 := rfl
    rw [List.reverse_cons, descents_append, descents_cons a v, h1]
    cases v with
    | nil => simp [descents_nil, J, val]
    | cons b v =>
      simp only [List.getLast?_reverse, List.head?_cons, List.getLast?_cons_cons] at ih ⊢
      cases a <;> cases b <;> simp [J, val] at ih ⊢ <;> omega

lemma descents_three (u v x : List Bool) (hv : v ≠ []) :
    descents (u ++ v ++ x) = descents u + descents v + descents x
      + J u.getLast? v.head? + J v.getLast? x.head? := by
  rw [descents_append, descents_append, List.getLast?_append_of_ne_nil _ hv]
  omega

lemma descents_four (u v x y : List Bool) (hv : v ≠ []) (hx : x ≠ []) :
    descents (u ++ v ++ x ++ y) = descents u + descents v + descents x + descents y
      + J u.getLast? v.head? + J v.getLast? x.head? + J x.getLast? y.head? := by
  rw [descents_append, descents_three u v x hv, List.getLast?_append_of_ne_nil _ hx]
  omega

lemma pure_trans : ∀ a b c d e f : Option Bool,
    J a d + J e b + J c f ≤ J a b + J c d + J e f + 1 := by decide

lemma pure_rev : ∀ a b c d : Option Bool,
    val c + J a c + J b d ≤ J a b + J c d + 1 + val b := by decide


/-! Move sets with the three properties used below -/

/-- The properties of a move set used in the proofs: moves preserve length and the number of
zeros, change the number of descents by at most one upwards, and allow the block swap
`0^r 1^q ↦ 1^q 0^r`. -/
structure GoodMove (move : List Bool → List Bool → Prop) : Prop where
  length_eq : ∀ w w', move w w' → w'.length = w.length
  count_eq : ∀ w w', move w w' → w'.count false = w.count false
  descents_le : ∀ w w', move w w' → descents w' ≤ descents w + 1
  swap : ∀ u z : List Bool, ∀ q r : ℕ, 0 < q → 0 < r →
    move (u ++ List.replicate r false ++ List.replicate q true ++ z)
      (u ++ List.replicate q true ++ List.replicate r false ++ z)

lemma goodMove_rev : GoodMove RevMove where
  length_eq := by
    rintro w w' ⟨u, v, x, -, rfl, rfl⟩; simp
  count_eq := by
    rintro w w' ⟨u, v, x, -, rfl, rfl⟩; simp [List.count_append, List.count_reverse]
  descents_le := by
    rintro w w' ⟨u, v, x, hv, rfl, rfl⟩
    have hv0 : v ≠ [] := by rintro rfl; simp at hv
    have hr0 : v.reverse ≠ [] := by simpa using hv0
    rw [descents_three _ _ _ hv0, descents_three _ _ _ hr0, List.head?_reverse,
      List.getLast?_reverse]
    have h1 := descents_reverse v
    have h2 := pure_rev u.getLast? v.head? v.getLast? x.head?
    omega
  swap := by
    intro u z q r hq hr
    refine ⟨u, List.replicate r false ++ List.replicate q true, z, ?_, ?_, ?_⟩
    · simp; omega
    · simp
    · simp

lemma goodMove_trans : GoodMove TransMove where
  length_eq := by
    rintro w w' ⟨u, v, x, y, -, -, rfl, rfl⟩; simp; omega
  count_eq := by
    rintro w w' ⟨u, v, x, y, -, -, rfl, rfl⟩; simp [List.count_append]; omega
  descents_le := by
    rintro w w' ⟨u, v, x, y, hv, hx, rfl, rfl⟩
    rw [descents_four _ _ _ _ hv hx, descents_four _ _ _ _ hx hv]
    have h2 := pure_trans u.getLast? v.head? v.getLast? x.head? x.getLast? y.head?
    omega
  swap := by
    intro u z q r hq hr
    refine ⟨u, List.replicate r false, List.replicate q true, z, ?_, ?_, rfl, rfl⟩
    · simp; omega
    · simp; omega


/-! The distance equals the number of descents -/

lemma J_some_true (x : Option Bool) : J x (some true) = 0 := by simp [J]

lemma getLast?_replicate_false (p : ℕ) :
    J (List.replicate p false).getLast? (some false) = 0 := by
  cases p <;> simp [J, List.getLast?_replicate]

lemma descents_start (n : ℕ) : descents (start n) = 0 := by
  unfold start
  rw [descents_append, descents_replicate, descents_replicate]
  cases h : n / 2 <;> simp [J, List.getLast?_replicate]

lemma sorted_of_descents_zero : ∀ w : List Bool, descents w = 0 →
    ∃ a b : ℕ, w = List.replicate a false ++ List.replicate b true
  | [], _ => ⟨0, 0, rfl⟩
  | false :: w, h => by
    rw [descents_false_cons] at h
    obtain ⟨a, b, rfl⟩ := sorted_of_descents_zero w h
    exact ⟨a + 1, b, by simp [List.replicate_succ]⟩
  | true :: w, h => by
    rw [descents_cons] at h
    have h1 : descents w = 0 := by omega
    have h2 : J (some true) w.head? = 0 := by omega
    obtain ⟨a, b, rfl⟩ := sorted_of_descents_zero w h1
    cases a with
    | zero => exact ⟨0, b + 1, by simp [List.replicate_succ]⟩
    | succ a => simp [J, List.replicate_succ] at h2

lemma span_replicate (b : Bool) : ∀ l : List Bool,
    ∃ k : ℕ, ∃ rest : List Bool, l = List.replicate k b ++ rest ∧ rest.head? ≠ some b
  | [] => ⟨0, [], rfl, by simp⟩
  | c :: l => by
    by_cases hc : c = b
    · obtain ⟨k, rest, rfl, h⟩ := span_replicate b l
      exact ⟨k + 1, rest, by simp [List.replicate_succ, hc], h⟩
    · exact ⟨0, c :: l, rfl, by simpa using hc⟩

lemma decomp : ∀ w : List Bool, 0 < descents w →
    ∃ p q r : ℕ, ∃ z : List Bool, 0 < q ∧ 0 < r ∧
      w = List.replicate p false ++ List.replicate q true ++ List.replicate r false ++ z ∧
      z.head? ≠ some false
  | [], h => by simp [descents_nil] at h
  | false :: w, h => by
    rw [descents_false_cons] at h
    obtain ⟨p, q, r, z, hq, hr, rfl, hz⟩ := decomp w h
    exact ⟨p + 1, q, r, z, hq, hr, by simp [List.replicate_succ], hz⟩
  | true :: w, h => by
    obtain ⟨k, rest, hw, hrest⟩ := span_replicate true w
    subst hw
    cases rest with
    | nil =>
      have : true :: (List.replicate k true ++ []) = List.replicate (k + 1) true := by
        simp [List.replicate_succ]
      rw [this, descents_replicate] at h
      exact absurd h (lt_irrefl 0)
    | cons c rest =>
      have hc : c = false := by
        cases c
        · rfl
        · simp at hrest
      subst hc
      obtain ⟨r, z, hz, hzh⟩ := span_replicate false (false :: rest)
      have hr : 0 < r := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · subst h0; simp at hz; subst hz; simp at hzh
        · exact h0
      refine ⟨0, k + 1, r, z, by omega, hr, ?_, hzh⟩
      rw [List.replicate_succ]
      simp [hz]

lemma descents_before (p q r : ℕ) (z : List Bool) (hq : 0 < q) (hr : 0 < r) :
    descents (List.replicate p false ++ List.replicate q true ++ List.replicate r false ++ z)
      = descents z + 1 := by
  have hq' : List.replicate q true ≠ [] := by simp; omega
  have hr' : List.replicate r false ≠ [] := by simp; omega
  rw [descents_four _ _ _ _ hq' hr', descents_replicate, descents_replicate, descents_replicate]
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt hq
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hr
  simp [J, List.getLast?_replicate, List.head?_replicate]

lemma descents_after (p q r : ℕ) (z : List Bool) (hq : 0 < q) (hr : 0 < r)
    (hz : z.head? ≠ some false) :
    descents (List.replicate p false ++ List.replicate r false ++ List.replicate q true ++ z)
      = descents z := by
  have hq' : List.replicate q true ≠ [] := by simp; omega
  have hr' : List.replicate r false ≠ [] := by simp; omega
  rw [descents_four _ _ _ _ hr' hq', descents_replicate, descents_replicate, descents_replicate]
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt hq
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hr
  have : J (some true) z.head? = 0 := by simp [J, hz]
  have h2 := getLast?_replicate_false p
  simp [J_some_true, List.getLast?_replicate, List.head?_replicate, this] at h2 ⊢
  split_ifs <;> simp [J]

lemma reach_descents_le {move : List Bool → List Bool → Prop} (hm : GoodMove move) (n : ℕ) :
    ∀ k w, ReachIn move k (start n) w → descents w ≤ k
  | 0, w, h => by
    simp only [ReachIn] at h; subst h; simp [descents_start]
  | k + 1, w, ⟨b, hb, hbw⟩ => by
    have := reach_descents_le hm n k b hb
    have := hm.descents_le b w hbw
    omega

lemma reach_of_descents {move : List Bool → List Bool → Prop} (hm : GoodMove move) (n : ℕ) :
    ∀ d w, descents w = d → IsCosetWord n w → ReachIn move d (start n) w
  | 0, w, hd, ⟨hl, hc⟩ => by
    obtain ⟨a, b, rfl⟩ := sorted_of_descents_zero w hd
    simp [List.count_replicate] at hl hc
    show _ = _
    unfold start
    rw [← hc]
    congr 2
    omega
  | d + 1, w, hd, ⟨hl, hc⟩ => by
    obtain ⟨p, q, r, z, hq, hr, rfl, hz⟩ := decomp w (by omega)
    have hD := descents_before p q r z hq hr
    refine ⟨List.replicate p false ++ List.replicate r false ++ List.replicate q true ++ z,
      reach_of_descents hm n d _ ?_ ?_, hm.swap _ z q r hq hr⟩
    · rw [descents_after p q r z hq hr hz]; omega
    · constructor
      · simp at hl ⊢; omega
      · simp [List.count_append, List.count_replicate] at hc ⊢; omega

theorem dist_eq_descents {move : List Bool → List Bool → Prop} (hm : GoodMove move) (n : ℕ)
    (w : List Bool) (hw : IsCosetWord n w) : dist move n w = descents w := by
  have hmem : descents w ∈ {k | ReachIn move k (start n) w} :=
    reach_of_descents hm n _ w rfl hw
  apply le_antisymm (Nat.sInf_le hmem)
  exact le_csInf ⟨_, hmem⟩ (fun k hk => reach_descents_le hm n k w hk)


/-! Counting words by descents -/

def allWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (allWords n).image (List.cons false) ∪ (allWords n).image (List.cons true)

lemma mem_allWords : ∀ (n : ℕ) (w : List Bool), w ∈ allWords n ↔ w.length = n
  | 0, w => by cases w <;> simp [allWords]
  | n + 1, [] => by simp [allWords]
  | n + 1, b :: w => by cases b <;> simp [allWords, mem_allWords n w]

lemma card_filter_allWords_succ (n : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    ((allWords (n + 1)).filter P).card =
      ((allWords n).filter (fun w => P (false :: w))).card +
      ((allWords n).filter (fun w => P (true :: w))).card := by
  rw [allWords, filter_union, card_union_of_disjoint, filter_image, filter_image,
    card_image_of_injective _ List.cons_injective, card_image_of_injective _ List.cons_injective]
  rw [Finset.disjoint_left]
  intro w h1 h2
  simp only [mem_image, mem_filter] at h1 h2
  obtain ⟨⟨a, -, rfl⟩, -⟩ := h1
  obtain ⟨⟨b, -, h⟩, -⟩ := h2
  simp at h

def Q (n a k : ℕ) : ℕ :=
  ((allWords n).filter (fun w => w.count false = a ∧ descents w = k)).card

def T (n a k : ℕ) : ℕ :=
  ((allWords n).filter (fun w => w.count false = a ∧ descents (true :: w) = k)).card

lemma Q_zero (a k : ℕ) : Q 0 a k = if a = 0 ∧ k = 0 then 1 else 0 := by
  unfold Q allWords
  rw [filter_singleton]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨h1.1.symm, h1.2.symm⟩ h2
  · exact absurd (by obtain ⟨rfl, rfl⟩ := h2; exact ⟨rfl, rfl⟩) h1
  · rfl

lemma T_zero (a k : ℕ) : T 0 a k = if a = 0 ∧ k = 0 then 1 else 0 := by
  unfold T allWords
  rw [filter_singleton]
  have hd : descents [true] = 0 := rfl
  simp only [hd, List.count_nil]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨h1.1.symm, h1.2.symm⟩ h2
  · exact absurd (by obtain ⟨rfl, rfl⟩ := h2; exact ⟨rfl, rfl⟩) h1
  · rfl

lemma Q_succ (n a k : ℕ) : Q (n + 1) a k =
    ((allWords n).filter (fun w => w.count false + 1 = a ∧ descents w = k)).card + T n a k := by
  unfold Q T
  rw [card_filter_allWords_succ]
  congr 2
  ext w; simp [descents_false_cons]

lemma T_succ (n a k : ℕ) : T (n + 1) a k =
    ((allWords n).filter (fun w => w.count false + 1 = a ∧ descents w + 1 = k)).card
      + T n a k := by
  unfold T
  rw [card_filter_allWords_succ]
  congr 2
  · ext w; simp [descents_true_false]
  · ext w; simp [descents_true_true]

lemma Q_gt (n a k : ℕ) (h : n < a) : Q n a k = 0 := by
  unfold Q
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro w hw ⟨hc, -⟩
  rw [mem_allWords] at hw
  have := List.count_le_length (a := false) (l := w)
  omega

def Tf (n : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _ + 1, 0 => 0
  | a + 1, k + 1 => a.choose k * (n - a).choose (k + 1)

lemma card_shift_zero (n : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    ((allWords n).filter (fun w => w.count false + 1 = 0 ∧ P w)).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]; intro w _ h; omega

lemma QT_formula : ∀ n : ℕ, (∀ a k, a ≤ n → Q n a k = a.choose k * (n - a).choose k) ∧
    (∀ a k, T n a k = Tf n a k)
  | 0 => by
    refine ⟨fun a k ha => ?_, fun a k => ?_⟩
    · obtain rfl : a = 0 := by omega
      rw [Q_zero]; cases k <;> simp
    · rw [T_zero]; cases a <;> cases k <;> simp [Tf]
  | n + 1 => by
    obtain ⟨hQ, hT⟩ := QT_formula n
    refine ⟨fun a k ha => ?_, fun a k => ?_⟩
    · rw [Q_succ]
      cases a with
      | zero =>
        rw [card_shift_zero n, hT]; cases k <;> simp [Tf]
      | succ a =>
        have e : ((allWords n).filter (fun w => w.count false + 1 = a + 1 ∧ descents w = k)).card
            = Q n a k := by unfold Q; congr 1; ext w; simp
        rw [e, hQ a k (by omega), hT]
        have e2 : n + 1 - (a + 1) = n - a := by omega
        rw [e2]
        cases k with
        | zero => simp [Tf]
        | succ k => simp only [Tf, Nat.choose_succ_succ']; ring
    · rw [T_succ]
      cases a with
      | zero =>
        rw [card_shift_zero n, hT]; simp [Tf]
      | succ a =>
        cases k with
        | zero =>
          have e : ((allWords n).filter
              (fun w => w.count false + 1 = a + 1 ∧ descents w + 1 = 0)).card = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]; intro w _ h; omega
          rw [e, hT]; simp [Tf]
        | succ k =>
          have e : ((allWords n).filter
              (fun w => w.count false + 1 = a + 1 ∧ descents w + 1 = k + 1)).card
              = Q n a k := by unfold Q; congr 1; ext w; simp
          rw [e, hT]
          simp only [Tf]
          rcases Nat.lt_or_ge n a with h | h
          · rw [Q_gt n a k h]
            have e1 : n - a = 0 := by omega
            have e2 : n + 1 - a = 0 := by omega
            simp [e1, e2]
          · rw [hQ a k h]
            have e2 : n + 1 - a = (n - a) + 1 := by omega
            rw [e2, Nat.choose_succ_succ']
            ring

lemma growth_eq_Q {move : List Bool → List Bool → Prop} (hm : GoodMove move) (n k : ℕ) :
    growth move n k = Q n (n / 2) k := by
  unfold growth Q
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, coe_filter, mem_allWords]
  constructor
  · rintro ⟨hw, hd⟩
    rw [dist_eq_descents hm n w hw] at hd
    exact ⟨hw.1, hw.2, hd⟩
  · rintro ⟨hl, hc, hd⟩
    exact ⟨⟨hl, hc⟩, by rw [dist_eq_descents hm n w ⟨hl, hc⟩]; exact hd⟩

theorem growth_formula {move : List Bool → List Bool → Prop} (hm : GoodMove move) (n k : ℕ) :
    growth move n k = (n / 2).choose k * (n - n / 2).choose k := by
  rw [growth_eq_Q hm, (QT_formula n).1 _ _ (Nat.div_le_self n 2)]


/-! God's number and antipodes -/

lemma descents_le_count : ∀ w : List Bool,
    descents w + (if w.head? = some false then 1 else 0) ≤ w.count false
  | [] => by simp [descents_nil]
  | a :: w => by
    have ih := descents_le_count w
    rw [descents_cons]
    cases a <;> cases h : w.head? with
    | none => simp [J, h] at ih ⊢; omega
    | some b => cases b <;> simp [J, h] at ih ⊢ <;> omega

lemma dist_le {move : List Bool → List Bool → Prop} (hm : GoodMove move) (n : ℕ)
    (w : List Bool) (hw : IsCosetWord n w) : dist move n w ≤ n / 2 := by
  rw [dist_eq_descents hm n w hw, ← hw.2]
  have := descents_le_count w
  omega

lemma exists_far {move : List Bool → List Bool → Prop} (hm : GoodMove move) (n : ℕ) :
    ∃ w, IsCosetWord n w ∧ dist move n w = n / 2 := by
  have h : growth move n (n / 2) ≠ 0 := by
    rw [growth_formula hm, Nat.choose_self, one_mul]
    exact (Nat.choose_pos (by omega)).ne'
  exact Set.nonempty_of_ncard_ne_zero h

lemma godNumber_eq {move : List Bool → List Bool → Prop} (hm : GoodMove move) (n : ℕ) :
    godNumber move n = n / 2 := by
  obtain ⟨w, hw, hd⟩ := exists_far hm n
  have hub : n / 2 ∈ upperBounds {d | ∃ w, IsCosetWord n w ∧ dist move n w = d} := by
    rintro d ⟨v, hv, rfl⟩
    exact dist_le hm n v hv
  have hmem : n / 2 ∈ {d | ∃ w, IsCosetWord n w ∧ dist move n w = d} := ⟨w, hw, hd⟩
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)

lemma alt_length (m : ℕ) : (alt m).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [alt, ih]; ring

lemma alt_count (m : ℕ) : (alt m).count false = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [alt, ih]

lemma alt_descents (m : ℕ) : descents (alt m) = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [alt, descents_true_false, ih]

lemma alt_head (m : ℕ) : (alt m).head? ≠ some false := by
  cases m <;> simp [alt]

lemma oddAntipode_descents (m i : ℕ) (hi : i ≤ m) : descents (oddAntipode m i) = m := by
  unfold oddAntipode
  rw [descents_append, descents_cons, alt_descents, alt_descents]
  have h1 : J (some true) (alt (m - i)).head? = 0 := by
    have := alt_head (m - i); simp [J, this]
  have h2 : J (alt i).getLast? (some true) = 0 := J_some_true _
  simp only [List.head?_cons]
  rw [h1, h2]; omega

def leadPairs : List Bool → ℕ
  | true :: false :: l => leadPairs l + 1
  | _ => 0

lemma leadPairs_alt (i j : ℕ) : leadPairs (alt i ++ true :: alt j) = i := by
  induction i with
  | zero => cases j <;> simp [alt, leadPairs]
  | succ i ih => simp [alt, leadPairs, ih]

lemma oddAntipode_injective (m : ℕ) : Function.Injective (oddAntipode m) := by
  intro i j h
  have := congrArg leadPairs h
  simpa [oddAntipode, leadPairs_alt] using this

lemma oddAntipode_coset (m i : ℕ) (hi : i ≤ m) : IsCosetWord (2 * m + 1) (oddAntipode m i) := by
  unfold oddAntipode
  constructor
  · simp [alt_length]; omega
  · simp [List.count_append, alt_count]; omega

lemma antipodes_even {move : List Bool → List Bool → Prop} (hm : GoodMove move) (m : ℕ) :
    {w | IsCosetWord (2 * m) w ∧ dist move (2 * m) w = m} = {alt m} := by
  have hcard : growth move (2 * m) m = 1 := by
    rw [growth_formula hm]
    have h1 : 2 * m / 2 = m := by omega
    have h2 : 2 * m - m = m := by omega
    rw [h1, h2, Nat.choose_self]
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hcard
  have hc : IsCosetWord (2 * m) (alt m) := ⟨alt_length m, by rw [alt_count]; omega⟩
  have hmem : alt m ∈ {w | IsCosetWord (2 * m) w ∧ dist move (2 * m) w = m} :=
    ⟨hc, by rw [dist_eq_descents hm _ _ hc, alt_descents]⟩
  rw [hx] at hmem ⊢
  rw [Set.mem_singleton_iff.mp hmem]

lemma antipodes_odd {move : List Bool → List Bool → Prop} (hm : GoodMove move) (m : ℕ) :
    {w | IsCosetWord (2 * m + 1) w ∧ dist move (2 * m + 1) w = m} =
      {w | ∃ i ≤ m, w = oddAntipode m i} := by
  have hcard : growth move (2 * m + 1) m = m + 1 := by
    rw [growth_formula hm]
    have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : 2 * m + 1 - m = m + 1 := by omega
    rw [h1, h2, Nat.choose_self, Nat.choose_succ_self_right, one_mul]
  have hF : {w | ∃ i ≤ m, w = oddAntipode m i} =
      ↑((Finset.range (m + 1)).image (oddAntipode m)) := by
    ext w
    simp only [Set.mem_ofPred_eq, coe_image, coe_range, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
  have hFcard : Set.ncard {w | ∃ i ≤ m, w = oddAntipode m i} = m + 1 := by
    rw [hF, Set.ncard_coe_finset, card_image_of_injective _ (oddAntipode_injective m),
      card_range]
  have hsub : {w | ∃ i ≤ m, w = oddAntipode m i} ⊆
      {w | IsCosetWord (2 * m + 1) w ∧ dist move (2 * m + 1) w = m} := by
    rintro w ⟨i, hi, rfl⟩
    exact ⟨oddAntipode_coset m i hi,
      by rw [dist_eq_descents hm _ _ (oddAntipode_coset m i hi), oddAntipode_descents m i hi]⟩
  have hfin : {w | IsCosetWord (2 * m + 1) w ∧ dist move (2 * m + 1) w = m}.Finite :=
    Set.finite_of_ncard_ne_zero (by
      show growth move (2 * m + 1) m ≠ 0
      rw [hcard]; omega)
  refine (Set.eq_of_subset_of_ncard_le hsub ?_ hfin).symm
  show growth move (2 * m + 1) m ≤ _
  rw [hcard, hFcard]


/-! Unimodality of `C(A,k) C(B,k)` -/

lemma ratio (A B k : ℕ) :
    A.choose (k + 1) * B.choose (k + 1) * ((k + 1) * (k + 1)) =
      A.choose k * B.choose k * ((A - k) * (B - k)) := by
  have h1 := Nat.choose_succ_right_eq A k
  have h2 := Nat.choose_succ_right_eq B k
  calc A.choose (k + 1) * B.choose (k + 1) * ((k + 1) * (k + 1))
      = (A.choose (k + 1) * (k + 1)) * (B.choose (k + 1) * (k + 1)) := by ring
    _ = (A.choose k * (A - k)) * (B.choose k * (B - k)) := by rw [h1, h2]
    _ = A.choose k * B.choose k * ((A - k) * (B - k)) := by ring

lemma step_up_strict (A B k : ℕ) (h : (k + 1) * (k + 1) < (A - k) * (B - k)) :
    A.choose k * B.choose k < A.choose (k + 1) * B.choose (k + 1) := by
  have hA : k ≤ A := by
    by_contra hc; rw [show A - k = 0 by omega] at h; simp at h
  have hB : k ≤ B := by
    by_contra hc; rw [show B - k = 0 by omega] at h; simp at h
  have hpos : 0 < A.choose k * B.choose k :=
    Nat.mul_pos (Nat.choose_pos hA) (Nat.choose_pos hB)
  apply Nat.lt_of_mul_lt_mul_right (a := (k + 1) * (k + 1))
  rw [ratio]
  exact Nat.mul_lt_mul_of_pos_left h hpos

lemma step_down (A B k : ℕ) (h : (A - k) * (B - k) ≤ (k + 1) * (k + 1)) :
    A.choose (k + 1) * B.choose (k + 1) ≤ A.choose k * B.choose k := by
  apply Nat.le_of_mul_le_mul_right (c := (k + 1) * (k + 1)) _ (by positivity)
  rw [ratio]
  exact Nat.mul_le_mul_left _ h

lemma step_down_strict (A B k : ℕ) (h : (A - k) * (B - k) < (k + 1) * (k + 1))
    (hpos : 0 < A.choose k * B.choose k) :
    A.choose (k + 1) * B.choose (k + 1) < A.choose k * B.choose k := by
  apply Nat.lt_of_mul_lt_mul_right (a := (k + 1) * (k + 1))
  rw [ratio]
  exact Nat.mul_lt_mul_of_pos_left h hpos

lemma lt_of_up (f : ℕ → ℕ) (k0 : ℕ) (h : ∀ k < k0, f k < f (k + 1)) (k : ℕ) (hk : k < k0) :
    f k < f k0 := by
  suffices H : ∀ d j, j + d + 1 = k0 → f j < f k0 from H (k0 - k - 1) k (by omega)
  intro d
  induction d with
  | zero => intro j hj; subst hj; exact h j (by omega)
  | succ d ih => intro j hj; exact lt_trans (h j (by omega)) (ih (j + 1) (by omega))

lemma eq_of_flat (f : ℕ → ℕ) (k0 k1 : ℕ) (h : ∀ k, k0 ≤ k → k < k1 → f (k + 1) = f k)
    (k : ℕ) (hk0 : k0 ≤ k) (hk1 : k ≤ k1) : f k = f k0 := by
  suffices H : ∀ d, k0 + d ≤ k1 → f (k0 + d) = f k0 from by
    have := H (k - k0) (by omega); rwa [show k0 + (k - k0) = k by omega] at this
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro hd
    rw [← add_assoc, h _ (by omega) (by omega), ih (by omega)]

lemma lt_of_down (f : ℕ → ℕ) (k1 : ℕ) (h : ∀ k, k1 ≤ k → f (k + 1) ≤ f k)
    (h0 : f (k1 + 1) < f k1) (k : ℕ) (hk : k1 < k) : f k < f k1 := by
  suffices H : ∀ d, f (k1 + 1 + d) < f k1 from by
    have := H (k - k1 - 1); rwa [show k1 + 1 + (k - k1 - 1) = k by omega] at this
  intro d
  induction d with
  | zero => simpa using h0
  | succ d ih => rw [← add_assoc]; exact lt_of_le_of_lt (h _ (by omega)) ih

lemma step_flat (A B k : ℕ) (h : (A - k) * (B - k) = (k + 1) * (k + 1)) :
    A.choose (k + 1) * B.choose (k + 1) = A.choose k * B.choose k := by
  apply Nat.eq_of_mul_eq_mul_right (m := (k + 1) * (k + 1)) (by positivity)
  rw [ratio, h]

lemma unimodal (A B k0 k1 : ℕ)
    (hup : ∀ k < k0, (k + 1) * (k + 1) < (A - k) * (B - k))
    (hflat : ∀ k, k0 ≤ k → k < k1 → (A - k) * (B - k) = (k + 1) * (k + 1))
    (hdown : ∀ k, k1 ≤ k → (A - k) * (B - k) < (k + 1) * (k + 1))
    (hk : k0 ≤ k1) (hpos : 0 < A.choose k1 * B.choose k1) :
    (∀ k < k0, A.choose k * B.choose k < A.choose k0 * B.choose k0) ∧
    (∀ k, k0 ≤ k → k ≤ k1 → A.choose k * B.choose k = A.choose k0 * B.choose k0) ∧
    (∀ k, k1 < k → A.choose k * B.choose k < A.choose k0 * B.choose k0) := by
  set f : ℕ → ℕ := fun k => A.choose k * B.choose k with hf
  have e1 : ∀ k, k0 ≤ k → k ≤ k1 → f k = f k0 :=
    eq_of_flat f k0 k1 (fun k h1 h2 => step_flat A B k (hflat k h1 h2))
  refine ⟨lt_of_up f k0 (fun k hk => step_up_strict A B k (hup k hk)), e1, ?_⟩
  intro k hk1
  have := lt_of_down f k1 (fun j hj => step_down A B j (hdown j hj).le)
    (step_down_strict A B k1 (hdown k1 le_rfl) hpos) k hk1
  rw [e1 k1 hk le_rfl] at this
  exact this

lemma lt_aux {a b c d : ℕ} (h1 : a ≤ c) (h2 : b < d) (hc : 0 < c) : a * b < c * d :=
  calc a * b ≤ c * b := Nat.mul_le_mul_right b h1
    _ < c * d := Nat.mul_lt_mul_of_pos_left h2 hc

lemma lt_aux' {a b c d : ℕ} (h1 : a < c) (h2 : b ≤ d) (hd : 0 < d) : a * b < c * d :=
  Nat.mul_lt_mul_of_lt_of_le h1 h2 hd

def modeTop (n : ℕ) : ℕ := if n % 4 = 2 then (n + 1) / 4 + 1 else (n + 1) / 4

lemma mode_shape (n : ℕ) :
    (∀ k < (n + 1) / 4, (n / 2).choose k * (n - n / 2).choose k <
      (n / 2).choose ((n + 1) / 4) * (n - n / 2).choose ((n + 1) / 4)) ∧
    (∀ k, (n + 1) / 4 ≤ k → k ≤ modeTop n → (n / 2).choose k * (n - n / 2).choose k =
      (n / 2).choose ((n + 1) / 4) * (n - n / 2).choose ((n + 1) / 4)) ∧
    (∀ k, modeTop n < k → (n / 2).choose k * (n - n / 2).choose k <
      (n / 2).choose ((n + 1) / 4) * (n - n / 2).choose ((n + 1) / 4)) := by
  have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hcases with h | h | h | h
  · have hB : n - n / 2 = 2 * (n / 4) := by omega
    have hA : n / 2 = 2 * (n / 4) := by omega
    have hk0 : (n + 1) / 4 = n / 4 := by omega
    have hk1 : modeTop n = n / 4 := by unfold modeTop; rw [if_neg (by omega)]; omega
    rw [hB, hA, hk0, hk1]
    exact unimodal _ _ _ _ (fun k hk => lt_aux (by omega) (by omega) (by omega))
      (fun k h1 h2 => by omega) (fun k hk => lt_aux' (by omega) (by omega) (by omega))
      le_rfl (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
  · have hB : n - n / 2 = 2 * (n / 4) + 1 := by omega
    have hA : n / 2 = 2 * (n / 4) := by omega
    have hk0 : (n + 1) / 4 = n / 4 := by omega
    have hk1 : modeTop n = n / 4 := by unfold modeTop; rw [if_neg (by omega)]; omega
    rw [hB, hA, hk0, hk1]
    exact unimodal _ _ _ _ (fun k hk => lt_aux (by omega) (by omega) (by omega))
      (fun k h1 h2 => by omega) (fun k hk => lt_aux' (by omega) (by omega) (by omega))
      le_rfl (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
  · have hB : n - n / 2 = 2 * (n / 4) + 1 := by omega
    have hA : n / 2 = 2 * (n / 4) + 1 := by omega
    have hk0 : (n + 1) / 4 = n / 4 := by omega
    have hk1 : modeTop n = n / 4 + 1 := by unfold modeTop; rw [if_pos (by omega)]; omega
    rw [hB, hA, hk0, hk1]
    refine unimodal _ _ _ _ (fun k hk => lt_aux (by omega) (by omega) (by omega))
      (fun k h1 h2 => ?_) (fun k hk => lt_aux' (by omega) (by omega) (by omega))
      (by omega) (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
    rw [show 2 * (n / 4) + 1 - k = k + 1 by omega]
  · have hB : n - n / 2 = 2 * (n / 4) + 2 := by omega
    have hA : n / 2 = 2 * (n / 4) + 1 := by omega
    have hk0 : (n + 1) / 4 = n / 4 + 1 := by omega
    have hk1 : modeTop n = n / 4 + 1 := by unfold modeTop; rw [if_neg (by omega)]; omega
    rw [hB, hA, hk0, hk1]
    exact unimodal _ _ _ _ (fun k hk => lt_aux (by omega) (by omega) (by omega))
      (fun k h1 h2 => by omega) (fun k hk => lt_aux' (by omega) (by omega) (by omega))
      le_rfl (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))


/-! Moments of the weights `C(A,k) C(B,k)` -/

noncomputable def wt (A B k : ℕ) : ℝ := (A.choose k : ℝ) * (B.choose k : ℝ)

noncomputable def S (A B L r : ℕ) : ℝ := ∑ k ∈ range (L + 1), (k : ℝ) ^ r * wt A B k

lemma choose_real (A k : ℕ) :
    (A.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (A.choose k : ℝ) * ((A : ℝ) - k) := by
  rcases le_or_gt k A with h | h
  · have h1 := Nat.choose_succ_right_eq A k
    have h2 : ((A - k : ℕ) : ℝ) = (A : ℝ) - k := Nat.cast_sub h
    rw [← h2]
    exact_mod_cast h1
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma wt_succ (A B k : ℕ) :
    wt A B (k + 1) * ((k : ℝ) + 1) ^ 2 = wt A B k * (((A : ℝ) - k) * ((B : ℝ) - k)) := by
  unfold wt
  have h1 := choose_real A k
  have h2 := choose_real B k
  calc (A.choose (k + 1) : ℝ) * (B.choose (k + 1) : ℝ) * ((k : ℝ) + 1) ^ 2
      = ((A.choose (k + 1) : ℝ) * ((k : ℝ) + 1)) * ((B.choose (k + 1) : ℝ) * ((k : ℝ) + 1)) := by
        ring
    _ = _ := by rw [h1, h2]; ring

lemma shift (A B L : ℕ) (hA : A ≤ L) (p : ℝ → ℝ) :
    ∑ k ∈ range (L + 1), wt A B k * ((k : ℝ) ^ 2 * p ((k : ℝ) - 1)) =
      ∑ k ∈ range (L + 1), wt A B k * (((A : ℝ) - k) * ((B : ℝ) - k) * p k) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have hlast : wt A B L * (((A : ℝ) - L) * ((B : ℝ) - L) * p L) = 0 := by
    rcases eq_or_lt_of_le hA with h | h
    · subst h; simp
    · simp [wt, Nat.choose_eq_zero_of_lt h]
  rw [hlast]
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  push_cast
  rw [add_sub_cancel_right]
  calc wt A B (k + 1) * (((k : ℝ) + 1) ^ 2 * p k)
      = (wt A B (k + 1) * ((k : ℝ) + 1) ^ 2) * p k := by ring
    _ = _ := by rw [wt_succ]; ring

lemma rel1 (A B L : ℕ) (hA : A ≤ L) :
    ((A : ℝ) + B) * S A B L 1 = (A : ℝ) * B * S A B L 0 := by
  have h := shift A B L hA (fun _ => 1)
  have e : ∑ k ∈ range (L + 1), wt A B k * (((A : ℝ) - k) * ((B : ℝ) - k) * 1) -
      ∑ k ∈ range (L + 1), wt A B k * ((k : ℝ) ^ 2 * 1) =
      (A : ℝ) * B * S A B L 0 - ((A : ℝ) + B) * S A B L 1 := by
    simp only [S, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  linarith

lemma rel2 (A B L : ℕ) (hA : A ≤ L) :
    ((A : ℝ) + B - 1) * S A B L 2 = (A : ℝ) * B * S A B L 1 := by
  have h := shift A B L hA (fun x => x)
  have e : ∑ k ∈ range (L + 1), wt A B k * (((A : ℝ) - k) * ((B : ℝ) - k) * k) -
      ∑ k ∈ range (L + 1), wt A B k * ((k : ℝ) ^ 2 * ((k : ℝ) - 1)) =
      (A : ℝ) * B * S A B L 1 - ((A : ℝ) + B - 1) * S A B L 2 := by
    simp only [S, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  linarith

lemma rel3 (A B L : ℕ) (hA : A ≤ L) :
    ((A : ℝ) + B - 2) * S A B L 3 = ((A : ℝ) * B - 1) * S A B L 2 := by
  have h := shift A B L hA (fun x => x ^ 2)
  have e : ∑ k ∈ range (L + 1), wt A B k * (((A : ℝ) - k) * ((B : ℝ) - k) * (k : ℝ) ^ 2) -
      ∑ k ∈ range (L + 1), wt A B k * ((k : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2) =
      ((A : ℝ) * B - 1) * S A B L 2 - ((A : ℝ) + B - 2) * S A B L 3 := by
    simp only [S, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  linarith

lemma rel4 (A B L : ℕ) (hA : A ≤ L) :
    ((A : ℝ) + B - 3) * S A B L 4 = ((A : ℝ) * B - 3) * S A B L 3 + S A B L 2 := by
  have h := shift A B L hA (fun x => x ^ 3)
  have e : ∑ k ∈ range (L + 1), wt A B k * (((A : ℝ) - k) * ((B : ℝ) - k) * (k : ℝ) ^ 3) -
      ∑ k ∈ range (L + 1), wt A B k * ((k : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 3) =
      ((A : ℝ) * B - 3) * S A B L 3 + S A B L 2 - ((A : ℝ) + B - 3) * S A B L 4 := by
    simp only [S, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  linarith

lemma S0_pos (A B L : ℕ) : 0 < S A B L 0 := by
  unfold S
  have h0 : (0 : ℕ) ∈ range (L + 1) := by simp
  have hnn : ∀ k ∈ range (L + 1), 0 ≤ (k : ℝ) ^ 0 * wt A B k := by
    intro k _; unfold wt; positivity
  have := Finset.single_le_sum hnn h0
  have e : ((0 : ℕ) : ℝ) ^ 0 * wt A B 0 = 1 := by simp [wt]
  linarith

lemma central2 (A B L : ℕ) (μ : ℝ) :
    ∑ k ∈ range (L + 1), ((k : ℝ) - μ) ^ 2 * wt A B k =
      S A B L 2 - 2 * μ * S A B L 1 + μ ^ 2 * S A B L 0 := by
  simp only [S, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _; ring

lemma central3 (A B L : ℕ) (μ : ℝ) :
    ∑ k ∈ range (L + 1), ((k : ℝ) - μ) ^ 3 * wt A B k =
      S A B L 3 - 3 * μ * S A B L 2 + 3 * μ ^ 2 * S A B L 1 - μ ^ 3 * S A B L 0 := by
  simp only [S, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _; ring

lemma central4 (A B L : ℕ) (μ : ℝ) :
    ∑ k ∈ range (L + 1), ((k : ℝ) - μ) ^ 4 * wt A B k =
      S A B L 4 - 4 * μ * S A B L 3 + 6 * μ ^ 2 * S A B L 2 - 4 * μ ^ 3 * S A B L 1
        + μ ^ 4 * S A B L 0 := by
  simp only [S, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _; ring


/-! Exact moments of the growth distribution and their limits -/

section Stats

variable {move : List Bool → List Bool → Prop}

lemma growth_real (hm : GoodMove move) (n A B : ℕ) (hA : n / 2 = A) (hB : n - n / 2 = B)
    (k : ℕ) : (growth move n k : ℝ) = wt A B k := by
  subst hA; subst hB; rw [growth_formula hm]; simp [wt]

lemma total_eq (hm : GoodMove move) (n A B : ℕ) (hA : n / 2 = A) (hB : n - n / 2 = B) :
    total move n = S A B n 0 := by
  unfold total S
  apply Finset.sum_congr rfl; intro k _; rw [growth_real hm n A B hA hB]; ring

lemma mean_eq (hm : GoodMove move) (n A B : ℕ) (hA : n / 2 = A) (hB : n - n / 2 = B) :
    mean move n = S A B n 1 / S A B n 0 := by
  unfold mean
  rw [total_eq hm n A B hA hB]
  congr 1
  unfold S
  apply Finset.sum_congr rfl; intro k _; rw [growth_real hm n A B hA hB]; ring

lemma central_eq (hm : GoodMove move) (n A B : ℕ) (hA : n / 2 = A) (hB : n - n / 2 = B)
    (r : ℕ) : centralMoment move n r =
      (∑ k ∈ range (n + 1), ((k : ℝ) - S A B n 1 / S A B n 0) ^ r * wt A B k) / S A B n 0 := by
  unfold centralMoment
  rw [total_eq hm n A B hA hB, mean_eq hm n A B hA hB]
  congr 1
  apply Finset.sum_congr rfl; intro k _; rw [growth_real hm n A B hA hB]

/-- Mean, exact: `mean * n = ⌊n/2⌋ ⌈n/2⌉`. -/
lemma mean_mul (hm : GoodMove move) (n : ℕ) :
    mean move n * n = ((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ) := by
  rw [mean_eq hm n (n / 2) (n - n / 2) rfl rfl]
  have h1 := rel1 (n / 2) (n - n / 2) n (Nat.div_le_self n 2)
  have h0 := S0_pos (n / 2) (n - n / 2) n
  have hn : ((n / 2 : ℕ) : ℝ) + ((n - n / 2 : ℕ) : ℝ) = n := by
    rw [← Nat.cast_add]; congr 1; omega
  rw [hn] at h1
  field_simp
  linear_combination h1

lemma mean_even (hm : GoodMove move) (m : ℕ) : mean move (2 * m) = m / 2 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    rw [mean_eq hm 0 0 0 rfl rfl]
    simp [S]
  · have := mean_mul hm (2 * m)
    have h1 : 2 * m / 2 = m := by omega
    have h2 : 2 * m - m = m := by omega
    rw [h1, h2] at this
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    push_cast at this
    field_simp
    apply mul_left_cancel₀ hm0
    linear_combination this

lemma mean_odd (hm : GoodMove move) (m : ℕ) :
    mean move (2 * m + 1) = m * (m + 1) / (2 * m + 1) := by
  have := mean_mul hm (2 * m + 1)
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : 2 * m + 1 - m = m + 1 := by omega
  rw [h1, h2] at this
  push_cast at this
  rw [eq_div_iff (by positivity)]
  linear_combination this

lemma variance_even (hm : GoodMove move) (m : ℕ) (hm1 : 1 ≤ m) :
    variance move (2 * m) = (m : ℝ) ^ 2 / (4 * (2 * m - 1)) := by
  unfold variance
  rw [central_eq hm (2 * m) m m (by omega) (by omega), central2]
  have h1 := rel1 m m (2 * m) (by omega)
  have h2 := rel2 m m (2 * m) (by omega)
  have h0 := S0_pos m m (2 * m)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have ha : (2 : ℝ) * m ≠ 0 := by linarith
  have hb : (2 : ℝ) * m - 1 ≠ 0 := by linarith
  have h0' : S m m (2 * m) 0 ≠ 0 := h0.ne'
  have e1 : S m m (2 * m) 1 = m * m * S m m (2 * m) 0 / (2 * m) := by
    rw [eq_div_iff ha]; linear_combination h1
  have e2 : S m m (2 * m) 2 = m * m * S m m (2 * m) 1 / (2 * m - 1) := by
    rw [eq_div_iff hb]; linear_combination h2
  have hb' : (m : ℝ) * 2 - 1 ≠ 0 := by linarith
  rw [e2, e1]
  field_simp
  ring

lemma even_rels (m : ℕ) (hm2 : 2 ≤ m) :
    S m m (2 * m) 1 = m * m * S m m (2 * m) 0 / (2 * m) ∧
    S m m (2 * m) 2 = m * m * S m m (2 * m) 1 / (2 * m - 1) ∧
    S m m (2 * m) 3 = (m * m - 1) * S m m (2 * m) 2 / (2 * m - 2) ∧
    S m m (2 * m) 4 = ((m * m - 3) * S m m (2 * m) 3 + S m m (2 * m) 2) / (2 * m - 3) := by
  have h1 := rel1 m m (2 * m) (by omega)
  have h2 := rel2 m m (2 * m) (by omega)
  have h3 := rel3 m m (2 * m) (by omega)
  have h4 := rel4 m m (2 * m) (by omega)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eq_div_iff (by linarith)]; linear_combination h1
  · rw [eq_div_iff (by linarith)]; linear_combination h2
  · rw [eq_div_iff (by linarith)]; linear_combination h3
  · rw [eq_div_iff (by linarith)]; linear_combination h4

lemma odd_rels (m : ℕ) (hm1 : 1 ≤ m) :
    S m (m + 1) (2 * m + 1) 1 = m * (m + 1) * S m (m + 1) (2 * m + 1) 0 / (2 * m + 1) ∧
    S m (m + 1) (2 * m + 1) 2 = m * (m + 1) * S m (m + 1) (2 * m + 1) 1 / (2 * m) ∧
    S m (m + 1) (2 * m + 1) 3 = (m * (m + 1) - 1) * S m (m + 1) (2 * m + 1) 2 / (2 * m - 1) ∧
    (2 ≤ m → S m (m + 1) (2 * m + 1) 4 =
      ((m * (m + 1) - 3) * S m (m + 1) (2 * m + 1) 3 + S m (m + 1) (2 * m + 1) 2) /
        (2 * m - 2)) := by
  have h1 := rel1 m (m + 1) (2 * m + 1) (by omega)
  have h2 := rel2 m (m + 1) (2 * m + 1) (by omega)
  have h3 := rel3 m (m + 1) (2 * m + 1) (by omega)
  have h4 := rel4 m (m + 1) (2 * m + 1) (by omega)
  push_cast at h1 h2 h3 h4
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  refine ⟨?_, ?_, ?_, fun hm2 => ?_⟩
  · rw [eq_div_iff (by linarith)]; linear_combination h1
  · rw [eq_div_iff (by linarith)]; linear_combination h2
  · rw [eq_div_iff (by linarith)]; linear_combination h3
  · have hmR2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    rw [eq_div_iff (by linarith)]; linear_combination h4

lemma central3_even (hm : GoodMove move) (m : ℕ) (hm2 : 2 ≤ m) :
    centralMoment move (2 * m) 3 = 0 := by
  rw [central_eq hm (2 * m) m m (by omega) (by omega), central3]
  obtain ⟨e1, e2, e3, -⟩ := even_rels m hm2
  have h0 := (S0_pos m m (2 * m)).ne'
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have a1 : (2 : ℝ) * m ≠ 0 := by linarith
  have a2 : (2 : ℝ) * m - 1 ≠ 0 := by linarith
  have a3 : (2 : ℝ) * m - 2 ≠ 0 := by linarith
  have b1 : (m : ℝ) * 2 ≠ 0 := by linarith
  have b2 : (m : ℝ) * 2 - 1 ≠ 0 := by linarith
  have b3 : (m : ℝ) * 2 - 2 ≠ 0 := by linarith
  have c1 : (m : ℝ) - 1 ≠ 0 := by linarith
  rw [e3, e2, e1]
  field_simp
  ring

lemma central4_even (hm : GoodMove move) (m : ℕ) (hm2 : 2 ≤ m) :
    centralMoment move (2 * m) 4 =
      (m : ℝ) ^ 3 * (3 * m - 4) / (16 * (2 * m - 3) * (2 * m - 1)) := by
  rw [central_eq hm (2 * m) m m (by omega) (by omega), central4]
  obtain ⟨e1, e2, e3, e4⟩ := even_rels m hm2
  have h0 := (S0_pos m m (2 * m)).ne'
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have a1 : (2 : ℝ) * m ≠ 0 := by linarith
  have a2 : (2 : ℝ) * m - 1 ≠ 0 := by linarith
  have a3 : (2 : ℝ) * m - 2 ≠ 0 := by linarith
  have a4 : (2 : ℝ) * m - 3 ≠ 0 := by linarith
  have b1 : (m : ℝ) * 2 ≠ 0 := by linarith
  have b2 : (m : ℝ) * 2 - 1 ≠ 0 := by linarith
  have b3 : (m : ℝ) * 2 - 2 ≠ 0 := by linarith
  have c1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have b4 : (m : ℝ) * 2 - 3 ≠ 0 := by linarith
  rw [e4, e3, e2, e1]
  field_simp
  ring

lemma variance_odd (hm : GoodMove move) (m : ℕ) (hm1 : 1 ≤ m) :
    variance move (2 * m + 1) = (m : ℝ) * (m + 1) ^ 2 / (2 * (2 * m + 1) ^ 2) := by
  unfold variance
  rw [central_eq hm (2 * m + 1) m (m + 1) (by omega) (by omega), central2]
  obtain ⟨e1, e2, -, -⟩ := odd_rels m hm1
  have h0 := (S0_pos m (m + 1) (2 * m + 1)).ne'
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have a0 : (2 : ℝ) * m + 1 ≠ 0 := by linarith
  have a1 : (2 : ℝ) * m ≠ 0 := by linarith
  have b0 : (m : ℝ) * 2 + 1 ≠ 0 := by linarith
  have b1 : (m : ℝ) * 2 ≠ 0 := by linarith
  rw [e2, e1]
  field_simp
  ring

lemma central3_odd (hm : GoodMove move) (m : ℕ) (hm1 : 1 ≤ m) :
    centralMoment move (2 * m + 1) 3 =
      -((m : ℝ) * (m + 1) ^ 2 / (2 * (2 * m - 1) * (2 * m + 1) ^ 3)) := by
  rw [central_eq hm (2 * m + 1) m (m + 1) (by omega) (by omega), central3]
  obtain ⟨e1, e2, e3, -⟩ := odd_rels m hm1
  have h0 := (S0_pos m (m + 1) (2 * m + 1)).ne'
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have a0 : (2 : ℝ) * m + 1 ≠ 0 := by linarith
  have a1 : (2 : ℝ) * m ≠ 0 := by linarith
  have a2 : (2 : ℝ) * m - 1 ≠ 0 := by linarith
  have b0 : (m : ℝ) * 2 + 1 ≠ 0 := by linarith
  have b1 : (m : ℝ) * 2 ≠ 0 := by linarith
  have b2 : (m : ℝ) * 2 - 1 ≠ 0 := by linarith
  rw [e3, e2, e1]
  field_simp
  ring

lemma central4_odd (hm : GoodMove move) (m : ℕ) (hm2 : 2 ≤ m) :
    centralMoment move (2 * m + 1) 4 =
      (m : ℝ) * (m + 1) ^ 3 * (6 * m ^ 3 + m ^ 2 - 2 * m - 2) /
        (4 * (2 * m - 1) * (2 * m + 1) ^ 4) := by
  rw [central_eq hm (2 * m + 1) m (m + 1) (by omega) (by omega), central4]
  obtain ⟨e1, e2, e3, e4⟩ := odd_rels m (by omega)
  have e4 := e4 hm2
  have h0 := (S0_pos m (m + 1) (2 * m + 1)).ne'
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have a0 : (2 : ℝ) * m + 1 ≠ 0 := by linarith
  have a1 : (2 : ℝ) * m ≠ 0 := by linarith
  have a2 : (2 : ℝ) * m - 1 ≠ 0 := by linarith
  have a3 : (2 : ℝ) * m - 2 ≠ 0 := by linarith
  have b0 : (m : ℝ) * 2 + 1 ≠ 0 := by linarith
  have b1 : (m : ℝ) * 2 ≠ 0 := by linarith
  have b2 : (m : ℝ) * 2 - 1 ≠ 0 := by linarith
  have b3 : (m : ℝ) * 2 - 2 ≠ 0 := by linarith
  have c1 : (m : ℝ) - 1 ≠ 0 := by linarith
  rw [e4, e3, e2, e1]
  field_simp
  ring

lemma kurtosis_even (hm : GoodMove move) (m : ℕ) (hm2 : 2 ≤ m) :
    kurtosis move (2 * m) = -(2 * ((m : ℝ) - 2) / (m * (2 * m - 3))) := by
  unfold kurtosis
  rw [central4_even hm m hm2, variance_even hm m (by omega)]
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have a0 : (m : ℝ) ≠ 0 := by linarith
  have a2 : (2 : ℝ) * m - 1 ≠ 0 := by linarith
  have a4 : (2 : ℝ) * m - 3 ≠ 0 := by linarith
  have b2 : (m : ℝ) * 2 - 1 ≠ 0 := by linarith
  have b4 : (m : ℝ) * 2 - 3 ≠ 0 := by linarith
  field_simp
  ring

lemma kurtosis_odd (hm : GoodMove move) (m : ℕ) (hm2 : 2 ≤ m) :
    kurtosis move (2 * m + 1) =
      -((2 * (m : ℝ) ^ 2 - m + 2) / (m * (m + 1) * (2 * m - 1))) := by
  unfold kurtosis
  rw [central4_odd hm m hm2, variance_odd hm m (by omega)]
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have a0 : (m : ℝ) ≠ 0 := by linarith
  have a1 : (m : ℝ) + 1 ≠ 0 := by linarith
  have a2 : (2 : ℝ) * m - 1 ≠ 0 := by linarith
  have a3 : (2 : ℝ) * m + 1 ≠ 0 := by linarith
  have b2 : (m : ℝ) * 2 - 1 ≠ 0 := by linarith
  have b3 : (m : ℝ) * 2 + 1 ≠ 0 := by linarith
  field_simp
  ring

lemma central3_even_small (hm : GoodMove move) (m : ℕ) (hm2 : m < 2) :
    centralMoment move (2 * m) 3 = 0 := by
  rw [central_eq hm (2 * m) m m (by omega) (by omega)]
  interval_cases m
  · simp [S, wt]
  · simp [S, wt, Finset.sum_range_succ]
    norm_num

lemma skewness_even (hm : GoodMove move) (m : ℕ) : skewness move (2 * m) = 0 := by
  unfold skewness
  rcases Nat.lt_or_ge m 2 with h | h
  · rw [central3_even_small hm m h, zero_div]
  · rw [central3_even hm m h, zero_div]

lemma skewness_odd (hm : GoodMove move) (m : ℕ) (hm1 : 1 ≤ m) :
    skewness move (2 * m + 1) =
      -(1 / ((2 * (m : ℝ) - 1) * (m + 1) * Real.sqrt ((m : ℝ) / 2))) := by
  unfold skewness
  rw [central3_odd hm m hm1, variance_odd hm m hm1]
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hv : (m : ℝ) * (m + 1) ^ 2 / (2 * (2 * m + 1) ^ 2) =
      (((m : ℝ) + 1) / (2 * m + 1)) ^ 2 * ((m : ℝ) / 2) := by
    field_simp
  rw [hv, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hr2 : Real.sqrt ((m : ℝ) / 2) ^ 2 = (m : ℝ) / 2 := Real.sq_sqrt (by positivity)
  have hrpos : 0 < Real.sqrt ((m : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  have hr0 := hrpos.ne'
  rw [mul_pow, show Real.sqrt ((m : ℝ) / 2) ^ 3 =
    Real.sqrt ((m : ℝ) / 2) ^ 2 * Real.sqrt ((m : ℝ) / 2) by ring, hr2]
  have a2 : (2 : ℝ) * m - 1 ≠ 0 := by linarith
  have a3 : (2 : ℝ) * m + 1 ≠ 0 := by linarith
  have b2 : (m : ℝ) * 2 - 1 ≠ 0 := by linarith
  have b3 : (m : ℝ) * 2 + 1 ≠ 0 := by linarith
  have a0 : (m : ℝ) ≠ 0 := by linarith
  have a1 : (m : ℝ) + 1 ≠ 0 := by linarith
  field_simp

lemma tendsto_of_even_odd {f : ℕ → ℝ} {L : ℝ}
    (he : Tendsto (fun m => f (2 * m)) atTop (𝓝 L))
    (ho : Tendsto (fun m => f (2 * m + 1)) atTop (𝓝 L)) : Tendsto f atTop (𝓝 L) := by
  rw [tendsto_atTop'] at he ho ⊢
  intro s hs
  obtain ⟨a, ha⟩ := he s hs
  obtain ⟨b, hb⟩ := ho s hs
  refine ⟨2 * (a + b) + 1, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact ha k (by omega)
  · exact hb k (by omega)

lemma tendsto_inv_of_ge {g : ℕ → ℝ} (h : ∀ᶠ m : ℕ in atTop, (m : ℝ) ≤ g m) (c : ℝ) :
    Tendsto (fun m => c / g m) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_mono' atTop h tendsto_natCast_atTop_atTop)

lemma mean_sub_tendsto (hm : GoodMove move) :
    Tendsto (fun n : ℕ => mean move n - (n : ℝ) / 4) atTop (𝓝 0) := by
  apply tendsto_of_even_odd
  · refine tendsto_const_nhds.congr (fun m => ?_)
    rw [mean_even hm]; push_cast; ring
  · have h := tendsto_inv_of_ge (g := fun m : ℕ => 4 * (2 * (m : ℝ) + 1))
      (Eventually.of_forall (fun m => by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith)) (-1)
    refine h.congr (fun m => ?_)
    rw [mean_odd hm]; push_cast
    field_simp
    ring

lemma mean_ratio_tendsto (hm : GoodMove move) :
    Tendsto (fun n : ℕ => mean move n / ((n : ℝ) / 4)) atTop (𝓝 1) := by
  apply tendsto_of_even_odd
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm1
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    rw [mean_even hm]; push_cast
    field_simp
    ring
  · have h := tendsto_inv_of_ge (g := fun m : ℕ => (2 * (m : ℝ) + 1) ^ 2)
      (Eventually.of_forall (fun m => by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith)) 1
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_zero] at h2
    refine h2.congr (fun m => ?_)
    rw [mean_odd hm]; push_cast
    have : (2 : ℝ) * m + 1 ≠ 0 := by positivity
    have : (m : ℝ) * 2 + 1 ≠ 0 := by positivity
    field_simp
    ring

lemma skewness_tendsto (hm : GoodMove move) :
    Tendsto (fun n : ℕ => skewness move n) atTop (𝓝 0) := by
  apply tendsto_of_even_odd
  · exact tendsto_const_nhds.congr (fun m => (skewness_even hm m).symm)
  · have h := tendsto_inv_of_ge
      (g := fun m : ℕ => (2 * (m : ℝ) - 1) * (m + 1) * Real.sqrt ((m : ℝ) / 2)) (by
        filter_upwards [eventually_ge_atTop 2] with m hm2
        have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
        have hs : 1 ≤ Real.sqrt ((m : ℝ) / 2) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
        have h1 : (m : ℝ) ≤ (2 * (m : ℝ) - 1) * (m + 1) := by nlinarith
        calc (m : ℝ) ≤ (2 * (m : ℝ) - 1) * (m + 1) := h1
          _ = (2 * (m : ℝ) - 1) * (m + 1) * 1 := by ring
          _ ≤ (2 * (m : ℝ) - 1) * (m + 1) * Real.sqrt ((m : ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_left hs; nlinarith) (-1)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm1
    rw [skewness_odd hm m hm1, neg_div]

lemma kurtosis_tendsto (hm : GoodMove move) :
    Tendsto (fun n : ℕ => kurtosis move n) atTop (𝓝 0) := by
  have hx : Tendsto (fun m : ℕ => (1 : ℝ) / m) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  apply tendsto_of_even_odd
  · have h : Tendsto (fun m : ℕ => 2 * (1 - 2 * (1 / (m : ℝ))) * (1 / (m : ℝ)) /
        (2 - 3 * (1 / (m : ℝ)))) atTop (𝓝 (2 * (1 - 2 * 0) * 0 / (2 - 3 * 0))) :=
      (((tendsto_const_nhds (x := (2 : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hx))).mul hx).div
        ((tendsto_const_nhds (x := (2 : ℝ))).sub ((tendsto_const_nhds (x := (3 : ℝ))).mul hx))
        (by norm_num)
    have h' := h.neg
    rw [show (2 : ℝ) * (1 - 2 * 0) * 0 / (2 - 3 * 0) = 0 by norm_num, neg_zero] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm2
    rw [kurtosis_even hm m hm2]
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have a0 : (m : ℝ) ≠ 0 := by linarith
    have a4 : (2 : ℝ) * m - 3 ≠ 0 := by linarith
    have b4 : (m : ℝ) * 2 - 3 ≠ 0 := by linarith
    field_simp
  · have h : Tendsto (fun m : ℕ => 1 / (m : ℝ) * (2 - 1 / (m : ℝ) + 2 * (1 / (m : ℝ)) ^ 2) /
        ((1 + 1 / (m : ℝ)) * (2 - 1 / (m : ℝ)))) atTop
        (𝓝 (0 * (2 - 0 + 2 * 0 ^ 2) / ((1 + 0) * (2 - 0)))) :=
      ((hx.mul (((tendsto_const_nhds (x := (2 : ℝ))).sub hx).add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul (hx.pow 2)))).div
        (((tendsto_const_nhds (x := (1 : ℝ))).add hx).mul
          ((tendsto_const_nhds (x := (2 : ℝ))).sub hx)) (by norm_num))
    have h' := h.neg
    rw [show (0 : ℝ) * (2 - 0 + 2 * 0 ^ 2) / ((1 + 0) * (2 - 0)) = 0 by norm_num,
      neg_zero] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm2
    rw [kurtosis_odd hm m hm2]
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have a0 : (m : ℝ) ≠ 0 := by linarith
    have a1 : (m : ℝ) + 1 ≠ 0 := by linarith
    have a2 : (2 : ℝ) * m - 1 ≠ 0 := by linarith
    have b2 : (m : ℝ) * 2 - 1 ≠ 0 := by linarith
    field_simp

end Stats

lemma goodMove_of (move : List Bool → List Bool → Prop)
    (h : move = RevMove ∨ move = TransMove) : GoodMove move := by
  rcases h with rfl | rfl
  · exact goodMove_rev
  · exact goodMove_trans


/-! Main theorems -/

/-- Key fact: the distance of a state is its number of descents, for both generator sets. -/
theorem distance_eq_descents (n : ℕ) (w : List Bool) (hw : IsCosetWord n w) :
    dist RevMove n w = descents w ∧ dist TransMove n w = descents w :=
  ⟨dist_eq_descents goodMove_rev n w hw, dist_eq_descents goodMove_trans n w hw⟩

/-- Part 1: the growth of reversals and of transposons coincide. -/
theorem part1_growth_coincide (n k : ℕ) : growth RevMove n k = growth TransMove n k := by
  rw [growth_formula goodMove_rev, growth_formula goodMove_trans]

/-- Part 2: God's number is `⌊n/2⌋`. -/
theorem part2_godNumber (n : ℕ) :
    godNumber RevMove n = n / 2 ∧ godNumber TransMove n = n / 2 :=
  ⟨godNumber_eq goodMove_rev n, godNumber_eq goodMove_trans n⟩

/-- Part 2, spelled out: every state is within `⌊n/2⌋` moves, and some state is at
distance exactly `⌊n/2⌋`. -/
theorem part2_max_distance (n : ℕ) :
    (∀ w, IsCosetWord n w → dist RevMove n w ≤ n / 2 ∧ dist TransMove n w ≤ n / 2) ∧
    (∃ w, IsCosetWord n w ∧ dist RevMove n w = n / 2 ∧ dist TransMove n w = n / 2) := by
  refine ⟨fun w hw => ⟨dist_le goodMove_rev n w hw, dist_le goodMove_trans n w hw⟩, ?_⟩
  obtain ⟨w, hw, hd⟩ := exists_far goodMove_rev n
  refine ⟨w, hw, hd, ?_⟩
  rw [dist_eq_descents goodMove_trans n w hw, ← dist_eq_descents goodMove_rev n w hw, hd]

/-- Part 3 (reversals): `a(n,k) = C(⌊n/2⌋,k) C(⌈n/2⌉,k)`. -/
theorem part3_growth_formula_rev (n k : ℕ) :
    growth RevMove n k = (n / 2).choose k * (n - n / 2).choose k :=
  growth_formula goodMove_rev n k

/-- Part 3 (transposons): `a(n,k) = C(⌊n/2⌋,k) C(⌈n/2⌉,k)`. -/
theorem part3_growth_formula_trans (n k : ℕ) :
    growth TransMove n k = (n / 2).choose k * (n - n / 2).choose k :=
  growth_formula goodMove_trans n k

/-- Part 3, even `n = 2m`: `a(n,k) = C(m,k)^2`. -/
theorem part3_even (m k : ℕ) :
    growth RevMove (2 * m) k = m.choose k ^ 2 ∧ growth TransMove (2 * m) k = m.choose k ^ 2 := by
  have h1 : 2 * m / 2 = m := by omega
  have h2 : 2 * m - m = m := by omega
  rw [part3_growth_formula_rev, part3_growth_formula_trans, h1, h2, sq]
  exact ⟨rfl, rfl⟩

/-- Part 3, odd `n = 2m+1`: `a(n,k) = C(m,k) C(m+1,k)`. -/
theorem part3_odd (m k : ℕ) :
    growth RevMove (2 * m + 1) k = m.choose k * (m + 1).choose k ∧
      growth TransMove (2 * m + 1) k = m.choose k * (m + 1).choose k := by
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : 2 * m + 1 - m = m + 1 := by omega
  rw [part3_growth_formula_rev, part3_growth_formula_trans, h1, h2]
  exact ⟨rfl, rfl⟩

/-- Part 4: `⌊(n+1)/4⌋` is a mode of the growth sequence. -/
theorem part4_mode (n k : ℕ) :
    growth RevMove n k ≤ growth RevMove n ((n + 1) / 4) ∧
      growth TransMove n k ≤ growth TransMove n ((n + 1) / 4) := by
  rw [← part1_growth_coincide, ← part1_growth_coincide, and_self, part3_growth_formula_rev,
    part3_growth_formula_rev]
  obtain ⟨h1, h2, h3⟩ := mode_shape n
  rcases Nat.lt_or_ge k ((n + 1) / 4) with hk | hk
  · exact (h1 k hk).le
  · by_cases hk' : k ≤ modeTop n
    · exact (h2 k hk hk').le
    · exact (h3 k (by omega)).le

/-- Part 4: for `n % 4 ≠ 2` the mode `⌊(n+1)/4⌋` is the only one. -/
theorem part4_mode_unique (n k : ℕ) (hn : n % 4 ≠ 2) (hk : k ≠ (n + 1) / 4) :
    growth RevMove n k < growth RevMove n ((n + 1) / 4) ∧
      growth TransMove n k < growth TransMove n ((n + 1) / 4) := by
  rw [← part1_growth_coincide, ← part1_growth_coincide, and_self, part3_growth_formula_rev,
    part3_growth_formula_rev]
  obtain ⟨h1, -, h3⟩ := mode_shape n
  have e : modeTop n = (n + 1) / 4 := by simp [modeTop, hn]
  rcases Nat.lt_or_ge k ((n + 1) / 4) with hk' | hk'
  · exact h1 k hk'
  · exact h3 k (by omega)

/-- Part 4: for `n % 4 = 2` there are exactly two modes, `⌊(n+1)/4⌋` and `⌊(n+1)/4⌋ + 1`. -/
theorem part4_two_modes (n : ℕ) (hn : n % 4 = 2) :
    growth RevMove n ((n + 1) / 4 + 1) = growth RevMove n ((n + 1) / 4) ∧
    (∀ k, k ≠ (n + 1) / 4 → k ≠ (n + 1) / 4 + 1 →
      growth RevMove n k < growth RevMove n ((n + 1) / 4)) ∧
    growth TransMove n ((n + 1) / 4 + 1) = growth TransMove n ((n + 1) / 4) ∧
    (∀ k, k ≠ (n + 1) / 4 → k ≠ (n + 1) / 4 + 1 →
      growth TransMove n k < growth TransMove n ((n + 1) / 4)) := by
  have h : growth RevMove n ((n + 1) / 4 + 1) = growth RevMove n ((n + 1) / 4) ∧
      (∀ k, k ≠ (n + 1) / 4 → k ≠ (n + 1) / 4 + 1 →
        growth RevMove n k < growth RevMove n ((n + 1) / 4)) := by
    simp only [part3_growth_formula_rev]
    obtain ⟨h1, h2, h3⟩ := mode_shape n
    have e : modeTop n = (n + 1) / 4 + 1 := by simp [modeTop, hn]
    refine ⟨h2 _ (by omega) (by omega), fun k hk hk' => ?_⟩
    rcases Nat.lt_or_ge k ((n + 1) / 4) with hk'' | hk''
    · exact h1 k hk''
    · exact h3 k (by omega)
  refine ⟨h.1, h.2, ?_, fun k hk hk' => ?_⟩
  · rw [← part1_growth_coincide, ← part1_growth_coincide]; exact h.1
  · rw [← part1_growth_coincide, ← part1_growth_coincide]; exact h.2 k hk hk'

/-- Part 5 (mean). Exact: `mean * n = ⌊n/2⌋ * ⌈n/2⌉`; the mean is exactly `n/4 = m/2` for
`n = 2m` and `m(m+1)/(2m+1)` for `n = 2m+1`; hence `mean - n/4 → 0` and `mean / (n/4) → 1`. -/
theorem part5_mean (move : List Bool → List Bool → Prop)
    (hmove : move = RevMove ∨ move = TransMove) :
    (∀ n : ℕ, mean move n * n = ((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ)) ∧
    (∀ m : ℕ, mean move (2 * m) = (m : ℝ) / 2) ∧
    (∀ m : ℕ, mean move (2 * m + 1) = (m : ℝ) * (m + 1) / (2 * m + 1)) ∧
    Tendsto (fun n : ℕ => mean move n - (n : ℝ) / 4) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => mean move n / ((n : ℝ) / 4)) atTop (𝓝 1) := by
  have hm := goodMove_of move hmove
  exact ⟨mean_mul hm, mean_even hm, mean_odd hm, mean_sub_tendsto hm, mean_ratio_tendsto hm⟩

/-- Part 6: the number of antipodes (states at distance God's number) is `1` for even
`n` and `⌊n/2⌋ + 1` for odd `n`. -/
theorem part6_count (n : ℕ) :
    growth RevMove n (godNumber RevMove n) = (if n % 2 = 0 then 1 else n / 2 + 1) ∧
    growth TransMove n (godNumber TransMove n) = (if n % 2 = 0 then 1 else n / 2 + 1) := by
  rw [godNumber_eq goodMove_rev, godNumber_eq goodMove_trans, part3_growth_formula_rev,
    part3_growth_formula_trans, Nat.choose_self, one_mul]
  have key : (n - n / 2).choose (n / 2) = if n % 2 = 0 then 1 else n / 2 + 1 := by
    split_ifs with h
    · have : n - n / 2 = n / 2 := by omega
      rw [this, Nat.choose_self]
    · have : n - n / 2 = n / 2 + 1 := by omega
      rw [this, Nat.choose_succ_self_right]
  exact ⟨key, key⟩

/-- Part 6, even `n = 2m`: the only antipode is `1010…10`. -/
theorem part6_even_unique (m : ℕ) :
    {w | IsCosetWord (2 * m) w ∧ dist RevMove (2 * m) w = m} = {alt m} ∧
    {w | IsCosetWord (2 * m) w ∧ dist TransMove (2 * m) w = m} = {alt m} :=
  ⟨antipodes_even goodMove_rev m, antipodes_even goodMove_trans m⟩

/-- Part 6, odd `n = 2m+1`: the antipodes are exactly the words `(10)^i 1 (10)^(m-i)`,
`0 ≤ i ≤ m` (a doubled `1` inserted into `1010…10`). -/
theorem part6_odd_antipodes (m : ℕ) :
    {w | IsCosetWord (2 * m + 1) w ∧ dist RevMove (2 * m + 1) w = m} =
      {w | ∃ i ≤ m, w = oddAntipode m i} ∧
    {w | IsCosetWord (2 * m + 1) w ∧ dist TransMove (2 * m + 1) w = m} =
      {w | ∃ i ≤ m, w = oddAntipode m i} :=
  ⟨antipodes_odd goodMove_rev m, antipodes_odd goodMove_trans m⟩

/-- Variance (used for parts 7 and 8): `m^2 / (4(2m-1))` for `n = 2m`, `m ≥ 1`, and
`m(m+1)^2 / (2(2m+1)^2)` for `n = 2m+1`, `m ≥ 1`. -/
theorem variance_formulas (move : List Bool → List Bool → Prop)
    (hmove : move = RevMove ∨ move = TransMove) :
    (∀ m : ℕ, 1 ≤ m → variance move (2 * m) = (m : ℝ) ^ 2 / (4 * (2 * m - 1))) ∧
    (∀ m : ℕ, 1 ≤ m →
      variance move (2 * m + 1) = (m : ℝ) * (m + 1) ^ 2 / (2 * (2 * m + 1) ^ 2)) := by
  have hm := goodMove_of move hmove
  exact ⟨variance_even hm, variance_odd hm⟩

/-- Part 7 (skewness). It is exactly `0` for every even `n`; for `n = 2m+1`, `m ≥ 1`, it equals
`-1 / ((2m-1)(m+1) sqrt(m/2))`; and it tends to `0`. -/
theorem part7_skewness (move : List Bool → List Bool → Prop)
    (hmove : move = RevMove ∨ move = TransMove) :
    (∀ m : ℕ, skewness move (2 * m) = 0) ∧
    (∀ m : ℕ, 1 ≤ m → skewness move (2 * m + 1) =
      -(1 / ((2 * (m : ℝ) - 1) * (m + 1) * Real.sqrt ((m : ℝ) / 2)))) ∧
    Tendsto (fun n : ℕ => skewness move n) atTop (𝓝 0) := by
  have hm := goodMove_of move hmove
  exact ⟨skewness_even hm, skewness_odd hm, skewness_tendsto hm⟩

/-- Part 8 (excess kurtosis `μ4 / σ^4 - 3`). Exact rational formulas for `n ≥ 4`:
`-2(m-2) / (m(2m-3))` for `n = 2m` and `-(2m^2-m+2) / (m(m+1)(2m-1))` for `n = 2m+1`;
it tends to `0`. -/
theorem part8_kurtosis (move : List Bool → List Bool → Prop)
    (hmove : move = RevMove ∨ move = TransMove) :
    (∀ m : ℕ, 2 ≤ m → kurtosis move (2 * m) = -(2 * ((m : ℝ) - 2) / (m * (2 * m - 3)))) ∧
    (∀ m : ℕ, 2 ≤ m → kurtosis move (2 * m + 1) =
      -((2 * (m : ℝ) ^ 2 - m + 2) / (m * (m + 1) * (2 * m - 1)))) ∧
    Tendsto (fun n : ℕ => kurtosis move n) atTop (𝓝 0) := by
  have hm := goodMove_of move hmove
  exact ⟨kurtosis_even hm, kurtosis_odd hm, kurtosis_tendsto hm⟩


end CayleyPyConj13


/-! Part 9: Gaussian facts (standard normal density, Riemann sums, CDF, bridge) -/

section PhiLemmas

/-!
CayleyPy Conjecture 13, part 9: analytic infrastructure (branch B).

* `phi`: the standard normal density.
* `riemann_phi` (B1): lattice Riemann sums of `phi` over the window `[μ + a σ, μ + b σ]`,
  divided by `σ`, tend to the integral of `phi` over `[a, b]` when `σ` tends to infinity.
  The proof gives the explicit bound `(b - a + 2 + 1 / σ) / σ` (`riemann_core`), using that
  `phi` is `1`-Lipschitz and bounded by `1`.
* `cdf_gaussian_eq` (B2) and `cdf_gaussian_sub` (B3): the CDF of `gaussianReal 0 1` in terms of `phi`.

This file extends `CayleyPyPhiLemmas.lean` (whose content it repeats verbatim, so copy only one of
the two files) with standard Gaussian facts and a bridge from pointwise CDF convergence to weak
convergence / convergence in distribution, including a version for finitely supported laws on `ℕ`.
-/

open Filter Topology MeasureTheory

/-- Standard normal density. -/
noncomputable def phi (x : ℝ) : ℝ := Real.exp (-(x ^ 2) / 2) / Real.sqrt (2 * Real.pi)

theorem continuous_phi : Continuous phi := by
  unfold phi; fun_prop

theorem one_le_sqrt_two_pi : 1 ≤ Real.sqrt (2 * Real.pi) := by
  rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]

theorem phi_nonneg (x : ℝ) : 0 ≤ phi x := by
  unfold phi; positivity

theorem phi_le_one (x : ℝ) : phi x ≤ 1 := by
  unfold phi
  rw [div_le_one (by linarith [one_le_sqrt_two_pi])]
  have : Real.exp (-(x ^ 2) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg x]
  linarith [one_le_sqrt_two_pi]

theorem norm_phi_le_one (x : ℝ) : ‖phi x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (phi_nonneg x)]; exact phi_le_one x

theorem hasDerivAt_phi (x : ℝ) :
    HasDerivAt phi (Real.exp (-(x ^ 2) / 2) * (-x) / Real.sqrt (2 * Real.pi)) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x := by
    refine (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv ?_
    norm_num; ring
  exact (h1.exp).div_const _

theorem abs_mul_exp_le_one (x : ℝ) : |x| * Real.exp (-(x ^ 2) / 2) ≤ 1 := by
  have h1 : x ^ 2 / 2 + 1 ≤ Real.exp (x ^ 2 / 2) := Real.add_one_le_exp _
  have h2 : |x| ≤ Real.exp (x ^ 2 / 2) := by
    nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  have h3 : Real.exp (-(x ^ 2) / 2) * Real.exp (x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show -(x ^ 2) / 2 + x ^ 2 / 2 = 0 by ring, Real.exp_zero]
  have h4 : 0 < Real.exp (-(x ^ 2) / 2) := Real.exp_pos _
  nlinarith

theorem phi_lip (x y : ℝ) : |phi x - phi y| ≤ |x - y| := by
  have hd : Differentiable ℝ phi := fun z => (hasDerivAt_phi z).differentiableAt
  have hb : ∀ z, ‖deriv phi z‖₊ ≤ (1 : NNReal) := by
    intro z
    rw [← NNReal.coe_le_coe, coe_nnnorm, (hasDerivAt_phi z).deriv, Real.norm_eq_abs,
      NNReal.coe_one]
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by linarith [one_le_sqrt_two_pi] : (0 : ℝ) < Real.sqrt (2 * Real.pi)),
      div_le_one (by linarith [one_le_sqrt_two_pi])]
    linarith [abs_mul_exp_le_one z, one_le_sqrt_two_pi]
  have := (lipschitzWith_of_nnnorm_deriv_le hd hb).dist_le_mul x y
  simpa [Real.dist_eq] using this

theorem riemann_core (μ σ a b : ℝ) (hσ : 0 < σ) (hab : a ≤ b) :
    |∑ k ∈ Finset.Icc ⌈μ + a * σ⌉ ⌊μ + b * σ⌋, phi (((k : ℝ) - μ) / σ) / σ -
        ∫ t in a..b, phi t| ≤ (b - a + 2 + 1 / σ) / σ := by
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hσi : 0 < 1 / σ := one_div_pos.mpr hσ
  set p := ⌈μ + a * σ⌉ with hp
  set q := ⌊μ + b * σ⌋ with hq
  have hp1 : μ + a * σ ≤ p := Int.le_ceil _
  have hp2 : (p : ℝ) < μ + a * σ + 1 := Int.ceil_lt_add_one _
  have hq1 : (q : ℝ) ≤ μ + b * σ := Int.floor_le _
  have hq2 : μ + b * σ < q + 1 := Int.lt_floor_add_one _
  have hpq : p ≤ q + 1 := by
    have : (p : ℝ) < q + 2 := by nlinarith
    have : p < q + 2 := by exact_mod_cast this
    omega
  set N := (q + 1 - p).toNat with hN
  have hNz : ((N : ℕ) : ℤ) = q + 1 - p := Int.toNat_of_nonneg (by omega)
  have hNr : (N : ℝ) = (q : ℝ) + 1 - p := by
    have : ((N : ℤ) : ℝ) = ((q + 1 - p : ℤ) : ℝ) := by rw [hNz]
    push_cast at this; exact this
  set s : ℕ → ℝ := fun j => ((p : ℝ) + j - μ) / σ with hs
  have hsum : ∑ k ∈ Finset.Icc p q, phi (((k : ℝ) - μ) / σ) / σ =
      ∑ j ∈ Finset.range N, phi (s j) / σ := by
    rw [Int.Icc_eq_finset_map, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hs]
  have hint : ∑ j ∈ Finset.range N, ∫ t in s j..s (j + 1), phi t = ∫ t in s 0..s N, phi t :=
    intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ => continuous_phi.intervalIntegrable _ _)
  have hs1 : ∀ j, s (j + 1) = s j + 1 / σ := by
    intro j; simp only [hs]; push_cast; field_simp; ring
  have hterm : ∀ j, |phi (s j) / σ - ∫ t in s j..s (j + 1), phi t| ≤ 1 / σ ^ 2 := by
    intro j
    have hc : phi (s j) / σ = ∫ t in s j..s (j + 1), phi (s j) := by
      rw [intervalIntegral.integral_const, hs1, smul_eq_mul]; field_simp; ring
    rw [hc, ← intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_phi.intervalIntegrable _ _)]
    have hle : s j ≤ s (j + 1) := by rw [hs1]; linarith
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := s j) (b := s (j + 1))
      (C := 1 / σ) (f := fun t => phi (s j) - phi t) (by
        intro t ht
        rw [Set.uIoc_of_le hle] at ht
        rw [Real.norm_eq_abs]
        calc |phi (s j) - phi t| ≤ |s j - t| := phi_lip _ _
          _ ≤ 1 / σ := by
            rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hs1 j])
    have hw : |s (j + 1) - s j| = 1 / σ := by rw [hs1, add_sub_cancel_left, abs_of_pos hσi]
    rw [Real.norm_eq_abs, hw] at hb
    calc _ ≤ 1 / σ * (1 / σ) := hb
      _ = 1 / σ ^ 2 := by ring
  have hS : |∑ j ∈ Finset.range N, phi (s j) / σ - ∫ t in s 0..s N, phi t| ≤ N * (1 / σ ^ 2) := by
    rw [← hint, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ j ∈ Finset.range N, |phi (s j) / σ - ∫ t in s j..s (j + 1), phi t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range N, 1 / σ ^ 2 := Finset.sum_le_sum (fun j _ => hterm j)
      _ = N * (1 / σ ^ 2) := by simp
  have hs0 : s 0 = ((p : ℝ) - μ) / σ := by simp [hs]
  have hsN : s N = ((q : ℝ) + 1 - μ) / σ := by simp only [hs]; rw [hNr]; ring
  have ha0 : |s 0 - a| ≤ 1 / σ := by
    have : s 0 - a = ((p : ℝ) - μ - a * σ) / σ := by rw [hs0]; field_simp
    rw [this, abs_div, abs_of_pos hσ, div_le_div_iff_of_pos_right hσ, abs_le]
    constructor <;> linarith
  have hbN : |s N - b| ≤ 1 / σ := by
    have : s N - b = ((q : ℝ) + 1 - μ - b * σ) / σ := by rw [hsN]; field_simp
    rw [this, abs_div, abs_of_pos hσ, div_le_div_iff_of_pos_right hσ, abs_le]
    constructor <;> linarith
  have hB : |(∫ t in s 0..s N, phi t) - ∫ t in a..b, phi t| ≤ 2 / σ := by
    have hc := intervalIntegral.integral_interval_sub_interval_comm' (f := phi) (μ := volume)
      (a := s 0) (b := s N) (c := a) (d := b)
      (continuous_phi.intervalIntegrable _ _) (continuous_phi.intervalIntegrable _ _)
      (continuous_phi.intervalIntegrable _ _)
    rw [hc]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := s N) (C := 1)
      (f := phi) (fun t _ => norm_phi_le_one t)
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := s 0) (C := 1)
      (f := phi) (fun t _ => norm_phi_le_one t)
    rw [Real.norm_eq_abs] at h1 h2
    calc _ ≤ |∫ t in b..s N, phi t| + |∫ t in a..s 0, phi t| := abs_sub _ _
      _ ≤ 1 * |s N - b| + 1 * |s 0 - a| := add_le_add h1 h2
      _ ≤ 1 / σ + 1 / σ := by linarith
      _ = 2 / σ := by ring
  have hNb : (N : ℝ) ≤ (b - a) * σ + 1 := by rw [hNr]; nlinarith
  rw [hsum]
  calc _ ≤ |∑ j ∈ Finset.range N, phi (s j) / σ - ∫ t in s 0..s N, phi t| +
        |(∫ t in s 0..s N, phi t) - ∫ t in a..b, phi t| :=
          abs_sub_le (∑ j ∈ Finset.range N, phi (s j) / σ) (∫ t in s 0..s N, phi t)
            (∫ t in a..b, phi t)
    _ ≤ N * (1 / σ ^ 2) + 2 / σ := add_le_add hS hB
    _ ≤ ((b - a) * σ + 1) * (1 / σ ^ 2) + 2 / σ := by
        gcongr
    _ = (b - a + 2 + 1 / σ) / σ := by field_simp; ring

/-- B1: Riemann sums of phi over the lattice points of a window shrink to the integral. -/
theorem riemann_phi (μ σ : ℕ → ℝ) (hσ : Tendsto σ atTop atTop) (a b : ℝ) (hab : a ≤ b) :
    Tendsto (fun n => ∑ k ∈ Finset.Icc ⌈μ n + a * σ n⌉ ⌊μ n + b * σ n⌋,
        phi (((k : ℝ) - μ n) / σ n) / σ n)
      atTop (𝓝 (∫ t in a..b, phi t)) := by
  have hev : ∀ᶠ n in atTop, 0 < σ n := hσ.eventually_gt_atTop 0
  have h1 : Tendsto (fun n => (σ n)⁻¹) atTop (𝓝 0) := hσ.inv_tendsto_atTop
  have hlim : Tendsto (fun n => (b - a + 2 + 1 / σ n) / σ n) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := b - a + 2)).add h1 |>.mul h1
    simpa [div_eq_mul_inv] using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [hev] with n hn
  rw [Real.norm_eq_abs]
  exact riemann_core (μ n) (σ n) a b hn hab

theorem phi_eq_gaussianPDFReal (x : ℝ) : phi x = ProbabilityTheory.gaussianPDFReal 0 1 x := by
  simp [phi, ProbabilityTheory.gaussianPDFReal, div_eq_inv_mul]

theorem phi_eq_fun : phi = ProbabilityTheory.gaussianPDFReal 0 1 := funext phi_eq_gaussianPDFReal

theorem integrable_phi : Integrable phi := by
  rw [phi_eq_fun]; exact ProbabilityTheory.integrable_gaussianPDFReal 0 1

/-- B2: the Gaussian CDF as an integral of phi. -/
theorem cdf_gaussian_eq (x : ℝ) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x = ∫ t in Set.Iic x, phi t := by
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
    ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero, phi_eq_fun,
    ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Iic
    (fun t _ => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t)

/-- B3: interval form. -/
theorem cdf_gaussian_sub (a b : ℝ) (hab : a ≤ b) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) b -
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) a = ∫ t in a..b, phi t := by
  clear hab
  rw [cdf_gaussian_eq, cdf_gaussian_eq]
  exact intervalIntegral.integral_Iic_sub_Iic integrable_phi.integrableOn integrable_phi.integrableOn

/-! ## Standard Gaussian facts -/

/-- The total mass of `phi` is `1`. -/
theorem integral_phi : ∫ t, phi t = 1 := by
  rw [phi_eq_fun]; exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero

theorem phi_neg (x : ℝ) : phi (-x) = phi x := by
  simp [phi]

/-- B3 without the order hypothesis. -/
theorem cdf_gaussian_sub' (a b : ℝ) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) b -
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) a = ∫ t in a..b, phi t := by
  rw [cdf_gaussian_eq, cdf_gaussian_eq]
  exact intervalIntegral.integral_Iic_sub_Iic integrable_phi.integrableOn integrable_phi.integrableOn

theorem continuous_cdf_gaussian :
    Continuous (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) := by
  have h : ∀ x, ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 0 +
      ∫ t in (0 : ℝ)..x, phi t = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by
    intro x; rw [← cdf_gaussian_sub' 0 x]; ring
  exact (continuous_const.add (intervalIntegral.continuous_primitive
    (fun a b => continuous_phi.intervalIntegrable a b) 0)).congr h

theorem tendsto_cdf_gaussian_atBot :
    Tendsto (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) atBot (𝓝 0) :=
  ProbabilityTheory.tendsto_cdf_atBot _

theorem tendsto_cdf_gaussian_atTop :
    Tendsto (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) atTop (𝓝 1) :=
  ProbabilityTheory.tendsto_cdf_atTop _

/-- Symmetry of the standard Gaussian CDF. -/
theorem cdf_gaussian_neg (x : ℝ) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-x) =
      1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by
  rw [cdf_gaussian_eq, cdf_gaussian_eq]
  have h1 : ∫ t in Set.Iic (-x), phi t = ∫ t in Set.Ioi x, phi t := by
    rw [← integral_comp_neg_Ioi x phi]
    simp only [phi_neg]
  have h2 := intervalIntegral.integral_Iic_add_Ioi (b := x) (μ := volume)
    integrable_phi.integrableOn integrable_phi.integrableOn
  rw [integral_phi] at h2
  linarith

/-- Truncated integrals of `phi` from `-L` converge to the CDF as `L → ∞`. -/
theorem tendsto_integral_phi_from_neg (x : ℝ) :
    Tendsto (fun L : ℝ => ∫ t in -L..x, phi t) atTop
      (𝓝 (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x)) := by
  rw [cdf_gaussian_eq]
  exact intervalIntegral_tendsto_integral_Iic x integrable_phi.integrableOn tendsto_neg_atTop_atBot

theorem integral_phi_nonneg {a b : ℝ} (hab : a ≤ b) : 0 ≤ ∫ t in a..b, phi t :=
  intervalIntegral.integral_nonneg hab (fun t _ => phi_nonneg t)

theorem integral_phi_le_one (a b : ℝ) : ∫ t in a..b, phi t ≤ 1 := by
  rw [← cdf_gaussian_sub']
  linarith [ProbabilityTheory.cdf_le_one (ProbabilityTheory.gaussianReal 0 1) b,
    ProbabilityTheory.cdf_nonneg (ProbabilityTheory.gaussianReal 0 1) a]

/-! ## Bridge: CDF convergence implies weak convergence -/

open ProbabilityTheory

/-- The measure of `Ioc a b` under a probability measure on `ℝ`, in terms of its CDF. -/
theorem probabilityMeasure_Ioc_eq_cdf_sub (ν : ProbabilityMeasure ℝ) {a b : ℝ} (hab : a ≤ b) :
    ((ν (Set.Ioc a b) : NNReal) : ℝ) = cdf (ν : Measure ℝ) b - cdf (ν : Measure ℝ) a := by
  rw [ProbabilityMeasure.coeFn_def, ENNReal.coe_toNNReal_eq_toReal, ← measure_cdf (ν : Measure ℝ),
    StieltjesFunction.measure_Ioc, measure_cdf, ENNReal.toReal_ofReal]
  exact sub_nonneg.2 (monotone_cdf _ hab)

/-- Bridge: if the CDFs of probability measures on `ℝ` converge at every point to the CDF of a
probability measure `ν`, then the measures converge weakly to `ν`. -/
theorem tendsto_probabilityMeasure_of_tendsto_cdf {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {μ : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (h : ∀ x, Tendsto (fun i => cdf (μ i : Measure ℝ) x) l (𝓝 (cdf (ν : Measure ℝ) x))) :
    Tendsto μ l (𝓝 ν) := by
  have hS : IsPiSystem {s : Set ℝ | ∃ a b : ℝ, a < b ∧ Set.Ioc a b = s} :=
    isPiSystem_Ioc (id : ℝ → ℝ) id
  refine hS.tendsto_probabilityMeasure_of_tendsto_of_mem ?_ ?_ ?_
  · rintro s ⟨a, b, -, rfl⟩
    exact measurableSet_Ioc
  · intro u hu x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hu x hx
    refine ⟨Set.Ioc (x - ε / 2) (x + ε / 2), ⟨_, _, by linarith, rfl⟩,
      Ioc_mem_nhds (by linarith) (by linarith), ?_⟩
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  · rintro s ⟨a, b, hab, rfl⟩
    rw [← NNReal.tendsto_coe, probabilityMeasure_Ioc_eq_cdf_sub ν hab.le]
    simp_rw [probabilityMeasure_Ioc_eq_cdf_sub _ hab.le]
    exact (h b).sub (h a)

/-- The standard Gaussian as a `ProbabilityMeasure`. -/
noncomputable def stdGaussianPM : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩

/-- Bridge, Gaussian case. -/
theorem tendsto_stdGaussian_of_tendsto_cdf {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {μ : ι → ProbabilityMeasure ℝ}
    (h : ∀ x, Tendsto (fun i => cdf (μ i : Measure ℝ) x) l (𝓝 (cdf (gaussianReal 0 1) x))) :
    Tendsto μ l (𝓝 stdGaussianPM) :=
  tendsto_probabilityMeasure_of_tendsto_cdf h

/-- Bridge, random-variable form: pointwise convergence of the CDFs of the laws of `X i`
to the standard Gaussian CDF gives convergence in distribution to a standard Gaussian. -/
theorem tendstoInDistribution_stdGaussian_of_tendsto_cdf {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {X : ∀ i, Ω i → ℝ}
    (hX : ∀ i, AEMeasurable (X i) (P i))
    (h : ∀ x, Tendsto (fun i => cdf ((P i).map (X i)) x) l (𝓝 (cdf (gaussianReal 0 1) x))) :
    TendstoInDistribution X l (id : ℝ → ℝ) P (gaussianReal 0 1) where
  forall_aemeasurable := hX
  aemeasurable_limit := aemeasurable_id
  tendsto := by
    apply tendsto_probabilityMeasure_of_tendsto_cdf
    intro x
    simpa [Measure.map_id] using h x

/-! ## Finitely supported laws on `ℕ` -/

/-- A finitely supported law on `ℕ` with real weights `w k`, `k ∈ s`. -/
noncomputable def finiteLaw (s : Finset ℕ) (w : ℕ → ℝ) : Measure ℕ :=
  ∑ k ∈ s, ENNReal.ofReal (w k) • Measure.dirac k

theorem finiteLaw_apply (s : Finset ℕ) (w : ℕ → ℝ) (A : Set ℕ) :
    finiteLaw s w A = ∑ k ∈ s, ENNReal.ofReal (w k) * A.indicator 1 k := by
  rw [finiteLaw, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ (MeasurableSet.of_discrete), smul_eq_mul]

theorem finiteLaw_real_apply (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (A : Set ℕ)
    [DecidablePred (· ∈ A)] :
    (finiteLaw s w).real A = ∑ k ∈ s with k ∈ A, w k := by
  rw [measureReal_def, finiteLaw_apply, ENNReal.toReal_sum
    (fun k _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      by_cases hk : k ∈ A <;> simp [hk])), Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ A <;> simp [hk, ENNReal.toReal_ofReal (hw k)]

theorem isProbabilityMeasure_finiteLaw {s : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hsum : ∑ k ∈ s, w k = 1) : IsProbabilityMeasure (finiteLaw s w) := by
  constructor
  rw [finiteLaw_apply, ← ENNReal.ofReal_one, ← hsum,
    ENNReal.ofReal_sum_of_nonneg (fun k _ => hw k)]
  simp

/-- The CDF of the image of a finite law: a filtered sum of the weights. -/
theorem cdf_map_finiteLaw {s : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hsum : ∑ k ∈ s, w k = 1) (f : ℕ → ℝ) (x : ℝ) :
    cdf ((finiteLaw s w).map f) x = ∑ k ∈ s with f k ≤ x, w k := by
  have := isProbabilityMeasure_finiteLaw hw hsum
  have := Measure.isProbabilityMeasure_map (μ := finiteLaw s w)
    (measurable_of_countable f).aemeasurable
  rw [cdf_eq_real, map_measureReal_apply (measurable_of_countable f) measurableSet_Iic,
    @finiteLaw_real_apply s w hw (f ⁻¹' Set.Iic x) (Classical.decPred _)]
  exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)

/-- Bridge for finitely supported laws on `ℕ`: if the filtered weight sums (the CDFs of the images
under `f n`) converge at every point to the standard Gaussian CDF, then `f n` converges in
distribution to a standard Gaussian. -/
theorem tendstoInDistribution_finiteLaw (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (hw : ∀ n k, 0 ≤ w n k) (hsum : ∀ n, ∑ k ∈ s n, w n k = 1) (f : ℕ → ℕ → ℝ)
    (h : ∀ x, Tendsto (fun n => ∑ k ∈ s n with f n k ≤ x, w n k) atTop
      (𝓝 (cdf (gaussianReal 0 1) x))) :
    haveI := fun n => isProbabilityMeasure_finiteLaw (hw n) (hsum n)
    TendstoInDistribution f atTop (id : ℝ → ℝ) (fun n => finiteLaw (s n) (w n))
      (gaussianReal 0 1) := by
  have := fun n => isProbabilityMeasure_finiteLaw (hw n) (hsum n)
  refine tendstoInDistribution_stdGaussian_of_tendsto_cdf
    (fun n => (measurable_of_countable (f n)).aemeasurable) fun x => ?_
  simp_rw [cdf_map_finiteLaw (hw _) (hsum _)]
  exact h x

end PhiLemmas


/-! Part 9: local limit theorem and assembly -/

namespace CayleyPyConj13

open Finset Filter Topology

lemma log_one_add_near {y : ℝ} (hy : |y| ≤ 1 / 2) : |Real.log (1 + y) - y| ≤ 2 * y ^ 2 := by
  have hy' := abs_le.mp hy
  have h1 : 0 < 1 + y := by linarith
  have hup : Real.log (1 + y) ≤ y := by
    have := Real.log_le_sub_one_of_pos h1; linarith
  have hlo : 1 - (1 + y)⁻¹ ≤ Real.log (1 + y) := Real.one_sub_inv_le_log_of_pos h1
  have e : 1 - (1 + y)⁻¹ = y - y ^ 2 / (1 + y) := by field_simp; ring
  have h2 : y ^ 2 / (1 + y) ≤ 2 * y ^ 2 := by
    rw [div_le_iff₀ h1]; nlinarith [sq_nonneg y]
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]

lemma log_ratio_near {μ : ℝ} (hμ : 0 < μ) :
    |Real.log μ - Real.log (μ + 1)| ≤ 1 / μ := by
  have h1 : Real.log (μ + 1) = Real.log μ + Real.log (1 + 1 / μ) := by
    rw [← Real.log_mul hμ.ne' (by positivity)]; congr 1; field_simp
  have hpos : 0 < 1 / μ := by positivity
  have h2 : 0 ≤ Real.log (1 + 1 / μ) := Real.log_nonneg (by linarith)
  have h3 : Real.log (1 + 1 / μ) ≤ 1 / μ := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / μ by positivity); linarith
  rw [h1, abs_le]; constructor <;> linarith

/-- One step of the local estimate: `log ((α-u)(β-u)) - 2 log (γ+u)` is `-(1/α+1/β+2/γ) u`
up to a small error, when `αβ = μ^2` and `γ = μ + 1`. -/
lemma step_bound (α β γ μ u : ℝ) (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 < β) (hγ : γ = μ + 1)
    (hαβ : α * β = μ ^ 2) (hu1 : |u| ≤ α / 2) (hu2 : |u| ≤ β / 2) (hu3 : |u| ≤ γ / 2) :
    |Real.log ((α - u) * (β - u)) - 2 * Real.log (γ + u) + (1 / α + 1 / β + 2 / γ) * u| ≤
      2 / μ + 2 * u ^ 2 * (1 / α ^ 2 + 1 / β ^ 2 + 2 / γ ^ 2) := by
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have ha := abs_le.mp hu1
  have hb := abs_le.mp hu2
  have hc := abs_le.mp hu3
  have e1 : α - u = α * (1 + (-u / α)) := by field_simp; ring
  have e2 : β - u = β * (1 + (-u / β)) := by field_simp; ring
  have e3 : γ + u = γ * (1 + u / γ) := by field_simp
  have p1 : 0 < 1 + (-u / α) := by
    have : u / α ≤ 1 / 2 := by rw [div_le_iff₀ hα]; linarith
    rw [neg_div]; linarith
  have p2 : 0 < 1 + (-u / β) := by
    have : u / β ≤ 1 / 2 := by rw [div_le_iff₀ hβ]; linarith
    rw [neg_div]; linarith
  have p3 : 0 < 1 + u / γ := by
    have : -(1 / 2) ≤ u / γ := by rw [le_div_iff₀ hγ0]; linarith
    linarith
  have hlog : Real.log ((α - u) * (β - u)) - 2 * Real.log (γ + u) =
      2 * (Real.log μ - Real.log (μ + 1)) + Real.log (1 + (-u / α)) + Real.log (1 + (-u / β))
        - 2 * Real.log (1 + u / γ) := by
    rw [e1, e2, e3, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    have : Real.log α + Real.log β = 2 * Real.log μ := by
      rw [← Real.log_mul hα.ne' hβ.ne', hαβ, Real.log_pow]; push_cast; ring
    rw [hγ]; linarith
  have q1 : |-u / α| ≤ 1 / 2 := by
    rw [abs_div, abs_neg, abs_of_pos hα, div_le_iff₀ hα]; linarith
  have q2 : |-u / β| ≤ 1 / 2 := by
    rw [abs_div, abs_neg, abs_of_pos hβ, div_le_iff₀ hβ]; linarith
  have q3 : |u / γ| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hγ0, div_le_iff₀ hγ0]; linarith
  have r1 := log_one_add_near q1
  have r2 := log_one_add_near q2
  have r3 := log_one_add_near q3
  have r0 := log_ratio_near hμ
  have sq1 : (-u / α) ^ 2 = u ^ 2 * (1 / α ^ 2) := by field_simp
  have sq2 : (-u / β) ^ 2 = u ^ 2 * (1 / β ^ 2) := by field_simp
  have sq3 : (u / γ) ^ 2 = u ^ 2 * (1 / γ ^ 2) := by field_simp
  rw [sq1] at r1; rw [sq2] at r2; rw [sq3] at r3
  rw [hlog]
  have elin : (1 / α + 1 / β + 2 / γ) * u = -(-u / α) - (-u / β) + 2 * (u / γ) := by
    field_simp; ring
  rw [elin]
  have key : 2 * (Real.log μ - Real.log (μ + 1)) + Real.log (1 + -u / α) +
      Real.log (1 + -u / β) - 2 * Real.log (1 + u / γ) + (-(-u / α) - -u / β + 2 * (u / γ)) =
      2 * (Real.log μ - Real.log (μ + 1)) + (Real.log (1 + -u / α) - (-u / α)) +
      (Real.log (1 + -u / β) - (-u / β)) - 2 * (Real.log (1 + u / γ) - u / γ) := by ring
  rw [key]
  calc _ ≤ |2 * (Real.log μ - Real.log (μ + 1))| + |Real.log (1 + -u / α) - (-u / α)| +
        |Real.log (1 + -u / β) - (-u / β)| + |2 * (Real.log (1 + u / γ) - u / γ)| := by
        have := abs_sub (2 * (Real.log μ - Real.log (μ + 1)) + (Real.log (1 + -u / α) - (-u / α)) +
          (Real.log (1 + -u / β) - (-u / β))) (2 * (Real.log (1 + u / γ) - u / γ))
        have := abs_add_three (2 * (Real.log μ - Real.log (μ + 1)))
          (Real.log (1 + -u / α) - (-u / α)) (Real.log (1 + -u / β) - (-u / β))
        linarith
    _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_two]
        have : 2 * (1 / μ) = 2 / μ := by ring
        have expand : 2 * u ^ 2 * (1 / α ^ 2 + 1 / β ^ 2 + 2 / γ ^ 2) = 2 * (u ^ 2 * (1 / α ^ 2)) +
            2 * (u ^ 2 * (1 / β ^ 2)) + 2 * (2 * (u ^ 2 * (1 / γ ^ 2))) := by ring
        rw [expand]
        linarith

/-- Telescoping: a function with steps at most `e` moves at most `e (q - p)` on `[p, q]`. -/
lemma telescope (D : ℕ → ℝ) (e : ℝ) (p q : ℕ) (hpq : p ≤ q)
    (h : ∀ j, p ≤ j → j < q → |D (j + 1) - D j| ≤ e) : |D q - D p| ≤ e * ((q : ℝ) - p) := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hpq ih =>
    have h1 := ih (fun j hj hjq => h j hj (by omega))
    have h2 := h q hpq (by omega)
    have : D (q + 1) - D p = (D (q + 1) - D q) + (D q - D p) := by ring
    rw [this]
    push_cast
    calc _ ≤ |D (q + 1) - D q| + |D q - D p| := abs_add_le _ _
      _ ≤ e + e * ((q : ℝ) - p) := by linarith
      _ = _ := by ring

lemma wt_pos' (A B j : ℕ) (h1 : j ≤ A) (h2 : j ≤ B) : 0 < wt A B j := by
  unfold wt
  have := Nat.choose_pos h1
  have := Nat.choose_pos h2
  positivity

lemma div_sq_le {U s K : ℝ} (hs : 0 < s) (hU : 0 ≤ U) (h : U ≤ K * s) :
    U / s ^ 2 ≤ K / s ∧ U ^ 3 / s ^ 4 ≤ K ^ 3 / s := by
  have hr : U / s ≤ K := by rw [div_le_iff₀ hs]; exact h
  have hr0 : 0 ≤ U / s := by positivity
  constructor
  · have : U / s ^ 2 = (U / s) / s := by field_simp
    rw [this]; exact div_le_div_of_nonneg_right hr hs.le
  · have : U ^ 3 / s ^ 4 = (U / s) ^ 3 / s := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hr0 hr 3) hs.le

set_option maxHeartbeats 1000000 in
/-- The local estimate for the weights `C(A,k) C(B,k)`: around `μ = AB/(A+B)`, on the window
`|k - μ| ≤ L s` with `s^2` the variance, `log w(k) - log w(⌊μ⌋)` is `-(k-μ)^2/(2 s^2)` up to
`16 (L+1)^3 / s`. -/
lemma local_core (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (μ s L : ℝ)
    (hμ : μ = (A : ℝ) * B / ((A : ℝ) + B))
    (hs2 : s ^ 2 = (A : ℝ) ^ 2 * B ^ 2 / (((A : ℝ) + B) ^ 2 * ((A : ℝ) + B - 1)))
    (hs : 0 < s) (hL : 1 ≤ L) (hsL : 2 * L + 2 ≤ s) (k : ℕ) (hk : |(k : ℝ) - μ| ≤ L * s) :
    0 < wt A B k ∧ |Real.log (wt A B k) - Real.log (wt A B ⌊μ⌋₊) + ((k : ℝ) - μ) ^ 2 / (2 * s ^ 2)|
      ≤ 16 * (L + 1) ^ 3 / s := by
  have hAR : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
  set N : ℝ := (A : ℝ) + B with hN
  have hN2 : 2 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hN1 : 0 < N - 1 := by linarith
  set α : ℝ := (A : ℝ) ^ 2 / N with hα
  set β : ℝ := (B : ℝ) ^ 2 / N with hβ
  set γ : ℝ := μ + 1 with hγ
  set c : ℝ := 1 / α + 1 / β + 2 / γ with hc
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hα0 : 0 < α := by positivity
  have hβ0 : 0 < β := by positivity
  have hγ0 : 0 < γ := by linarith
  have fα : α = A - μ := by rw [hα, hμ]; field_simp; ring
  have fβ : β = B - μ := by rw [hβ, hμ]; field_simp; ring
  have fαβ : α * β = μ ^ 2 := by rw [hα, hβ, hμ]; field_simp
  have hB1 : (B : ℝ) ≤ N - 1 := by linarith
  have hA1 : (A : ℝ) ≤ N - 1 := by linarith
  have hABN : (A : ℝ) * B ≤ N * (N - 1) :=
    mul_le_mul (by linarith) hB1 (by positivity) (by linarith)
  have s2α : s ^ 2 ≤ α := by
    rw [hs2, hα, div_le_div_iff₀ (by positivity) hN0]
    have h : (B : ℝ) * B ≤ N * (N - 1) := mul_le_mul (by linarith) hB1 (by positivity) (by linarith)
    have hA2 : (0 : ℝ) ≤ (A : ℝ) ^ 2 * N := by positivity
    calc (A : ℝ) ^ 2 * B ^ 2 * N = ((A : ℝ) ^ 2 * N) * (B * B) := by ring
      _ ≤ ((A : ℝ) ^ 2 * N) * (N * (N - 1)) := mul_le_mul_of_nonneg_left h hA2
      _ = _ := by ring
  have s2β : s ^ 2 ≤ β := by
    rw [hs2, hβ, div_le_div_iff₀ (by positivity) hN0]
    have h : (A : ℝ) * A ≤ N * (N - 1) := mul_le_mul (by linarith) hA1 (by positivity) (by linarith)
    have hB2 : (0 : ℝ) ≤ (B : ℝ) ^ 2 * N := by positivity
    calc (A : ℝ) ^ 2 * B ^ 2 * N = ((B : ℝ) ^ 2 * N) * (A * A) := by ring
      _ ≤ ((B : ℝ) ^ 2 * N) * (N * (N - 1)) := mul_le_mul_of_nonneg_left h hB2
      _ = _ := by ring
  have s2μ : s ^ 2 ≤ μ := by
    rw [hs2, hμ, div_le_div_iff₀ (by positivity) hN0]
    have h0 : (0 : ℝ) ≤ (A : ℝ) * B * N := by positivity
    calc (A : ℝ) ^ 2 * B ^ 2 * N = ((A : ℝ) * B * N) * (A * B) := by ring
      _ ≤ ((A : ℝ) * B * N) * (N * (N - 1)) := mul_le_mul_of_nonneg_left hABN h0
      _ = _ := by ring
  have s2N : s ^ 2 ≤ N - 1 := by
    rw [hs2, div_le_iff₀ (by positivity)]
    have h0 : (0 : ℝ) ≤ (A : ℝ) * B := by positivity
    have := pow_le_pow_left₀ h0 hABN 2
    calc (A : ℝ) ^ 2 * B ^ 2 = ((A : ℝ) * B) ^ 2 := by ring
      _ ≤ (N * (N - 1)) ^ 2 := this
      _ = _ := by ring
  have s2γ : s ^ 2 ≤ γ := by linarith
  have hs2pos : 0 < s ^ 2 := by positivity
  have hcs : |1 - c * s ^ 2| ≤ 1 / (N - 1) := by
    have e : 1 - c * s ^ 2 = ((A : ℝ) * B - N) / (((A : ℝ) * B + N) * (N - 1)) := by
      rw [hc, hs2, hα, hβ, hγ, hμ]
      field_simp
      ring
    have hp : 0 < ((A : ℝ) * B + N) * (N - 1) := mul_pos (by positivity) hN1
    rw [e, abs_div, abs_of_pos hp, div_le_div_iff₀ hp hN1]
    have h0 : (0 : ℝ) ≤ (A : ℝ) * B := by positivity
    have : |(A : ℝ) * B - N| ≤ (A : ℝ) * B + N := by
      rw [abs_le]; constructor <;> linarith
    have := mul_le_mul_of_nonneg_right this hN1.le
    linarith
  have hcs' : |1 - c * s ^ 2| ≤ 1 / s ^ 2 :=
    hcs.trans (one_div_le_one_div_of_le hs2pos s2N)
  have i1 : 1 / α ≤ 1 / s ^ 2 := one_div_le_one_div_of_le hs2pos s2α
  have i2 : 1 / β ≤ 1 / s ^ 2 := one_div_le_one_div_of_le hs2pos s2β
  have i3 : 1 / γ ≤ 1 / s ^ 2 := one_div_le_one_div_of_le hs2pos s2γ
  have i4 : 1 / μ ≤ 1 / s ^ 2 := one_div_le_one_div_of_le hs2pos s2μ
  have hc0 : 0 ≤ c := by positivity
  have hc4 : c ≤ 4 / s ^ 2 := by
    have : 2 / γ = 2 * (1 / γ) := by ring
    have : 4 / s ^ 2 = 4 * (1 / s ^ 2) := by ring
    linarith
  set U : ℝ := L * s + 1 with hU
  have hs1 : 1 ≤ s := by linarith
  have hLs0 : 0 ≤ L * s := by positivity
  have hU1 : 1 ≤ U := by linarith
  have hUs : U ≤ s ^ 2 / 2 := by
    have h := mul_le_mul_of_nonneg_right hsL hs.le
    have : s ^ 2 = s * s := by ring
    nlinarith only [h, this, hs1]
  have hUL : U ≤ (L + 1) * s := by linarith
  set e : ℝ := 2 / s ^ 2 + 8 * U ^ 2 / s ^ 4 with he
  set D : ℕ → ℝ := fun j => Real.log (wt A B j) + c * (((j : ℝ) - μ) ^ 2 - j) / 2 with hD
  -- positivity on the window
  have pos : ∀ j : ℕ, |(j : ℝ) - μ| ≤ U → 0 < wt A B j ∧ (j : ℝ) - μ ≤ α / 2 ∧
      (j : ℝ) - μ ≤ β / 2 ∧ |(j : ℝ) - μ| ≤ γ / 2 := by
    intro j hj
    have hj' := abs_le.mp hj
    have ha : (j : ℝ) - μ ≤ α / 2 := by linarith
    have hb : (j : ℝ) - μ ≤ β / 2 := by linarith
    have h1 : (j : ℝ) < A := by linarith
    have h2 : (j : ℝ) < B := by linarith
    have h1' : j ≤ A := by exact_mod_cast h1.le
    have h2' : j ≤ B := by exact_mod_cast h2.le
    refine ⟨wt_pos' A B j h1' h2', ha, hb, ?_⟩
    rw [abs_le]; constructor <;> linarith
  have step : ∀ j : ℕ, |(j : ℝ) - μ| ≤ U → |D (j + 1) - D j| ≤ e := by
    intro j hj
    obtain ⟨hw, ha, hb, hg⟩ := pos j hj
    have hj' := abs_le.mp hj
    set u : ℝ := (j : ℝ) - μ with hu
    have hAj : (A : ℝ) - j = α - u := by rw [fα, hu]; ring
    have hBj : (B : ℝ) - j = β - u := by rw [fβ, hu]; ring
    have hj1 : (j : ℝ) + 1 = γ + u := by rw [hγ, hu]; ring
    have p1 : 0 < α - u := by linarith
    have p2 : 0 < β - u := by linarith
    have p3 : 0 < γ + u := by rw [← hj1]; positivity
    have hsucc := wt_succ A B j
    rw [hAj, hBj, hj1] at hsucc
    have hw1 : 0 < wt A B (j + 1) := by
      have : 0 < wt A B (j + 1) * (γ + u) ^ 2 := by rw [hsucc]; positivity
      exact pos_of_mul_pos_left this (by positivity)
    have hlog : Real.log (wt A B (j + 1)) = Real.log (wt A B j) +
        Real.log ((α - u) * (β - u)) - 2 * Real.log (γ + u) := by
      have := congrArg Real.log hsucc
      rw [Real.log_mul hw1.ne' (by positivity), Real.log_mul hw.ne' (by positivity),
        Real.log_pow] at this
      push_cast at this
      linarith
    have hDs : D (j + 1) - D j = Real.log ((α - u) * (β - u)) - 2 * Real.log (γ + u) +
        (1 / α + 1 / β + 2 / γ) * u := by
      simp only [hD]
      rw [hlog]
      push_cast
      rw [← hc, hu]
      ring
    rw [hDs]
    have hu1 : |u| ≤ α / 2 := by rw [abs_le]; constructor <;> linarith
    have hu2 : |u| ≤ β / 2 := by rw [abs_le]; constructor <;> linarith
    refine (step_bound α β γ μ u hμ0 hα0 hβ0 hγ fαβ hu1 hu2 hg).trans ?_
    have hu2' : u ^ 2 ≤ U ^ 2 := by
      have := sq_abs u
      rw [← this]
      exact pow_le_pow_left₀ (abs_nonneg u) hj 2
    have j1 : 1 / α ^ 2 ≤ 1 / s ^ 4 := by
      have : (s ^ 2) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ hs2pos.le s2α 2
      rw [← pow_mul] at this
      exact one_div_le_one_div_of_le (by positivity) this
    have j2 : 1 / β ^ 2 ≤ 1 / s ^ 4 := by
      have : (s ^ 2) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hs2pos.le s2β 2
      rw [← pow_mul] at this
      exact one_div_le_one_div_of_le (by positivity) this
    have j3 : 1 / γ ^ 2 ≤ 1 / s ^ 4 := by
      have : (s ^ 2) ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ hs2pos.le s2γ 2
      rw [← pow_mul] at this
      exact one_div_le_one_div_of_le (by positivity) this
    have k1 : 1 / α ^ 2 + 1 / β ^ 2 + 2 / γ ^ 2 ≤ 4 * (1 / s ^ 4) := by
      have : 2 / γ ^ 2 = 2 * (1 / γ ^ 2) := by ring
      linarith
    have k2 : 2 / μ ≤ 2 / s ^ 2 := by
      have : 2 / μ = 2 * (1 / μ) := by ring
      have : 2 / s ^ 2 = 2 * (1 / s ^ 2) := by ring
      linarith
    have k3 : 2 * u ^ 2 * (1 / α ^ 2 + 1 / β ^ 2 + 2 / γ ^ 2) ≤ 8 * U ^ 2 / s ^ 4 := by
      have h0 : 0 ≤ 1 / α ^ 2 + 1 / β ^ 2 + 2 / γ ^ 2 := by positivity
      calc 2 * u ^ 2 * (1 / α ^ 2 + 1 / β ^ 2 + 2 / γ ^ 2)
          ≤ 2 * U ^ 2 * (4 * (1 / s ^ 4)) := by
            apply mul_le_mul (by linarith) k1 h0 (by positivity)
        _ = 8 * U ^ 2 / s ^ 4 := by ring
    rw [he]; linarith
  -- the reference point
  set k0 : ℕ := ⌊μ⌋₊ with hk0
  have hk0a : (k0 : ℝ) ≤ μ := Nat.floor_le hμ0.le
  have hk0b : μ < k0 + 1 := Nat.lt_floor_add_one μ
  have hk' := abs_le.mp hk
  have hLs : 0 ≤ L * s := by positivity
  have hkk0 : |(k : ℝ) - k0| ≤ U := by
    rw [abs_le]; constructor <;> linarith
  have hDk : |D k - D k0| ≤ e * U := by
    have he0 : 0 ≤ e := by positivity
    rcases le_total k0 k with h | h
    · have := telescope D e k0 k h (fun j hj hjk => step j (by
        have : (k0 : ℝ) ≤ j := by exact_mod_cast hj
        have : (j : ℝ) < k := by exact_mod_cast hjk
        rw [abs_le]; constructor <;> linarith))
      have hc' : (k : ℝ) - k0 ≤ U := (abs_le.mp hkk0).2
      calc _ ≤ e * ((k : ℝ) - k0) := this
        _ ≤ e * U := mul_le_mul_of_nonneg_left hc' he0
    · have := telescope D e k k0 h (fun j hj hjk => step j (by
        have : (k : ℝ) ≤ j := by exact_mod_cast hj
        have : (j : ℝ) < k0 := by exact_mod_cast hjk
        rw [abs_le]; constructor <;> linarith))
      rw [abs_sub_comm]
      have hc' : (k0 : ℝ) - k ≤ U := by linarith [(abs_le.mp hkk0).1]
      calc _ ≤ e * ((k0 : ℝ) - k) := this
        _ ≤ e * U := mul_le_mul_of_nonneg_left hc' he0
  refine ⟨(pos k (by linarith [hk])).1, ?_⟩
  have hsplit : Real.log (wt A B k) - Real.log (wt A B k0) + ((k : ℝ) - μ) ^ 2 / (2 * s ^ 2) =
      (D k - D k0) + ((k : ℝ) - μ) ^ 2 * (1 - c * s ^ 2) / (2 * s ^ 2) +
        c * ((k : ℝ) - k0) / 2 + c * ((k0 : ℝ) - μ) ^ 2 / 2 := by
    simp only [hD]
    field_simp
    ring
  rw [hsplit]
  -- the four error terms
  have t2 : |((k : ℝ) - μ) ^ 2 * (1 - c * s ^ 2) / (2 * s ^ 2)| ≤ L ^ 2 / (2 * s ^ 2) := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * s ^ 2)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hq : ((k : ℝ) - μ) ^ 2 ≤ (L * s) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hk 2
    rw [abs_of_nonneg (sq_nonneg _)]
    calc ((k : ℝ) - μ) ^ 2 * |1 - c * s ^ 2| ≤ (L * s) ^ 2 * (1 / s ^ 2) :=
          mul_le_mul hq hcs' (abs_nonneg _) (by positivity)
      _ = L ^ 2 := by field_simp
  have t3 : |c * ((k : ℝ) - k0) / 2| ≤ 2 * U / s ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg hc0, abs_two]
    have := mul_le_mul hc4 hkk0 (abs_nonneg _) (by positivity)
    have e' : 4 / s ^ 2 * U / 2 = 2 * U / s ^ 2 := by ring
    linarith
  have t4 : |c * ((k0 : ℝ) - μ) ^ 2 / 2| ≤ 2 / s ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg hc0, abs_two, abs_of_nonneg (sq_nonneg _)]
    have hsq : ((k0 : ℝ) - μ) ^ 2 ≤ 1 := by
      have h1 : 0 ≤ μ - k0 := by linarith
      have h2 : μ - k0 ≤ 1 := by linarith
      calc ((k0 : ℝ) - μ) ^ 2 = (μ - k0) * (μ - k0) := by ring
        _ ≤ 1 * 1 := mul_le_mul h2 h2 h1 zero_le_one
        _ = 1 := by ring
    have := mul_le_mul hc4 hsq (sq_nonneg _) (by positivity)
    have e' : 4 / s ^ 2 * 1 / 2 = 2 / s ^ 2 := by ring
    linarith
  obtain ⟨d1, d3⟩ := div_sq_le hs (by linarith) hUL
  have heU : e * U ≤ 2 * ((L + 1) / s) + 8 * ((L + 1) ^ 3 / s) := by
    have : e * U = 2 * (U / s ^ 2) + 8 * (U ^ 3 / s ^ 4) := by rw [he]; ring
    rw [this]; linarith
  have hL3 : L ^ 2 ≤ (L + 1) ^ 3 := by
    have : (L + 1) ^ 3 = L ^ 2 * (L + 3) + (3 * L + 1) := by ring
    have : 0 ≤ L ^ 2 * (L + 2) := by positivity
    nlinarith only [this, hL]
  have hL3' : (1 : ℝ) ≤ (L + 1) ^ 3 := one_le_pow₀ (by linarith)
  have t2' : L ^ 2 / (2 * s ^ 2) ≤ (L + 1) ^ 3 / s := by
    rw [div_le_div_iff₀ (by positivity) hs]
    have h1 : L ^ 2 * s ≤ (L + 1) ^ 3 * s := mul_le_mul_of_nonneg_right hL3 hs.le
    have h2 : s ≤ 2 * s ^ 2 := by nlinarith only [hs1]
    have h3 : (L + 1) ^ 3 * s ≤ (L + 1) ^ 3 * (2 * s ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have t4' : 2 / s ^ 2 ≤ 2 * ((L + 1) ^ 3 / s) := by
    have h1 : 1 / s ^ 2 ≤ 1 / s := by
      apply one_div_le_one_div_of_le hs; nlinarith only [hs1]
    have h2 : 1 / s ≤ (L + 1) ^ 3 / s := div_le_div_of_nonneg_right hL3' hs.le
    have : 2 / s ^ 2 = 2 * (1 / s ^ 2) := by ring
    linarith
  have t3' : 2 * U / s ^ 2 ≤ 2 * ((L + 1) / s) := by
    have : 2 * U / s ^ 2 = 2 * (U / s ^ 2) := by ring
    linarith
  have hL1 : (L + 1) / s ≤ (L + 1) ^ 3 / s := by
    apply div_le_div_of_nonneg_right _ hs.le
    have : (L + 1) ^ 3 = (L + 1) * (L + 1) ^ 2 := by ring
    have : 1 ≤ (L + 1) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith only [this, hL, ‹(L + 1) ^ 3 = (L + 1) * (L + 1) ^ 2›]
  have fin : 16 * (L + 1) ^ 3 / s = 16 * ((L + 1) ^ 3 / s) := by ring
  have hY : 0 ≤ (L + 1) ^ 3 / s := by positivity
  rw [fin]
  calc _ ≤ |D k - D k0| + |((k : ℝ) - μ) ^ 2 * (1 - c * s ^ 2) / (2 * s ^ 2)| +
        |c * ((k : ℝ) - k0) / 2| + |c * ((k0 : ℝ) - μ) ^ 2 / 2| := by
        have := abs_add_three (D k - D k0) (((k : ℝ) - μ) ^ 2 * (1 - c * s ^ 2) / (2 * s ^ 2))
          (c * ((k : ℝ) - k0) / 2)
        have := abs_add_le ((D k - D k0) + ((k : ℝ) - μ) ^ 2 * (1 - c * s ^ 2) / (2 * s ^ 2) +
          c * ((k : ℝ) - k0) / 2) (c * ((k0 : ℝ) - μ) ^ 2 / 2)
        linarith
    _ ≤ _ := by linarith


/-- `s^2 ≤ μ` and `s^2 ≤ A - μ` for the weights `C(A,k) C(B,k)`. -/
lemma s2_le (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (μ s : ℝ)
    (hμ : μ = (A : ℝ) * B / ((A : ℝ) + B))
    (hs2 : s ^ 2 = (A : ℝ) ^ 2 * B ^ 2 / (((A : ℝ) + B) ^ 2 * ((A : ℝ) + B - 1))) :
    s ^ 2 ≤ μ ∧ s ^ 2 ≤ (A : ℝ) - μ := by
  have hAR : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
  set N : ℝ := (A : ℝ) + B with hN
  have hN0 : 0 < N := by linarith
  have hN1 : 0 < N - 1 := by linarith
  have hB1 : (B : ℝ) ≤ N - 1 := by linarith
  have hABN : (A : ℝ) * B ≤ N * (N - 1) :=
    mul_le_mul (by linarith) hB1 (by positivity) (by linarith)
  have fα : (A : ℝ) - μ = (A : ℝ) ^ 2 / N := by rw [hμ]; field_simp; ring
  constructor
  · rw [hs2, hμ, div_le_div_iff₀ (by positivity) hN0]
    have h0 : (0 : ℝ) ≤ (A : ℝ) * B * N := by positivity
    calc (A : ℝ) ^ 2 * B ^ 2 * N = ((A : ℝ) * B * N) * (A * B) := by ring
      _ ≤ ((A : ℝ) * B * N) * (N * (N - 1)) := mul_le_mul_of_nonneg_left hABN h0
      _ = _ := by ring
  · rw [fα, hs2, div_le_div_iff₀ (by positivity) hN0]
    have h : (B : ℝ) * B ≤ N * (N - 1) := mul_le_mul (by linarith) hB1 (by positivity) (by linarith)
    have hA2 : (0 : ℝ) ≤ (A : ℝ) ^ 2 * N := by positivity
    calc (A : ℝ) ^ 2 * B ^ 2 * N = ((A : ℝ) ^ 2 * N) * (B * B) := by ring
      _ ≤ ((A : ℝ) ^ 2 * N) * (N * (N - 1)) := mul_le_mul_of_nonneg_left h hA2
      _ = _ := by ring

/-- Lattice points of a real window `[l, r] ⊆ [0, n]`, as integers or as naturals. -/
lemma sum_Icc_int_eq (f : ℝ → ℝ) (l r : ℝ) (n : ℕ) (hl : 0 ≤ l) (hr : r ≤ n) :
    ∑ k ∈ Finset.Icc ⌈l⌉ ⌊r⌋, f k =
      ∑ k ∈ (range (n + 1)).filter (fun k : ℕ => l ≤ k ∧ (k : ℝ) ≤ r), f k := by
  have hc0 : 0 ≤ ⌈l⌉ := Int.ceil_nonneg hl
  apply Finset.sum_nbij' (fun k : ℤ => k.toNat) (fun k : ℕ => (k : ℤ))
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    have ha0 : 0 ≤ a := hc0.trans ha.1
    have hcast : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
      have : ((a.toNat : ℤ) : ℝ) = (a : ℝ) := by rw [Int.toNat_of_nonneg ha0]
      rw [← this]; rfl
    have h1 : l ≤ (a : ℝ) := Int.ceil_le.mp ha.1
    have h2 : (a : ℝ) ≤ r := Int.le_floor.mp ha.2
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, by rw [hcast]; exact h1, by rw [hcast]; exact h2⟩
    have : ((a.toNat : ℕ) : ℝ) ≤ n := by rw [hcast]; linarith
    have : a.toNat ≤ n := by exact_mod_cast this
    omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    simp only [Finset.mem_Icc]
    constructor
    · apply Int.ceil_le.mpr; push_cast; exact ha.2.1
    · apply Int.le_floor.mpr; push_cast; exact ha.2.2
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    exact Int.toNat_of_nonneg (hc0.trans ha.1)
  · intro a _
    simp
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    have ha0 : 0 ≤ a := hc0.trans ha.1
    have : ((a.toNat : ℤ) : ℝ) = (a : ℝ) := by rw [Int.toNat_of_nonneg ha0]
    rw [← this]; rfl

section Part9

variable {move : List Bool → List Bool → Prop}

lemma mean_AB (hm : GoodMove move) (n : ℕ) (hn : 1 ≤ n) :
    mean move n = ((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ) /
      (((n / 2 : ℕ) : ℝ) + ((n - n / 2 : ℕ) : ℝ)) := by
  have hN : ((n / 2 : ℕ) : ℝ) + ((n - n / 2 : ℕ) : ℝ) = n := by
    rw [← Nat.cast_add]; congr 1; omega
  rw [hN, eq_div_iff (by positivity)]
  exact mean_mul hm n

lemma var_AB (hm : GoodMove move) (n : ℕ) (hn : 2 ≤ n) :
    variance move n = ((n / 2 : ℕ) : ℝ) ^ 2 * ((n - n / 2 : ℕ) : ℝ) ^ 2 /
      ((((n / 2 : ℕ) : ℝ) + ((n - n / 2 : ℕ) : ℝ)) ^ 2 *
        (((n / 2 : ℕ) : ℝ) + ((n - n / 2 : ℕ) : ℝ) - 1)) := by
  set A := n / 2 with hA
  set B := n - n / 2 with hB
  unfold variance
  rw [central_eq hm n A B hA.symm hB.symm, central2]
  have hAn : A ≤ n := Nat.div_le_self n 2
  have h1 := rel1 A B n hAn
  have h2 := rel2 A B n hAn
  have h0 := (S0_pos A B n).ne'
  have hN : (A : ℝ) + B = n := by rw [← Nat.cast_add]; congr 1; omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [hN] at h1 h2 ⊢
  have ha : (n : ℝ) ≠ 0 := by positivity
  have hb : (n : ℝ) - 1 ≠ 0 := by linarith
  have e1 : S A B n 1 = A * B * S A B n 0 / n := by
    rw [eq_div_iff ha]; linear_combination h1
  have e2 : S A B n 2 = A * B * S A B n 1 / (n - 1) := by
    rw [eq_div_iff hb]; linear_combination h2
  rw [e2, e1]
  field_simp
  ring

lemma four_AB (n : ℕ) :
    ((n : ℝ) - 1) * n ≤ 4 * (((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ)) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h1 : 2 * m / 2 = m := by omega
    have h2 : 2 * m - m = m := by omega
    rw [h1, h2]; push_cast
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  · have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : 2 * m + 1 - m = m + 1 := by omega
    rw [h1, h2]; push_cast
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith

lemma var_lower (hm : GoodMove move) (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℝ) - 1) / 16 ≤ variance move n := by
  rw [var_AB hm n hn]
  have hN : ((n / 2 : ℕ) : ℝ) + ((n - n / 2 : ℕ) : ℝ) = n := by
    rw [← Nat.cast_add]; congr 1; omega
  rw [hN]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 := four_AB n
  rw [div_le_div_iff₀ (by norm_num) (by nlinarith)]
  have h0 : 0 ≤ ((n : ℝ) - 1) * n := by nlinarith
  have := pow_le_pow_left₀ h0 h4 2
  nlinarith

lemma tendsto_sigma (hm : GoodMove move) :
    Tendsto (fun n => Real.sqrt (variance move n)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨⌈16 * b ^ 2⌉₊ + 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have h1 := var_lower hm n hn2
  have h2 : (16 * b ^ 2 : ℝ) ≤ ⌈16 * b ^ 2⌉₊ := Nat.le_ceil _
  have h3 : ((⌈16 * b ^ 2⌉₊ + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at h3
  have h4 : b ^ 2 ≤ variance move n := by linarith
  calc b ≤ |b| := le_abs_self b
    _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
    _ ≤ _ := Real.sqrt_le_sqrt h4

end Part9


section Part9c

variable {move : List Bool → List Bool → Prop}

/-- The growth over the window `[μ + a σ, μ + b σ]`. -/
noncomputable def winSum (move : List Bool → List Bool → Prop) (n : ℕ) (a b : ℝ) : ℝ :=
  ∑ k ∈ (range (n + 1)).filter (fun k : ℕ =>
      mean move n + a * Real.sqrt (variance move n) ≤ k ∧
        (k : ℝ) ≤ mean move n + b * Real.sqrt (variance move n)), (growth move n k : ℝ)

lemma setup (hm : GoodMove move) (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ n / 2 ∧ 1 ≤ n - n / 2 ∧ n / 2 ≤ n - n / 2 ∧
    mean move n = ((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ) /
      (((n / 2 : ℕ) : ℝ) + ((n - n / 2 : ℕ) : ℝ)) ∧
    Real.sqrt (variance move n) ^ 2 = ((n / 2 : ℕ) : ℝ) ^ 2 * ((n - n / 2 : ℕ) : ℝ) ^ 2 /
      ((((n / 2 : ℕ) : ℝ) + ((n - n / 2 : ℕ) : ℝ)) ^ 2 *
        (((n / 2 : ℕ) : ℝ) + ((n - n / 2 : ℕ) : ℝ) - 1)) ∧
    0 < Real.sqrt (variance move n) := by
  have hv := var_lower hm n hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hv0 : 0 < variance move n := by linarith
  refine ⟨by omega, by omega, by omega, mean_AB hm n (by omega), ?_, Real.sqrt_pos.mpr hv0⟩
  rw [Real.sq_sqrt hv0.le]
  exact var_AB hm n hn

lemma growth_k0_pos (hm : GoodMove move) (n : ℕ) (hn : 2 ≤ n) :
    0 < (growth move n ⌊mean move n⌋₊ : ℝ) := by
  obtain ⟨hA, hB, hAB, hμ, hs2, hs⟩ := setup hm n hn
  obtain ⟨h1, h2⟩ := s2_le _ _ hA hB _ _ hμ hs2
  rw [growth_real hm n (n / 2) (n - n / 2) rfl rfl]
  have hle : mean move n ≤ ((n / 2 : ℕ) : ℝ) := by nlinarith [sq_nonneg (Real.sqrt (variance move n))]
  have hk : ⌊mean move n⌋₊ ≤ n / 2 := Nat.floor_le_of_le hle
  exact wt_pos' _ _ _ hk (hk.trans hAB)

/-- The local limit, in exponential form, for one lattice point of the window. -/
lemma term_bounds (hm : GoodMove move) (n : ℕ) (hn : 2 ≤ n) (L : ℝ) (hL : 1 ≤ L)
    (hsL : 2 * L + 2 ≤ Real.sqrt (variance move n)) (k : ℕ)
    (hk : |(k : ℝ) - mean move n| ≤ L * Real.sqrt (variance move n)) :
    Real.exp (-(16 * (L + 1) ^ 3 / Real.sqrt (variance move n))) *
        (Real.sqrt (2 * Real.pi) * (phi (((k : ℝ) - mean move n) / Real.sqrt (variance move n)) /
          Real.sqrt (variance move n))) ≤
      (growth move n k : ℝ) / (Real.sqrt (variance move n) * growth move n ⌊mean move n⌋₊) ∧
    (growth move n k : ℝ) / (Real.sqrt (variance move n) * growth move n ⌊mean move n⌋₊) ≤
      Real.exp (16 * (L + 1) ^ 3 / Real.sqrt (variance move n)) *
        (Real.sqrt (2 * Real.pi) * (phi (((k : ℝ) - mean move n) / Real.sqrt (variance move n)) /
          Real.sqrt (variance move n))) := by
  obtain ⟨hA, hB, hAB, hμ, hs2, hs⟩ := setup hm n hn
  set σ := Real.sqrt (variance move n) with hσ
  set μ := mean move n with hμdef
  obtain ⟨hpos, hlog⟩ := local_core _ _ hA hB μ σ L hμ hs2 hs hL hsL k hk
  have hk0 : |((⌊μ⌋₊ : ℕ) : ℝ) - μ| ≤ L * σ := by
    have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
    have a1 : ((⌊μ⌋₊ : ℕ) : ℝ) ≤ μ := Nat.floor_le hμ0
    have a2 : μ < ((⌊μ⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one μ
    have : 1 ≤ L * σ := by nlinarith
    rw [abs_le]; constructor <;> linarith
  have hpos0 := (local_core _ _ hA hB μ σ L hμ hs2 hs hL hsL _ hk0).1
  rw [growth_real hm n (n / 2) (n - n / 2) rfl rfl, growth_real hm n (n / 2) (n - n / 2) rfl rfl]
  set C := 16 * (L + 1) ^ 3 with hC
  set X := Real.log (wt (n / 2) (n - n / 2) k) - Real.log (wt (n / 2) (n - n / 2) ⌊μ⌋₊) with hX
  set Y := -(((k : ℝ) - μ) ^ 2 / (2 * σ ^ 2)) with hY
  have hXY := abs_le.mp (show |X - Y| ≤ C / σ by
    have : X - Y = X + ((k : ℝ) - μ) ^ 2 / (2 * σ ^ 2) := by rw [hY]; ring
    rw [this]; exact hlog)
  have hq : wt (n / 2) (n - n / 2) k / (σ * wt (n / 2) (n - n / 2) ⌊μ⌋₊) = Real.exp X / σ := by
    rw [hX, Real.exp_sub, Real.exp_log hpos, Real.exp_log hpos0]
    field_simp
  have hphi : Real.sqrt (2 * Real.pi) * (phi (((k : ℝ) - μ) / σ) / σ) = Real.exp Y / σ := by
    unfold phi
    have h2 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have : -((((k : ℝ) - μ) / σ) ^ 2) / 2 = Y := by rw [hY]; field_simp
    rw [this]
    field_simp
  rw [hq, hphi]
  constructor
  · rw [← mul_div_assoc, ← Real.exp_add]
    apply div_le_div_of_nonneg_right _ hs.le
    apply Real.exp_le_exp.mpr; linarith
  · rw [← mul_div_assoc, ← Real.exp_add]
    apply div_le_div_of_nonneg_right _ hs.le
    apply Real.exp_le_exp.mpr; linarith

/-- The normalized window mass tends to `√(2π) ∫_a^b φ`. -/
lemma window_tendsto (hm : GoodMove move) (a b : ℝ) (hab : a ≤ b) :
    Tendsto (fun n : ℕ => winSum move n a b /
        (Real.sqrt (variance move n) * growth move n ⌊mean move n⌋₊))
      atTop (𝓝 (Real.sqrt (2 * Real.pi) * ∫ t in a..b, phi t)) := by
  set μ : ℕ → ℝ := fun n => mean move n with hμ
  set σ : ℕ → ℝ := fun n => Real.sqrt (variance move n) with hσdef
  have hσ : Tendsto σ atTop atTop := tendsto_sigma hm
  set L : ℝ := |a| + |b| + 1 with hL
  have hL1 : 1 ≤ L := by have := abs_nonneg a; have := abs_nonneg b; linarith
  have haL : -L ≤ a := by have := neg_abs_le a; have := abs_nonneg b; linarith
  have hbL : b ≤ L := by have := le_abs_self b; have := abs_nonneg a; linarith
  set C : ℝ := 16 * (L + 1) ^ 3 with hC
  set R : ℕ → ℝ := fun n => ∑ k ∈ (range (n + 1)).filter (fun k : ℕ =>
      mean move n + a * Real.sqrt (variance move n) ≤ k ∧
        (k : ℝ) ≤ mean move n + b * Real.sqrt (variance move n)),
      phi (((k : ℝ) - mean move n) / Real.sqrt (variance move n)) / Real.sqrt (variance move n)
    with hR
  have hRlim : Tendsto R atTop (𝓝 (∫ t in a..b, phi t)) := by
    refine (riemann_phi μ σ hσ a b hab).congr' ?_
    filter_upwards [eventually_ge_atTop 2, hσ.eventually_ge_atTop L] with n hn hsn
    obtain ⟨hA, hB, hAB, hμn, hs2, hs⟩ := setup hm n hn
    obtain ⟨h1, h2⟩ := s2_le _ _ hA hB _ _ hμn hs2
    have hAn : ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
    simp only [hμ, hσdef] at hsn ⊢
    have hl : 0 ≤ mean move n + a * Real.sqrt (variance move n) := by
      have : -L * Real.sqrt (variance move n) ≤ a * Real.sqrt (variance move n) :=
        mul_le_mul_of_nonneg_right haL hs.le
      have : L * Real.sqrt (variance move n) ≤ Real.sqrt (variance move n) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hsn hs.le
      linarith
    have hr : mean move n + b * Real.sqrt (variance move n) ≤ n := by
      have : b * Real.sqrt (variance move n) ≤ L * Real.sqrt (variance move n) :=
        mul_le_mul_of_nonneg_right hbL hs.le
      have : L * Real.sqrt (variance move n) ≤ Real.sqrt (variance move n) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hsn hs.le
      linarith
    have e := sum_Icc_int_eq (fun t : ℝ => phi ((t - mean move n) / Real.sqrt (variance move n)) /
      Real.sqrt (variance move n)) _ _ n hl hr
    rw [hR]; exact e
  have hCl : Tendsto (fun n => C / σ n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hσ
  have he1 : Tendsto (fun n => Real.exp (C / σ n)) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto 0).comp hCl
    rw [Real.exp_zero] at this; exact this
  have he2 : Tendsto (fun n => Real.exp (-(C / σ n))) atTop (𝓝 1) := by
    have h := hCl.neg
    rw [neg_zero] at h
    have := (Real.continuous_exp.tendsto 0).comp h
    rw [Real.exp_zero] at this; exact this
  have hlo : Tendsto (fun n => Real.exp (-(C / σ n)) * (Real.sqrt (2 * Real.pi) * R n)) atTop
      (𝓝 (Real.sqrt (2 * Real.pi) * ∫ t in a..b, phi t)) := by
    have := he2.mul ((tendsto_const_nhds (x := Real.sqrt (2 * Real.pi))).mul hRlim)
    rw [one_mul] at this; exact this
  have hhi : Tendsto (fun n => Real.exp (C / σ n) * (Real.sqrt (2 * Real.pi) * R n)) atTop
      (𝓝 (Real.sqrt (2 * Real.pi) * ∫ t in a..b, phi t)) := by
    have := he1.mul ((tendsto_const_nhds (x := Real.sqrt (2 * Real.pi))).mul hRlim)
    rw [one_mul] at this; exact this
  have hev : ∀ᶠ n in atTop, Real.exp (-(C / σ n)) * (Real.sqrt (2 * Real.pi) * R n) ≤
        winSum move n a b / (Real.sqrt (variance move n) * growth move n ⌊mean move n⌋₊) ∧
      winSum move n a b / (Real.sqrt (variance move n) * growth move n ⌊mean move n⌋₊) ≤
        Real.exp (C / σ n) * (Real.sqrt (2 * Real.pi) * R n) := by
    filter_upwards [eventually_ge_atTop 2, hσ.eventually_ge_atTop (2 * L + 2)] with n hn hsn
    simp only [hσdef, hR, winSum] at hsn ⊢
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hwin : ∀ k ∈ (range (n + 1)).filter (fun k : ℕ =>
        mean move n + a * Real.sqrt (variance move n) ≤ k ∧
          (k : ℝ) ≤ mean move n + b * Real.sqrt (variance move n)),
        |(k : ℝ) - mean move n| ≤ L * Real.sqrt (variance move n) := by
      intro k hk
      simp only [Finset.mem_filter] at hk
      obtain ⟨-, hk1, hk2⟩ := hk
      have hs0 : 0 ≤ Real.sqrt (variance move n) := Real.sqrt_nonneg _
      have := mul_le_mul_of_nonneg_right haL hs0
      have := mul_le_mul_of_nonneg_right hbL hs0
      rw [abs_le]; constructor <;> linarith
    constructor
    · apply Finset.sum_le_sum
      intro k hk
      have := (term_bounds hm n hn L hL1 hsn k (hwin k hk)).1
      rw [hC]; exact this
    · apply Finset.sum_le_sum
      intro k hk
      have := (term_bounds hm n hn L hL1 hsn k (hwin k hk)).2
      rw [hC]; exact this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi (hev.mono fun n h => h.1)
    (hev.mono fun n h => h.2)

end Part9c


lemma sandwich_alg (W1 W2 Tl T Num L : ℝ) (hW1 : 0 ≤ W1) (h1 : W1 ≤ Num) (h2 : Num ≤ W1 + Tl)
    (h3 : W2 ≤ T) (h4 : T ≤ W2 + Tl) (h5 : Tl ≤ T / L ^ 2) (hT : 0 < T) (hL : 1 < L) :
    (1 - 1 / L ^ 2) * (W1 / W2) ≤ Num / T ∧ Num / T ≤ W1 / W2 + 1 / L ^ 2 := by
  have hL2 : 1 < L ^ 2 := by nlinarith
  have hL0 : 0 < L ^ 2 := by linarith
  have hq : 1 / L ^ 2 < 1 := by rw [div_lt_one hL0]; exact hL2
  have e5 : T / L ^ 2 = (1 / L ^ 2) * T := by ring
  have hW2 : (1 - 1 / L ^ 2) * T ≤ W2 := by nlinarith
  have hW2pos : 0 < W2 := by
    have : 0 < (1 - 1 / L ^ 2) * T := mul_pos (by linarith) hT
    linarith
  constructor
  · calc (1 - 1 / L ^ 2) * (W1 / W2) = W1 * ((1 - 1 / L ^ 2) * T) / W2 / T := by
          field_simp
      _ ≤ W1 * W2 / W2 / T := by
          apply div_le_div_of_nonneg_right _ hT.le
          apply div_le_div_of_nonneg_right _ hW2pos.le
          exact mul_le_mul_of_nonneg_left hW2 hW1
      _ = W1 / T := by field_simp
      _ ≤ Num / T := div_le_div_of_nonneg_right h1 hT.le
  · have a1 : W1 / T ≤ W1 / W2 := div_le_div_of_nonneg_left hW1 hW2pos h3
    have a2 : Tl / T ≤ 1 / L ^ 2 := by
      rw [div_le_iff₀ hT]; linarith
    calc Num / T ≤ (W1 + Tl) / T := div_le_div_of_nonneg_right h2 hT.le
      _ = W1 / T + Tl / T := by ring
      _ ≤ _ := by linarith

section Part9d

variable {move : List Bool → List Bool → Prop}

lemma sandwich (hm : GoodMove move) (n : ℕ) (hn : 2 ≤ n) (x L : ℝ) (hL : 1 < L)
    (hxL : |x| ≤ L) :
    (1 - 1 / L ^ 2) * (winSum move n (-L) x / winSum move n (-L) L) ≤
      (∑ k ∈ (Finset.range (n + 1)).filter
          (fun k : ℕ => ((k : ℝ) - mean move n) ≤ x * Real.sqrt (variance move n)),
        (growth move n k : ℝ)) / total move n ∧
    (∑ k ∈ (Finset.range (n + 1)).filter
          (fun k : ℕ => ((k : ℝ) - mean move n) ≤ x * Real.sqrt (variance move n)),
        (growth move n k : ℝ)) / total move n ≤
      winSum move n (-L) x / winSum move n (-L) L + 1 / L ^ 2 := by
  obtain ⟨-, -, -, -, -, hs⟩ := setup hm n hn
  set σ := Real.sqrt (variance move n) with hσ
  set μ := mean move n with hμ
  have hT0 : 0 < total move n := by
    rw [total_eq hm n (n / 2) (n - n / 2) rfl rfl]; exact S0_pos _ _ _
  have hvar0 : 0 ≤ variance move n := by
    have := var_lower hm n hn
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hσ2 : σ ^ 2 = variance move n := Real.sq_sqrt hvar0
  have hsum2 : ∑ k ∈ range (n + 1), ((k : ℝ) - μ) ^ 2 * (growth move n k : ℝ) =
      variance move n * total move n := by
    have : variance move n = (∑ k ∈ range (n + 1), ((k : ℝ) - μ) ^ 2 * (growth move n k : ℝ)) /
        total move n := rfl
    rw [this, div_mul_cancel₀ _ hT0.ne']
  have hLσ : 0 < L * σ := mul_pos (by linarith) hs
  set Tl := ∑ k ∈ range (n + 1), (if L * σ < |(k : ℝ) - μ| then (growth move n k : ℝ) else 0)
    with hTl
  have hcheb : Tl ≤ total move n / L ^ 2 := by
    calc Tl ≤ ∑ k ∈ range (n + 1), ((k : ℝ) - μ) ^ 2 * (growth move n k : ℝ) / (L * σ) ^ 2 := by
          apply Finset.sum_le_sum
          intro k _
          have hg : (0 : ℝ) ≤ growth move n k := Nat.cast_nonneg _
          split_ifs with h
          · rw [le_div_iff₀ (by positivity)]
            have h' : (L * σ) ^ 2 < |(k : ℝ) - μ| ^ 2 := pow_lt_pow_left₀ h hLσ.le two_ne_zero
            rw [sq_abs] at h'
            nlinarith
          · positivity
      _ = total move n / L ^ 2 := by
          rw [← Finset.sum_div, hsum2, ← hσ2]
          field_simp
  have hg : ∀ k : ℕ, (0 : ℝ) ≤ growth move n k := fun k => Nat.cast_nonneg _
  have hW1 : winSum move n (-L) x = ∑ k ∈ range (n + 1),
      (if μ + -L * σ ≤ k ∧ (k : ℝ) ≤ μ + x * σ then (growth move n k : ℝ) else 0) := by
    unfold winSum; rw [Finset.sum_filter]
  have hW2 : winSum move n (-L) L = ∑ k ∈ range (n + 1),
      (if μ + -L * σ ≤ k ∧ (k : ℝ) ≤ μ + L * σ then (growth move n k : ℝ) else 0) := by
    unfold winSum; rw [Finset.sum_filter]
  have hNum : (∑ k ∈ (Finset.range (n + 1)).filter
      (fun k : ℕ => ((k : ℝ) - mean move n) ≤ x * Real.sqrt (variance move n)),
        (growth move n k : ℝ)) = ∑ k ∈ range (n + 1),
      (if (k : ℝ) - μ ≤ x * σ then (growth move n k : ℝ) else 0) := by
    rw [Finset.sum_filter]
  have hT : total move n = ∑ k ∈ range (n + 1), (growth move n k : ℝ) := rfl
  have hxl := abs_le.mp hxL
  have hxσ : -L * σ ≤ x * σ := mul_le_mul_of_nonneg_right (by linarith) hs.le
  rw [hNum]
  apply sandwich_alg _ _ Tl _ _ L _ _ _ _ _ hcheb hT0 hL
  · rw [hW1]; exact Finset.sum_nonneg (fun k _ => by split_ifs <;> simp [hg k])
  · rw [hW1]
    apply Finset.sum_le_sum
    intro k _
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (by linarith [h1.2]) h2
    · exact hg k
    · exact le_rfl
  · rw [hW1, hTl, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    by_cases h : (k : ℝ) - μ ≤ x * σ
    · rw [if_pos h]
      by_cases h1 : μ + -L * σ ≤ k ∧ (k : ℝ) ≤ μ + x * σ
      · rw [if_pos h1]; split_ifs <;> linarith [hg k]
      · rw [if_neg h1]
        have h3 : L * σ < |(k : ℝ) - μ| := by
          have : (k : ℝ) < μ + -L * σ := by
            by_contra hc; push Not at hc; exact h1 ⟨hc, by linarith⟩
          have := neg_abs_le ((k : ℝ) - μ)
          linarith
        rw [if_pos h3]; linarith
    · rw [if_neg h]; split_ifs <;> linarith [hg k]
  · rw [hW2, hT]
    apply Finset.sum_le_sum
    intro k _
    split_ifs <;> linarith [hg k]
  · rw [hW2, hT, hTl, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    by_cases h1 : μ + -L * σ ≤ k ∧ (k : ℝ) ≤ μ + L * σ
    · rw [if_pos h1]; split_ifs <;> linarith [hg k]
    · rw [if_neg h1]
      have h3 : L * σ < |(k : ℝ) - μ| := by
        by_cases hc : μ + -L * σ ≤ (k : ℝ)
        · have : μ + L * σ < k := by
            by_contra hc'; push Not at hc'; exact h1 ⟨hc, hc'⟩
          have := le_abs_self ((k : ℝ) - μ)
          linarith
        · push Not at hc
          have := neg_abs_le ((k : ℝ) - μ)
          linarith
      rw [if_pos h3]; linarith

lemma phi_pos (t : ℝ) : 0 < phi t := by
  unfold phi; positivity

/-- Part 9 for a good move set: the CDF of the normalized distance tends to the Gaussian CDF. -/
theorem cdf_tendsto (hm : GoodMove move) (x : ℝ) :
    Tendsto (fun n : ℕ =>
      (∑ k ∈ (Finset.range (n + 1)).filter
          (fun k : ℕ => ((k : ℝ) - mean move n) ≤ x * Real.sqrt (variance move n)),
        (growth move n k : ℝ)) / total move n)
      atTop (𝓝 (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x)) := by
  have hI1 := tendsto_integral_phi_from_neg x
  have hI2 : Tendsto (fun L : ℝ => ∫ t in -L..L, phi t) atTop (𝓝 1) := by
    have h1 := tendsto_cdf_gaussian_atTop
    have h2 := tendsto_cdf_gaussian_atBot.comp tendsto_neg_atTop_atBot
    have := h1.sub h2
    rw [sub_zero] at this
    refine this.congr (fun L => ?_)
    exact cdf_gaussian_sub' (-L) L
  have hinv : Tendsto (fun L : ℝ => 1 / L ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have hlo : Tendsto (fun L : ℝ => (1 - 1 / L ^ 2) *
      ((∫ t in -L..x, phi t) / (∫ t in -L..L, phi t))) atTop
      (𝓝 (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x)) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul (hI1.div hI2 one_ne_zero)
    rw [sub_zero, one_mul, div_one] at this; exact this
  have hhi : Tendsto (fun L : ℝ => (∫ t in -L..x, phi t) / (∫ t in -L..L, phi t) + 1 / L ^ 2)
      atTop (𝓝 (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x)) := by
    have := (hI1.div hI2 one_ne_zero).add hinv
    rw [div_one, add_zero] at this; exact this
  have hpos : ∀ L : ℝ, 0 < L → 0 < ∫ t in -L..L, phi t := fun L hL =>
    intervalIntegral.intervalIntegral_pos_of_pos_on (continuous_phi.intervalIntegrable _ _)
      (fun t _ => phi_pos t) (by linarith)
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  -- the ratio of two windows
  have hratio : ∀ L : ℝ, 1 < L → |x| ≤ L →
      Tendsto (fun n : ℕ => (winSum move n (-L) x / (Real.sqrt (variance move n) *
          growth move n ⌊mean move n⌋₊)) / (winSum move n (-L) L /
          (Real.sqrt (variance move n) * growth move n ⌊mean move n⌋₊))) atTop
        (𝓝 ((∫ t in -L..x, phi t) / (∫ t in -L..L, phi t))) := by
    intro L hL hxL
    have hV1 := window_tendsto hm (-L) x (by linarith [neg_abs_le x])
    have hV2 := window_tendsto hm (-L) L (by linarith)
    have hc : Real.sqrt (2 * Real.pi) * ∫ t in -L..L, phi t ≠ 0 :=
      mul_ne_zero hsq (hpos L (by linarith)).ne'
    have := hV1.div hV2 hc
    rw [mul_div_mul_left _ _ hsq] at this
    exact this
  have hcancel : ∀ L : ℝ, ∀ᶠ n : ℕ in atTop,
      (winSum move n (-L) x / (Real.sqrt (variance move n) * growth move n ⌊mean move n⌋₊)) /
        (winSum move n (-L) L / (Real.sqrt (variance move n) * growth move n ⌊mean move n⌋₊)) =
      winSum move n (-L) x / winSum move n (-L) L := by
    intro L
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨-, -, -, -, -, hs⟩ := setup hm n hn
    exact div_div_div_cancel_right₀ (mul_pos hs (growth_k0_pos hm n hn)).ne' _ _
  rw [tendsto_order]
  constructor
  · intro a' ha'
    obtain ⟨L, hL1, hL2⟩ :=
      ((hlo.eventually (lt_mem_nhds ha')).and (eventually_ge_atTop (|x| + 2))).exists
    have hL : 1 < L := by linarith [abs_nonneg x]
    have hxL : |x| ≤ L := by linarith
    have hlim := (tendsto_const_nhds (x := 1 - 1 / L ^ 2)).mul (hratio L hL hxL)
    filter_upwards [hlim.eventually (lt_mem_nhds hL1), hcancel L, eventually_ge_atTop 2]
      with n hn1 hn2 hn3
    rw [hn2] at hn1
    exact lt_of_lt_of_le hn1 (sandwich hm n hn3 x L hL hxL).1
  · intro b' hb'
    obtain ⟨L, hL1, hL2⟩ :=
      ((hhi.eventually (gt_mem_nhds hb')).and (eventually_ge_atTop (|x| + 2))).exists
    have hL : 1 < L := by linarith [abs_nonneg x]
    have hxL : |x| ≤ L := by linarith
    have hlim := (hratio L hL hxL).add (tendsto_const_nhds (x := 1 / L ^ 2))
    filter_upwards [hlim.eventually (gt_mem_nhds hL1), hcancel L, eventually_ge_atTop 2]
      with n hn1 hn2 hn3
    rw [hn2] at hn1
    exact lt_of_le_of_lt (sandwich hm n hn3 x L hL hxL).2 hn1

end Part9d

/-- Part 9: the distance distribution tends to a Gaussian law. For both generator sets, the CDF of
`(distance - mean) / sqrt(variance)` under the uniform law on states converges at every point to
the CDF of the standard Gaussian. -/
theorem part9_gaussian (move : List Bool → List Bool → Prop)
    (hmove : move = RevMove ∨ move = TransMove) (x : ℝ) :
    Tendsto (fun n : ℕ =>
      (∑ k ∈ (Finset.range (n + 1)).filter
          (fun k : ℕ => ((k : ℝ) - mean move n) ≤ x * Real.sqrt (variance move n)),
        (growth move n k : ℝ)) / total move n)
      atTop (𝓝 (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x)) :=
  cdf_tendsto (goodMove_of move hmove) x

lemma law_nonneg (move : List Bool → List Bool → Prop) (n k : ℕ) :
    0 ≤ (growth move n k : ℝ) / total move n :=
  div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

lemma law_sum (move : List Bool → List Bool → Prop) (hmove : move = RevMove ∨ move = TransMove)
    (n : ℕ) : ∑ k ∈ range (n + 1), (growth move n k : ℝ) / total move n = 1 := by
  have hm := goodMove_of move hmove
  have hT0 : 0 < total move n := by
    rw [total_eq hm n (n / 2) (n - n / 2) rfl rfl]; exact S0_pos _ _ _
  rw [← Finset.sum_div]
  exact div_self hT0.ne'

/-- Part 9, in the language of convergence in distribution: let `X_n` be the distance of a
uniformly random state, an integer-valued random variable with law `growth / total` on
`{0, …, n}`; then `(X_n - mean) / sqrt(variance)` converges in distribution to `N(0,1)`. -/
theorem part9_tendstoInDistribution (move : List Bool → List Bool → Prop)
    (hmove : move = RevMove ∨ move = TransMove) :
    haveI := fun n => isProbabilityMeasure_finiteLaw (law_nonneg move n) (law_sum move hmove n)
    MeasureTheory.TendstoInDistribution
      (fun n (k : ℕ) => ((k : ℝ) - mean move n) / Real.sqrt (variance move n)) atTop
      (id : ℝ → ℝ) (fun n => finiteLaw (range (n + 1)) (fun k => (growth move n k : ℝ) / total move n))
      (ProbabilityTheory.gaussianReal 0 1) := by
  refine tendstoInDistribution_finiteLaw (fun n => range (n + 1))
    (fun n k => (growth move n k : ℝ) / total move n) (fun n k => law_nonneg move n k)
    (law_sum move hmove) (fun n k => ((k : ℝ) - mean move n) / Real.sqrt (variance move n))
    (fun x => ?_)
  refine (part9_gaussian move hmove x).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨-, -, -, -, -, hs⟩ := setup (goodMove_of move hmove) n hn
  rw [Finset.sum_div]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro k _
  rw [div_le_iff₀ hs]

end CayleyPyConj13
