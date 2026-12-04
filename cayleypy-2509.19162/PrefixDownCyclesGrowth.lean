import Mathlib

/-!
Growth cells of the rows Pref.cyc and Down.cyc in Table 4 of arXiv 2509.19162v2
(Chervov et al., the CayleyPy growth paper), table tab:long1, Summary of properties of Cayley
graphs.

Source: mainv2.tex of the arXiv e-print, quoted verbatim (indented).

Column headers (lines 1180-1181):
    \textbf{Gene-} & \textbf{Gro-} & \textbf{Dia-} & \multicolumn{7}{|c|}{\textbf{Growth}} & \textbf{Anti-}  & \textbf{Algo-} & \textbf{Met-} & \textbf{Spec-} & \textbf{Mixing}  \\
    \textbf{rators} & \textbf{up} & \textbf{meter} & \textbf{PDF} & \textbf{F-la} &  \textbf{Mean}  & \textbf{Mode} & \textbf{Var} & \textbf{Skew} & \textbf{Kurt} &  \textbf{podes} & \textbf{rithm} &  \textbf{ric} & \textbf{trum}  & \textbf{Time} \\

Row Pref.cyc (lines 1345-1350):
    Pref.cyc  &   $S_n$ & \hfil $n-1$    \iffalse Diam  \mbox{ $ ${\ding{117}}} \fi
    &    \hfil ? \iffalse PDF \fi  &   \hfil ?   \iffalse Formula \hfil ? \fi
    &  $n-1.7$\ding{117} \iffalse Mean \fi & $n-1$\ding{117}  \iffalse Mode \fi & \iffalse Var \fi
    &  $\to -1.25$\ding{117}  \iffalse Skew \fi &   $\to 1.55$\ding{117} \iffalse Kurt \fi
    &  \hfil ? \iffalse Antipodes \fi &\hfil ? \iffalse Algorithm \fi
    &  \hfil ? \iffalse Metric \fi  &\hfil ?  \iffalse Spec \fi  &  \hfil ? \iffalse Mix \fi    \\ \hline

Row Down.cyc (lines 1361-1365):
    Down.cyc   & $S_n$ &    \mbox{ $n-1${\ding{117}}}    &  \hfil ?  \iffalse PDF \fi  & Stir ling    \iffalse Formula \fi
    &  \mbox{$\approx 0.86n$\ding{117}}   \iffalse Mean \fi &   \mbox{$\approx$Mean\ding{117}}   \iffalse Mode \fi
    &  \hfil ? \iffalse Var \fi  &   \hfil ?  \iffalse Skew \fi & \hfil ? \iffalse Kurt \fi
    &  $+$\ding{117}  \iffalse Antipodes \fi &  \hfil ? \iffalse Algorithm \fi   &   \hfil ? \iffalse Metric \fi
    &  \hfil ? \iffalse Spec \fi  &  \hfil ?  \iffalse Mix \fi    \\ \hline%

Legend (line 1107):
    \item \ding{117} -- conjecture obtained by CayleyPy project, \textcolor{blue}{\ding{117}} -- proved by CayleyPy

Generator names (lines 1149-1150; the double quotes of the source are written here as single
quotes):
    \item '\href{https://cayleypy.github.io/cayleypy-docs/generated/cayleypy.PermutationGroups.html}{Pref.cyc}' - prefix cycles i.e. $(1, 2, ..., i), 1<i\le n$
    \item '\href{https://cayleypy.github.io/cayleypy-docs/generated/cayleypy.PermutationGroups.html}{Down.cyc}' - downcycles: $(i, i+1, ..., j), i < j$

Reading of the table. In the printed table a cell is marked with the black diamond (an
\iffalse block is not printed, so the Diam cell of Pref.cyc carries no glyph). The text before
the table (lines 1100-1102) says that the fits are made for small n and approximate the leading
terms; in its words they can be considered as conjectures for large values. The paper uses the
excess kurtosis: its Conjecture 13 (line 2715) states that the kurtosis tends to zero for a
Gaussian limit. The printed cells read: Pref.cyc, Skew tends to -1.25 and Kurt tends to 1.55;
Down.cyc, Mean is about 0.86 n.

Definitions in the CayleyPy library (cayleypy/graphs_lib.py, functions prefix_cycles and
down_cycles): the prefix cycles (0 1 ... j-1) for j = 2..n, and the down cycles
(i, i+1, ..., j) for 0 ≤ i < j < n, each built by permutation_from_cycles (perm[c_i] = c_(i+1),
cyclically); a generator acts by new[k] = old[perm[k]] (torch.gather in apply_generator_batched);
the growth is the list of BFS layer sizes from the central state [0, 1, ..., n-1].

Setting here. A state is a permutation `w` of `Fin n`, read as the array `k ↦ w k`. The
generator `cyc n a b` is the cycle `(a, a+1, ..., b)` in the CayleyPy convention
(`cyc_apply_cycle`, `cyc_apply_outside`); applying it to `w` gives `w * cyc n a b`, since
`(w * g) k = w (g k)`. `prefGens n` and `downGens n` are the two generator sets. `ReachIn S k w`
says that `w` is reached from the identity by a word of `k` generators, `dist S w` is the least
such `k`, and `growth S d` is the number of states at distance `d`. Mean, central moments,
variance, skewness and excess kurtosis are those of the growth distribution (`mean`,
`centralMoment`, `variance`, `skewness`, `kurtosis`), as real numbers.

Results (all proved).
Pref.cyc.
* `pref_dist`: the exact metric, `dist w = n - prefLen w`, where `prefLen w` is the largest `l`
  such that the values `n-l, ..., n-1` appear in increasing order of position.
* `pref_growth_zero`, `pref_growth`, `pref_growth_of_ge`: the layer sizes, `1` at `d = 0`,
  `n!/(n-d)! - n!/(n-d+1)!` for `1 ≤ d < n`, and `0` for `d ≥ n`.
* `pref_kurtosis_ge`: the excess kurtosis is at least `1.669` for every `n ≥ 7`; hence
  `pref_kurtosis_not_tendsto`: it does not tend to `1.55`. (Not proved here, numerical only: the
  limit is `1.70539...`; the value at `n = 6` is `1.5436...`, `pref_kurtosis_six`.)
* `pref_skewness_le`: the skewness is at most `-1.268` for every `n ≥ 7`; hence
  `pref_skewness_not_tendsto`: it does not tend to `-1.25`. This one is a difference in the
  second decimal (numerically the limit is `-1.27195...` and the value at `n = 6` is
  `-1.2534...`).
* Other cells of the row: `pref_mode` (the Mode cell `n-1` is true for `n ≥ 3`), `pref_mean`
  (the exact mean `n - ∑_{l=1}^{n} 1/l!`, printed as `n-1.7`), `pref_diameter` (diameter `n-1`).
Down.cyc.
* `down_dist`: the exact metric, `dist w = n - records w` (left-to-right maxima).
* `down_growth`: the layer `d ≤ n` has `c(n, n-d)` vertices (unsigned Stirling numbers of the
  first kind, `Nat.stirlingFirst`), the Stir ling entry of the row.
* `down_mean`: the mean is exactly `n - H_n`; `down_mean_div_tendsto`: `Mean / n → 1`; hence
  `down_mean_not_tendsto`: `Mean / n` does not tend to `0.86`. Also `down_mean_succ_sub`: the
  increments of the mean are `1 - 1/(n+1)`.
* `down_diameter`: the diameter cell `n-1` (marked with the diamond) is true.

Method. Both metrics are proved by a potential and a descent (`dist_eq_of_potential`): a
generator moves one entry to a later position and keeps the relative order of the others, so
`prefLen` and `records` drop by at most one per letter (`pref_step_down`, `down_step_down`);
conversely, moving the value `n - prefLen w - 1` to the front, or moving a non-record entry in
front of the first larger entry, is the inverse of one generator and raises the potential
(`pref_step_up`, `down_step_up`). The counting uses the bijection
`Fin (n+1) × Perm (Fin n) → Perm (Fin (n+1))` that inserts a new minimum value `0` at a given
position (`ins`, `ins_bijective`): it adds a record exactly when it inserts in front
(`records_ins`) and keeps `prefLen` except at the identity (`prefLen_ins`). This gives the
general formula `sum_prefLen` for every function of `prefLen`, the Stirling recursion
(`sum_records_ind`) and the sum `n! H_n` of the records (`sum_records`). The moments of
`prefLen` are the finite sums `mom k n = ∑_{l<n} ((l+1)^k - l^k)/(l+1)!`; for `7 ≤ n ≤ 11` the
bounds are exact rational computations, and for `n ≥ 12` the tail after `l = 12` is at most
`2 * 13^4/13!` (`mom_tail`), which leaves interval bounds of width `2 * 10^(-5)` on the moments
(`mom_bounds`, `interval_bounds`).

The facts used are classical: the Pref.cyc metric is the top-to-random shuffle statistic, and
the record counts of permutations follow the Stirling numbers of the first kind. The new point
is the comparison with the printed cells.
-/

namespace PrefixDownCyclesGrowth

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

/-- The generators Pref.cyc of CayleyPy (`prefix_cycles`): the prefix cycles
`(0, 1, ..., j-1)` for `2 ≤ j ≤ n`, that is `cyc n 0 b` for `1 ≤ b < n`. -/
def prefGens (n : ℕ) : Set (Perm (Fin n)) :=
  {g | ∃ b, 1 ≤ b ∧ b < n ∧ g = cyc n 0 b}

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
`d ≤ n`; for both generator sets every distance is at most `n - 1` (proved below), so no
layer is left out. -/
noncomputable def total {n : ℕ} (S : Set (Perm (Fin n))) : ℝ :=
  ∑ d ∈ range (n + 1), (growth S d : ℝ)

/-- The mean of the growth distribution. -/
noncomputable def mean {n : ℕ} (S : Set (Perm (Fin n))) : ℝ :=
  (∑ d ∈ range (n + 1), (d : ℝ) * growth S d) / total S

/-- The `r`-th central moment of the growth distribution. -/
noncomputable def centralMoment {n : ℕ} (S : Set (Perm (Fin n))) (r : ℕ) : ℝ :=
  (∑ d ∈ range (n + 1), ((d : ℝ) - mean S) ^ r * growth S d) / total S

/-- The variance of the growth distribution. -/
noncomputable def variance {n : ℕ} (S : Set (Perm (Fin n))) : ℝ :=
  centralMoment S 2

/-- The skewness `μ3 / σ^3` of the growth distribution. -/
noncomputable def skewness {n : ℕ} (S : Set (Perm (Fin n))) : ℝ :=
  centralMoment S 3 / Real.sqrt (variance S) ^ 3

/-- The excess kurtosis `μ4 / σ^4 - 3` of the growth distribution (`0` for a Gaussian law,
the convention of the paper). -/
noncomputable def kurtosis {n : ℕ} (S : Set (Perm (Fin n))) : ℝ :=
  centralMoment S 4 / variance S ^ 2 - 3

/-! The statistics behind the two metrics -/

/-- `prefOK l w`: in the array `w` the values `n-l, ..., n-1` appear in increasing order of
position (`w⁻¹ u` is the position of the value `u`). -/
def prefOK {n : ℕ} (l : ℕ) (w : Perm (Fin n)) : Prop :=
  ∀ u v : Fin n, n - l ≤ u.val → u < v → w⁻¹ u < w⁻¹ v

instance {n : ℕ} (l : ℕ) (w : Perm (Fin n)) : Decidable (prefOK l w) := by
  unfold prefOK; infer_instance

/-- The length of the longest run of top values in increasing order: the largest `l ≤ n` such
that the values `n-l, ..., n-1` appear in increasing order of position. -/
def prefLen {n : ℕ} (w : Perm (Fin n)) : ℕ :=
  Nat.findGreatest (fun l => prefOK l w) n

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

/-! The metric of Pref.cyc -/

section Pref

variable {n : ℕ}

lemma prefOK_zero (w : Perm (Fin n)) : prefOK 0 w := by
  intro u v hu _
  have := u.isLt
  omega

lemma prefOK_of_one (l : ℕ) : prefOK l (1 : Perm (Fin n)) := by
  intro u v _ huv
  simpa using huv

lemma prefOK_n_iff (w : Perm (Fin n)) : prefOK n w ↔ w = 1 := by
  constructor
  · intro h
    have h1 : w⁻¹ = 1 := perm_eq_one_of_strictMono _ (fun u v huv => h u v (by omega) huv)
    simpa using congrArg (·⁻¹) h1
  · rintro rfl
    exact prefOK_of_one n

lemma prefLen_le (w : Perm (Fin n)) : prefLen w ≤ n :=
  Nat.findGreatest_le n

lemma prefOK_prefLen (w : Perm (Fin n)) : prefOK (prefLen w) w :=
  Nat.findGreatest_spec (P := fun l => prefOK l w) (Nat.zero_le n) (prefOK_zero w)

lemma le_prefLen {w : Perm (Fin n)} {l : ℕ} (hl : l ≤ n) (h : prefOK l w) : l ≤ prefLen w :=
  Nat.le_findGreatest hl h

lemma not_prefOK_of_gt {w : Perm (Fin n)} {l : ℕ} (h1 : prefLen w < l) (h2 : l ≤ n) :
    ¬ prefOK l w :=
  (Nat.findGreatest_eq_iff.1 rfl).2.2 h1 h2

lemma prefLen_one : prefLen (1 : Perm (Fin n)) = n :=
  le_antisymm (prefLen_le 1) (le_prefLen le_rfl (prefOK_of_one n))

lemma prefLen_eq_n {w : Perm (Fin n)} (h : prefLen w = n) : w = 1 := by
  have := prefOK_prefLen w
  rw [h] at this
  exact (prefOK_n_iff w).1 this

/-- A prefix cycle shortens the increasing run of top values by at most one. -/
lemma prefOK_mul_cyc {l b : ℕ} (hl : l + 1 ≤ n) (hb : b < n) {v : Perm (Fin n)}
    (h : prefOK (l + 1) v) : prefOK l (v * cyc n 0 b) := by
  intro u u' hu huu'
  rw [mul_inv_rev, Perm.mul_apply, Perm.mul_apply]
  let m : Fin n := ⟨n - l - 1, by omega⟩
  have hmu : m < u := by rw [Fin.lt_def]; simp only [m]; omega
  have h1 : v⁻¹ m < v⁻¹ u := h m u (by simp only [m]; omega) hmu
  have h2 : v⁻¹ m < v⁻¹ u' := h m u' (by simp only [m]; omega) (hmu.trans huu')
  have h3 : v⁻¹ u < v⁻¹ u' := h u u' (by omega) huu'
  refine cyc_symm_lt (Nat.zero_le b) hb ?_ ?_ h3
  · intro h0; rw [Fin.lt_def, h0] at h1; omega
  · intro h0; rw [Fin.lt_def, h0] at h2; omega

lemma pref_step_down (v g : Perm (Fin n)) (hg : g ∈ prefGens n) :
    prefLen v ≤ prefLen (v * g) + 1 := by
  obtain ⟨b, _, hbn, rfl⟩ := hg
  rcases Nat.eq_zero_or_pos (prefLen v) with h0 | hpos
  · omega
  · obtain ⟨l, hl⟩ : ∃ l, prefLen v = l + 1 := ⟨prefLen v - 1, by omega⟩
    have hle := prefLen_le v
    have hok := prefOK_prefLen v
    rw [hl] at hok
    have := le_prefLen (by omega) (prefOK_mul_cyc (by omega) hbn hok)
    omega

lemma pref_step_up (w : Perm (Fin n)) (hw : prefLen w < n) :
    ∃ v, ∃ g ∈ prefGens n, w = v * g ∧ prefLen w < prefLen v := by
  set l := prefLen w with hl
  have hok : prefOK l w := prefOK_prefLen w
  have hnot : ¬ prefOK (l + 1) w := not_prefOK_of_gt (by omega) (by omega)
  let m : Fin n := ⟨n - l - 1, by omega⟩
  set q := w⁻¹ m with hq
  have hq0 : q.val ≠ 0 := by
    intro h0
    apply hnot
    intro u u' hu huu'
    by_cases hum : u = m
    · subst hum
      have hne : w⁻¹ u' ≠ q := by
        intro he
        rw [hq] at he
        exact (ne_of_lt huu').symm (w⁻¹.injective he)
      rw [Fin.lt_def, ← hq, h0]
      exact Nat.pos_of_ne_zero (fun h' => hne (Fin.ext (by rw [h', h0])))
    · have : m.val ≠ u.val := fun h' => hum (Fin.ext h'.symm)
      exact hok u u' (by simp only [m] at this; omega) huu'
  have hqn : q.val < n := q.isLt
  refine ⟨w * (cyc n 0 q.val)⁻¹, cyc n 0 q.val, ⟨q.val, by omega, hqn, rfl⟩, by simp, ?_⟩
  have hok' : prefOK (l + 1) (w * (cyc n 0 q.val)⁻¹) := by
    intro u u' hu huu'
    simp only [mul_inv_rev, inv_inv, Perm.mul_apply]
    by_cases hum : u = m
    · subst hum
      have hne : w⁻¹ u' ≠ q := by
        intro he
        rw [hq] at he
        exact (ne_of_lt huu').symm (w⁻¹.injective he)
      have hq' : (cyc n 0 q.val q).val = 0 := cyc_apply_right' hqn q rfl
      rw [← hq, Fin.lt_def, hq']
      apply Nat.pos_of_ne_zero
      intro h'
      apply hne
      apply (cyc n 0 q.val).injective
      exact Fin.ext (by rw [h', hq'])
    · have hmu : m.val ≠ u.val := fun h' => hum (Fin.ext h'.symm)
      have hu' : n - l ≤ u.val := by simp only [m] at hmu; omega
      have h3 := hok u u' hu' huu'
      refine cyc_lt (Nat.zero_le _) hqn ?_ ?_ h3
      · intro he
        apply hum
        apply w⁻¹.injective
        exact Fin.ext (by rw [he])
      · intro he
        have : u' = m := w⁻¹.injective (Fin.ext (by rw [he]))
        rw [this] at huu'
        rw [Fin.lt_def] at huu'
        simp only [m] at huu'
        omega
  have := le_prefLen (by omega) hok'
  omega

/-- The exact metric of Pref.cyc: the distance of `w` from the identity is `n` minus the length
of the longest increasing run of the top values `n-l, ..., n-1`. -/
theorem pref_dist (w : Perm (Fin n)) : dist (prefGens n) w = n - prefLen w :=
  dist_eq_of_potential prefLen n prefLen_one (fun _ h => prefLen_eq_n h) pref_step_up
    prefLen_le pref_step_down w

end Pref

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

/-! Inserting a new minimum: `Perm (Fin (n+1)) ≃ Fin (n+1) × Perm (Fin n)` -/

section Insert

variable {n : ℕ}

/-- Raise every value of the array `σ` by one and insert the value `0` at position `p`. -/
def ins (p : Fin (n + 1)) (σ : Perm (Fin n)) : Perm (Fin (n + 1)) where
  toFun := Fin.insertNth (α := fun _ => Fin (n + 1)) p 0 (fun i => (σ i).succ)
  invFun := Fin.cons (α := fun _ => Fin (n + 1)) p (fun j => p.succAbove (σ⁻¹ j))
  left_inv x := by
    rcases Fin.eq_self_or_eq_succAbove p x with rfl | ⟨i, rfl⟩
    · simp
    · simp
  right_inv v := by
    refine Fin.cases ?_ (fun j => ?_) v
    · simp
    · simp

lemma ins_apply_same (p : Fin (n + 1)) (σ : Perm (Fin n)) : ins p σ p = 0 := by
  simp [ins]

lemma ins_apply_succAbove (p : Fin (n + 1)) (σ : Perm (Fin n)) (i : Fin n) :
    ins p σ (p.succAbove i) = (σ i).succ := by
  simp [ins]

lemma ins_inv_zero (p : Fin (n + 1)) (σ : Perm (Fin n)) : (ins p σ)⁻¹ 0 = p := by
  rw [Perm.inv_eq_iff_eq, ins_apply_same]

lemma ins_inv_succ (p : Fin (n + 1)) (σ : Perm (Fin n)) (j : Fin n) :
    (ins p σ)⁻¹ j.succ = p.succAbove (σ⁻¹ j) := by
  rw [Perm.inv_eq_iff_eq, ins_apply_succAbove, perm_apply_inv]

lemma ins_injective :
    Function.Injective (fun x : Fin (n + 1) × Perm (Fin n) => ins x.1 x.2) := by
  rintro ⟨p, σ⟩ ⟨p', σ'⟩ h
  simp only at h
  have hp : p = p' := by
    have := congrArg (fun w => w⁻¹ 0) h
    simpa [ins_inv_zero] using this
  subst hp
  have hσ : σ = σ' := by
    ext i
    have := congrArg (fun w => w (p.succAbove i)) h
    simp only [ins_apply_succAbove, Fin.succ_inj] at this
    rw [this]
  rw [hσ]

lemma ins_bijective :
    Function.Bijective (fun x : Fin (n + 1) × Perm (Fin n) => ins x.1 x.2) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨ins_injective, by simp [Fintype.card_perm, Nat.factorial_succ]⟩

/-- Sums over `Perm (Fin (n+1))` through the insertion bijection. -/
lemma sum_perm_succ (f : Perm (Fin (n + 1)) → ℝ) :
    ∑ w, f w = ∑ p, ∑ σ, f (ins p σ) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective _ ins_bijective _ _ (fun x => rfl)).symm

lemma ins_eq_one_iff (p : Fin (n + 1)) (σ : Perm (Fin n)) : ins p σ = 1 ↔ p = 0 ∧ σ = 1 := by
  constructor
  · intro h
    have hp : p = 0 := by
      have := congrArg (fun w => w⁻¹ 0) h
      simpa [ins_inv_zero] using this
    subst hp
    refine ⟨rfl, ?_⟩
    ext i
    have h2 : (σ i).succ = i.succ := by
      rw [← ins_apply_succAbove 0 σ i, h, Perm.one_apply, Fin.succAbove_zero]
    simp [Fin.succ_inj.1 h2]
  · rintro ⟨rfl, rfl⟩
    ext x
    rcases Fin.eq_self_or_eq_succAbove 0 x with rfl | ⟨i, rfl⟩
    · simp [ins_apply_same]
    · have h2 := ins_apply_succAbove (0 : Fin (n + 1)) (1 : Perm (Fin n)) i
      rw [h2]
      simp

lemma isRecord_ins_same (p : Fin (n + 1)) (σ : Perm (Fin n)) :
    IsRecord (ins p σ) p ↔ p = 0 := by
  constructor
  · intro h
    by_contra hp
    have h0 : (0 : Fin (n + 1)) < p := Fin.pos_iff_ne_zero.2 hp
    have := h 0 h0
    rw [ins_apply_same] at this
    exact Fin.not_lt_zero _ this
  · rintro rfl y hy
    exact absurd hy (Fin.not_lt_zero y)

lemma isRecord_ins_succAbove (p : Fin (n + 1)) (σ : Perm (Fin n)) (i : Fin n) :
    IsRecord (ins p σ) (p.succAbove i) ↔ IsRecord σ i := by
  constructor
  · intro h j hj
    have := h (p.succAbove j) (Fin.succAbove_lt_succAbove_iff.2 hj)
    rwa [ins_apply_succAbove, ins_apply_succAbove, Fin.succ_lt_succ_iff] at this
  · intro h y hy
    rcases Fin.eq_self_or_eq_succAbove p y with rfl | ⟨j, rfl⟩
    · rw [ins_apply_same, ins_apply_succAbove]
      exact Fin.succ_pos _
    · rw [ins_apply_succAbove, ins_apply_succAbove, Fin.succ_lt_succ_iff]
      exact h j (Fin.succAbove_lt_succAbove_iff.1 hy)

/-- Inserting a new minimum adds a record exactly when it is inserted in front. -/
lemma records_ins (p : Fin (n + 1)) (σ : Perm (Fin n)) :
    records (ins p σ) = records σ + if p = 0 then 1 else 0 := by
  unfold records
  rw [card_filter, card_filter, Fin.sum_univ_succAbove _ p]
  simp only [isRecord_ins_same, isRecord_ins_succAbove]
  rw [add_comm]

lemma prefOK_ins {l : ℕ} (hl : l ≤ n) (p : Fin (n + 1)) (σ : Perm (Fin n)) :
    prefOK l (ins p σ) ↔ prefOK l σ := by
  constructor
  · intro h j k hj hjk
    have := h j.succ k.succ (by simp only [Fin.val_succ]; omega) (Fin.succ_lt_succ_iff.2 hjk)
    rwa [ins_inv_succ, ins_inv_succ, Fin.succAbove_lt_succAbove_iff] at this
  · intro h u v hu huv
    have hu0 : u ≠ 0 := by
      intro h0; rw [h0] at hu; simp at hu; omega
    have hv0 : v ≠ 0 := by
      intro h0; rw [h0] at huv; exact Fin.not_lt_zero _ huv
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hu0
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hv0
    rw [ins_inv_succ, ins_inv_succ, Fin.succAbove_lt_succAbove_iff]
    exact h j k (by simp only [Fin.val_succ] at hu; omega) (Fin.succ_lt_succ_iff.1 huv)

lemma findGreatest_congr' {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] :
    ∀ N : ℕ, (∀ l, l ≤ N → (P l ↔ Q l)) → Nat.findGreatest P N = Nat.findGreatest Q N
  | 0, _ => rfl
  | N + 1, h => by
    rw [Nat.findGreatest_succ, Nat.findGreatest_succ]
    by_cases hP : P (N + 1)
    · rw [if_pos hP, if_pos ((h (N + 1) le_rfl).1 hP)]
    · rw [if_neg hP, if_neg (fun hQ => hP ((h (N + 1) le_rfl).2 hQ))]
      exact findGreatest_congr' N (fun l hl => h l (by omega))

/-- Inserting a new minimum keeps the increasing run of top values, except that the identity
grows to the identity. -/
lemma prefLen_ins (p : Fin (n + 1)) (σ : Perm (Fin n)) :
    prefLen (ins p σ) = prefLen σ + if p = 0 ∧ σ = 1 then 1 else 0 := by
  by_cases hc : p = 0 ∧ σ = 1
  · obtain ⟨rfl, rfl⟩ := hc
    rw [(ins_eq_one_iff 0 1).2 ⟨rfl, rfl⟩, prefLen_one, prefLen_one, if_pos ⟨rfl, rfl⟩]
  · rw [if_neg hc, add_zero]
    have hnot : ¬ prefOK (n + 1) (ins p σ) := by
      rw [prefOK_n_iff, ins_eq_one_iff]; exact hc
    show Nat.findGreatest (fun l => prefOK l (ins p σ)) (n + 1) =
      Nat.findGreatest (fun l => prefOK l σ) n
    rw [Nat.findGreatest_succ, if_neg hnot]
    exact findGreatest_congr' n (fun l hl => prefOK_ins hl p σ)

lemma sum_perm_zero (f : Perm (Fin 0) → ℝ) : ∑ w, f w = f 1 := by
  rw [Fintype.sum_subsingleton _ 1]

/-- The distribution of `prefLen`: for every `g`,
`∑_w g (prefLen w) = n! (g 0 + ∑_{l < n} (g (l+1) - g l) / (l+1)!)`. -/
theorem sum_prefLen (g : ℕ → ℝ) : ∀ n : ℕ,
    ∑ w : Perm (Fin n), g (prefLen w) =
      (n.factorial : ℝ) * (g 0 + ∑ l ∈ range n, (g (l + 1) - g l) / ((l + 1).factorial : ℝ))
  | 0 => by
    rw [sum_perm_zero, prefLen_one]
    simp
  | n + 1 => by
    rw [sum_perm_succ]
    have e : ∀ (p : Fin (n + 1)) (σ : Perm (Fin n)), g (prefLen (ins p σ)) =
        g (prefLen σ) + if p = 0 then (if σ = 1 then g (n + 1) - g n else 0) else 0 := by
      intro p σ
      rw [prefLen_ins]
      by_cases hp : p = 0
      · by_cases hσ : σ = 1
        · subst hσ; rw [if_pos ⟨hp, rfl⟩, if_pos hp, if_pos rfl, prefLen_one]; ring
        · rw [if_neg (fun h => hσ h.2), if_pos hp, if_neg hσ]; simp
      · rw [if_neg (fun h => hp h.1), if_neg hp]; simp
    have h2 : ∑ p : Fin (n + 1), ∑ σ : Perm (Fin n),
        (if p = 0 then (if σ = 1 then g (n + 1) - g n else 0) else 0) = g (n + 1) - g n := by
      rw [Fintype.sum_eq_single 0 (fun p hp => by simp [hp])]
      simp
    simp only [e, sum_add_distrib]
    rw [h2]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sum_prefLen g n, Finset.sum_range_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The records recursion: `∑_{w ∈ S_(n+1)} g (records w) = ∑_σ g (records σ + 1) +
n ∑_σ g (records σ)`. -/
theorem sum_records_succ (g : ℕ → ℝ) (n : ℕ) :
    ∑ w : Perm (Fin (n + 1)), g (records w) =
      ∑ σ : Perm (Fin n), g (records σ + 1) + n * ∑ σ : Perm (Fin n), g (records σ) := by
  rw [sum_perm_succ, Fin.sum_univ_succ]
  simp only [records_ins, Fin.succ_ne_zero, add_zero, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ↓reduceIte]

end Insert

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

lemma centralMoment_eq (h : ∀ w, dist S w ≤ n) (r : ℕ) :
    centralMoment S r = (∑ w, ((dist S w : ℝ) - mean S) ^ r) / n.factorial := by
  unfold centralMoment
  rw [total_eq S h, sum_growth S n h (fun d => ((d : ℝ) - mean S) ^ r)]

end Stats

/-! Down.cyc: layers (Stirling numbers) and the mean `n - H_n` -/

section DownCount

lemma sum_records_ind (k : ℕ) : ∀ n : ℕ,
    ∑ w : Perm (Fin n), (if records w = k then (1 : ℝ) else 0) = Nat.stirlingFirst n k
  | 0 => by
    rw [sum_perm_zero, records_one]
    cases k <;> simp
  | n + 1 => by
    rw [sum_records_succ (fun r => if r = k then (1 : ℝ) else 0) n]
    cases k with
    | zero =>
      simp only [Nat.add_one_ne_zero, if_false, sum_const_zero, zero_add]
      rw [sum_records_ind 0 n]
      cases n <;> simp
    | succ k =>
      simp only [Nat.add_right_cancel_iff]
      rw [sum_records_ind k n, sum_records_ind (k + 1) n, Nat.stirlingFirst_succ_succ]
      push_cast
      ring

/-- The number of permutations of `Fin n` with `k` records is the unsigned Stirling number of
the first kind. -/
lemma card_records (n k : ℕ) :
    (univ.filter (fun w : Perm (Fin n) => records w = k)).card = Nat.stirlingFirst n k := by
  have := sum_records_ind k n
  rw [← natCast_card_filter] at this
  exact_mod_cast this

/-- The sum of the record counts over `S_n` is `n! H_n`. -/
lemma sum_records : ∀ n : ℕ,
    ∑ w : Perm (Fin n), (records w : ℝ) = n.factorial * (harmonic n : ℝ)
  | 0 => by
    rw [sum_perm_zero, records_one]
    simp
  | n + 1 => by
    rw [sum_records_succ (fun r => (r : ℝ)) n]
    push_cast
    rw [sum_add_distrib, sum_records n, harmonic_succ]
    simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma down_dist_le {n : ℕ} (w : Perm (Fin n)) : dist (downGens n) w ≤ n := by
  rw [down_dist]; omega

/-- Down.cyc, layer sizes: the number of vertices at distance `d ≤ n` is the unsigned Stirling
number of the first kind `c(n, n-d)`. -/
theorem down_growth {n d : ℕ} (hd : d ≤ n) :
    growth (downGens n) d = Nat.stirlingFirst n (n - d) := by
  rw [growth_eq_card, ← card_records]
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and, down_dist]
  have := records_le w
  omega

/-- Down.cyc, the mean of the growth distribution is exactly `n - H_n`. -/
theorem down_mean (n : ℕ) : mean (downGens n) = n - (harmonic n : ℝ) := by
  rw [mean_eq _ down_dist_le]
  have e : ∀ w : Perm (Fin n), (dist (downGens n) w : ℝ) = n - records w := by
    intro w
    rw [down_dist, Nat.cast_sub (records_le w)]
  simp only [e, sum_sub_distrib, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, sum_records]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Down.cyc: the increments of the mean are `1 - 1/(n+1)`, which tend to `1`. So a slope reading
of the cell `≈ 0.86 n` fails too; this follows from `down_mean_not_tendsto` (Stolz-Cesaro) and is
not stated separately here. -/
theorem down_mean_succ_sub (n : ℕ) :
    mean (downGens (n + 1)) - mean (downGens n) = 1 - 1 / ((n : ℝ) + 1) := by
  rw [down_mean, down_mean, harmonic_succ]
  push_cast
  ring

/-- Down.cyc: `Mean / n → 1`. -/
theorem down_mean_div_tendsto :
    Tendsto (fun n : ℕ => mean (downGens n) / n) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => (1 + Real.log n) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x ^ 1 / (1 * x + 0)) atTop (𝓝 0) :=
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 := h1.comp tendsto_natCast_atTop_atTop
    have h3 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h4 := h3.add h2
    simp only [zero_add] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp, pow_one, one_mul, add_zero]
    rw [add_div]
  have hH : Tendsto (fun n : ℕ => (harmonic n : ℝ) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have h0 : (0 : ℚ) ≤ harmonic n := Finset.sum_nonneg (fun i _ => by positivity)
      have : (0 : ℝ) ≤ harmonic n := by exact_mod_cast h0
      positivity
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      exact div_le_div_of_nonneg_right (harmonic_le_one_add_log n) hn'.le
  have h5 : Tendsto (fun n : ℕ => 1 - (harmonic n : ℝ) / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hH
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [down_mean]
  field_simp

/-- Down.cyc: the printed Mean cell `≈ 0.86 n` is wrong for the leading term: `Mean / n` does
not tend to `0.86`. -/
theorem down_mean_not_tendsto :
    ¬ Tendsto (fun n : ℕ => mean (downGens n) / n) atTop (𝓝 (86 / 100)) := by
  intro h
  have := tendsto_nhds_unique h down_mean_div_tendsto
  norm_num at this

end DownCount

/-! Pref.cyc: layer sizes, mean and the moments of the growth distribution -/

section PrefCount

variable {n : ℕ}

lemma pref_dist_le (w : Perm (Fin n)) : dist (prefGens n) w ≤ n := by
  rw [pref_dist]; omega

lemma prefOK_one' (w : Perm (Fin n)) : prefOK 1 w := by
  intro u v hu huv
  have := v.isLt
  rw [Fin.lt_def] at huv
  omega

lemma one_le_prefLen (hn : 1 ≤ n) (w : Perm (Fin n)) : 1 ≤ prefLen w :=
  le_prefLen hn (prefOK_one' w)

/-- Pref.cyc, layer `0`: only the identity. -/
theorem pref_growth_zero : growth (prefGens n) 0 = 1 := by
  rw [growth_eq_card]
  have : univ.filter (fun w : Perm (Fin n) => dist (prefGens n) w = 0) = {1} := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_singleton, pref_dist]
    constructor
    · intro h
      exact prefLen_eq_n (by have := prefLen_le w; omega)
    · rintro rfl
      rw [prefLen_one]
      simp
  rw [this, card_singleton]

/-- Pref.cyc: every distance is at most `n - 1`, so the layers `d ≥ n` are empty. -/
theorem pref_growth_of_ge (hn : 1 ≤ n) {d : ℕ} (hd : n ≤ d) : growth (prefGens n) d = 0 := by
  rw [growth_eq_card, card_eq_zero, filter_eq_empty_iff]
  intro w _
  rw [pref_dist]
  have := one_le_prefLen hn w
  omega

/-- Pref.cyc, layer sizes: for `1 ≤ d < n` the layer `d` has `n!/(n-d)! - n!/(n-d+1)!`
vertices, that is `n! (1/l! - 1/(l+1)!)` with `l = n - d`. -/
theorem pref_growth {d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    (growth (prefGens n) d : ℝ) =
      n.factorial / (n - d).factorial - n.factorial / (n - d + 1).factorial := by
  rw [growth_eq_card, natCast_card_filter]
  simp only [pref_dist]
  have h := sum_prefLen (fun l => if n - l = d then (1 : ℝ) else 0) n
  rw [h]
  rw [if_neg (by omega), zero_add]
  have e : ∀ l ∈ range n,
      ((if n - (l + 1) = d then (1 : ℝ) else 0) - (if n - l = d then 1 else 0)) /
          ((l + 1).factorial : ℝ) =
        (if l = n - d - 1 then 1 / ((l + 1).factorial : ℝ) else 0) -
          (if l = n - d then 1 / ((l + 1).factorial : ℝ) else 0) := by
    intro l hl
    rw [mem_range] at hl
    by_cases h1 : l = n - d - 1
    · rw [if_pos (by omega), if_neg (by omega), if_pos h1, if_neg (by omega)]
      ring
    · by_cases h2 : l = n - d
      · rw [if_neg (by omega), if_pos (by omega), if_neg h1, if_pos h2]
        ring
      · rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2]
        ring
  rw [sum_congr rfl e, sum_sub_distrib, sum_ite_eq', sum_ite_eq']
  rw [if_pos (mem_range.2 (by omega)), if_pos (mem_range.2 (by omega))]
  have h3 : n - d - 1 + 1 = n - d := by omega
  rw [h3]
  ring

/-- `mom k n = ∑_{l < n} ((l+1)^k - l^k) / (l+1)!`, the `k`-th moment of `prefLen` over `S_n`. -/
noncomputable def mom (k n : ℕ) : ℝ :=
  ∑ l ∈ range n, (((l : ℝ) + 1) ^ k - (l : ℝ) ^ k) / ((l + 1).factorial : ℝ)

lemma sum_prefLen_pow (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    ∑ w : Perm (Fin n), (prefLen w : ℝ) ^ k = n.factorial * mom k n := by
  have h := sum_prefLen (fun l => (l : ℝ) ^ k) n
  rw [h, mom]
  congr 1
  rw [Nat.cast_zero, zero_pow (by omega : k ≠ 0), zero_add]
  apply sum_congr rfl
  intro l _
  push_cast
  ring

lemma sum_prefLen_one (n : ℕ) :
    ∑ w : Perm (Fin n), (prefLen w : ℝ) = n.factorial * mom 1 n := by
  rw [← sum_prefLen_pow 1 le_rfl n]
  simp

lemma sum_ones_perm (n : ℕ) : ∑ _w : Perm (Fin n), (1 : ℝ) = n.factorial := by
  simp [Fintype.card_perm]

/-- Pref.cyc, exact mean: `n - ∑_{l=1}^{n} 1/l!` (the printed cell is `n - 1.7`). -/
theorem pref_mean (n : ℕ) : mean (prefGens n) = n - mom 1 n := by
  rw [mean_eq _ pref_dist_le]
  have e : ∀ w : Perm (Fin n), (dist (prefGens n) w : ℝ) = n - prefLen w := by
    intro w
    rw [pref_dist, Nat.cast_sub (prefLen_le w)]
  simp only [e, sum_sub_distrib, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, sum_prefLen_one]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma mom_one (n : ℕ) : mom 1 n = ∑ l ∈ range n, 1 / ((l + 1).factorial : ℝ) := by
  unfold mom
  apply sum_congr rfl
  intro l _
  ring

lemma pref_centralMoment (n r : ℕ) :
    centralMoment (prefGens n) r =
      (∑ w : Perm (Fin n), (mom 1 n - prefLen w) ^ r) / n.factorial := by
  rw [centralMoment_eq _ pref_dist_le, pref_mean]
  congr 1
  apply sum_congr rfl
  intro w _
  rw [pref_dist, Nat.cast_sub (prefLen_le w)]
  ring

lemma pref_variance (n : ℕ) : variance (prefGens n) = mom 2 n - mom 1 n ^ 2 := by
  unfold variance
  rw [pref_centralMoment]
  set m := mom 1 n
  have e : ∀ w : Perm (Fin n), (m - (prefLen w : ℝ)) ^ 2 =
      m ^ 2 * 1 - 2 * m * (prefLen w : ℝ) + (prefLen w : ℝ) ^ 2 := by
    intro w; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_ones_perm, sum_prefLen_one, sum_prefLen_pow 2 (by norm_num)]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma pref_c3 (n : ℕ) : centralMoment (prefGens n) 3 =
    -(mom 3 n - 3 * mom 1 n * mom 2 n + 2 * mom 1 n ^ 3) := by
  rw [pref_centralMoment]
  set m := mom 1 n
  have e : ∀ w : Perm (Fin n), (m - (prefLen w : ℝ)) ^ 3 =
      m ^ 3 * 1 - 3 * m ^ 2 * (prefLen w : ℝ) + 3 * m * (prefLen w : ℝ) ^ 2 -
        (prefLen w : ℝ) ^ 3 := by
    intro w; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_ones_perm, sum_prefLen_one, sum_prefLen_pow 2 (by norm_num),
    sum_prefLen_pow 3 (by norm_num)]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma pref_c4 (n : ℕ) : centralMoment (prefGens n) 4 =
    mom 4 n - 4 * mom 1 n * mom 3 n + 6 * mom 1 n ^ 2 * mom 2 n - 3 * mom 1 n ^ 4 := by
  rw [pref_centralMoment]
  set m := mom 1 n
  have e : ∀ w : Perm (Fin n), (m - (prefLen w : ℝ)) ^ 4 =
      m ^ 4 * 1 - 4 * m ^ 3 * (prefLen w : ℝ) + 6 * m ^ 2 * (prefLen w : ℝ) ^ 2 -
        4 * m * (prefLen w : ℝ) ^ 3 + (prefLen w : ℝ) ^ 4 := by
    intro w; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_ones_perm, sum_prefLen_one, sum_prefLen_pow 2 (by norm_num),
    sum_prefLen_pow 3 (by norm_num), sum_prefLen_pow 4 (by norm_num)]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma pref_kurtosis_eq (n : ℕ) : kurtosis (prefGens n) =
    (mom 4 n - 4 * mom 1 n * mom 3 n + 6 * mom 1 n ^ 2 * mom 2 n - 3 * mom 1 n ^ 4) /
      (mom 2 n - mom 1 n ^ 2) ^ 2 - 3 := by
  unfold kurtosis
  rw [pref_c4, pref_variance]

lemma pref_skewness_eq (n : ℕ) : skewness (prefGens n) =
    -(mom 3 n - 3 * mom 1 n * mom 2 n + 2 * mom 1 n ^ 3) /
      Real.sqrt (mom 2 n - mom 1 n ^ 2) ^ 3 := by
  unfold skewness
  rw [pref_c3, pref_variance]

end PrefCount

/-! Pref.cyc: numerical bounds on the kurtosis and the skewness -/

section PrefNumeric

lemma mom_term_nonneg (k l : ℕ) :
    0 ≤ (((l : ℝ) + 1) ^ k - (l : ℝ) ^ k) / ((l + 1).factorial : ℝ) := by
  apply div_nonneg _ (by positivity)
  have : (l : ℝ) ^ k ≤ ((l : ℝ) + 1) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
  linarith

lemma mom_mono (k : ℕ) {n m : ℕ} (h : n ≤ m) : mom k n ≤ mom k m := by
  unfold mom
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun l _ _ => mom_term_nonneg k l)

lemma mom_succ (k n : ℕ) : mom k (n + 1) =
    mom k n + (((n : ℝ) + 1) ^ k - (n : ℝ) ^ k) / ((n + 1).factorial : ℝ) := by
  unfold mom
  rw [sum_range_succ]

/-- The tail of the moment series beyond `l = 12` is at most `2 * 13^4 / 13!`. -/
lemma mom_tail (k : ℕ) (hk : k ≤ 4) (n : ℕ) (hn : 12 ≤ n) :
    mom k n + 2 * ((n : ℝ) + 1) ^ 4 / ((n + 1).factorial : ℝ) ≤
      mom k 12 + 2 * 13 ^ 4 / ((13).factorial : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [mom_succ]
    have hF : (0 : ℝ) < (n + 1).factorial := by positivity
    have hf : ((n + 1 + 1).factorial : ℝ) = ((n : ℝ) + 2) * (n + 1).factorial := by
      rw [Nat.factorial_succ (n + 1)]
      push_cast
      ring
    have h1 : ((n : ℝ) + 1) ^ k - (n : ℝ) ^ k ≤ ((n : ℝ) + 1) ^ 4 := by
      have : ((n : ℝ) + 1) ^ k ≤ ((n : ℝ) + 1) ^ 4 := pow_le_pow_right₀ (by linarith) hk
      have : (0 : ℝ) ≤ (n : ℝ) ^ k := by positivity
      linarith
    have hx : (12 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : 2 * ((n : ℝ) + 2) ^ 3 ≤ ((n : ℝ) + 1) ^ 4 := by
      have a1 : 0 ≤ ((n : ℝ) - 12) * (n : ℝ) ^ 3 := mul_nonneg (by linarith) (by positivity)
      have a2 : 0 ≤ ((n : ℝ) - 12) * (n : ℝ) ^ 2 := mul_nonneg (by linarith) (by positivity)
      have a3 : 0 ≤ ((n : ℝ) - 12) * (n : ℝ) := mul_nonneg (by linarith) (by positivity)
      nlinarith
    have h3 : 2 * (((n + 1 : ℕ) : ℝ) + 1) ^ 4 / ((n + 1 + 1).factorial : ℝ) =
        2 * ((n : ℝ) + 2) ^ 3 / ((n + 1).factorial : ℝ) := by
      rw [hf]
      push_cast
      field_simp
      ring
    have key : (((n : ℝ) + 1) ^ k - (n : ℝ) ^ k) / ((n + 1).factorial : ℝ) +
        2 * ((n : ℝ) + 2) ^ 3 / ((n + 1).factorial : ℝ) ≤
          2 * ((n : ℝ) + 1) ^ 4 / ((n + 1).factorial : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hF.le
    rw [h3]
    linarith

lemma mom_upper (k : ℕ) (hk : k ≤ 4) (n : ℕ) (hn : 12 ≤ n) :
    mom k n ≤ mom k 12 + 2 * 13 ^ 4 / ((13).factorial : ℝ) := by
  have := mom_tail k hk n hn
  have : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ 4 / ((n + 1).factorial : ℝ) := by positivity
  linarith

lemma mom12_bounds :
    1718281 / 1000000 ≤ mom 1 12 ∧ mom 1 12 + 2 * 13 ^ 4 / ((13).factorial : ℝ) ≤ 1718301 / 1000000 ∧
    3718281 / 1000000 ≤ mom 2 12 ∧ mom 2 12 + 2 * 13 ^ 4 / ((13).factorial : ℝ) ≤ 3718301 / 1000000 ∧
    9873127 / 1000000 ≤ mom 3 12 ∧ mom 3 12 + 2 * 13 ^ 4 / ((13).factorial : ℝ) ≤ 9873147 / 1000000 ∧
    30901098 / 1000000 ≤ mom 4 12 ∧
      mom 4 12 + 2 * 13 ^ 4 / ((13).factorial : ℝ) ≤ 30901118 / 1000000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [mom, Finset.sum_range_succ, Nat.factorial]

/-- Bounds on the four moments for every `n ≥ 12`. -/
lemma mom_bounds (n : ℕ) (hn : 12 ≤ n) :
    1718281 / 1000000 ≤ mom 1 n ∧ mom 1 n ≤ 1718301 / 1000000 ∧
    3718281 / 1000000 ≤ mom 2 n ∧ mom 2 n ≤ 3718301 / 1000000 ∧
    9873127 / 1000000 ≤ mom 3 n ∧ mom 3 n ≤ 9873147 / 1000000 ∧
    30901098 / 1000000 ≤ mom 4 n ∧ mom 4 n ≤ 30901118 / 1000000 := by
  obtain ⟨a1, b1, a2, b2, a3, b3, a4, b4⟩ := mom12_bounds
  have u1 := mom_upper 1 (by norm_num) n hn
  have u2 := mom_upper 2 (by norm_num) n hn
  have u3 := mom_upper 3 (by norm_num) n hn
  have u4 := mom_upper 4 (by norm_num) n hn
  have l1 := mom_mono 1 hn
  have l2 := mom_mono 2 hn
  have l3 := mom_mono 3 hn
  have l4 := mom_mono 4 hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Interval arithmetic for `n ≥ 12`: the variance is positive, `μ4 ≥ 4.669 σ^4`, and
`μ3(prefLen) ^ 2 ≥ 1.268^2 σ^6` with `μ3(prefLen) ≥ 0`. -/
lemma interval_bounds {m1 m2 m3 m4 : ℝ}
    (h1 : 1718281 / 1000000 ≤ m1) (h1' : m1 ≤ 1718301 / 1000000)
    (h2 : 3718281 / 1000000 ≤ m2) (h2' : m2 ≤ 3718301 / 1000000)
    (h3 : 9873127 / 1000000 ≤ m3) (h3' : m3 ≤ 9873147 / 1000000)
    (h4 : 30901098 / 1000000 ≤ m4) :
    0 < m2 - m1 ^ 2 ∧
    4669 / 1000 * (m2 - m1 ^ 2) ^ 2 ≤ m4 - 4 * m1 * m3 + 6 * m1 ^ 2 * m2 - 3 * m1 ^ 4 ∧
    0 ≤ m3 - 3 * m1 * m2 + 2 * m1 ^ 3 ∧
    (1268 / 1000) ^ 2 * (m2 - m1 ^ 2) ^ 3 ≤ (m3 - 3 * m1 * m2 + 2 * m1 ^ 3) ^ 2 := by
  have p1 : 0 ≤ m1 := by linarith
  have e13 : m1 * m3 ≤ 1718301 / 1000000 * (9873147 / 1000000) :=
    mul_le_mul h1' h3' (by linarith) (by norm_num)
  have e12 : m1 * m2 ≤ 1718301 / 1000000 * (3718301 / 1000000) :=
    mul_le_mul h1' h2' (by linarith) (by norm_num)
  have s1 : (1718281 / 1000000 : ℝ) ^ 2 ≤ m1 ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have s1' : m1 ^ 2 ≤ (1718301 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ p1 h1' 2
  have c1 : (1718281 / 1000000 : ℝ) ^ 3 ≤ m1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  have q1' : m1 ^ 4 ≤ (1718301 / 1000000 : ℝ) ^ 4 := pow_le_pow_left₀ p1 h1' 4
  have e112 : (1718281 / 1000000 : ℝ) ^ 2 * (3718281 / 1000000) ≤ m1 ^ 2 * m2 :=
    mul_le_mul s1 h2 (by norm_num) (by positivity)
  have v1 : (3718281 / 1000000 : ℝ) - (1718301 / 1000000) ^ 2 ≤ m2 - m1 ^ 2 := by linarith
  have v2 : m2 - m1 ^ 2 ≤ (3718301 / 1000000 : ℝ) - (1718281 / 1000000) ^ 2 := by linarith
  have vpos : 0 < m2 - m1 ^ 2 := lt_of_lt_of_le (by norm_num) v1
  have w2 : (m2 - m1 ^ 2) ^ 2 ≤ ((3718301 / 1000000 : ℝ) - (1718281 / 1000000) ^ 2) ^ 2 :=
    pow_le_pow_left₀ vpos.le v2 2
  have w3 : (m2 - m1 ^ 2) ^ 3 ≤ ((3718301 / 1000000 : ℝ) - (1718281 / 1000000) ^ 2) ^ 3 :=
    pow_le_pow_left₀ vpos.le v2 3
  have k3 : (9873127 / 1000000 : ℝ) - 3 * (1718301 / 1000000 * (3718301 / 1000000)) +
      2 * (1718281 / 1000000) ^ 3 ≤ m3 - 3 * m1 * m2 + 2 * m1 ^ 3 := by nlinarith
  have k3pos : (0 : ℝ) ≤ (9873127 / 1000000 : ℝ) - 3 * (1718301 / 1000000 * (3718301 / 1000000)) +
      2 * (1718281 / 1000000) ^ 3 := by norm_num
  refine ⟨vpos, ?_, by linarith, ?_⟩
  · nlinarith
  · have sq := pow_le_pow_left₀ k3pos k3 2
    have : (1268 / 1000 : ℝ) ^ 2 * ((3718301 / 1000000 : ℝ) - (1718281 / 1000000) ^ 2) ^ 3 ≤
        ((9873127 / 1000000 : ℝ) - 3 * (1718301 / 1000000 * (3718301 / 1000000)) +
          2 * (1718281 / 1000000) ^ 3) ^ 2 := by norm_num
    nlinarith

/-- The four inequalities of `interval_bounds` for every `n ≥ 7` (exact values for `n ≤ 11`). -/
lemma pref_moment_bounds (n : ℕ) (hn : 7 ≤ n) :
    0 < mom 2 n - mom 1 n ^ 2 ∧
    4669 / 1000 * (mom 2 n - mom 1 n ^ 2) ^ 2 ≤
      mom 4 n - 4 * mom 1 n * mom 3 n + 6 * mom 1 n ^ 2 * mom 2 n - 3 * mom 1 n ^ 4 ∧
    0 ≤ mom 3 n - 3 * mom 1 n * mom 2 n + 2 * mom 1 n ^ 3 ∧
    (1268 / 1000) ^ 2 * (mom 2 n - mom 1 n ^ 2) ^ 3 ≤
      (mom 3 n - 3 * mom 1 n * mom 2 n + 2 * mom 1 n ^ 3) ^ 2 := by
  rcases Nat.lt_or_ge n 12 with h | h
  · interval_cases n <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [mom, Finset.sum_range_succ, Nat.factorial]
  · obtain ⟨a1, b1, a2, b2, a3, b3, a4, _⟩ := mom_bounds n h
    exact interval_bounds a1 b1 a2 b2 a3 b3 a4

lemma skew_bound {c2 c3 K : ℝ} (hc2 : 0 < c2) (hK : 0 ≤ K) (hc3 : 0 ≤ c3)
    (h : K ^ 2 * c2 ^ 3 ≤ c3 ^ 2) : -c3 / Real.sqrt c2 ^ 3 ≤ -K := by
  have hs : 0 < Real.sqrt c2 := Real.sqrt_pos.2 hc2
  have hs2 : Real.sqrt c2 ^ 2 = c2 := Real.sq_sqrt hc2.le
  have hs3 : 0 < Real.sqrt c2 ^ 3 := by positivity
  have key : K * Real.sqrt c2 ^ 3 ≤ c3 := by
    have e : (K * Real.sqrt c2 ^ 3) ^ 2 = K ^ 2 * c2 ^ 3 := by
      rw [mul_pow, ← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, hs2]
    exact (pow_le_pow_iff_left₀ (by positivity) hc3 (by norm_num : (2 : ℕ) ≠ 0)).1 (e ▸ h)
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hs3]
  exact key

/-- Pref.cyc: the excess kurtosis of the growth distribution is at least `1.669` for every
`n ≥ 7` (its limit is `1.70539...`). -/
theorem pref_kurtosis_ge {n : ℕ} (hn : 7 ≤ n) : 1669 / 1000 ≤ kurtosis (prefGens n) := by
  obtain ⟨hv, hk, _, _⟩ := pref_moment_bounds n hn
  rw [pref_kurtosis_eq, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  linarith

/-- Pref.cyc: the printed Kurt cell `→ 1.55` is false; the excess kurtosis does not tend
to `1.55`. -/
theorem pref_kurtosis_not_tendsto :
    ¬ Tendsto (fun n : ℕ => kurtosis (prefGens n)) atTop (𝓝 (155 / 100)) := by
  intro h
  have : (1669 / 1000 : ℝ) ≤ 155 / 100 :=
    ge_of_tendsto h (eventually_atTop.2 ⟨7, fun n hn => pref_kurtosis_ge hn⟩)
  norm_num at this

/-- Pref.cyc: the skewness of the growth distribution is at most `-1.268` for every `n ≥ 7`
(its limit is `-1.27195...`). -/
theorem pref_skewness_le {n : ℕ} (hn : 7 ≤ n) : skewness (prefGens n) ≤ -(1268 / 1000) := by
  obtain ⟨hv, _, h3, h4⟩ := pref_moment_bounds n hn
  rw [pref_skewness_eq]
  exact skew_bound hv (by norm_num) h3 h4

/-- Pref.cyc: the skewness does not tend to `-1.25` (the printed Skew cell; the true limit
`-1.27195...` differs from it by about `0.02`, so this refutation is a matter of the second
decimal). -/
theorem pref_skewness_not_tendsto :
    ¬ Tendsto (fun n : ℕ => skewness (prefGens n)) atTop (𝓝 (-(125 / 100))) := by
  intro h
  have : (-(125 / 100) : ℝ) ≤ -(1268 / 1000) :=
    le_of_tendsto h (eventually_atTop.2 ⟨7, fun n hn => pref_skewness_le hn⟩)
  norm_num at this

end PrefNumeric

/-! Further cells of the two rows: Mode and diameter -/

section MoreCells

/-- Pref.cyc, the Mode cell `n-1`: for `n ≥ 3` the layer `n-1` (of size `n!/2`) is strictly
larger than every other layer. -/
theorem pref_mode {n : ℕ} (hn : 3 ≤ n) {d : ℕ} (hd : d ≠ n - 1) :
    growth (prefGens n) d < growth (prefGens n) (n - 1) := by
  have hF : (6 : ℝ) ≤ n.factorial := by
    have := Nat.factorial_le hn
    have h3 : (3 : ℕ).factorial = 6 := rfl
    rw [h3] at this
    exact_mod_cast this
  have htop : (growth (prefGens n) (n - 1) : ℝ) = n.factorial / 2 := by
    rw [pref_growth (by omega) (by omega), show n - (n - 1) = 1 by omega]
    norm_num [Nat.factorial]
    ring
  suffices h : (growth (prefGens n) d : ℝ) < growth (prefGens n) (n - 1) by exact_mod_cast h
  rw [htop]
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · rw [pref_growth_zero]
    push_cast
    linarith
  · rcases Nat.lt_or_ge d n with hdn | hdn
    · rw [pref_growth hd1 hdn]
      have h2 : (2 : ℝ) ≤ (n - d).factorial := by
        have := Nat.factorial_le (show 2 ≤ n - d by omega)
        have h2' : (2 : ℕ).factorial = 2 := rfl
        rw [h2'] at this
        exact_mod_cast this
      have hpos : (0 : ℝ) < n.factorial / (n - d + 1).factorial := by positivity
      have : (n.factorial : ℝ) / (n - d).factorial ≤ n.factorial / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) h2
      linarith
    · rw [pref_growth_of_ge (by omega) hdn]
      push_cast
      positivity

/-- Pref.cyc, the diameter `n-1`. -/
theorem pref_diameter {n : ℕ} (hn : 1 ≤ n) :
    (∀ w, dist (prefGens n) w ≤ n - 1) ∧ ∃ w, dist (prefGens n) w = n - 1 := by
  refine ⟨fun w => by rw [pref_dist]; have := one_le_prefLen hn w; omega, ?_⟩
  rcases Nat.lt_or_ge n 2 with h | h
  · refine ⟨1, ?_⟩
    rw [pref_dist, prefLen_one]
    omega
  · have hpos : (0 : ℝ) < growth (prefGens n) (n - 1) := by
      rw [pref_growth (by omega) (by omega), show n - (n - 1) = 1 by omega]
      norm_num [Nat.factorial]
      positivity
    have hpos' : 0 < growth (prefGens n) (n - 1) := by exact_mod_cast hpos
    rw [growth_eq_card, card_pos] at hpos'
    obtain ⟨w, hw⟩ := hpos'
    exact ⟨w, (mem_filter.1 hw).2⟩

/-- Down.cyc, the diameter cell `n-1` (marked as a conjecture in the table). -/
theorem down_diameter {n : ℕ} (hn : 1 ≤ n) :
    (∀ w, dist (downGens n) w ≤ n - 1) ∧ ∃ w, dist (downGens n) w = n - 1 := by
  refine ⟨fun w => ?_, ?_⟩
  · have h1 : 1 ≤ records w := by
      unfold records
      apply card_pos.2
      refine ⟨⟨0, hn⟩, ?_⟩
      simp only [mem_filter, mem_univ, true_and]
      intro y hy
      rw [Fin.lt_def] at hy
      simp at hy
    rw [down_dist]
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hg := down_growth (n := m + 1) (d := m) (by omega)
    rw [show m + 1 - m = 1 by omega, Nat.stirlingFirst_one_right] at hg
    have hpos : 0 < growth (downGens (m + 1)) m := by rw [hg]; exact Nat.factorial_pos m
    rw [growth_eq_card, card_pos] at hpos
    obtain ⟨w, hw⟩ := hpos
    exact ⟨w, by rw [(mem_filter.1 hw).2]; omega⟩

/-- The printed Pref.cyc values are close to the `n = 6` values: the excess kurtosis at `n = 6` is
`1.5436...` (and it is at least `1.669` from `n = 7` on). -/
theorem pref_kurtosis_six :
    15436 / 10000 ≤ kurtosis (prefGens 6) ∧ kurtosis (prefGens 6) ≤ 15437 / 10000 := by
  rw [pref_kurtosis_eq]
  constructor <;> norm_num [mom, Finset.sum_range_succ, Nat.factorial]

end MoreCells

end PrefixDownCyclesGrowth
