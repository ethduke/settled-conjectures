import Mathlib

/-!
The girth of the cubic pancake graph with the generating set {r_(n-3), r_(n-2), r_n}.

Source: E. V. Konstantinova and Son En Gun, The girths of the cubic Pancake graphs,
arXiv 2201.05733 v1 (15 Jan 2022); Trudy Instituta Matematiki i Mekhaniki UrO RAN 28(2) (2022)
274-296, doi 10.21538/0134-4889-2022-28-2-274-296.

Definitions in the paper. The prefix reversal r_i inverts the order of the substring [1, i] of a
permutation when multiplied on the right: [p_1 ... p_i p_(i+1) ... p_n] r_i =
[p_i ... p_1 p_(i+1) ... p_n]. The cubic pancake graphs are P_n^i = Cay(Sym_n, BS_i), and
BS_6 = {r_(n-3), r_(n-2), r_n} for any n >= 5.

The claim (Introduction, after Theorem 1). Theorem 1 of the paper is about P_n^1, ..., P_n^5.
For P_n^6 the paper gives computed values only. It gives the computed girths of P_n^6 for
5 <= n <= 19:
    n      5  6  7  8  9  10  11  12  13  14  15  16  17  18  19
    girth  6  8  10 12 12 16  16  16  20  20  20  24  24  24  28
and then says that for any 19 <= n <= 33 the computational results show that g(P_n^6) = 28, and
that one can conjecture that this is true for any n >= 19.

Results here (all proved).
* `girth_eq_24`: the girth of P_n^6 is 24 for all n >= 16.
* `printed_computation_false`: the girth is not 28 for each n with 19 <= n <= 33.
  `printed_conjecture_false`: the conjecture (girth 28 for all n >= 19) is false.
* `girth_5`, ..., `girth_15` and `girth_P6`: the girth for every n >= 5. The printed table is
  correct for 5 <= n <= 18. Its value at n = 19 is wrong, and the value 28 that the text gives
  for 20 <= n <= 33 is also wrong.

Setting. A vertex is a permutation `p` of `Fin n` (positions 0, ..., n - 1), read as the
arrangement `j ↦ p j`. `prefixRev n i` reverses the first `i` positions, and `p * prefixRev n i`
is the arrangement `p` with its first `i` entries reversed, as in the paper. `P6 n` is Mathlib's
`SimpleGraph.mulCayley` on the set `BS6 n`. `girth` is Mathlib's `SimpleGraph.girth` (it is 0 for
a graph without cycles, so `girth = 24` also says that a cycle exists).

Method.
* Upper bound (Part 2). Let w = r_(n-2) r_(n-3) r_(n-2) r_n r_(n-2) r_(n-3). It moves the
  positions 0 -> n-2 -> n-3 -> n-1 -> 0 and fixes the other positions, so w^4 = 1. For n >= 11
  the 24 prefixes of w^4 are different vertices: this gives a cycle of length 24.
* Lower bound (Parts 3, 4). A cycle of length less than 2d gives two different reduced words,
  one of length at most d and one of length less than d, with the same product (`NoShort`).
  `chk n d` lists the codes of all reduced words of length at most d, sorts them and compares
  neighbours. The kernel runs it (`decide +kernel`) for n = 16, ..., 36 with d = 12.
* All n (Part 5). In 12 reversals the token at position 18 never comes to the last 3 positions
  when n + 1 >= 37, so it is in every reversed prefix. Thus the deletion of this token commutes
  with the reversals, and a collision of two words for n + 1 gives a collision of the same two
  words for n. Induction on n from 36 gives the lower bound for all n >= 16.
* Small cases (Part 7): the same check with d = girth / 2 and one explicit cycle for each n.

Earlier work. We did not find a printed correction of the value 28 or the girth 24 for this
generating set. The paper is the source of the claim.
-/

namespace CubicPancakeGirth

open Equiv SimpleGraph

/-! Part 0. The model. -/

/-- The reversal of the first `i` positions, on position numbers `0, 1, 2, ...`. -/
def revNat (i j : ℕ) : ℕ := if j < i then i - 1 - j else j

theorem revNat_lt {n i j : ℕ} (hi : i ≤ n) (hj : j < n) : revNat i j < n := by
  unfold revNat
  split <;> omega

theorem revNat_revNat (i j : ℕ) : revNat i (revNat i j) = j := by
  unfold revNat
  split_ifs <;> omega

/-- The prefix reversal `r_i` (`i ≤ n`) as a permutation of the `n` positions `0, ..., n - 1`:
position `j < i` goes to `i - 1 - j`, the other positions are fixed. -/
def prefixRev (n i : ℕ) (hi : i ≤ n) : Perm (Fin n) :=
  Function.Involutive.toPerm (fun j => ⟨revNat i j, revNat_lt hi j.2⟩)
    (fun j => Fin.ext (revNat_revNat i j))

theorem prefixRev_val (n i : ℕ) (hi : i ≤ n) (j : Fin n) :
    ((prefixRev n i hi j : Fin n) : ℕ) = revNat i j := rfl

/-- The generating set `BS_6 = {r_(n-3), r_(n-2), r_n}`. -/
def BS6 (n : ℕ) : Set (Perm (Fin n)) :=
  {prefixRev n (n - 3) (Nat.sub_le n 3), prefixRev n (n - 2) (Nat.sub_le n 2),
    prefixRev n n le_rfl}

/-- The cubic pancake graph `P_n^6 = Cay(Sym_n, BS_6)`: `u` and `v` are adjacent when `u ≠ v` and
`u * g = v` or `v * g = u` for some `g` in `BS_6` (Mathlib's `SimpleGraph.mulCayley`). -/
def P6 (n : ℕ) : SimpleGraph (Perm (Fin n)) := mulCayley (BS6 n)

/-- The three generators, numbered `0, 1, 2` (`r_(n-3)`, `r_(n-2)`, `r_n`). -/
def gen (n : ℕ) : ℕ → Perm (Fin n)
  | 0 => prefixRev n (n - 3) (Nat.sub_le n 3)
  | 1 => prefixRev n (n - 2) (Nat.sub_le n 2)
  | _ => prefixRev n n le_rfl

/-- The length of the prefix that generator number `x` reverses. -/
def len (n : ℕ) : ℕ → ℕ
  | 0 => n - 3
  | 1 => n - 2
  | _ => n

theorem gen_val (n x : ℕ) (j : Fin n) : ((gen n x j : Fin n) : ℕ) = revNat (len n x) j := by
  rcases x with _ | _ | x <;> rfl

theorem gen_mem (n x : ℕ) : gen n x ∈ BS6 n := by
  rcases x with _ | _ | x <;> simp [gen, BS6]

theorem mem_BS6 {n : ℕ} {g : Perm (Fin n)} (hg : g ∈ BS6 n) : ∃ x, x < 3 ∧ g = gen n x := by
  rcases hg with rfl | rfl | rfl
  · exact ⟨0, by omega, rfl⟩
  · exact ⟨1, by omega, rfl⟩
  · exact ⟨2, by omega, rfl⟩

theorem gen_mul_self (n x : ℕ) : gen n x * gen n x = 1 := by
  ext j
  simp only [Perm.coe_mul, Function.comp_apply, Perm.coe_one, id_eq, gen_val]
  exact revNat_revNat _ _

theorem gen_ne_one {n : ℕ} (hn : 5 ≤ n) (x : ℕ) : gen n x ≠ 1 := by
  intro h
  have h1 := congrArg (fun p : Perm (Fin n) => ((p ⟨0, by omega⟩ : Fin n) : ℕ)) h
  simp only [gen_val, Perm.coe_one, id_eq] at h1
  rcases x with _ | _ | x <;> simp [len, revNat] at h1 <;> omega

theorem adj_mul_gen {n : ℕ} (hn : 5 ≤ n) (u : Perm (Fin n)) (x : ℕ) :
    (P6 n).Adj u (u * gen n x) := by
  rw [P6, mulCayley_adj']
  refine ⟨fun h => gen_ne_one hn x ?_, gen n x, gen_mem n x, Or.inl rfl⟩
  exact mul_left_cancel (a := u) (by rw [mul_one]; exact h.symm)

/-! Part 1. A general way to build a cycle from a sequence of vertices. -/

theorem exists_cycle_of_seq {V : Type*} (G : SimpleGraph V) (f : ℕ → V) (m : ℕ) (hm : 3 ≤ m)
    (hadj : ∀ k, k < m → G.Adj (f k) (f (k + 1))) (hclose : f m = f 0)
    (hinj : ∀ a b, a < b → b < m → f a ≠ f b) :
    ∃ c : G.Walk (f 0) (f 0), c.IsCycle ∧ c.length = m := by
  have key : ∀ j, j ≤ m → ∃ p : G.Walk (f 0) (f j),
      p.length = j ∧ p.support = (List.range (j + 1)).map f := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨Walk.nil, rfl, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨p, hp1, hp2⟩ := ih (by omega)
      refine ⟨p.concat (hadj j (by omega)), by simp [hp1], ?_⟩
      rw [Walk.support_concat, hp2, List.range_succ (n := j + 1), List.map_append]
      simp
  obtain ⟨p, hp1, hp2⟩ := key m le_rfl
  refine ⟨p.copy rfl hclose, ?_, by simp [hp1]⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp [hp1]; exact hm⟩
  have hnil : ¬ (p.copy rfl hclose).Nil := by
    rw [Walk.not_nil_iff_lt_length]
    simp [hp1]; omega
  rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ hnil, Walk.support_copy, hp2,
    List.range_succ_eq_map, List.map_cons, List.tail_cons]
  refine List.Nodup.map_on ?_ ((List.nodup_range (n := m)).map Nat.succ_injective)
  intro a ha b hb hab
  simp only [List.mem_map, List.mem_range] at ha hb
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  by_contra hne
  have aux : ∀ a b, a < b → b < m → f (a + 1) = f (b + 1) → False := by
    intro a b hab hb h
    rcases Nat.lt_or_ge (b + 1) m with h1 | h1
    · exact hinj (a + 1) (b + 1) (by omega) h1 h
    · have : b + 1 = m := by omega
      rw [this, hclose] at h
      exact hinj 0 (a + 1) (by omega) (by omega) h.symm
  rcases Nat.lt_or_ge a b with h | h
  · exact aux a b h hb hab
  · exact aux b a (by omega) ha hab.symm

/-! Part 2. The closed walk spelled by `w^4`, `w = r_(n-2) r_(n-3) r_(n-2) r_n r_(n-2) r_(n-3)`. -/

/-- The letters of `w`, repeated with period `6`. -/
def pat (k : ℕ) : ℕ :=
  match k % 6 with
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | _ => 0

/-- The product of the first `k` letters of `w w w ...`. -/
def P (n : ℕ) : ℕ → Perm (Fin n)
  | 0 => 1
  | k + 1 => P n k * gen n (pat k)


/-- `off x` is the number of positions at the end that generator number `x` does not touch. -/
def off : ℕ → ℕ
  | 0 => 3
  | 1 => 2
  | _ => 0

theorem len_eq (n x : ℕ) : len n x = n - off x := by
  rcases x with _ | _ | x <;> rfl

theorem off_le (x : ℕ) : off x ≤ 3 := by
  rcases x with _ | _ | x <;> simp [off]

/-- A position near one of the two ends: `(false, c)` is position `c`, `(true, c)` is position
`n - c`. -/
def sem (n : ℕ) (s : Bool × ℕ) : ℕ := if s.1 = true then n - s.2 else s.2

/-- The reversal of the prefix of length `n - e` on positions near the ends. -/
def srev (e : ℕ) (s : Bool × ℕ) : Bool × ℕ :=
  if s.1 = true then (if e < s.2 then (false, s.2 - e - 1) else s) else (true, e + 1 + s.2)

/-- The positions that we follow stay near the ends. -/
def Near (s : Bool × ℕ) : Prop := (s.1 = false → s.2 ≤ 4) ∧ (s.1 = true → 1 ≤ s.2 ∧ s.2 ≤ 6)

theorem srev_sem (n e : ℕ) (s : Bool × ℕ) (hn : 11 ≤ n) (he : e ≤ 3) (hs : Near s) :
    revNat (n - e) (sem n s) = sem n (srev e s) := by
  obtain ⟨b, c⟩ := s
  obtain ⟨h1, h2⟩ := hs
  cases b
  · have := h1 rfl
    simp only [sem, srev, revNat, Bool.false_eq_true, if_false, if_true]
    split_ifs <;> omega
  · have := h2 rfl
    by_cases hec : e < c
    · simp only [sem, srev, revNat, if_true, if_pos hec, Bool.false_eq_true, if_false]
      split_ifs <;> omega
    · simp only [sem, srev, revNat, if_true, if_neg hec]
      split_ifs <;> omega

theorem sem_lt (n : ℕ) (s : Bool × ℕ) (hn : 11 ≤ n) (hs : Near s) : sem n s < n := by
  obtain ⟨b, c⟩ := s
  obtain ⟨h1, h2⟩ := hs
  cases b
  · have := h1 rfl
    simp only [sem, Bool.false_eq_true, if_false]
    omega
  · have := h2 rfl
    simp only [sem, if_true]
    omega

theorem sem_inj (n : ℕ) (s t : Bool × ℕ) (hn : 11 ≤ n) (hs : Near s) (ht : Near t)
    (h : sem n s = sem n t) : s = t := by
  obtain ⟨b, c⟩ := s
  obtain ⟨b', c'⟩ := t
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨h3, h4⟩ := ht
  cases b <;> cases b' <;> simp only [sem, Bool.false_eq_true, if_false, if_true] at h
  · rw [h]
  · have := h1 rfl
    have := h4 rfl
    omega
  · have := h2 rfl
    have := h3 rfl
    omega
  · have := h2 rfl
    have := h4 rfl
    have : c = c' := by omega
    rw [this]

/-- The position of the token `x` after `k` steps of the walk, as a position near the ends. -/
def strack (x : ℕ) : ℕ → Bool × ℕ
  | 0 => (false, x)
  | k + 1 => srev (off (pat k)) (strack x k)

instance (s : Bool × ℕ) : Decidable (Near s) := by
  unfold Near
  infer_instance

theorem strack_near : ∀ k, k < 25 → ∀ x, x < 3 → Near (strack x k) := by
  decide +kernel

theorem strack_ne : ∀ b, b < 24 → ∀ a, a < b → ∃ x, x < 3 ∧ strack x a ≠ strack x b := by
  decide +kernel

theorem P_val (n : ℕ) (hn : 11 ≤ n) (k x : ℕ) (hk : k ≤ 24) (hx : x < 3) (j : Fin n)
    (hj : (j : ℕ) = sem n (strack x k)) : ((P n k j : Fin n) : ℕ) = x := by
  induction k generalizing j with
  | zero => exact hj
  | succ k ih =>
    simp only [P, Perm.coe_mul, Function.comp_apply]
    apply ih (by omega)
    rw [gen_val, hj, len_eq]
    show revNat _ (sem n (srev (off (pat k)) (strack x k))) = _
    rw [← srev_sem n _ _ hn (off_le _) (strack_near k (by omega) x hx), revNat_revNat]

theorem P_ne (n : ℕ) (hn : 11 ≤ n) (a b : ℕ) (hab : a < b) (hb : b < 24) : P n a ≠ P n b := by
  intro h
  obtain ⟨x, hx, hne⟩ := strack_ne b hb a hab
  have na := strack_near a (by omega) x hx
  have nb := strack_near b (by omega) x hx
  have h1 := P_val n hn a x (by omega) hx ⟨sem n (strack x a), sem_lt n _ hn na⟩ rfl
  have h2 := P_val n hn b x (by omega) hx ⟨sem n (strack x b), sem_lt n _ hn nb⟩ rfl
  rw [← h] at h2
  have h3 := (P n a).injective (Fin.ext (h1.trans h2.symm))
  exact hne (sem_inj n _ _ hn na nb (congrArg Fin.val h3))

/-- The action of `w` on positions: the 4-cycle `0 → n-2 → n-3 → n-1 → 0`. -/
def cyc4 (n j : ℕ) : ℕ :=
  if j = 0 then n - 2 else if j = n - 2 then n - 3 else if j = n - 3 then n - 1
  else if j = n - 1 then 0 else j

theorem rev_rev_a (n j : ℕ) (hn : 11 ≤ n) :
    revNat (n - 2) (revNat (n - 3) j) = if j < n - 3 then j + 1 else if j = n - 3 then 0 else j := by
  unfold revNat
  split_ifs <;> omega

theorem rev_rev_b (n j : ℕ) (hn : 11 ≤ n) (hj : j < n) :
    revNat (n - 2) (revNat n j) = if 2 ≤ j then j - 2 else n - 1 - j := by
  unfold revNat
  split_ifs <;> omega

theorem P_six_val (n : ℕ) (hn : 11 ≤ n) (j : Fin n) : ((P n 6 j : Fin n) : ℕ) = cyc4 n j := by
  obtain ⟨j, hj⟩ := j
  have e : ((P n 6 ⟨j, hj⟩ : Fin n) : ℕ) = revNat (n - 2) (revNat (n - 3) (revNat (n - 2)
      (revNat n (revNat (n - 2) (revNat (n - 3) j))))) := rfl
  rw [e, rev_rev_a n j hn]
  have h1 : (if j < n - 3 then j + 1 else if j = n - 3 then 0 else j) < n := by
    split_ifs <;> omega
  rw [rev_rev_b n _ hn h1, rev_rev_a n _ hn]
  simp only [cyc4]
  split_ifs <;> omega

theorem P_add_six (n k : ℕ) (hk : k % 6 = 0) : P n (k + 6) = P n k * P n 6 := by
  have hp : ∀ i, pat (k + i) = pat i := by
    intro i
    unfold pat
    rw [show (k + i) % 6 = i % 6 by omega]
  simp only [P, one_mul, ← mul_assoc]
  have h0 : pat k = pat 0 := hp 0
  rw [hp 5, hp 4, hp 3, hp 2, hp 1, h0]

theorem cyc4_a (n : ℕ) : cyc4 n 0 = n - 2 := by
  simp [cyc4]

theorem cyc4_b (n : ℕ) (hn : 11 ≤ n) : cyc4 n (n - 2) = n - 3 := by
  unfold cyc4
  split_ifs <;> omega

theorem cyc4_c (n : ℕ) (hn : 11 ≤ n) : cyc4 n (n - 3) = n - 1 := by
  unfold cyc4
  split_ifs <;> omega

theorem cyc4_d (n : ℕ) (hn : 11 ≤ n) : cyc4 n (n - 1) = 0 := by
  unfold cyc4
  split_ifs <;> omega

theorem cyc4_e (n j : ℕ) (h0 : j ≠ 0) (h1 : j ≠ n - 2) (h2 : j ≠ n - 3) (h3 : j ≠ n - 1) :
    cyc4 n j = j := by
  simp [cyc4, h0, h1, h2, h3]

theorem cyc4_four (n : ℕ) (hn : 11 ≤ n) (j : ℕ) : cyc4 n (cyc4 n (cyc4 n (cyc4 n j))) = j := by
  by_cases h0 : j = 0
  · rw [h0, cyc4_a n, cyc4_b n hn, cyc4_c n hn, cyc4_d n hn]
  by_cases h1 : j = n - 2
  · rw [h1, cyc4_b n hn, cyc4_c n hn, cyc4_d n hn, cyc4_a n]
  by_cases h2 : j = n - 3
  · rw [h2, cyc4_c n hn, cyc4_d n hn, cyc4_a n, cyc4_b n hn]
  by_cases h3 : j = n - 1
  · rw [h3, cyc4_d n hn, cyc4_a n, cyc4_b n hn, cyc4_c n hn]
  rw [cyc4_e n j h0 h1 h2 h3, cyc4_e n j h0 h1 h2 h3, cyc4_e n j h0 h1 h2 h3,
    cyc4_e n j h0 h1 h2 h3]

theorem P_24 (n : ℕ) (hn : 11 ≤ n) : P n 24 = 1 := by
  have e : P n 24 = P n 6 * P n 6 * P n 6 * P n 6 := by
    rw [show (24 : ℕ) = 18 + 6 from rfl, P_add_six n 18 rfl, show (18 : ℕ) = 12 + 6 from rfl,
      P_add_six n 12 rfl, show (12 : ℕ) = 6 + 6 from rfl, P_add_six n 6 rfl]
  rw [e]
  ext j
  simp only [Perm.coe_mul, Function.comp_apply, Perm.coe_one, id_eq, P_six_val n hn]
  exact cyc4_four n hn j

/-- For every `n ≥ 11` the graph `P_n^6` has a cycle of length `24`. -/
theorem exists_cycle_24 (n : ℕ) (hn : 11 ≤ n) :
    ∃ c : (P6 n).Walk 1 1, c.IsCycle ∧ c.length = 24 :=
  exists_cycle_of_seq (P6 n) (P n) 24 (by omega)
    (fun k _ => adj_mul_gen (by omega) (P n k) (pat k)) (P_24 n hn)
    (fun a b hab hb => P_ne n hn a b hab hb)

theorem girth_le_24 (n : ℕ) (hn : 11 ≤ n) : (P6 n).girth ≤ 24 := by
  obtain ⟨c, hc, hl⟩ := exists_cycle_24 n hn
  exact hl ▸ girth_le_length hc

theorem egirth_le_24 (n : ℕ) (hn : 11 ≤ n) : (P6 n).egirth ≤ 24 := by
  obtain ⟨c, hc, hl⟩ := exists_cycle_24 n hn
  have := egirth_le_length hc
  rw [hl] at this
  exact this

/-- The printed value `28` is wrong for every `n ≥ 19` (in fact for every `n ≥ 11`). -/
theorem girth_ne_28 (n : ℕ) (hn : 19 ≤ n) : (P6 n).girth ≠ 28 := by
  have := girth_le_24 n (by omega)
  omega

/-- The computational claim `g(P_n^6) = 28 for 19 ≤ n ≤ 33` fails at every such `n`. -/
theorem printed_computation_false (n : ℕ) (h1 : 19 ≤ n) (_h2 : n ≤ 33) : (P6 n).girth ≠ 28 :=
  girth_ne_28 n h1

/-- The conjecture `g(P_n^6) = 28 for all n ≥ 19` is false. -/
theorem printed_conjecture_false : ¬ ∀ n, 19 ≤ n → (P6 n).girth = 28 :=
  fun h => girth_ne_28 19 le_rfl (h 19 le_rfl)

/-! Part 3. From a cycle to two words: a lower bound for the girth. -/

/-- The product of the generators whose numbers are the letters of `w`. -/
def wprod (n : ℕ) (w : List ℕ) : Perm (Fin n) := (w.map (gen n)).prod

theorem wprod_nil (n : ℕ) : wprod n [] = 1 := rfl

theorem wprod_cons (n x : ℕ) (w : List ℕ) : wprod n (x :: w) = gen n x * wprod n w := by
  simp [wprod]

theorem wprod_concat (n x : ℕ) (w : List ℕ) : wprod n (w ++ [x]) = wprod n w * gen n x := by
  simp [wprod]

/-- `RedFrom last w`: the letters of `w` are `0, 1, 2`, the first letter is not `last`, and no two
adjacent letters are equal. -/
def RedFrom : ℕ → List ℕ → Prop
  | _, [] => True
  | last, x :: w => x < 3 ∧ x ≠ last ∧ RedFrom x w

/-- Reduced words in the letters `0, 1, 2` (no two adjacent letters are equal). -/
def Red (w : List ℕ) : Prop := RedFrom 3 w

/-- `NoShort n d`: a reduced word of length at most `d` and a different reduced word of length
less than `d` never have the same product. -/
def NoShort (n d : ℕ) : Prop :=
  ∀ u v : List ℕ, Red u → Red v → u.length ≤ d → v.length < d → wprod n u = wprod n v → u = v

theorem redFrom_map_range' (f : ℕ → ℕ) : ∀ (m s last : ℕ),
    (∀ t, s ≤ t → t < s + m → f t < 3) → (0 < m → f s ≠ last) →
    (∀ t, s ≤ t → t + 1 < s + m → f t ≠ f (t + 1)) →
    RedFrom last ((List.range' s m).map f)
  | 0, _, _, _, _, _ => trivial
  | m + 1, s, last, h1, h2, h3 => by
    rw [List.range'_succ, List.map_cons]
    refine ⟨h1 s le_rfl (by omega), h2 (by omega), ?_⟩
    refine redFrom_map_range' f m (s + 1) (f s) (fun t ht1 ht2 => h1 t (by omega) (by omega))
      (fun hm => (h3 s le_rfl (by omega)).symm) (fun t ht1 ht2 => h3 t (by omega) (by omega))

theorem red_map_range (f : ℕ → ℕ) (m : ℕ) (h1 : ∀ t, t < m → f t < 3)
    (h3 : ∀ t, t + 1 < m → f t ≠ f (t + 1)) : Red ((List.range m).map f) := by
  rw [List.range_eq_range']
  exact redFrom_map_range' f m 0 3 (fun t _ ht => h1 t (by omega))
    (fun hm => Nat.ne_of_lt (h1 0 hm)) (fun t _ ht => h3 t (by omega))

/-- If no two short reduced words collide, then every cycle has length at least `2 d`. -/
theorem two_mul_le_length {n d : ℕ} (h : NoShort n d) {a : Perm (Fin n)}
    (c : (P6 n).Walk a a) (hc : c.IsCycle) : 2 * d ≤ c.length := by
  by_contra hlt
  have hL3 := hc.three_le_length
  have hinj := hc.getVert_injOn'
  have hstep : ∀ k, k < c.length →
      ∃ x, x < 3 ∧ c.getVert (k + 1) = c.getVert k * gen n x := by
    intro k hk
    have hadj := (mulCayley_adj' (BS6 n) _ _).mp (c.adj_getVert_succ hk)
    obtain ⟨_, g, hg, h1 | h1⟩ := hadj
    · obtain ⟨x, hx, rfl⟩ := mem_BS6 hg
      exact ⟨x, hx, h1.symm⟩
    · obtain ⟨x, hx, rfl⟩ := mem_BS6 hg
      refine ⟨x, hx, ?_⟩
      rw [h1, mul_assoc, gen_mul_self, mul_one]
  choose! g hg3 hg using hstep
  have hback : ∀ k, k < c.length → c.getVert k = c.getVert (k + 1) * gen n (g k) := by
    intro k hk
    rw [hg k hk, mul_assoc, gen_mul_self, mul_one]
  have h0 : c.getVert 0 = a := c.getVert_zero
  have hL : c.getVert c.length = a := c.getVert_length
  have fwd : ∀ k, k ≤ c.length → c.getVert k = a * wprod n ((List.range k).map g) := by
    intro k
    induction k with
    | zero => intro _; simp [h0, wprod_nil]
    | succ k ih =>
      intro hk
      rw [hg k (by omega), ih (by omega), List.range_succ, List.map_append, List.map_singleton,
        wprod_concat, mul_assoc]
  have bwd : ∀ i, i ≤ c.length →
      c.getVert (c.length - i) = a * wprod n ((List.range i).map (fun t => g (c.length - 1 - t))) := by
    intro i
    induction i with
    | zero => intro _; simp [hL, wprod_nil]
    | succ i ih =>
      intro hi
      have e : c.length - (i + 1) + 1 = c.length - i := by omega
      rw [hback (c.length - (i + 1)) (by omega), e, ih (by omega), List.range_succ, List.map_append,
        List.map_singleton, wprod_concat, mul_assoc,
        show c.length - (i + 1) = c.length - 1 - i by omega]
  have hne : ∀ k, k + 2 ≤ c.length → g k ≠ g (k + 1) := by
    intro k hk heq
    have e : c.getVert (k + 2) = c.getVert k := by
      rw [hg (k + 1) (by omega), hg k (by omega), ← heq, mul_assoc, gen_mul_self, mul_one]
    rcases Nat.lt_or_ge (k + 2) c.length with h1 | h1
    · have := hinj (show k + 2 ∈ {i | i ≤ c.length - 1} by simp; omega)
        (show k ∈ {i | i ≤ c.length - 1} by simp; omega) e
      omega
    · have e2 : k + 2 = c.length := by omega
      have e3 : c.getVert (k + 2) = a := by rw [e2]; exact hL
      have e := h0.trans (e3.symm.trans e)
      have := hinj (show 0 ∈ {i | i ≤ c.length - 1} by simp)
        (show k ∈ {i | i ≤ c.length - 1} by simp; omega) e
      omega
  have hu : Red ((List.range (c.length - c.length / 2)).map g) :=
    red_map_range g _ (fun t ht => hg3 t (by omega)) (fun t ht => hne t (by omega))
  have hv : Red ((List.range (c.length / 2)).map (fun t => g (c.length - 1 - t))) := by
    refine red_map_range _ _ (fun t ht => hg3 _ (by omega)) (fun t ht => ?_)
    have := hne (c.length - 1 - (t + 1)) (by omega)
    rw [show c.length - 1 - (t + 1) + 1 = c.length - 1 - t by omega] at this
    exact this.symm
  have hprod : wprod n ((List.range (c.length - c.length / 2)).map g) =
      wprod n ((List.range (c.length / 2)).map (fun t => g (c.length - 1 - t))) := by
    have e1 := fwd (c.length - c.length / 2) (by omega)
    have e2 := bwd (c.length / 2) (by omega)
    rw [e1] at e2
    exact mul_left_cancel e2
  have huv := h _ _ hu hv (by simp; omega) (by simp; omega) hprod
  have hlen := congrArg List.length huv
  simp only [List.length_map, List.length_range] at hlen
  have hhead := congrArg (fun l : List ℕ => l[0]?) huv
  simp only [List.getElem?_map, List.getElem?_range (show 0 < c.length - c.length / 2 by omega),
    List.getElem?_range (show 0 < c.length / 2 by omega), Option.map_some, Option.some.injEq,
    Nat.sub_zero] at hhead
  have e1 : c.getVert 1 = a * gen n (g 0) := by rw [hg 0 (by omega), h0]
  have e2 : c.getVert (c.length - 1) = a * gen n (g (c.length - 1)) := by
    rw [hback (c.length - 1) (by omega), show c.length - 1 + 1 = c.length by omega, hL]
  rw [hhead, ← e2] at e1
  have := hinj (show 1 ∈ {i | i ≤ c.length - 1} by simp; omega)
    (show c.length - 1 ∈ {i | i ≤ c.length - 1} by simp) e1
  omega

theorem le_egirth_of_noShort {n d : ℕ} (h : NoShort n d) : ((2 * d : ℕ) : ℕ∞) ≤ (P6 n).egirth := by
  rw [le_egirth]
  intro a w hw
  exact_mod_cast two_mul_le_length h w hw

/-- No short collisions and a cycle of length `2 d` give the exact girth. -/
theorem girth_eq_of_noShort {n d : ℕ} (h : NoShort n d)
    (hc : ∃ (a : Perm (Fin n)) (c : (P6 n).Walk a a), c.IsCycle ∧ c.length = 2 * d) :
    (P6 n).girth = 2 * d := by
  obtain ⟨a, c, hc, hl⟩ := hc
  have h1 : (P6 n).egirth ≤ ((2 * d : ℕ) : ℕ∞) := hl ▸ egirth_le_length hc
  have h2 := le_antisymm h1 (le_egirth_of_noShort h)
  rw [girth, h2, ENat.toNat_natCast]

/-! Part 4. A computation that the kernel can run, and its soundness. -/

/-- `seqN x k` is `k x`. It makes the kernel compute the number `x` before it goes on. -/
def seqN {α : Type} (x : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) x

theorem seqN_eq {α : Type} (x : ℕ) (k : ℕ → α) : seqN x k = k x := by
  cases x <;> rfl

/-- The number with the digits `l` in base `B`, lowest digit first. -/
def enc (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: l => x + B * enc B l

theorem enc_append (B : ℕ) (a b : List ℕ) :
    enc B (a ++ b) = enc B a + B ^ a.length * enc B b := by
  induction a with
  | nil => simp [enc]
  | cons x a ih =>
    simp only [List.cons_append, enc, ih, List.length_cons, pow_succ]
    ring

theorem enc_lt (B : ℕ) (a : List ℕ) (h : ∀ x ∈ a, x < B) : enc B a < B ^ a.length := by
  induction a with
  | nil => simp [enc]
  | cons x a ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    simp only [enc, List.length_cons, pow_succ]
    calc x + B * enc B a < B + B * enc B a := by omega
      _ = B * (enc B a + 1) := by ring
      _ ≤ B * B ^ a.length := Nat.mul_le_mul_left B h2
      _ = B ^ a.length * B := by ring

theorem enc_inj (B : ℕ) : ∀ a b : List ℕ, a.length = b.length → (∀ x ∈ a, x < B) →
    (∀ x ∈ b, x < B) → enc B a = enc B b → a = b
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | x :: a, y :: b, hl, ha, hb, h => by
    have hx := ha x (by simp)
    have hy := hb y (by simp)
    simp only [enc] at h
    have h1 := congrArg (fun t => t % B) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
    have h2 := congrArg (fun t => t / B) h
    have hB : 0 < B := by omega
    simp only [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy,
      Nat.zero_add] at h2
    rw [h1, enc_inj B a b (by simpa using hl) (fun t ht => ha t (by simp [ht]))
      (fun t ht => hb t (by simp [ht])) h2]

/-- The code of the arrangement after the reversal of the prefix of length `n - e`, from the code
`c` of the arrangement and the code `cr` of the reversed arrangement. -/
def flipC (B n e c cr : ℕ) : ℕ :=
  Nat.add (Nat.div cr (Nat.pow B e))
    (Nat.mul (Nat.pow B (Nat.sub n e)) (Nat.div c (Nat.pow B (Nat.sub n e))))

/-- The code of the reversed arrangement after the same reversal. -/
def flipR (B n e c cr : ℕ) : ℕ :=
  Nat.add (Nat.mod cr (Nat.pow B e)) (Nat.mul (Nat.pow B e) (Nat.mod c (Nat.pow B (Nat.sub n e))))

theorem flip_codes (B : ℕ) (hB : 0 < B) (a b : List ℕ) (ha : ∀ x ∈ a, x < B)
    (hb : ∀ x ∈ b, x < B) :
    flipC B (a.length + b.length) b.length (enc B (a ++ b)) (enc B (b.reverse ++ a.reverse)) =
        enc B (a.reverse ++ b) ∧
      flipR B (a.length + b.length) b.length (enc B (a ++ b)) (enc B (b.reverse ++ a.reverse)) =
        enc B (b.reverse ++ a) := by
  have ha' : ∀ x ∈ a.reverse, x < B := fun x hx => ha x (by simpa using hx)
  have hb' : ∀ x ∈ b.reverse, x < B := fun x hx => hb x (by simpa using hx)
  have la := enc_lt B a ha
  have lar := enc_lt B a.reverse ha'
  have lbr := enc_lt B b.reverse hb'
  rw [List.length_reverse] at lar lbr
  have pa : 0 < B ^ a.length := Nat.pow_pos hB
  have pb : 0 < B ^ b.length := Nat.pow_pos hB
  have e : a.length + b.length - b.length = a.length := by omega
  constructor
  · show enc B (b.reverse ++ a.reverse) / B ^ b.length +
      B ^ (a.length + b.length - b.length) * (enc B (a ++ b) / B ^ (a.length + b.length - b.length))
      = _
    simp only [e, enc_append, List.length_reverse]
    rw [Nat.add_mul_div_left _ _ pb, Nat.add_mul_div_left _ _ pa, Nat.div_eq_of_lt lbr,
      Nat.div_eq_of_lt la, Nat.zero_add, Nat.zero_add]
  · show enc B (b.reverse ++ a.reverse) % B ^ b.length +
      B ^ b.length * (enc B (a ++ b) % B ^ (a.length + b.length - b.length)) = _
    simp only [e, enc_append, List.length_reverse]
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lbr,
      Nat.mod_eq_of_lt la]

/-- The arrangement `p 0, p 1, ..., p (n - 1)` as a list of numbers. -/
def toL {n : ℕ} (p : Perm (Fin n)) : List ℕ := List.ofFn (fun j => ((p j : Fin n) : ℕ))

theorem toL_length {n : ℕ} (p : Perm (Fin n)) : (toL p).length = n := by
  simp [toL]

theorem toL_lt {n : ℕ} (p : Perm (Fin n)) : ∀ x ∈ toL p, x < n := by
  intro x hx
  simp only [toL, List.mem_ofFn] at hx
  obtain ⟨j, rfl⟩ := hx
  exact (p j).2

theorem toL_inj {n : ℕ} (p q : Perm (Fin n)) (h : toL p = toL q) : p = q := by
  have h1 := List.ofFn_injective h
  ext j
  exact congrFun h1 j

theorem toL_one (n : ℕ) : toL (1 : Perm (Fin n)) = List.range n := by
  apply List.ext_getElem
  · simp [toL]
  · intro j h1 h2
    simp [toL]

theorem toL_mul_gen (n x : ℕ) (hn : 3 ≤ n) (p : Perm (Fin n)) :
    toL (p * gen n x) = ((toL p).take (len n x)).reverse ++ (toL p).drop (len n x) := by
  have hlen : len n x ≤ n := by rw [len_eq]; omega
  apply List.ext_getElem
  · rw [List.length_append, List.length_reverse, List.length_take, List.length_drop, toL_length,
      toL_length]
    omega
  · intro j h1 h2
    have hj : j < n := by simpa [toL] using h1
    have hg : ((gen n x ⟨j, hj⟩ : Fin n) : ℕ) = revNat (len n x) j := gen_val n x ⟨j, hj⟩
    by_cases hlt : j < len n x
    · rw [List.getElem_append_left (by simp [toL]; omega)]
      simp only [toL, List.getElem_ofFn, Perm.coe_mul, Function.comp_apply, List.getElem_reverse,
        List.getElem_take, List.length_take, List.length_ofFn]
      congr 2
      apply Fin.ext
      rw [hg]
      simp only [revNat, if_pos hlt]
      omega
    · rw [List.getElem_append_right (by simp [toL]; omega)]
      simp only [toL, List.getElem_ofFn, Perm.coe_mul, Function.comp_apply, List.getElem_drop,
        List.length_reverse, List.length_take, List.length_ofFn]
      congr 2
      apply Fin.ext
      rw [hg]
      simp only [revNat, if_neg hlt]
      omega

/-- The code of a permutation: its arrangement read as a number in base `n`. -/
def code (n : ℕ) (p : Perm (Fin n)) : ℕ := enc n (toL p)

/-- The code of the reversed arrangement. -/
def codeR (n : ℕ) (p : Perm (Fin n)) : ℕ := enc n (toL p).reverse

theorem code_inj (n : ℕ) (p q : Perm (Fin n)) (h : code n p = code n q) : p = q :=
  toL_inj p q (enc_inj n _ _ (by rw [toL_length, toL_length]) (toL_lt p) (toL_lt q) h)

theorem code_mul_gen (n x : ℕ) (hn : 3 ≤ n) (p : Perm (Fin n)) :
    code n (p * gen n x) = flipC n n (off x) (code n p) (codeR n p) ∧
      codeR n (p * gen n x) = flipR n n (off x) (code n p) (codeR n p) := by
  have ho := off_le x
  have hl := toL_length p
  have h1 := flip_codes n (by omega) ((toL p).take (len n x)) ((toL p).drop (len n x))
    (fun t ht => toL_lt p t (List.mem_of_mem_take ht))
    (fun t ht => toL_lt p t (List.mem_of_mem_drop ht))
  have e1 : ((toL p).take (len n x)).length + ((toL p).drop (len n x)).length = n := by
    rw [List.length_take, List.length_drop, hl, len_eq]
    omega
  have e2 : ((toL p).drop (len n x)).length = off x := by
    rw [List.length_drop, hl, len_eq]
    omega
  rw [e1, e2, List.take_append_drop, ← List.reverse_append, List.take_append_drop] at h1
  unfold code codeR
  rw [toL_mul_gen n x hn p, List.reverse_append, List.reverse_reverse]
  exact ⟨h1.1.symm, h1.2.symm⟩

/-- One child in the search tree. -/
def child (B n : ℕ) (f : ℕ → ℕ → ℕ → List ℕ → List ℕ) (c cr x : ℕ) (acc : List ℕ) : List ℕ :=
  seqN (flipC B n (off x) c cr) (fun c' => seqN (flipR B n (off x) c cr) (fun cr' => f x c' cr' acc))

/-- The codes of the products of all reduced words of length at most `d` whose first letter is not
`last`, applied after the permutation with code `c` and reversed code `cr`. The code is doubled.
Words of length exactly `d` get the tag `1`, shorter words get the tag `0`. -/
def enumN (B n : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, c, _, acc => seqN (Nat.add (Nat.mul 2 c) 1) (fun t => t :: acc)
  | d + 1, last, c, cr, acc =>
    seqN (Nat.mul 2 c) (fun t => t ::
      (match last with
       | 0 => child B n (enumN B n d) c cr 1 (child B n (enumN B n d) c cr 2 acc)
       | 1 => child B n (enumN B n d) c cr 0 (child B n (enumN B n d) c cr 2 acc)
       | 2 => child B n (enumN B n d) c cr 0 (child B n (enumN B n d) c cr 1 acc)
       | _ => child B n (enumN B n d) c cr 0 (child B n (enumN B n d) c cr 1
          (child B n (enumN B n d) c cr 2 acc))))

/-- The letters that may follow the letter `last`. -/
def kids : ℕ → List ℕ
  | 0 => [1, 2]
  | 1 => [0, 2]
  | 2 => [0, 1]
  | _ => [0, 1, 2]

/-- The reduced words of length at most `d` whose first letter is not `last`. -/
def wordsLE : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | d + 1, last => [] :: (kids last).flatMap (fun x => (wordsLE d x).map (fun w => x :: w))

/-- The tagged code of the word `w` applied after `u`. -/
def tagc (n d : ℕ) (u : Perm (Fin n)) (w : List ℕ) : ℕ :=
  2 * code n (u * wprod n w) + (if w.length = d then 1 else 0)

theorem enum_spec (n : ℕ) (hn : 3 ≤ n) : ∀ (d last : ℕ) (u : Perm (Fin n)) (acc : List ℕ),
    enumN n n d last (code n u) (codeR n u) acc = (wordsLE d last).map (tagc n d u) ++ acc := by
  intro d
  induction d with
  | zero =>
    intro last u acc
    simp [enumN, seqN_eq, wordsLE, tagc, wprod_nil]
  | succ d ih =>
    intro last u acc
    have hch : ∀ x acc, child n n (enumN n n d) (code n u) (codeR n u) x acc =
        ((wordsLE d x).map (fun w => x :: w)).map (tagc n (d + 1) u) ++ acc := by
      intro x acc
      rw [child, seqN_eq, seqN_eq, ← (code_mul_gen n x hn u).1, ← (code_mul_gen n x hn u).2, ih,
        List.map_map]
      congr 1
      apply List.map_congr_left
      intro w _
      simp [tagc, wprod_cons, mul_assoc]
    have h0 : tagc n (d + 1) u [] = 2 * code n u := by simp [tagc, wprod_nil]
    rcases last with _ | _ | _ | last <;>
      simp [enumN, seqN_eq, hch, wordsLE, kids, h0]

theorem mem_kids (x last : ℕ) (hx : x < 3) (hne : x ≠ last) : x ∈ kids last := by
  rcases last with _ | _ | _ | last <;> interval_cases x <;> simp [kids] at hne ⊢

theorem mem_wordsLE : ∀ (d last : ℕ) (w : List ℕ), RedFrom last w → w.length ≤ d →
    w ∈ wordsLE d last
  | 0, _, [], _, _ => by simp [wordsLE]
  | 0, _, _ :: _, _, h => by simp at h
  | d + 1, _, [], _, _ => by simp [wordsLE]
  | d + 1, last, x :: w, ⟨h1, h2, h3⟩, h => by
    simp only [wordsLE, List.mem_cons, List.mem_flatMap, List.mem_map]
    right
    exact ⟨x, mem_kids x last h1 h2, w, mem_wordsLE d x w h3 (by simpa using h), rfl⟩

/-- Merge of two lists (`f` bounds the number of steps). -/
def merge : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | f + 1, x :: xs, y :: ys =>
    match Nat.blt y x with
    | true => y :: merge f (x :: xs) ys
    | false => x :: merge f xs (y :: ys)

theorem merge_perm : ∀ (f : ℕ) (xs ys : List ℕ), (merge f xs ys).Perm (xs ++ ys)
  | 0, xs, ys => by simp [merge]
  | _ + 1, [], ys => by simp [merge]
  | _ + 1, x :: xs, [] => by simp [merge]
  | f + 1, x :: xs, y :: ys => by
    simp only [merge]
    cases Nat.blt y x
    · exact (merge_perm f xs (y :: ys)).cons x
    · exact ((merge_perm f (x :: xs) ys).cons y).trans List.perm_middle.symm

def mergePairs (f : ℕ) : List (List ℕ) → List (List ℕ)
  | a :: b :: r => merge f a b :: mergePairs f r
  | [a] => [a]
  | [] => []

theorem mergePairs_perm (f : ℕ) : ∀ ls : List (List ℕ), (mergePairs f ls).flatten.Perm ls.flatten
  | [] => by simp [mergePairs]
  | [a] => by simp [mergePairs]
  | a :: b :: r => by
    simp only [mergePairs, List.flatten_cons]
    rw [← List.append_assoc]
    exact (merge_perm f a b).append (mergePairs_perm f r)

def mergeAll (f : ℕ) : ℕ → List (List ℕ) → List ℕ
  | 0, ls => ls.flatten
  | r + 1, ls => mergeAll f r (mergePairs f ls)

theorem mergeAll_perm (f : ℕ) : ∀ (r : ℕ) (ls : List (List ℕ)), (mergeAll f r ls).Perm ls.flatten
  | 0, ls => by simp [mergeAll]
  | r + 1, ls => (mergeAll_perm f r _).trans (mergePairs_perm f ls)

/-- Merge sort with `r` rounds. For every `f` and `r` the result is a rearrangement of `l`. -/
def msort (f r : ℕ) (l : List ℕ) : List ℕ := mergeAll f r (l.map (fun x => [x]))

theorem msort_perm (f r : ℕ) (l : List ℕ) : (msort f r l).Perm l := by
  have e : (l.map (fun x => [x])).flatten = l := by
    induction l with
    | nil => rfl
    | cons x l ih => simp [ih]
  have h := mergeAll_perm f r (l.map (fun x => [x]))
  rw [e] at h
  exact h

/-- The order test for tagged codes: codes increase, or two equal tagged codes have the tag `1`. -/
def chainS : List ℕ → Bool
  | x :: y :: r =>
    (Nat.blt (x / 2) (y / 2) || (Nat.beq x y && Nat.beq (x % 2) 1)) && chainS (y :: r)
  | _ => true

/-- Two tagged codes are compatible: the codes differ, or both words have length `d`. -/
def Compat (x y : ℕ) : Prop := x / 2 ≠ y / 2 ∨ (x = y ∧ x % 2 = 1)

theorem compat_symm (x y : ℕ) (h : Compat x y) : Compat y x := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (Ne.symm h)
  · exact Or.inr ⟨h1.symm, h1 ▸ h2⟩

/-- The relation that `chainS` tests on neighbours; it is transitive. -/
def Ord (x y : ℕ) : Prop := x / 2 < y / 2 ∨ (x = y ∧ x % 2 = 1)

theorem ord_trans (x y z : ℕ) (h1 : Ord x y) (h2 : Ord y z) : Ord x z := by
  unfold Ord at *
  omega

theorem chainS_sound : ∀ (l : List ℕ), chainS l = true → l.Pairwise Ord
  | [], _ => List.Pairwise.nil
  | [x], _ => by simp
  | x :: y :: r, h => by
    simp only [chainS, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
    obtain ⟨h1, h2⟩ := h
    have ih := chainS_sound (y :: r) h2
    have hxy : Ord x y := by
      rcases h1 with h1 | ⟨h3, h4⟩
      · exact Or.inl h1
      · exact Or.inr ⟨Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4⟩
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    have ih := List.pairwise_cons.mp ih
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hxy
    · exact ord_trans x y z hxy (ih.1 z hz)

theorem pairwise_compat_of_chainS (f r : ℕ) (l : List ℕ) (h : chainS (msort f r l) = true) :
    l.Pairwise Compat := by
  have h1 : (msort f r l).Pairwise Compat :=
    (chainS_sound _ h).imp (fun {x y} hxy => by
      rcases hxy with h | h
      · exact Or.inl (Nat.ne_of_lt h)
      · exact Or.inr h)
  exact ((msort_perm f r l).pairwise_iff (fun {x y} hxy => compat_symm x y hxy)).mp h1

/-- The test. `f` and `r` are bounds for the merge sort; the test is sound for every `f`, `r`. -/
def chk (n d f r : ℕ) : Bool :=
  seqN (enc n (List.range n)) (fun c => seqN (enc n (List.range n).reverse) (fun cr =>
    chainS (msort f r (enumN n n d 3 c cr []))))

theorem noShort_of_chk (n d f r : ℕ) (hn : 3 ≤ n) (h : chk n d f r = true) : NoShort n d := by
  rw [chk, seqN_eq, seqN_eq] at h
  have h1 := pairwise_compat_of_chainS f r _ h
  have e1 : enc n (List.range n) = code n 1 := by rw [code, toL_one]
  have e2 : enc n (List.range n).reverse = codeR n 1 := by rw [codeR, toL_one]
  rw [e1, e2, enum_spec n hn, List.append_nil, List.pairwise_map] at h1
  intro u v hu hv hlu hlv hprod
  by_contra hne
  have hmu := mem_wordsLE d 3 u hu hlu
  have hmv := mem_wordsLE d 3 v hv (by omega)
  have hsym : Std.Symm (fun a b : List ℕ => Compat (tagc n d 1 a) (tagc n d 1 b)) :=
    ⟨fun a b hab => compat_symm _ _ hab⟩
  have h2 := h1.forall hmu hmv hne
  simp only [tagc, one_mul, hprod] at h2
  have hdiv : ∀ (c : ℕ) (b : Prop) [Decidable b], (2 * c + if b then 1 else 0) / 2 = c := by
    intro c b _
    split_ifs <;> omega
  rcases h2 with h2 | ⟨h4, h3⟩
  · rw [hdiv, hdiv] at h2
    exact h2 rfl
  · rw [h4, if_neg (show ¬ v.length = d by omega)] at h3
    omega

/-! Part 5. From `n` to `n + 1`: delete a token that stays in the middle. -/

/-- The reversal of the first `i` entries of a list. -/
def flipL (i : ℕ) (l : List ℕ) : List ℕ := (l.take i).reverse ++ l.drop i

theorem toL_wprod_concat (n x : ℕ) (hn : 3 ≤ n) (w : List ℕ) :
    toL (wprod n (w ++ [x])) = flipL (n - off x) (toL (wprod n w)) := by
  rw [wprod_concat, toL_mul_gen n x hn, len_eq, flipL]

/-- The new name of a token after the token `T` is deleted. -/
def ren (T x : ℕ) : ℕ := if T < x then x - 1 else x

/-- Delete the token `T` from an arrangement and rename the larger tokens. -/
def del (T : ℕ) (l : List ℕ) : List ℕ := (l.filter (fun x => decide (x ≠ T))).map (ren T)

theorem del_split (T : ℕ) (A B : List ℕ) (hA : T ∉ A) (hB : T ∉ B) :
    del T (A ++ T :: B) = (A ++ B).map (ren T) := by
  have fA : A.filter (fun x => decide (x ≠ T)) = A :=
    List.filter_eq_self.mpr (fun x hx => decide_eq_true (fun h => hA (h ▸ hx)))
  have fB : B.filter (fun x => decide (x ≠ T)) = B :=
    List.filter_eq_self.mpr (fun x hx => decide_eq_true (fun h => hB (h ▸ hx)))
  rw [del, List.filter_append, List.filter_cons_of_neg (by simp), fA, fB]

theorem flipL_append (X Y : List ℕ) : flipL X.length (X ++ Y) = X.reverse ++ Y := by
  simp [flipL]

theorem flipL_split (T : ℕ) (A B1 B2 : List ℕ) :
    flipL (A.length + 1 + B1.length) (A ++ T :: (B1 ++ B2)) =
      B1.reverse ++ T :: (A.reverse ++ B2) := by
  have h : A ++ T :: (B1 ++ B2) = (A ++ T :: B1) ++ B2 := by simp
  have hl : A.length + 1 + B1.length = (A ++ T :: B1).length := by simp; omega
  rw [h, hl, flipL_append]
  simp

/-- The token `T` is in the arrangement `L` exactly once, with `a` entries before it and `b`
entries after it. -/
def Inv (T : ℕ) (L : List ℕ) (a b : ℕ) : Prop :=
  ∃ A B, L = A ++ T :: B ∧ A.length = a ∧ B.length = b ∧ T ∉ A ∧ T ∉ B

/-- A reversal of a prefix that contains `T` commutes with the deletion of `T`. -/
theorem inv_flip (T : ℕ) (L : List ℕ) (a b e : ℕ) (h : Inv T L a b) (he : e ≤ b) :
    Inv T (flipL (a + 1 + b - e) L) (b - e) (a + e) ∧
      del T (flipL (a + 1 + b - e) L) = flipL (a + b - e) (del T L) := by
  obtain ⟨A, B, rfl, rfl, rfl, hA, hB⟩ := h
  obtain ⟨B1, B2, rfl, h1, h2⟩ : ∃ B1 B2, B = B1 ++ B2 ∧ B1.length = B.length - e ∧
      B2.length = e :=
    ⟨B.take (B.length - e), B.drop (B.length - e), (List.take_append_drop _ _).symm,
      by rw [List.length_take]; omega, by rw [List.length_drop]; omega⟩
  have hB1 : T ∉ B1 := fun h => hB (List.mem_append_left _ h)
  have hB2 : T ∉ B2 := fun h => hB (List.mem_append_right _ h)
  have hl : (B1 ++ B2).length = B1.length + e := by rw [List.length_append, h2]
  have hi : A.length + 1 + (B1 ++ B2).length - e = A.length + 1 + B1.length := by omega
  have hi2 : A.length + (B1 ++ B2).length - e = ((A ++ B1).map (ren T)).length := by
    rw [List.length_map, hl, List.length_append]; omega
  have hA' : T ∉ A.reverse ++ B2 := by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact hA (List.mem_reverse.mp h)
    · exact hB2 h
  have hB1' : T ∉ B1.reverse := fun h => hB1 (List.mem_reverse.mp h)
  rw [hi, flipL_split]
  refine ⟨⟨B1.reverse, A.reverse ++ B2, rfl, by rw [List.length_reverse]; omega,
    by rw [List.length_append, List.length_reverse, h2], hB1', hA'⟩, ?_⟩
  rw [del_split T _ _ hB1' hA', del_split T _ _ hA hB, hi2]
  have h3 : (A ++ (B1 ++ B2)).map (ren T) = (A ++ B1).map (ren T) ++ B2.map (ren T) := by simp
  rw [h3, flipL_append]
  simp

/-- The bounds for the place of the deleted token after `k` reversals. -/
def J (k a b : ℕ) : Prop :=
  ∃ e, e ≤ 3 ∧ (k % 2 = 0 → 18 ≤ a + 3 * (k / 2) ∧ 18 ≤ b + 3 * (k / 2)) ∧
    (k % 2 = 1 → 18 ≤ a + e + 3 * (k / 2) ∧ 18 + e ≤ b + 3 * (k / 2))

theorem J_step (k a b e : ℕ) (h : J k a b) (hk : k ≤ 11) (he : e ≤ 3) :
    e ≤ b ∧ J (k + 1) (b - e) (a + e) := by
  obtain ⟨e0, h0, h1, h2⟩ := h
  rcases Nat.mod_two_eq_zero_or_one k with hp | hp
  · have := h1 hp
    exact ⟨by omega, e, he, fun h => by omega, fun h => by omega⟩
  · have := h2 hp
    exact ⟨by omega, e, he, fun h => by omega, fun h => by omega⟩

theorem range_split (T n : ℕ) (h : T ≤ n) :
    List.range (n + 1) = List.range' 0 T ++ T :: List.range' (T + 1) (n - T) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    rw [List.getElem_range, List.getElem_append]
    split
    · rw [List.getElem_range']; omega
    · rw [List.getElem_cons]
      split
      · simp at *; omega
      · rw [List.getElem_range']; simp at *; omega

theorem inv_range (T n : ℕ) (h : T ≤ n) : Inv T (List.range (n + 1)) T (n - T) :=
  ⟨List.range' 0 T, List.range' (T + 1) (n - T), range_split T n h, by simp, by simp,
    by simp, by simp⟩

theorem del_range (T n : ℕ) (h : T ≤ n) : del T (List.range (n + 1)) = List.range n := by
  rw [range_split T n h, del_split T _ _ (by simp) (by simp)]
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_append, List.getElem_range, List.getElem_range',
      List.length_range', ren]
    split <;> split <;> omega

/-- For `n ≥ 36` the token `18` stays in every reversed prefix for 12 reversals, so its deletion
turns the arrangement for `n + 1` into the arrangement for `n`. -/
theorem del_wprod (n : ℕ) (hn : 36 ≤ n) : ∀ w : List ℕ, w.length ≤ 12 →
    ∃ a b, J w.length a b ∧ a + 1 + b = n + 1 ∧ Inv 18 (toL (wprod (n + 1) w)) a b ∧
      del 18 (toL (wprod (n + 1) w)) = toL (wprod n w) := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨18, n - 18, ⟨0, by omega, fun _ => by simp only [List.length_nil]; omega,
      fun h => by simp at h⟩, by omega, ?_, ?_⟩
    · rw [wprod_nil, toL_one]
      exact inv_range 18 n (by omega)
    · rw [wprod_nil, wprod_nil, toL_one, toL_one]
      exact del_range 18 n (by omega)
  | append_singleton w x ih =>
    intro hl
    rw [List.length_append, List.length_singleton] at hl
    obtain ⟨a, b, hJ, hab, hI, hd⟩ := ih (by omega)
    obtain ⟨he, hJ'⟩ := J_step _ a b (off x) hJ (by omega) (off_le x)
    have hf := inv_flip 18 _ a b (off x) hI he
    have e1 : n + 1 - off x = a + 1 + b - off x := by omega
    have e2 : n - off x = a + b - off x := by omega
    rw [toL_wprod_concat (n + 1) x (by omega), toL_wprod_concat n x (by omega), e1, e2, ← hd,
      List.length_append, List.length_singleton]
    exact ⟨b - off x, a + off x, hJ', by omega, hf.1, hf.2⟩

theorem noShort_succ (n : ℕ) (hn : 36 ≤ n) (h : NoShort n 12) : NoShort (n + 1) 12 := by
  intro u v hu hv hlu hlv hprod
  obtain ⟨_, _, _, _, _, h1⟩ := del_wprod n hn u hlu
  obtain ⟨_, _, _, _, _, h2⟩ := del_wprod n hn v (by omega)
  exact h u v hu hv hlu hlv (toL_inj _ _ (by rw [← h1, ← h2, hprod]))

/-! Part 6. The kernel checks for `n = 16, ..., 36` and the girth for all `n ≥ 16`. -/

theorem chk_16 : chk 16 12 20000 16 = true := by decide +kernel
theorem chk_17 : chk 17 12 20000 16 = true := by decide +kernel
theorem chk_18 : chk 18 12 20000 16 = true := by decide +kernel
theorem chk_19 : chk 19 12 20000 16 = true := by decide +kernel
theorem chk_20 : chk 20 12 20000 16 = true := by decide +kernel
theorem chk_21 : chk 21 12 20000 16 = true := by decide +kernel
theorem chk_22 : chk 22 12 20000 16 = true := by decide +kernel
theorem chk_23 : chk 23 12 20000 16 = true := by decide +kernel
theorem chk_24 : chk 24 12 20000 16 = true := by decide +kernel
theorem chk_25 : chk 25 12 20000 16 = true := by decide +kernel
theorem chk_26 : chk 26 12 20000 16 = true := by decide +kernel
theorem chk_27 : chk 27 12 20000 16 = true := by decide +kernel
theorem chk_28 : chk 28 12 20000 16 = true := by decide +kernel
theorem chk_29 : chk 29 12 20000 16 = true := by decide +kernel
theorem chk_30 : chk 30 12 20000 16 = true := by decide +kernel
theorem chk_31 : chk 31 12 20000 16 = true := by decide +kernel
theorem chk_32 : chk 32 12 20000 16 = true := by decide +kernel
theorem chk_33 : chk 33 12 20000 16 = true := by decide +kernel
theorem chk_34 : chk 34 12 20000 16 = true := by decide +kernel
theorem chk_35 : chk 35 12 20000 16 = true := by decide +kernel
theorem chk_36 : chk 36 12 20000 16 = true := by decide +kernel

theorem noShort_small (n : ℕ) (h1 : 16 ≤ n) (h2 : n ≤ 36) : NoShort n 12 := by
  interval_cases n
  · exact noShort_of_chk 16 12 _ _ (by omega) chk_16
  · exact noShort_of_chk 17 12 _ _ (by omega) chk_17
  · exact noShort_of_chk 18 12 _ _ (by omega) chk_18
  · exact noShort_of_chk 19 12 _ _ (by omega) chk_19
  · exact noShort_of_chk 20 12 _ _ (by omega) chk_20
  · exact noShort_of_chk 21 12 _ _ (by omega) chk_21
  · exact noShort_of_chk 22 12 _ _ (by omega) chk_22
  · exact noShort_of_chk 23 12 _ _ (by omega) chk_23
  · exact noShort_of_chk 24 12 _ _ (by omega) chk_24
  · exact noShort_of_chk 25 12 _ _ (by omega) chk_25
  · exact noShort_of_chk 26 12 _ _ (by omega) chk_26
  · exact noShort_of_chk 27 12 _ _ (by omega) chk_27
  · exact noShort_of_chk 28 12 _ _ (by omega) chk_28
  · exact noShort_of_chk 29 12 _ _ (by omega) chk_29
  · exact noShort_of_chk 30 12 _ _ (by omega) chk_30
  · exact noShort_of_chk 31 12 _ _ (by omega) chk_31
  · exact noShort_of_chk 32 12 _ _ (by omega) chk_32
  · exact noShort_of_chk 33 12 _ _ (by omega) chk_33
  · exact noShort_of_chk 34 12 _ _ (by omega) chk_34
  · exact noShort_of_chk 35 12 _ _ (by omega) chk_35
  · exact noShort_of_chk 36 12 _ _ (by omega) chk_36

theorem noShort_twelve (n : ℕ) (hn : 16 ≤ n) : NoShort n 12 := by
  rcases le_or_gt n 36 with h | h
  · exact noShort_small n hn h
  · exact Nat.le_induction (noShort_small 36 (by omega) le_rfl)
      (fun m hm ih => noShort_succ m hm ih) n (by omega)

/-- The girth of the cubic pancake graph `P_n^6` is 24 for all `n ≥ 16`. -/
theorem girth_eq_24 (n : ℕ) (hn : 16 ≤ n) : (P6 n).girth = 24 :=
  girth_eq_of_noShort (noShort_twelve n hn) ⟨1, exists_cycle_24 n (by omega)⟩

/-! Part 7. The small cases `n = 5, ..., 15`. -/

/-- The codes of the products of the prefixes of the word `w`. -/
def run (n : ℕ) : List ℕ → ℕ → ℕ → List ℕ
  | [], c, _ => [c]
  | x :: w, c, cr => c :: run n w (flipC n n (off x) c cr) (flipR n n (off x) c cr)

theorem run_spec (n : ℕ) (hn : 3 ≤ n) : ∀ (w : List ℕ) (u : Perm (Fin n)),
    run n w (code n u) (codeR n u) =
      (List.range (w.length + 1)).map (fun k => code n (u * wprod n (w.take k)))
  | [], u => by simp [run, wprod_nil]
  | x :: w, u => by
    rw [run, ← (code_mul_gen n x hn u).1, ← (code_mul_gen n x hn u).2, run_spec n hn w,
      List.length_cons, List.range_succ_eq_map (n := w.length + 1), List.map_cons, List.map_map]
    simp [wprod_nil, wprod_cons, mul_assoc]

/-- A word with product `1` whose proper prefixes have different products gives a cycle. -/
theorem exists_cycle_of_word (n : ℕ) (hn : 5 ≤ n) (w : List ℕ) (hm : 3 ≤ w.length)
    (h1 : ((run n w (enc n (List.range n)) (enc n (List.range n).reverse)).take w.length).Nodup)
    (h2 : (run n w (enc n (List.range n)) (enc n (List.range n).reverse))[w.length]? =
      some (enc n (List.range n))) :
    ∃ c : (P6 n).Walk 1 1, c.IsCycle ∧ c.length = w.length := by
  have e1 : enc n (List.range n) = code n 1 := by rw [code, toL_one]
  have e2 : enc n (List.range n).reverse = codeR n 1 := by rw [codeR, toL_one]
  rw [e1, e2, run_spec n (by omega)] at h1 h2
  simp only [one_mul] at h1 h2
  rw [← List.map_take, List.take_range, min_eq_left (Nat.le_succ _)] at h1
  have hinj := List.inj_on_of_nodup_map h1
  have hclose : wprod n (w.take w.length) = wprod n (w.take 0) := by
    rw [List.getElem?_map, List.getElem?_range (Nat.lt_succ_self _)] at h2
    simp only [Option.map_some, Option.some.injEq] at h2
    rw [List.take_zero, wprod_nil]
    exact code_inj n _ _ h2
  exact exists_cycle_of_seq (P6 n) (fun k => wprod n (w.take k)) w.length hm
    (fun k hk => by
      have : w.take (k + 1) = w.take k ++ [w[k]] := by simp
      rw [this, wprod_concat]
      exact adj_mul_gen hn _ _)
    hclose
    (fun a b hab hb h => by
      have := hinj (List.mem_range.mpr (by omega)) (List.mem_range.mpr hb) (congrArg (code n) h)
      omega)

theorem chk_5 : chk 5 3 20000 16 = true := by decide +kernel

theorem girth_5 : (P6 5).girth = 6 :=
  girth_eq_of_noShort (noShort_of_chk 5 3 _ _ (by omega) chk_5)
    ⟨1, exists_cycle_of_word 5 (by omega) [0, 1, 0, 1, 0, 1] (by decide) (by decide +kernel)
      (by decide +kernel)⟩

theorem chk_6 : chk 6 4 20000 16 = true := by decide +kernel

theorem girth_6 : (P6 6).girth = 8 :=
  girth_eq_of_noShort (noShort_of_chk 6 4 _ _ (by omega) chk_6)
    ⟨1, exists_cycle_of_word 6 (by omega) [0, 1, 0, 1, 0, 1, 0, 1] (by decide) (by decide +kernel)
      (by decide +kernel)⟩

theorem chk_7 : chk 7 5 20000 16 = true := by decide +kernel

theorem girth_7 : (P6 7).girth = 10 :=
  girth_eq_of_noShort (noShort_of_chk 7 5 _ _ (by omega) chk_7)
    ⟨1, exists_cycle_of_word 7 (by omega) [0, 1, 0, 1, 0, 1, 0, 1, 0, 1] (by decide) (by decide +kernel)
      (by decide +kernel)⟩

theorem chk_8 : chk 8 6 20000 16 = true := by decide +kernel

theorem girth_8 : (P6 8).girth = 12 :=
  girth_eq_of_noShort (noShort_of_chk 8 6 _ _ (by omega) chk_8)
    ⟨1, exists_cycle_of_word 8 (by omega) [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] (by decide) (by decide +kernel)
      (by decide +kernel)⟩

theorem chk_9 : chk 9 6 20000 16 = true := by decide +kernel

theorem girth_9 : (P6 9).girth = 12 :=
  girth_eq_of_noShort (noShort_of_chk 9 6 _ _ (by omega) chk_9)
    ⟨1, exists_cycle_of_word 9 (by omega) [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2] (by decide) (by decide +kernel)
      (by decide +kernel)⟩

theorem chk_10 : chk 10 8 20000 16 = true := by decide +kernel

theorem girth_10 : (P6 10).girth = 16 :=
  girth_eq_of_noShort (noShort_of_chk 10 8 _ _ (by omega) chk_10)
    ⟨1, exists_cycle_of_word 10 (by omega) [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] (by decide) (by decide +kernel)
      (by decide +kernel)⟩

theorem chk_11 : chk 11 8 20000 16 = true := by decide +kernel

theorem girth_11 : (P6 11).girth = 16 :=
  girth_eq_of_noShort (noShort_of_chk 11 8 _ _ (by omega) chk_11)
    ⟨1, exists_cycle_of_word 11 (by omega) [1, 2, 0, 2, 0, 2, 0, 2, 1, 2, 0, 2, 0, 2, 0, 2] (by decide) (by decide +kernel)
      (by decide +kernel)⟩

theorem chk_12 : chk 12 8 20000 16 = true := by decide +kernel

theorem girth_12 : (P6 12).girth = 16 :=
  girth_eq_of_noShort (noShort_of_chk 12 8 _ _ (by omega) chk_12)
    ⟨1, exists_cycle_of_word 12 (by omega) [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2] (by decide) (by decide +kernel)
      (by decide +kernel)⟩

theorem chk_13 : chk 13 10 20000 16 = true := by decide +kernel

theorem girth_13 : (P6 13).girth = 20 :=
  girth_eq_of_noShort (noShort_of_chk 13 10 _ _ (by omega) chk_13)
    ⟨1, exists_cycle_of_word 13 (by omega) [1, 2, 1, 2, 0, 2, 0, 2, 0, 2, 1, 2, 1, 2, 0, 2, 0, 2, 0, 2] (by decide) (by decide +kernel)
      (by decide +kernel)⟩

theorem chk_14 : chk 14 10 20000 16 = true := by decide +kernel

theorem girth_14 : (P6 14).girth = 20 :=
  girth_eq_of_noShort (noShort_of_chk 14 10 _ _ (by omega) chk_14)
    ⟨1, exists_cycle_of_word 14 (by omega) [1, 2, 0, 2, 0, 2, 0, 2, 0, 2, 1, 2, 0, 2, 0, 2, 0, 2, 0, 2] (by decide) (by decide +kernel)
      (by decide +kernel)⟩

theorem chk_15 : chk 15 10 20000 16 = true := by decide +kernel

theorem girth_15 : (P6 15).girth = 20 :=
  girth_eq_of_noShort (noShort_of_chk 15 10 _ _ (by omega) chk_15)
    ⟨1, exists_cycle_of_word 15 (by omega) [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2] (by decide) (by decide +kernel)
      (by decide +kernel)⟩

/-- The girth of `P_n^6` for `5 ≤ n`: the printed table up to `n = 18`, then always `24`. -/
def girthValue (n : ℕ) : ℕ :=
  if 16 ≤ n then 24 else
    match n with
    | 5 => 6
    | 6 => 8
    | 7 => 10
    | 8 => 12
    | 9 => 12
    | 10 => 16
    | 11 => 16
    | 12 => 16
    | 13 => 20
    | 14 => 20
    | 15 => 20
    | _ => 0

/-- The girth of the cubic pancake graph `P_n^6` for every `n ≥ 5`. -/
theorem girth_P6 (n : ℕ) (hn : 5 ≤ n) : (P6 n).girth = girthValue n := by
  rcases Nat.lt_or_ge n 16 with h | h
  · interval_cases n
    · rw [girth_5]; rfl
    · rw [girth_6]; rfl
    · rw [girth_7]; rfl
    · rw [girth_8]; rfl
    · rw [girth_9]; rfl
    · rw [girth_10]; rfl
    · rw [girth_11]; rfl
    · rw [girth_12]; rfl
    · rw [girth_13]; rfl
    · rw [girth_14]; rfl
    · rw [girth_15]; rfl
  · have e : girthValue n = 24 := by
      unfold girthValue
      exact if_pos h
    rw [girth_eq_24 n h, e]

end CubicPancakeGirth
