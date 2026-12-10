import Mathlib

/-!
Trotignon's conjecture on self-complementary graphs is false

Source. N. Trotignon, On the structure of self-complementary graphs, arXiv:1308.6139
(v1 is the only version, posted 2013-08-28; the LaTeX is dated 2005-04-06). Extended abstract:
Electron. Notes Discrete Math. 22 (2005) 79-82, doi 10.1016/j.endm.2005.06.014.

Conjecture 3.2 (verbatim, arXiv v1, Section 3, A theorem and a conjecture):
  Let G be an sc-graph on 4k vertices. Then either:
  - G contains a C_5 as an induced subgraph;
  - G contains a skew partition;
  - G contains a symmetric partition.

Definitions used by the paper (verbatim):
- A graph is said to be self-complementary if G is isomorphic to its complement.
  An antimorphism is a bijection tau with {a,b} in E iff {tau a, tau b} not in E.
  Graphs are simple, undirected, loopless and finite.
- Symmetric partition: a partition (A,B,C,D) of V(G) such that each of A,B,C,D is non-empty,
  there are no edges between A,D, no edges between B,C, every possible edges between A,B,
  and every possible edges between C,D.
- Skew partition: a partition (A,B,C,D) of V(G) such that each of A,B,C,D is non-empty,
  there are no edges between A,B and every possible edges between C,D.

Cao, Chen and Wang (arXiv 2312.10413, LATIN 2024) state the conjecture without the 4k
restriction: every C_5-free self-complementary graph admits a diamond partition (= skew
partition) or a rectangle partition (= symmetric partition).

Setting. Graphs are Mathlib `SimpleGraph`s. A partition into four labelled non-empty parts
A, B, C, D is encoded as a surjection `p : V → Fin 4` (the parts are the fibres over 0, 1, 2, 3).

Results.
- `G16` is a graph on `Fin 16` given by adjacency bitmasks; `sigma16 = (0 1 ... 7)(8 9 ... 15)`
  is an antimorphism of it, so it is self-complementary (`G16_isSelfComplementary`).
- `G16` has no induced 5-cycle, no skew partition and no symmetric partition.
- `G16_counterexample` (all four properties together), `not_conjecture : ¬ Conjecture` (take
  k = 4) and `not_conjectureCCW : ¬ ConjectureCCW`.
- Faithfulness lemmas, for arbitrary graphs: `isSelfComplementary_iff` (the antimorphism form
  is equivalent to `Nonempty (G ≃g Gᶜ)`) and `hasSkewPartition_iff` (Chvatal's form of skew
  partitions: some X, with X and its complement non-empty, has `G[X]` disconnected and the
  complement of `G` disconnected on the rest).

Method. The finite checks are Boolean programs on bitmasks of `Fin 16`, evaluated by the kernel
(`decide +kernel`), together with soundness lemmas proved here.
- Skew partitions: for each set X of vertices (a 16-bit mask), the program checks that X is
  empty or everything, or that G restricted to X is connected, or that the complement of G
  restricted to the rest is connected (a closure from one vertex fills the whole set).
  A skew partition (A,B,C,D) with X = A ∪ B makes both closures stay inside one part.
- Symmetric partitions: for each X (taken as A ∪ C), with Y the rest and x0 a vertex of X,
  M = N(x0) ∩ Y must be B or D; the program checks that some x in X has N(x) ∩ Y outside
  {M, Y \ M}, or that all of them have N(x) ∩ Y = M, or that M is empty or all of Y.
- Induced 5-cycles: a nested loop over induced paths a-b-c-d-e closing up to a 5-cycle.
-/

namespace Trotignon

open SimpleGraph

variable {V : Type*}

-- BEGIN GROUP A

/-- `G` is self-complementary: some bijection `σ` of the vertex set is an antimorphism, i.e.
for distinct `u, v`, `u ~ v` iff `σ u` and `σ v` are not adjacent. -/
def IsSelfComplementary (G : SimpleGraph V) : Prop :=
  ∃ σ : V ≃ V, ∀ u v : V, u ≠ v → (G.Adj u v ↔ ¬ G.Adj (σ u) (σ v))

/-- Self-complementary in the sense above is the same as being isomorphic to the complement. -/
theorem isSelfComplementary_iff (G : SimpleGraph V) :
    IsSelfComplementary G ↔ Nonempty (G ≃g Gᶜ) := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨{ toEquiv := σ, map_rel_iff' := ?_ }⟩
    intro u v
    rw [compl_adj]
    by_cases h : u = v
    · subst h
      simp
    · rw [hσ u v h]
      have : σ u ≠ σ v := σ.injective.ne h
      tauto
  · rintro ⟨f⟩
    refine ⟨f.toEquiv, fun u v h => ?_⟩
    have h1 := f.map_adj_iff (v := u) (w := v)
    rw [compl_adj] at h1
    have h2 : f u ≠ f v := f.injective.ne h
    rw [← h1]
    show f u ≠ f v ∧ ¬G.Adj (f u) (f v) ↔ ¬G.Adj (f u) (f v)
    tauto

/-- `G` has an induced 5-cycle: five distinct vertices `x 0, ..., x 4` such that `x i ~ x j`
exactly when `i` and `j` are cyclically consecutive modulo 5. -/
def HasInducedC5 (G : SimpleGraph V) : Prop :=
  ∃ x : Fin 5 → V, Function.Injective x ∧
    ∀ i j : Fin 5, G.Adj (x i) (x j) ↔ (j = i + 1 ∨ i = j + 1)

/-- `G` has a skew partition: a partition of the vertex set into four non-empty parts
`A, B, C, D` (the fibres of `p` over `0, 1, 2, 3`) with no edge between `A` and `B` and every
possible edge between `C` and `D`. -/
def HasSkewPartition (G : SimpleGraph V) : Prop :=
  ∃ p : V → Fin 4, Function.Surjective p ∧
    (∀ u v, p u = 0 → p v = 1 → ¬ G.Adj u v) ∧
    (∀ u v, p u = 2 → p v = 3 → G.Adj u v)

/-- `G` has a symmetric partition: a partition of the vertex set into four non-empty parts
`A, B, C, D` (the fibres of `p` over `0, 1, 2, 3`) with no edges between `A` and `D`, no edges
between `B` and `C`, every possible edge between `A` and `B`, and every possible edge between
`C` and `D`. -/
def HasSymmetricPartition (G : SimpleGraph V) : Prop :=
  ∃ p : V → Fin 4, Function.Surjective p ∧
    (∀ u v, p u = 0 → p v = 3 → ¬ G.Adj u v) ∧
    (∀ u v, p u = 1 → p v = 2 → ¬ G.Adj u v) ∧
    (∀ u v, p u = 0 → p v = 1 → G.Adj u v) ∧
    (∀ u v, p u = 2 → p v = 3 → G.Adj u v)

/-- Trotignon's Conjecture 3.2 (arXiv 1308.6139; ENDM 22 (2005) 79-82): every self-complementary
graph on `4k` vertices, `k ≥ 1`, has an induced `C_5`, a skew partition or a symmetric partition.
(For `k = 0` the empty graph would be a trivial counterexample, so `k ≥ 1` is required; the paper
works with `k ≥ 1`.) -/
def Conjecture : Prop :=
  ∀ k : ℕ, 0 < k → ∀ G : SimpleGraph (Fin (4 * k)), IsSelfComplementary G →
    HasInducedC5 G ∨ HasSkewPartition G ∨ HasSymmetricPartition G

/-- The form stated by Cao, Chen and Wang (arXiv 2312.10413), without the `4k` restriction:
every `C_5`-free self-complementary graph has a skew (diamond) or a symmetric (rectangle)
partition. Graphs with at most one vertex are excluded (they would be trivial counterexamples;
no self-complementary graph has 2 or 3 vertices). This form already fails at 9 vertices (the
Paley graph on 9 vertices, a computer check, not part of this file), so `not_conjectureCCW` is
recorded only for completeness; the new point is the `4k` form. -/
def ConjectureCCW : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n), IsSelfComplementary G → ¬ HasInducedC5 G →
    HasSkewPartition G ∨ HasSymmetricPartition G

-- END GROUP A

-- BEGIN GROUP B

/-- Adjacency rows of the counterexample: bit `v` of `rows u` is `1` iff `u ~ v`. -/
def rows : Fin 16 → ℕ := ![3934, 57665, 15481, 34565, 61669, 7700, 50071, 30800,
  41035, 48233, 33325, 62117, 2740, 52118, 10450, 12122]

/-- The counterexample: a graph on 16 vertices with 60 edges. -/
def G16 : SimpleGraph (Fin 16) where
  Adj u v := (rows u).testBit v.val = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G16.Adj := fun u v =>
  inferInstanceAs (Decidable ((rows u).testBit v.val = true))

/-- The antimorphism `σ = (0 1 2 3 4 5 6 7)(8 9 10 11 12 13 14 15)`. -/
def sigma16 : Fin 16 ≃ Fin 16 where
  toFun := ![1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8]
  invFun := ![7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

/-- `sigma16` is the permutation `(0 1 ... 7)(8 9 ... 15)`. -/
theorem sigma16_apply (i : Fin 16) :
    (sigma16 i).val = if i.val < 8 then (i.val + 1) % 8 else 8 + (i.val - 8 + 1) % 8 := by
  revert i
  decide

/-- `sigma16` maps `G16` onto its complement. -/
theorem G16_antimorphism (u v : Fin 16) (h : u ≠ v) :
    G16.Adj u v ↔ ¬ G16.Adj (sigma16 u) (sigma16 v) := by
  revert u v
  decide

/-- `G16` is self-complementary, via `sigma16`. -/
theorem G16_isSelfComplementary : IsSelfComplementary G16 := by
  exact ⟨sigma16, G16_antimorphism⟩

-- END GROUP B

-- BEGIN GROUP C

/-- Bit `v` of `t`, written with kernel-accelerated operations. -/
def bit (t v : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight t v) 1) 1

theorem bit_eq (t v : ℕ) : bit t v = t.testBit v := by
  have h1 : Nat.land (Nat.shiftRight t v) 1 = t / 2 ^ v % 2 := by
    show (t >>> v) &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  unfold bit
  rw [h1, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (t / 2 ^ v) with h | h <;> rw [h] <;> rfl

theorem testBit_lor' (a b i : ℕ) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  exact Nat.testBit_or a b i

theorem testBit_land' (a b i : ℕ) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  exact Nat.testBit_and a b i

theorem testBit_xor' (a b i : ℕ) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := by
  exact Nat.testBit_xor a b i

theorem testBit_one_shiftLeft (v i : ℕ) : (Nat.shiftLeft 1 v).testBit i = decide (v = i) := by
  show (1 <<< v).testBit i = _
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem testBit_65535 (i : ℕ) : (65535 : ℕ).testBit i = decide (i < 16) := by
  have h : (65535 : ℕ) = 2 ^ 16 - 1 := by norm_num
  rw [h, Nat.testBit_two_pow_sub_one]

/-- Lookup table: the 4-bit field number `2 ^ i % 19` holds `i`, for `i < 16`. -/
def idxTab : ℕ := 45539777865417620640000

/-- The index of the lowest set bit of `t` (for `0 < t < 2 ^ 16`); only used as a guess,
every use is guarded by `bit`. -/
def lowIdx (t : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight idxTab (Nat.mul 4 (Nat.mod (Nat.land t (Nat.xor t (Nat.sub t 1))) 19)))
    15

/-- Closure search inside the vertex set `S`, with neighbourhood function `f`: `todo` is the
queue and `vis` the set reached so far; `k` is fuel. -/
def bfs (f : ℕ → ℕ) (S : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, vis => vis
  | k+1, todo, vis =>
    cond (Nat.beq todo 0 || Nat.beq vis S) vis
      (cond (bit todo (lowIdx todo))
        (bfs f S k (Nat.lor (Nat.xor todo (Nat.shiftLeft 1 (lowIdx todo)))
            (Nat.land (f (lowIdx todo)) (Nat.xor S vis)))
          (Nat.lor vis (Nat.land (f (lowIdx todo)) (Nat.xor S vis))))
        vis)

/-- Every set reached by `bfs` from a start inside an `f`-closed (within `S`) region `P`
stays inside `P`. -/
theorem bfs_sound (f : ℕ → ℕ) (S : ℕ) (P : ℕ → Prop)
    (hP : ∀ v w, P v → S.testBit w = true → (f v).testBit w = true → P w) :
    ∀ k todo vis, (∀ i, todo.testBit i = true → P i) → (∀ i, vis.testBit i = true → P i) →
      ∀ i, (bfs f S k todo vis).testBit i = true → P i := by
  intro k
  induction k with
  | zero => intro todo vis _ hv i h; exact hv i h
  | succ k ih =>
    intro todo vis ht hv i h
    simp only [bfs] at h
    cases h1 : (Nat.beq todo 0 || Nat.beq vis S)
    · rw [h1] at h
      simp only [cond_false] at h
      cases h2 : bit todo (lowIdx todo)
      · rw [h2] at h
        exact hv i h
      · rw [h2] at h
        simp only [cond_true] at h
        rw [bit_eq] at h2
        have hvP : P (lowIdx todo) := ht _ h2
        have hnew : ∀ j, (Nat.land (f (lowIdx todo)) (Nat.xor S vis)).testBit j = true → P j := by
          intro j hj
          rw [testBit_land', testBit_xor', Bool.and_eq_true] at hj
          cases hS : S.testBit j
          · rw [hS] at hj
            simp only [Bool.false_xor] at hj
            exact hv j hj.2
          · exact hP _ j hvP hS hj.1
        refine ih _ _ ?_ ?_ i h
        · intro j hj
          rw [testBit_lor', testBit_xor', testBit_one_shiftLeft, Bool.or_eq_true] at hj
          rcases hj with hj | hj
          · by_cases hjv : lowIdx todo = j
            · exact hjv ▸ hvP
            · rw [decide_eq_false hjv, Bool.xor_false] at hj
              exact ht j hj
          · exact hnew j hj
        · intro j hj
          rw [testBit_lor', Bool.or_eq_true] at hj
          rcases hj with hj | hj
          · exact hv j hj
          · exact hnew j hj
    · rw [h1] at h
      exact hv i h

/-- `conn f S`: the closure from one vertex of `S` fills `S` (connectivity certificate). -/
def conn (f : ℕ → ℕ) (S : ℕ) : Bool :=
  bit S (lowIdx S) &&
    Nat.beq (bfs f S 16 (Nat.shiftLeft 1 (lowIdx S)) (Nat.shiftLeft 1 (lowIdx S))) S

/-- If the vertices of `S` carry labels `g`, `f`-neighbours inside `S` have equal labels, and
two vertices of `S` have different labels, then `conn f S` fails. -/
theorem conn_false (f : ℕ → ℕ) (S : ℕ) (g : ℕ → ℕ)
    (hcl : ∀ v w, S.testBit v = true → S.testBit w = true → (f v).testBit w = true → g v = g w)
    (a b : ℕ) (ha : S.testBit a = true) (hb : S.testBit b = true) (hab : g a ≠ g b) :
    conn f S = false := by
  unfold conn
  cases hb0 : bit S (lowIdx S)
  · rfl
  · simp only [Bool.true_and]
    cases he : Nat.beq (bfs f S 16 (Nat.shiftLeft 1 (lowIdx S)) (Nat.shiftLeft 1 (lowIdx S))) S
    · rfl
    · exfalso
      have he' := Nat.eq_of_beq_eq_true he
      rw [bit_eq] at hb0
      have hstart : ∀ i, (Nat.shiftLeft 1 (lowIdx S)).testBit i = true →
          S.testBit i = true ∧ g i = g (lowIdx S) := by
        intro i hi
        rw [testBit_one_shiftLeft] at hi
        have := of_decide_eq_true hi
        subst this
        exact ⟨hb0, rfl⟩
      have key := bfs_sound f S (fun i => S.testBit i = true ∧ g i = g (lowIdx S))
        (fun v w hv hw hf => ⟨hw, (hcl v w hv.1 hw hf).symm.trans hv.2⟩) 16 _ _ hstart hstart
      rw [he'] at key
      exact hab ((key a ha).2.trans (key b hb).2.symm)

/-- `allB q k s`: every set bit `i` of `s` satisfies `q i` (fuel `k`). -/
def allB (q : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, s => Nat.beq s 0
  | k+1, s => Nat.beq s 0 ||
      (bit s (lowIdx s) && q (lowIdx s) && allB q k (Nat.xor s (Nat.shiftLeft 1 (lowIdx s))))

theorem allB_sound (q : ℕ → Bool) :
    ∀ k s, allB q k s = true → ∀ i, s.testBit i = true → q i = true := by
  intro k
  induction k with
  | zero =>
    intro s h i hi
    simp only [allB] at h
    have := Nat.eq_of_beq_eq_true h
    subst this
    simp at hi
  | succ k ih =>
    intro s h i hi
    simp only [allB, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨h1, h2⟩, h3⟩
    · have := Nat.eq_of_beq_eq_true h
      subst this
      simp at hi
    · by_cases hiv : lowIdx s = i
      · exact hiv ▸ h2
      · apply ih _ h3 i
        rw [testBit_xor', testBit_one_shiftLeft, decide_eq_false hiv, Bool.xor_false]
        exact hi

/-- `anyB q k s`: some set bit `i` of `s` satisfies `q i` (fuel `k`). -/
def anyB (q : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, s => !(Nat.beq s 0) && bit s (lowIdx s) &&
      (q (lowIdx s) || anyB q k (Nat.xor s (Nat.shiftLeft 1 (lowIdx s))))

theorem anyB_sound (q : ℕ → Bool) :
    ∀ k s, anyB q k s = true → ∃ i, s.testBit i = true ∧ q i = true := by
  intro k
  induction k with
  | zero => intro s h; simp [anyB] at h
  | succ k ih =>
    intro s h
    simp only [anyB, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨_, h1⟩, h2 | h2⟩ := h
    · exact ⟨_, by rw [← bit_eq]; exact h1, h2⟩
    · obtain ⟨i, hi, hq⟩ := ih _ h2
      refine ⟨i, ?_, hq⟩
      rw [testBit_xor', testBit_one_shiftLeft] at hi
      by_cases hiv : lowIdx s = i
      · subst hiv
        rw [← bit_eq]
        exact h1
      · rwa [decide_eq_false hiv, Bool.xor_false] at hi

/-- `rangeAll p lo n`: `p i` holds for `lo ≤ i < lo + n`. -/
def rangeAll (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => p (Nat.add lo k) && rangeAll p lo k

theorem rangeAll_sound (p : ℕ → Bool) (lo : ℕ) :
    ∀ n, rangeAll p lo n = true → ∀ i, lo ≤ i → i < lo + n → p i = true := by
  intro n
  induction n with
  | zero => intro _ i h1 h2; omega
  | succ n ih =>
    intro h i h1 h2
    simp only [rangeAll, Bool.and_eq_true] at h
    by_cases hi : i = lo + n
    · subst hi
      exact h.1
    · exact ih h.2 i h1 (by omega)

/-- The bitmask of `{i < n | P i}`. -/
def maskOf (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.lor (maskOf P n) (cond (P n) (Nat.shiftLeft 1 n) 0)

theorem testBit_maskOf (P : ℕ → Bool) (n i : ℕ) :
    (maskOf P n).testBit i = (decide (i < n) && P i) := by
  induction n with
  | zero => simp [maskOf]
  | succ n ih =>
    simp only [maskOf, testBit_lor', ih]
    by_cases h : i = n
    · subst h
      cases hP : P i <;> simp
    · have h' : (i < n + 1) ↔ (i < n) := by omega
      have h2 : (cond (P n) (Nat.shiftLeft 1 n) 0).testBit i = false := by
        cases P n
        · simp
        · simp only [cond_true, testBit_one_shiftLeft]
          exact decide_eq_false (Ne.symm h)
      rw [h2, Bool.or_false]
      simp only [h']

theorem maskOf_lt (P : ℕ → Bool) : maskOf P 16 < 65536 := by
  have h : (65536 : ℕ) = 2 ^ 16 := by norm_num
  rw [h]
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_maskOf]
  have : ¬ i < 16 := by omega
  simp [this]

-- END GROUP C

-- BEGIN GROUP D

/-- The 16 rows packed into one number: `rows u` occupies bits `16 u` to `16 u + 15`. -/
def big : ℕ :=
  21418001872126365402219670960192392475757987437385588961741714219705303109470

/-- The rows of the complement packed in the same way. -/
def cbig : ℕ :=
  36477601031395518668884726675778661694608061841728435989054821764292583157920

/-- Neighbourhood bitmask of vertex `u` in `G16`. -/
def nb (u : ℕ) : ℕ := Nat.land (Nat.shiftRight big (Nat.mul 16 u)) 65535

/-- Neighbourhood bitmask of vertex `u` in the complement of `G16`. -/
def cnb (u : ℕ) : ℕ := Nat.land (Nat.shiftRight cbig (Nat.mul 16 u)) 65535

/-- `nb` encodes the rows of `G16`. -/
theorem nb_spec : ∀ u v : Fin 16, (nb u.val).testBit v.val = (rows u).testBit v.val := by
  decide +kernel

/-- `cnb` encodes the rows of the complement of `G16`. -/
theorem cnb_spec : ∀ u v : Fin 16,
    (cnb u.val).testBit v.val = (decide (u ≠ v) && !(rows u).testBit v.val) := by
  decide +kernel

theorem nb_high (u i : ℕ) (h : 16 ≤ i) : (nb u).testBit i = false := by
  unfold nb
  rw [testBit_land', testBit_65535]
  have : ¬ i < 16 := by omega
  simp [this]

theorem cnb_high (u i : ℕ) (h : 16 ≤ i) : (cnb u).testBit i = false := by
  unfold cnb
  rw [testBit_land', testBit_65535]
  have : ¬ i < 16 := by omega
  simp [this]

/-- Skew check for the vertex set `X` (as a mask) and its complement. -/
def skewOK (X : ℕ) : Bool :=
  Nat.beq X 0 || Nat.beq X 65535 || conn nb X || conn cnb (Nat.xor 65535 X)

/-- Core of the symmetric check: `Y` is the rest, `M` the trace on `Y` of one neighbourhood. -/
def symCore (X Y M : ℕ) : Bool :=
  Nat.beq M 0 || Nat.beq M Y ||
  anyB (fun x => !(Nat.beq (Nat.land (nb x) Y) M || Nat.beq (Nat.land (nb x) Y) (Nat.xor Y M)))
    16 X ||
  allB (fun x => Nat.beq (Nat.land (nb x) Y) M) 16 X

/-- Symmetric check for the vertex set `X` (taken as `A ∪ C`). -/
def symOK (X : ℕ) : Bool :=
  Nat.beq X 0 || Nat.beq X 65535 ||
  (bit X (lowIdx X) &&
    symCore X (Nat.xor 65535 X) (Nat.land (nb (lowIdx X)) (Nat.xor 65535 X)))

/-- Adjacency in `G16` on natural numbers. -/
def adj (u v : ℕ) : Bool := bit (nb u) v

/-- No induced path `a-b-c-d-e` closes up to an induced 5-cycle. -/
def c5free : Bool :=
  (List.range 16).all fun a => (List.range 16).all fun b => !adj a b ||
  (List.range 16).all fun c => !(adj b c && !adj a c && !Nat.beq c a) ||
  (List.range 16).all fun d => !(adj c d && !adj a d && !adj b d && !Nat.beq d a && !Nat.beq d b) ||
  (List.range 16).all fun e => !(adj d e && adj e a && !adj e b && !adj e c &&
    !Nat.beq e a && !Nat.beq e b && !Nat.beq e c)

/-- Kernel computation: no induced 5-cycle. -/
theorem c5_check : c5free = true := by
  decide +kernel

/-- Kernel computation: the skew check passes for all `2 ^ 16` vertex sets. -/
theorem skew_check : rangeAll skewOK 0 65536 = true := by
  decide +kernel

/-- Kernel computation: the symmetric check passes for all `2 ^ 16` vertex sets. -/
theorem sym_check : rangeAll symOK 0 65536 = true := by
  decide +kernel

-- END GROUP D

-- BEGIN GROUP E

theorem G16_adj_iff (u v : Fin 16) : G16.Adj u v ↔ adj u.val v.val = true := by
  show (rows u).testBit v.val = true ↔ bit (nb u.val) v.val = true
  rw [bit_eq, nb_spec]

/-- `G16` has no induced 5-cycle. -/
theorem G16_not_hasInducedC5 : ¬ HasInducedC5 G16 := by
  rintro ⟨x, hinj, hx⟩
  have hA : ∀ i j : Fin 5, adj (x i).val (x j).val = true ↔ (j = i + 1 ∨ i = j + 1) :=
    fun i j => (G16_adj_iff _ _).symm.trans (hx i j)
  have hT : ∀ i j : Fin 5, (j = i + 1 ∨ i = j + 1) → adj (x i).val (x j).val = true :=
    fun i j h => (hA i j).2 h
  have hF : ∀ i j : Fin 5, ¬ (j = i + 1 ∨ i = j + 1) → adj (x i).val (x j).val = false := by
    intro i j h
    cases hb : adj (x i).val (x j).val
    · rfl
    · exact absurd ((hA i j).1 hb) h
  have hD : ∀ i j : Fin 5, i ≠ j → Nat.beq (x i).val (x j).val = false := by
    intro i j hij
    cases h : Nat.beq (x i).val (x j).val
    · rfl
    · exact absurd (hinj (Fin.ext (Nat.eq_of_beq_eq_true h))) hij
  have hab := hT 0 1 (by decide)
  have hbc := hT 1 2 (by decide)
  have hcd := hT 2 3 (by decide)
  have hde := hT 3 4 (by decide)
  have hea := hT 4 0 (by decide)
  have hac := hF 0 2 (by decide)
  have had := hF 0 3 (by decide)
  have hbd := hF 1 3 (by decide)
  have heb := hF 4 1 (by decide)
  have hec := hF 4 2 (by decide)
  have hca := hD 2 0 (by decide)
  have hda := hD 3 0 (by decide)
  have hdb := hD 3 1 (by decide)
  have hea' := hD 4 0 (by decide)
  have heb' := hD 4 1 (by decide)
  have hec' := hD 4 2 (by decide)
  have h := c5_check
  unfold c5free at h
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h (x 0).val (List.mem_range.2 (x 0).isLt))
    (x 1).val (List.mem_range.2 (x 1).isLt)
  simp only [hab, Bool.not_true, Bool.false_or] at h1
  have h2 := List.all_eq_true.1 h1 (x 2).val (List.mem_range.2 (x 2).isLt)
  simp only [hbc, hac, hca, Bool.not_true, Bool.not_false, Bool.and_true, Bool.false_or] at h2
  have h3 := List.all_eq_true.1 h2 (x 3).val (List.mem_range.2 (x 3).isLt)
  simp only [hcd, had, hbd, hda, hdb, Bool.not_true, Bool.not_false, Bool.and_true,
    Bool.false_or] at h3
  have h4 := List.all_eq_true.1 h3 (x 4).val (List.mem_range.2 (x 4).isLt)
  simp only [hde, hea, heb, hec, hea', heb', hec', Bool.not_true, Bool.not_false, Bool.and_true,
    Bool.false_eq_true] at h4

-- END GROUP E

-- BEGIN GROUP F

/-- The label (part number) of `i`, extended by `4` outside `Fin 16`. -/
def label (p : Fin 16 → Fin 4) (i : ℕ) : ℕ := if h : i < 16 then (p ⟨i, h⟩).val else 4

/-- `G16` has no skew partition. -/
theorem G16_not_hasSkewPartition : ¬ HasSkewPartition G16 := by
  rintro ⟨p, hs, h01, h23⟩
  have hlab : ∀ u : Fin 16, label p u.val = (p u).val := by
    intro u
    simp [label, u.isLt]
  have hXbit : ∀ i, (maskOf (fun i => decide (label p i < 2)) 16).testBit i = true ↔
      i < 16 ∧ label p i < 2 := by
    intro i
    rw [testBit_maskOf]
    simp
  have hYbit : ∀ i, (Nat.xor 65535 (maskOf (fun i => decide (label p i < 2)) 16)).testBit i = true
      ↔ i < 16 ∧ ¬ label p i < 2 := by
    intro i
    rw [testBit_xor', testBit_65535, testBit_maskOf]
    by_cases h : i < 16 <;> simp [h]
  have hchk : skewOK (maskOf (fun i => decide (label p i < 2)) 16) = true :=
    rangeAll_sound _ 0 65536 skew_check _ (Nat.zero_le _)
      (by have := maskOf_lt (fun i => decide (label p i < 2)); omega)
  obtain ⟨a, ha⟩ := hs 0
  obtain ⟨b, hb⟩ := hs 1
  obtain ⟨c, hc⟩ := hs 2
  obtain ⟨d, hd⟩ := hs 3
  have key01 : ∀ s t : Fin 4, s.val < 2 → t.val < 2 → s.val ≠ t.val →
      (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by decide
  have key23 : ∀ s t : Fin 4, ¬ s.val < 2 → ¬ t.val < 2 → s.val ≠ t.val →
      (s = 2 ∧ t = 3) ∨ (s = 3 ∧ t = 2) := by decide
  unfold skewOK at hchk
  simp only [Bool.or_eq_true] at hchk
  rcases hchk with ((h | h) | h) | h
  · have h0 := Nat.eq_of_beq_eq_true h
    have ha' := (hXbit a.val).2 ⟨a.isLt, by rw [hlab, ha]; decide⟩
    rw [h0] at ha'
    simp at ha'
  · have h0 := Nat.eq_of_beq_eq_true h
    have hc' : (maskOf (fun i => decide (label p i < 2)) 16).testBit c.val = true := by
      rw [h0, testBit_65535]
      simp [c.isLt]
    have hc2 := ((hXbit c.val).1 hc').2
    rw [hlab, hc] at hc2
    exact absurd hc2 (by decide)
  · have hf := conn_false nb _ (label p) ?_ a.val b.val
      ((hXbit a.val).2 ⟨a.isLt, by rw [hlab, ha]; decide⟩)
      ((hXbit b.val).2 ⟨b.isLt, by rw [hlab, hb]; decide⟩)
      (by rw [hlab, hlab, ha, hb]; decide)
    · rw [hf] at h
      exact Bool.false_ne_true h
    · intro v w hv hw hvw
      obtain ⟨hv16, hvl⟩ := (hXbit v).1 hv
      obtain ⟨hw16, hwl⟩ := (hXbit w).1 hw
      have e : (nb v).testBit w = (rows ⟨v, hv16⟩).testBit w := nb_spec ⟨v, hv16⟩ ⟨w, hw16⟩
      have hadj : G16.Adj ⟨v, hv16⟩ ⟨w, hw16⟩ := by
        show (rows ⟨v, hv16⟩).testBit w = true
        rw [← e]
        exact hvw
      have lv : label p v = (p ⟨v, hv16⟩).val := hlab ⟨v, hv16⟩
      have lw : label p w = (p ⟨w, hw16⟩).val := hlab ⟨w, hw16⟩
      by_contra hne
      rw [lv, lw] at hne
      rw [lv] at hvl
      rw [lw] at hwl
      rcases key01 _ _ hvl hwl hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h01 _ _ h1 h2 hadj
      · exact h01 _ _ h2 h1 (G16.adj_symm hadj)
  · have hf := conn_false cnb _ (label p) ?_ c.val d.val
      ((hYbit c.val).2 ⟨c.isLt, by rw [hlab, hc]; decide⟩)
      ((hYbit d.val).2 ⟨d.isLt, by rw [hlab, hd]; decide⟩)
      (by rw [hlab, hlab, hc, hd]; decide)
    · rw [hf] at h
      exact Bool.false_ne_true h
    · intro v w hv hw hvw
      obtain ⟨hv16, hvl⟩ := (hYbit v).1 hv
      obtain ⟨hw16, hwl⟩ := (hYbit w).1 hw
      have e : (cnb v).testBit w =
          (decide ((⟨v, hv16⟩ : Fin 16) ≠ ⟨w, hw16⟩) && !(rows ⟨v, hv16⟩).testBit w) :=
        cnb_spec ⟨v, hv16⟩ ⟨w, hw16⟩
      rw [e, Bool.and_eq_true, Bool.not_eq_true'] at hvw
      have hnadj : ¬ G16.Adj ⟨v, hv16⟩ ⟨w, hw16⟩ := by
        show ¬ (rows ⟨v, hv16⟩).testBit w = true
        rw [hvw.2]
        exact Bool.false_ne_true
      have lv : label p v = (p ⟨v, hv16⟩).val := hlab ⟨v, hv16⟩
      have lw : label p w = (p ⟨w, hw16⟩).val := hlab ⟨w, hw16⟩
      by_contra hne
      rw [lv, lw] at hne
      rw [lv] at hvl
      rw [lw] at hwl
      rcases key23 _ _ hvl hwl hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnadj (h23 _ _ h1 h2)
      · exact hnadj (G16.adj_symm (h23 _ _ h2 h1))

-- END GROUP F

-- BEGIN GROUP G

/-- `G16` has no symmetric partition. -/
theorem G16_not_hasSymmetricPartition : ¬ HasSymmetricPartition G16 := by
  rintro ⟨p, hs, h03, h12, h01, h23⟩
  have hlab : ∀ u : Fin 16, label p u.val = (p u).val := by
    intro u
    simp [label, u.isLt]
  have hlab4 : ∀ i, i < 16 → label p i < 4 := by
    intro i hi
    simp [label, hi]
  obtain ⟨X, hX⟩ : ∃ X, X = maskOf (fun i => decide (label p i % 2 = 0)) 16 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Nat.xor 65535 X := ⟨_, rfl⟩
  have hXbit : ∀ i, X.testBit i = true ↔ i < 16 ∧ label p i % 2 = 0 := by
    intro i
    rw [hX, testBit_maskOf]
    simp
  have hYbit : ∀ i, Y.testBit i = true ↔ i < 16 ∧ label p i % 2 = 1 := by
    intro i
    rw [hY, testBit_xor', testBit_65535, hX, testBit_maskOf]
    by_cases hi : i < 16 <;> simp [hi]
  have hNbit : ∀ l i, (maskOf (fun i => decide (label p i = l)) 16).testBit i = true ↔
      i < 16 ∧ label p i = l := by
    intro l i
    rw [testBit_maskOf]
    simp
  have c1 : ∀ s t : Fin 4, s.val % 2 = 0 → t.val % 2 = 1 →
      (s = 0 ∧ t = 1) ∨ (s = 0 ∧ t = 3) ∨ (s = 2 ∧ t = 3) ∨ (s = 2 ∧ t = 1) := by decide
  have c2 : ∀ s t : Fin 4, s.val % 2 = 0 → t.val = s.val + 1 →
      (s = 0 ∧ t = 1) ∨ (s = 2 ∧ t = 3) := by decide
  have hN : ∀ x : Fin 16, (p x).val % 2 = 0 →
      Nat.land (nb x.val) Y = maskOf (fun i => decide (label p i = (p x).val + 1)) 16 := by
    intro x hx
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_land']
    by_cases hi : i < 16
    · have e : (nb x.val).testBit i = (rows x).testBit i := nb_spec x ⟨i, hi⟩
      have li : label p i = (p ⟨i, hi⟩).val := hlab ⟨i, hi⟩
      rw [e]
      apply Bool.eq_iff_iff.2
      rw [Bool.and_eq_true, hYbit, hNbit, li]
      show G16.Adj x ⟨i, hi⟩ ∧ i < 16 ∧ (p ⟨i, hi⟩).val % 2 = 1 ↔
        i < 16 ∧ (p ⟨i, hi⟩).val = (p x).val + 1
      constructor
      · rintro ⟨hadj, _, hodd⟩
        refine ⟨hi, ?_⟩
        rcases c1 _ _ hx hodd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
          rfl
        · exact absurd hadj (h03 _ _ h1 h2)
        · rw [h1, h2]
          rfl
        · exact absurd (G16.adj_symm hadj) (h12 _ _ h2 h1)
      · rintro ⟨_, he⟩
        rcases c2 _ _ hx he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h01 _ _ h1 h2, hi, by rw [h2]; rfl⟩
        · exact ⟨h23 _ _ h1 h2, hi, by rw [h2]; rfl⟩
    · rw [nb_high _ _ (by omega), testBit_maskOf]
      simp [hi]
  have hx2 : ∀ a b : Bool, (a ^^ b) = true ↔ (a = true ↔ ¬ b = true) := by decide
  have hxorN : ∀ l l' : ℕ, (l = 1 ∧ l' = 3) ∨ (l = 3 ∧ l' = 1) →
      Nat.xor Y (maskOf (fun i => decide (label p i = l)) 16) =
        maskOf (fun i => decide (label p i = l')) 16 := by
    intro l l' hll
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.2
    rw [testBit_xor', hx2, hYbit, hNbit, hNbit]
    have l4 := hlab4 i
    omega
  have hchk : symOK X = true := by
    have hlt : X < 65536 := hX ▸ maskOf_lt _
    exact rangeAll_sound _ 0 65536 sym_check X (Nat.zero_le _) (by omega)
  obtain ⟨a, ha⟩ := hs 0
  obtain ⟨b, hb⟩ := hs 1
  have haX : X.testBit a.val = true := (hXbit _).2 ⟨a.isLt, by rw [hlab, ha]; rfl⟩
  have hbX : X.testBit b.val = false := by
    cases h : X.testBit b.val
    · rfl
    · have h' := ((hXbit _).1 h).2
      rw [hlab, hb] at h'
      exact absurd h' (by decide)
  unfold symOK at hchk
  rw [← hY] at hchk
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hchk
  rcases hchk with (h | h) | ⟨hbit, hcore⟩
  · rw [Nat.eq_of_beq_eq_true h] at haX
    simp at haX
  · rw [Nat.eq_of_beq_eq_true h, testBit_65535] at hbX
    simp [b.isLt] at hbX
  · rw [bit_eq] at hbit
    obtain ⟨hx16, hxe⟩ := (hXbit _).1 hbit
    have lx0 : label p (lowIdx X) = (p ⟨lowIdx X, hx16⟩).val := hlab ⟨lowIdx X, hx16⟩
    rw [lx0] at hxe
    have hM : Nat.land (nb (lowIdx X)) Y =
        maskOf (fun i => decide (label p i = (p ⟨lowIdx X, hx16⟩).val + 1)) 16 :=
      hN ⟨lowIdx X, hx16⟩ hxe
    obtain ⟨l0, hl0⟩ : ∃ l0, l0 = (p ⟨lowIdx X, hx16⟩).val := ⟨_, rfl⟩
    rw [← hl0] at hM hxe
    have hl0' : l0 = 0 ∨ l0 = 2 := by
      have := (p ⟨lowIdx X, hx16⟩).isLt
      omega
    obtain ⟨u1, hu1⟩ := hs ⟨l0 + 1, by omega⟩
    obtain ⟨u2, hu2⟩ := hs ⟨2 - l0 + 1, by omega⟩
    obtain ⟨u3, hu3⟩ := hs ⟨2 - l0, by omega⟩
    have hu1v : (p u1).val = l0 + 1 := by rw [hu1]
    have hu2v : (p u2).val = 2 - l0 + 1 := by rw [hu2]
    have hu3v : (p u3).val = 2 - l0 := by rw [hu3]
    have hxor : Nat.xor Y (maskOf (fun i => decide (label p i = l0 + 1)) 16) =
        maskOf (fun i => decide (label p i = 2 - l0 + 1)) 16 := hxorN _ _ (by omega)
    unfold symCore at hcore
    rw [hM] at hcore
    simp only [Bool.or_eq_true] at hcore
    rcases hcore with ((h | h) | h) | h
    · have h0 := Nat.eq_of_beq_eq_true h
      have h1 := (hNbit (l0 + 1) u1.val).2 ⟨u1.isLt, by rw [hlab, hu1v]⟩
      rw [h0] at h1
      simp at h1
    · have h0 := Nat.eq_of_beq_eq_true h
      have hu2Y := (hYbit u2.val).2 ⟨u2.isLt, by rw [hlab, hu2v]; omega⟩
      rw [← h0, hNbit, hlab, hu2v] at hu2Y
      omega
    · obtain ⟨x, hxX, hq⟩ := anyB_sound _ 16 X h
      obtain ⟨hx16', hxe'⟩ := (hXbit x).1 hxX
      have lx : label p x = (p ⟨x, hx16'⟩).val := hlab ⟨x, hx16'⟩
      rw [lx] at hxe'
      have hNx : Nat.land (nb x) Y =
          maskOf (fun i => decide (label p i = (p ⟨x, hx16'⟩).val + 1)) 16 :=
        hN ⟨x, hx16'⟩ hxe'
      rw [hNx] at hq
      have hpx : (p ⟨x, hx16'⟩).val = l0 ∨ (p ⟨x, hx16'⟩).val = 2 - l0 := by
        have := (p ⟨x, hx16'⟩).isLt
        omega
      rcases hpx with e | e
      · rw [e] at hq
        simp at hq
      · rw [e, ← hxor] at hq
        simp at hq
    · have hall := allB_sound _ 16 X h u3.val
        ((hXbit _).2 ⟨u3.isLt, by rw [hlab, hu3v]; omega⟩)
      beta_reduce at hall
      have e := Nat.eq_of_beq_eq_true hall
      rw [hN u3 (by rw [hu3v]; omega), hu3v] at e
      have h2 := (hNbit (2 - l0 + 1) u2.val).2 ⟨u2.isLt, by rw [hlab, hu2v]⟩
      rw [e, hNbit, hlab, hu2v] at h2
      omega

-- END GROUP G

-- BEGIN GROUP H

/-- Trotignon's Conjecture 3.2 is false: `G16` (with `k = 4`) is a counterexample. -/
theorem not_conjecture : ¬ Conjecture := by
  intro h
  rcases h 4 (by norm_num) G16 G16_isSelfComplementary with h5 | hs | hy
  · exact G16_not_hasInducedC5 h5
  · exact G16_not_hasSkewPartition hs
  · exact G16_not_hasSymmetricPartition hy

/-- The Cao-Chen-Wang form is false as well. -/
theorem not_conjectureCCW : ¬ ConjectureCCW := by
  intro h
  rcases h 16 (by norm_num) G16 G16_isSelfComplementary G16_not_hasInducedC5 with hs | hy
  · exact G16_not_hasSkewPartition hs
  · exact G16_not_hasSymmetricPartition hy

/-- The counterexample in one statement: `G16` is self-complementary and has no induced `C_5`,
no skew partition and no symmetric partition. -/
theorem G16_counterexample :
    IsSelfComplementary G16 ∧ ¬ HasInducedC5 G16 ∧ ¬ HasSkewPartition G16 ∧
      ¬ HasSymmetricPartition G16 :=
  ⟨G16_isSelfComplementary, G16_not_hasInducedC5, G16_not_hasSkewPartition,
    G16_not_hasSymmetricPartition⟩

-- END GROUP H

-- BEGIN GROUP I

/-- Chvatal's form: a skew partition exists iff some set `X` with `X` and its complement
non-empty has `G[X]` disconnected and the complement of `G` on `V \ X` disconnected. -/
theorem hasSkewPartition_iff (G : SimpleGraph V) :
    HasSkewPartition G ↔ ∃ X : Set V, X.Nonempty ∧ Xᶜ.Nonempty ∧
      ¬ (G.induce X).Connected ∧ ¬ (Gᶜ.induce Xᶜ).Connected := by
  classical
  have walk_const : ∀ (S : Set V) (H : SimpleGraph S) (f : S → Fin 4),
      (∀ u v, H.Adj u v → f u = f v) → ∀ u v, H.Reachable u v → f u = f v := by
    intro S H f hf u v ⟨w⟩
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hf _ _ h).trans ih
  constructor
  · rintro ⟨p, hs, h01, h23⟩
    obtain ⟨a, ha⟩ := hs 0
    obtain ⟨b, hb⟩ := hs 1
    obtain ⟨c, hc⟩ := hs 2
    obtain ⟨d, hd⟩ := hs 3
    have key01 : ∀ s t : Fin 4, s.val < 2 → t.val < 2 → s ≠ t →
        (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by decide
    have key23 : ∀ s t : Fin 4, ¬ s.val < 2 → ¬ t.val < 2 → s ≠ t →
        (s = 2 ∧ t = 3) ∨ (s = 3 ∧ t = 2) := by decide
    refine ⟨{v | (p v).val < 2}, ⟨a, by simp [ha]⟩, ⟨c, by simp [hc]⟩, ?_, ?_⟩
    · intro hcon
      have hr := hcon.preconnected ⟨a, by simp [ha]⟩ ⟨b, by simp [hb]⟩
      have h := walk_const _ (G.induce {v | (p v).val < 2}) (fun u => p u.1) ?_ _ _ hr
      · simp [ha, hb] at h
      · rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
        have huv' : G.Adj u v := huv
        simp only [Set.mem_ofPred_eq] at hu hv
        show p u = p v
        by_contra hne
        rcases key01 _ _ hu hv hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h01 _ _ h1 h2 huv'
        · exact h01 _ _ h2 h1 huv'.symm
    · intro hcon
      have hr := hcon.preconnected ⟨c, by simp [hc]⟩ ⟨d, by simp [hd]⟩
      have h := walk_const _ (Gᶜ.induce {v | (p v).val < 2}ᶜ) (fun u => p u.1) ?_ _ _ hr
      · simp [hc, hd] at h
      · rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
        have huv' : Gᶜ.Adj u v := huv
        rw [compl_adj] at huv'
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hu hv
        show p u = p v
        by_contra hne
        rcases key23 _ _ hu hv hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact huv'.2 (h23 _ _ h1 h2)
        · exact huv'.2 (h23 _ _ h2 h1).symm
  · rintro ⟨X, ⟨x0, hx0⟩, ⟨z0, hz0⟩, hX, hY⟩
    have hX' : ¬ (G.induce X).Preconnected := fun h =>
      hX ((connected_iff _).2 ⟨h, ⟨⟨x0, hx0⟩⟩⟩)
    have hY' : ¬ (Gᶜ.induce Xᶜ).Preconnected := fun h =>
      hY ((connected_iff _).2 ⟨h, ⟨⟨z0, hz0⟩⟩⟩)
    simp only [Preconnected, not_forall] at hX' hY'
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := hX'
    obtain ⟨⟨z, hz⟩, ⟨t, ht⟩, hzt⟩ := hY'
    let p : V → Fin 4 := fun v =>
      if hv : v ∈ X then (if (G.induce X).Reachable ⟨x, hx⟩ ⟨v, hv⟩ then 0 else 1)
      else (if (Gᶜ.induce Xᶜ).Reachable ⟨z, hz⟩ ⟨v, hv⟩ then 2 else 3)
    have hA : ∀ u (h : u ∈ X), (G.induce X).Reachable ⟨x, hx⟩ ⟨u, h⟩ → p u = 0 := by
      intro u h hr
      simp only [p, dif_pos h, if_pos hr]
    have hB : ∀ u (h : u ∈ X), ¬ (G.induce X).Reachable ⟨x, hx⟩ ⟨u, h⟩ → p u = 1 := by
      intro u h hr
      simp only [p, dif_pos h, if_neg hr]
    have hC : ∀ u (h : u ∉ X), (Gᶜ.induce Xᶜ).Reachable ⟨z, hz⟩ ⟨u, h⟩ → p u = 2 := by
      intro u h hr
      simp only [p, dif_neg h, if_pos hr]
    have hD : ∀ u (h : u ∉ X), ¬ (Gᶜ.induce Xᶜ).Reachable ⟨z, hz⟩ ⟨u, h⟩ → p u = 3 := by
      intro u h hr
      simp only [p, dif_neg h, if_neg hr]
    have hXc : ∀ u, u ∈ X → p u = 0 ∨ p u = 1 := by
      intro u h
      by_cases hr : (G.induce X).Reachable ⟨x, hx⟩ ⟨u, h⟩
      · exact Or.inl (hA u h hr)
      · exact Or.inr (hB u h hr)
    have hYc : ∀ u, u ∉ X → p u = 2 ∨ p u = 3 := by
      intro u h
      by_cases hr : (Gᶜ.induce Xᶜ).Reachable ⟨z, hz⟩ ⟨u, h⟩
      · exact Or.inl (hC u h hr)
      · exact Or.inr (hD u h hr)
    refine ⟨p, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨x, hA x hx (Reachable.refl _)⟩
      · exact ⟨y, hB y hy hxy⟩
      · exact ⟨z, hC z hz (Reachable.refl _)⟩
      · exact ⟨t, hD t ht hzt⟩
    · intro u v hu hv hadj
      have hu1 : u ∈ X := by
        by_contra h
        rcases hYc u h with e | e <;> rw [e] at hu <;> exact absurd hu (by decide)
      have hv1 : v ∈ X := by
        by_contra h
        rcases hYc v h with e | e <;> rw [e] at hv <;> exact absurd hv (by decide)
      have hu2 : (G.induce X).Reachable ⟨x, hx⟩ ⟨u, hu1⟩ := by
        by_contra h
        rw [hB u hu1 h] at hu
        exact absurd hu (by decide)
      have hv2 : ¬ (G.induce X).Reachable ⟨x, hx⟩ ⟨v, hv1⟩ := by
        intro h
        rw [hA v hv1 h] at hv
        exact absurd hv (by decide)
      exact hv2 (hu2.trans (Adj.reachable (show (G.induce X).Adj ⟨u, hu1⟩ ⟨v, hv1⟩ from hadj)))
    · intro u v hu hv
      have hu1 : u ∉ X := by
        intro h
        rcases hXc u h with e | e <;> rw [e] at hu <;> exact absurd hu (by decide)
      have hv1 : v ∉ X := by
        intro h
        rcases hXc v h with e | e <;> rw [e] at hv <;> exact absurd hv (by decide)
      have hu2 : (Gᶜ.induce Xᶜ).Reachable ⟨z, hz⟩ ⟨u, hu1⟩ := by
        by_contra h
        rw [hD u hu1 h] at hu
        exact absurd hu (by decide)
      have hv2 : ¬ (Gᶜ.induce Xᶜ).Reachable ⟨z, hz⟩ ⟨v, hv1⟩ := by
        intro h
        rw [hC v hv1 h] at hv
        exact absurd hv (by decide)
      by_contra hnadj
      have hne : u ≠ v := by
        rintro rfl
        exact hv2 hu2
      have hca : Gᶜ.Adj u v := (compl_adj G u v).2 ⟨hne, hnadj⟩
      exact hv2 (hu2.trans (Adj.reachable (show (Gᶜ.induce Xᶜ).Adj ⟨u, hu1⟩ ⟨v, hv1⟩ from hca)))

-- END GROUP I

end Trotignon
