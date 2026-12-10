import Mathlib

/-!
No interval transmission irregular graph has 4k+2 vertices.

Source: S. Al-Yakoob and D. Stevanovic, On interval transmission irregular graphs,
arXiv 2010.11014 v1 (2020), Section 5 (Conclusion), last paragraph before the Acknowledgements:
there does not exist any interval transmission irregular graph on 4k+2 vertices for k in N.
The journal version (J. Appl. Math. Comput. 68 (2022) 45-68, doi 10.1007/s12190-021-01513-0) was
not checked for this paragraph.

The transmission of a vertex v of a connected graph is the sum of the distances from v to all
vertices. A graph is transmission irregular (TI) if no two vertices have the same transmission,
and interval transmission irregular (ITI) if it is TI and the transmissions form a sequence of
consecutive integers.

Proof: the sum of all transmissions is twice the Wiener index, so it is even. If the n transmissions
are a, a+1, ..., a+n-1, their sum is n a + n(n-1)/2, which is odd when n = 4k+2.

The file also checks that the definition is not vacuous: the 7-vertex graph `G7` is connected and
ITI, with transmissions 7, ..., 13.
-/

open Finset

namespace IntervalTransmissionIrregular

variable {V : Type*} [Fintype V]

/-- The transmission of `v`: the sum of the distances from `v` to all vertices. -/
noncomputable def transmission (G : SimpleGraph V) (v : V) : ℕ := ∑ w, G.dist v w

/-- Transmission irregular: no two vertices have the same transmission. -/
def IsTransmissionIrregular (G : SimpleGraph V) : Prop := Function.Injective (transmission G)

/-- Interval transmission irregular: transmission irregular, and the transmissions are the
consecutive integers a, a+1, ..., a+n-1, where n is the number of vertices. -/
def IsIntervalTransmissionIrregular [DecidableEq V] (G : SimpleGraph V) : Prop :=
  IsTransmissionIrregular G ∧ ∃ a : ℕ, univ.image (transmission G) = Ico a (a + Fintype.card V)

/-- The sum of all transmissions (twice the Wiener index) is even. -/
theorem sum_transmission_even (G : SimpleGraph V) : Even (∑ v, transmission G v) := by
  have h : ((∑ v, transmission G v : ℕ) : ZMod 2) = 0 := by
    simp only [transmission, Nat.cast_sum]
    rw [← Finset.sum_product' (s := univ) (t := univ) (f := fun v w => ((G.dist v w : ℕ) : ZMod 2))]
    refine Finset.sum_involution (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro x _
      simp only
      rw [SimpleGraph.dist_comm]
      exact CharTwo.add_self_eq_zero _
    · intro x _ hx heq
      apply hx
      have : x.2 = x.1 := congrArg Prod.fst heq
      simp [this]
    · intro x _
      simp
    · intro x _
      rfl
  exact (ZMod.natCast_eq_zero_iff_even).mp h

/-- The sum of the integers a, ..., a+n-1, doubled. -/
theorem sum_Ico_mul_two (a n : ℕ) : (∑ t ∈ Ico a (a + n), t) * 2 = n * a * 2 + n * (n - 1) := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.sum_add_distrib, add_mul,
    Finset.sum_range_id_mul_two]
  simp [mul_comm]

/-- Main theorem: no graph with 4k+2 vertices is interval transmission irregular. Connectivity is
not needed: the proof only uses that `SimpleGraph.dist` is symmetric and zero on the diagonal
(Mathlib sets it to 0 between unreachable vertices). -/
theorem not_isIntervalTransmissionIrregular [DecidableEq V] (G : SimpleGraph V)
    (hn : Fintype.card V % 4 = 2) : ¬ IsIntervalTransmissionIrregular G := by
  rintro ⟨hinj, a, ha⟩
  have hsum : ∑ v, transmission G v = ∑ t ∈ Ico a (a + Fintype.card V), t := by
    rw [← ha, Finset.sum_image (fun x _ y _ h => hinj h)]
  have he := sum_transmission_even G
  rw [hsum] at he
  have h2 := sum_Ico_mul_two a (Fintype.card V)
  obtain ⟨r, hr⟩ := he
  rw [hr] at h2
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = 4 * k + 2 := ⟨Fintype.card V / 4, by omega⟩
  rw [hk] at h2
  have h3 : (4 * k + 2 - 1) = 4 * k + 1 := by omega
  rw [h3] at h2
  ring_nf at h2
  generalize k * a = A at h2
  generalize k ^ 2 = B at h2
  omega

/-- The conjecture of Al-Yakoob and Stevanovic, as printed (connected graphs, k in N). No lower
bound on k is assumed, so both conventions for N are covered; k = 0 is the 2-vertex case. -/
def Conjecture : Prop :=
  ∀ k : ℕ, ∀ G : SimpleGraph (Fin (4 * k + 2)), G.Connected →
    ¬ IsIntervalTransmissionIrregular G

theorem conjecture_true : Conjecture := by
  intro k G _
  exact not_isIntervalTransmissionIrregular G (by rw [Fintype.card_fin]; omega)

/-! ## The definition is not vacuous: an ITI graph on 7 vertices -/

/-- Distance certificate: a function D with D u = 0 that grows by at most 1 along edges, and such
that every other vertex has a neighbour with D one smaller, is the distance from u. -/
theorem dist_eq_of_certificate {W : Type*} (G : SimpleGraph W) (u : W) (D : W → ℕ)
    (h0 : D u = 0) (hlip : ∀ v w, G.Adj v w → D w ≤ D v + 1)
    (hpar : ∀ w, w ≠ u → ∃ v, G.Adj v w ∧ D v + 1 = D w) (w : W) :
    G.dist u w = D w := by
  have hlow : ∀ (a b : W) (p : G.Walk a b), D b ≤ D a + p.length := by
    intro a b p
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [SimpleGraph.Walk.length_cons]
      have := hlip _ _ h
      omega
  have hex : ∀ n, ∀ w, D w = n → ∃ p : G.Walk u w, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro w hw
      by_cases h : w = u
      · subst h; exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · obtain ⟨v, -, hv⟩ := hpar w h
        omega
    | succ n ih =>
      intro w hw
      have hne : w ≠ u := by rintro rfl; omega
      obtain ⟨v, hvw, hv⟩ := hpar w hne
      obtain ⟨p, hp⟩ := ih v (by omega)
      exact ⟨p.concat hvw, by rw [SimpleGraph.Walk.length_concat, hp]⟩
  obtain ⟨p, hp⟩ := hex (D w) w rfl
  refine le_antisymm (hp ▸ SimpleGraph.dist_le p) ?_
  obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (⟨p⟩ : G.Reachable u w)
  have := hlow u w q
  omega

/-- Edge list of the 7-vertex ITI graph, the first graph of Fig. 1 in the paper and its only ITI
graph on 7 vertices (the smallest nontrivial ITI graph; the one-vertex graph is ITI trivially). -/
def E7 : List (ℕ × ℕ) := [(0, 1), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (3, 4), (4, 6)]

def G7 : SimpleGraph (Fin 7) where
  Adj i j := i ≠ j ∧ ((i.val, j.val) ∈ E7 ∨ (j.val, i.val) ∈ E7)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance G7_decAdj : DecidableRel G7.Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ ((i.val, j.val) ∈ E7 ∨ (j.val, i.val) ∈ E7)))

/-- The distance matrix of `G7` (from a breadth-first search; checked below by the kernel). -/
def D7 : Fin 7 → Fin 7 → ℕ :=
  ![![0, 1, 2, 2, 1, 2, 2], ![1, 0, 1, 1, 1, 1, 2], ![2, 1, 0, 1, 2, 2, 3], ![2, 1, 1, 0, 1, 2, 2],
    ![1, 1, 2, 1, 0, 2, 1], ![2, 1, 2, 2, 2, 0, 3], ![2, 2, 3, 2, 1, 3, 0]]

theorem G7_dist (u w : Fin 7) : G7.dist u w = D7 u w := by
  refine dist_eq_of_certificate G7 u (D7 u) ?_ ?_ ?_ w
  · revert u; decide
  · revert u; decide
  · revert u; decide

theorem G7_transmission (v : Fin 7) : transmission G7 v = ∑ w, D7 v w := by
  simp only [transmission, G7_dist]

theorem G7_connected : G7.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable G7).mpr ⟨0, fun w => ?_⟩
  have hD : ∀ x : Fin 7, x ≠ 0 → 0 < D7 0 x := by decide
  have hpos : w ≠ 0 → 0 < G7.dist 0 w := by
    intro hw
    rw [G7_dist]
    exact hD w hw
  by_cases hw : w = 0
  · subst hw; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Reachable.of_dist_ne_zero (by have := hpos hw; omega)

theorem G7_isIntervalTransmissionIrregular : IsIntervalTransmissionIrregular G7 := by
  have ht : transmission G7 = fun v => ∑ w, D7 v w := funext G7_transmission
  refine ⟨?_, 7, ?_⟩
  · unfold IsTransmissionIrregular
    rw [ht]
    decide
  · rw [ht, Fintype.card_fin]
    decide

/-- Sanity check: 7 = 4 * 1 + 3, so the example does not contradict the theorem; on 6 = 4 * 1 + 2
vertices there is none. -/
theorem no_ITI_on_six (G : SimpleGraph (Fin 6)) : ¬ IsIntervalTransmissionIrregular G :=
  not_isIntervalTransmissionIrregular G (by simp)

end IntervalTransmissionIrregular
