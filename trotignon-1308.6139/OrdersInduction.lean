import OrdersScan

namespace Orders

set_option maxHeartbeats 2000000

/-- A partition is a total labelling. For cycles label 5 means "skip". -/
structure Coloring (t m n : Nat) (f : Nat → Nat) : Prop where
  legal : ∀ x, x < n → f x < width t ∨ (t = 2 ∧ f x = 5)
  full : ∀ z, z < width t → ∃ x, x < n ∧ f x = z
  pair : ∀ x y, x < y → y < n → f y < width t →
    (rel t (f x) (arc m x y)).testBit (f y)

def Live (t m n : Nat) (f : Nat → Nat) (d : Data) (x : Nat) :=
  ∃ i, i < (d (pos m x)).size ∧
    (∀ z, z < width t → (∃ y, y < x ∧ f y = z) →
      (state (d (pos m x)) i).testBit z) ∧
    (∀ y, x ≤ y → y < n → f y < width t →
      (state (d (pos m x)) i).testBit (5*slot m x y+f y))

variable {t m n x : Nat} {f : Nat → Nat} {d : Data}

theorem width_bound (t : Nat) : width t ≤ 5 := by unfold width; split <;> omega

theorem live_start (V : Verified t d) (hm : 2 ≤ m) (hn : n ≤ 8*m+4) :
    Live t m n f d 0 := by
  unfold Live
  rw [show pos m 0 = 0 by unfold pos; repeat' first | omega | split]
  have H := Bool.and_eq_true_iff.mp V.start
  refine ⟨0,of_decide_eq_true H.1,?_,?_⟩
  · rintro _ _ ⟨y,hy,_⟩; omega
  intro y _ hy hc
  have hj : slot m 0 y ≠ 0 := by unfold slot; repeat' first | omega | split
  have h := every_spec H.2 (slot_lt (x := 0) (m := m) (y := y) (by omega))
  simp [hj] at h
  have hw := width_bound t
  rw [← field (by omega : f y < 5),h,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hc

theorem live_step (V : Verified t d) (hm : 2 ≤ m) (hn : n ≤ 8*m+4)
    (C : Coloring t m n f) (hx : x < n) (L : Live t m n f d x) :
    Live t m n f d (x+1) := by
  obtain ⟨i,hi,seen,free⟩ := L
  have hx' : x < 8*m+4 := by omega
  have hq := pos_lt hx'
  have hw := width_bound t
  have legal := C.legal x hx
  have hc : f x < 6 := by omega
  have hp : permit t (state (d (pos m x)) i) (pos m x) (f x) := by
    simp only [permit,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    rcases legal with h | h
    · exact .inl ⟨h,by rw [← slot_here hx']; exact free x (Nat.le_refl _) hx h⟩
    · exact .inr h
  obtain ⟨hnxt,hb⟩ := next_pos hm hx'
  obtain ⟨i',hi',hs⟩ := step V hq hi hc hp (branch m x) hb
  rw [hnxt] at hi' hs
  obtain ⟨h0,hr⟩ := get_mask V hq hc
  refine ⟨i',hi',?_,?_⟩
  · rintro z hz ⟨y,hy,he⟩
    have hz' : z < 5 := by omega
    have H := hs 0 z hz' (by intros; omega)
    simp only [back,show 0 < 5 by decide,↓reduceIte,ite_self,Nat.mul_zero,Nat.zero_add] at H
    apply H
    rw [put,Nat.testBit_or,Bool.or_eq_true]
    by_cases hyx : y = x
    · subst y
      right
      rw [if_pos (by omega : f x < 5),Nat.testBit_two_pow]
      exact decide_eq_true he
    · left
      rw [Nat.testBit_and,Bool.and_eq_true]
      refine ⟨seen z hz ⟨y,by omega,he⟩,?_⟩
      have e := field (s := filterAt (d (pos m x)) (f x)) (j := 0) hz'
      rw [h0,Nat.mul_zero,Nat.zero_add] at e
      rw [← e,show (31:Nat) = 2^5-1 by decide,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hz'
  · intro y hy hy' hz
    have hyx : x < y := by omega
    have hyl : y < 8*m+4 := by omega
    obtain ⟨he,hj⟩ := shift_slot hm hyx hyl
    apply hs _ _ (by omega) hj
    rw [he,put,Nat.testBit_or,Bool.or_eq_true]
    left
    rw [Nat.testBit_and,Bool.and_eq_true]
    refine ⟨free y (by omega) hy' hz,?_⟩
    rw [← field (by omega : f y < 5),hr _ (slot_lt hyl) (slot_rel hyx hyl)]
    exact C.pair x y hyx hy' hz

theorem exclude (V : Verified t d) (hm : 2 ≤ m) (hn : n = 8*m ∨ n = 8*m+4)
    (f : Nat → Nat) (C : Coloring t m n f) : False := by
  have L : ∀ x, x ≤ n → Live t m n f d x := by
    intro x hx
    induction x with
    | zero => exact live_start V hm (by omega)
    | succ x ih => exact live_step V hm (by omega) C (by omega) (ih (by omega))
  obtain ⟨i,hi,seen,_⟩ := L n (Nat.le_refl _)
  have hq : pos m n = 24 ∨ pos m n = 28 := by unfold pos; repeat' first | omega | split
  exact cannot_end V hq hi fun z hz => seen z hz (C.full z hz)

end Orders
