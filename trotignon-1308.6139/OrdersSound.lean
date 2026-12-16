import OrdersCheck

namespace Orders

set_option maxHeartbeats 2000000

structure Verified (t : Nat) (d : Data) : Prop where
  start : initial t d
  good : ∀ q, q < 29 → valid t d q

def back (b : Bool) (j : Nat) : Nat :=
  if j < 5 then j else if j < 13 then (if b then j+16 else j+8)
  else if j < 29 then j+16 else j

theorem advance_bit {s j c : Nat} {b : Bool} (hc : c < 5)
    (hj : b = true → j < 13) (h : s.testBit (5*back b j + c)) :
    (advance s b).testBit (5*j+c) := by
  cases b <;> simp only [advance, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or,
    Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  · simp only [back, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · exact .inl (.inl (.inl ⟨by omega,h⟩))
    · split at h
      · exact .inl (.inl (.inr ⟨by omega,by omega,by exact (congrArg (fun k => s.testBit k = true) (by omega)).mp h⟩))
      · split at h
        · exact .inl (.inr ⟨by omega,by exact (congrArg (fun k => s.testBit k = true) (by omega)).mp h⟩)
        · exact .inr ⟨by omega,by exact (congrArg (fun k => s.testBit k = true) (by omega)).mp h⟩
  · specialize hj rfl
    simp only [back, hj, ↓reduceIte] at h
    split at h
    · exact .inl ⟨by omega,h⟩
    · exact .inr ⟨by omega,by omega,by exact (congrArg (fun k => s.testBit k = true) (by omega)).mp h⟩

theorem lift_bit {a : Block} {i s k : Nat} (h : covers a i s) (hs : s.testBit k) :
    (state a i).testBit k := by
  simp only [covers, Bool.and_eq_true, beq_iff_eq] at h
  have E := congrArg (fun n : Nat => n.testBit k) h.2
  simpa [Nat.testBit_and,hs] using E

theorem field {s j c : Nat} (hc : c < 5) :
    (bits s j).testBit c = s.testBit (5*j+c) := by
  rw [bits, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]; simp [hc]

variable {t : Nat} {d : Data} {q i c : Nat}

theorem get_check (V : Verified t d) (hq : q < 29) (hi : i < (d q).size) :
    checks t d q i := every_spec (Bool.and_eq_true_iff.mp (V.good q hq)).2 hi

theorem get_mask (V : Verified t d) (hq : q < 28) (hc : c < 6) :
    bits (filterAt (d q) c) 0 = 31 ∧
    ∀ j, j < 45 → relevant q j → bits (filterAt (d q) c) j = rel t c (edge q j) := by
  have h := (Bool.and_eq_true_iff.mp (V.good q (by omega))).1
  simp only [show (q == 28) = false by simp; omega, Bool.false_eq_true, ↓reduceIte] at h
  have k := Bool.and_eq_true_iff.mp (every_spec (f := _) (show masksOK t (d q) q from h) hc)
  refine ⟨beq_iff_eq.mp k.1,fun j hj hr => ?_⟩
  have x := every_spec k.2 hj
  simpa [hr] using x

theorem step (V : Verified t d) (hq : q < 28) (hi : i < (d q).size)
    (hc : c < 6) (hp : permit t (state (d q) i) q c)
    (b : Bool) (hb : b = true → fork q) :
    ∃ i', i' < (d (dest q b)).size ∧ ∀ j z, z < 5 →
      (fork q → b = true → j < 13) →
      (put (state (d q) i) (filterAt (d q) c) c).testBit
        (5*(if fork q then back b j else j)+z) →
      (state (d (dest q b)) i').testBit (5*j+z) := by
  have k := (Bool.and_eq_true_iff.mp (get_check V (by omega) hi)).2
  simp only [show (q == 28) = false by simp; omega, Bool.false_eq_true, ↓reduceIte] at k
  have r := every_spec k hc
  simp only [hp, ↓reduceIte, Bool.and_eq_true] at r
  have w : checkMove d q i c b := by
    cases b
    · exact r.1
    · simpa [hb rfl] using r.2
  refine ⟨hint (d q) i c b, of_decide_eq_true (Bool.and_eq_true_iff.mp w).1, ?_⟩
  intro j z hz hj hs
  apply lift_bit w
  unfold move
  split <;> rename_i h
  · rw [if_pos h] at hs
    exact advance_bit hz (hj h) hs
  · rwa [if_neg h] at hs

theorem cannot_end (V : Verified t d) (hq : q = 24 ∨ q = 28)
    (hi : i < (d q).size) (hs : ∀ z, z < width t → (state (d q) i).testBit z) : False := by
  have k := (Bool.and_eq_true_iff.mp (get_check V (by omega) hi)).1
  have y : state (d q) i % 2^width t = 2^width t-1 := by
    apply Nat.eq_of_testBit_eq
    intro z
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hz : z < width t
    · simp [hz,hs z hz]
    · simp [hz]
  rcases hq with rfl | rfl <;> simp [y] at k

end Orders
