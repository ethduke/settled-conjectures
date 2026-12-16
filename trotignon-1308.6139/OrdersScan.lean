import OrdersSound

/-! Scanning a word of columns. Control 0–7 is the first column,
8–15 an interior column, 16–23 the last column, and 24–27 the
optional four-vertex extension. Both 24 and 28 are stopping points. -/

namespace Orders
set_option maxHeartbeats 4000000
def pos (m x : Nat) :=
  if x ≥ 8*m then 24+(x-8*m)
  else if x < 8 then x
  else if x/8+1 = m then 16+x%8 else 8+x%8

/-- Fields 1–4 are the extension. The remaining fields group vertices by
role and by column type (current, next, next and last, distant, distant and last). -/
def slot (m x y : Nat) :=
  if y ≥ 8*m then 1+(y-8*m)
  else if x/8 = y/8 then 5+y%8
  else if x/8+1 = y/8 then (if y/8+1 = m then 21 else 13)+y%8
  else (if y/8+1 = m then 37 else 29)+y%8

def arc (m x y : Nat) := edge (pos m x) (slot m x y)
def branch (m x : Nat) := decide (x%8 = 7 ∧ x/8+2 = m)

variable {m n x y : Nat}

theorem pos_lt (hx : x < 8*m+4) : pos m x < 28 := by
  unfold pos; repeat' first | contradiction | omega | split

theorem slot_lt (hy : y < 8*m+4) : slot m x y < 45 := by
  unfold slot; repeat' first | contradiction | omega | split

theorem slot_here (_hx : x < 8*m+4) : slot m x x = here (pos m x) := by
  unfold slot here pos
  repeat' first | contradiction | omega | split

theorem next_pos (hm : 2 ≤ m) (hx : x < 8*m+4) :
    dest (pos m x) (branch m x) = pos m (x+1) ∧
    (branch m x → fork (pos m x)) := by
  simp only [dest, fork, branch, pos, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  repeat' first | contradiction | omega | split

theorem slot_rel (hx : x < y) (hy : y < 8*m+4) :
    relevant (pos m x) (slot m x y) := by
  unfold relevant
  rw [← slot_here (by omega : x < 8*m+4)]
  simp only [pos, slot, ↓reduceIte]
  repeat' first | contradiction | omega | split | simp only [decide_eq_true_eq]

theorem shift_slot (hm : 2 ≤ m) (hx : x < y) (hy : y < 8*m+4) :
    (if fork (pos m x) then back (branch m x) (slot m (x+1) y)
      else slot m (x+1) y) = slot m x y ∧
    (fork (pos m x) → branch m x → slot m (x+1) y < 13) := by
  have hf : fork (pos m x) = true ↔ x%8 = 7 ∧ x/8+1 < m := by
    simp only [fork, pos, Bool.or_eq_true, beq_iff_eq]
    repeat' first | contradiction | omega | split
  simp only [hf, branch, decide_eq_true_eq]
  by_cases ha : x%8 = 7 ∧ x/8+1 < m
  · rw [if_pos ha]
    unfold slot
    simp only [back, decide_eq_true_eq]
    repeat' first | contradiction | omega | split
  · rw [if_neg ha]
    unfold slot
    repeat' first | contradiction | omega | split

end Orders
