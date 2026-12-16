import Std

/-!
A necessary condition for a four-part partition preserved by an antimorphism
of a twin expansion. Choose one vertex above each of 0,4,8,12. Follow the
chosen vertices for three steps. This picks a representative of every
fibre. They must respect all the required cross pairs. Moreover, for EACH
label there must be a fibre where a vertex of that label is compatible
with the representatives of all the OTHER fibres. We allow any labels
inside a fibre. We do not assume that the four-step walk returns to its
starting vertex, or that the representatives use every label.
-/
namespace GapCheck
abbrev V := Fin 16
abbrev C := Fin 4

def row (i : V) : Nat :=
  [34246,58721,9529,46484,9836,45846,35219,60489,
   26223,12592,39327,50368,26152,5054,39298,19691][i.val]!
def bit (i j : V) : Bool := (row i).testBit j.val
def four (a b c d : C) (i : C) : C :=
  if i == 0 then a else if i == 1 then b else if i == 2 then c else d
def step (p : C → C) (x : C) (k : Nat) : C :=
  if k = 0 then x else if k = 1 then p x else if k = 2 then p (p x) else p (p (p x))
def lab (p : C → C) (a b c d : C) (i : V) :=
  step p (if i.val < 4 then a else if i.val < 8 then b else if i.val < 12 then c else d) (i.val%4)
def pair (r : Bool) (x y : C) (e : Bool) : Bool :=
  if (x == 0 && y == 1) || (x == 1 && y == 0) then e
  else if (x == 2 && y == 3) || (x == 3 && y == 2) then e == r
  else if r && ((x == 0 && y == 2) || (x == 2 && y == 0) ||
      (x == 1 && y == 3) || (x == 3 && y == 1)) then !e
  else true

def fits (r : Bool) (s : V → C) (i : V) (x : C) : Bool :=
  (List.finRange 16).all fun j => i == j || pair r x (s j) (bit i j)

def passes (r : Bool) (s : V → C) : Bool :=
  ((List.finRange 16).all fun i => fits r s i (s i)) &&
  (List.finRange 4).all fun x => (List.finRange 16).any fun i => fits r s i x

def all4 (f : C → Bool) := f 0 && f 1 && f 2 && f 3

def test (p : C → C) : Bool :=
  all4 fun a => all4 fun b => all4 fun c => all4 fun d =>
    !(passes false (lab p a b c d) || passes true (lab p a b c d))

def subtest (a b : C) : Bool :=
  all4 fun c => all4 fun d =>
    a == b || a == c || a == d || b == c || b == d || c == d || test (four a b c d)

def check : Bool := all4 fun a => all4 (subtest a)

theorem intro4 {f : C → Bool} (a : f 0) (b : f 1) (c : f 2) (d : f 3) : all4 f := by
  unfold all4; rw [a,b,c,d]; rfl

set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem batch00 : subtest 0 0 = true := by decide +kernel
theorem batch01 : subtest 0 1 = true := by decide +kernel
theorem batch02 : subtest 0 2 = true := by decide +kernel
theorem batch03 : subtest 0 3 = true := by decide +kernel
theorem batch10 : subtest 1 0 = true := by decide +kernel
theorem batch11 : subtest 1 1 = true := by decide +kernel
theorem batch12 : subtest 1 2 = true := by decide +kernel
theorem batch13 : subtest 1 3 = true := by decide +kernel
theorem batch20 : subtest 2 0 = true := by decide +kernel
theorem batch21 : subtest 2 1 = true := by decide +kernel
theorem batch22 : subtest 2 2 = true := by decide +kernel
theorem batch23 : subtest 2 3 = true := by decide +kernel
theorem batch30 : subtest 3 0 = true := by decide +kernel
theorem batch31 : subtest 3 1 = true := by decide +kernel
theorem batch32 : subtest 3 2 = true := by decide +kernel
theorem batch33 : subtest 3 3 = true := by decide +kernel

theorem checked : check = true := by
  unfold check
  apply intro4
  · exact intro4 batch00 batch01 batch02 batch03
  · exact intro4 batch10 batch11 batch12 batch13
  · exact intro4 batch20 batch21 batch22 batch23
  · exact intro4 batch30 batch31 batch32 batch33


theorem cases4 : ∀ x : C, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide

theorem each {f : C → Bool} (h : all4 f) (x : C) : f x := by
  simp only [all4,Bool.and_eq_true] at h
  have := cases4 x
  rcases this with rfl | rfl | rfl | rfl
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

theorem reject (p : C → C) (hp : ∀ ⦃i j⦄, p i = p j → i = j)
    (a b c d : C) (r : Bool) : passes r (lab p a b c d) = false := by
  have H := each (each (each (each checked (p 0)) (p 1)) (p 2)) (p 3)
  have E : four (p 0) (p 1) (p 2) (p 3) = p := by
    funext i
    have := cases4 i
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  rw [E] at H
  have h : test p := by
    simp only [Bool.or_eq_true,beq_iff_eq] at H
    rcases H with (((((h|h)|h)|h)|h)|h)|h
    all_goals first | exact h | (have hx := hp h; contradiction)
  have w := each (each (each (each h a) b) c) d
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at w
  cases r
  · exact w.1
  · exact w.2

#print axioms checked
#print axioms reject
end GapCheck
