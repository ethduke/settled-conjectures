import Std

/-! A finite invariant checker. The data generator is outside the trusted base.
The low five bits record labels seen. Each of the 44 remaining fields is a
set of labels that an unprocessed vertex may still receive. -/
namespace Orders

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => every f n && f n

theorem every_spec {n : Nat} {f : Nat → Bool} (h : every f n) {i} (hi : i < n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [every, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e ▸ h.2
    · exact ih h.1 (by omega)

def width (t : Nat) := if t = 2 then 5 else 4
def here (q : Nat) := if q < 24 then 5 + q%8 else 1 + (q-24)
def bits (s j : Nat) := (s >>> (5*j)) % 2^5
def row (q : Nat) : Nat := (0x40000000000000000000000c00000000007000000000018000000030340000000181800000000c0c00000000642000000000c0c00000000642f3f3f3f300779f9b9b9803bf3f3f3f3035f9f9b9b981ac0c0c4c4c04606060606420c0c0c4c4c0460606060642e3f3e3f300679f9b9b9803af3f2f3f3025f9f9b9b981ac0c0c4c4c04616061606430c0c0c4c4c0470607060652 >>> (45*q)) % 2^45
def edge (q j : Nat) : Bool := (row q).testBit j
def relevant (q j : Nat) : Bool :=
  if q < 24 then decide (1 ≤ j ∧ j ≤ 4 ∨ here q < j ∧ (q < 16 ∨ j < 13))
  else decide (here q < j ∧ j < 5)

def rel (t c : Nat) (e : Bool) : Nat := (0xffd26a0d512e24c7bdef72da75b8ed7bdef7ade773daf >>> (5*(12*t+2*c+e.toNat))) % 2^5
def permit (t s q c : Nat) : Bool :=
  (decide (c < width t) && s.testBit (5*here q+c)) || (t == 2 && c == 5)

def put (s mask c : Nat) : Nat :=
  (s &&& mask) ||| (if c < 5 then 2^c else 0)

def fork (q : Nat) : Bool := q == 7 || q == 15
def dest (q : Nat) (b : Bool) : Nat := if fork q then (if b then 16 else 8) else q+1

/-- At a column boundary, retain the end vertices, promote the next
column of the chosen kind and duplicate the distant fields if needed. -/
def advance (s : Nat) (b : Bool) : Nat :=
  if b then (s % 2^25) ||| (((s >>> 105) % 2^40) <<< 25)
  else (s % 2^25) ||| (((s >>> 65) % 2^40) <<< 25) |||
    ((s >>> 145) <<< 65) ||| ((s >>> 145) <<< 145)

def move (q s : Nat) (b : Bool) : Nat := if fork q then advance s b else s
structure Block where
  size : Nat
  states : Nat
  masks : Nat
  hints : Nat

abbrev Data := Nat → Block
def state (a : Block) (i : Nat) := (a.states >>> (225*i)) % 2^225
def filterAt (a : Block) (c : Nat) := (a.masks >>> (225*c)) % 2^225
def hint (a : Block) (i c : Nat) (b : Bool) :=
  (a.hints >>> (10*(12*i+2*c+b.toNat))) % 1024
def covers (a : Block) (i s : Nat) : Bool :=
  decide (i < a.size) && (s &&& state a i == s)
def checkMove (d : Data) (q i c : Nat) (b : Bool) : Bool :=
  covers (d (dest q b)) (hint (d q) i c b)
    (move q (put (state (d q) i) (filterAt (d q) c) c) b)
def checks (t : Nat) (d : Data) (q i : Nat) : Bool :=
  (if q == 24 || q == 28 then
    (state (d q) i % 2^(width t)) != 2^(width t)-1 else true) &&
  (if q == 28 then true else every (fun c =>
    if permit t (state (d q) i) q c then
      checkMove d q i c false && (if fork q then checkMove d q i c true else true)
    else true) 6)
def masksOK (t : Nat) (a : Block) (q : Nat) : Bool :=
  every (fun c => (bits (filterAt a c) 0 == 31) &&
    every (fun j => if relevant q j then
      bits (filterAt a c) j == rel t c (edge q j) else true) 45) 6
def initial (t : Nat) (d : Data) : Bool :=
  decide (0 < (d 0).size) && every (fun j =>
    if j == 0 then true else bits (state (d 0) 0) j == 2^(width t)-1) 45
def valid (t : Nat) (d : Data) (q : Nat) : Bool :=
  (if q == 28 then true else masksOK t (d q) q) && every (checks t d q) (d q).size

end Orders
