import WangColumns
namespace Wang.Count
open Trotignon.Compact

def step (i : ℕ) := i / 4 * 4 + (i+1)%4

def fits (r k u : ℕ) : Bool :=
  all 16 fun i => all 16 fun j =>
    Nat.beq i j || Nat.beq ((column i j (edge r (ix u i) (ix u j)) >>> k) % 2) 1

def identity : ℕ := 0xfedcba9876543210
def regular (k r : ℕ) : Bool :=
  fits r k identity &&
  all 16 fun i => Nat.beq (edge r i i) 0 &&
    all 16 fun j => Nat.beq (edge r i j) (edge r j i) &&
      (Nat.beq i j || !Nat.beq (edge r i j) (edge r (step i) (step j)))

def total : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => total n f + f n

def countBits (r : ℕ) : ℕ := total 16 fun i => (r >>> i) % 2
def feature (r i j : ℕ) :=
  (32*countBits (row r j) + 2*countBits (row r i &&& row r j) + edge r i j + 1)^7
def color (r i : ℕ) := total 16 (feature r i)
def score (r : ℕ) := total 16 fun i => (color r i)^2

abbrev Pairs := List (ℕ × ℕ)
abbrev Certs := List (ℕ × ℕ × ℕ)

def terminal (r : ℕ) (done : Pairs) (data : Certs) : Bool :=
  data.any fun (k,u,v) =>
    (all 16 fun i => Nat.beq (ix v (ix u i)) i) &&
    (done.all fun (i,j) => Nat.beq (step j) (ix u (step (ix v i)))) &&
    fits r k u

def traverse (r s : ℕ) (data : Certs) : List ℕ → Pairs → Bool
  | [], done => terminal r done data
  | i::is, done =>
    all 16 fun j =>
      !(Nat.beq (color r i) (color s j) &&
        done.all fun (x,y) => !Nat.beq j y && Nat.beq (edge r i x) (edge s j y)) ||
      traverse r s data is ((i,j)::done)

def trial (r s : ℕ) (order : List ℕ) (data : Certs) :=
  (all 16 fun i => order.contains i) && order.all (fun i => Nat.blt i 16) &&
  traverse r s data order []

def checkOne (k : ℕ) (order : List ℕ) (data : Certs) : Bool :=
  let r := matrix k
  regular k r &&
  (Nat.beq k 48 || trial r r order data) &&
  (Nat.beq k 0 || Nat.beq k 174 || Nat.blt (score (matrix (k-1))) (score r))

end Wang.Count
