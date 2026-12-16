import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Defs

namespace Trotignon.Compact
open Equiv
abbrev V := Fin 16

/-- The counterexample's adjacency matrix, reused here to check leaf maps. -/
def target : V → ℕ := ![3934, 57665, 15481, 34565, 61669, 7700, 50071, 30800,
  41035, 48233, 33325, 62117, 2740, 52118, 10450, 12122]

def ix (z k : ℕ) := (z >>> (4*k)) % 16
def col (z k : ℕ) := (z >>> (2*k)) % 4
def query (w i j b : ℕ) := Nat.beq (Nat.land (Nat.shiftRight w (32*i+2*j+b)) 1) 1

def all : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && all n f

def ring (i j : ℕ) := Nat.beq i ((j+1)%5) || Nat.beq j ((i+1)%5)

def pent (w z : ℕ) : Bool :=
  all 5 fun i => all 5 fun j =>
    Nat.beq i j || (!Nat.beq (ix z i) (ix z j) &&
      query w (ix z i) (ix z j) (ring i j).toNat)

-- The four masks have one bit per vertex in even positions, for direct
-- comparison with the corresponding row of the pair certificate.
def group (m c : ℕ) := (m >>> (32*c)) % 4294967296

def part (w z m : ℕ) (rect : Bool) : Bool :=
  (all 4 fun i => Nat.beq (col z (ix (z >>> 32) i)) i) &&
  all 16 fun i =>
    let c := col z i
    let y := w >>> (32*i)
    let has := fun b t => Nat.beq (Nat.land (y >>> b) (group m t)) (group m t)
    query (group m c) 0 i 0 &&
    (if Nat.beq c 0 then has rect.toNat 1 else true) &&
    (if Nat.beq c 2 then has 1 3 else true) &&
    (if rect && Nat.beq c 0 then has 0 3 else true) &&
    (if rect && Nat.beq c 1 then has 0 2 else true)

def iso (w z : ℕ) : Bool :=
  all 16 fun i => all 16 fun j =>
    Nat.beq i j || (!Nat.beq (ix z i) (ix z j) &&
      query w i j ((target (Fin.ofNat 16 (ix z i)) >>> ix z j) % 2))

inductive Cert where
  | leaf (z m : ℕ)
  | fork (q : ℕ) (l r : Cert)

/-- The lookup table for a branch has a pair of orbit masks, one per answer. -/
abbrev Table := ℕ → Bool → ℕ

def verify (t : Table) : Cert → ℕ → Bool
  | .leaf z m, w =>
    if Nat.beq (z%4) 0 then pent w (z >>> 2) else
    if Nat.beq (z%4) 3 then iso w (z >>> 2) else
    part w (z >>> 2) m (Nat.beq (z%4) 2)
  | .fork q l r, w =>
    verify t l (Nat.lor w (t q false)) && verify t r (Nat.lor w (t q true))

end Trotignon.Compact
