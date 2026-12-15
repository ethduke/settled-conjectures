import WangColumns
namespace Wang.Count
open Trotignon.Compact
abbrev Paint := Fin 16 → Fin 4
abbrev Act := Fin 4 → Fin 4

def tint (t : Act) (a b c d : Fin 4) : Paint :=
  ![a,t a,t (t a),t (t (t a)), b,t b,t (t b),t (t (t b)),
    c,t c,t (t c),t (t (t c)), d,t d,t (t d),t (t (t d))]

def pick (x i : ℕ) : Fin 16 := ⟨ix x i, Nat.mod_lt _ (by decide)⟩
def rule (rect : Bool) (a b : Fin 4) (v : ℕ) : Bool :=
  (a == 0 && b == 1 && v == 1) ||
  (rect && a == 0 && b == 2 && v == 0) ||
  (rect && a == 3 && b == 2 && v == 1) ||
  (rect && a == 3 && b == 1 && v == 0) ||
  (!rect && a == 2 && b == 3 && v == 0)

def eliminate (p : Paint) (rect : Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, w => Nat.beq w 0
  | n+1, z, w =>
    Nat.beq w 0 ||
      (rule rect (p (pick z 0)) (p (pick z 1)) ((z >>> 8)%2) &&
       eliminate p rect n (z >>> 9) (w &&& column (ix z 0) (ix z 1) ((z >>> 8)%2)))

def whole := yes 0 1 ||| no 0 1

def veto (p : Paint) (z : ℕ) : Bool :=
  if z < 4 then all 16 fun i => !(p (Fin.ofNat 16 i) == Fin.ofNat 4 z)
  else eliminate p false 9 ((z-4)%1237940039285380274899124224) whole &&
       eliminate p true 9 ((z-4) >>> 90) whole

def seeds (t : Act) (data : ℕ) : Bool :=
  all 4 fun a => all 4 fun b => all 4 fun c => all 4 fun d =>
    veto (tint t (Fin.ofNat 4 a) (Fin.ofNat 4 b) (Fin.ofNat 4 c) (Fin.ofNat 4 d))
      ((data >>> (180*(a+4*b+16*c+64*d))) % (2^180))

def Pass (t : Act) := ∃ data, seeds t data = true
end Wang.Count
