import OrdersScan

/-! A complementing permutation of order four. The finite identities below
check the actual edge table used by the scanner, including both boundaries. -/
namespace Orders
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def rot (r : Nat) := if r < 4 then r+4 else (r+2)%4
def turn (r : Nat) := (r+1)%4
def flip (m x : Nat) :=
  if x < 8*m then 8*(m-1-x/8)+rot (x%8) else 8*m+turn (x-8*m)
def adj (m x y : Nat) := if x < y then arc m x y else arc m y x

def level (a b : Bool) : Nat := if a then 0 else if b then 16 else 8
def within (a b : Bool) (r s : Nat) :=
  if r < s then edge (level a b+r) (5+s) else edge (level a b+s) (5+r)
def across (a b next : Bool) (r s : Nat) :=
  edge (level a false+r) ((if next then (if b then 21 else 13)
    else (if b then 37 else 29))+s)
def added (r s : Nat) :=
  if r < s then edge (24+r) (1+s) else edge (24+s) (1+r)

theorem within_flip : ∀ (a b : Bool) (r s : Fin 8), r ≠ s →
    within a b r s ≠ within b a (rot r) (rot s) := by decide +kernel
theorem across_flip : ∀ (a b k : Bool) (r s : Fin 8),
    across a b k r s ≠ across b a k (rot s) (rot r) := by decide +kernel
theorem mixed_flip : ∀ (a b : Bool) (r : Fin 8) (s : Fin 4), ¬(a ∧ b) →
    edge (level a b+r.val) (1+s.val) ≠ edge (level b a+rot r) (1+turn s) := by decide +kernel
theorem added_flip : ∀ (r s : Fin 4), r ≠ s → added r s ≠ added (turn r) (turn s) := by
  decide +kernel

variable {m x y n : Nat}

theorem flip_old (h : x < 8*m) :
    flip m x < 8*m ∧ flip m x / 8 = m-1-x/8 ∧ flip m x % 8 = rot (x%8) := by
  have : rot (x%8) < 8 := by unfold rot; split <;> omega
  rw [flip,if_pos h]; omega

theorem flip_extra (h : 8*m ≤ x) :
    8*m ≤ flip m x ∧ flip m x < 8*m+4 ∧ flip m x - 8*m = turn (x-8*m) := by
  rw [flip,if_neg (by omega : ¬x < 8*m)]; unfold turn; omega

theorem flip_bound (hn : n = 8*m ∨ n = 8*m+4) (hx : x < n) : flip m x < n := by
  by_cases h : x < 8*m
  · have := flip_old h; omega
  · have := flip_extra (by omega : 8*m ≤ x); omega

theorem flip_four (hx : x < 8*m+4) : flip m (flip m (flip m (flip m x))) = x := by
  by_cases h : x < 8*m
  · obtain ⟨h1,q1,r1⟩ := flip_old h
    obtain ⟨h2,q2,r2⟩ := flip_old h1
    obtain ⟨h3,q3,r3⟩ := flip_old h2
    obtain ⟨_,q4,r4⟩ := flip_old h3
    have E : ∀ i : Fin 8, rot (rot (rot (rot i))) = i.val := by decide
    rw [r3,r2,r1,E ⟨x%8, by omega⟩] at r4
    change flip m (flip m (flip m (flip m x))) % 8 = x%8 at r4
    omega
  · obtain ⟨h1,_,r1⟩ := flip_extra (by omega : 8*m ≤ x)
    obtain ⟨h2,_,r2⟩ := flip_extra h1
    obtain ⟨h3,_,r3⟩ := flip_extra h2
    obtain ⟨_,_,r4⟩ := flip_extra h3
    unfold turn at *
    omega

def firstCol (x : Nat) := decide (x/8 = 0)
def lastCol (m x : Nat) := decide (x/8+1 = m)
def nextCol (x y : Nat) := decide (x/8+1 = y/8)

theorem pos_old (h : x < 8*m) :
    pos m x = level (firstCol x) (lastCol m x) + x%8 := by
  simp only [pos,level,firstCol,lastCol,decide_eq_true_eq]
  repeat' first | omega | split

theorem flags (h : x < 8*m) :
    firstCol (flip m x) = lastCol m x ∧ lastCol m (flip m x) = firstCol x := by
  have := flip_old h
  simp only [firstCol,lastCol,decide_eq_decide]
  constructor <;> omega

theorem same_adj (h : x < 8*m) (e : x/8 = y/8) :
    adj m x y = within (firstCol x) (lastCol m x) (x%8) (y%8) := by
  have hy : y < 8*m := by omega
  simp only [adj,arc,slot,within,pos_old h,pos_old hy,firstCol,lastCol,e,
    show ¬x ≥ 8*m by omega,show ¬y ≥ 8*m by omega,↓reduceIte]
  split <;> rename_i k
  · rw [if_pos (by omega : x%8 < y%8)]
  · rw [if_neg (by omega : ¬x%8 < y%8)]

theorem diff_adj (hy : y < 8*m) (e : x/8 < y/8) :
    adj m x y = across (firstCol x) (lastCol m y) (nextCol x y) (x%8) (y%8) := by
  have hx : x < 8*m := by omega
  have h : lastCol m x = false := by simp [lastCol]; omega
  rw [adj,if_pos (by omega : x < y),arc,pos_old hx,h,slot,
    if_neg (by omega : ¬y ≥ 8*m),if_neg (by omega : ¬x/8 = y/8)]
  simp only [across,nextCol,lastCol,decide_eq_true_eq]
  split <;> rfl

theorem mix_adj (hx : x < 8*m) (hy : 8*m ≤ y) :
    adj m x y = edge (level (firstCol x) (lastCol m x)+x%8) (1+(y-8*m)) := by
  rw [adj,if_pos (by omega : x < y),arc,pos_old hx,slot,if_pos hy]

theorem end_adj (hx : 8*m ≤ x) (hy : 8*m ≤ y) :
    adj m x y = added (x-8*m) (y-8*m) := by
  simp only [adj,arc,pos,slot,added,hx,hy,↓reduceIte]
  split <;> rename_i k
  · rw [if_pos (by omega : x-8*m < y-8*m)]
  · rw [if_neg (by omega : ¬x-8*m < y-8*m)]

theorem flip_pairs (hm : 2 ≤ m) (h : x < y) (hy : y < 8*m+4) :
    adj m x y ≠ adj m (flip m x) (flip m y) := by
  by_cases hx : x < 8*m
  · obtain ⟨hx',qx,rx⟩ := flip_old hx
    obtain ⟨ax,bx⟩ := flags hx
    by_cases hyo : y < 8*m
    · obtain ⟨hy',qy,ry⟩ := flip_old hyo
      obtain ⟨ay,_⟩ := flags hyo
      by_cases e : x/8 = y/8
      · rw [same_adj hx e,same_adj hx' (by omega : flip m x/8 = flip m y/8),ax,bx,rx,ry]
        exact within_flip _ _ ⟨x%8,by omega⟩ ⟨y%8,by omega⟩ (fun he => by
          have he' : x%8 = y%8 := congrArg Fin.val he; omega)
      · have en : nextCol (flip m y) (flip m x) = nextCol x y := by
          simp only [nextCol,decide_eq_decide]; omega
        have swap : adj m (flip m x) (flip m y) = adj m (flip m y) (flip m x) := by
          unfold adj; repeat' first | rfl | omega | split
        rw [diff_adj hyo (by omega : x/8 < y/8),swap,
          diff_adj hx' (by omega : flip m y/8 < flip m x/8),ay,bx,en,ry,rx]
        exact across_flip _ _ _ ⟨x%8,by omega⟩ ⟨y%8,by omega⟩
    · have hyb : 8*m ≤ y := by omega
      obtain ⟨hy',_,ry⟩ := flip_extra hyb
      rw [mix_adj hx hyb,mix_adj hx' hy',ax,bx,rx,ry]
      apply mixed_flip _ _ ⟨x%8,by omega⟩ ⟨y-8*m,by omega⟩
      simp only [firstCol,lastCol,decide_eq_true_eq]; omega
  · have hxb : 8*m ≤ x := by omega
    have hyb : 8*m ≤ y := by omega
    obtain ⟨hx',_,rx⟩ := flip_extra hxb
    obtain ⟨hy',_,ry⟩ := flip_extra hyb
    rw [end_adj hxb hyb,end_adj hx' hy',rx,ry]
    exact added_flip ⟨x-8*m,by omega⟩ ⟨y-8*m,by omega⟩ (fun he => by
      have he' : x-8*m = y-8*m := congrArg Fin.val he; omega)

end Orders
