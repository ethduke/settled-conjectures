import OrdersInduction
import OrdersFlip
import OrdersCert0
import OrdersCert1
import OrdersCert2

/-! Interpretation of the three certificates, independent of Mathlib. -/
namespace Orders

set_option maxHeartbeats 2000000

variable {m n : Nat}

def Link (m : Nat) (u v : Fin n) : Prop := u ≠ v ∧ adj m u v = true

theorem adj_swap (m x y : Nat) : adj m x y = adj m y x := by
  by_cases h : x = y
  · rw [h]
  · unfold adj; repeat' first | rfl | omega | split

theorem swap {u v : Fin n} (h : Link m u v) : Link m v u :=
  ⟨Ne.symm h.1,by rw [adj_swap]; exact h.2⟩

theorem ordered {u v : Fin n} (h : u.val < v.val) :
    Link m u v ↔ arc m u v = true := by
  have e : u ≠ v := fun k => by subst v; omega
  simp [Link,e,adj,h]

def Sk (a b : Fin 4) (e : Bool) : Prop :=
  (a = 0 → b = 1 → e ≠ true) ∧ (a = 2 → b = 3 → e = true)

def Sy (a b : Fin 4) (e : Bool) : Prop :=
  (a = 0 → b = 3 → e ≠ true) ∧ (a = 1 → b = 2 → e ≠ true) ∧
  (a = 0 → b = 1 → e = true) ∧ (a = 2 → b = 3 → e = true)

theorem sk_ok : ∀ a b : Fin 4, ∀ e : Bool, Sk a b e → Sk b a e →
    (rel 0 a e).testBit b := by unfold Sk; decide +kernel
theorem sy_ok : ∀ a b : Fin 4, ∀ e : Bool, Sy a b e → Sy b a e →
    (rel 1 a e).testBit b := by unfold Sy; decide +kernel
theorem cy_ok : ∀ a b : Fin 5, ∀ e : Bool, a ≠ b →
    (e = true ↔ b = a+1 ∨ a = b+1) → (rel 2 a e).testBit b := by decide +kernel
theorem skip_ok : ∀ b : Fin 5, ∀ e : Bool, (rel 2 5 e).testBit b := by decide +kernel

section
variable (hm : 2 ≤ m) (hn : n = 8*m ∨ n = 8*m+4)
include hm hn

theorem no_partition {t : Nat} {d : Data} (V : Verified t d) (ht : width t = 4)
    (p : Fin n → Fin 4) (hp : ∀ z, ∃ u, p u = z)
    (h : ∀ u v : Fin n, u.val < v.val →
     (rel t (p u) (arc m u v)).testBit (p v)) : False := by
  let f (x : Nat) := if hx : x < n then (p ⟨x,hx⟩).val else 0
  apply exclude V hm hn f
  constructor
  · intro x hx
    left; simp [f,hx,ht]
  · intro z hz
    obtain ⟨u,hu⟩ := hp ⟨z,by omega⟩
    exact ⟨u,u.isLt,by simp [f,hu]⟩
  · intro x y e hy _
    have hx : x < n := by omega
    simpa [f,hx,hy] using h ⟨x,hx⟩ ⟨y,hy⟩ e

theorem no_skew (p : Fin n → Fin 4) (hp : ∀ z, ∃ u, p u = z)
    (h01 : ∀ u v, p u = 0 → p v = 1 → ¬Link m u v)
    (h23 : ∀ u v, p u = 2 → p v = 3 → Link m u v) : False := by
  apply no_partition hm hn (t := 0) (d := data0) ⟨init0,all0⟩ rfl p hp
  intro u v e
  have E := (ordered (m := m) e)
  exact sk_ok _ _ _ ⟨fun a b k => h01 u v a b (E.mpr k),fun a b => E.mp (h23 u v a b)⟩
    ⟨fun a b k => h01 v u a b (swap (E.mpr k)),fun a b => E.mp (swap (h23 v u a b))⟩

theorem no_sym (p : Fin n → Fin 4) (hp : ∀ z, ∃ u, p u = z)
    (h03 : ∀ u v, p u = 0 → p v = 3 → ¬Link m u v)
    (h12 : ∀ u v, p u = 1 → p v = 2 → ¬Link m u v)
    (h01 : ∀ u v, p u = 0 → p v = 1 → Link m u v)
    (h23 : ∀ u v, p u = 2 → p v = 3 → Link m u v) : False := by
  apply no_partition hm hn (t := 1) (d := data1) ⟨init1,all1⟩ rfl p hp
  intro u v e
  have E := (ordered (m := m) e)
  exact sy_ok _ _ _
    ⟨fun a b k => h03 u v a b (E.mpr k),fun a b k => h12 u v a b (E.mpr k),
      fun a b => E.mp (h01 u v a b),fun a b => E.mp (h23 u v a b)⟩
    ⟨fun a b k => h03 v u a b (swap (E.mpr k)),fun a b k => h12 v u a b (swap (E.mpr k)),
      fun a b => E.mp (swap (h01 v u a b)),fun a b => E.mp (swap (h23 v u a b))⟩

theorem no_cycle (p : Fin 5 → Fin n) (hp : ∀ ⦃i j⦄, p i = p j → i = j)
    (h : ∀ i j : Fin 5, Link m (p i) (p j) ↔ j = i+1 ∨ i = j+1) : False := by
  classical
  let f (x : Nat) := if e : ∃ i, (p i).val = x then (Classical.choose e).val else 5
  have value (i : Fin 5) : f (p i) = i.val := by
    have e : ∃ j, (p j).val = (p i).val := ⟨i,rfl⟩
    rw [show f (p i) = _ from dif_pos e]
    exact congrArg Fin.val (hp (Fin.ext (Classical.choose_spec e)))
  have desc (x) : f x = 5 ∨ ∃ i, (p i).val = x := by
    by_cases e : ∃ i, (p i).val = x
    · exact .inr e
    · exact .inl (by simp [f,e])
  apply exclude (t := 2) (d := data2) ⟨init2,all2⟩ hm hn f
  constructor
  · intro x _
    rcases desc x with h5 | ⟨i,rfl⟩
    · exact .inr ⟨rfl,h5⟩
    · left; rw [value]; exact i.isLt
  · intro z hz
    let i : Fin 5 := ⟨z,hz⟩
    exact ⟨p i,(p i).isLt,value i⟩
  · intro x y e _ hy
    change f y < 5 at hy
    rcases desc y with h5 | ⟨j,rfl⟩
    · omega
    rw [value]
    rcases desc x with h5 | ⟨i,rfl⟩
    · rw [h5]; exact skip_ok j _
    rw [value]
    apply cy_ok i j
    · intro he; subst j; omega
    · exact (ordered e).symm.trans (h i j)

end
#print axioms no_cycle
#print axioms no_sym
#print axioms no_skew
#print axioms flip_pairs
end Orders
