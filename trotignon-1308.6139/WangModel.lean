import WangTests
import WangMinimum
import Order16Check

namespace Wang.Count
open SimpleGraph Trotignon Trotignon.Order16 Equiv
open Trotignon.Compact hiding V
abbrev Index := Fin 443
abbrev raw (k : Index) := matrix k.val

def Represents (r : ℕ) (G : Graph) :=
  ∀ i j : V, G.Adj i j ↔ edge r i j = 1

lemma binary (r i j : ℕ) : edge r i j = 0 ∨ edge r i j = 1 := by
  unfold edge
  omega

lemma entry {r k : ℕ} (h : regular k r = true) (i j : V) :
    edge r i i = 0 ∧ edge r i j = edge r j i ∧
    (i ≠ j → edge r i j ≠ edge r (step i) (step j)) := by
  have a := all_ok (Bool.and_eq_true_iff.mp h).2 i i.isLt
  rw [Bool.and_eq_true, Nat.beq_eq] at a
  have b := all_ok a.2 j j.isLt
  simp only [Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true, Bool.not_eq_true'] at b
  exact ⟨a.1,b.1,fun n => fun e => by have z := b.2.resolve_left (fun e => n (Fin.ext e)); simp [e] at z⟩

def graph (k : Index) : Graph :=
  if h : regular k (raw k) = true then
   { Adj := fun i j => edge (raw k) i j = 1
     symm := ⟨fun i j e => ((entry h i j).2.1.symm.trans e)⟩
     loopless := ⟨fun i e => by have v := (entry h i i).1; omega⟩ }
  else ⊥

lemma rep {k : Index} (h : regular k (raw k) = true) : Represents (raw k) (graph k) := by
  unfold graph
  rw [dif_pos h]
  exact fun _ _ => Iff.rfl

lemma rot_step (i : V) : (s4444 i).val = step i :=
  (by decide : ∀ i : V, (s4444 i).val = step i) i

def rotate (k : Index) (h : regular k (raw k) = true) : graph k ≃g (graph k)ᶜ where
  toEquiv := s4444
  map_rel_iff' := by
    intro i j
    by_cases e : i = j
    · subst i; simp
    rw [compl_adj, rep h, rep h, rot_step, rot_step, and_iff_right (s4444.injective.ne e)]
    have a := (entry h i j).2.2 e
    have b := binary (raw k) i j
    have c := binary (raw k) (step i) (step j)
    omega

lemma kbit (m k : ℕ) : (m >>> k) % 2 = 1 ↔ m.testBit k = true := by
  rw [Nat.testBit]
  simp

lemma fixedId (i : V) : ix identity i = i.val :=
  (by decide : ∀ i : V, ix identity i = i.val) i

def Covers (G : Graph) (k : ℕ) : Prop :=
  ∀ i j : V, i ≠ j →
    (G.Adj i j → (yes i j).testBit k = true) ∧
    (¬ G.Adj i j → (no i j).testBit k = true)

lemma fits_ok {r k u : ℕ} {G : Graph} (hr : Represents r G) (h : fits r k u = true)
    (f : Perm V) (hf : ∀ i : V, (f i).val = ix u i) :
    Covers (Trotignon.Minimality.pull G f) k := by
  intro i j ne
  have b := all_ok (all_ok h i i.isLt) j j.isLt
  rw [Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq,← hf i,← hf j] at b
  have e := (kbit _ _).mp (b.resolve_left fun v => ne (Fin.ext v))
  change (G.Adj (f i) (f j) → _) ∧ (¬G.Adj (f i) (f j) → _)
  rw [hr]
  rcases binary r (f i) (f j) with v|v <;> rw [v] at e ⊢
  · exact ⟨by simp,fun _ => e⟩
  · exact ⟨fun _ => e,by simp⟩

lemma covers_id {k : Index} (h : regular k (raw k) = true) : Covers (graph k) k :=
  fits_ok (rep h) (Bool.and_eq_true_iff.mp h).1 (Equiv.refl _) (fun i => (fixedId i).symm)

end Wang.Count
