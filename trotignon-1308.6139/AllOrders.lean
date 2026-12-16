import WangMinimum
import OrdersObstructions

/-!
# Exact orders for Trotignon 3.2 and Wang 6.24

The same graph works for both conjectures at every admissible order.
The earlier finite lower bounds are used only in the two converse implications.
-/
namespace Orders
open Trotignon

def graph (m n : ℕ) : SimpleGraph (Fin n) where
  Adj := Link m
  symm := ⟨fun _ _ h => swap h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {m n : ℕ}

theorem self_complementary (hm : 2 ≤ m) (hn : n = 8*m ∨ n = 8*m+4) :
    IsSelfComplementary (graph m n) := by
  let f : Fin n → Fin n := fun u => ⟨flip m u,flip_bound hn u.isLt⟩
  have h4 (u : Fin n) : f (f (f (f u))) = u :=
    Fin.ext (flip_four (m := m) (x := u.val) (by omega))
  let e : Equiv.Perm (Fin n) := ⟨f,fun x => f (f (f x)),h4,h4⟩
  refine ⟨e,fun u v h => ?_⟩
  have h' : e u ≠ e v := e.injective.ne h
  have hne : adj m u v ≠ adj m (flip m u) (flip m v) := by
    have hu : u.val ≠ v.val := fun a => h (Fin.ext a)
    rcases lt_or_gt_of_ne hu with a|a
    · exact flip_pairs hm a (by omega)
    · rw [adj_swap m u v,adj_swap m (flip m u) (flip m v)]
      exact flip_pairs hm a (by omega)
  change Link m u v ↔ ¬ Link m (e u) (e v)
  simp only [Link,h,h',ne_eq,not_false_eq_true,true_and]
  change adj m u v = true ↔ ¬ adj m (flip m u) (flip m v) = true
  cases a : adj m u v <;> cases b : adj m (flip m u) (flip m v) <;> simp_all only [Bool.false_eq_true,
    not_true_eq_false,not_false_eq_true,ne_eq]

theorem common (hm : 2 ≤ m) (hn : n = 8*m ∨ n = 8*m+4) :
    IsSelfComplementary (graph m n) ∧ ¬ HasInducedC5 (graph m n) ∧
    ¬ HasSkewPartition (graph m n) ∧ ¬ HasSymmetricPartition (graph m n) := by
  refine ⟨self_complementary hm hn,?_,?_,?_⟩
  · rintro ⟨p,hp,h⟩
    exact no_cycle hm hn p hp h
  · rintro ⟨p,hp,h01,h23⟩
    exact no_skew hm hn p hp h01 h23
  · rintro ⟨p,hp,h03,h12,h01,h23⟩
    exact no_sym hm hn p hp h03 h12 h01 h23

/-- A single witness for both conjectures at each positive multiple of four from 16. -/
theorem joint_all_orders (n : ℕ) (hn : 16 ≤ n) (hd : 4 ∣ n) :
    ∃ G : SimpleGraph (Fin n), IsSelfComplementary G ∧ ¬ HasInducedC5 G ∧
      ¬ HasSkewPartition G ∧ ¬ HasSymmetricPartition G ∧
      ¬ Wang.HasPartitionWith G (Wang.PreservesParts G) := by
  have h : n = 8*(n/8) ∨ n = 8*(n/8)+4 := by omega
  obtain ⟨hs,hc,hk,hy⟩ := common (by omega : 2 ≤ n/8) h
  refine ⟨graph (n/8) n,hs,hc,hk,hy,?_⟩
  rintro ⟨p,hp,hr|he,_⟩
  · exact hy (Wang.rectangle_iff.mp ⟨p,hp,hr⟩)
  · exact hk (Wang.diamond_iff.mp ⟨p,hp,he⟩)

end Orders

theorem Trotignon.counterexample_order_iff (n : ℕ) :
    Trotignon.CounterexampleOrder n ↔ 16 ≤ n ∧ 4 ∣ n := by
  constructor
  · exact fun h => ⟨Trotignon.no_smaller h,h.2.1⟩
  rintro ⟨hn,hd⟩
  obtain ⟨G,hs,hc,hk,hy,_⟩ := Orders.joint_all_orders n hn hd
  exact ⟨by omega,hd,G,hs,hc,hk,hy⟩

theorem Wang.counterexample_order624_iff (n : ℕ) :
    Wang.CounterexampleOrder624 n ↔ 16 ≤ n ∧ 4 ∣ n := by
  constructor
  · intro h
    refine ⟨Wang.no_smaller624 h,?_⟩
    obtain ⟨_,⟨k,hk⟩,G,⟨s,hs⟩,_⟩ := h
    change Equiv.Perm (Fin n) at s
    change Trotignon.Minimality.Anti G s at hs
    have ub := s.sum_cycleType_le
    rw [Fintype.card_fin] at ub
    have lb := hs.size
    have hd : 4 ∣ s.cycleType.sum := Multiset.dvd_sum (fun _ hm => (hs.four hm).1)
    omega
  · rintro ⟨hn,hd⟩
    obtain ⟨G,hs,hc,_,_,hw⟩ := Orders.joint_all_orders n hn hd
    exact ⟨by omega,⟨n/2,by omega⟩,G,hs,hc,hw⟩

#print axioms Orders.joint_all_orders
#print axioms Trotignon.counterexample_order_iff
#print axioms Wang.counterexample_order624_iff
