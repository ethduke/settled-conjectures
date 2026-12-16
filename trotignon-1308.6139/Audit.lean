import WangCount
import TrotignonUnique
import AllOrders
import GapAudit
import ExpGrowth

/-! Publication audit. Link the older classification and existence statements to
the quotients in the asymptotic result without trusting informal identification. -/
namespace PublicationAudit
open Trotignon Gap SimpleGraph

theorem T16 : T 16 = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨Quotient.mk (isoOn badT) ⟨G16,G16_counterexample⟩, ?_⟩
  intro y
  refine Quotient.inductionOn y ?_
  rintro ⟨G,a,b,c,d⟩
  exact Quotient.sound (s := isoOn badT) (unique_minimum.2 G a b c d)

theorem W16 : W 16 = 443 := Wang.exact_minimum624.2

theorem excess16 : W 16 - T 16 = 442 := by rw [W16,T16]

theorem common (n : ℕ) :
    (∃ G : SimpleGraph (Fin n), badT G ∧ badW G) ∧ 0 < n ∧ 4 ∣ n ↔
      16 ≤ n ∧ 4 ∣ n := by
  constructor
  · rintro ⟨⟨G,h,_⟩,pos,d⟩
    exact (counterexample_order_iff n).mp ⟨pos,d,G,h⟩
  · rintro ⟨h,d⟩
    obtain ⟨G,a,b,c,f,g⟩ := Orders.joint_all_orders n h d
    exact ⟨⟨G,⟨a,b,c,f⟩,a,b,g⟩,by omega,d⟩

theorem published_bounds (n : ℕ) (hn : 4096 ≤ n) (h : 4 ∣ n) :
    2^((n^2+127)/128) ≤ W n - T n ∧ W n - T n ≤ 2^(n^2) := by
  simpa only [sq] using Growth.explicit_bounds n hn h

#print axioms Trotignon.not_conjecture
#print axioms Wang.not_conjecture624
#print axioms Trotignon.smallest_counterexample
#print axioms Wang.smallest_counterexample624
#print axioms Trotignon.unique_minimum
#print axioms Wang.enumerate624
#print axioms T16
#print axioms W16
#print axioms excess16
#print axioms common
#print axioms Wang.counterexample_order624_iff
#print axioms Gap.cubic_bound
#print axioms Growth.factorial_bound
#print axioms published_bounds
#print axioms Growth.log_gap_theta
end PublicationAudit
