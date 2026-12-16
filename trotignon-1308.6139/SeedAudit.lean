import WangLower
import ExpFinite

namespace PublicationAudit
open Growth Wang.Count
set_option maxHeartbeats 0
set_option maxRecDepth 8192
lemma adjacency (k : Index) :
    (graph k).Adj = fun x y : Fin 16 => edge (raw k) x y = 1 := by
  funext x y
  exact propext (rep (regularity k) x y)

/-- The previous candidate cannot use the two-round certificate unchanged. -/
theorem seed2_obstacle : ¬ TwoSteps (graph 2).Adj 0 14 1 := by
  rw [adjacency]
  unfold TwoSteps Growth.Sep
  decide +kernel

/-- This is only a property of the finite seed, not a Berge extension theorem. -/
theorem seed5_closure : ∀ i j k : Fin 16, i ≠ j → TwoSteps (graph 5).Adj i j k := by
  rw [adjacency]
  unfold TwoSteps Growth.Sep
  decide +kernel

#print axioms seed2_obstacle
#print axioms seed5_closure
end PublicationAudit
