import WangUpper
import WangLower

/-!
# Exactly 443 minimum counterexamples to Wang's Conjecture 6.24

The type of counterexamples is defined by the original graph predicates.
The equivalence relation forgets vertex labels and retains no choice of
a complementing permutation. The statements give both an explicit list
with unique indices and the cardinality of the quotient.
-/
namespace Wang.Count
open SimpleGraph Trotignon Trotignon.Order16

theorem complete {G : Graph} (h : Bad G) : ∃ i : Index, Nonempty (G ≃g graph i) := by
  rcases classify h.1 with cov | ⟨k,e⟩
  · exact (h.2.2 (Wang.Minimality.conclusion cov h.2.1)).elim
  exact ⟨k,e (regularity k)⟩

theorem unique_index {G : Graph} (h : Bad G) : ∃! i : Index, Nonempty (G ≃g graph i) := by
  obtain ⟨k,⟨p⟩⟩ := complete h
  exact ⟨k,⟨p⟩,fun j ⟨q⟩ => distinct j k ⟨q.symm.trans p⟩⟩

abbrev Witness := {G : SimpleGraph (Fin 16) // Bad G}

def isomorphic : Setoid Witness where
  r G H := Nonempty (G.val ≃g H.val)
  iseqv := {
    refl := fun _ => ⟨SimpleGraph.Iso.refl⟩
    symm := fun ⟨p⟩ => ⟨p.symm⟩
    trans := fun ⟨p⟩ ⟨q⟩ => ⟨p.trans q⟩
  }

def classes := Quotient isomorphic

def representative (i : Index) : classes :=
  Quotient.mk isomorphic ⟨graph i,lower i⟩

theorem classification : Function.Bijective representative := by
  constructor
  · intro i j e
    exact distinct i j (Quotient.exact (s := isomorphic) e)
  · intro q
    refine Quotient.inductionOn q ?_
    intro G
    obtain ⟨i,⟨p⟩⟩ := complete G.property
    exact ⟨i,Quotient.sound (s := isomorphic) (show Nonempty (graph i ≃g G.val) from ⟨p.symm⟩)⟩

theorem cardinality : Nat.card classes = 443 := by
  rw [← Nat.card_congr (Equiv.ofBijective representative classification)]
  exact Nat.card_fin 443
end Wang.Count

namespace Wang
open SimpleGraph Trotignon

/-- Exactly 443 isomorphism classes at the least possible order. -/
theorem exact_minimum624 :
    IsLeast {n : ℕ | CounterexampleOrder624 n} 16 ∧
    Nat.card Count.classes = 443 :=
  ⟨smallest_counterexample624, Count.cardinality⟩

/-- A formulation using only the original predicates, isomorphisms and finite indices. -/
theorem enumerate624 :
    ∃ F : Fin 443 → SimpleGraph (Fin 16),
      (∀ i, IsSelfComplementary (F i) ∧ ¬ HasInducedC5 (F i) ∧
        ¬ HasPartitionWith (F i) (PreservesParts (F i))) ∧
      (∀ i j, Nonempty (F i ≃g F j) → i = j) ∧
      (∀ G : SimpleGraph (Fin 16), IsSelfComplementary G → ¬ HasInducedC5 G →
        ¬ HasPartitionWith G (PreservesParts G) → ∃! i, Nonempty (G ≃g F i)) :=
  ⟨Count.graph,Count.lower,Count.distinct,fun _ a b c => Count.unique_index ⟨a,b,c⟩⟩

#print axioms Wang.exact_minimum624
#print axioms Wang.enumerate624
end Wang
