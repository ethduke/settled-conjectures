import TrotignonSelfComplementary

/-!
# Wang's Conjecture 6.24 fails on Trotignon.G16

Shenghua Wang, T-perfect graphs and self-complementary graphs (2024).
https://theses.lib.polyu.edu.hk/bitstream/200/12986/3/7437.pdf
Printed pages 23–24 (induced containment), 19 (partition symmetry), 94
(rectangle and diamond), 95 (a permutation of parts), 121 (Conjecture 6.24).

Labels 0,1,2,3 stand for Wang's V₁,V₂,V₃,V₄ in that order. A surjective
labelling assigns each vertex to exactly one of four nonempty parts.
The obstruction survives every additional condition on the partition.
-/

namespace Wang
open Trotignon SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The four prescribed cross-part relations of a rectangle, in Wang's order. -/
def Rectangle (G : SimpleGraph V) (p : V → Fin 4) : Prop :=
  (∀ u v, p u = 0 → p v = 1 → G.Adj u v) ∧
  (∀ u v, p u = 0 → p v = 2 → ¬ G.Adj u v) ∧
  (∀ u v, p u = 3 → p v = 2 → G.Adj u v) ∧
  (∀ u v, p u = 3 → p v = 1 → ¬ G.Adj u v)

/-- The two prescribed cross-part relations of a diamond, in Wang's order. -/
def Diamond (G : SimpleGraph V) (p : V → Fin 4) : Prop :=
  (∀ u v, p u = 0 → p v = 1 → G.Adj u v) ∧
  (∀ u v, p u = 2 → p v = 3 → ¬ G.Adj u v)

/-- An isomorphism to the complement preserves the four parts as an unordered
family. It may permute their labels. -/
def PreservesParts (G : SimpleGraph V) (p : V → Fin 4) : Prop :=
  ∃ (σ : G ≃g Gᶜ) (τ : Equiv.Perm (Fin 4)), ∀ v, p (σ v) = τ (p v)

/-- Label the old classes 0,1,3,2 as A,B,C,D. -/
private def rectOrder : Equiv.Perm (Fin 4) where
  toFun := ![0,1,3,2]
  invFun := ![0,1,3,2]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

/-- Label the old classes 2,3,0,1 as A,B,C,D. -/
private def diamondOrder : Equiv.Perm (Fin 4) where
  toFun := ![2,3,0,1]
  invFun := ![2,3,0,1]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

private lemma oldLabel {p : V → Fin 4} (e : Equiv.Perm (Fin 4)) {v : V} {i : Fin 4}
    (h : (e ∘ p) v = i) : p v = e.symm i :=
  (e.eq_symm_apply).mpr h

/-- Existence of an ordinary rectangle is exactly Trotignon's symmetric partition. -/
theorem rectangle_iff :
    (∃ p, Function.Surjective p ∧ Rectangle G p) ↔ HasSymmetricPartition G := by
  constructor
  · rintro ⟨p, hp, h01, h02, h32, h31⟩
    refine ⟨rectOrder ∘ p, rectOrder.surjective.comp hp, ?_, ?_, ?_, ?_⟩
    · exact fun u v hu hv => h02 u v (oldLabel rectOrder hu) (oldLabel rectOrder hv)
    · exact fun u v hu hv h => h31 v u (oldLabel rectOrder hv) (oldLabel rectOrder hu) h.symm
    · exact fun u v hu hv => h01 u v (oldLabel rectOrder hu) (oldLabel rectOrder hv)
    · exact fun u v hu hv => h32 u v (oldLabel rectOrder hu) (oldLabel rectOrder hv)
  · rintro ⟨p, hp, h03, h12, h01, h23⟩
    refine ⟨rectOrder ∘ p, rectOrder.surjective.comp hp, ?_, ?_, ?_, ?_⟩
    · exact fun u v hu hv => h01 u v (oldLabel rectOrder hu) (oldLabel rectOrder hv)
    · exact fun u v hu hv => h03 u v (oldLabel rectOrder hu) (oldLabel rectOrder hv)
    · exact fun u v hu hv => h23 u v (oldLabel rectOrder hu) (oldLabel rectOrder hv)
    · exact fun u v hu hv h => h12 v u (oldLabel rectOrder hv) (oldLabel rectOrder hu) h.symm

/-- Existence of an ordinary diamond is exactly Trotignon's skew partition. -/
theorem diamond_iff :
    (∃ p, Function.Surjective p ∧ Diamond G p) ↔ HasSkewPartition G := by
  constructor
  · rintro ⟨p, hp, h01, h23⟩
    refine ⟨diamondOrder ∘ p, diamondOrder.surjective.comp hp, ?_, ?_⟩
    · exact fun u v hu hv => h23 u v (oldLabel diamondOrder hu) (oldLabel diamondOrder hv)
    · exact fun u v hu hv => h01 u v (oldLabel diamondOrder hu) (oldLabel diamondOrder hv)
  · rintro ⟨p, hp, h01, h23⟩
    refine ⟨diamondOrder ∘ p, diamondOrder.surjective.comp hp, ?_, ?_⟩
    · exact fun u v hu hv => h23 u v (oldLabel diamondOrder hu) (oldLabel diamondOrder hv)
    · exact fun u v hu hv => h01 u v (oldLabel diamondOrder hu) (oldLabel diamondOrder hv)

/-- Wang's conclusion with a parameter for any extra property of the partition. -/
def HasPartitionWith (G : SimpleGraph V) (extra : (V → Fin 4) → Prop) : Prop :=
  ∃ p, Function.Surjective p ∧ (Rectangle G p ∨ Diamond G p) ∧ extra p

/-- The obstruction already holds after forgetting all extra conditions. -/
theorem G16_no_partition (extra : (Fin 16 → Fin 4) → Prop) :
    ¬ HasPartitionWith G16 extra := by
  obtain ⟨_, _, noSkew, noSym⟩ := G16_counterexample
  rintro ⟨p, hp, h | h, _⟩
  · exact noSym (rectangle_iff.mp ⟨p, hp, h⟩)
  · exact noSkew (diamond_iff.mp ⟨p, hp, h⟩)

/-- Conjecture 6.24 on positive even orders. No divisibility-by-four assumption. -/
def Conjecture624 : Prop :=
  ∀ n : ℕ, 0 < n → Even n → ∀ H : SimpleGraph (Fin n),
    IsSelfComplementary H → ¬ HasInducedC5 H → HasPartitionWith H (PreservesParts H)

/-- The very same 16-vertex graph meets all hypotheses and fails the conclusion. -/
theorem G16_counterexample624 :
    0 < 16 ∧ Even (16 : ℕ) ∧ IsSelfComplementary G16 ∧ ¬ HasInducedC5 G16 ∧
    ¬ HasPartitionWith G16 (PreservesParts G16) :=
  ⟨by decide, ⟨8, rfl⟩, G16_counterexample.1, G16_counterexample.2.1, G16_no_partition _⟩

theorem not_conjecture624 : ¬ Conjecture624 := by
  obtain ⟨pos, even, sc, free, bad⟩ := G16_counterexample624
  exact fun h => bad (h 16 pos even G16 sc free)

#print axioms Wang.rectangle_iff
#print axioms Wang.diamond_iff
#print axioms Wang.G16_no_partition
#print axioms Wang.G16_counterexample624
#print axioms Wang.not_conjecture624

end Wang
