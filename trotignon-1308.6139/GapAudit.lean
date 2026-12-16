import GapCount

/-! Expand both counted predicates, check the equivalence relations and
finiteness of the quotients, and instantiate the bound beyond order 16. -/
open SimpleGraph Trotignon Wang Gap
variable {n : ℕ}

example (G : SimpleGraph (Fin n)) : Gap.badT G ↔
    (∃ s : Equiv.Perm (Fin n), ∀ i j, i ≠ j → (G.Adj i j ↔ ¬G.Adj (s i) (s j))) ∧
    ¬ HasInducedC5 G ∧ ¬ HasSkewPartition G ∧ ¬ HasSymmetricPartition G := Iff.rfl

example (G : SimpleGraph (Fin n)) : Gap.badW G ↔
    (∃ s : Equiv.Perm (Fin n), ∀ i j, i ≠ j → (G.Adj i j ↔ ¬G.Adj (s i) (s j))) ∧
    ¬ HasInducedC5 G ∧
    ¬ ∃ p : Fin n → Fin 4, Function.Surjective p ∧ (Rectangle G p ∨ Diamond G p) ∧
      ∃ (f : G ≃g Gᶜ) (τ : Equiv.Perm (Fin 4)), ∀ i, p (f i) = τ (p i) := Iff.rfl

example (P : SimpleGraph (Fin n) → Prop) (A B : {G // P G}) :
    Quotient.mk (Gap.isoOn P) A = Quotient.mk (Gap.isoOn P) B ↔
    Nonempty (A.val ≃g B.val) := by
  constructor
  · intro h; exact Quotient.exact h
  · intro h; exact Quotient.sound (s := Gap.isoOn P) (a := A) (b := B) h

example : Finite (Gap.ClassT n) := inferInstance
example : Finite (Gap.ClassW n) := inferInstance
example : Gap.T 20 + 4 ≤ Gap.W 20 := Gap.cubic_bound 5
example : Gap.T 64 + 455 ≤ Gap.W 64 := Gap.cubic_bound 16
example : Gap.T 100 + 2024 ≤ Gap.W 100 := Gap.cubic_bound 25
example (hn : 16 ≤ n) (hd : 4 ∣ n) : Gap.T n < Gap.W n :=
  Gap.strict_of_dvd n hn hd

#print axioms Gap.Lift.no_wang
#print axioms Gap.profile
#print axioms Gap.count_cuts
#print axioms Gap.inject_classes
