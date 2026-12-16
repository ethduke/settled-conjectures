import GapCheck

/-!
Finite checks used to recognize the substitution groups and exclude C5.
After two rounds of adding vertices distinguishing a pair, any pair
of distinct vertices generates the entire seed. A five-cycle shares
the same property.
-/
namespace Growth
open GapCheck

variable {α : Type}
def Sep (E : α → α → Prop) (i j k : α) : Prop :=
  k ≠ i ∧ k ≠ j ∧ ¬ (E i k ↔ E j k)

instance {E : α → α → Prop} [DecidableEq α] [DecidableRel E] (i j k : α) :
    Decidable (Sep E i j k) := by unfold Sep; infer_instance

def TwoSteps (E : α → α → Prop) (i j k : α) : Prop :=
  k = i ∨ k = j ∨ Sep E i j k ∨ ∃ l, Sep E i j l ∧ Sep E i l k

def Ring (i j : Fin 5) := j = i+1 ∨ i = j+1
def Seed (i j : V) := bit i j = true

set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem seed_steps : ∀ i j k : V, i ≠ j → TwoSteps Seed i j k := by
  unfold TwoSteps Sep Seed
  decide +kernel

theorem ring_steps : ∀ i j k : Fin 5, i ≠ j → TwoSteps Ring i j k := by
  unfold TwoSteps Sep Ring
  decide +kernel

theorem mixed : ∀ i : V, ∃ j l, j ≠ i ∧ l ≠ i ∧ Seed i j ∧ ¬ Seed i l := by
  unfold Seed; decide +kernel

theorem closure {E : α → α → Prop}
    (gen : ∀ i j k, i ≠ j → TwoSteps E i j k)
    {M : α → Prop} (h : ∀ i j k, M i → M j → Sep E i j k → M k)
    {i j : α} (hne : i ≠ j) (a : M i) (b : M j) : ∀ k, M k := by
  intro k
  rcases gen i j k hne with rfl | rfl | d | ⟨l,c,d⟩
  · exact a
  · exact b
  · exact h i j k a b d
  · exact h i l k a (h i j l a b c) d

def colors (a b c d e : Bool) (i : Fin 5) : Bool :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else e

/-- A putative clique/independent-set coloring of the five-cycle
always has a pair with the wrong adjacency. -/
theorem not_split (p : Fin 5 → Bool) :
    ∃ i j, i ≠ j ∧ p i = p j ∧ ¬ (Ring i j ↔ p i = true) := by
  have h : ∀ a b c d e : Bool, ∃ i j, i ≠ j ∧
      colors a b c d e i = colors a b c d e j ∧
      ¬ (Ring i j ↔ colors a b c d e i = true) := by
    unfold Ring; decide +kernel
  have eq : colors (p 0) (p 1) (p 2) (p 3) (p 4) = p := by
    funext i
    have t : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
    rcases t i with rfl | rfl | rfl | rfl | rfl <;> rfl
  have z := h (p 0) (p 1) (p 2) (p 3) (p 4)
  rwa [eq] at z

#print axioms seed_steps
#print axioms ring_steps
#print axioms not_split
end Growth
