import GapRigidity

/-! Twin expansions of H16. Sizes are constant on each four-cycle.
Odd fibres are independent and even fibres are cliques. -/

namespace Gap
open SimpleGraph Trotignon Wang
variable {X : Type}

def clique (i : I) := i.val % 2 = 0
theorem toggle : ∀ i, clique i ↔ ¬ clique (rot i) := by unfold clique; decide

def expand (π : X → I) : SimpleGraph X where
  Adj x y := x ≠ y ∧ (if π x = π y then clique (π x) else H16.Adj (π x) (π y))
  symm := by
    constructor
    rintro x y ⟨h,k⟩
    refine ⟨h.symm,?_⟩
    by_cases e : π x = π y
    · simpa only [e,↓reduceIte] using k
    · rw [if_neg (Ne.symm e)]
      rw [if_neg e] at k
      exact k.symm
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem expand_anti (π : X → I) (f : Equiv.Perm X) (h : ∀ x, π (f x) = rot (π x))
    (x y : X) (hne : x ≠ y) :
    (expand π).Adj x y ↔ ¬ (expand π).Adj (f x) (f y) := by
  change (x ≠ y ∧ _) ↔ ¬ (f x ≠ f y ∧ _)
  rw [and_iff_right hne, and_iff_right (f.injective.ne hne),h,h]
  by_cases e : π x = π y
  · rw [if_pos e, if_pos (congrArg rot e)]
    exact toggle _
  · rw [if_neg e, if_neg (rot.injective.ne e)]
    exact Wang.flips _ _ e

def makeLift (π : X → I) (hπ : Function.Surjective π)
    (f : Equiv.Perm X) (h : ∀ x, π (f x) = rot (π x)) : Lift (expand π) where
  π := π
  onto := hπ
  cross := by
    intro x y e
    change (x ≠ y ∧ _) ↔ _
    rw [and_iff_right (show x ≠ y from fun a => e (congrArg π a)),if_neg e]
  same := by
    intro x y e z hx hy
    change (x ≠ z ∧ _) ↔ (y ≠ z ∧ _)
    rw [and_iff_right hx,and_iff_right hy,e]
  s := f
  shift := h
  anti := expand_anti π f h

abbrev Space (t : J → ℕ) := Σ i : I, Fin (t (block i))

def spin (t : J → ℕ) : Equiv.Perm (Space t) :=
  Equiv.sigmaCongr rot (fun i => finCongr (congrArg t (block_rot i).symm))

theorem card_space (t : J → ℕ) :
    Fintype.card (Space t) = 4 * (t 0 + t 1 + t 2 + t 3) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change t 0 + (t 0 + (t 0 + (t 0 + (t 1 + (t 1 + (t 1 + (t 1 +
    (t 2 + (t 2 + (t 2 + (t 2 + (t 3 + (t 3 + (t 3 + (t 3 + 0))))))))))))))) = _
  omega

variable {t u : J → ℕ} {n : ℕ}

def atIndex (t : J → ℕ) (i : I) :
    {y : Space t // y.1 = i} ≃ Fin (t (block i)) where
  toFun x := Fin.cast (congrArg (fun j => t (block j)) x.property) x.val.2
  invFun a := ⟨⟨i,a⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨j,k⟩,h⟩
    change j = i at h
    subst j
    rfl
  right_inv _ := rfl

def fibreEquiv (e : Fin n ≃ Space t) (i : I) :
    {x : Fin n // (e x).1 = i} ≃ Fin (t (block i)) :=
  (e.subtypeEquiv (p := fun x => (e x).1 = i) (q := fun y => y.1 = i)
    (fun _ => Iff.rfl)).trans (atIndex t i)

/-- The witness is on Fin n so it enters the very same quotient as
every other graph of this order. -/
structure Family (n : ℕ) (t : J → ℕ) where
  graph : SimpleGraph (Fin n)
  lift : Lift graph
  size : ∀ i, Nat.card {x // lift.π x = i} = t (block i)

noncomputable def build (t : J → ℕ) (hp : ∀ a, 0 < t a)
    (hs : t 0 + t 1 + t 2 + t 3 = n) : Family (4*n) t := by
  let e : Fin (4*n) ≃ Space t :=
    (Fintype.equivFinOfCardEq ((card_space t).trans (congrArg (4 * ·) hs))).symm
  let π (x : Fin (4*n)) := (e x).1
  have hπ : Function.Surjective π := by
    intro i
    exact ⟨e.symm ⟨i,⟨0,hp _⟩⟩,by simp [π]⟩
  let f := (e.trans (spin t)).trans e.symm
  have shift (x) : π (f x) = rot (π x) := by
    simp only [π,f,Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl
  refine ⟨expand π,makeLift π hπ f shift,fun i => ?_⟩
  exact (Nat.card_congr (fibreEquiv e i)).trans (Nat.card_fin _)

theorem profile (A : Family n t) (B : Family n u) (e : A.graph ≃g B.graph) : t = u := by
  obtain ⟨f,hf⟩ := A.lift.toProjection.descend B.lift.toProjection e
  funext j
  let i := root j
  have he (x) : A.lift.π x = i ↔ B.lift.π (e x) = f i := by
    rw [hf, f.injective.eq_iff]
  let w : {x // A.lift.π x = i} ≃ {x // B.lift.π x = f i} :=
    e.toEquiv.subtypeEquiv he
  have a := Nat.card_congr w
  rw [A.size,B.size] at a
  have hb : block (f i) = block i := by
    rcases Wang.aut f with h|h
    · rw [h]
    · rw [h,block_rot,block_rot]
  rwa [hb,show block i = j from block_root j] at a

end Gap
