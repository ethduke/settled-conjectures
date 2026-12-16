import WangDistinct

/-! Recognizing the fibres of a substitution intrinsically. -/
open SimpleGraph Trotignon Wang
namespace Gap

abbrev I := Fin 16
abbrev J := Fin 4
def block (i : I) : J := ⟨i.val / 4, by omega⟩
def root (a : J) : I := ⟨4*a.val, by omega⟩
theorem block_root : ∀ a, block (root a) = a := by decide
theorem block_rot : ∀ i, block (rot i) = block i := by decide
theorem rot4 : ∀ i, rot (rot (rot (rot i))) = i := by decide

variable {X Y : Type} {G : SimpleGraph X} {H : SimpleGraph Y}

def Twins (G : SimpleGraph X) (x y : X) : Prop :=
  ∀ z, x ≠ z → y ≠ z → (G.Adj x z ↔ G.Adj y z)

/-- Only between-fibre adjacencies are prescribed. -/
structure Projection (G : SimpleGraph X) where
  π : X → I
  onto : Function.Surjective π
  cross : ∀ x y, π x ≠ π y → (G.Adj x y ↔ H16.Adj (π x) (π y))
  same : ∀ x y, π x = π y → Twins G x y

theorem separated : ∀ i j : I, i ≠ j →
    ∃ k, i ≠ k ∧ j ≠ k ∧ ¬ (H16.Adj i k ↔ H16.Adj j k) := by decide +kernel

namespace Projection
variable (P : Projection G) (Q : Projection H)

theorem twins_iff (x y : X) : Twins G x y ↔ P.π x = P.π y := by
  refine ⟨fun h => ?_,P.same x y⟩
  by_contra ne
  obtain ⟨k,a,b,c⟩ := separated _ _ ne
  obtain ⟨z,rfl⟩ := P.onto k
  exact c ((P.cross x z a).symm.trans ((h z (fun e => a (congrArg P.π e))
    (fun e => b (congrArg P.π e))).trans (P.cross y z b)))

theorem respect (e : G ≃g H) (x y : X) (h : P.π x = P.π y) :
    Q.π (e x) = Q.π (e y) := by
  apply (Q.twins_iff _ _).mp
  intro z hx hy
  obtain ⟨w,rfl⟩ := e.surjective z
  rw [e.map_adj_iff,e.map_adj_iff]
  exact P.same x y h w (fun a => hx (congrArg e a)) (fun a => hy (congrArg e a))

/-- Every isomorphism descends to an automorphism of the 16-vertex graph. -/
theorem descend (e : G ≃g H) :
    ∃ f : H16 ≃g H16, ∀ x, Q.π (e x) = f (P.π x) := by
  choose s hs using P.onto
  let f (i : I) := Q.π (e (s i))
  have eq (x : X) : Q.π (e x) = f (P.π x) :=
    P.respect Q e _ _ (hs _).symm
  have inj : Function.Injective f := by
    intro i j h
    have a := Q.respect P e.symm (e (s i)) (e (s j)) h
    simpa only [RelIso.symm_apply_apply,hs] using a
  let σ := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨{ toEquiv := σ, map_rel_iff' := ?_ },eq⟩
  intro i j
  change H16.Adj (f i) (f j) ↔ H16.Adj i j
  by_cases h : i = j
  · subst j; simp
  have a : P.π (s i) ≠ P.π (s j) := by simpa only [hs]
  have b : Q.π (e (s i)) ≠ Q.π (e (s j)) := fun v => h (inj v)
  have z := (Q.cross _ _ b).symm.trans (e.map_adj_iff.trans (P.cross _ _ a))
  rwa [hs,hs] at z

theorem same_block (e : G ≃g H) (x : X) :
    block (Q.π (e x)) = block (P.π x) := by
  obtain ⟨f,h⟩ := P.descend Q e
  rw [h]
  rcases Wang.aut f with a|a
  · rw [a]
  · rw [a,block_rot,block_rot]

/- The induced C5 would project injectively since no two of its vertices
are twins, even if their mutual adjacency is ignored. -/
include P in
theorem no_cycle : ¬ HasInducedC5 G := by
  rintro ⟨x,hx,ha⟩
  have inj : Function.Injective (P.π ∘ x) := by
    intro i j e
    by_contra h
    have sep : ∀ i j : Fin 5, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k ∧
        ¬ ((k = i+1 ∨ i = k+1) ↔ (k = j+1 ∨ j = k+1)) := by decide
    obtain ⟨k,u,v,w⟩ := sep i j h
    exact w ((ha i k).symm.trans ((P.same _ _ e _ (hx.ne u) (hx.ne v)).trans (ha j k)))
  apply Wang.H16_counterexample624.2.1
  refine ⟨P.π ∘ x,inj,?_⟩
  intro i j
  by_cases h : i = j
  · subst j; simp
  exact (P.cross _ _ (inj.ne h)).symm.trans (ha i j)

include P in
theorem ordinary_skew : HasSkewPartition G := by
  apply Wang.diamond_iff.mp
  refine ⟨Wang.ordinary ∘ P.π,Wang.ordinary_diamond.1.comp P.onto,?_,?_⟩
  · intro x y a b
    change ordinary (P.π x) = 0 at a
    change ordinary (P.π y) = 1 at b
    have h : P.π x ≠ P.π y := by intro e; rw [e,b] at a; contradiction
    exact (P.cross _ _ h).mpr (ordinary_diamond.2.1 _ _ a b)
  · intro x y a b
    change ordinary (P.π x) = 2 at a
    change ordinary (P.π y) = 3 at b
    have h : P.π x ≠ P.π y := by intro e; rw [e,b] at a; contradiction
    exact fun e => ordinary_diamond.2.2 _ _ a b ((P.cross _ _ h).mp e)
end Projection
end Gap
