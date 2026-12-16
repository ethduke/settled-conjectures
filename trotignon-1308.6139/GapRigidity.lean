import GapBase
import GapCheck

/-! A partition may split twin classes. We rule out preserved partitions
by propagating only one representative along each quotient orbit. -/
open SimpleGraph Trotignon Wang
namespace Gap

variable {X : Type} {G : SimpleGraph X}

structure Lift (G : SimpleGraph X) extends Projection G where
  s : Equiv.Perm X
  shift : ∀ x, π (s x) = rot (π x)
  anti : ∀ x y, x ≠ y → (G.Adj x y ↔ ¬ G.Adj (s x) (s y))

namespace Lift
variable (P : Lift G)

/- The only two possible actions on fibres are inverse to each
other. Invert the preserving witness if necessary. -/
include P in
theorem orient (p : X → J) (h : PreservesParts G p) :
    ∃ (f : Equiv.Perm X) (τ : Equiv.Perm J),
      (∀ x, P.π (f x) = rot (P.π x)) ∧ ∀ x, p (f x) = τ (p x) := by
  obtain ⟨g,τ,hg⟩ := h
  have hanti (x y : X) (hne : x ≠ y) : G.Adj x y ↔ ¬ G.Adj (g x) (g y) := by
    rw [← g.map_adj_iff, compl_adj, and_iff_right (g.injective.ne hne)]
  let u : G ≃g G := {
    toEquiv := g.toEquiv.trans P.s.symm
    map_rel_iff' := by
      intro x y
      change G.Adj (P.s.symm (g x)) (P.s.symm (g y)) ↔ G.Adj x y
      by_cases e : x = y
      · subst y; simp
      rw [P.anti _ _ (P.s.symm.injective.ne (g.injective.ne e)), P.s.apply_symm_apply,
        P.s.apply_symm_apply,hanti x y e] }
  obtain ⟨a,ha⟩ := P.toProjection.descend P.toProjection u
  have eq (x : X) : P.π (g x) = rot (a (P.π x)) := by
    rw [← ha,← P.shift]
    exact congrArg P.π (P.s.apply_symm_apply (g x)).symm
  rcases Wang.aut a with b|b
  · exact ⟨g.toEquiv,τ,fun x => (eq x).trans (congrArg rot (b _)),hg⟩
  · refine ⟨g.toEquiv.symm,τ.symm,?_,?_⟩
    · intro x
      have k := congrArg rot (eq (g.symm x))
      rw [b,rot4,RelIso.apply_symm_apply] at k
      exact k.symm
    · intro x
      exact τ.eq_symm_apply.mpr (by rw [← hg]; exact congrArg p (g.toEquiv.apply_symm_apply x))

theorem bit_iff : ∀ i j, GapCheck.bit i j = true ↔ H16.Adj i j := by decide +kernel

def cond (r : Bool) (a b : J) (e : Bool) : Prop :=
  (a = 0 → b = 1 → e = true) ∧ (a = 2 → b = 3 → e = r) ∧
  (r = true → a = 0 → b = 2 → e ≠ true) ∧ (r = true → a = 3 → b = 1 → e ≠ true)

theorem pair_ok : ∀ (r : Bool) (a b : J) (e : Bool),
    cond r a b e → cond r b a e → GapCheck.pair r a b e = true := by
  unfold cond; decide +kernel

theorem constraints (p : X → J) (h : Rectangle G p ∨ Diamond G p) :
    ∃ r : Bool, ∀ x y, P.π x ≠ P.π y →
      GapCheck.pair r (p x) (p y) (GapCheck.bit (P.π x) (P.π y)) := by
  have E (x y) (hxy : P.π x ≠ P.π y) :
      GapCheck.bit (P.π x) (P.π y) = true ↔ G.Adj x y :=
    (bit_iff _ _).trans (P.cross _ _ hxy).symm
  rcases h with ⟨a,b,c,d⟩|⟨a,b⟩
  · refine ⟨true,fun x y hxy => ?_⟩
    have e := E x y hxy
    exact pair_ok _ _ _ _
      ⟨fun i j => e.mpr (a x y i j),fun i j => e.mpr (c y x j i).symm,
       fun _ i j v => b x y i j (e.mp v),fun _ i j v => d x y i j (e.mp v)⟩
      ⟨fun i j => e.mpr (a y x i j).symm,fun i j => e.mpr (c x y j i),
       fun _ i j v => b y x i j (e.mp v).symm,fun _ i j v => d y x i j (e.mp v).symm⟩
  · refine ⟨false,fun x y hxy => ?_⟩
    have e := E x y hxy
    exact pair_ok _ _ _ _
      ⟨fun i j => e.mpr (a x y i j),fun i j => Bool.eq_false_iff.mpr
        (fun v => b x y i j (e.mp v)),by simp,by simp⟩
      ⟨fun i j => e.mpr (a y x i j).symm,fun i j => Bool.eq_false_iff.mpr
        (fun v => b y x i j (e.mp v).symm),by simp,by simp⟩

def walk (f : X → X) (x : X) (k : ℕ) :=
  if k = 0 then x else if k = 1 then f x else if k = 2 then f (f x) else f (f (f x))

theorem walk_map {Y : Type} (q : X → Y) (f : X → X) (g : Y → Y)
    (h : ∀ x, q (f x) = g (q x)) (x : X) (k : ℕ) :
    q (walk f x k) = walk g (q x) k := by
  unfold walk; split_ifs <;> first | rfl | simp only [h]

theorem pos_walk : ∀ i : I, walk rot (root (block i)) (i.val%4) = i := by decide

theorem section_lab (f : Equiv.Perm X) (τ : Equiv.Perm J) (p : X → J)
    (hf : ∀ x, P.π (f x) = rot (P.π x)) (he : ∀ x, p (f x) = τ (p x)) :
    ∃ (v : I → X) (a b c d : J), (∀ i, P.π (v i) = i) ∧
      ∀ i, p (v i) = GapCheck.lab τ a b c d i := by
  choose w hw using P.onto
  let u (j : J) := w (root j)
  let v (i : I) := walk f (u (block i)) (i.val%4)
  refine ⟨v,p (u 0),p (u 1),p (u 2),p (u 3),?_,?_⟩
  · intro i
    unfold v u
    rw [walk_map P.π f rot hf,hw,pos_walk]
  · intro i
    unfold v
    rw [walk_map p f τ he]
    fin_cases i <;> rfl

include P in
theorem no_wang : ¬ HasPartitionWith G (PreservesParts G) := by
  rintro ⟨p,hp,hpart,hpres⟩
  obtain ⟨f,τ,hf,he⟩ := P.orient p hpres
  obtain ⟨r,hr⟩ := P.constraints p hpart
  obtain ⟨v,a,b,c,d,hv,hl⟩ := P.section_lab f τ p hf he
  have fit (x : X) :
      GapCheck.fits r (GapCheck.lab τ a b c d) (P.π x) (p x) = true := by
    apply List.all_eq_true.mpr
    intro j _
    rw [Bool.or_eq_true,beq_iff_eq]
    by_cases e : P.π x = j
    · exact .inl e
    right
    have z := hr x (v j) (by rwa [hv])
    rwa [hv,hl] at z
  have h : GapCheck.passes r (GapCheck.lab τ a b c d) = true := by
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro i _
      have e := fit (v i)
      rwa [hv,hl] at e
    · apply List.all_eq_true.mpr
      intro c _
      obtain ⟨x,rfl⟩ := hp c
      exact List.any_eq_true.mpr ⟨P.π x,by simp,fit x⟩
  rw [GapCheck.reject τ τ.injective a b c d r] at h
  contradiction

end Lift
end Gap
