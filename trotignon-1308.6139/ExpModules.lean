import ExpFinite
import GapCount

/-! Recognition of the groups of a substitution into Wang.H16.
The subgraphs inside groups may have arbitrary edges. Only the C5
exclusion uses that each subgraph is split. -/

open SimpleGraph Trotignon Wang Gap
namespace Growth
variable {X : Type} {G : SimpleGraph X}

structure Groups (G : SimpleGraph X) where
  π : X → I
  onto : Function.Surjective π
  cross : ∀ x y, π x ≠ π y → (G.Adj x y ↔ H16.Adj (π x) (π y))

theorem seed_iff (i j : I) : Seed i j ↔ H16.Adj i j := Gap.Lift.bit_iff i j

namespace Groups
variable (P : Groups G)

theorem uniform {x y z : X} (h : P.π x = P.π y) (hz : P.π z ≠ P.π x) :
    G.Adj x z ↔ G.Adj y z := by
  rw [P.cross x z hz.symm,P.cross y z (by rw [← h]; exact hz.symm),h]

/-- Any automorphism maps each entire group into a single group. -/
theorem respect (e : G ≃g G) (x y : X) (h : P.π x = P.π y) :
    P.π (e x) = P.π (e y) := by
  by_contra diff
  let M (i : I) := ∃ u : X, P.π u = P.π x ∧ P.π (e u) = i
  have closed : ∀ i j k, M i → M j → Sep Seed i j k → M k := by
    rintro i j k ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ ⟨a,b,c⟩
    obtain ⟨w,rfl⟩ := P.onto k
    obtain ⟨z,rfl⟩ := e.surjective w
    refine ⟨z,?_,rfl⟩
    by_contra hz
    apply c
    rw [seed_iff,seed_iff,← P.cross _ _ a.symm,← P.cross _ _ b.symm,
        e.map_adj_iff,e.map_adj_iff]
    exact P.uniform (hu.trans hv.symm) (by rwa [hu])
  have all : ∀ k, M k :=
    closure seed_steps closed diff ⟨x,rfl,rfl⟩ ⟨y,h.symm,rfl⟩
  obtain ⟨a,_,ha,_,_,_⟩ := mixed (P.π x)
  obtain ⟨z,hz⟩ := P.onto a
  have ne : P.π z ≠ P.π x := hz ▸ ha
  obtain ⟨j,l,hj,hl,t,f⟩ := mixed (P.π (e z))
  obtain ⟨u,hu,eu⟩ := all j
  obtain ⟨v,hv,ev⟩ := all l
  apply f
  rw [← eu,seed_iff,← P.cross _ _ (by rw [eu]; exact hj.symm),e.map_adj_iff] at t
  rw [← ev,seed_iff,← P.cross _ _ (by rw [ev]; exact hl.symm),e.map_adj_iff]
  exact ((P.uniform (hu.trans hv.symm) (by rwa [hu])).mp t.symm).symm

/-- Pass to the action on the 16 original vertices. -/
theorem descend (e : G ≃g G) :
    ∃ f : H16 ≃g H16, ∀ x, P.π (e x) = f (P.π x) := by
  choose s hs using P.onto
  let f (i : I) := P.π (e (s i))
  have eq (x : X) : P.π (e x) = f (P.π x) :=
    P.respect e _ _ (hs _).symm
  have inj : Function.Injective f := by
    intro i j h
    have a := P.respect e.symm (e (s i)) (e (s j)) h
    simpa only [RelIso.symm_apply_apply,hs] using a
  let σ := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨{ toEquiv := σ, map_rel_iff' := ?_ },eq⟩
  intro i j
  change H16.Adj (f i) (f j) ↔ H16.Adj i j
  by_cases h : i = j
  · subst j; simp
  have a : P.π (s i) ≠ P.π (s j) := by simpa only [hs]
  have b : P.π (e (s i)) ≠ P.π (e (s j)) := fun v => h (inj v)
  have z := (P.cross _ _ b).symm.trans (e.map_adj_iff.trans (P.cross _ _ a))
  rwa [hs,hs] at z

theorem no_cycle (p : X → Bool) (hs : ∀ x y, x ≠ y → P.π x = P.π y →
    p x = p y → (G.Adj x y ↔ p x = true)) : ¬ HasInducedC5 G := by
  rintro ⟨x,hx,ha⟩
  have inj : Function.Injective (P.π ∘ x) := by
    intro i j h
    change P.π (x i) = P.π (x j) at h
    by_contra ne
    let M (k : Fin 5) := P.π (x k) = P.π (x i)
    have closed : ∀ a b c, M a → M b → Sep Ring a b c → M c := by
      rintro a b c (u : P.π (x a) = _) (v : P.π (x b) = _) ⟨_,_,e⟩
      by_contra hc
      apply e
      exact (ha a c).symm.trans ((P.uniform (u.trans v.symm)
        (fun w => hc (w.trans u))).trans (ha b c))
    have full := closure ring_steps closed ne (show M i from rfl) (show M j from h.symm)
    obtain ⟨a,b,d,eq,bad⟩ := not_split (p ∘ x)
    exact bad ((ha a b).symm.trans
      (hs _ _ (hx.ne d) (Eq.trans (full a) (Eq.symm (full b))) eq))
  apply Wang.H16_counterexample624.2.1
  refine ⟨P.π ∘ x,inj,?_⟩
  intro i j
  by_cases h : i = j
  · subst j; simp
  exact (P.cross _ _ (inj.ne h)).symm.trans (ha i j)

end Groups
end Growth
