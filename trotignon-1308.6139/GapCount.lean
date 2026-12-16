import GapBuild
import GapCuts

/-!
# A cubic lower bound on the excess of Wang counterexamples

Isomorphism classes in the two sets remember only the abstract graph.
There are no chosen partitions, rotations, marked vertices or labellings
in the quotient. The statements of interest concern n = 4*k, k ≥ 4.
-/
namespace Gap
open SimpleGraph Trotignon Wang

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
variable {n k : ℕ}

def badT (G : Graph n) : Prop :=
  IsSelfComplementary G ∧ ¬ HasInducedC5 G ∧
    ¬ HasSkewPartition G ∧ ¬ HasSymmetricPartition G

def badW (G : Graph n) : Prop :=
  IsSelfComplementary G ∧ ¬ HasInducedC5 G ∧
    ¬ HasPartitionWith G (PreservesParts G)

def isoOn (P : Graph n → Prop) : Setoid {G // P G} where
  r A B := Nonempty (A.val ≃g B.val)
  iseqv := {
    refl := fun _ => ⟨SimpleGraph.Iso.refl⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩
  }

abbrev ClassT (n : ℕ) := Quotient (isoOn (badT (n := n)))
abbrev ClassW (n : ℕ) := Quotient (isoOn (badW (n := n)))
noncomputable def T (n : ℕ) := Nat.card (ClassT n)
noncomputable def W (n : ℕ) := Nat.card (ClassW n)

theorem subset {G : Graph n} (h : badT G) : badW G := by
  refine ⟨h.1,h.2.1,?_⟩
  rintro ⟨p,hp,hr|hd,_⟩
  · exact h.2.2.2 (rectangle_iff.mp ⟨p,hp,hr⟩)
  · exact h.2.2.1 (diamond_iff.mp ⟨p,hp,hd⟩)

def inclusion (A : ClassT n) : ClassW n :=
  Quotient.lift (fun G => Quotient.mk (isoOn badW) ⟨G.val,subset G.property⟩)
    (fun _ _ h => Quotient.sound h) A

theorem inclusion_inj : Function.Injective (inclusion (n := n)) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro A B h
  change Quotient.mk (isoOn badW) ⟨A.val,subset A.property⟩ =
    Quotient.mk (isoOn badW) ⟨B.val,subset B.property⟩ at h
  have e : Nonempty (A.val ≃g B.val) := Quotient.exact h
  exact Quotient.sound e

noncomputable def member (c : Cuts k) : Family (4*k) (sizes c) :=
  build _ (good_sizes c).1 (good_sizes c).2

theorem onlyW (c : Cuts k) :
    badW (member c).graph ∧ HasSkewPartition (member c).graph := by
  let P := (member c).lift
  exact ⟨⟨⟨P.s,P.anti⟩,P.toProjection.no_cycle,P.no_wang⟩,P.toProjection.ordinary_skew⟩

noncomputable def extra (c : Cuts k) : ClassW (4*k) :=
  Quotient.mk (isoOn badW) ⟨(member c).graph,(onlyW c).1⟩

theorem extra_inj : Function.Injective (extra (k := k)) := by
  intro a b h
  have he : Nonempty ((member a).graph ≃g (member b).graph) :=
    Quotient.exact (s := isoOn badW) h
  obtain ⟨e⟩ := he
  exact sizes_injective (profile (member a) (member b) e)

theorem disjoint (A : ClassT (4*k)) (c : Cuts k) : inclusion A ≠ extra c := by
  refine Quotient.inductionOn A ?_
  intro G h
  change Quotient.mk (isoOn badW) ⟨G.val,subset G.property⟩ =
    Quotient.mk (isoOn badW) ⟨(member c).graph,(onlyW c).1⟩ at h
  have he : Nonempty (G.val ≃g (member c).graph) := Quotient.exact h
  obtain ⟨e⟩ := he
  obtain ⟨p,hp,ha,hb⟩ := (onlyW c).2
  exact G.property.2.2.1 ⟨p ∘ e,hp.comp e.surjective,
    fun x y a b hxy => ha _ _ a b (e.map_adj_iff.mpr hxy),
    fun x y a b => e.map_adj_iff.mp (hb _ _ a b)⟩

/-- We embed the old classes and a disjoint family indexed by three cuts. -/
theorem inject_classes :
    Function.Injective (Sum.elim (inclusion (n := 4*k)) (extra (k := k))) := by
  intro a b h
  cases a with
  | inl A =>
    cases b with
    | inl B => exact congrArg Sum.inl (inclusion_inj h)
    | inr c => exact False.elim (disjoint A c h)
  | inr c =>
    cases b with
    | inl A => exact False.elim (disjoint A c h.symm)
    | inr d => exact congrArg Sum.inr (extra_inj h)

/-- A cubic lower bound. It need not be sharp. -/
theorem cubic_bound (k : ℕ) :
    T (4*k) + (k-1).choose 3 ≤ W (4*k) := by
  have h := Nat.card_le_card_of_injective _ (inject_classes (k := k))
  rw [Nat.card_sum,count_cuts] at h
  exact h

theorem strict (k : ℕ) (hk : 4 ≤ k) : T (4*k) < W (4*k) := by
  have a := cubic_bound k
  have b : 0 < (k-1).choose 3 := Nat.choose_pos (by omega)
  omega

theorem strict_of_dvd (n : ℕ) (hn : 16 ≤ n) (hd : 4 ∣ n) : W n > T n := by
  obtain ⟨k,rfl⟩ := hd
  exact strict k (by omega)

theorem choose_estimate (b : ℕ) : b < (b+3).choose 3 := by
  induction b with
  | zero => decide
  | succ b ih =>
    have h : 0 < (b+3).choose 2 := Nat.choose_pos (by omega)
    rw [show b.succ+3 = (b+3)+1 by omega,Nat.choose_succ_succ' (b+3) 2]
    change b+1 < (b+3).choose 2 + (b+3).choose 3
    omega

/-- The difference tends to infinity along multiples of four. This
does not assert monotonicity of successive differences. -/
theorem tends_to_infinity (b : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, b < W (4*k) - T (4*k) := by
  refine ⟨b+4, fun k hk => ?_⟩
  have a := cubic_bound k
  have h := choose_estimate b
  have e : (b+3).choose 3 ≤ (k-1).choose 3 := Nat.choose_le_choose 3 (by omega)
  omega

#print axioms Gap.onlyW
#print axioms Gap.cubic_bound
#print axioms Gap.strict_of_dvd
#print axioms Gap.tends_to_infinity
end Gap
