import ExpFamily

/-! Remove the classes counted by T, and count unlabelled graph
classes in the remainder. A choice of an isomorphism to a fixed
representative costs at most n! labellings. -/
namespace Growth
open SimpleGraph Trotignon Wang Gap

abbrev Rest (n : ℕ) := {q : ClassW n // q ∉ Set.range (inclusion (n := n))}

theorem rest_bound (n : ℕ) : Nat.card (Rest n) ≤ W n - T n := by
  have inj : Function.Injective
      (Sum.elim (inclusion (n := n)) (Subtype.val : Rest n → ClassW n)) := by
    intro a b h
    cases a with
    | inl A =>
      cases b with
      | inl B => exact congrArg Sum.inl (inclusion_inj h)
      | inr B => exact False.elim (B.property ⟨A,h⟩)
    | inr A =>
      cases b with
      | inl B => exact False.elim (A.property ⟨B,h.symm⟩)
      | inr B => exact congrArg Sum.inr (Subtype.ext h)
  have a := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_sum] at a
  change T n + Nat.card (Rest n) ≤ W n at a
  omega

variable {k : ℕ} (hk : 4 ≤ k)

noncomputable def remaining (B : Bits k) : Rest (4*k) := by
  let e := layout hk
  refine ⟨Quotient.mk (isoOn badW) ⟨model e B,(belongs e B hk).1⟩,?_⟩
  rintro ⟨A,h⟩
  revert h
  refine Quotient.inductionOn A ?_
  intro G h
  change Quotient.mk (isoOn badW) ⟨G.val,subset G.property⟩ =
    Quotient.mk (isoOn badW) ⟨model e B,(belongs e B hk).1⟩ at h
  have he : Nonempty (G.val ≃g model e B) := Quotient.exact h
  obtain ⟨u⟩ := he
  obtain ⟨p,hp,ha,hb⟩ := (belongs e B hk).2
  exact G.property.2.2.1 ⟨p ∘ u,hp.comp u.surjective,
    fun x y a b hxy => ha _ _ a b (u.map_adj_iff.mpr hxy),
    fun x y a b => u.map_adj_iff.mp (hb _ _ a b)⟩

theorem bits_card (k : ℕ) : Nat.card (Bits k) = 2 ^ (width k * width k) := by
  have b : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  rw [Bits,Nat.card_fun,Nat.card_fun,Nat.card_fin,b,Nat.pow_mul]

include hk in
theorem factorial_bound :
    2 ^ (width k * width k) ≤ (W (4*k) - T (4*k)) * (4*k).factorial := by
  let rep (q : Rest (4*k)) : Graph (4*k) := q.val.out.val
  have witness (B : Bits k) : Nonempty (model (layout hk) B ≃g rep (remaining hk B)) :=
    Quotient.exact (s := isoOn badW) (Quotient.out_eq (remaining hk B).val).symm
  let perm (B : Bits k) : Equiv.Perm (Fin (4*k)) := (Classical.choice (witness B)).toEquiv
  have mapped (B : Bits k) (x y) :
      (rep (remaining hk B)).Adj (perm B x) (perm B y) ↔ (model (layout hk) B).Adj x y :=
    (Classical.choice (witness B)).map_adj_iff
  have inj : Function.Injective (fun B : Bits k => (remaining hk B,perm B)) := by
    intro A B h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    apply model_inj (layout hk)
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [← mapped A,← mapped B,a,b]
  have count := Nat.card_le_card_of_injective _ inj
  have c : Nat.card (Equiv.Perm (Fin (4*k))) = (4*k).factorial := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  rw [bits_card,Nat.card_prod,c] at count
  exact count.trans (Nat.mul_le_mul_right _ (rest_bound _))

theorem upper (n : ℕ) : W n - T n ≤ 2 ^ (n*n) := by
  classical
  have inj : Function.Injective (fun q : ClassW n => q.out.val.Adj) := by
    intro a b h
    have e : a.out = b.out := Subtype.ext (SimpleGraph.ext h)
    exact (Quotient.out_eq a).symm.trans ((congrArg (Quotient.mk (isoOn badW)) e).trans
      (Quotient.out_eq b))
  have count := Nat.card_le_card_of_injective _ inj
  have c : Nat.card Prop = 2 := by rw [Nat.card_eq_fintype_card,Fintype.card_prop]
  rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,c,← Nat.pow_mul] at count
  exact (Nat.sub_le _ _).trans count

end Growth
