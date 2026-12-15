import WangModel

namespace Wang.Count
open SimpleGraph Trotignon Trotignon.Order16 Equiv
open Trotignon.Compact hiding V
variable {G H : Graph} {r s : ℕ}

lemma total_eq (f : ℕ → ℕ) (n : ℕ) : total n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Fin.sum_univ_castSucc, ih]; rfl

lemma sum_match (f g : ℕ → ℕ) (p : V ≃ V) (e : ∀ i : V, f i = g (p i)) :
    total 16 f = total 16 g := by
  rw [total_eq, total_eq]
  exact Fintype.sum_equiv p _ _ e

lemma same {x y : ℕ} (e : x % 2 = 1 ↔ y % 2 = 1) : x % 2 = y % 2 := by omega

lemma edge_match (a : Represents r G) (b : Represents s H) (p : G ≃g H) (i j : V) :
    edge r i j = edge s (p i) (p j) :=
  same ((a i j).symm.trans ((p.map_adj_iff).symm.trans (b _ _)))

lemma row_bit (r : ℕ) (i j : V) :
    (row r i).testBit j = true ↔ edge r i j = 1 := by
  change ((r >>> (16*i.val)) % 2^16).testBit j = true ↔ (r >>> (16*i.val+j.val)) % 2 = 1
  rw [Nat.testBit_mod_two_pow]
  all_goals simp [j.isLt, Nat.testBit_shiftRight, kbit]

lemma color_match (a : Represents r G) (b : Represents s H) (p : G ≃g H) (i : V) :
    color r i = color s (p i) := by
  have eq (x y : V) : (row r x).testBit y = (row s (p x)).testBit (p y) := by
    apply Bool.eq_iff_iff.mpr
    rw [row_bit, row_bit, edge_match a b p]
  apply sum_match _ _ p.toEquiv
  intro j
  have d : countBits (row r j) = countBits (row s (p j)) := by
    apply sum_match _ _ p.toEquiv
    intro v
    apply same
    rw [kbit,kbit,eq]
    rfl
  have c : countBits (row r i &&& row r j) = countBits (row s (p i) &&& row s (p j)) := by
    apply sum_match _ _ p.toEquiv
    intro v
    apply same
    rw [kbit,kbit,Nat.testBit_and,Nat.testBit_and,eq,eq]
    rfl
  change feature r i j = feature s (p i) (p j)
  rw [feature,feature,d,c,edge_match a b p]

lemma score_match (a : Represents r G) (b : Represents s H) (p : G ≃g H) :
    score r = score s := by
  apply sum_match _ _ p.toEquiv
  exact fun i => congrArg (· ^ 2) (color_match a b p i)

/-- Every isomorphism survives the search and reaches a verified leaf. -/
lemma reach (a : Represents r G) (b : Represents s H) (p : G ≃g H)
    {order : List ℕ} {data : Certs} (nd : order.Nodup) (h : trial r s order data = true) :
    ∃ done, terminal r done data = true ∧ ∀ i : V, (i.val,(p i).val) ∈ done := by
  unfold trial at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨seen,bound⟩,tr⟩ := h
  have cover (i : V) : i.val ∈ order := by simpa using all_ok seen _ i.isLt
  suffices ∀ done, (∀ i : V, i.val ∈ order ∨ (i.val,(p i).val) ∈ done) →
      (∀ x ∈ done, ∃ i : V, x = (i.val,(p i).val) ∧ i.val ∉ order) →
      traverse r s data order done = true →
      ∃ out, terminal r out data = true ∧ ∀ i : V, (i.val,(p i).val) ∈ out from
    this [] (fun i => .inl (cover i)) (by simp) tr
  clear tr cover seen
  induction order with
  | nil =>
    intro done cov _ t
    exact ⟨done,t,fun i => (cov i).resolve_left (by simp)⟩
  | cons x xs ih =>
    intro done cov hit t
    simp only [List.all_cons, Bool.and_eq_true] at bound
    let i : V := ⟨x, Nat.le_of_ble_eq_true bound.1⟩
    rw [traverse] at t
    have l := all_ok t (p i) (p i).isLt
    have ok : (done.all fun z => !Nat.beq (p i).val z.2 &&
        Nat.beq (edge r x z.1) (edge s (p i) z.2)) = true := by
      rw [List.all_eq_true]
      intro z hz
      obtain ⟨v,rfl,ne⟩ := hit z hz
      have d : (p i).val ≠ (p v).val := fun e => ne (by rw [←p.injective (Fin.ext e)]; exact .head _)
      exact Bool.and_eq_true_iff.mpr ⟨by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr (fun e => d (Nat.eq_of_beq_eq_true e)), by rw [Nat.beq_eq]; exact edge_match a b p i v⟩
    have co : Nat.beq (color r x) (color s (p i)) = true :=
      by rw [Nat.beq_eq]; exact color_match a b p i
    rw [co,ok] at l
    apply ih (List.nodup_cons.mp nd).2 bound.2 _ _ _ l
    · intro v
      rcases cov v with mem | mem
      · rcases List.mem_cons.mp mem with e|e
        · have t : v = i := Fin.ext e
          subst v; exact .inr (.head _)
        · exact .inl e
      · exact .inr (.tail _ mem)
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨i,rfl, (List.nodup_cons.mp nd).1⟩
      obtain ⟨v,hv,ne⟩ := hit z hz
      exact ⟨v,hv,fun h => ne (.tail _ h)⟩

/-- The last test checks that each possible automorphism followed by the
standard complementing permutation becomes four standard cycles in a
labelling whose graph occurs in the simultaneous exclusion table. -/
lemma terminal_ok {k : Index} (hk : regular k (raw k) = true)
    {done : Pairs} {data : Certs} (a : graph k ≃g graph k)
    (h : terminal (raw k) done data = true)
    (hd : ∀ i : V, (i.val,(a i).val) ∈ done) :
    ∃ (u : Perm V) (m : ℕ), Covers (Trotignon.Minimality.pull (graph k) u) m ∧
      ∀ i, s4444 (a (u i)) = u (s4444 i) := by
  obtain ⟨⟨m,u,v⟩,_,b⟩ := List.any_eq_true.mp h
  dsimp only at b
  simp only [Bool.and_eq_true] at b
  let g : V → V := fun i => pt u i.val
  have inv (i : V) : ix v (g i) = i.val := Nat.eq_of_beq_eq_true (all_ok b.1.1 _ i.isLt)
  have inj : Function.Injective g := by
    intro i j e
    apply Fin.ext
    rw [← inv i,← inv j,e]
  let f := Equiv.ofBijective g ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  refine ⟨f,m,fits_ok (rep hk) b.2 f (fun _ => rfl),fun i => ?_⟩
  have e := Nat.eq_of_beq_eq_true (List.all_eq_true.mp b.1.2 _ (hd (g i)))
  change step (a (g i)) = ix u (step (ix v (g i))) at e
  rw [inv] at e
  apply Fin.ext
  change (s4444 (a (g i))).val = ix u (s4444 i)
  rw [rot_step,rot_step,e]

end Wang.Count
