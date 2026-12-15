import WangModel
namespace Wang.Count
open Trotignon Trotignon.Order16 Trotignon.Minimality Equiv SimpleGraph
open Trotignon.Compact hiding V
open Wang.Minimality
variable {G : Graph} {s : Perm V}
set_option maxHeartbeats 1200000

def Classified (G : Graph) : Prop :=
  Covered G ∨ ∃ k : Index, regular k (raw k) = true → Nonempty (G ≃g graph k)

lemma liftClass {p : Perm V} (h : Classified (pull G p)) : Classified G := by
  rcases h with h | ⟨k,u⟩
  · exact .inl (liftCovered h)
  refine .inr ⟨k,fun hk => ?_⟩
  obtain ⟨e⟩ := u hk
  have f : G ≃g pull G p := { toEquiv := p.symm, map_rel_iff' := by intros; simp [pull] }
  exact ⟨f.trans e⟩

lemma useType (h : Anti G s) (t : Perm V) (ht : s.cycleType = t.cycleType)
    (f : ∀ H, Anti H t → Classified H) : Classified G := by
  obtain ⟨p,rfl⟩ := isConj_iff.mp (Equiv.Perm.isConj_of_cycleType_eq ht.symm)
  apply liftClass (p := p)
  apply f
  intro x y hxy
  simpa [pull] using h (p x) (p y) (p.injective.ne hxy)

lemma five {w z : ℕ} (hw : Valid G w) (e : Trotignon.Compact.pent w z = true) : Classified G := by
  have off (i j : Fin 5) (ne : i ≠ j) : pt z i.val ≠ pt z j.val ∧
      w.testBit (slot (pt z i.val) (pt z j.val) (ring i.val j.val)) = true := by
    have h := all_ok (all_ok e i i.isLt) j j.isLt
    have ne' : i.val ≠ j.val := fun h => ne (Fin.ext h)
    simp only [Nat.beq_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      query_bit, ne', false_or] at h
    exact ⟨fun q => by have r : ix z i.val = ix z j.val := congrArg Fin.val q
                       simp [r] at h, h.2⟩
  refine .inl (.inl ⟨fun i => pt z i.val,fun i j he => by
    by_contra ne; exact (off i j ne).1 he, ?_⟩)
  intro i j
  by_cases n : i = j
  · subst j
    have no : ∀ x : Fin 5, x ≠ x+1 := by decide
    simp [no i]
  exact (hw _ _ _ (off i j n).2).trans
    ((by decide : ∀ a b : Fin 5, ring a.val b.val = true ↔ b = a+1 ∨ a = b+1) i j)

lemma map_ok {w z : ℕ} {k : Index} (hw : Valid G w) (h : mapped w z (raw k) = true) :
    Classified G := by
  refine .inr ⟨k,fun hk => ?_⟩
  let f : V → V := fun i => pt z i.val
  have off (i j : V) (ne : i ≠ j) : f i ≠ f j ∧ (G.Adj i j ↔ (graph k).Adj (f i) (f j)) := by
    have b := all_ok (all_ok h i i.isLt) j j.isLt
    have ne' : i.val ≠ j.val := fun h => ne (Fin.ext h)
    simp only [Nat.beq_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      query_bit, ne', false_or] at b
    refine ⟨fun q => by have e : ix z i.val = ix z j.val := congrArg Fin.val q
                        simp [e] at b,?_⟩
    have d := b.2
    change w.testBit (32*i.val+2*j.val+edge (raw k) (f i) (f j)) = true at d
    rw [rep hk]
    rcases binary (raw k) (f i) (f j) with a|a <;> rw [a] at d ⊢
    · simpa using hw i j false d
    · simpa using hw i j true d
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    exact (off i j ne).1 e
  let p := Equiv.ofBijective f ⟨inj, Finite.injective_iff_surjective.mp inj⟩
  refine ⟨{ toEquiv := p, map_rel_iff' := ?_ }⟩
  intro i j
  change (graph k).Adj (f i) (f j) ↔ G.Adj i j
  by_cases ne : i = j
  · subst j; simp
  exact (off i j ne).2.symm

lemma part_ok {w z m code : ℕ} {rect : Bool} (hw : Valid G w)
    (a : Anti G s) (enc : ∀ i : V, ix code i = (s i).val)
    (e : supports code w z m rect = true) : Classified G := by
  unfold supports at e
  rw [Bool.and_eq_true,Bool.and_eq_true] at e
  have onto : Function.Surjective (label z) :=
    fun t => ⟨pt (z >>> 32) t.val, Fin.ext (Nat.eq_of_beq_eq_true (all_ok e.1.1 _ t.isLt))⟩
  let τ : Fin 4 → Fin 4 := fun i => ⟨col (z >>> 48) i.val,Nat.mod_lt _ (by decide)⟩
  have act (i : V) : label z (s i) = τ (label z i) := by
    have v := Nat.eq_of_beq_eq_true (all_ok e.1.2 _ i.isLt)
    rw [enc] at v
    exact Fin.ext v
  have surj : Function.Surjective τ := by
    intro t
    obtain ⟨v,rfl⟩ := onto t
    obtain ⟨i,rfl⟩ := s.surjective v
    exact ⟨_, (act i).symm⟩
  refine .inl (.inr ⟨_,onto,?_,s,a,Equiv.ofBijective τ
    ⟨(Finite.injective_iff_surjective).mpr surj,surj⟩,act⟩)
  have f := fun i : V => all_ok e.2 i.val i.isLt
  simp only [Bool.and_eq_true, Nat.beq_eq] at f
  have mem (j : V) := (f j).1.1.1.1
  have pos (i j : V) {t : ℕ} (b : Bool)
      (q : Nat.beq (Nat.land ((w >>> (32*i.val)) >>> b.toNat) (group m t)) (group m t) = true)
      (hj : col z j.val = t) : G.Adj i j ↔ b = true :=
    hw _ _ b (row_ok (i := i) (j := j) q (by rw [← hj]; exact mem j))
  have h01 (i j : V) (hi : label z i = 0) (hj : label z j = 1) : G.Adj i j := by
    apply (pos i j (t := 1) true _ (congrArg Fin.val hj)).mpr rfl
    have u : col z i.val = 0 := congrArg Fin.val hi
    simpa [u] using (f i).1.1.1.2
  cases rect
  · right
    refine ⟨h01,fun i j hi hj => ?_⟩
    apply (pos i j (t := 3) false _ (congrArg Fin.val hj)).not.mpr (by decide)
    have u : col z i.val = 2 := congrArg Fin.val hi
    simpa [u] using (f i).2
  left
  refine ⟨h01,?_,?_,?_⟩
  · intro i j hi hj
    apply (pos i j (t := 2) false _ (congrArg Fin.val hj)).not.mpr (by decide)
    have u : col z i.val = 0 := congrArg Fin.val hi
    simpa [u] using (f i).1.2
  · intro i j hi hj
    apply (pos i j (t := 2) true _ (congrArg Fin.val hj)).mpr rfl
    have u : col z i.val = 3 := congrArg Fin.val hi
    have b := (f i).1.1.2
    simp [u] at b
    simpa using b.1
  · intro i j hi hj
    apply (pos i j (t := 1) false _ (congrArg Fin.val hj)).not.mpr (by decide)
    have u : col z i.val = 3 := congrArg Fin.val hi
    have b := (f i).1.1.2
    simp [u] at b
    simpa using b.2

lemma sound {t : Table} {code : ℕ}
    (a : Anti G s) (enc : ∀ i : V, ix code i = (s i).val)
    (st : Trotignon.Compact.Sound G t) (c : Cert) {w : ℕ}
    (hw : Valid G w) (e : test code t c w = true) : Classified G := by
  induction c generalizing w with
  | leaf z m =>
    rw [test] at e
    split at e
    · exact five hw e
    split at e
    · rw [Bool.and_eq_true,Nat.blt_eq] at e
      exact map_ok (k := ⟨m,e.1⟩) hw e.2
    exact part_ok hw a enc e
  | fork q l r hl hr =>
    rw [test, Bool.and_eq_true] at e
    obtain ⟨b,hb⟩ := st q
    cases b
    · exact hl (hw.union hb) e.1
    · exact hr (hw.union hb) e.2

end Wang.Count
