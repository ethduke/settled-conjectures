import WangModel
import WangMasks
import WangPaths

namespace Wang.Count
set_option maxHeartbeats 2000000
open SimpleGraph Trotignon Trotignon.Order16 Equiv
open Trotignon.Compact hiding V

variable {G : Graph} {k : ℕ}

lemma zero_bit {n : ℕ} (h : n.testBit k = true) : Nat.beq n 0 ≠ true := by
  intro e
  rw [Nat.eq_of_beq_eq_true e] at h
  simp at h

lemma free (h : Covers G k) : ¬ HasInducedC5 G := by
  rintro ⟨x,inj,e⟩
  have paths (i : V) : checkPath i = true := by
    fin_cases i
    · exact path0
    · exact path1
    · exact path2
    · exact path3
    · exact path4
    · exact path5
    · exact path6
    · exact path7
    · exact path8
    · exact path9
    · exact path10
    · exact path11
    · exact path12
    · exact path13
    · exact path14
    · exact path15
  have h01 := (h (x 0) (x 1) (inj.ne (by decide))).1 ((e 0 1).mpr (by decide))
  have h12 := (h (x 1) (x 2) (inj.ne (by decide))).1 ((e 1 2).mpr (by decide))
  have h02 := (h (x 0) (x 2) (inj.ne (by decide))).2 ((e 0 2).not.mpr (by decide))
  have h23 := (h (x 2) (x 3) (inj.ne (by decide))).1 ((e 2 3).mpr (by decide))
  have h03 := (h (x 0) (x 3) (inj.ne (by decide))).2 ((e 0 3).not.mpr (by decide))
  have h13 := (h (x 1) (x 3) (inj.ne (by decide))).2 ((e 1 3).not.mpr (by decide))
  have h34 := (h (x 3) (x 4) (inj.ne (by decide))).1 ((e 3 4).mpr (by decide))
  have h40 := (h (x 4) (x 0) (inj.ne (by decide))).1 ((e 4 0).mpr (by decide))
  have h14 := (h (x 1) (x 4) (inj.ne (by decide))).2 ((e 1 4).not.mpr (by decide))
  have h24 := (h (x 2) (x 4) (inj.ne (by decide))).2 ((e 2 4).not.mpr (by decide))
  have a := all_ok (all_ok (paths (x 0)) (x 1) (x 1).isLt) (x 2) (x 2).isLt
  have b := all_ok ((Bool.or_eq_true_iff.mp a).resolve_left (zero_bit (k := k)
    (by simp only [Nat.testBit_and,h01,h12,h02,Bool.and_true]))) (x 3) (x 3).isLt
  have c := all_ok ((Bool.or_eq_true_iff.mp b).resolve_left (zero_bit (k := k)
    (by simp only [Nat.testBit_and,h01,h12,h02,h23,h03,h13,Bool.and_true]))) (x 4) (x 4).isLt
  exact zero_bit (k := k) (by simp only [Nat.testBit_and,h01,h12,h02,h23,h03,h13,h34,h40,h14,h24,Bool.and_true]) c

def Kind (G : Graph) (p : Paint) (b : Bool) := if b then Rectangle G p else Diamond G p

lemma rule_ok {p : Paint} {rect : Bool} (h : Covers G k) (q : Kind G p rect)
    (i j : V) (v : ℕ) (e : rule rect (p i) (p j) v = true) :
    (column i j v).testBit k = true := by
  cases rect <;> simp [rule,or_assoc,and_assoc] at e <;> simp [Kind] at q
  · rcases e with ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩
    · exact (h i j (by intro he; subst j; simp [a] at b)).1 (q.1 i j a b)
    · exact (h i j (by intro he; subst j; simp [a] at b)).2 (q.2 i j a b)
  · rcases e with ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩
    · exact (h i j (by intro he; subst j; simp [a] at b)).1 (q.1 i j a b)
    · exact (h i j (by intro he; subst j; simp [a] at b)).2 (q.2.1 i j a b)
    · exact (h i j (by intro he; subst j; simp [a] at b)).1 (q.2.2.1 i j a b)
    · exact (h i j (by intro he; subst j; simp [a] at b)).2 (q.2.2.2 i j a b)

lemma impossible {p : Paint} {rect : Bool} (h : Covers G k) (q : Kind G p rect)
    (n z w : ℕ) (m : w.testBit k = true) (e : eliminate p rect n z w = true) : False := by
  induction n generalizing w z with
  | zero => exact zero_bit m e
  | succ n ih =>
    rw [eliminate, Bool.or_eq_true, Bool.and_eq_true] at e
    obtain ⟨a,b⟩ := e.resolve_left (zero_bit m)
    refine ih _ _ ?_ b
    rw [Nat.testBit_and, m, Bool.true_and]
    exact rule_ok h q (pick z 0) (pick z 1) ((z >>> 8)%2) a

lemma ofval {n : ℕ} [NeZero n] (v : Fin n) : Fin.ofNat n v.val = v :=
  Fin.ext (Nat.mod_eq_of_lt v.isLt)

lemma excludes (h : Covers G k) (p : Paint) (hp : Function.Surjective p)
    (part : Rectangle G p ∨ Diamond G p) {z : ℕ} (e : veto p z = true) : False := by
  unfold veto at e
  split at e
  · obtain ⟨i,hi⟩ := hp (Fin.ofNat 4 z)
    have v := all_ok e i i.isLt
    simp [hi] at v
  have hw : whole.testBit k = true := by
    rw [whole, Nat.testBit_or,Bool.or_eq_true]
    by_cases a : G.Adj 0 1
    · exact Or.inl ((h 0 1 (by decide)).1 a)
    · exact Or.inr ((h 0 1 (by decide)).2 a)
  rcases part with r|d
  · exact impossible h (rect := true) (p := p) r _ _ _ hw (Bool.and_eq_true_iff.mp e).2
  · exact impossible h (rect := false) (p := p) d _ _ _ hw (Bool.and_eq_true_iff.mp e).1

lemma seeded (p : Fin 16 → Fin 4) (t : Fin 4 → Fin 4) (e : ∀ i, p (s4444 i) = t (p i)) :
    p = tint t (p 0) (p 4) (p 8) (p 12) := by
  funext i
  have e2 (j : Fin 16) : p (s4444 (s4444 j)) = t (t (p j)) := by rw [e, e]
  have e3 (j : Fin 16) : p (s4444 (s4444 (s4444 j))) = t (t (t (p j))) := by rw [e, e2]
  fin_cases i
  all_goals first | rfl | exact e 0 | exact e2 0 | exact e3 0
                  | exact e 4 | exact e2 4 | exact e3 4
                  | exact e 8 | exact e2 8 | exact e3 8
                  | exact e 12 | exact e2 12 | exact e3 12


set_option synthInstance.maxSize 2048 in
lemma valid_action (τ : Equiv.Perm (Fin 4)) : Pass τ := by
  have dis : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) ∨
    (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 2) ∨
    (a = 0 ∧ b = 2 ∧ c = 1 ∧ d = 3) ∨
    (a = 0 ∧ b = 2 ∧ c = 3 ∧ d = 1) ∨
    (a = 0 ∧ b = 3 ∧ c = 1 ∧ d = 2) ∨
    (a = 0 ∧ b = 3 ∧ c = 2 ∧ d = 1) ∨
    (a = 1 ∧ b = 0 ∧ c = 2 ∧ d = 3) ∨
    (a = 1 ∧ b = 0 ∧ c = 3 ∧ d = 2) ∨
    (a = 1 ∧ b = 2 ∧ c = 0 ∧ d = 3) ∨
    (a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 0) ∨
    (a = 1 ∧ b = 3 ∧ c = 0 ∧ d = 2) ∨
    (a = 1 ∧ b = 3 ∧ c = 2 ∧ d = 0) ∨
    (a = 2 ∧ b = 0 ∧ c = 1 ∧ d = 3) ∨
    (a = 2 ∧ b = 0 ∧ c = 3 ∧ d = 1) ∨
    (a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 3) ∨
    (a = 2 ∧ b = 1 ∧ c = 3 ∧ d = 0) ∨
    (a = 2 ∧ b = 3 ∧ c = 0 ∧ d = 1) ∨
    (a = 2 ∧ b = 3 ∧ c = 1 ∧ d = 0) ∨
    (a = 3 ∧ b = 0 ∧ c = 1 ∧ d = 2) ∨
    (a = 3 ∧ b = 0 ∧ c = 2 ∧ d = 1) ∨
    (a = 3 ∧ b = 1 ∧ c = 0 ∧ d = 2) ∨
    (a = 3 ∧ b = 1 ∧ c = 2 ∧ d = 0) ∨
    (a = 3 ∧ b = 2 ∧ c = 0 ∧ d = 1) ∨
    (a = 3 ∧ b = 2 ∧ c = 1 ∧ d = 0) := by decide +kernel

  have e : (τ : Fin 4 → Fin 4) = ![τ 0, τ 1, τ 2, τ 3] := by funext i; fin_cases i <;> rfl
  rw [e]
  rcases dis (τ 0) (τ 1) (τ 2) (τ 3) (τ.injective.ne (by decide)) (τ.injective.ne (by decide))
    (τ.injective.ne (by decide)) (τ.injective.ne (by decide)) (τ.injective.ne (by decide))
    (τ.injective.ne (by decide)) with
    ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · rw [a,b,c,d]; exact perm0123
  · rw [a,b,c,d]; exact perm0132
  · rw [a,b,c,d]; exact perm0213
  · rw [a,b,c,d]; exact perm0231
  · rw [a,b,c,d]; exact perm0312
  · rw [a,b,c,d]; exact perm0321
  · rw [a,b,c,d]; exact perm1023
  · rw [a,b,c,d]; exact perm1032
  · rw [a,b,c,d]; exact perm1203
  · rw [a,b,c,d]; exact perm1230
  · rw [a,b,c,d]; exact perm1302
  · rw [a,b,c,d]; exact perm1320
  · rw [a,b,c,d]; exact perm2013
  · rw [a,b,c,d]; exact perm2031
  · rw [a,b,c,d]; exact perm2103
  · rw [a,b,c,d]; exact perm2130
  · rw [a,b,c,d]; exact perm2301
  · rw [a,b,c,d]; exact perm2310
  · rw [a,b,c,d]; exact perm3012
  · rw [a,b,c,d]; exact perm3021
  · rw [a,b,c,d]; exact perm3102
  · rw [a,b,c,d]; exact perm3120
  · rw [a,b,c,d]; exact perm3201
  · rw [a,b,c,d]; exact perm3210

theorem blocked (h : Covers G k) (p : Paint) (hp : Function.Surjective p)
    (part : Rectangle G p ∨ Diamond G p) (τ : Perm (Fin 4))
    (act : ∀ v, p (s4444 v) = τ (p v)) : False := by
  obtain ⟨data, ht⟩ := valid_action τ
  have u := all_ok (all_ok (all_ok (all_ok ht (p 0) (p 0).isLt) (p 4) (p 4).isLt)
    (p 8) (p 8).isLt) (p 12) (p 12).isLt
  rw [ofval, ofval, ofval, ofval, ← seeded p τ act] at u
  exact excludes h p hp part u
end Wang.Count
