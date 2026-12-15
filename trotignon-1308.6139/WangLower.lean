import WangExclusions
import WangInvariant
import WangGroup4

namespace Wang.Count
open SimpleGraph Trotignon Trotignon.Order16 Equiv
open Trotignon.Compact hiding V
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

lemma checked (k : Index) : regular k (raw k) = true ∧
    (k.val = 48 ∨ ∃ order data, List.Nodup order ∧ trial (raw k) (raw k) order data = true) ∧
    (k.val = 0 ∨ k.val = 174 ∨ score (matrix (k.val-1)) < score (raw k)) := by
  obtain ⟨o,d,h,nd⟩ := through443 _ k.isLt
  simp only [checkOne,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.blt_eq] at h
  exact ⟨h.1.1,h.1.2.imp_right (fun t => ⟨o,d,nd,t⟩), or_assoc.mp h.2⟩

lemma regularity (k : Index) : regular k (raw k) = true := (checked k).1

lemma strict {i j : ℕ} (lt : i < j) (hj : j < 443) :
    (i = 173 ∧ j = 174) ∨ score (matrix i) < score (matrix j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have v : j+1 = 174 ∨ score (matrix j) < score (matrix (j+1)) :=
      (checked ⟨j+1,hj⟩).2.2.resolve_left (Nat.succ_ne_zero j)
    have tieval : score (matrix 173) = score (matrix 174) := by decide +kernel
    rcases v with eq | e
    · have u : j = 173 := by omega
      subst j
      by_cases same : i = 173
      · exact Or.inl ⟨same,rfl⟩
      have b := (ih (by omega) (by omega)).resolve_left (by omega)
      exact Or.inr (b.trans_eq tieval)
    right
    by_cases same : i = j
    · subst i; exact e
    rcases ih (by omega) (by omega) with ⟨rfl,rfl⟩ | h
    · exact tieval.trans_lt e
    exact h.trans e

lemma no_tie (p : graph 173 ≃g graph 174) : False := by
  obtain ⟨_,h,_⟩ := reach (rep (regularity 173)) (rep (regularity 174)) p
    (order := [0,4,9,5,7,11,14,2,12,8,6,10,1,3,13,15]) (data := []) (by decide) tie
  exact Bool.noConfusion h

lemma no_earlier (i j : Index) (e : i.val < j.val) (p : graph i ≃g graph j) : False := by
  have eq := score_match (rep (regularity i)) (rep (regularity j)) p
  obtain ⟨a,b⟩ := (strict e j.isLt).resolve_right (fun h => (ne_of_lt h) eq)
  have i0 : i = 173 := Fin.ext a
  have j0 : j = 174 := Fin.ext b
  subst i; subst j
  exact no_tie p

theorem distinct (i j : Index) (p : Nonempty (graph i ≃g graph j)) : i = j := by
  obtain ⟨p⟩ := p
  rcases lt_trichotomy i.val j.val with e|e|e
  · exact (no_earlier i j e p).elim
  · exact Fin.ext e
  · exact (no_earlier j i e p.symm).elim

lemma preimage {G H : Graph} {p : Paint} (f : Perm V)
    (e : ∀ i j, H.Adj i j ↔ G.Adj (f i) (f j)) (h : Rectangle G p ∨ Diamond G p) :
    Rectangle H (p ∘ f) ∨ Diamond H (p ∘ f) := by
  rcases h with ⟨a,b,c,d⟩|⟨a,b⟩
  · exact .inl ⟨fun i j u v => (e i j).mpr (a _ _ u v),
      fun i j u v => (e i j).not.mpr (b _ _ u v),
      fun i j u v => (e i j).mpr (c _ _ u v),
      fun i j u v => (e i j).not.mpr (d _ _ u v)⟩
  · exact .inr ⟨fun i j u v => (e i j).mpr (a _ _ u v),
      fun i j u v => (e i j).not.mpr (b _ _ u v)⟩

def original : Perm V where
  toFun := ![0,7,11,12,2,5,9,14,1,13,10,4,3,15,8,6]
  invFun := ![0,8,4,12,11,5,15,1,14,6,10,2,3,9,7,13]
  left_inv := by decide
  right_inv := by decide

lemma original_map (i j : V) : G16.Adj i j ↔ (graph 48).Adj (original i) (original j) := by
  rw [rep (regularity 48)]
  exact (by decide +kernel : ∀ a b : V, G16.Adj a b ↔ edge (raw 48) (original a) (original b) = 1) i j

theorem obstruction (k : Index) : ¬ HasPartitionWith (graph k) (PreservesParts (graph k)) := by
  rintro ⟨p,hp,part,f,τ,act⟩
  have reg := regularity k
  rcases (checked k).2.1 with orig|⟨o,d,nd,t⟩
  · have e : k = 48 := Fin.ext orig
    subst k
    exact G16_no_partition (fun _ => True)
      ⟨_,hp.comp original.surjective,preimage original original_map part,trivial⟩
  let a := f.trans (rotate k reg).symm
  obtain ⟨done,b,m⟩ := reach (rep reg) (rep reg) a nd t
  obtain ⟨u,j,cov,conj⟩ := terminal_ok reg a b m
  apply blocked cov (p ∘ u) (hp.comp u.surjective)
    (preimage u (fun _ _ => Iff.rfl) part) τ
  intro i
  have ef : f (u i) = s4444 (a (u i)) :=
    ((rotate k reg).apply_symm_apply (f (u i))).symm
  change p (u (s4444 i)) = τ (p (u i))
  rw [← conj i,← ef,act]

def Bad (G : Graph) :=
  IsSelfComplementary G ∧ ¬ HasInducedC5 G ∧ ¬ HasPartitionWith G (PreservesParts G)

theorem lower (k : Index) : Bad (graph k) :=
  ⟨(isSelfComplementary_iff (graph k)).mpr ⟨rotate k (regularity k)⟩,free (covers_id (regularity k)),obstruction k⟩
end Wang.Count
