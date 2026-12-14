import TrotignonSelfComplementary

/-!
# Sixteen is the smallest counterexample order for Trotignon's Conjecture 3.2

The lower bound concerns positive multiples of four. It does not apply to the
variant in which arbitrary orders are allowed.

* Every nontrivial cycle of an antimorphism has length divisible by four.
  At most one vertex is fixed. For orders 4, 8 and 12 this leaves six cycle types.
* Conjugate the antimorphism to a fixed permutation of the given cycle type.
  For three four-cycles also normalize the orientations (see `normalize`).
* A finite tree splits on adjacency, propagates both the edge and nonedge
  constraints through the permutation and records a witness at every leaf.
  The soundness proof accepts arbitrary trees. No completeness or correctness
  assumption about the Python generator is needed.
* The kernel checks each certificate via `decide +kernel`. The upper bound
  uses `G16_counterexample` from the imported file.
-/

namespace Trotignon.Minimality
open Equiv Equiv.Perm SimpleGraph
variable {n : ℕ} {G : SimpleGraph (Fin n)} {s : Perm (Fin n)}

def Good (G : SimpleGraph (Fin n)) : Prop :=
  HasInducedC5 G ∨ HasSkewPartition G ∨ HasSymmetricPartition G

def Anti (G : SimpleGraph (Fin n)) (s : Perm (Fin n)) : Prop :=
  ∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj (s u) (s v))

lemma Anti.odd (h : Anti G s) (i : ℕ) : Anti G (s ^ (2*i+1)) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [show 2*(i+1)+1 = 2*i+1+1+1 by omega, pow_succ', pow_succ']
    intro u v huv
    simp only [mul_apply]
    rw [ih _ _ huv, h _ _ ((s ^ (2*i+1)).injective.ne huv),
        h _ _ (s.injective.ne ((s ^ (2*i+1)).injective.ne huv)), not_not]

lemma Anti.unique (h : Anti G s) {x y} (a : s x = x) (b : s y = y) : x = y := by
  by_contra hne
  have z := h x y hne
  rw [a,b] at z
  exact iff_not_self z

lemma Anti.notFix (h : Anti G s) {x} (hx : s x ≠ x) (i : ℕ) :
    (s ^ (2*i+1)) x ≠ x := by
  intro a
  apply hx
  refine (h.odd i).unique ?_ a
  rw [← mul_apply, ← pow_succ, pow_succ', mul_apply, a]

/-- Odd powers cannot fix a moved vertex or interchange two vertices. -/
lemma Anti.four (h : Anti G s) {m : ℕ} (hm : m ∈ s.cycleType) : 4 ∣ m ∧ 4 ≤ m := by
  have hm2 := two_le_of_mem_cycleType hm
  rw [cycleType_def, Multiset.mem_map] at hm
  obtain ⟨c,hc,rfl⟩ := hm
  rw [← Finset.mem_def] at hc
  obtain ⟨x,hx⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
  have ec := cycle_is_cycleOf hx hc
  rw [ec] at hx hm2 ⊢
  have hn : s x ≠ x := by simpa [mem_support] using hx
  let d := (s.cycleOf x).support.card
  change 2 ≤ d at hm2
  change 4 ∣ d ∧ 4 ≤ d
  have ret : (s ^ d) x = x := by
    rw [← cycleOf_pow_apply_self]
    unfold d
    rw [← (isCycle_cycleOf s hn).orderOf, pow_orderOf_eq_one, one_apply]
  have he : d % 2 = 0 := by
    by_contra ho
    exact h.notFix hn (d/2) (by rwa [show 2*(d/2)+1=d by omega])
  by_contra bad
  let t := 2*(d/4)+1
  have ht : t+t=d := by unfold t; omega
  have z := h.odd (d/4) _ _ (h.notFix hn (d/4))
  change G.Adj ((s^t) x) x ↔ ¬G.Adj ((s^t) ((s^t) x)) ((s^t) x) at z
  rw [← mul_apply, ← pow_add, ht, ret, adj_comm] at z
  exact iff_not_self z

lemma Anti.size (h : Anti G s) : n ≤ s.cycleType.sum + 1 := by
  have b : Fintype.card (Function.fixedPoints s) ≤ 1 :=
    Fintype.card_le_one_iff.mpr fun a b => Subtype.ext (h.unique a.property b.property)
  rw [card_fixedPoints,Fintype.card_fin] at b
  omega

lemma shapes (l : Multiset ℕ) (b : l.sum ≤ 12) (h : ∀ a ∈ l, 4 ∣ a ∧ 4 ≤ a) :
    l = 0 ∨ l = {4} ∨ l = {8} ∨ l = {4,4} ∨ l = {12} ∨ l = {8,4} ∨ l = {4,4,4} := by
  induction l using Multiset.induction_on with
  | empty => exact .inl rfl
  | cons a l ih =>
    rw [Multiset.sum_cons] at b
    have ha := h a (by simp)
    have aa : a = 4 ∨ a = 8 ∨ a = 12 := by omega
    specialize ih (by omega) (fun m hm => h m (by simp [hm]))
    rcases ih with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at b <;>
      rcases aa with rfl|rfl|rfl <;> first | omega | decide

def pull (G : SimpleGraph (Fin n)) (p : Perm (Fin n)) : SimpleGraph (Fin n) where
  Adj a b := G.Adj (p a) (p b)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ => G.loopless.irrefl _⟩

lemma unpull {p : Perm (Fin n)} (h : Good (pull G p)) : Good G := by
  rcases h with ⟨x,hi,hx⟩ | ⟨x,hi,hab,hcd⟩ | ⟨x,hi,had,hbc,hab,hcd⟩
  · exact .inl ⟨p ∘ x,p.injective.comp hi,hx⟩
  · refine .inr (.inl ⟨x ∘ p.symm,hi.comp p.symm.surjective,?_,?_⟩)
    all_goals
      intro u v hu hv
      first | simpa [pull] using hab _ _ hu hv | simpa [pull] using hcd _ _ hu hv
  · refine .inr (.inr ⟨x ∘ p.symm,hi.comp p.symm.surjective,?_,?_,?_,?_⟩)
    all_goals
      intro u v hu hv
      first | simpa [pull] using had _ _ hu hv | simpa [pull] using hbc _ _ hu hv
            | simpa [pull] using hab _ _ hu hv | simpa [pull] using hcd _ _ hu hv

lemma transport (h : Anti G s) (t : Perm (Fin n)) (ht : s.cycleType = t.cycleType)
    (f : ∀ H, Anti H t → Good H) : Good G := by
  obtain ⟨p,rfl⟩ := isConj_iff.mp (isConj_of_cycleType_eq ht.symm)
  apply unpull (p := p)
  apply f
  intro x y hxy
  simpa [pull] using h (p x) (p y) (p.injective.ne hxy)
end Trotignon.Minimality

namespace Trotignon.Minimality
open Equiv SimpleGraph
variable {n : ℕ} {G : SimpleGraph (Fin n)} {s : Perm (Fin n)}

/-- One bit for each ordered pair and each possible answer to the adjacency question. -/
def slot (i j : Fin n) (b : Bool) : ℕ := 32*i.val + 2*j.val + b.toNat

def Valid (G : SimpleGraph (Fin n)) (w : ℕ) : Prop :=
  ∀ i j b, w.testBit (slot i j b) → (G.Adj i j ↔ b = true)

lemma Valid.union {v w : ℕ} (hv : Valid G v) (hw : Valid G w) : Valid G (v ||| w) := by
  intro i j b h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  exact h.elim (hv i j b) (hw i j b)

lemma single (hn : n ≤ 16) {i j : Fin n} {b : Bool} (h : G.Adj i j ↔ b = true) :
    Valid G (2 ^ slot i j b) := by
  intro u v c e
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at e
  unfold slot at e
  have : i = u ∧ j = v ∧ b = c := by
    have bc : b = c := by
      have em := congrArg (fun t : ℕ => t % 2) e
      cases b <;> cases c <;> simp [Nat.add_mod, Nat.mul_mod] at em ⊢
    subst c
    have eu : i.val = u.val := by omega
    exact ⟨Fin.ext eu, Fin.ext (by omega), rfl⟩
  obtain ⟨rfl,rfl,rfl⟩ := this
  exact h

def orbit (s : Perm (Fin n)) : ℕ → Fin n → Fin n → Bool → ℕ
  | 0, _, _, _ => 0
  | k+1, i, j, b => (2 ^ slot i j b ||| 2 ^ slot j i b) ||| orbit s k (s i) (s j) (!b)

lemma valid_zero : Valid G 0 := by simp [Valid]

lemma valid_orbit (hn : n ≤ 16) (a : Anti G s) (k : ℕ) (i j : Fin n) (b : Bool)
    (ne : i ≠ j) (h : G.Adj i j ↔ b = true) : Valid G (orbit s k i j b) := by
  induction k generalizing i j b with
  | zero => exact valid_zero
  | succ k ih =>
    apply Valid.union ((single hn h).union (single hn (show G.Adj j i ↔ b = true from by rw [adj_comm]; exact h)))
    apply ih _ _ _ (s.injective.ne ne)
    have e := a i j ne
    cases b <;> simp_all only [Bool.not_true, Bool.not_false, Bool.false_eq_true] <;> tauto

/-- A compact finite universal quantifier with a Boolean result. -/
def everyAux (p : Fin n → Bool) : (k : ℕ) → k ≤ n → Bool
  | 0, _ => true
  | k+1, h => p ⟨k,h⟩ && everyAux p k (by omega)

def every (p : Fin n → Bool) := everyAux p n le_rfl

lemma every_ok {p : Fin n → Bool} (h : every p = true) (i : Fin n) : p i = true := by
  suffices ∀ k (hk : k ≤ n), everyAux p k hk = true → i.val < k → p i = true from
    this n le_rfl h i.isLt
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro hk hh hi
    rw [everyAux, Bool.and_eq_true] at hh
    by_cases e : i.val = k
    · exact (show i = ⟨k,hk⟩ from Fin.ext e).symm ▸ hh.1
    exact ih _ hh.2 (by omega)

variable [NeZero n]

def vertex (n : ℕ) [NeZero n] (z i : ℕ) := Fin.ofNat n ((z >>> (4*i)) % 16)
def ring5 (i j : Fin 5) := decide (j = i+1 ∨ i = j+1)

def pent (n : ℕ) [NeZero n] (w z : ℕ) : Bool :=
  every fun i : Fin 5 => every fun j : Fin 5 =>
    let u := vertex n z i.val
    let v := vertex n z j.val
    if i = j then true else decide (u ≠ v) && w.testBit (slot u v (ring5 i j))

lemma pent_ok {w z : ℕ} (hw : Valid G w) (e : pent n w z = true) : Good G := by
  have off (i j : Fin 5) (h : i ≠ j) : vertex n z i.val ≠ vertex n z j.val ∧
      w.testBit (slot (vertex n z i.val) (vertex n z j.val) (ring5 i j)) = true := by
    simpa [h] using every_ok (every_ok e i) j
  refine .inl ⟨fun i => vertex n z i.val,fun i j he => by
    by_contra ne; exact (off i j ne).1 he, ?_⟩
  intro i j
  by_cases h : i = j
  · subst j
    have no : ∀ x : Fin 5, x ≠ x+1 := by decide
    simp [no i]
  simpa [ring5] using hw _ _ _ (off i j h).2

def colour (z : ℕ) (i : Fin n) := Fin.ofNat 4 (z >>> (2*i.val))

def parts (n : ℕ) [NeZero n] (w z : ℕ) (rect : Bool) : Bool :=
  (every fun t : Fin 4 => decide (colour z (vertex n (z >>> 32) t.val) = t)) &&
  every fun i : Fin n => every fun j : Fin n =>
    let a := colour z i
    let b := colour z j
    if a = 0 ∧ b = 1 then w.testBit (slot i j rect)
    else if a = 2 ∧ b = 3 then w.testBit (slot i j true)
    else if rect ∧ ((a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 2)) then w.testBit (slot i j false)
    else true

lemma parts_ok {w z : ℕ} {rect : Bool} (hw : Valid G w) (e : parts n w z rect = true) :
    Good G := by
  unfold parts at e
  rw [Bool.and_eq_true] at e
  have onto : Function.Surjective (colour (n := n) z) :=
    fun t => ⟨_, of_decide_eq_true (every_ok e.1 t)⟩
  have f := fun i j => every_ok (every_ok e.2 i) j
  cases rect
  · refine .inr (.inl ⟨_,onto,?_,?_⟩)
    · intro i j hi hj
      exact (hw i j false (by simpa [hi,hj] using f i j)).not.mpr (by decide)
    · intro i j hi hj
      exact (hw i j true (by simpa [hi,hj] using f i j)).mpr rfl
  · refine .inr (.inr ⟨_,onto,?_,?_,?_,?_⟩)
    all_goals
      intro i j hi hj
      first
      | exact (hw i j false (by simpa [hi,hj] using f i j)).not.mpr (by decide)
      | exact (hw i j true (by simpa [hi,hj] using f i j)).mpr rfl

inductive Tree where
  | leaf (code : ℕ)
  | fork (code : ℕ) (left right : Tree)

def check (s : Perm (Fin n)) : Tree → ℕ → Bool
  | .leaf z, w =>
    if z % 4 = 0 then pent n w (z >>> 2)
    else parts n w (z >>> 2) (z % 4 == 2)
  | .fork z l r, w =>
    let i := vertex n z 0
    let j := vertex n z 1
    decide (i ≠ j) &&
      (check s l (w ||| orbit s (z >>> 8) i j false) &&
       check s r (w ||| orbit s (z >>> 8) i j true))

theorem check_ok (hn : n ≤ 16) (a : Anti G s) (t : Tree) {w : ℕ} (hw : Valid G w)
    (e : check s t w = true) : Good G := by
  induction t generalizing w with
  | leaf z =>
    rw [check] at e
    split at e
    · exact pent_ok hw e
    · exact parts_ok hw e
  | fork z l r hl hr =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at e
    by_cases h : G.Adj (vertex n z 0) (vertex n z 1)
    · exact hr (hw.union (valid_orbit hn a _ _ _ true e.1 (by simp [h]))) e.2.2
    · exact hl (hw.union (valid_orbit hn a _ _ _ false e.1 (by simp [h]))) e.2.1
end Trotignon.Minimality

namespace Trotignon.Minimality
open Equiv Trotignon.Minimality.Tree
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/- Generated certificate data. For a fork, the low nibbles are endpoints and
the remaining bits specify the number of propagation steps. A leaf has tag
0 for an induced pentagon, 1 for a skew partition or 2 for a symmetric
partition. Its payload gives the vertices or colours and surjectivity witnesses. -/

def s4 : Perm (Fin 4) where
  toFun := ![1,2,3,0]
  invFun := ![3,0,1,2]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

theorem type_s4 : s4.cycleType = {4} := by decide +kernel

def tree_s4 : Tree :=
  (fork 1040 (fork 544 (leaf 216054034858849) (leaf 141579301945801)) (fork 544 (leaf 216054034858849) (leaf
    141579301945801)))

theorem checked_s4 : check s4 tree_s4 0 = true := by decide +kernel

def s8 : Perm (Fin 8) where
  toFun := ![1,2,3,4,5,6,7,0]
  invFun := ![7,0,1,2,3,4,5,6]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

theorem type_s8 : s8.cycleType = {8} := by decide +kernel

def tree_s8 : Tree :=
  (fork 2064 (fork 2080 (fork 2096 (fork 1088 (leaf 216054035032929) (leaf 216054035080033)) (fork 1088 (leaf
    146235046754273) (leaf 360914691994257))) (fork 2096 (fork 1088 (leaf 141579302062537) (leaf
    141579302206921)) (fork 1088 (leaf 290545947811473) (leaf 142129058013129)))) (fork 2080 (fork 2096 (fork
    1088 (leaf 216603790911393) (leaf 216054035096417)) (fork 1088 (leaf 497529011808865) (leaf
    216054035080033))) (fork 2096 (fork 1088 (leaf 422779400931913) (leaf 142129057946313)) (fork 1088 (leaf
    141579302062537) (leaf 282316790476169)))))

theorem checked_s8 : check s8 tree_s8 0 = true := by decide +kernel

def s4_4 : Perm (Fin 8) where
  toFun := ![1,2,3,0,5,6,7,4]
  invFun := ![3,0,1,2,7,4,5,6]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

theorem type_s4_4 : s4_4.cycleType = {4,4} := by decide +kernel

def tree_s4_4 : Tree :=
  (fork 1040 (fork 544 (fork 1108 (fork 612 (fork 1088 (fork 1104 (fork 1120 (fork 1136 (leaf 216054035119969)
    (leaf 146235046754273)) (fork 1136 (leaf 216054035036001) (leaf 216054035003233))) (fork 1120 (fork 1136
    (leaf 212240104077097) (leaf 357341279205025)) (fork 1136 (leaf 216054035036001) (leaf 352994772300969))))
    (fork 1104 (fork 1120 (fork 1136 (leaf 216054035112801) (leaf 360914691994257)) (fork 1136 (leaf 1662220)
    (leaf 282866546236553))) (fork 1120 (fork 1136 (leaf 216054035080033) (leaf 352960412563081)) (fork 1136
    (leaf 282866546236553) (leaf 1868992))))) (fork 1088 (fork 1104 (fork 1120 (fork 1136 (leaf
    216054035119969) (leaf 146235046754273)) (fork 1136 (leaf 287247412928161) (leaf 290545947811473))) (fork
    1120 (fork 1136 (leaf 212240104073001) (leaf 1907020)) (fork 1136 (leaf 216054035025761) (leaf
    352960412611721)))) (fork 1104 (fork 1120 (fork 1136 (leaf 146509924655073) (leaf 216054035110753)) (fork
    1136 (leaf 287247412928161) (leaf 282866546286217))) (fork 1120 (fork 1136 (leaf 282333970341161) (leaf
    352960412611721)) (fork 1136 (leaf 282900906024105) (leaf 1868992)))))) (fork 612 (fork 1088 (fork 1104
    (fork 1120 (fork 1136 (leaf 216054035119969) (leaf 146235046754273)) (fork 1136 (leaf 216054035052385)
    (leaf 216054035052385))) (fork 1120 (fork 1136 (leaf 498078767621793) (leaf 498078767621793)) (fork 1136
    (leaf 501652180412049) (leaf 493697900979849)))) (fork 1104 (fork 1120 (fork 1136 (leaf 216054035096417)
    (leaf 493440202941737)) (fork 1136 (leaf 1692940) (leaf 282866546236553))) (fork 1120 (fork 1136 (leaf
    216054035096417) (leaf 493732260717737)) (fork 1136 (leaf 282866546236553) (leaf 1868992))))) (fork 1088
    (fork 1104 (fork 1120 (fork 1136 (leaf 216054035119969) (leaf 146235046754273)) (fork 1136 (leaf
    212514981993257) (leaf 216054035045217))) (fork 1120 (fork 1136 (leaf 212240104073001) (leaf 1937740))
    (fork 1136 (leaf 216054034960225) (leaf 352960412611721)))) (fork 1104 (fork 1120 (fork 1136 (leaf
    146509924655073) (leaf 216054034914145)) (fork 1136 (leaf 427984901298849) (leaf 423638394394793))) (fork
    1120 (fork 1136 (leaf 431283436178065) (leaf 352960412611721)) (fork 1136 (leaf 423604034656905) (leaf
    1868992))))))) (fork 1108 (fork 612 (fork 1088 (fork 1104 (fork 1120 (fork 1136 (leaf 902272) (leaf
    357341279205025)) (fork 1136 (leaf 287247412878881) (leaf 141579302200777))) (fork 1120 (fork 1136 (leaf
    352977592432169) (leaf 357341279205025)) (fork 1136 (leaf 352702714523945) (leaf 141854180112329)))) (fork
    1104 (fork 1120 (fork 1136 (leaf 287247412878881) (leaf 360914691994257)) (fork 1136 (leaf 1662220) (leaf
    141579302200777))) (fork 1120 (fork 1136 (leaf 141579302121929) (leaf 352960412563081)) (fork 1136 (leaf
    141579302121929) (leaf 141579302206921))))) (fork 1088 (fork 1104 (fork 1120 (fork 1136 (leaf 902272)
    (leaf 357341279254049)) (fork 1136 (leaf 287247412928161) (leaf 290545947811473))) (fork 1120 (fork 1136
    (leaf 357341279254049) (leaf 1907020)) (fork 1136 (leaf 141579302062537) (leaf 141854180112329)))) (fork
    1104 (fork 1120 (fork 1136 (leaf 282883726155305) (leaf 141579301985737)) (fork 1136 (leaf
    287247412928161) (leaf 142129058013129))) (fork 1120 (fork 1136 (leaf 141579302116809) (leaf
    141888539763945)) (fork 1136 (leaf 142163417668841) (leaf 141579302206921)))))) (fork 612 (fork 1088 (fork
    1104 (fork 1120 (fork 1136 (leaf 902272) (leaf 493715080848937)) (fork 1136 (leaf 287247412878881) (leaf
    141579302151625))) (fork 1120 (fork 1136 (leaf 498078767621793) (leaf 498078767621793)) (fork 1136 (leaf
    501652180412049) (leaf 141854180112329)))) (fork 1104 (fork 1120 (fork 1136 (leaf 287247412878881) (leaf
    141579302184393)) (fork 1136 (leaf 1692940) (leaf 141579302184393))) (fork 1120 (fork 1136 (leaf
    141579302105545) (leaf 141888539829481)) (fork 1136 (leaf 141579302138313) (leaf 141579302206921)))))
    (fork 1088 (fork 1104 (fork 1120 (fork 1136 (leaf 902272) (leaf 357341279254049)) (fork 1136 (leaf
    423621214525993) (leaf 423071458707753))) (fork 1120 (fork 1136 (leaf 357341279254049) (leaf 1937740))
    (fork 1136 (leaf 141579302128073) (leaf 141854180112329)))) (fork 1104 (fork 1120 (fork 1136 (leaf
    427984901298849) (leaf 141579302182345)) (fork 1136 (leaf 427984901298849) (leaf 142129058013129))) (fork
    1120 (fork 1136 (leaf 431283436178065) (leaf 141888539763945)) (fork 1136 (leaf 423604034656905) (leaf
    141579302206921)))))))) (fork 544 (fork 1108 (fork 612 (fork 1088 (fork 1104 (fork 1120 (fork 1136 (leaf
    216054035119969) (leaf 357341279205025)) (fork 1136 (leaf 216054035036001) (leaf 357066401297825))) (fork
    1120 (fork 1136 (leaf 216603790845857) (leaf 357341279205025)) (fork 1136 (leaf 216054035036001) (leaf
    352994772300969)))) (fork 1104 (fork 1120 (fork 1136 (leaf 216054035112801) (leaf 216054035112801)) (fork
    1136 (leaf 1662220) (leaf 282866546236553))) (fork 1120 (fork 1136 (leaf 352410656748105) (leaf
    352960412563081)) (fork 1136 (leaf 282866546236553) (leaf 1870912))))) (fork 1088 (fork 1104 (fork 1120
    (fork 1136 (leaf 216054035119969) (leaf 71502615717433)) (fork 1136 (leaf 216878668750753) (leaf
    216054034914145))) (fork 1120 (fork 1136 (leaf 216603790845857) (leaf 1907020)) (fork 1136 (leaf
    216054035025761) (leaf 352960412611721)))) (fork 1104 (fork 1120 (fork 1136 (leaf 71777493622329) (leaf
    216054035110753)) (fork 1136 (leaf 287247412928161) (leaf 282866546286217))) (fork 1120 (fork 1136 (leaf
    216054034960225) (leaf 352960412611721)) (fork 1136 (leaf 282900906024105) (leaf 1870912)))))) (fork 612
    (fork 1088 (fork 1104 (fork 1120 (fork 1136 (leaf 216054035119969) (leaf 71502615782969)) (fork 1136 (leaf
    216054035052385) (leaf 216054035052385))) (fork 1120 (fork 1136 (leaf 216603790911393) (leaf
    498078767621793)) (fork 1136 (leaf 216054035003233) (leaf 493697900979849)))) (fork 1104 (fork 1120 (fork
    1136 (leaf 216054035096417) (leaf 216054035080033)) (fork 1136 (leaf 1692940) (leaf 282866546236553)))
    (fork 1120 (fork 1136 (leaf 216054035096417) (leaf 493732260717737)) (fork 1136 (leaf 282866546236553)
    (leaf 1870912))))) (fork 1088 (fork 1104 (fork 1120 (fork 1136 (leaf 216054035119969) (leaf
    71502615717433)) (fork 1136 (leaf 216878668749729) (leaf 216054035045217))) (fork 1120 (fork 1136 (leaf
    216603790845857) (leaf 1937740)) (fork 1136 (leaf 422779400931913) (leaf 352960412611721)))) (fork 1104
    (fork 1120 (fork 1136 (leaf 427984901298849) (leaf 427435145484705)) (fork 1136 (leaf 427984901298849)
    (leaf 423638394394793))) (fork 1120 (fork 1136 (leaf 216054035091297) (leaf 352960412611721)) (fork 1136
    (leaf 423604034656905) (leaf 1870912))))))) (fork 1108 (fork 612 (fork 1088 (fork 1104 (fork 1120 (fork
    1136 (leaf 580672) (leaf 357341279205025)) (fork 1136 (leaf 287247412878881) (leaf 357066401297825)))
    (fork 1120 (fork 1136 (leaf 352977592432169) (leaf 357341279205025)) (fork 1136 (leaf 141579302105545)
    (leaf 71519795672313)))) (fork 1104 (fork 1120 (fork 1136 (leaf 287247412878881) (leaf 141579302151625))
    (fork 1136 (leaf 1662220) (leaf 141579302200777))) (fork 1120 (fork 1136 (leaf 352410656748105) (leaf
    141854180030153)) (fork 1136 (leaf 141579302121929) (leaf 141579302206921))))) (fork 1088 (fork 1104 (fork
    1120 (fork 1136 (leaf 580672) (leaf 357341279254049)) (fork 1136 (leaf 287247412928161) (leaf
    141579302193609))) (fork 1120 (fork 1136 (leaf 357341279254049) (leaf 1907020)) (fork 1136 (leaf
    286697657109921) (leaf 71519795672313)))) (fork 1104 (fork 1120 (fork 1136 (leaf 282883726155305) (leaf
    282041912565321)) (fork 1136 (leaf 287247412928161) (leaf 282866546286217))) (fork 1120 (fork 1136 (leaf
    141579302116809) (leaf 141854180026057)) (fork 1136 (leaf 142129057929929) (leaf 141579302206921))))))
    (fork 612 (fork 1088 (fork 1104 (fork 1120 (fork 1136 (leaf 580672) (leaf 493715080848937)) (fork 1136
    (leaf 287247412878881) (leaf 493148145165897))) (fork 1120 (fork 1136 (leaf 498078767621793) (leaf
    498078767621793)) (fork 1136 (leaf 141579302138313) (leaf 493697900979849)))) (fork 1104 (fork 1120 (fork
    1136 (leaf 287247412878881) (leaf 141579302184393)) (fork 1136 (leaf 1692940) (leaf 141579302184393)))
    (fork 1120 (fork 1136 (leaf 497803889713569) (leaf 141854180026057)) (fork 1136 (leaf 141579302138313)
    (leaf 141579302206921))))) (fork 1088 (fork 1104 (fork 1120 (fork 1136 (leaf 580672) (leaf
    357341279254049)) (fork 1136 (leaf 423621214525993) (leaf 141579302062537))) (fork 1120 (fork 1136 (leaf
    357341279254049) (leaf 1937740)) (fork 1136 (leaf 422779400931913) (leaf 71519795672313)))) (fork 1104
    (fork 1120 (fork 1136 (leaf 427984901298849) (leaf 427435145484705)) (fork 1136 (leaf 427984901298849)
    (leaf 71794673573113))) (fork 1120 (fork 1136 (leaf 141579301985737) (leaf 141854180026057)) (fork 1136
    (leaf 142129057946313) (leaf 141579302206921)))))))))

theorem checked_s4_4 : check s4_4 tree_s4_4 0 = true := by decide +kernel

def s12 : Perm (Fin 12) where
  toFun := ![1,2,3,4,5,6,7,8,9,10,11,0]
  invFun := ![11,0,1,2,3,4,5,6,7,8,9,10]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

theorem type_s12 : s12.cycleType = {12} := by decide +kernel

def tree_s12 : Tree :=
  (fork 3088 (fork 3104 (fork 3120 (fork 3136 (fork 3152 (fork 1632 (leaf 356791567955553) (leaf
    216054092937057)) (fork 1632 (leaf 498078812169889) (leaf 3036680))) (fork 3152 (leaf 3038736) (fork 1632
    (leaf 2545168) (leaf 1994132)))) (fork 3136 (fork 3152 (fork 1632 (leaf 146235113076705) (leaf
    216054092937057)) (fork 1632 (leaf 146235113568225) (leaf 2286920))) (fork 3152 (fork 1632 (leaf
    360914737083025) (leaf 97581689845234)) (fork 1632 (leaf 1499404) (leaf 1977748))))) (fork 3120 (fork 3136
    (fork 3152 (leaf 3006864) (fork 1632 (leaf 3009108) (leaf 2747792))) (fork 3152 (fork 1632 (leaf
    141579333180873) (leaf 141579369045449)) (fork 1632 (leaf 2974344) (leaf 141579368922569)))) (fork 3136
    (fork 3152 (fork 1632 (leaf 97306804075890) (leaf 290545991589521)) (fork 1632 (leaf 3025492) (leaf
    2991756))) (fork 3152 (fork 1632 (leaf 141579333180873) (leaf 142129122762697)) (fork 1632 (leaf 2764104)
    (leaf 423054323345801)))))) (fork 3104 (fork 3120 (fork 3136 (fork 3152 (fork 1632 (leaf 356791567940193)
    (leaf 3053064)) (fork 1632 (leaf 216603851990945) (leaf 216054092937057))) (fork 3152 (fork 1632 (leaf
    2550156) (leaf 2811412)) (fork 1632 (leaf 216054095913825) (leaf 167400709789650)))) (fork 3136 (fork 3152
    (fork 1632 (leaf 779004049779297) (leaf 2287944)) (fork 1632 (leaf 779004049794657) (leaf
    216054092937057))) (fork 3152 (fork 1632 (leaf 3054032) (leaf 2811348)) (leaf 2283984)))) (fork 3120 (fork
    3136 (fork 3152 (fork 1632 (leaf 3004948) (leaf 2954764)) (fork 1632 (leaf 237769446104914) (leaf
    422779447593545))) (fork 3152 (fork 1632 (leaf 2974280) (leaf 142129102428873)) (fork 1632 (leaf
    141579333180873) (leaf 142129105656521)))) (fork 3136 (fork 3152 (fork 1632 (leaf 3005012) (leaf 3024208))
    (leaf 2502096)) (fork 3152 (fork 1632 (leaf 2501960) (leaf 564341567756937)) (fork 1632 (leaf
    141579333180873) (leaf 423054323407241)))))))

theorem checked_s12 : check s12 tree_s12 0 = true := by decide +kernel

def s8_4 : Perm (Fin 12) where
  toFun := ![1,2,3,4,5,6,7,0,9,10,11,8]
  invFun := ![7,0,1,2,3,4,5,6,11,8,9,10]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

theorem type_s8_4 : s8_4.cycleType = {8,4} := by decide +kernel

def tree_s8_4 : Tree :=
  (fork 2064 (fork 2080 (fork 2096 (fork 1088 (fork 1176 (fork 680 (fork 2176 (fork 2192 (fork 2208 (fork 2224
    (leaf 216054079597409) (leaf 638816301262497)) (fork 2224 (leaf 216054080431969) (leaf 2461128))) (fork
    2208 (fork 2224 (leaf 216054079335265) (leaf 639915812891297)) (leaf 2198984))) (fork 2192 (fork 2208
    (fork 2224 (leaf 216054100091745) (leaf 2723272)) (fork 2224 (leaf 2780700) (leaf 2461128))) (leaf
    2985416))) (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 216054079597409) (leaf 352977636734505))
    (fork 2224 (leaf 216054078548833) (leaf 2461128))) (fork 2208 (fork 2224 (leaf 216054079335265) (leaf
    3025500)) (leaf 2198984))) (fork 2192 (fork 2208 (fork 2224 (leaf 352977635948073) (leaf 2723272)) (fork
    2224 (leaf 569821945047713) (leaf 2461128))) (leaf 2985416)))) (fork 680 (fork 2176 (fork 2192 (fork 2208
    (fork 2224 (leaf 216054079597409) (leaf 352977636734505)) (fork 2224 (leaf 216054084626273) (leaf
    2461128))) (fork 2208 (fork 2224 (leaf 216054079335265) (leaf 780653316975265)) (leaf 2198984))) (fork
    2192 (fork 2208 (fork 2224 (leaf 216054095897441) (leaf 2723272)) (fork 2224 (leaf 2811420) (leaf
    2461128))) (leaf 2985416))) (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 216054079597409) (leaf
    352977636734505)) (fork 2224 (leaf 216054078548833) (leaf 2461128))) (fork 2208 (fork 2224 (leaf
    216054079335265) (leaf 3056220)) (leaf 2198984))) (fork 2192 (fork 2208 (fork 2224 (leaf 709185047799457)
    (leaf 2723272)) (fork 2224 (leaf 710559437335201) (leaf 2461128))) (leaf 2985416))))) (fork 1176 (fork 680
    (fork 2176 (fork 2192 (leaf 2018696) (fork 2208 (fork 2224 (leaf 1985928) (leaf 639915812891297)) (fork
    2224 (leaf 2002312) (leaf 635294428014761)))) (fork 2192 (fork 2208 (leaf 1969544) (fork 2224 (leaf
    2780700) (leaf 2711056))) (fork 2208 (fork 2224 (leaf 1985928) (leaf 634710312524425)) (fork 2224 (leaf
    2741776) (leaf 635534967081097))))) (fork 2176 (fork 2192 (leaf 2018696) (fork 2208 (fork 2224 (leaf
    1985928) (leaf 3025500)) (fork 2224 (leaf 2002312) (leaf 3003984)))) (fork 2192 (fork 2208 (leaf 1969544)
    (fork 2224 (leaf 569821945047713) (leaf 564341566773897))) (fork 2208 (fork 2224 (leaf 1985928) (leaf
    2973264)) (fork 2224 (leaf 564925682264233) (leaf 635534967081097)))))) (fork 680 (fork 2176 (fork 2192
    (leaf 2018696) (fork 2208 (fork 2224 (leaf 1985928) (leaf 780653316975265)) (fork 2224 (leaf 2002312)
    (leaf 775447816608393)))) (fork 2192 (fork 2208 (leaf 1969544) (fork 2224 (leaf 2811420) (leaf 2711056)))
    (fork 2208 (fork 2224 (leaf 1985928) (leaf 776031932098729)) (fork 2224 (leaf 2741776) (leaf
    635534967081097))))) (fork 2176 (fork 2192 (leaf 2018696) (fork 2208 (fork 2224 (leaf 1985928) (leaf
    3056220)) (fork 2224 (leaf 2002312) (leaf 3003984)))) (fork 2192 (fork 2208 (leaf 1969544) (fork 2224
    (leaf 710559437335201) (leaf 705663174551721))) (fork 2208 (fork 2224 (leaf 1985928) (leaf 2973264)) (fork
    2224 (leaf 705079059061385) (leaf 635534967081097)))))))) (fork 1088 (fork 1176 (fork 680 (fork 2176 (fork
    2192 (fork 2208 (fork 2224 (leaf 146235113600993) (leaf 146235113076705)) (fork 2224 (leaf
    216054080431969) (leaf 294944037559889))) (fork 2208 (fork 2224 (leaf 212789905287977) (leaf
    639915812891297)) (fork 2224 (leaf 216054080432993) (leaf 294944038608465)))) (fork 2192 (fork 2208 (fork
    2224 (leaf 216054100091745) (leaf 360914737083025)) (fork 2224 (leaf 2780700) (leaf 294944037822033)))
    (fork 2208 (fork 2224 (leaf 427160309391457) (leaf 635534946241161)) (fork 2224 (leaf 427160309915745)
    (leaf 2987472))))) (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 146235113600993) (leaf
    146235113076705)) (fork 2224 (leaf 568447555511969) (leaf 572020968298129))) (fork 2208 (fork 2224 (leaf
    212789904239401) (leaf 3025500)) (fork 2224 (leaf 216054077809505) (leaf 294944038608465)))) (fork 2192
    (fork 2208 (fork 2224 (leaf 146235111503841) (leaf 216054099568481)) (fork 2224 (leaf 569821945047713)
    (leaf 565441078397577))) (fork 2208 (fork 2224 (leaf 427160310177889) (leaf 427160311488609)) (fork 2224
    (leaf 565475438012585) (leaf 2987472)))))) (fork 680 (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf
    146235113600993) (leaf 146235113076705)) (fork 2224 (leaf 216054084626273) (leaf 216054084626273))) (fork
    2208 (fork 2224 (leaf 779553805346465) (leaf 780653316975265)) (fork 2224 (leaf 783127218132625) (leaf
    776272450325129)))) (fork 2192 (fork 2208 (fork 2224 (leaf 216054095897441) (leaf 427160328265825)) (fork
    2224 (leaf 2811420) (leaf 294944037822033))) (fork 2208 (fork 2224 (leaf 216054095897441) (leaf
    776306809940137)) (fork 2224 (leaf 427160309915745) (leaf 2987472))))) (fork 2176 (fork 2192 (fork 2208
    (fork 2224 (leaf 146235113600993) (leaf 146235113076705)) (fork 2224 (leaf 212789907647273) (leaf
    216054082792289))) (fork 2208 (fork 2224 (leaf 212789904239401) (leaf 3056220)) (fork 2224 (leaf
    493440244853033) (leaf 294944038608465)))) (fork 2192 (fork 2208 (fork 2224 (leaf 146235111503841) (leaf
    360914733937297)) (fork 2224 (leaf 710559437335201) (leaf 294944037822033))) (fork 2208 (fork 2224 (leaf
    360914738655889) (leaf 427160311488609)) (fork 2224 (leaf 706178570685065) (leaf 2987472))))))) (fork 1176
    (fork 680 (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 360914736558737) (leaf 147334624699361)) (fork
    2224 (leaf 216054080430945) (leaf 294944037559889))) (fork 2208 (fork 2224 (leaf 213339661085481) (leaf
    639915812891297)) (fork 2224 (leaf 216054080432993) (leaf 294944038608465)))) (fork 2192 (fork 2208 (fork
    2224 (leaf 216054100091745) (leaf 360914737083025)) (fork 2224 (leaf 2780700) (leaf 294944037822033)))
    (fork 2208 (fork 2224 (leaf 427160309391457) (leaf 634710312524425)) (fork 2224 (leaf 427160309915745)
    (leaf 2987472))))) (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 360914736558737) (leaf
    147334624699361)) (fork 2224 (leaf 569821945045665) (leaf 572020968297105))) (fork 2208 (fork 2224 (leaf
    213339660036905) (leaf 3025500)) (fork 2224 (leaf 216054077809505) (leaf 294944038608465)))) (fork 2192
    (fork 2208 (fork 2224 (leaf 147609501033441) (leaf 216054099567457)) (fork 2224 (leaf 569821945047713)
    (leaf 564341566773897))) (fork 2208 (fork 2224 (leaf 427160310177889) (leaf 427160311488609)) (fork 2224
    (leaf 564925682264233) (leaf 2987472)))))) (fork 680 (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf
    360914736558737) (leaf 147334624699361)) (fork 2224 (leaf 216054084625249) (leaf 216054084625249))) (fork
    2208 (fork 2224 (leaf 780653316973217) (leaf 780653316975265)) (fork 2224 (leaf 783127218131601) (leaf
    775447816608393)))) (fork 2192 (fork 2208 (fork 2224 (leaf 216054095897441) (leaf 427160328265825)) (fork
    2224 (leaf 2811420) (leaf 294944037822033))) (fork 2208 (fork 2224 (leaf 216054095897441) (leaf
    776031932098729)) (fork 2224 (leaf 427160309915745) (leaf 2987472))))) (fork 2176 (fork 2192 (fork 2208
    (fork 2224 (leaf 360914736558737) (leaf 147334624699361)) (fork 2224 (leaf 213614541351721) (leaf
    216054082792289))) (fork 2208 (fork 2224 (leaf 213339660036905) (leaf 3056220)) (fork 2224 (leaf
    493440244853033) (leaf 294944038608465)))) (fork 2192 (fork 2208 (fork 2224 (leaf 147609501033441) (leaf
    360914733937297)) (fork 2224 (leaf 710559437335201) (leaf 294944037822033))) (fork 2208 (fork 2224 (leaf
    360914738655889) (leaf 427160311488609)) (fork 2224 (leaf 705079059061385) (leaf 2987472))))))))) (fork
    2096 (fork 1088 (fork 1176 (fork 680 (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 639915833827873)
    (leaf 638816301262497)) (fork 2224 (leaf 2744720) (leaf 2461128))) (fork 2208 (fork 2224 (leaf
    635002370288169) (leaf 639915812891297)) (leaf 2198984))) (fork 2192 (fork 2208 (fork 2224 (leaf 2222480)
    (leaf 2221456)) (fork 2224 (leaf 2780700) (leaf 2461128))) (leaf 2985416))) (fork 2176 (fork 2192 (fork
    2208 (fork 2224 (leaf 639915833827873) (leaf 3007888)) (fork 2224 (leaf 568447555511969) (leaf 2461128)))
    (fork 2208 (fork 2224 (leaf 2485648) (leaf 3025500)) (leaf 2198984))) (fork 2192 (fork 2208 (fork 2224
    (leaf 564633624537641) (leaf 2221456)) (fork 2224 (leaf 569821945047713) (leaf 2461128))) (leaf
    2985416)))) (fork 680 (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 639915833827873) (leaf
    775739874372137)) (fork 2224 (leaf 2744720) (leaf 3006864))) (fork 2208 (fork 2224 (leaf 779553805346465)
    (leaf 780653316975265)) (leaf 2198984))) (fork 2192 (fork 2208 (fork 2224 (leaf 2222480) (leaf 2723272))
    (fork 2224 (leaf 2811420) (leaf 2461128))) (leaf 2985416))) (fork 2176 (fork 2192 (fork 2208 (fork 2224
    (leaf 639915833827873) (leaf 3007888)) (fork 2224 (leaf 705371116825129) (leaf 3006864))) (fork 2208 (fork
    2224 (leaf 2485648) (leaf 3056220)) (leaf 2198984))) (fork 2192 (fork 2208 (fork 2224 (leaf
    709185047799457) (leaf 2723272)) (fork 2224 (leaf 710559437335201) (leaf 2461128))) (leaf 2985416)))))
    (fork 1176 (fork 680 (fork 2176 (fork 2192 (leaf 2018696) (fork 2208 (fork 2224 (leaf 1985928) (leaf
    639915812891297)) (fork 2224 (leaf 2747792) (leaf 141579368529353)))) (fork 2192 (fork 2208 (leaf 1969544)
    (fork 2224 (leaf 2780700) (leaf 141579367340489))) (fork 2208 (fork 2224 (leaf 1985928) (leaf
    634710312524425)) (fork 2224 (leaf 141579347151305) (leaf 141579369053641))))) (fork 2176 (fork 2192 (leaf
    2018696) (fork 2208 (fork 2224 (leaf 2485648) (leaf 3025500)) (fork 2224 (leaf 2747792) (leaf
    141579368529353)))) (fork 2192 (fork 2208 (leaf 1969544) (fork 2224 (leaf 569821945047713) (leaf
    141579366956489))) (fork 2208 (fork 2224 (leaf 1985928) (leaf 142163461970153)) (fork 2224 (leaf
    142163461183721) (leaf 141579369053641)))))) (fork 680 (fork 2176 (fork 2192 (leaf 2018696) (fork 2208
    (fork 2224 (leaf 1985928) (leaf 780653316975265)) (fork 2224 (leaf 2002312) (leaf 141579368529353))))
    (fork 2192 (fork 2208 (leaf 1969544) (fork 2224 (leaf 2811420) (leaf 141579363146185))) (fork 2208 (fork
    2224 (leaf 2484624) (leaf 142163461970153)) (fork 2224 (leaf 141579351345609) (leaf 141579369053641)))))
    (fork 2176 (fork 2192 (leaf 2018696) (fork 2208 (fork 2224 (leaf 2485648) (leaf 3056220)) (fork 2224 (leaf
    2002312) (leaf 141579368529353)))) (fork 2192 (fork 2208 (leaf 1969544) (fork 2224 (leaf 710559437335201)
    (leaf 141579366956489))) (fork 2208 (fork 2224 (leaf 2484624) (leaf 142163461970153)) (fork 2224 (leaf
    705079059061385) (leaf 141579369053641)))))))) (fork 1088 (fork 1176 (fork 680 (fork 2176 (fork 2192 (fork
    2208 (fork 2224 (leaf 2020752) (leaf 638816301262497)) (fork 2224 (leaf 493423065499913) (leaf
    642389713658001))) (fork 2208 (fork 2224 (leaf 635002370288169) (leaf 639915812891297)) (fork 2224 (leaf
    493423068121353) (leaf 142953758051273)))) (fork 2192 (fork 2208 (fork 2224 (leaf 360914734330001) (leaf
    642389713785489)) (fork 2224 (leaf 2780700) (leaf 141579367336393))) (fork 2208 (fork 2224 (leaf
    634160556411145) (leaf 635534946241161)) (fork 2224 (leaf 141579347151305) (leaf 290545992375953)))))
    (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 2020752) (leaf 360914735902865)) (fork 2224 (leaf
    568447555511969) (leaf 290545991589521))) (fork 2208 (fork 2224 (leaf 493423067072777) (leaf 3025500))
    (fork 2224 (leaf 493423064975625) (leaf 142953758051273)))) (fork 2192 (fork 2208 (fork 2224 (leaf
    564633624537641) (leaf 360914733805713)) (fork 2224 (leaf 569821945047713) (leaf 143228634385353))) (fork
    2208 (fork 2224 (leaf 141579345848777) (leaf 142988095580393)) (fork 2224 (leaf 143262972963049) (leaf
    290545992375953)))))) (fork 680 (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 2020752) (leaf
    775739874372137)) (fork 2224 (leaf 493423065499913) (leaf 290545991065233))) (fork 2208 (fork 2224 (leaf
    779553805346465) (leaf 780653316975265)) (fork 2224 (leaf 290546008891025) (leaf 142953758051273)))) (fork
    2192 (fork 2208 (fork 2224 (leaf 360914734330001) (leaf 141579363150281)) (fork 2224 (leaf 2811420) (leaf
    141579363142089))) (fork 2208 (fork 2224 (leaf 423071501904169) (leaf 142988112357609)) (fork 2224 (leaf
    141579351345609) (leaf 290545992375953))))) (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 2020752)
    (leaf 360914735902865)) (fork 2224 (leaf 705371116825129) (leaf 493423069694217))) (fork 2208 (fork 2224
    (leaf 493423067072777) (leaf 3056220)) (fork 2224 (leaf 704529302161673) (leaf 142953758051273)))) (fork
    2192 (fork 2208 (fork 2224 (leaf 709185047799457) (leaf 712758459408529)) (fork 2224 (leaf
    710559437335201) (leaf 143228634385353))) (fork 2208 (fork 2224 (leaf 712758459536017) (leaf
    142988095580393)) (fork 2224 (leaf 706178570685065) (leaf 290545992375953))))))) (fork 1176 (fork 680
    (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 2020752) (leaf 639915812889249)) (fork 2224 (leaf
    493423065499913) (leaf 642389713658001))) (fork 2208 (fork 2224 (leaf 635552126085673) (leaf
    639915812891297)) (fork 2224 (leaf 493423068121353) (leaf 142129124335561)))) (fork 2192 (fork 2208 (fork
    2224 (leaf 360914734330001) (leaf 642389713785489)) (fork 2224 (leaf 2780700) (leaf 141579367340489)))
    (fork 2208 (fork 2224 (leaf 634160556411145) (leaf 634710312524425)) (fork 2224 (leaf 141579347151305)
    (leaf 142129124859849))))) (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 2020752) (leaf
    360914735902865)) (fork 2224 (leaf 569821945045665) (leaf 290545991589521))) (fork 2208 (fork 2224 (leaf
    493423067072777) (leaf 3025500)) (fork 2224 (leaf 493423064975625) (leaf 142129124335561)))) (fork 2192
    (fork 2208 (fork 2224 (leaf 565458258242089) (leaf 360914733805713)) (fork 2224 (leaf 569821945047713)
    (leaf 142129122762697))) (fork 2208 (fork 2224 (leaf 141579345848777) (leaf 142713217738985)) (fork 2224
    (leaf 142713217214697) (leaf 142129124859849)))))) (fork 680 (fork 2176 (fork 2192 (fork 2208 (fork 2224
    (leaf 2020752) (leaf 776289630169641)) (fork 2224 (leaf 493423065499913) (leaf 290545991065233))) (fork
    2208 (fork 2224 (leaf 780653316973217) (leaf 780653316975265)) (fork 2224 (leaf 290546008891025) (leaf
    142129124335561)))) (fork 2192 (fork 2208 (fork 2224 (leaf 360914734330001) (leaf 141579363150281)) (fork
    2224 (leaf 2811420) (leaf 141579363146185))) (fork 2208 (fork 2224 (leaf 423071501904169) (leaf
    142713234516201)) (fork 2224 (leaf 141579351345609) (leaf 142129124859849))))) (fork 2176 (fork 2192 (fork
    2208 (fork 2224 (leaf 2020752) (leaf 360914735902865)) (fork 2224 (leaf 706195750529577) (leaf
    493423069694217))) (fork 2208 (fork 2224 (leaf 493423067072777) (leaf 3056220)) (fork 2224 (leaf
    704529302161673) (leaf 142129124335561)))) (fork 2192 (fork 2208 (fork 2224 (leaf 710559437333153) (leaf
    712758459408529)) (fork 2224 (leaf 710559437335201) (leaf 142129122762697))) (fork 2208 (fork 2224 (leaf
    712758459536017) (leaf 142713217738985)) (fork 2224 (leaf 705079059061385) (leaf 142129124859849))))))))))
    (fork 2080 (fork 2096 (fork 1088 (fork 1176 (fork 680 (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf
    216603835475873) (leaf 638816301262497)) (fork 2224 (leaf 216054080431969) (leaf 638541423289761))) (fork
    2208 (fork 2224 (leaf 216603835213729) (leaf 639915812891297)) (fork 2224 (leaf 216054080431969) (leaf
    635569305856169)))) (fork 2192 (fork 2208 (fork 2224 (leaf 216054100091745) (leaf 647062638199361)) (fork
    2224 (leaf 2780700) (leaf 286422822645089))) (fork 2208 (fork 2224 (leaf 435956405682753) (leaf
    635534946241161)) (fork 2224 (leaf 435956403061313) (leaf 2989392))))) (fork 2176 (fork 2192 (fork 2208
    (fork 2224 (leaf 216603835475873) (leaf 72052415822393)) (fork 2224 (leaf 216603834689441) (leaf
    286422822382945))) (fork 2208 (fork 2224 (leaf 216603835213729) (leaf 3025500)) (fork 2224 (leaf
    216054077825889) (leaf 286422823431521)))) (fork 2192 (fork 2208 (fork 2224 (leaf 72052415298105) (leaf
    216054099570529)) (fork 2224 (leaf 569821945047713) (leaf 565441078397577))) (fork 2208 (fork 2224 (leaf
    435956402537025) (leaf 435956404634177)) (fork 2224 (leaf 435956403061313) (leaf 2989392)))))) (fork 680
    (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 216603835475873) (leaf 72052432599609)) (fork 2224 (leaf
    216054084626273) (leaf 216054084628321))) (fork 2208 (fork 2224 (leaf 216603851990945) (leaf
    780653316975265)) (fork 2224 (leaf 497803931656609) (leaf 776272450325129)))) (fork 2192 (fork 2208 (fork
    2224 (leaf 216054095897441) (leaf 352410699987529)) (fork 2224 (leaf 2811420) (leaf 286422822645089)))
    (fork 2208 (fork 2224 (leaf 216054095913825) (leaf 435956404634177)) (fork 2224 (leaf 435956403061313)
    (leaf 2989392))))) (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 216603835475873) (leaf
    72052415822393)) (fork 2224 (leaf 216603834427297) (leaf 216054082791265))) (fork 2208 (fork 2224 (leaf
    216603835213729) (leaf 3056220)) (fork 2224 (leaf 435956407255617) (leaf 286422823431521)))) (fork 2192
    (fork 2208 (fork 2224 (leaf 709185047799457) (leaf 708910169826721)) (fork 2224 (leaf 710559437335201)
    (leaf 706212930300073))) (fork 2208 (fork 2224 (leaf 717431383949889) (leaf 435956404634177)) (fork 2224
    (leaf 706178570685065) (leaf 2989392))))))) (fork 1176 (fork 680 (fork 2176 (fork 2192 (fork 2208 (fork
    2224 (leaf 216054079660897) (leaf 639915812889249)) (fork 2224 (leaf 216054080430945) (leaf
    638541423288737))) (fork 2208 (fork 2224 (leaf 217703346840481) (leaf 639915812891297)) (fork 2224 (leaf
    216054080430945) (leaf 635294428014761)))) (fork 2192 (fork 2208 (fork 2224 (leaf 216054100091745) (leaf
    647062638199361)) (fork 2224 (leaf 2780700) (leaf 286422822645089))) (fork 2208 (fork 2224 (leaf
    435956405682753) (leaf 634710312524425)) (fork 2224 (leaf 435956403061313) (leaf 2989392))))) (fork 2176
    (fork 2192 (fork 2208 (fork 2224 (leaf 216054079660897) (leaf 72602171619897)) (fork 2224 (leaf
    217978224223137) (leaf 286422822382945))) (fork 2208 (fork 2224 (leaf 217703346840481) (leaf 3025500))
    (fork 2224 (leaf 216054077825889) (leaf 286422823431521)))) (fork 2192 (fork 2208 (fork 2224 (leaf
    72877049002553) (leaf 216054099570529)) (fork 2224 (leaf 569821945047713) (leaf 564341566773897))) (fork
    2208 (fork 2224 (leaf 435956402537025) (leaf 435956404634177)) (fork 2224 (leaf 435956403061313) (leaf
    2989392)))))) (fork 680 (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 216054079660897) (leaf
    72602188397113)) (fork 2224 (leaf 216054084625249) (leaf 216054084628321))) (fork 2208 (fork 2224 (leaf
    217703363617697) (leaf 780653316975265)) (fork 2224 (leaf 497803931656609) (leaf 775447816608393)))) (fork
    2192 (fork 2208 (fork 2224 (leaf 216054095897441) (leaf 352410699987529)) (fork 2224 (leaf 2811420) (leaf
    286422822645089))) (fork 2208 (fork 2224 (leaf 216054095913825) (leaf 435956404634177)) (fork 2224 (leaf
    435956403061313) (leaf 2989392))))) (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 216054079660897)
    (leaf 72602171619897)) (fork 2224 (leaf 217978223960993) (leaf 216054082790241))) (fork 2208 (fork 2224
    (leaf 217703346840481) (leaf 3056220)) (fork 2224 (leaf 435956407255617) (leaf 286422823431521)))) (fork
    2192 (fork 2208 (fork 2224 (leaf 710559437333153) (leaf 708910169825697)) (fork 2224 (leaf
    710559437335201) (leaf 705663174551721))) (fork 2208 (fork 2224 (leaf 717431383949889) (leaf
    435956404634177)) (fork 2224 (leaf 705079059061385) (leaf 2989392)))))))) (fork 1088 (fork 1176 (fork 680
    (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 497529056373345) (leaf 638816301262497)) (fork 2224
    (leaf 216054080431969) (leaf 2775504))) (fork 2208 (fork 2224 (leaf 497529056111201) (leaf
    639915812891297)) (leaf 2202824))) (fork 2192 (fork 2208 (fork 2224 (leaf 216054100091745) (leaf 2727112))
    (fork 2224 (leaf 2780700) (leaf 3037648))) (leaf 2989256))) (fork 2176 (fork 2192 (fork 2208 (fork 2224
    (leaf 497529056373345) (leaf 71502660019769)) (fork 2224 (leaf 497529055324769) (leaf 2775504))) (fork
    2208 (fork 2224 (leaf 497529056111201) (leaf 3025500)) (leaf 2202824))) (fork 2192 (fork 2208 (fork 2224
    (leaf 71502659233337) (leaf 2727112)) (fork 2224 (leaf 569821945047713) (leaf 2464968))) (leaf 2989256))))
    (fork 680 (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 497529056373345) (leaf 71502660019769)) (fork
    2224 (leaf 216054084626273) (leaf 2464968))) (fork 2208 (fork 2224 (leaf 497529056111201) (leaf
    780653316975265)) (leaf 2202824))) (fork 2192 (fork 2208 (fork 2224 (leaf 216054095897441) (leaf 3054032))
    (fork 2224 (leaf 2811420) (leaf 3037648))) (leaf 2989256))) (fork 2176 (fork 2192 (fork 2208 (fork 2224
    (leaf 497529056373345) (leaf 71502660019769)) (fork 2224 (leaf 497529055324769) (leaf 2464968))) (fork
    2208 (fork 2224 (leaf 497529056111201) (leaf 3056220)) (leaf 2202824))) (fork 2192 (fork 2208 (fork 2224
    (leaf 709185047799457) (leaf 3054032)) (fork 2224 (leaf 710559437335201) (leaf 2464968))) (leaf
    2989256))))) (fork 1176 (fork 680 (fork 2176 (fork 2192 (leaf 1699016) (fork 2208 (fork 2224 (leaf
    1696968) (leaf 639915812891297)) (fork 2224 (leaf 1697992) (leaf 635294428014761)))) (fork 2192 (fork 2208
    (leaf 1695944) (fork 2224 (leaf 2780700) (leaf 3037648))) (fork 2208 (fork 2224 (leaf 2283984) (leaf
    634710312524425)) (fork 2224 (leaf 2546128) (leaf 635534967081097))))) (fork 2176 (fork 2192 (leaf
    1699016) (fork 2208 (fork 2224 (leaf 1696968) (leaf 3025500)) (fork 2224 (leaf 1697992) (leaf 2759120))))
    (fork 2192 (fork 2208 (leaf 1695944) (fork 2224 (leaf 569821945047713) (leaf 564341566773897))) (fork 2208
    (fork 2224 (leaf 2283984) (leaf 2267600)) (fork 2224 (leaf 564925682264233) (leaf 635534967081097))))))
    (fork 680 (fork 2176 (fork 2192 (leaf 1699016) (fork 2208 (fork 2224 (leaf 1696968) (leaf
    780653316975265)) (fork 2224 (leaf 2496976) (leaf 775447816608393)))) (fork 2192 (fork 2208 (leaf 1695944)
    (fork 2224 (leaf 2811420) (leaf 3037648))) (fork 2208 (fork 2224 (leaf 1696968) (leaf 776031932098729))
    (fork 2224 (leaf 2546128) (leaf 635534967081097))))) (fork 2176 (fork 2192 (leaf 1699016) (fork 2208 (fork
    2224 (leaf 1696968) (leaf 3056220)) (fork 2224 (leaf 2496976) (leaf 2759120)))) (fork 2192 (fork 2208
    (leaf 1695944) (fork 2224 (leaf 710559437335201) (leaf 705663174551721))) (fork 2208 (fork 2224 (leaf
    1696968) (leaf 2267600)) (fork 2224 (leaf 705079059061385) (leaf 635534967081097))))))))) (fork 2096 (fork
    1088 (fork 1176 (fork 680 (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 1699152) (leaf
    638816301262497)) (fork 2224 (leaf 502201978683777) (leaf 286697702403489))) (fork 2208 (fork 2224 (leaf
    502201980256641) (leaf 639915812891297)) (fork 2224 (leaf 502201978159489) (leaf 72619373426937)))) (fork
    2192 (fork 2208 (fork 2224 (leaf 352410700183881) (leaf 352410699921737)) (fork 2224 (leaf 2780700) (leaf
    141579367336393))) (fork 2208 (fork 2224 (leaf 422779446020681) (leaf 142953737013961)) (fork 2224 (leaf
    141579347151305) (leaf 422779445496393))))) (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 1699152)
    (leaf 352410700970313)) (fork 2224 (leaf 568447555511969) (leaf 572570723058049))) (fork 2208 (fork 2224
    (leaf 502201980256641) (leaf 3025500)) (fork 2224 (leaf 502201978945921) (leaf 72619373426937)))) (fork
    2192 (fork 2208 (fork 2224 (leaf 564633624537641) (leaf 563516933032521)) (fork 2224 (leaf
    569821945047713) (leaf 565441078397577))) (fork 2208 (fork 2224 (leaf 141579345840585) (leaf
    142953735965385)) (fork 2224 (leaf 143228613085897) (leaf 422779445496393)))))) (fork 680 (fork 2176 (fork
    2192 (fork 2208 (fork 2224 (leaf 1699152) (leaf 775739874372137)) (fork 2224 (leaf 502201978683777) (leaf
    774623182867017))) (fork 2208 (fork 2224 (leaf 779553805346465) (leaf 780653316975265)) (fork 2224 (leaf
    783676973678977) (leaf 776272450325129)))) (fork 2192 (fork 2208 (fork 2224 (leaf 352410700183881) (leaf
    141579363142089)) (fork 2224 (leaf 2811420) (leaf 141579363142089))) (fork 2208 (fork 2224 (leaf
    502201997033857) (leaf 142953735965385)) (fork 2224 (leaf 141579351345609) (leaf 422779445496393)))))
    (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 1699152) (leaf 352410700970313)) (fork 2224 (leaf
    502201978683777) (leaf 286697700306337))) (fork 2208 (fork 2224 (leaf 502201980256641) (leaf 3056220))
    (fork 2224 (leaf 422779447593545) (leaf 72619373426937)))) (fork 2192 (fork 2208 (fork 2224 (leaf
    709185047799457) (leaf 286697704762785)) (fork 2224 (leaf 710559437335201) (leaf 72894249761017))) (fork
    2208 (fork 2224 (leaf 422779442874953) (leaf 142953735965385)) (fork 2224 (leaf 143228617280201) (leaf
    422779445496393))))))) (fork 1176 (fork 680 (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 1699152)
    (leaf 639915812889249)) (fork 2224 (leaf 502201978683777) (leaf 286697702403489))) (fork 2208 (fork 2224
    (leaf 502201980256641) (leaf 639915812891297)) (fork 2224 (leaf 502201978159489) (leaf 72344495586553))))
    (fork 2192 (fork 2208 (fork 2224 (leaf 352410700183881) (leaf 352410699921737)) (fork 2224 (leaf 2780700)
    (leaf 141579367340489))) (fork 2208 (fork 2224 (leaf 422779446020681) (leaf 142129103297225)) (fork 2224
    (leaf 141579347151305) (leaf 142129102510793))))) (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf
    1699152) (leaf 352410700970313)) (fork 2224 (leaf 569821945045665) (leaf 572570723058049))) (fork 2208
    (fork 2224 (leaf 502201980256641) (leaf 3025500)) (fork 2224 (leaf 502201978945921) (leaf
    72344495586553)))) (fork 2192 (fork 2208 (fork 2224 (leaf 565458258242089) (leaf 563516933036617)) (fork
    2224 (leaf 569821945047713) (leaf 564341566773897))) (fork 2208 (fork 2224 (leaf 141579345844681) (leaf
    142129102248649)) (fork 2224 (leaf 142129101462217) (leaf 142129102510793)))))) (fork 680 (fork 2176 (fork
    2192 (fork 2208 (fork 2224 (leaf 1699152) (leaf 776289630169641)) (fork 2224 (leaf 502201978683777) (leaf
    774623182871113))) (fork 2208 (fork 2224 (leaf 780653316973217) (leaf 780653316975265)) (fork 2224 (leaf
    783676973678977) (leaf 775447816608393)))) (fork 2192 (fork 2208 (fork 2224 (leaf 352410700183881) (leaf
    141579363146185)) (fork 2224 (leaf 2811420) (leaf 141579363146185))) (fork 2208 (fork 2224 (leaf
    502201997033857) (leaf 142129102248649)) (fork 2224 (leaf 141579351345609) (leaf 142129102510793)))))
    (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 1699152) (leaf 352410700970313)) (fork 2224 (leaf
    502201978683777) (leaf 286697700306337))) (fork 2208 (fork 2224 (leaf 502201980256641) (leaf 3056220))
    (fork 2224 (leaf 422779447593545) (leaf 72344495586553)))) (fork 2192 (fork 2208 (fork 2224 (leaf
    710559437333153) (leaf 286697704762785)) (fork 2224 (leaf 710559437335201) (leaf 72344494013689))) (fork
    2208 (fork 2224 (leaf 422779442874953) (leaf 142129102248649)) (fork 2224 (leaf 142129105656521) (leaf
    142129102510793)))))))) (fork 1088 (fork 1176 (fork 680 (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf
    639915833827873) (leaf 638816301262497)) (fork 2224 (leaf 2024784) (leaf 2464968))) (fork 2208 (fork 2224
    (leaf 635002370288169) (leaf 639915812891297)) (leaf 2202824))) (fork 2192 (fork 2208 (fork 2224 (leaf
    1994064) (leaf 2727112)) (fork 2224 (leaf 2780700) (leaf 2464968))) (leaf 2989256))) (fork 2176 (fork 2192
    (fork 2208 (fork 2224 (leaf 639915833827873) (leaf 1976656)) (fork 2224 (leaf 568447555511969) (leaf
    2464968))) (fork 2208 (fork 2224 (leaf 2007376) (leaf 3025500)) (leaf 2202824))) (fork 2192 (fork 2208
    (fork 2224 (leaf 564633624537641) (leaf 2727112)) (fork 2224 (leaf 569821945047713) (leaf 2464968))) (leaf
    2989256)))) (fork 680 (fork 2176 (fork 2192 (fork 2208 (fork 2224 (leaf 639915833827873) (leaf
    775739874372137)) (fork 2224 (leaf 2024784) (leaf 2464968))) (fork 2208 (fork 2224 (leaf 779553805346465)
    (leaf 780653316975265)) (leaf 2202824))) (fork 2192 (fork 2208 (fork 2224 (leaf 1994064) (leaf 2727112))
    (fork 2224 (leaf 2811420) (leaf 2464968))) (leaf 2989256))) (fork 2176 (fork 2192 (fork 2208 (fork 2224
    (leaf 639915833827873) (leaf 1976656)) (fork 2224 (leaf 705371116825129) (leaf 2464968))) (fork 2208 (fork
    2224 (leaf 2007376) (leaf 3056220)) (leaf 2202824))) (fork 2192 (fork 2208 (fork 2224 (leaf
    709185047799457) (leaf 2727112)) (fork 2224 (leaf 710559437335201) (leaf 2464968))) (leaf 2989256)))))
    (fork 1176 (fork 680 (fork 2176 (fork 2192 (leaf 1699016) (fork 2208 (fork 2224 (leaf 1696968) (leaf
    639915812891297)) (fork 2224 (leaf 1697992) (leaf 282316834778505)))) (fork 2192 (fork 2208 (leaf 1695944)
    (fork 2224 (leaf 2780700) (leaf 141579367340489))) (fork 2208 (fork 2224 (leaf 1696968) (leaf
    634710312524425)) (fork 2224 (leaf 141579347151305) (leaf 282316835040649))))) (fork 2176 (fork 2192 (leaf
    1699016) (fork 2208 (fork 2224 (leaf 1696968) (leaf 3025500)) (fork 2224 (leaf 1697992) (leaf
    282316834778505)))) (fork 2192 (fork 2208 (leaf 1695944) (fork 2224 (leaf 569821945047713) (leaf
    282316833992073))) (fork 2208 (fork 2224 (leaf 1696968) (leaf 423638438697129)) (fork 2224 (leaf
    423638437910697) (leaf 282316835040649)))))) (fork 680 (fork 2176 (fork 2192 (leaf 1699016) (fork 2208
    (fork 2224 (leaf 1696968) (leaf 780653316975265)) (fork 2224 (leaf 1697992) (leaf 282316834778505))))
    (fork 2192 (fork 2208 (leaf 1695944) (fork 2224 (leaf 2811420) (leaf 141579363146185))) (fork 2208 (fork
    2224 (leaf 1696968) (leaf 423638438697129)) (fork 2224 (leaf 141579351345609) (leaf 282316835040649)))))
    (fork 2176 (fork 2192 (leaf 1699016) (fork 2208 (fork 2224 (leaf 1696968) (leaf 3056220)) (fork 2224 (leaf
    1697992) (leaf 282316834778505)))) (fork 2192 (fork 2208 (leaf 1695944) (fork 2224 (leaf 710559437335201)
    (leaf 282316833992073))) (fork 2208 (fork 2224 (leaf 1696968) (leaf 423638438697129)) (fork 2224 (leaf
    705079059061385) (leaf 282316835040649)))))))))))

theorem checked_s8_4 : check s8_4 tree_s8_4 0 = true := by decide +kernel

def s4_4_4 : Perm (Fin 12) where
  toFun := ![1,2,3,0,5,6,7,4,9,10,11,8]
  invFun := ![3,0,1,2,7,4,5,6,11,8,9,10]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

theorem type_s4_4_4 : s4_4_4.cycleType = {4,4,4} := by decide +kernel

def tree_s4_4_4 : Tree :=
  (fork 1088 (fork 1104 (fork 1120 (fork 1136 (leaf 580672) (fork 1152 (fork 1168 (fork 1184 (fork 1200 (leaf
    584768) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 357341337187873)) (leaf 2941316))
    (fork 1188 (fork 1204 (leaf 357341337187873) (leaf 3056220)) (fork 1204 (leaf 709734802540577) (leaf
    2756036)))) (fork 1172 (fork 1188 (fork 1204 (leaf 3053836) (leaf 3054156)) (leaf 2941316)) (fork 1188
    (fork 1204 (leaf 357341337187873) (leaf 2267596)) (fork 1204 (leaf 709734802540577) (leaf 2756036))))))
    (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 2675076) (fork 1204 (leaf 705371116825129) (leaf
    1942860))) (fork 1188 (leaf 2157956) (leaf 1756484))) (fork 1172 (fork 1188 (fork 1204 (leaf
    704821361026601) (leaf 704821360961065)) (fork 1204 (leaf 706195750562345) (leaf 705645994682921))) (fork
    1188 (leaf 2157956) (leaf 1756484)))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    2251020)) (leaf 2395588)) (fork 1188 (fork 1204 (leaf 357341314905633) (leaf 3056220)) (leaf 2493892)))
    (fork 1172 (fork 1188 (fork 1204 (leaf 3053836) (leaf 3054028)) (leaf 2395588)) (fork 1188 (fork 1204
    (leaf 228973321517906) (leaf 2991628)) (leaf 2493892)))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172
    (fork 1188 (fork 1204 (leaf 1699152) (leaf 357341337187873)) (fork 1204 (leaf 2496780) (leaf
    357341337187873))) (fork 1188 (fork 1204 (leaf 357341337187873) (leaf 3056220)) (fork 1204 (leaf 2990668)
    (leaf 2759116)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2419076) (leaf 717981139641857)) (fork 1204 (leaf
    2419076) (leaf 717981139641857))) (leaf 1740100))) (leaf 3056204)) (fork 1200 (fork 1156 (fork 1172 (fork
    1188 (fork 1204 (leaf 1699152) (leaf 704254424130121)) (leaf 2199752)) (leaf 2248904)) (fork 1172 (fork
    1188 (fork 1204 (leaf 704254424294985) (leaf 704254424163913)) (fork 1204 (leaf 704254424296009) (leaf
    704254424164937))) (leaf 1740100))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    1976652)) (leaf 2265288)) (fork 1188 (fork 1204 (leaf 2007372) (leaf 3056220)) (leaf 1756484))) (fork 1172
    (fork 1188 (fork 1204 (leaf 3055884) (leaf 3056076)) (leaf 2395588)) (fork 1188 (fork 1204 (leaf 3055884)
    (leaf 635534958692489)) (leaf 1756484))))))) (fork 1168 (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork
    1188 (leaf 2675076) (fork 1204 (leaf 709734803597985) (leaf 2680196))) (fork 1188 (leaf 2675076) (fork
    1204 (leaf 709459925686945) (leaf 2808396)))) (fork 1172 (fork 1188 (fork 1204 (leaf 709185047799457)
    (leaf 1723716)) (fork 1204 (leaf 710559437335201) (leaf 1723716))) (fork 1188 (leaf 1944908) (fork 1204
    (leaf 709459925703329) (leaf 1723716))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    2272524)) (fork 1204 (leaf 708910169876897) (leaf 2025804))) (fork 1188 (fork 1204 (leaf 708910169871777)
    (leaf 3056220)) (fork 1204 (leaf 708910169872801) (leaf 2272716)))) (fork 1172 (fork 1188 (leaf 2724040)
    (fork 1204 (leaf 708910169893281) (leaf 2468172))) (fork 1188 (leaf 1944908) (fork 1204 (leaf
    708910169889185) (leaf 2756036)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 2675076) (fork 1204
    (leaf 706264470006441) (leaf 1942860))) (fork 1188 (leaf 2675076) (fork 1204 (leaf 705422655376041) (leaf
    1942860)))) (fork 1172 (fork 1188 (fork 1204 (leaf 706230110298793) (leaf 705680354419369)) (fork 1204
    (leaf 710559437335201) (leaf 706281649777321))) (fork 1188 (leaf 1944908) (fork 1204 (leaf
    706247290161833) (leaf 429084456437793))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 2272524)) (fork 1204 (leaf 705388296693929) (leaf 2025804))) (fork 1188 (fork 1204 (leaf
    708910169871777) (leaf 3056220)) (fork 1204 (leaf 705388295637161) (leaf 2272716)))) (fork 1172 (fork 1188
    (leaf 2724040) (fork 1204 (leaf 706212930431145) (leaf 1943884))) (fork 1188 (leaf 1944908) (fork 1204
    (leaf 706212930422953) (leaf 2756036))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork
    1204 (leaf 1699152) (leaf 357341314905633)) (fork 1204 (leaf 2496780) (leaf 228973360839506))) (fork 1188
    (fork 1204 (leaf 2808076) (leaf 3056220)) (leaf 2248132))) (leaf 2919876)) (fork 1156 (fork 1172 (fork
    1188 (fork 1204 (leaf 1699152) (leaf 1976652)) (leaf 2500876)) (fork 1188 (fork 1204 (leaf 2007372) (leaf
    3056220)) (fork 1204 (leaf 2501068) (leaf 635534958692489)))) (leaf 2919876))) (fork 1200 (fork 1156 (fork
    1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 704254424130121)) (leaf 2199752)) (leaf 2248904)) (fork
    1172 (fork 1188 (fork 1204 (leaf 704804181157513) (leaf 704804179977865)) (fork 1204 (leaf
    706178570693257) (leaf 706178570562185))) (leaf 1740100))) (fork 1156 (fork 1172 (fork 1188 (fork 1204
    (leaf 1699152) (leaf 1976652)) (leaf 2199752)) (fork 1188 (fork 1204 (leaf 2007372) (leaf 3056220)) (leaf
    2199752))) (fork 1172 (fork 1188 (leaf 2724040) (fork 1204 (leaf 704529303251337) (leaf 1976652))) (leaf
    2989256)))))))) (fork 1136 (fork 1152 (fork 1168 (fork 1184 (fork 1200 (leaf 584768) (fork 1156 (fork 1172
    (fork 1188 (leaf 2755972) (leaf 3053132)) (fork 1188 (leaf 2755972) (fork 1204 (leaf 2739780) (leaf
    287797212982945)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2004236) (leaf 71777537529913)) (fork 1204
    (leaf 2739780) (leaf 71777537529913))) (fork 1188 (fork 1204 (leaf 1630532) (leaf 423621258828329)) (fork
    1204 (leaf 2739780) (leaf 423621259090473)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 1987852)
    (fork 1204 (leaf 705371116825129) (leaf 2712972))) (fork 1188 (fork 1204 (leaf 287247444074017) (leaf
    3056220)) (fork 1204 (leaf 423621262236201) (leaf 287797212982945)))) (fork 1172 (fork 1188 (leaf 1633604)
    (fork 1204 (leaf 706195750562345) (leaf 287797212196513))) (fork 1188 (fork 1204 (leaf 287247444074017)
    (leaf 2678340)) (fork 1204 (leaf 423621262236201) (leaf 423621259090473))))) (fork 1156 (fork 1172 (leaf
    2805124) (fork 1188 (leaf 2755972) (fork 1204 (leaf 2395524) (leaf 287797212982945)))) (fork 1172 (fork
    1188 (leaf 1633604) (fork 1204 (leaf 2395524) (leaf 287797212196513))) (fork 1188 (fork 1204 (leaf
    2493828) (leaf 423621258566185)) (fork 1204 (leaf 2395524) (leaf 423621259090473))))))) (fork 1184 (fork
    1200 (fork 1156 (fork 1172 (leaf 1632580) (fork 1188 (leaf 2264452) (fork 1204 (leaf 221826515045249)
    (leaf 287797212982945)))) (fork 1172 (leaf 2940420) (fork 1188 (fork 1204 (leaf 2974284) (leaf
    423621258828329)) (fork 1204 (leaf 221826515045249) (leaf 423621259090473))))) (leaf 3056204)) (fork 1200
    (fork 1156 (fork 1172 (leaf 1632580) (fork 1188 (leaf 2761996) (fork 1204 (leaf 422779447593545) (leaf
    287797212982945)))) (fork 1172 (fork 1188 (leaf 1633604) (fork 1204 (leaf 704254424296009) (leaf
    287797211147937))) (fork 1188 (leaf 2251976) (fork 1204 (leaf 423621258041897) (leaf 423621259090473)))))
    (fork 1156 (fork 1172 (fork 1188 (leaf 1987852) (leaf 3056012)) (fork 1188 (fork 1204 (leaf 2268360) (leaf
    3056220)) (fork 1204 (leaf 2268360) (leaf 287797212982945)))) (fork 1172 (fork 1188 (leaf 1633604) (fork
    1204 (leaf 2395524) (leaf 3056076))) (fork 1188 (leaf 2267336) (fork 1204 (leaf 2268360) (leaf
    423621259090473)))))))) (fork 1168 (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 287247444074017)) (fork 1204 (leaf 1631556) (leaf 287247444074017))) (leaf 3001860)) (fork
    1172 (fork 1188 (fork 1204 (leaf 709185047799457) (leaf 287797216390817)) (fork 1204 (leaf
    710559437335201) (leaf 287797216390817))) (fork 1188 (fork 1204 (leaf 2190732) (leaf 423621258828329))
    (fork 1204 (leaf 709459925703329) (leaf 423621259090473))))) (fork 1156 (leaf 2657668) (fork 1172 (fork
    1188 (fork 1204 (leaf 2004236) (leaf 286697704762785)) (fork 1204 (leaf 708910169893281) (leaf
    287797212196513))) (fork 1188 (fork 1204 (leaf 2190732) (leaf 423621258828329)) (fork 1204 (leaf
    423621256993321) (leaf 423621259090473)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 1987852)
    (fork 1204 (leaf 706264470006441) (leaf 2712972))) (fork 1188 (fork 1204 (leaf 2190732) (leaf 3056220))
    (fork 1204 (leaf 423621262236201) (leaf 287797212720801)))) (fork 1172 (fork 1188 (fork 1204 (leaf
    706230110298793) (leaf 287797216390817)) (fork 1204 (leaf 710559437335201) (leaf 706281649777321))) (fork
    1188 (fork 1204 (leaf 2190732) (leaf 423621258566185)) (fork 1204 (leaf 706247290161833) (leaf
    423621259090473))))) (fork 1156 (leaf 2657668) (fork 1172 (fork 1188 (fork 1204 (leaf 2004236) (leaf
    286697704762785)) (fork 1204 (leaf 706212930431145) (leaf 287797212196513))) (fork 1188 (fork 1204 (leaf
    2190732) (leaf 423621258566185)) (fork 1204 (leaf 423621256993321) (leaf 423621259090473))))))) (fork 1184
    (fork 1200 (fork 1156 (fork 1172 (leaf 3050884) (fork 1188 (leaf 2807372) (fork 1204 (leaf 1631556) (leaf
    287797212720801)))) (fork 1172 (leaf 2919812) (fork 1188 (fork 1204 (leaf 2807052) (leaf 423621258828329))
    (fork 1204 (leaf 423621258041897) (leaf 423621259090473))))) (fork 1156 (fork 1172 (leaf 2919812) (fork
    1188 (fork 1204 (leaf 2452876) (leaf 3056220)) (leaf 2758856))) (fork 1172 (leaf 2919812) (fork 1188 (fork
    1204 (leaf 2501004) (leaf 423621258828329)) (fork 1204 (leaf 2501068) (leaf 423621259090473)))))) (fork
    1200 (fork 1156 (fork 1172 (leaf 1632580) (fork 1188 (leaf 2761996) (fork 1204 (leaf 422779447593545)
    (leaf 287797212720801)))) (fork 1172 (fork 1188 (leaf 2133380) (fork 1204 (leaf 706178570693257) (leaf
    287797211147937))) (fork 1188 (leaf 2251976) (fork 1204 (leaf 706178570685065) (leaf 423621259090473)))))
    (fork 1156 (fork 1172 (fork 1188 (leaf 1987852) (fork 1204 (leaf 1971468) (leaf 1976588))) (fork 1188
    (fork 1204 (leaf 2020620) (leaf 3056220)) (fork 1204 (leaf 141579348724169) (leaf 287797212720801))))
    (fork 1172 (fork 1188 (fork 1204 (leaf 2004236) (leaf 141579362617801)) (fork 1204 (leaf 704529303251337)
    (leaf 287797211147937))) (fork 1188 (fork 1204 (leaf 2007308) (leaf 423621258566185)) (fork 1204 (leaf
    423621256993321) (leaf 423621259090473))))))))) (fork 1152 (fork 1168 (fork 1184 (fork 1200 (leaf 584768)
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2266380)) (leaf 3053132)) (fork 1188
    (fork 1204 (leaf 639915825439265) (leaf 3056220)) (leaf 2935108))) (fork 1172 (leaf 2940292) (fork 1188
    (fork 1204 (leaf 246565515657042) (leaf 2267596)) (leaf 2935108))))) (fork 1200 (fork 1156 (fork 1172
    (fork 1188 (leaf 1987852) (fork 1204 (leaf 705371116825129) (leaf 2249996))) (leaf 2672964)) (fork 1172
    (fork 1188 (fork 1204 (leaf 706195750560297) (leaf 2678340)) (fork 1204 (leaf 706195750562345) (leaf
    705645994682921))) (leaf 2672964))) (fork 1156 (fork 1172 (fork 1188 (leaf 1987852) (leaf 1486024)) (fork
    1188 (fork 1204 (leaf 220177228464018) (leaf 3056220)) (fork 1204 (leaf 705371115767849) (leaf 2469064))))
    (fork 1172 (fork 1188 (fork 1204 (leaf 3053836) (leaf 3054028)) (leaf 1486024)) (fork 1188 (fork 1204
    (leaf 220177228464018) (leaf 2991628)) (fork 1204 (leaf 705371115767849) (leaf 2469064))))))) (fork 1184
    (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 639915825439265)) (fork 1204
    (leaf 2496780) (leaf 255361636204370))) (fork 1188 (fork 1204 (leaf 2757900) (leaf 3056220)) (fork 1204
    (leaf 2990668) (leaf 2759116)))) (leaf 2410820)) (leaf 3056204)) (fork 1200 (fork 1156 (fork 1172 (fork
    1188 (leaf 1987852) (fork 1204 (leaf 1971468) (leaf 704254424132169))) (fork 1188 (leaf 2761996) (leaf
    2202824))) (fork 1172 (fork 1188 (fork 1204 (leaf 2974156) (leaf 704254424163913)) (fork 1204 (leaf
    704254424296009) (leaf 704254424230473))) (fork 1188 (leaf 2251976) (leaf 2202824)))) (fork 1156 (fork
    1172 (fork 1188 (leaf 1987852) (fork 1204 (leaf 1971468) (leaf 1976588))) (fork 1188 (fork 1204 (leaf
    2268360) (leaf 3056220)) (leaf 2202824))) (fork 1172 (fork 1188 (fork 1204 (leaf 3055884) (leaf 3056076))
    (fork 1204 (leaf 1481928) (leaf 3056076))) (fork 1188 (fork 1204 (leaf 3055884) (leaf 141579359996361))
    (leaf 2202824))))))) (fork 1168 (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 2675076)
    (fork 1204 (leaf 710559437302433) (leaf 2680196))) (leaf 3001860)) (fork 1172 (fork 1188 (fork 1204 (leaf
    709185047799457) (leaf 2148676)) (fork 1204 (leaf 710559437335201) (leaf 2148676))) (fork 1188 (leaf
    2153860) (fork 1204 (leaf 709459925703329) (leaf 2148676))))) (fork 1156 (fork 1172 (fork 1188 (leaf
    1498312) (fork 1204 (leaf 2451916) (leaf 2809032))) (fork 1188 (leaf 1498312) (fork 1204 (leaf
    708910169856417) (leaf 2272716)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2004236) (leaf 2727112)) (fork
    1204 (leaf 708910169893281) (leaf 2727112))) (fork 1188 (fork 1204 (leaf 708910169888161) (leaf 2267596))
    (fork 1204 (leaf 708910169889185) (leaf 2727112)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf
    1987852) (fork 1204 (leaf 706264470006441) (leaf 2249996))) (fork 1188 (leaf 2675076) (fork 1204 (leaf
    705422655376041) (leaf 2678148)))) (fork 1172 (fork 1188 (fork 1204 (leaf 706230110298793) (leaf
    705680354419369)) (fork 1204 (leaf 710559437335201) (leaf 706281649777321))) (fork 1188 (leaf 2153860)
    (fork 1204 (leaf 706247290161833) (leaf 424720769665065))))) (fork 1156 (fork 1172 (fork 1188 (leaf
    1987852) (fork 1204 (leaf 705388296693929) (leaf 2249996))) (fork 1188 (leaf 1498312) (fork 1204 (leaf
    705113418782889) (leaf 2272716)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2004236) (leaf 2727112)) (fork
    1204 (leaf 706212930431145) (leaf 2464968))) (fork 1188 (fork 1204 (leaf 708910169888161) (leaf 2267596))
    (fork 1204 (leaf 705113418799273) (leaf 2464968))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork
    1188 (fork 1204 (leaf 1699152) (leaf 220177267785618)) (fork 1204 (leaf 2496780) (leaf 220177267785618)))
    (fork 1188 (leaf 2807372) (fork 1204 (leaf 2496972) (leaf 2808396)))) (fork 1172 (fork 1188 (fork 1204
    (leaf 1451208) (leaf 713583093130881)) (fork 1204 (leaf 1451208) (leaf 713583093130881))) (leaf 2989256)))
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2759880)) (leaf 2500876)) (fork 1188
    (fork 1204 (leaf 2020620) (leaf 3056220)) (fork 1204 (leaf 2501068) (leaf 141579359996361)))) (fork 1172
    (fork 1188 (fork 1204 (leaf 2004236) (leaf 2759880)) (fork 1204 (leaf 1449160) (leaf 2759880))) (leaf
    2989256)))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 1987852) (fork 1204 (leaf 1971468) (leaf
    704254424132169))) (fork 1188 (leaf 2761996) (leaf 2202824))) (fork 1172 (fork 1188 (fork 1204 (leaf
    704804181157513) (leaf 704804181091977)) (fork 1204 (leaf 706178570693257) (leaf 705628814813833))) (leaf
    2989256))) (fork 1156 (fork 1172 (fork 1188 (leaf 1987852) (fork 1204 (leaf 1971468) (leaf 1976588)))
    (fork 1188 (fork 1204 (leaf 2020620) (leaf 3056220)) (leaf 2202824))) (fork 1172 (fork 1188 (fork 1204
    (leaf 2004236) (leaf 2727112)) (fork 1204 (leaf 704529303251337) (leaf 2464968))) (leaf 2989256)))))))))
    (fork 1120 (fork 1136 (fork 1152 (fork 1168 (fork 1184 (fork 1200 (leaf 584768) (fork 1156 (fork 1172
    (fork 1188 (fork 1204 (leaf 1699152) (leaf 357341337187873)) (fork 1204 (leaf 3051916) (leaf
    357341337187873))) (fork 1188 (fork 1204 (leaf 357341337187873) (leaf 3056220)) (fork 1204 (leaf 3052108)
    (leaf 2265420)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2723396) (leaf 709185046619169)) (fork 1204 (leaf
    2723396) (leaf 709185046619169))) (leaf 2723140)))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf
    2676996) (fork 1204 (leaf 705371116825129) (leaf 2677316))) (fork 1188 (leaf 2676996) (fork 1204 (leaf
    705096238914089) (leaf 2958860)))) (fork 1172 (fork 1188 (fork 1204 (leaf 704821361026601) (leaf 2460996))
    (fork 1204 (leaf 706195750562345) (leaf 2460996))) (fork 1188 (leaf 1986892) (fork 1204 (leaf
    705096238930473) (leaf 2460996))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    357341314905633)) (fork 1204 (leaf 3051916) (leaf 237769414647634))) (fork 1188 (fork 1204 (leaf 2249100)
    (leaf 3056220)) (leaf 2493892))) (leaf 2395460)))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188
    (fork 1204 (leaf 1699152) (leaf 357341337187873)) (leaf 2939396)) (fork 1188 (fork 1204 (leaf
    357341337187873) (leaf 3056220)) (fork 1204 (leaf 718530895563265) (leaf 2264516)))) (fork 1172 (fork 1188
    (fork 1204 (leaf 2494860) (leaf 2957900)) (leaf 2939396)) (fork 1188 (fork 1204 (leaf 357341337187873)
    (leaf 2756940)) (fork 1204 (leaf 718530895563265) (leaf 2264516))))) (leaf 3056204)) (fork 1200 (fork 1156
    (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2762124)) (fork 1204 (leaf 704254424279625) (leaf
    1975628))) (fork 1188 (fork 1204 (leaf 704254424253001) (leaf 3056220)) (fork 1204 (leaf 704254424271433)
    (leaf 2762060)))) (fork 1172 (fork 1188 (leaf 2169032) (fork 1204 (leaf 704254424296009) (leaf 2957772)))
    (fork 1188 (leaf 1986892) (fork 1204 (leaf 704254424287817) (leaf 2264516))))) (fork 1156 (fork 1172 (fork
    1188 (fork 1204 (leaf 1699152) (leaf 1976652)) (leaf 3056012)) (fork 1188 (fork 1204 (leaf 2007372) (leaf
    3056220)) (fork 1204 (leaf 3055948) (leaf 635534958692489)))) (leaf 2395460))))) (fork 1168 (fork 1184
    (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 2676996) (fork 1204 (leaf 709734803597985) (leaf
    2019660))) (fork 1188 (leaf 2985476) (leaf 2985284))) (fork 1172 (fork 1188 (fork 1204 (leaf
    709185047799457) (leaf 709185047733921)) (fork 1204 (leaf 710559437335201) (leaf 710009681455777))) (fork
    1188 (leaf 2985476) (leaf 2985284)))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    708910169810337)) (leaf 2693320)) (leaf 2808008)) (fork 1172 (fork 1188 (fork 1204 (leaf 708910169892257)
    (leaf 708910169826721)) (fork 1204 (leaf 708910169893281) (leaf 708910169827745))) (leaf 2723140)))) (fork
    1200 (fork 1156 (fork 1172 (fork 1188 (leaf 2676996) (fork 1204 (leaf 706264470006441) (leaf 2019660)))
    (fork 1188 (leaf 2676996) (fork 1204 (leaf 705422655376041) (leaf 2019660)))) (fork 1172 (fork 1188 (fork
    1204 (leaf 706230110298793) (leaf 705680354419369)) (fork 1204 (leaf 710559437335201) (leaf
    706281649777321))) (fork 1188 (leaf 1986892) (fork 1204 (leaf 706247290161833) (leaf 437880549460481)))))
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 708910169810337)) (leaf 2693320)) (leaf
    2808008)) (fork 1172 (fork 1188 (fork 1204 (leaf 704838540895401) (leaf 704838539715753)) (fork 1204 (leaf
    706212930431145) (leaf 706212930300073))) (leaf 2723140))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172
    (fork 1188 (fork 1204 (leaf 1699152) (leaf 2806156)) (leaf 2919748)) (fork 1188 (fork 1204 (leaf
    357341314905633) (leaf 3056220)) (leaf 2248132))) (fork 1172 (fork 1188 (fork 1204 (leaf 2494860) (leaf
    2494796)) (leaf 2919748)) (fork 1188 (fork 1204 (leaf 237769453969234) (leaf 2806348)) (leaf 2248132))))
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 1976652)) (leaf 2758856)) (fork 1188
    (fork 1204 (leaf 2007372) (leaf 3056220)) (leaf 2985284))) (fork 1172 (fork 1188 (fork 1204 (leaf 2501004)
    (leaf 2500940)) (leaf 2919748)) (fork 1188 (fork 1204 (leaf 2501004) (leaf 635534958692489)) (leaf
    2985284))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2762124)) (fork
    1204 (leaf 705353936956041) (leaf 1975628))) (fork 1188 (fork 1204 (leaf 704254424253001) (leaf 3056220))
    (fork 1204 (leaf 705353935899273) (leaf 2762060)))) (fork 1172 (fork 1188 (leaf 2169032) (fork 1204 (leaf
    706178570693257) (leaf 1970508))) (fork 1188 (leaf 1986892) (fork 1204 (leaf 706178570685065) (leaf
    2264516))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 1976652)) (leaf 2693320))
    (fork 1188 (fork 1204 (leaf 2007372) (leaf 3056220)) (leaf 2692296))) (fork 1172 (fork 1188 (leaf 2169032)
    (fork 1204 (leaf 704529303251337) (leaf 1976652))) (leaf 2430152))))))) (leaf 1937740)) (fork 1136 (fork
    1152 (fork 1168 (fork 1184 (fork 1200 (leaf 584768) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 352410700970313)) (leaf 3053132)) (fork 1188 (fork 1204 (leaf 2183564) (leaf 3056220))
    (leaf 1220808))) (fork 1172 (fork 1188 (fork 1204 (leaf 2969996) (leaf 71777537497145)) (fork 1204 (leaf
    2723396) (leaf 71777537497145))) (fork 1188 (fork 1204 (leaf 2970188) (leaf 422779445234249)) (fork 1204
    (leaf 3052108) (leaf 422779445496393)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 2707852)
    (fork 1204 (leaf 502201978683777) (leaf 2712972))) (fork 1188 (leaf 2676996) (fork 1204 (leaf
    422779447593545) (leaf 2958860)))) (fork 1172 (fork 1188 (leaf 1140936) (fork 1204 (leaf 706195750562345)
    (leaf 706195750431273))) (fork 1188 (leaf 2672900) (fork 1204 (leaf 705096238930473) (leaf
    422779445496393))))) (fork 1156 (fork 1172 (fork 1188 (leaf 2452680) (fork 1204 (leaf 3051916) (leaf
    286697700306337))) (fork 1188 (leaf 2452680) (fork 1204 (leaf 1223880) (leaf 2958860)))) (fork 1172 (fork
    1188 (fork 1204 (leaf 2969996) (leaf 71777552226361)) (fork 1204 (leaf 1223880) (leaf 286697700568481)))
    (fork 1188 (fork 1204 (leaf 1141960) (leaf 2958796)) (fork 1204 (leaf 1223880) (leaf
    422779445496393))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (leaf 1139912) (fork 1188 (fork 1204
    (leaf 502201980256641) (leaf 3056220)) (fork 1204 (leaf 221826515043201) (leaf 286697701354913)))) (fork
    1172 (leaf 2940420) (fork 1188 (leaf 1190088) (fork 1204 (leaf 221826515043201) (leaf 422779445496393)))))
    (leaf 3056204)) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 2707852) (fork 1204 (leaf
    502201978683777) (leaf 2712972))) (fork 1188 (fork 1204 (leaf 502201980256641) (leaf 3056220)) (fork 1204
    (leaf 422779447593545) (leaf 286697701354913)))) (fork 1172 (fork 1188 (leaf 1140936) (fork 1204 (leaf
    704254424296009) (leaf 2957772))) (fork 1188 (fork 1204 (leaf 141579348263369) (leaf 2762188)) (fork 1204
    (leaf 422779447593545) (leaf 422779445496393))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 2975116)) (leaf 3056012)) (fork 1188 (fork 1204 (leaf 141579368186313) (leaf 3056220))
    (fork 1204 (leaf 71519861798137) (leaf 72619373426937)))) (fork 1172 (fork 1188 (leaf 2267336) (fork 1204
    (leaf 141579348756937) (leaf 3056076))) (fork 1188 (leaf 2267336) (fork 1204 (leaf 71519861798137) (leaf
    422779445496393)))))))) (fork 1168 (fork 1184 (fork 1200 (fork 1156 (leaf 2148612) (fork 1172 (fork 1188
    (fork 1204 (leaf 709185047799457) (leaf 286697704762785)) (fork 1204 (leaf 710559437335201) (leaf
    710009681455777))) (fork 1188 (leaf 2985476) (fork 1204 (leaf 710559437327009) (leaf 422779445496393)))))
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 352410700970313)) (fork 1204 (leaf
    2445708) (leaf 141579362073033))) (leaf 2808008)) (fork 1172 (fork 1188 (fork 1204 (leaf 708910169892257)
    (leaf 286697704762785)) (fork 1204 (leaf 708910169893281) (leaf 286697704762785))) (fork 1188 (fork 1204
    (leaf 2190732) (leaf 422779445234249)) (fork 1204 (leaf 2435532) (leaf 422779445496393)))))) (fork 1200
    (fork 1156 (fork 1172 (fork 1188 (leaf 2707852) (fork 1204 (leaf 502201978683777) (leaf 2712972))) (fork
    1188 (leaf 2676996) (fork 1204 (leaf 422779447593545) (leaf 422779447528009)))) (fork 1172 (fork 1188
    (fork 1204 (leaf 706230110298793) (leaf 286697704762785)) (fork 1204 (leaf 710559437335201) (leaf
    706281649777321))) (fork 1188 (fork 1204 (leaf 2190732) (leaf 286697704754593)) (fork 1204 (leaf
    706247290161833) (leaf 422779445496393))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 352410700970313)) (fork 1204 (leaf 141579365827017) (leaf 71519860225273))) (leaf 2808008)) (fork
    1172 (fork 1188 (fork 1204 (leaf 704838540895401) (leaf 286697704762785)) (fork 1204 (leaf
    706212930431145) (leaf 72894249761017))) (fork 1188 (fork 1204 (leaf 2190732) (leaf 422779445234249))
    (fork 1204 (leaf 422779444447817) (leaf 422779445496393))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172
    (leaf 1139912) (fork 1188 (leaf 2807372) (fork 1204 (leaf 221826529726337) (leaf 2436556)))) (fork 1172
    (leaf 1189064) (fork 1188 (fork 1204 (leaf 422779442874953) (leaf 2806348)) (fork 1204 (leaf
    422779444447817) (leaf 422779445496393))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 142403980118729)) (leaf 2758856)) (fork 1188 (fork 1204 (leaf 2452876) (leaf 3056220)) (leaf
    2758856))) (fork 1172 (fork 1188 (fork 1204 (leaf 2501004) (leaf 142403980118729)) (fork 1204 (leaf
    141579362628041) (leaf 142403980118729))) (fork 1188 (fork 1204 (leaf 2501004) (leaf 142953735965385))
    (fork 1204 (leaf 2501068) (leaf 422779445496393)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf
    2707852) (fork 1204 (leaf 502201978683777) (leaf 2712972))) (fork 1188 (fork 1204 (leaf 502201980256641)
    (leaf 3056220)) (fork 1204 (leaf 422779447593545) (leaf 286697701092769)))) (fork 1172 (fork 1188 (fork
    1204 (leaf 706178570691209) (leaf 2250952)) (fork 1204 (leaf 706178570693257) (leaf 142403979332297)))
    (fork 1188 (fork 1204 (leaf 704529302192521) (leaf 2762188)) (fork 1204 (leaf 143228617280201) (leaf
    422779445496393))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 142403980380873))
    (fork 1204 (leaf 142403980380873) (leaf 142403980380873))) (fork 1188 (fork 1204 (leaf 142403980380873)
    (leaf 3056220)) (fork 1204 (leaf 142403980380873) (leaf 142403980380873)))) (fork 1172 (fork 1188 (fork
    1204 (leaf 142403980380873) (leaf 142403980380873)) (fork 1204 (leaf 142403980380873) (leaf
    142403980380873))) (fork 1188 (fork 1204 (leaf 142403980380873) (leaf 142403980380873)) (fork 1204 (leaf
    142403980380873) (leaf 422779445496393))))))))) (fork 1152 (fork 1168 (fork 1184 (fork 1200 (leaf 584768)
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2955852)) (leaf 3053132)) (fork 1188
    (fork 1204 (leaf 2986572) (leaf 3056220)) (leaf 1220808))) (fork 1172 (fork 1188 (fork 1204 (leaf
    352960421524617) (leaf 3054156)) (leaf 1486024)) (fork 1188 (leaf 2169292) (leaf 2935108))))) (fork 1200
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2975244)) (fork 1204 (leaf
    493423065530761) (leaf 2955788))) (leaf 2672964)) (fork 1172 (fork 1188 (leaf 1157320) (fork 1204 (leaf
    706195750562345) (leaf 2955724))) (leaf 2672964))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 2975244)) (leaf 1486024)) (fork 1188 (fork 1204 (leaf 1158344) (leaf 3056220)) (fork 1204
    (leaf 1223880) (leaf 2958860)))) (fork 1172 (fork 1188 (fork 1204 (leaf 141579332056521) (leaf 3054028))
    (leaf 1486024)) (fork 1188 (leaf 2169292) (fork 1204 (leaf 1223880) (leaf 2469064))))))) (fork 1184 (fork
    1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2955852)) (fork 1204 (leaf
    352960421524617) (leaf 2693708))) (fork 1188 (fork 1204 (leaf 2986572) (leaf 3056220)) (fork 1204 (leaf
    2990668) (leaf 2759116)))) (leaf 2410820)) (leaf 3056204)) (fork 1200 (fork 1156 (fork 1172 (fork 1188
    (fork 1204 (leaf 1699152) (leaf 2713036)) (fork 1204 (leaf 493423065530761) (leaf 2693580))) (fork 1188
    (fork 1204 (leaf 493423067103625) (leaf 3056220)) (fork 1204 (leaf 141579348789705) (leaf 2759116))))
    (fork 1172 (fork 1188 (leaf 1157320) (fork 1204 (leaf 704254424296009) (leaf 2957772))) (fork 1188 (leaf
    1157320) (fork 1204 (leaf 141579348789705) (leaf 141579348724169))))) (fork 1156 (fork 1172 (fork 1188
    (fork 1204 (leaf 1699152) (leaf 71519861994745)) (fork 1204 (leaf 71519861994745) (leaf 71519861994745)))
    (fork 1188 (fork 1204 (leaf 71519861994745) (leaf 3056220)) (fork 1204 (leaf 71519861994745) (leaf
    71519861994745)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2974156) (leaf 3056076)) (fork 1204 (leaf
    71519861994745) (leaf 3056076))) (fork 1188 (fork 1204 (leaf 71519861994745) (leaf 2958796)) (fork 1204
    (leaf 71519861994745) (leaf 71519861994745)))))))) (fork 1168 (fork 1184 (fork 1200 (fork 1156 (fork 1172
    (fork 1188 (fork 1204 (leaf 1699152) (leaf 1156296)) (leaf 1155272)) (leaf 3001860)) (fork 1172 (fork 1188
    (fork 1204 (leaf 709185047799457) (leaf 1156296)) (fork 1204 (leaf 710559437335201) (leaf 1156296))) (fork
    1188 (leaf 2169292) (fork 1204 (leaf 2431436) (leaf 2148676))))) (fork 1156 (fork 1172 (fork 1188 (fork
    1204 (leaf 1699152) (leaf 352685578877321)) (leaf 1155272)) (fork 1188 (fork 1204 (leaf 2190796) (leaf
    3056220)) (leaf 1155272))) (fork 1172 (fork 1188 (fork 1204 (leaf 71519855179001) (leaf 141579362630089))
    (fork 1204 (leaf 708910169893281) (leaf 141579362630089))) (fork 1188 (leaf 2169292) (fork 1204 (leaf
    2435532) (leaf 141579362617801)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 2713036)) (fork 1204 (leaf 493423065530761) (leaf 2693580))) (fork 1188 (fork 1204 (leaf 2190796)
    (leaf 3056220)) (fork 1204 (leaf 705422655376041) (leaf 2693580)))) (fork 1172 (fork 1188 (fork 1204 (leaf
    706230110298793) (leaf 705680354419369)) (fork 1204 (leaf 710559437335201) (leaf 706281649777321))) (fork
    1188 (leaf 2169292) (fork 1204 (leaf 706247290161833) (leaf 424703589795849))))) (fork 1156 (fork 1172
    (fork 1188 (fork 1204 (leaf 1699152) (leaf 352685578877321)) (fork 1204 (leaf 71519860421881) (leaf
    71519860421881))) (fork 1188 (fork 1204 (leaf 2190796) (leaf 3056220)) (fork 1204 (leaf 71519860421881)
    (leaf 2272716)))) (fork 1172 (fork 1188 (fork 1204 (leaf 71519860421881) (leaf 71519860421881)) (fork 1204
    (leaf 706212930431145) (leaf 71519860421881))) (fork 1188 (leaf 2169292) (fork 1204 (leaf 71519860421881)
    (leaf 71519860421881))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 1156296)) (fork 1204 (leaf 141579312395721) (leaf 2693708))) (fork 1188 (leaf 2807372)
    (fork 1204 (leaf 2496972) (leaf 2808396)))) (fork 1172 (leaf 1189064) (fork 1188 (fork 1204 (leaf 2724428)
    (leaf 2806348)) (fork 1204 (leaf 2496972) (leaf 2991304))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204
    (leaf 1699152) (leaf 142403980126921)) (fork 1204 (leaf 2451916) (leaf 142403980126921))) (fork 1188 (fork
    1204 (leaf 493423067103625) (leaf 3056220)) (fork 1204 (leaf 2501068) (leaf 2436556)))) (fork 1172 (fork
    1188 (fork 1204 (leaf 142403980126921) (leaf 142403980126921)) (fork 1204 (leaf 142403980126921) (leaf
    142403980126921))) (fork 1188 (fork 1204 (leaf 142403980126921) (leaf 141579346430409)) (fork 1204 (leaf
    2501068) (leaf 141579346430409)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 2713036)) (fork 1204 (leaf 493423065530761) (leaf 2693580))) (fork 1188 (fork 1204 (leaf
    493423067103625) (leaf 3056220)) (fork 1204 (leaf 141579348789705) (leaf 2759116)))) (fork 1172 (fork 1188
    (fork 1204 (leaf 704804181157513) (leaf 142403979340489)) (fork 1204 (leaf 706178570693257) (leaf
    142403979340489))) (fork 1188 (fork 1204 (leaf 704529302192521) (leaf 2762188)) (fork 1204 (leaf
    706178570685065) (leaf 141579345643977))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 71519862519033)) (fork 1204 (leaf 71519862519033) (leaf 71519862519033))) (fork 1188 (fork 1204
    (leaf 71519862519033) (leaf 3056220)) (fork 1204 (leaf 71519862519033) (leaf 71519862519033)))) (fork 1172
    (fork 1188 (fork 1204 (leaf 71519862519033) (leaf 71519862519033)) (fork 1204 (leaf 71519862519033) (leaf
    71519862519033))) (fork 1188 (fork 1204 (leaf 71519862519033) (leaf 71519862519033)) (fork 1204 (leaf
    71519862519033) (leaf 71519862519033)))))))))))) (fork 1104 (fork 1120 (fork 1136 (fork 1152 (fork 1168
    (fork 1184 (fork 1200 (leaf 584768) (fork 1156 (fork 1172 (leaf 2706820) (fork 1188 (leaf 2755972) (fork
    1204 (leaf 72327293405241) (leaf 283433526210089)))) (fork 1172 (leaf 2941380) (fork 1188 (fork 1204 (leaf
    3055180) (leaf 427984945601185)) (fork 1204 (leaf 72327293405241) (leaf 427984945863329)))))) (fork 1200
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 287247444074017)) (fork 1204 (leaf
    2444676) (leaf 287247444074017))) (leaf 2158020)) (fork 1172 (fork 1188 (fork 1204 (leaf 704821361026601)
    (leaf 283433529617961)) (fork 1204 (leaf 706195750562345) (leaf 283433529617961))) (fork 1188 (fork 1204
    (leaf 2252172) (leaf 427984945601185)) (fork 1204 (leaf 427984944814753) (leaf 427984945863329))))) (fork
    1156 (fork 1172 (leaf 2805124) (fork 1188 (leaf 3008012) (fork 1204 (leaf 2444676) (leaf
    283433525947945)))) (fork 1172 (leaf 2395396) (fork 1188 (fork 1204 (leaf 2252172) (leaf 427984945601185))
    (fork 1204 (leaf 427984944814753) (leaf 427984945863329))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172
    (fork 1188 (leaf 2264452) (leaf 3007052)) (fork 1188 (leaf 2264452) (fork 1204 (leaf 2419140) (leaf
    283433526210089)))) (fork 1172 (fork 1188 (fork 1204 (leaf 1696076) (leaf 221276759169921)) (fork 1204
    (leaf 2419140) (leaf 221276759169921))) (fork 1188 (fork 1204 (leaf 2182532) (leaf 427984945601185)) (fork
    1204 (leaf 2419140) (leaf 427984945863329))))) (leaf 3056204)) (fork 1200 (fork 1156 (leaf 2133252) (fork
    1172 (fork 1188 (fork 1204 (leaf 1696076) (leaf 282041959099977)) (fork 1204 (leaf 704254424296009) (leaf
    283433525423657))) (fork 1188 (fork 1204 (leaf 2745612) (leaf 427984945601185)) (fork 1204 (leaf
    427984943766177) (leaf 427984945863329))))) (fork 1156 (fork 1172 (leaf 2395396) (fork 1188 (fork 1204
    (leaf 1697100) (leaf 3056220)) (leaf 2265288))) (fork 1172 (leaf 2395396) (fork 1188 (fork 1204 (leaf
    1745228) (leaf 427984945601185)) (fork 1204 (leaf 3055948) (leaf 427984945863329)))))))) (fork 1168 (fork
    1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 1699148) (fork 1204 (leaf 709734803597985) (leaf
    2809228))) (fork 1188 (fork 1204 (leaf 287247444074017) (leaf 3056220)) (fork 1204 (leaf 427984949009057)
    (leaf 283433526210089)))) (fork 1172 (fork 1188 (leaf 2968964) (fork 1204 (leaf 710559437335201) (leaf
    710009681455777))) (fork 1188 (fork 1204 (leaf 287247444074017) (leaf 2680260)) (fork 1204 (leaf
    427984949009057) (leaf 427984945863329))))) (fork 1156 (fork 1172 (leaf 2706820) (fork 1188 (leaf 2272652)
    (fork 1204 (leaf 427435193194913) (leaf 283433526210089)))) (fork 1172 (fork 1188 (leaf 2968964) (fork
    1204 (leaf 708910169893281) (leaf 283433524375081))) (fork 1188 (leaf 2806984) (fork 1204 (leaf
    427984944814753) (leaf 427984945863329)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 1699148)
    (fork 1204 (leaf 706264470006441) (leaf 2809228))) (fork 1188 (fork 1204 (leaf 2252172) (leaf 3056220))
    (fork 1204 (leaf 427984949009057) (leaf 283433525947945)))) (fork 1172 (fork 1188 (fork 1204 (leaf
    706230110298793) (leaf 283433529617961)) (fork 1204 (leaf 710559437335201) (leaf 706281649777321))) (fork
    1188 (fork 1204 (leaf 2252172) (leaf 427984945339041)) (fork 1204 (leaf 706247290161833) (leaf
    427984945863329))))) (fork 1156 (fork 1172 (leaf 2706820) (fork 1188 (leaf 2272652) (fork 1204 (leaf
    427435193194913) (leaf 283433525947945)))) (fork 1172 (fork 1188 (leaf 2657540) (fork 1204 (leaf
    706212930431145) (leaf 283433524375081))) (fork 1188 (leaf 2806984) (fork 1204 (leaf 427984944814753)
    (leaf 427984945863329))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (leaf 3050884) (fork 1188 (leaf
    2264452) (fork 1204 (leaf 2919684) (leaf 283433526210089)))) (fork 1172 (fork 1188 (leaf 2968964) (fork
    1204 (leaf 2919684) (leaf 283433525423657))) (fork 1188 (fork 1204 (leaf 2248068) (leaf 427984945339041))
    (fork 1204 (leaf 2919684) (leaf 427984945863329))))) (fork 1156 (fork 1172 (fork 1188 (leaf 1699148) (leaf
    2500876)) (fork 1188 (fork 1204 (leaf 2757832) (leaf 3056220)) (fork 1204 (leaf 2757832) (leaf
    283433526210089)))) (fork 1172 (fork 1188 (leaf 2968964) (fork 1204 (leaf 2919684) (leaf 2500940))) (fork
    1188 (leaf 2756808) (fork 1204 (leaf 2757832) (leaf 427984945863329)))))) (fork 1200 (fork 1156 (leaf
    2133252) (fork 1172 (fork 1188 (fork 1204 (leaf 1696076) (leaf 282041959099977)) (fork 1204 (leaf
    706178570693257) (leaf 706178570562185))) (fork 1188 (fork 1204 (leaf 2745612) (leaf 427984945339041))
    (fork 1204 (leaf 427984943766177) (leaf 427984945863329))))) (fork 1156 (fork 1172 (fork 1188 (leaf
    1699148) (fork 1204 (leaf 1698124) (leaf 1714508))) (fork 1188 (fork 1204 (leaf 1697100) (leaf 3056220))
    (fork 1204 (leaf 141579362541001) (leaf 283433525947945)))) (fork 1172 (fork 1188 (fork 1204 (leaf
    1696076) (leaf 141579348647369)) (fork 1204 (leaf 704529303251337) (leaf 283433524375081))) (fork 1188
    (fork 1204 (leaf 1745228) (leaf 427984945339041)) (fork 1204 (leaf 427984943766177) (leaf
    427984945863329))))))))) (fork 1152 (fork 1168 (fork 1184 (fork 1200 (leaf 584768) (fork 1156 (fork 1172
    (leaf 1699016) (fork 1188 (fork 1204 (leaf 493148189463881) (leaf 3056220)) (fork 1204 (leaf
    72327293403193) (leaf 282041956740681)))) (fork 1172 (leaf 2941380) (fork 1188 (leaf 1745096) (fork 1204
    (leaf 72327293403193) (leaf 427435190049185)))))) (fork 1200 (fork 1156 (leaf 2673028) (fork 1172 (fork
    1188 (fork 1204 (leaf 704821361026601) (leaf 282041959099977)) (fork 1204 (leaf 706195750562345) (leaf
    705645994682921))) (fork 1188 (leaf 2157956) (fork 1204 (leaf 706195750554153) (leaf 427435190049185)))))
    (fork 1156 (fork 1172 (leaf 1699016) (fork 1188 (leaf 3008012) (fork 1204 (leaf 72327308086329) (leaf
    2991436)))) (fork 1172 (leaf 1748168) (fork 1188 (fork 1204 (leaf 427435188738465) (leaf 2991628)) (fork
    1204 (leaf 427435189000609) (leaf 427435190049185))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork
    1188 (fork 1204 (leaf 1699152) (leaf 361464491686273)) (leaf 3007052)) (fork 1188 (fork 1204 (leaf
    2742540) (leaf 3056220)) (leaf 1714376))) (fork 1172 (fork 1188 (fork 1204 (leaf 2480396) (leaf
    221276759137153)) (fork 1204 (leaf 2419076) (leaf 221276759137153))) (fork 1188 (fork 1204 (leaf 2989644)
    (leaf 427435189787041)) (fork 1204 (leaf 2990668) (leaf 427435190049185))))) (leaf 3056204)) (fork 1200
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 361464491686273)) (fork 1204 (leaf
    3006796) (leaf 141579348094409))) (leaf 2248904)) (fork 1172 (fork 1188 (fork 1204 (leaf 704254424294985)
    (leaf 282041959099977)) (fork 1204 (leaf 704254424296009) (leaf 282041959099977))) (fork 1188 (fork 1204
    (leaf 2745612) (leaf 427435189787041)) (fork 1204 (leaf 2990412) (leaf 427435190049185))))) (fork 1156
    (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 72069617765625)) (leaf 2265288)) (fork 1188 (fork
    1204 (leaf 3007756) (leaf 3056220)) (leaf 2265288))) (fork 1172 (fork 1188 (fork 1204 (leaf 3055884) (leaf
    72069617765625)) (fork 1204 (leaf 141579348649417) (leaf 72069617765625))) (fork 1188 (fork 1204 (leaf
    3055884) (leaf 72619373595897)) (fork 1204 (leaf 3055948) (leaf 427435190049185)))))))) (fork 1168 (fork
    1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 2218252) (fork 1204 (leaf 493148188677449) (leaf
    2223372))) (fork 1188 (leaf 2675076) (fork 1204 (leaf 427435193194913) (leaf 2808396)))) (fork 1172 (fork
    1188 (leaf 1695944) (fork 1204 (leaf 710559437335201) (leaf 710559437204129))) (fork 1188 (leaf 2148740)
    (fork 1204 (leaf 709459925703329) (leaf 427435190049185))))) (fork 1156 (fork 1172 (fork 1188 (leaf
    2218252) (fork 1204 (leaf 493148188677449) (leaf 2223372))) (fork 1188 (fork 1204 (leaf 493148189463881)
    (leaf 3056220)) (fork 1204 (leaf 427435193194913) (leaf 282041956740681)))) (fork 1172 (fork 1188 (leaf
    1695944) (fork 1204 (leaf 708910169893281) (leaf 2468172))) (fork 1188 (fork 1204 (leaf 141579362211273)
    (leaf 2272588)) (fork 1204 (leaf 427435193194913) (leaf 427435190049185)))))) (fork 1200 (fork 1156 (fork
    1172 (fork 1188 (leaf 2218252) (fork 1204 (leaf 493148188677449) (leaf 2223372))) (fork 1188 (leaf
    2675076) (fork 1204 (leaf 427435193194913) (leaf 427435193063841)))) (fork 1172 (fork 1188 (fork 1204
    (leaf 706230110298793) (leaf 282041959099977)) (fork 1204 (leaf 710559437335201) (leaf 706281649777321)))
    (fork 1188 (fork 1204 (leaf 2745612) (leaf 282041959095881)) (fork 1204 (leaf 706247290161833) (leaf
    427435190049185))))) (fork 1156 (fork 1172 (fork 1188 (leaf 2218252) (fork 1204 (leaf 493148188677449)
    (leaf 2223372))) (fork 1188 (fork 1204 (leaf 493148189463881) (leaf 3056220)) (fork 1204 (leaf
    427435193194913) (leaf 282041956740681)))) (fork 1172 (fork 1188 (fork 1204 (leaf 706212930429097) (leaf
    2805960)) (fork 1204 (leaf 706212930431145) (leaf 72069616192761))) (fork 1188 (fork 1204 (leaf
    704529303246217) (leaf 2272588)) (fork 1204 (leaf 72894249929977) (leaf 427435190049185))))))) (fork 1184
    (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 3007688) (fork 1204 (leaf 2496780) (leaf
    282041954381385))) (fork 1188 (leaf 3007688) (fork 1204 (leaf 1713352) (leaf 2808396)))) (fork 1172 (fork
    1188 (fork 1204 (leaf 2480396) (leaf 221276773866369)) (fork 1204 (leaf 1713352) (leaf 282041955954249)))
    (fork 1188 (fork 1204 (leaf 1696968) (leaf 2469196)) (fork 1204 (leaf 1713352) (leaf 427435190049185)))))
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2485516)) (leaf 2500876)) (fork 1188
    (fork 1204 (leaf 141579346482633) (leaf 3056220)) (fork 1204 (leaf 141854224197321) (leaf
    142953735827145)))) (fork 1172 (fork 1188 (leaf 2756808) (fork 1204 (leaf 141579362704841) (leaf
    2500940))) (fork 1188 (leaf 2756808) (fork 1204 (leaf 141854224197321) (leaf 427435190049185)))))) (fork
    1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 361464491686273)) (fork 1204 (leaf
    141579345696201) (leaf 141854223410889))) (leaf 2248904)) (fork 1172 (fork 1188 (fork 1204 (leaf
    704804181157513) (leaf 282041959099977)) (fork 1204 (leaf 706178570693257) (leaf 143228617141961))) (fork
    1188 (fork 1204 (leaf 2745612) (leaf 427435189524897)) (fork 1204 (leaf 705079059061385) (leaf
    427435190049185))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 72069618289913))
    (fork 1204 (leaf 72069618289913) (leaf 72069618289913))) (fork 1188 (fork 1204 (leaf 72069618289913) (leaf
    3056220)) (fork 1204 (leaf 72069618289913) (leaf 72069618289913)))) (fork 1172 (fork 1188 (fork 1204 (leaf
    72069618289913) (leaf 72069618289913)) (fork 1204 (leaf 72069618289913) (leaf 72069618289913))) (fork 1188
    (fork 1204 (leaf 72069618289913) (leaf 72069618289913)) (fork 1204 (leaf 72069618289913) (leaf
    427435190049185)))))))))) (fork 1136 (fork 1152 (fork 1168 (fork 1184 (fork 1200 (leaf 584768) (fork 1156
    (fork 1172 (fork 1188 (leaf 2755972) (leaf 3053132)) (fork 1188 (leaf 2755972) (fork 1204 (leaf
    72327293405241) (leaf 283794303397545)))) (fork 1172 (fork 1188 (fork 1204 (leaf 3055180) (leaf
    71777537529913)) (fork 1204 (leaf 709459924654113) (leaf 71777537529913))) (fork 1188 (fork 1204 (leaf
    3055180) (leaf 424497432152745)) (fork 1204 (leaf 72327293405241) (leaf 427984945863329)))))) (fork 1200
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2975244)) (fork 1204 (leaf
    706195750529577) (leaf 2712972))) (fork 1188 (leaf 3008012) (fork 1204 (leaf 423621262236201) (leaf
    283794303397545)))) (fork 1172 (fork 1188 (fork 1204 (leaf 706195750560297) (leaf 283433529617961)) (fork
    1204 (leaf 706195750562345) (leaf 284069180518057))) (fork 1188 (fork 1204 (leaf 2252172) (leaf
    424497432152745)) (fork 1204 (leaf 424772309273257) (leaf 427984945863329))))) (fork 1156 (fork 1172 (leaf
    2805124) (fork 1188 (leaf 3008012) (fork 1204 (leaf 296593321201153) (leaf 283794303397545)))) (fork 1172
    (fork 1188 (fork 1204 (leaf 2493828) (leaf 436781053696513)) (fork 1204 (leaf 705096237881385) (leaf
    284069180518057))) (fork 1188 (fork 1204 (leaf 2252172) (leaf 424497432152745)) (fork 1204 (leaf
    424772309273257) (leaf 427984945863329))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf
    2264452) (leaf 3007052)) (fork 1188 (leaf 2264452) (fork 1204 (leaf 221826515045249) (leaf
    283794303397545)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2974284) (leaf 221276759169921)) (fork 1204
    (leaf 718256017676801) (leaf 221276759169921))) (fork 1188 (fork 1204 (leaf 2974284) (leaf
    424497432152745)) (fork 1204 (leaf 221826515045249) (leaf 427984945863329))))) (leaf 3056204)) (fork 1200
    (fork 1156 (fork 1172 (fork 1188 (leaf 2264452) (fork 1204 (leaf 422779430816329) (leaf 2712972))) (fork
    1188 (leaf 2761996) (fork 1204 (leaf 422779447593545) (leaf 283794303397545)))) (fork 1172 (fork 1188
    (fork 1204 (leaf 427435171436961) (leaf 282041959099977)) (fork 1204 (leaf 704254424296009) (leaf
    284069180518057))) (fork 1188 (fork 1204 (leaf 2745612) (leaf 424497432152745)) (fork 1204 (leaf
    424772309273257) (leaf 427984945863329))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 2975116)) (leaf 3056012)) (fork 1188 (fork 1204 (leaf 3007756) (leaf 3056220)) (fork 1204 (leaf
    71794739764473) (leaf 283794303397545)))) (fork 1172 (fork 1188 (fork 1204 (leaf 3055884) (leaf
    71794739764473)) (fork 1204 (leaf 71794739764473) (leaf 71794739764473))) (fork 1188 (fork 1204 (leaf
    3055884) (leaf 424497432152745)) (fork 1204 (leaf 71794739764473) (leaf 427984945863329)))))))) (fork 1168
    (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2809420)) (fork
    1204 (leaf 710559437302433) (leaf 2809228))) (fork 1188 (leaf 2807372) (fork 1204 (leaf 427984949009057)
    (leaf 283794303397545)))) (fork 1172 (fork 1188 (fork 1204 (leaf 710559437333153) (leaf 287797216390817))
    (fork 1204 (leaf 710559437335201) (leaf 284069180518057))) (fork 1188 (fork 1204 (leaf 2190732) (leaf
    424497432152745)) (fork 1204 (leaf 424772309273257) (leaf 427984945863329))))) (fork 1156 (fork 1172 (fork
    1188 (leaf 2755972) (fork 1204 (leaf 427435159640481) (leaf 2223372))) (fork 1188 (leaf 2272652) (fork
    1204 (leaf 427435193194913) (leaf 283794303397545)))) (fork 1172 (fork 1188 (fork 1204 (leaf
    422779411155529) (leaf 286697704762785)) (fork 1204 (leaf 708910169893281) (leaf 284069180518057))) (fork
    1188 (fork 1204 (leaf 2190732) (leaf 424497432152745)) (fork 1204 (leaf 424772309273257) (leaf
    427984945863329)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    2712972)) (fork 1204 (leaf 706264470006441) (leaf 2712972))) (fork 1188 (fork 1204 (leaf 2190732) (leaf
    3056220)) (fork 1204 (leaf 427984949009057) (leaf 283794303397545)))) (fork 1172 (fork 1188 (fork 1204
    (leaf 706230110298793) (leaf 287797216390817)) (fork 1204 (leaf 710559437335201) (leaf 284069184712361)))
    (fork 1188 (fork 1204 (leaf 2190732) (leaf 424497432152745)) (fork 1204 (leaf 424772313467561) (leaf
    427984945863329))))) (fork 1156 (fork 1172 (fork 1188 (leaf 2755972) (fork 1204 (leaf 706212930398377)
    (leaf 2249996))) (fork 1188 (leaf 2272652) (fork 1204 (leaf 423638442105001) (leaf 283794303397545))))
    (fork 1172 (fork 1188 (fork 1204 (leaf 706212930429097) (leaf 283450709486761)) (fork 1204 (leaf
    706212930431145) (leaf 284069180518057))) (fork 1188 (fork 1204 (leaf 2190732) (leaf 424497432152745))
    (fork 1204 (leaf 424772309273257) (leaf 427984945863329))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172
    (leaf 3050884) (fork 1188 (leaf 2807372) (fork 1204 (leaf 432932750215809) (leaf 283794303397545)))) (fork
    1172 (fork 1188 (fork 1204 (leaf 2248068) (leaf 291645505969793)) (fork 1204 (leaf 713857971165825) (leaf
    284069180518057))) (fork 1188 (fork 1204 (leaf 2807052) (leaf 424497432152745)) (fork 1204 (leaf
    424772309273257) (leaf 427984945863329))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 2485516)) (leaf 2500876)) (fork 1188 (fork 1204 (leaf 2452876) (leaf 3056220)) (fork 1204 (leaf
    142129102166729) (leaf 283794303397545)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2501004) (leaf
    142129102166729)) (fork 1204 (leaf 142129102166729) (leaf 142129102166729))) (fork 1188 (fork 1204 (leaf
    2501004) (leaf 424497432152745)) (fork 1204 (leaf 142129102166729) (leaf 427984945863329)))))) (fork 1200
    (fork 1156 (fork 1172 (fork 1188 (leaf 2264452) (fork 1204 (leaf 706178570660489) (leaf 2712972))) (fork
    1188 (leaf 2761996) (fork 1204 (leaf 423604082367113) (leaf 283794303397545)))) (fork 1172 (fork 1188
    (fork 1204 (leaf 706178570691209) (leaf 283416349748873)) (fork 1204 (leaf 706178570693257) (leaf
    284069180518057))) (fork 1188 (fork 1204 (leaf 2807052) (leaf 424497432152745)) (fork 1204 (leaf
    424772309273257) (leaf 427984945863329))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 142129102428873)) (fork 1204 (leaf 142129102428873) (leaf 142129102428873))) (fork 1188 (fork 1204
    (leaf 142129102428873) (leaf 3056220)) (fork 1204 (leaf 142129102428873) (leaf 142129102428873)))) (fork
    1172 (fork 1188 (fork 1204 (leaf 142129102428873) (leaf 142129102428873)) (fork 1204 (leaf
    142129102428873) (leaf 142129102428873))) (fork 1188 (fork 1204 (leaf 142129102428873) (leaf
    142129102428873)) (fork 1204 (leaf 142129102428873) (leaf 427984945863329))))))))) (fork 1152 (fork 1168
    (fork 1184 (fork 1200 (leaf 584768) (fork 1156 (fork 1172 (leaf 1699016) (fork 1188 (fork 1204 (leaf
    493148189463881) (leaf 3056220)) (fork 1204 (leaf 72327293403193) (leaf 283416346341001)))) (fork 1172
    (leaf 1748168) (fork 1188 (leaf 1745096) (fork 1204 (leaf 72327293403193) (leaf 423638438959273))))))
    (fork 1200 (fork 1156 (leaf 2673028) (fork 1172 (fork 1188 (fork 1204 (leaf 706195750560297) (leaf
    282041959099977)) (fork 1204 (leaf 706195750562345) (leaf 283416344505993))) (fork 1188 (leaf 2157956)
    (fork 1204 (leaf 706195750554153) (leaf 423638438959273))))) (fork 1156 (fork 1172 (leaf 1699016) (fork
    1188 (leaf 3008012) (fork 1204 (leaf 424171016931369) (leaf 283416346341001)))) (fork 1172 (leaf 1748168)
    (fork 1188 (fork 1204 (leaf 427435188738465) (leaf 2991628)) (fork 1204 (leaf 423638437910697) (leaf
    423638438959273))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 361464491686273)) (leaf 3007052)) (fork 1188 (fork 1204 (leaf 2757900) (leaf 3056220)) (leaf
    1714376))) (fork 1172 (fork 1188 (fork 1204 (leaf 2974284) (leaf 221276759137153)) (fork 1204 (leaf
    2419076) (leaf 221276759137153))) (fork 1188 (fork 1204 (leaf 2974284) (leaf 423638438697129)) (fork 1204
    (leaf 2990668) (leaf 423638438959273))))) (leaf 3056204)) (fork 1200 (fork 1156 (fork 1172 (fork 1188
    (fork 1204 (leaf 1699152) (leaf 361464491686273)) (fork 1204 (leaf 3004684) (leaf 141579348617673))) (fork
    1188 (leaf 2761996) (fork 1204 (leaf 1697992) (leaf 283416346078857)))) (fork 1172 (fork 1188 (fork 1204
    (leaf 704254424294985) (leaf 282041959099977)) (fork 1204 (leaf 704254424296009) (leaf 142678860345033)))
    (fork 1188 (fork 1204 (leaf 2745612) (leaf 423638438697129)) (fork 1204 (leaf 704254424291913) (leaf
    423638438959273))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 71794739895545))
    (fork 1204 (leaf 3004684) (leaf 71794739895545))) (fork 1188 (fork 1204 (leaf 3007756) (leaf 3056220))
    (fork 1204 (leaf 71794739895545) (leaf 71794739895545)))) (fork 1172 (fork 1188 (fork 1204 (leaf 3055884)
    (leaf 71794739895545)) (fork 1204 (leaf 71794739895545) (leaf 71794739895545))) (fork 1188 (fork 1204
    (leaf 3055884) (leaf 71794739895545)) (fork 1204 (leaf 71794739895545) (leaf 423638438959273)))))))) (fork
    1168 (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 2218252) (fork 1204 (leaf
    493148188677449) (leaf 2223372))) (fork 1188 (leaf 2807372) (fork 1204 (leaf 427435193194913) (leaf
    2808396)))) (fork 1172 (fork 1188 (leaf 1695944) (fork 1204 (leaf 710559437335201) (leaf
    710559437204129))) (fork 1188 (leaf 2148740) (fork 1204 (leaf 709459925703329) (leaf 423638438959273)))))
    (fork 1156 (fork 1172 (fork 1188 (leaf 2218252) (fork 1204 (leaf 493148188677449) (leaf 2223372))) (fork
    1188 (fork 1204 (leaf 493148189463881) (leaf 3056220)) (fork 1204 (leaf 427435193194913) (leaf
    283416346341001)))) (fork 1172 (fork 1188 (leaf 1695944) (fork 1204 (leaf 708910169893281) (leaf
    283416345554569))) (fork 1188 (fork 1204 (leaf 141579362751945) (leaf 423638438434985)) (fork 1204 (leaf
    71794733079801) (leaf 423638438959273)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 2218252)
    (fork 1204 (leaf 493148188677449) (leaf 2249996))) (fork 1188 (leaf 2675076) (fork 1204 (leaf
    423638442105001) (leaf 283416346078857)))) (fork 1172 (fork 1188 (fork 1204 (leaf 706230110298793) (leaf
    283416349748873)) (fork 1204 (leaf 710559437335201) (leaf 706281649777321))) (fork 1188 (fork 1204 (leaf
    2807052) (leaf 423638438434985)) (fork 1204 (leaf 706247290161833) (leaf 423638438959273))))) (fork 1156
    (fork 1172 (fork 1188 (leaf 2218252) (fork 1204 (leaf 71794738322681) (leaf 2249996))) (fork 1188 (fork
    1204 (leaf 493148189463881) (leaf 3056220)) (fork 1204 (leaf 71794738322681) (leaf 283416346341001))))
    (fork 1172 (fork 1188 (fork 1204 (leaf 706212930429097) (leaf 71794738322681)) (fork 1204 (leaf
    706212930431145) (leaf 71794738322681))) (fork 1188 (fork 1204 (leaf 71794738322681) (leaf
    423638438434985)) (fork 1204 (leaf 71794738322681) (leaf 423638438959273))))))) (fork 1184 (fork 1200
    (fork 1156 (fork 1172 (fork 1188 (leaf 3007688) (fork 1204 (leaf 2496780) (leaf 282041954381385))) (fork
    1188 (leaf 2807372) (fork 1204 (leaf 1713352) (leaf 2808396)))) (fork 1172 (fork 1188 (fork 1204 (leaf
    2480396) (leaf 291645505969793)) (fork 1204 (leaf 1451208) (leaf 283416345554569))) (fork 1188 (fork 1204
    (leaf 2807052) (leaf 423638438697129)) (fork 1204 (leaf 1451208) (leaf 423638438959273))))) (fork 1156
    (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2485516)) (leaf 2500876)) (fork 1188 (fork 1204
    (leaf 141579346482633) (leaf 3056220)) (fork 1204 (leaf 142678857984713) (leaf 142678857985737)))) (fork
    1172 (fork 1188 (fork 1204 (leaf 2480396) (leaf 142678857984713)) (fork 1204 (leaf 142678857984713) (leaf
    142678857984713))) (fork 1188 (fork 1204 (leaf 142678857984713) (leaf 423638438697129)) (fork 1204 (leaf
    142678857984713) (leaf 423638438959273)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 361464491686273)) (fork 1204 (leaf 141579345696201) (leaf 142678857198281))) (fork 1188
    (leaf 2761996) (fork 1204 (leaf 423054326552969) (leaf 283416346078857)))) (fork 1172 (fork 1188 (fork
    1204 (leaf 704804181157513) (leaf 142678861393609)) (fork 1204 (leaf 706178570693257) (leaf
    142678861393609))) (fork 1188 (fork 1204 (leaf 2807052) (leaf 423638438697129)) (fork 1204 (leaf
    705079059061385) (leaf 423638438959273))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 71794740419833)) (fork 1204 (leaf 71794740419833) (leaf 71794740419833))) (fork 1188 (fork 1204
    (leaf 71794740419833) (leaf 3056220)) (fork 1204 (leaf 71794740419833) (leaf 71794740419833)))) (fork 1172
    (fork 1188 (fork 1204 (leaf 71794740419833) (leaf 71794740419833)) (fork 1204 (leaf 71794740419833) (leaf
    71794740419833))) (fork 1188 (fork 1204 (leaf 71794740419833) (leaf 71794740419833)) (fork 1204 (leaf
    71794740419833) (leaf 71794740419833))))))))))) (fork 1120 (fork 1136 (fork 1152 (fork 1168 (fork 1184
    (fork 1200 (leaf 584768) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    639915825439265)) (fork 1204 (leaf 3051916) (leaf 246565515810642))) (fork 1188 (fork 1204 (leaf 2268556)
    (leaf 3056220)) (fork 1204 (leaf 3052108) (leaf 2265420)))) (leaf 2935236))) (fork 1200 (fork 1156 (fork
    1172 (fork 1188 (leaf 2676996) (fork 1204 (leaf 706195750529577) (leaf 2677316))) (leaf 2158020)) (fork
    1172 (fork 1188 (fork 1204 (leaf 704821361026601) (leaf 2673092)) (fork 1204 (leaf 706195750562345) (leaf
    2673092))) (fork 1188 (leaf 2152900) (fork 1204 (leaf 705096238930473) (leaf 2673092))))) (fork 1156 (fork
    1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 220177228617618)) (fork 1204 (leaf 3051916) (leaf
    220177228617618))) (fork 1188 (leaf 3008012) (fork 1204 (leaf 3051852) (leaf 2958860)))) (fork 1172 (fork
    1188 (fork 1204 (leaf 2010312) (leaf 704821359846441)) (fork 1204 (leaf 2010312) (leaf 704821359846441)))
    (leaf 2430152))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    2760076)) (leaf 3007052)) (fork 1188 (fork 1204 (leaf 639915825439265) (leaf 3056220)) (leaf 2410948)))
    (fork 1172 (leaf 2939332) (fork 1188 (fork 1204 (leaf 255361636357970) (leaf 2756940)) (leaf 2410948))))
    (leaf 3056204)) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 1987784) (fork 1204 (leaf 3006796) (leaf
    2249928))) (fork 1188 (leaf 1987784) (fork 1204 (leaf 704254424271433) (leaf 2762060)))) (fork 1172 (fork
    1188 (fork 1204 (leaf 1696076) (leaf 2168008)) (fork 1204 (leaf 704254424296009) (leaf 2168008))) (fork
    1188 (fork 1204 (leaf 704254424285769) (leaf 2756940)) (fork 1204 (leaf 704254424291913) (leaf
    2168008))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2266312)) (leaf 3056012))
    (fork 1188 (fork 1204 (leaf 1697100) (leaf 3056220)) (fork 1204 (leaf 3055948) (leaf 141579359919561))))
    (fork 1172 (fork 1188 (fork 1204 (leaf 1696076) (leaf 2266312)) (fork 1204 (leaf 2004168) (leaf 2266312)))
    (leaf 2430152)))))) (fork 1168 (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 1699148) (fork
    1204 (leaf 709734803597985) (leaf 2809228))) (leaf 2148804)) (fork 1172 (fork 1188 (fork 1204 (leaf
    710559437333153) (leaf 2680260)) (fork 1204 (leaf 710559437335201) (leaf 710009681455777))) (leaf
    2148804))) (fork 1156 (fork 1172 (fork 1188 (leaf 1699148) (fork 1204 (leaf 1698124) (leaf
    708910169811361))) (fork 1188 (leaf 2272652) (leaf 2692296))) (fork 1172 (fork 1188 (fork 1204 (leaf
    2484556) (leaf 708910169825697)) (fork 1204 (leaf 708910169893281) (leaf 708910169827745))) (fork 1188
    (leaf 2806984) (leaf 2692296))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 1699148) (fork 1204
    (leaf 706264470006441) (leaf 2809228))) (fork 1188 (leaf 2676996) (fork 1204 (leaf 705422655376041) (leaf
    2677188)))) (fork 1172 (fork 1188 (fork 1204 (leaf 706230110298793) (leaf 705680354419369)) (fork 1204
    (leaf 710559437335201) (leaf 706281649777321))) (fork 1188 (leaf 2152900) (fork 1204 (leaf
    706247290161833) (leaf 433482502949505))))) (fork 1156 (fork 1172 (fork 1188 (leaf 1699148) (fork 1204
    (leaf 1698124) (leaf 708910169811361))) (fork 1188 (leaf 2272652) (leaf 2692296))) (fork 1172 (fork 1188
    (fork 1204 (leaf 704838540895401) (leaf 704838540829865)) (fork 1204 (leaf 706212930431145) (leaf
    705663174551721))) (leaf 2430152))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf
    1699148) (leaf 1975496)) (fork 1188 (fork 1204 (leaf 220177267939218) (leaf 3056220)) (fork 1204 (leaf
    714132849052289) (leaf 2958536)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2494860) (leaf 2494796)) (leaf
    1975496)) (fork 1188 (fork 1204 (leaf 220177267939218) (leaf 2806348)) (fork 1204 (leaf 714132849052289)
    (leaf 2958536))))) (fork 1156 (fork 1172 (fork 1188 (leaf 1699148) (fork 1204 (leaf 1698124) (leaf
    1714508))) (fork 1188 (fork 1204 (leaf 2757832) (leaf 3056220)) (leaf 2692296))) (fork 1172 (fork 1188
    (fork 1204 (leaf 2501004) (leaf 2500940)) (fork 1204 (leaf 1971400) (leaf 2500940))) (fork 1188 (fork 1204
    (leaf 2501004) (leaf 141579359919561)) (leaf 2692296))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188
    (leaf 1699148) (fork 1204 (leaf 705353936956041) (leaf 2809228))) (fork 1188 (leaf 1987784) (fork 1204
    (leaf 705079059045001) (leaf 2762060)))) (fork 1172 (fork 1188 (fork 1204 (leaf 1696076) (leaf 2168008))
    (fork 1204 (leaf 706178570693257) (leaf 2168008))) (fork 1188 (fork 1204 (leaf 704254424285769) (leaf
    2756940)) (fork 1204 (leaf 705079059061385) (leaf 2168008))))) (fork 1156 (fork 1172 (fork 1188 (leaf
    1699148) (fork 1204 (leaf 1698124) (leaf 1714508))) (fork 1188 (fork 1204 (leaf 1697100) (leaf 3056220))
    (leaf 2692296))) (fork 1172 (fork 1188 (fork 1204 (leaf 1696076) (leaf 2168008)) (fork 1204 (leaf
    704529303251337) (leaf 2168008))) (leaf 2430152))))))) (fork 1152 (fork 1168 (fork 1184 (fork 1200 (leaf
    584768) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2955852)) (fork 1204 (leaf
    352960421524617) (leaf 2955852))) (fork 1188 (fork 1204 (leaf 2986572) (leaf 3056220)) (fork 1204 (leaf
    3052108) (leaf 2265420)))) (leaf 2935236))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 1649864)) (leaf 1648840)) (leaf 2158020)) (fork 1172 (fork 1188 (fork 1204 (leaf
    704821361026601) (leaf 1649864)) (fork 1204 (leaf 706195750562345) (leaf 1649864))) (fork 1188 (leaf
    2724172) (fork 1204 (leaf 2986316) (leaf 2673092))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 1649864)) (fork 1204 (leaf 141579332056521) (leaf 2955788))) (fork 1188 (leaf 3008012)
    (fork 1204 (leaf 3051852) (leaf 2991436)))) (fork 1172 (leaf 1748168) (fork 1188 (fork 1204 (leaf 2986508)
    (leaf 2991628)) (fork 1204 (leaf 3051852) (leaf 2436296))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172
    (fork 1188 (fork 1204 (leaf 1699152) (leaf 2955852)) (leaf 3007052)) (fork 1188 (fork 1204 (leaf 2986572)
    (leaf 3056220)) (leaf 1714376))) (fork 1172 (fork 1188 (fork 1204 (leaf 352960421524617) (leaf 2957900))
    (leaf 1975496)) (fork 1188 (leaf 2724172) (leaf 2410948)))) (leaf 3056204)) (fork 1200 (fork 1156 (fork
    1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 352685578533257)) (leaf 1648840)) (fork 1188 (fork 1204
    (leaf 2745676) (leaf 3056220)) (leaf 1648840))) (fork 1172 (fork 1188 (fork 1204 (leaf 141854226687689)
    (leaf 141579348651465)) (fork 1204 (leaf 704254424296009) (leaf 141579348651465))) (fork 1188 (leaf
    2724172) (fork 1204 (leaf 2990412) (leaf 141579348647369))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204
    (leaf 1699152) (leaf 72069617777913)) (fork 1204 (leaf 3006796) (leaf 72069617777913))) (fork 1188 (fork
    1204 (leaf 493423067370889) (leaf 3056220)) (fork 1204 (leaf 3055948) (leaf 2991436)))) (fork 1172 (fork
    1188 (fork 1204 (leaf 72069617777913) (leaf 72069617777913)) (fork 1204 (leaf 72069617777913) (leaf
    72069617777913))) (fork 1188 (fork 1204 (leaf 72069617777913) (leaf 141579368504777)) (fork 1204 (leaf
    3055948) (leaf 141579368504777)))))))) (fork 1168 (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188
    (fork 1204 (leaf 1699152) (leaf 2809420)) (fork 1204 (leaf 493423066584457) (leaf 2693708))) (leaf
    2148804)) (fork 1172 (fork 1188 (leaf 1646792) (fork 1204 (leaf 710559437335201) (leaf 2462028))) (leaf
    2148804))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2223436)) (fork 1204 (leaf
    493423066584457) (leaf 2199884))) (fork 1188 (fork 1204 (leaf 493423067370889) (leaf 3056220)) (fork 1204
    (leaf 141579362737609) (leaf 2265420)))) (fork 1172 (fork 1188 (leaf 1646792) (fork 1204 (leaf
    708910169893281) (leaf 2468172))) (fork 1188 (leaf 1646792) (fork 1204 (leaf 141579362737609) (leaf
    141579362541001)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    2223436)) (fork 1204 (leaf 493423066584457) (leaf 2199884))) (fork 1188 (fork 1204 (leaf 2745676) (leaf
    3056220)) (fork 1204 (leaf 705422655376041) (leaf 2199884)))) (fork 1172 (fork 1188 (fork 1204 (leaf
    706230110298793) (leaf 705680354419369)) (fork 1204 (leaf 710559437335201) (leaf 706281649777321))) (fork
    1188 (leaf 2724172) (fork 1204 (leaf 706247290161833) (leaf 433482502948993))))) (fork 1156 (fork 1172
    (fork 1188 (fork 1204 (leaf 1699152) (leaf 2223436)) (fork 1204 (leaf 493423066584457) (leaf 2199884)))
    (fork 1188 (fork 1204 (leaf 493423067370889) (leaf 3056220)) (fork 1204 (leaf 141579362737609) (leaf
    2265420)))) (fork 1172 (fork 1188 (fork 1204 (leaf 704838540895401) (leaf 72069616205049)) (fork 1204
    (leaf 706212930431145) (leaf 72069616205049))) (fork 1188 (fork 1204 (leaf 704529303246217) (leaf
    2272588)) (fork 1204 (leaf 706212930422953) (leaf 141579366931913))))))) (fork 1184 (fork 1200 (fork 1156
    (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2809420)) (leaf 1975496)) (fork 1188 (fork 1204
    (leaf 1647816) (leaf 3056220)) (fork 1204 (leaf 1713352) (leaf 2808396)))) (fork 1172 (fork 1188 (fork
    1204 (leaf 141579312395721) (leaf 2494796)) (leaf 1975496)) (fork 1188 (leaf 2724172) (fork 1204 (leaf
    1713352) (leaf 2958536))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    141854224328393)) (fork 1204 (leaf 141854224328393) (leaf 141854224328393))) (fork 1188 (fork 1204 (leaf
    141854224328393) (leaf 3056220)) (fork 1204 (leaf 141854224328393) (leaf 141854224328393)))) (fork 1172
    (fork 1188 (fork 1204 (leaf 2484556) (leaf 2500940)) (fork 1204 (leaf 141854224328393) (leaf 2500940)))
    (fork 1188 (fork 1204 (leaf 141854224328393) (leaf 2469196)) (fork 1204 (leaf 141854224328393) (leaf
    141854224328393)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    352685578533257)) (fork 1204 (leaf 141854223541961) (leaf 141854223541961))) (fork 1188 (fork 1204 (leaf
    2745676) (leaf 3056220)) (fork 1204 (leaf 141854223541961) (leaf 2762060)))) (fork 1172 (fork 1188 (fork
    1204 (leaf 141854227736265) (leaf 141854223541961)) (fork 1204 (leaf 706178570693257) (leaf
    141854223541961))) (fork 1188 (leaf 2724172) (fork 1204 (leaf 141854223541961) (leaf 141854223541961)))))
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 141854224590537)) (fork 1204 (leaf
    141854224590537) (leaf 141854224590537))) (fork 1188 (fork 1204 (leaf 141854224590537) (leaf 3056220))
    (fork 1204 (leaf 141854224590537) (leaf 141854224590537)))) (fork 1172 (fork 1188 (fork 1204 (leaf
    141854224590537) (leaf 141854224590537)) (fork 1204 (leaf 141854224590537) (leaf 141854224590537))) (fork
    1188 (fork 1204 (leaf 141854224590537) (leaf 141854224590537)) (fork 1204 (leaf 141854224590537) (leaf
    141854224590537)))))))))) (fork 1136 (fork 1152 (fork 1168 (fork 1184 (fork 1200 (leaf 584768) (fork 1156
    (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 352410700970313)) (leaf 3053132)) (fork 1188 (fork
    1204 (leaf 2183564) (leaf 3056220)) (leaf 1220808))) (fork 1172 (fork 1188 (fork 1204 (leaf 2969996) (leaf
    71777537497145)) (fork 1204 (leaf 2723396) (leaf 71777537497145))) (fork 1188 (fork 1204 (leaf 2970188)
    (leaf 423604078959241)) (fork 1204 (leaf 3052108) (leaf 423604079221385)))))) (fork 1200 (fork 1156 (fork
    1172 (fork 1188 (leaf 2707852) (fork 1204 (leaf 502201978683777) (leaf 2712972))) (fork 1188 (leaf
    3008012) (fork 1204 (leaf 422779447593545) (leaf 2958860)))) (fork 1172 (fork 1188 (leaf 1140936) (fork
    1204 (leaf 706195750562345) (leaf 706195750431273))) (fork 1188 (leaf 2672900) (fork 1204 (leaf
    423604077124233) (leaf 423604079221385))))) (fork 1156 (fork 1172 (fork 1188 (leaf 2452680) (fork 1204
    (leaf 3051916) (leaf 286697700306337))) (fork 1188 (leaf 3008012) (fork 1204 (leaf 1223880) (leaf
    2958860)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2969996) (leaf 282883772685353)) (fork 1204 (leaf
    1223880) (leaf 283450705292457))) (fork 1188 (fork 1204 (leaf 2252172) (leaf 423604078959241)) (fork 1204
    (leaf 1223880) (leaf 423604079221385))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (leaf 1139912)
    (fork 1188 (fork 1204 (leaf 502201980256641) (leaf 3056220)) (fork 1204 (leaf 221826515043201) (leaf
    283450706078889)))) (fork 1172 (leaf 1189064) (fork 1188 (leaf 1190088) (fork 1204 (leaf 221826515043201)
    (leaf 423604079221385))))) (leaf 3056204)) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 2707852)
    (fork 1204 (leaf 502201978683777) (leaf 2712972))) (fork 1188 (fork 1204 (leaf 502201980256641) (leaf
    3056220)) (fork 1204 (leaf 422779447593545) (leaf 283450706078889)))) (fork 1172 (fork 1188 (leaf 1140936)
    (fork 1204 (leaf 704254424296009) (leaf 704254424230473))) (fork 1188 (fork 1204 (leaf 141579348771273)
    (leaf 423604078697097)) (fork 1204 (leaf 142129104607945) (leaf 423604079221385))))) (fork 1156 (fork 1172
    (fork 1188 (fork 1204 (leaf 1699152) (leaf 2975116)) (leaf 3056012)) (fork 1188 (fork 1204 (leaf
    141579368186313) (leaf 3056220)) (fork 1204 (leaf 72344495586553) (leaf 72344495586553)))) (fork 1172
    (fork 1188 (fork 1204 (leaf 2969996) (leaf 72344495586553)) (fork 1204 (leaf 72344495586553) (leaf
    72344495586553))) (fork 1188 (fork 1204 (leaf 72344495586553) (leaf 423604078959241)) (fork 1204 (leaf
    72344495586553) (leaf 423604079221385)))))))) (fork 1168 (fork 1184 (fork 1200 (fork 1156 (leaf 2148612)
    (fork 1172 (fork 1188 (fork 1204 (leaf 710559437333153) (leaf 286697704762785)) (fork 1204 (leaf
    710559437335201) (leaf 710009681455777))) (fork 1188 (leaf 2985476) (fork 1204 (leaf 710559437327009)
    (leaf 423604079221385))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    352410700970313)) (fork 1204 (leaf 2445708) (leaf 141579362598345))) (fork 1188 (leaf 2272652) (fork 1204
    (leaf 1138888) (leaf 283450705816745)))) (fork 1172 (fork 1188 (fork 1204 (leaf 708910169891233) (leaf
    286697704762785)) (fork 1204 (leaf 708910169893281) (leaf 72344488770809))) (fork 1188 (fork 1204 (leaf
    2190732) (leaf 423604078959241)) (fork 1204 (leaf 423604078172809) (leaf 423604079221385)))))) (fork 1200
    (fork 1156 (fork 1172 (fork 1188 (leaf 2707852) (fork 1204 (leaf 502201978683777) (leaf 2712972))) (fork
    1188 (leaf 2676996) (fork 1204 (leaf 423604082367113) (leaf 283450705816745)))) (fork 1172 (fork 1188
    (fork 1204 (leaf 706230110298793) (leaf 283450709486761)) (fork 1204 (leaf 710559437335201) (leaf
    706281649777321))) (fork 1188 (fork 1204 (leaf 2190732) (leaf 423604078697097)) (fork 1204 (leaf
    706247290161833) (leaf 423604079221385))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 352410700970313)) (fork 1204 (leaf 141579365827017) (leaf 72344494013689))) (fork 1188 (leaf
    2272652) (fork 1204 (leaf 423054326552969) (leaf 283450705816745)))) (fork 1172 (fork 1188 (fork 1204
    (leaf 704838540895401) (leaf 72344494013689)) (fork 1204 (leaf 706212930431145) (leaf 72344494013689)))
    (fork 1188 (fork 1204 (leaf 2190732) (leaf 423604078959241)) (fork 1204 (leaf 423604078172809) (leaf
    423604079221385))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (leaf 1139912) (fork 1188 (leaf
    2807372) (fork 1204 (leaf 432932750215809) (leaf 283450706078889)))) (fork 1172 (leaf 1189064) (fork 1188
    (fork 1204 (leaf 422779442874953) (leaf 2806348)) (fork 1204 (leaf 423604078172809) (leaf
    423604079221385))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 142129102232265))
    (fork 1204 (leaf 2445708) (leaf 142129102232265))) (fork 1188 (fork 1204 (leaf 2452876) (leaf 3056220))
    (fork 1204 (leaf 142129102232265) (leaf 142129102232265)))) (fork 1172 (fork 1188 (fork 1204 (leaf
    2501004) (leaf 142129102232265)) (fork 1204 (leaf 142129102232265) (leaf 142129102232265))) (fork 1188
    (fork 1204 (leaf 2501004) (leaf 142129102248649)) (fork 1204 (leaf 142129102232265) (leaf
    423604079221385)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 2707852) (fork 1204 (leaf
    142129101445833) (leaf 2712972))) (fork 1188 (fork 1204 (leaf 502201980256641) (leaf 3056220)) (fork 1204
    (leaf 142129105656521) (leaf 283450706078889)))) (fork 1172 (fork 1188 (fork 1204 (leaf 706178570691209)
    (leaf 142129101445833)) (fork 1204 (leaf 706178570693257) (leaf 142129101445833))) (fork 1188 (fork 1204
    (leaf 142129101445833) (leaf 423604078697097)) (fork 1204 (leaf 142129105656521) (leaf
    423604079221385))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 142129102494409))
    (fork 1204 (leaf 142129102494409) (leaf 142129102494409))) (fork 1188 (fork 1204 (leaf 142129102494409)
    (leaf 3056220)) (fork 1204 (leaf 142129102494409) (leaf 142129102494409)))) (fork 1172 (fork 1188 (fork
    1204 (leaf 142129102494409) (leaf 142129102494409)) (fork 1204 (leaf 142129102494409) (leaf
    142129102494409))) (fork 1188 (fork 1204 (leaf 142129102494409) (leaf 142129102494409)) (fork 1204 (leaf
    142129102494409) (leaf 142129102510793))))))))) (fork 1152 (fork 1168 (fork 1184 (fork 1200 (leaf 584768)
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2955852)) (leaf 3053132)) (fork 1188
    (fork 1204 (leaf 2986572) (leaf 3056220)) (leaf 1220808))) (fork 1172 (leaf 1748168) (fork 1188 (leaf
    1745096) (fork 1204 (leaf 3052108) (leaf 423054323407241)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188
    (fork 1204 (leaf 1699152) (leaf 2975244)) (fork 1204 (leaf 493423065530761) (leaf 2955788))) (fork 1188
    (leaf 3008012) (fork 1204 (leaf 141579332012489) (leaf 2958860)))) (fork 1172 (fork 1188 (fork 1204 (leaf
    706195750560297) (leaf 141579332066761)) (fork 1204 (leaf 706195750562345) (leaf 706195750431273))) (fork
    1188 (fork 1204 (leaf 2986508) (leaf 2991628)) (fork 1204 (leaf 706195750554153) (leaf
    423054323407241))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2975244)) (leaf
    1486024)) (fork 1188 (leaf 3008012) (fork 1204 (leaf 1223880) (leaf 2958860)))) (fork 1172 (leaf 1748168)
    (fork 1188 (fork 1204 (leaf 2986508) (leaf 2991628)) (fork 1204 (leaf 1223880) (leaf
    423054323407241))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 2955852)) (leaf 3007052)) (fork 1188 (fork 1204 (leaf 2986572) (leaf 3056220)) (leaf 1714376)))
    (fork 1172 (leaf 1189064) (fork 1188 (leaf 1190088) (fork 1204 (leaf 2990668) (leaf 423054323407241)))))
    (leaf 3056204)) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    352685578533257)) (fork 1204 (leaf 493423065530761) (leaf 141579348804041))) (fork 1188 (fork 1204 (leaf
    493423067103625) (leaf 3056220)) (fork 1204 (leaf 141579348789705) (leaf 282316834450825)))) (fork 1172
    (fork 1188 (fork 1204 (leaf 141854226687689) (leaf 141579348651465)) (fork 1204 (leaf 704254424296009)
    (leaf 142678860344009))) (fork 1188 (fork 1204 (leaf 141579348771273) (leaf 423054322882953)) (fork 1204
    (leaf 142129104591561) (leaf 423054323407241))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 72619373624569)) (fork 1204 (leaf 72619373624569) (leaf 72619373624569))) (fork 1188 (fork
    1204 (leaf 72619373624569) (leaf 3056220)) (fork 1204 (leaf 72619373624569) (leaf 72619373624569)))) (fork
    1172 (fork 1188 (fork 1204 (leaf 72619373624569) (leaf 72619373624569)) (fork 1204 (leaf 72619373624569)
    (leaf 72619373624569))) (fork 1188 (fork 1204 (leaf 72619373624569) (leaf 72619373624569)) (fork 1204
    (leaf 72619373624569) (leaf 423054323407241)))))))) (fork 1168 (fork 1184 (fork 1200 (fork 1156 (fork 1172
    (fork 1188 (fork 1204 (leaf 1699152) (leaf 2809420)) (fork 1204 (leaf 493423066584457) (leaf 2693708)))
    (fork 1188 (leaf 2807372) (fork 1204 (leaf 141579312405961) (leaf 2808396)))) (fork 1172 (fork 1188 (fork
    1204 (leaf 710559437333153) (leaf 141579312351689)) (fork 1204 (leaf 710559437335201) (leaf
    710559437204129))) (fork 1188 (fork 1204 (leaf 2724428) (leaf 2806348)) (fork 1204 (leaf 710559437327009)
    (leaf 423054323407241))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    352685578877321)) (fork 1204 (leaf 493423066584457) (leaf 141579362653641))) (fork 1188 (fork 1204 (leaf
    493423067370889) (leaf 3056220)) (fork 1204 (leaf 141579362737609) (leaf 282316834712969)))) (fork 1172
    (fork 1188 (fork 1204 (leaf 71519855179001) (leaf 141579362630089)) (fork 1204 (leaf 708910169893281)
    (leaf 72344488770809))) (fork 1188 (fork 1204 (leaf 141579362751945) (leaf 423054323145097)) (fork 1204
    (leaf 71794733079801) (leaf 423054323407241)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204
    (leaf 1699152) (leaf 493423070762377)) (fork 1204 (leaf 493423066584457) (leaf 493423070762377))) (fork
    1188 (fork 1204 (leaf 704804181137033) (leaf 3056220)) (fork 1204 (leaf 423054326552969) (leaf
    283416346078345)))) (fork 1172 (fork 1188 (fork 1204 (leaf 706230110298793) (leaf 282316838120841)) (fork
    1204 (leaf 710559437335201) (leaf 706281649777321))) (fork 1188 (fork 1204 (leaf 704804181153417) (leaf
    423604078696585)) (fork 1204 (leaf 706247290161833) (leaf 423054323407241))))) (fork 1156 (fork 1172 (fork
    1188 (fork 1204 (leaf 1699152) (leaf 352685578877321)) (fork 1204 (leaf 72894249958649) (leaf
    72894249958649))) (fork 1188 (fork 1204 (leaf 493423067370889) (leaf 3056220)) (fork 1204 (leaf
    72894249958649) (leaf 282316834712969)))) (fork 1172 (fork 1188 (fork 1204 (leaf 72894249958649) (leaf
    72894249958649)) (fork 1204 (leaf 72894249958649) (leaf 72894249958649))) (fork 1188 (fork 1204 (leaf
    72894249958649) (leaf 423054323145097)) (fork 1204 (leaf 72894249958649) (leaf 423054323407241)))))))
    (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2809420)) (leaf
    1975496)) (fork 1188 (leaf 2807372) (fork 1204 (leaf 1713352) (leaf 2808396)))) (fork 1172 (leaf 1189064)
    (fork 1188 (fork 1204 (leaf 2724428) (leaf 2806348)) (fork 1204 (leaf 1451208) (leaf 423054323407241)))))
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 142953735957193)) (fork 1204 (leaf
    142953735957193) (leaf 142953735957193))) (fork 1188 (fork 1204 (leaf 142953735957193) (leaf 3056220))
    (fork 1204 (leaf 142953735957193) (leaf 142953735957193)))) (fork 1172 (fork 1188 (fork 1204 (leaf
    142953735957193) (leaf 142953735957193)) (fork 1204 (leaf 142953735957193) (leaf 142953735957193))) (fork
    1188 (fork 1204 (leaf 142953735957193) (leaf 142953735957193)) (fork 1204 (leaf 142953735957193) (leaf
    423054323407241)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    352685578533257)) (fork 1204 (leaf 143228613077705) (leaf 143228613077705))) (fork 1188 (fork 1204 (leaf
    493423067103625) (leaf 3056220)) (fork 1204 (leaf 143228613077705) (leaf 282316834450825)))) (fork 1172
    (fork 1188 (fork 1204 (leaf 143228613077705) (leaf 143228613077705)) (fork 1204 (leaf 143228617272009)
    (leaf 143228613077705))) (fork 1188 (fork 1204 (leaf 143228613077705) (leaf 423054322882953)) (fork 1204
    (leaf 143228613077705) (leaf 423054323407241))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 141579369053641)) (fork 1204 (leaf 141579369053641) (leaf 141579369053641))) (fork 1188
    (fork 1204 (leaf 141579369053641) (leaf 3056220)) (fork 1204 (leaf 141579369053641) (leaf
    141579369053641)))) (fork 1172 (fork 1188 (fork 1204 (leaf 141579369053641) (leaf 141579369053641)) (fork
    1204 (leaf 141579369053641) (leaf 141579369053641))) (fork 1188 (fork 1204 (leaf 141579369053641) (leaf
    141579369053641)) (fork 1204 (leaf 141579369053641) (leaf 141579369053641)))))))))))))

theorem checked_s4_4_4 :
    check s4_4_4 tree_s4_4_4 ((((((0
      ||| orbit s4_4_4 4 0 1 true)
      ||| orbit s4_4_4 2 0 2 true)
      ||| orbit s4_4_4 4 4 5 true)
      ||| orbit s4_4_4 2 4 6 true)
      ||| orbit s4_4_4 4 8 9 true)
      ||| orbit s4_4_4 2 8 10 true) = true := by
  decide +kernel

def tree_mixed : Tree :=
  (fork 1088 (fork 1104 (fork 1120 (fork 1136 (leaf 580672) (fork 1152 (fork 1168 (fork 1184 (fork 1200 (leaf
    584768) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 775739874372137)) (leaf 2941316))
    (fork 1188 (fork 1204 (leaf 775190118573609) (leaf 776289630202409)) (fork 1204 (leaf 776014751957545)
    (leaf 1707332)))) (fork 1172 (fork 1188 (fork 1204 (leaf 3053836) (leaf 2468172)) (leaf 3054092)) (fork
    1188 (fork 1204 (leaf 775190118508073) (leaf 776014752229929)) (fork 1204 (leaf 776014751957545) (leaf
    1707332)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 2675076) (fork 1204 (leaf 357341310449185)
    (leaf 1942860))) (fork 1188 (leaf 2157956) (leaf 1756484))) (fork 1172 (fork 1188 (fork 1204 (leaf
    357341310449185) (leaf 2729484)) (leaf 2543044)) (fork 1188 (leaf 2157956) (leaf 2543044)))) (fork 1156
    (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2251020)) (leaf 2395588)) (fork 1188 (fork 1204
    (leaf 774623182890569) (leaf 774623182891593)) (leaf 2493892))) (fork 1172 (fork 1188 (fork 1204 (leaf
    3053836) (leaf 3054028)) (leaf 3054092)) (fork 1188 (fork 1204 (leaf 774623182759497) (leaf 2805188))
    (leaf 2493892)))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    780103561144993)) (fork 1204 (leaf 2496780) (leaf 779828683233953))) (fork 1188 (fork 1204 (leaf
    779553805346465) (leaf 780653316975265)) (fork 1204 (leaf 2990412) (leaf 779828683250337)))) (fork 1172
    (fork 1188 (fork 1204 (leaf 2419076) (leaf 779828682824353)) (fork 1204 (leaf 2811420) (leaf
    779828682824353))) (leaf 1740100))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    776358349646505)) (fork 1204 (leaf 2496780) (leaf 775791413971625))) (fork 1188 (fork 1204 (leaf
    776323989938857) (leaf 780653316975265)) (fork 1204 (leaf 2990412) (leaf 776341169801897)))) (fork 1172
    (fork 1188 (fork 1204 (leaf 3053836) (leaf 2468172)) (fork 1204 (leaf 2811420) (leaf 2468172))) (fork 1188
    (fork 1204 (leaf 776049111704233) (leaf 428809579317281)) (fork 1204 (leaf 2990412) (leaf
    428809579317281)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    783676973656449)) (leaf 2199752)) (leaf 2248904)) (fork 1172 (fork 1188 (fork 1204 (leaf 3039500) (leaf
    228973352975186)) (leaf 3039692)) (leaf 1740100))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 2461896)) (leaf 2199752)) (fork 1188 (fork 1204 (leaf 775172938704521) (leaf
    776272450333321)) (leaf 1756484))) (fork 1172 (fork 1188 (fork 1204 (leaf 3039500) (leaf 3054028)) (leaf
    3039692)) (fork 1188 (fork 1204 (leaf 1990988) (leaf 776272450202249)) (leaf 2543044))))))) (fork 1168
    (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 2675076) (fork 1204 (leaf 357341310449185)
    (leaf 2680196))) (fork 1188 (leaf 2675076) (leaf 2808332))) (fork 1172 (fork 1188 (fork 1204 (leaf
    357341310449185) (leaf 1723716)) (leaf 3034564)) (fork 1188 (leaf 1944908) (leaf 3034564)))) (fork 1156
    (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2805960)) (fork 1204 (leaf 2550028) (leaf 2025804)))
    (fork 1188 (fork 1204 (leaf 774623182890313) (leaf 2805960)) (fork 1204 (leaf 228973329382226) (leaf
    1707332)))) (fork 1172 (fork 1188 (leaf 2724040) (leaf 2550092)) (fork 1188 (leaf 1944908) (leaf
    3034564))))) (fork 1200 (leaf 2811404) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    2256140)) (leaf 2024780)) (fork 1188 (fork 1204 (leaf 774623182890313) (leaf 2805960)) (leaf 2256332)))
    (fork 1172 (fork 1188 (leaf 1994060) (fork 1204 (leaf 2811420) (leaf 2206028))) (fork 1188 (leaf 1994060)
    (fork 1204 (leaf 565441065683081) (leaf 1707332))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork
    1188 (fork 1204 (leaf 1699152) (leaf 779278927161761)) (fork 1204 (leaf 2496780) (leaf 779278927141281)))
    (fork 1188 (fork 1204 (leaf 2808076) (leaf 779278927178145)) (leaf 2248132))) (leaf 2919876)) (fork 1156
    (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 775757054240937)) (fork 1204 (leaf 2550028) (leaf
    2025804))) (fork 1188 (fork 1204 (leaf 2986184) (leaf 776306810071209)) (fork 1204 (leaf 2496972) (leaf
    776306810063017)))) (leaf 2919876))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 783676973656449)) (leaf 2024780)) (leaf 2248904)) (fork 1172 (fork 1188 (leaf 1994060) (fork 1204
    (leaf 2811420) (leaf 565441065683081))) (leaf 1740100))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 2461896)) (leaf 2024780)) (fork 1188 (fork 1204 (leaf 2986184) (leaf 774898060798345))
    (leaf 2024780))) (fork 1172 (fork 1188 (leaf 1994060) (fork 1204 (leaf 2811420) (leaf 1943884))) (leaf
    2989256)))))))) (fork 1136 (fork 1152 (fork 1168 (fork 1184 (fork 1200 (leaf 584768) (fork 1156 (fork 1172
    (fork 1188 (fork 1204 (leaf 1699152) (leaf 775739874372137)) (fork 1204 (leaf 3053068) (leaf
    775464996461097))) (fork 1188 (fork 1204 (leaf 1630532) (leaf 776289630202409)) (fork 1204 (leaf 2739780)
    (leaf 775464996477481)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2189708) (leaf 423621275540009)) (fork
    1204 (leaf 2811420) (leaf 423621275540009))) (fork 1188 (fork 1204 (leaf 1630532) (leaf 423621258828329))
    (fork 1204 (leaf 2739780) (leaf 423621259090473)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf
    1987852) (fork 1204 (leaf 3036428) (leaf 2713100))) (fork 1188 (fork 1204 (leaf 789174531760641) (leaf
    2678340)) (fork 1204 (leaf 296593322511873) (leaf 287797212982945)))) (fork 1172 (fork 1188 (leaf 1633604)
    (fork 1204 (leaf 2811420) (leaf 287247462079521))) (fork 1188 (fork 1204 (leaf 789174531760641) (leaf
    2678340)) (fork 1204 (leaf 296593322511873) (leaf 423621259090473))))) (fork 1156 (fork 1172 (leaf
    2805124) (fork 1188 (fork 1204 (leaf 2493828) (leaf 774623182891593)) (fork 1204 (leaf 2395524) (leaf
    774623182883401)))) (fork 1172 (fork 1188 (leaf 1633604) (fork 1204 (leaf 2811420) (leaf
    422779461945929))) (fork 1188 (fork 1204 (leaf 2493828) (leaf 423621258566185)) (fork 1204 (leaf 2395524)
    (leaf 423621259090473))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (leaf 1632580) (fork 1188 (fork
    1204 (leaf 779553805346465) (leaf 780653316975265)) (fork 1204 (leaf 779553805342369) (leaf
    779828683250337)))) (fork 1172 (leaf 2940420) (fork 1188 (fork 1204 (leaf 779553805280929) (leaf
    423621258828329)) (fork 1204 (leaf 287247473942177) (leaf 423621259090473))))) (fork 1156 (fork 1172 (fork
    1188 (fork 1204 (leaf 1699152) (leaf 776358349646505)) (fork 1204 (leaf 2451916) (leaf 775791413971625)))
    (fork 1188 (fork 1204 (leaf 776323989938857) (leaf 780653316975265)) (fork 1204 (leaf 779553805342369)
    (leaf 776341169801897)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2974156) (leaf 423621275540009)) (fork
    1204 (leaf 2811420) (leaf 423621275540009))) (fork 1188 (fork 1204 (leaf 776049111704233) (leaf
    423621258828329)) (fork 1204 (leaf 287247473942177) (leaf 423621259090473)))))) (fork 1200 (fork 1156
    (fork 1172 (leaf 1632580) (fork 1188 (leaf 2251976) (fork 1204 (leaf 292195276000897) (leaf
    783676973681025)))) (fork 1172 (fork 1188 (leaf 1633604) (leaf 3039692)) (fork 1188 (leaf 2251976) (fork
    1204 (leaf 292195276000897) (leaf 423621259090473))))) (fork 1156 (fork 1172 (fork 1188 (leaf 1987852)
    (fork 1204 (leaf 3039628) (leaf 422779453622857))) (fork 1188 (fork 1204 (leaf 2395524) (leaf
    776272450333321)) (fork 1204 (leaf 2395524) (leaf 776272450325129)))) (fork 1172 (fork 1188 (leaf 1633604)
    (leaf 3039692)) (fork 1188 (fork 1204 (leaf 2395524) (leaf 423621258566185)) (fork 1204 (leaf 2395524)
    (leaf 423621259090473)))))))) (fork 1168 (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204
    (leaf 1699152) (leaf 779828682954785)) (fork 1204 (leaf 3034500) (leaf 779828682954785))) (leaf 3001860))
    (fork 1172 (fork 1188 (fork 1204 (leaf 2544908) (leaf 427984961984545)) (fork 1204 (leaf 2811420) (leaf
    427984961984545))) (fork 1188 (fork 1204 (leaf 2807308) (leaf 423621258828329)) (fork 1204 (leaf
    437330799348225) (leaf 423621259090473))))) (fork 1156 (leaf 2657668) (fork 1172 (fork 1188 (fork 1204
    (leaf 2550156) (leaf 141579363142089)) (fork 1204 (leaf 2811420) (leaf 141579363142089))) (fork 1188 (fork
    1204 (leaf 2190732) (leaf 423621258828329)) (fork 1204 (leaf 2550220) (leaf 423621259090473)))))) (fork
    1200 (leaf 2811404) (fork 1156 (leaf 2657668) (fork 1172 (fork 1188 (fork 1204 (leaf 2189708) (leaf
    1993996)) (fork 1204 (leaf 2811420) (leaf 141579363142089))) (fork 1188 (fork 1204 (leaf 2256268) (leaf
    423621258566185)) (fork 1204 (leaf 2545864) (leaf 423621259090473))))))) (fork 1184 (fork 1200 (fork 1156
    (fork 1172 (leaf 3050884) (fork 1188 (fork 1204 (leaf 2807052) (leaf 779278927178145)) (fork 1204 (leaf
    1631556) (leaf 779278927174049)))) (fork 1172 (leaf 2919812) (fork 1188 (fork 1204 (leaf 2807052) (leaf
    423621258828329)) (fork 1204 (leaf 221826531823489) (leaf 423621259090473))))) (fork 1156 (fork 1172 (leaf
    2919812) (fork 1188 (fork 1204 (leaf 2020620) (leaf 776306810071209)) (fork 1204 (leaf 1631556) (leaf
    775482176346281)))) (fork 1172 (leaf 2919812) (fork 1188 (fork 1204 (leaf 422779441826377) (leaf
    423621258828329)) (fork 1204 (leaf 2550220) (leaf 423621259090473)))))) (fork 1200 (fork 1156 (fork 1172
    (leaf 1632580) (fork 1188 (leaf 2251976) (fork 1204 (leaf 2024716) (leaf 783676973681025)))) (fork 1172
    (fork 1188 (leaf 3038408) (fork 1204 (leaf 2811420) (leaf 3037384))) (fork 1188 (leaf 2251976) (fork 1204
    (leaf 141579351345609) (leaf 423621259090473))))) (fork 1156 (fork 1172 (fork 1188 (leaf 1987852) (fork
    1204 (leaf 1971468) (leaf 141579354753481))) (fork 1188 (fork 1204 (leaf 2020620) (leaf 774898060798345))
    (fork 1204 (leaf 2024716) (leaf 774898060790153)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2004236) (leaf
    1993996)) (fork 1204 (leaf 2811420) (leaf 141579363142089))) (fork 1188 (fork 1204 (leaf 141579342957001)
    (leaf 423621258566185)) (fork 1204 (leaf 141579351345609) (leaf 423621259090473))))))))) (fork 1152 (fork
    1168 (fork 1184 (fork 1200 (leaf 584768) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    775739874372137)) (leaf 2941316)) (fork 1188 (fork 1204 (leaf 776289630200361) (leaf 776289630202409))
    (leaf 2935108))) (fork 1172 (leaf 2940292) (fork 1188 (fork 1204 (leaf 776014751965737) (leaf
    776014752229929)) (leaf 2935108))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 1987852) (leaf
    1469640)) (leaf 2672964)) (fork 1172 (fork 1188 (fork 1204 (leaf 569821932429857) (leaf 2729484)) (fork
    1204 (leaf 2811420) (leaf 3037644))) (leaf 2672964))) (fork 1156 (fork 1172 (fork 1188 (leaf 1987852)
    (leaf 1486024)) (fork 1188 (fork 1204 (leaf 774623182890569) (leaf 774623182891593)) (fork 1204 (leaf
    775997572088329) (leaf 2464968)))) (fork 1172 (fork 1188 (fork 1204 (leaf 3053836) (leaf 3054028)) (leaf
    3054092)) (fork 1188 (fork 1204 (leaf 774623182825033) (leaf 774623182826057)) (fork 1204 (leaf
    775997572088329) (leaf 2464968))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204
    (leaf 1699152) (leaf 780653316942497)) (fork 1204 (leaf 2496780) (leaf 779828682955425))) (fork 1188 (fork
    1204 (leaf 779553805346465) (leaf 780653316975265)) (fork 1204 (leaf 2496972) (leaf 779828683250337))))
    (leaf 2410820)) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 776358349646505)) (fork
    1204 (leaf 2496780) (leaf 775791413971625))) (fork 1188 (fork 1204 (leaf 776323989938857) (leaf
    780653316975265)) (fork 1204 (leaf 2496972) (leaf 776341169801897)))) (fork 1172 (leaf 2940292) (fork 1188
    (fork 1204 (leaf 776049111704233) (leaf 424445892544553)) (fork 1204 (leaf 2496972) (leaf
    424445892544553)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 1987852) (fork 1204 (leaf 3036428)
    (leaf 783676973648257))) (fork 1188 (leaf 2251976) (leaf 2202824))) (fork 1172 (fork 1188 (fork 1204 (leaf
    3039500) (leaf 220177259921298)) (leaf 3039692)) (fork 1188 (leaf 2251976) (leaf 2205896)))) (fork 1156
    (fork 1172 (fork 1188 (leaf 1987852) (fork 1204 (leaf 3036428) (leaf 2464968))) (fork 1188 (fork 1204
    (leaf 775172938704521) (leaf 776272450333321)) (leaf 2202824))) (fork 1172 (fork 1188 (fork 1204 (leaf
    3039500) (leaf 3054028)) (leaf 3039692)) (fork 1188 (fork 1204 (leaf 775172938638985) (leaf
    775997572360841)) (leaf 2202824))))))) (fork 1168 (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188
    (leaf 2675076) (fork 1204 (leaf 569821932429857) (leaf 2680196))) (leaf 3001860)) (fork 1172 (fork 1188
    (leaf 1500360) (fork 1204 (leaf 2811420) (leaf 2148676))) (fork 1188 (leaf 2153860) (fork 1204 (leaf
    2546124) (leaf 2148676))))) (fork 1156 (fork 1172 (fork 1188 (leaf 1498312) (fork 1204 (leaf 2550028)
    (leaf 2809032))) (fork 1188 (leaf 1498312) (fork 1204 (leaf 220177236328338) (leaf 2809032)))) (fork 1172
    (fork 1188 (fork 1204 (leaf 2544908) (leaf 2727112)) (leaf 2728136)) (fork 1188 (fork 1204 (leaf
    774623182824777) (leaf 2727112)) (leaf 2728136))))) (fork 1200 (leaf 2811404) (fork 1156 (fork 1172 (fork
    1188 (leaf 1987852) (leaf 2546888)) (fork 1188 (leaf 1498312) (leaf 2256332))) (fork 1172 (fork 1188 (fork
    1204 (leaf 2004236) (leaf 1993996)) (fork 1204 (leaf 2811420) (leaf 2464968))) (fork 1188 (fork 1204 (leaf
    774623182824777) (leaf 2727112)) (fork 1204 (leaf 141579333257673) (leaf 2464968))))))) (fork 1184 (fork
    1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 779278927145377)) (fork 1204 (leaf
    2496780) (leaf 779278927141281))) (fork 1188 (fork 1204 (leaf 2808076) (leaf 779278927178145)) (fork 1204
    (leaf 2496972) (leaf 779278927174049)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2712140) (leaf
    779828682823841)) (fork 1204 (leaf 2811420) (leaf 779828682823841))) (leaf 2989256))) (fork 1156 (fork
    1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 775757054240937)) (fork 1204 (leaf 2550028) (leaf
    775482176329897))) (fork 1188 (fork 1204 (leaf 2020620) (leaf 776306810071209)) (fork 1204 (leaf 2496972)
    (leaf 775482176346281)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2544908) (leaf 2727112)) (fork 1204 (leaf
    2811420) (leaf 2727112))) (leaf 2989256)))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 1987852)
    (fork 1204 (leaf 1971468) (leaf 783676973648257))) (fork 1188 (leaf 2251976) (leaf 2202824))) (fork 1172
    (fork 1188 (leaf 3038408) (fork 1204 (leaf 2811420) (leaf 141579333257673))) (leaf 2989256))) (fork 1156
    (fork 1172 (fork 1188 (leaf 1987852) (fork 1204 (leaf 1971468) (leaf 2464968))) (fork 1188 (fork 1204
    (leaf 2020620) (leaf 774898060798345)) (leaf 2202824))) (fork 1172 (fork 1188 (fork 1204 (leaf 2004236)
    (leaf 1993996)) (fork 1204 (leaf 2811420) (leaf 2464968))) (leaf 2989256))))))))) (fork 1120 (fork 1136
    (fork 1152 (fork 1168 (fork 1184 (fork 1200 (leaf 584768) (fork 1156 (fork 1172 (fork 1188 (fork 1204
    (leaf 1699152) (leaf 775739874372137)) (fork 1204 (leaf 3051916) (leaf 775464996461097))) (fork 1188 (fork
    1204 (leaf 775190118573609) (leaf 776289630202409)) (fork 1204 (leaf 3051852) (leaf 775464996477481))))
    (fork 1172 (fork 1188 (fork 1204 (leaf 2723396) (leaf 775464996051497)) (fork 1204 (leaf 2811420) (leaf
    775464996051497))) (leaf 2723140)))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 2676996) (fork 1204
    (leaf 357341310449185) (leaf 2677316))) (fork 1188 (leaf 2676996) (leaf 2696716))) (fork 1172 (fork 1188
    (fork 1204 (leaf 357341310449185) (leaf 2460996)) (leaf 2543044)) (fork 1188 (leaf 1986892) (leaf
    2543044)))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 774623182875209)) (fork 1204
    (leaf 3051916) (leaf 774623182867017))) (fork 1188 (fork 1204 (leaf 2249100) (leaf 774623182891593)) (leaf
    2493892))) (leaf 2395460)))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 780103561144993)) (leaf 2939396)) (fork 1188 (fork 1204 (leaf 779553805346465) (leaf
    780653316975265)) (fork 1204 (leaf 780378438730401) (leaf 2198852)))) (fork 1172 (fork 1188 (fork 1204
    (leaf 2494860) (leaf 2494796)) (leaf 2695756)) (fork 1188 (fork 1204 (leaf 779553805280929) (leaf
    780378439002785)) (fork 1204 (leaf 780378438730401) (leaf 2198852))))) (fork 1156 (fork 1172 (fork 1188
    (fork 1204 (leaf 1699152) (leaf 776358349646505)) (fork 1204 (leaf 3051916) (leaf 775791413971625))) (fork
    1188 (fork 1204 (leaf 776323989938857) (leaf 780653316975265)) (fork 1204 (leaf 3051852) (leaf
    776341169801897)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2494860) (leaf 2494796)) (fork 1204 (leaf
    2811420) (leaf 2494796))) (fork 1188 (fork 1204 (leaf 776049111704233) (leaf 437605672339969)) (fork 1204
    (leaf 3051852) (leaf 437605672339969)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 2249928)) (fork 1204 (leaf 3039628) (leaf 1975628))) (fork 1188 (fork 1204 (leaf
    783676973687169) (leaf 2249928)) (fork 1204 (leaf 237769446104914) (leaf 2198852)))) (fork 1172 (fork 1188
    (leaf 2169032) (leaf 3039692)) (fork 1188 (leaf 1986892) (leaf 2543044)))) (fork 1156 (fork 1172 (fork
    1188 (fork 1204 (leaf 1699152) (leaf 775722694503049)) (fork 1204 (leaf 3039628) (leaf 1975628))) (fork
    1188 (fork 1204 (leaf 2431176) (leaf 776272450333321)) (fork 1204 (leaf 3051852) (leaf 776272450325129))))
    (leaf 2395460))))) (fork 1168 (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 2676996) (fork
    1204 (leaf 357341310449185) (leaf 2019660))) (fork 1188 (leaf 2985476) (leaf 2985284))) (fork 1172 (fork
    1188 (fork 1204 (leaf 357341310449185) (leaf 2806284)) (leaf 3034564)) (fork 1188 (leaf 2985476) (leaf
    3034564)))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 774623182874953)) (leaf
    2693320)) (leaf 2808008)) (fork 1172 (fork 1188 (fork 1204 (leaf 2550156) (leaf 237769422511954)) (leaf
    2550092)) (leaf 2723140)))) (fork 1200 (leaf 2811404) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 774623182874953)) (leaf 2024780)) (leaf 2808008)) (fork 1172 (fork 1188 (leaf 1994060)
    (fork 1204 (leaf 2811420) (leaf 565441065683081))) (leaf 2723140))))) (fork 1184 (fork 1200 (fork 1156
    (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2806156)) (leaf 2919748)) (fork 1188 (fork 1204
    (leaf 779278927177121) (leaf 779278927178145)) (leaf 2248132))) (fork 1172 (fork 1188 (fork 1204 (leaf
    2494860) (leaf 2494796)) (leaf 2695756)) (fork 1188 (fork 1204 (leaf 779278927110561) (leaf 3050948))
    (leaf 2248132)))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2955464)) (leaf
    2693320)) (fork 1188 (fork 1204 (leaf 775207298442409) (leaf 776306810071209)) (leaf 2985284))) (fork 1172
    (fork 1188 (fork 1204 (leaf 2550156) (leaf 2494796)) (leaf 2550092)) (fork 1188 (fork 1204 (leaf 2010444)
    (leaf 776306809940137)) (leaf 3034564))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 2811276)) (leaf 2024780)) (fork 1188 (fork 1204 (leaf 783676973687169) (leaf 2249928))
    (leaf 2811212))) (fork 1172 (fork 1188 (leaf 1994060) (fork 1204 (leaf 2811420) (leaf 2695628))) (fork
    1188 (leaf 1994060) (fork 1204 (leaf 565441065683081) (leaf 2198852))))) (fork 1156 (fork 1172 (fork 1188
    (fork 1204 (leaf 1699152) (leaf 2955464)) (leaf 2024780)) (fork 1188 (fork 1204 (leaf 2431176) (leaf
    774898060798345)) (leaf 2024780))) (fork 1172 (fork 1188 (leaf 1994060) (fork 1204 (leaf 2811420) (leaf
    1970508))) (leaf 2430152))))))) (leaf 1937740)) (fork 1136 (fork 1152 (fork 1168 (fork 1184 (fork 1200
    (leaf 584768) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 775739874372137)) (fork
    1204 (leaf 3053068) (leaf 775464996461097))) (fork 1188 (fork 1204 (leaf 2183564) (leaf 776289630202409))
    (fork 1204 (leaf 2435532) (leaf 775464996477481)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2189708) (leaf
    422779461945929)) (fork 1204 (leaf 2811420) (leaf 422779461945929))) (fork 1188 (fork 1204 (leaf 2723396)
    (leaf 422779445234249)) (fork 1204 (leaf 3052044) (leaf 422779445496393)))))) (fork 1200 (fork 1156 (fork
    1172 (fork 1188 (leaf 2707852) (fork 1204 (leaf 502201978683777) (leaf 2713100))) (fork 1188 (leaf
    2676996) (leaf 2696716))) (fork 1172 (fork 1188 (leaf 1140936) (fork 1204 (leaf 2811420) (leaf
    286697700568481))) (fork 1188 (leaf 2672900) (fork 1204 (leaf 1207496) (leaf 422779445496393))))) (fork
    1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 774623182875209)) (fork 1204 (leaf 3053068)
    (leaf 774623182867017))) (fork 1188 (fork 1204 (leaf 2249100) (leaf 774623182891593)) (fork 1204 (leaf
    1223880) (leaf 774623182883401)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2189708) (leaf 422779461945929))
    (fork 1204 (leaf 2811420) (leaf 422779461945929))) (fork 1188 (fork 1204 (leaf 1141960) (leaf
    422779445234249)) (fork 1204 (leaf 3052044) (leaf 422779445496393))))))) (fork 1184 (fork 1200 (fork 1156
    (fork 1172 (leaf 1139912) (fork 1188 (fork 1204 (leaf 779553805346465) (leaf 780653316975265)) (fork 1204
    (leaf 779278927167905) (leaf 780653316967073)))) (fork 1172 (leaf 2940420) (fork 1188 (fork 1204 (leaf
    502201997033857) (leaf 422779444972105)) (fork 1204 (leaf 221826531823489) (leaf 422779445496393)))))
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 776358349646505)) (fork 1204 (leaf
    3051916) (leaf 775791413971625))) (fork 1188 (fork 1204 (leaf 776323989938857) (leaf 780653316975265))
    (fork 1204 (leaf 2435532) (leaf 776341169801897)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2494860) (leaf
    2957772)) (fork 1204 (leaf 2811420) (leaf 2957772))) (fork 1188 (fork 1204 (leaf 502201997033857) (leaf
    422779445234249)) (fork 1204 (leaf 2435532) (leaf 422779445496393)))))) (fork 1200 (fork 1156 (fork 1172
    (fork 1188 (leaf 2707852) (fork 1204 (leaf 3039628) (leaf 2712972))) (fork 1188 (fork 1204 (leaf
    783676973687169) (leaf 2250952)) (fork 1204 (leaf 783676973678977) (leaf 783676973681025)))) (fork 1172
    (fork 1188 (leaf 1140936) (leaf 3039692)) (fork 1188 (fork 1204 (leaf 141579351409097) (leaf 2250952))
    (fork 1204 (leaf 141579351345609) (leaf 422779445496393))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204
    (leaf 1699152) (leaf 775722694503049)) (fork 1204 (leaf 3039628) (leaf 775722694494857))) (fork 1188 (fork
    1204 (leaf 776272450331273) (leaf 776272450333321)) (fork 1204 (leaf 774898060525961) (leaf
    776272450325129)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2969996) (leaf 2957772)) (leaf 3039692)) (fork
    1188 (fork 1204 (leaf 141579351409097) (leaf 422779445234249)) (fork 1204 (leaf 71519861798137) (leaf
    422779445496393)))))))) (fork 1168 (fork 1184 (fork 1200 (fork 1156 (leaf 2148612) (fork 1172 (fork 1188
    (fork 1204 (leaf 352410700183881) (leaf 2806284)) (fork 1204 (leaf 2811420) (leaf 1238216))) (fork 1188
    (leaf 2985476) (fork 1204 (leaf 422779444447817) (leaf 422779445496393))))) (fork 1156 (fork 1172 (fork
    1188 (fork 1204 (leaf 1699152) (leaf 774623182874953)) (fork 1204 (leaf 2445708) (leaf 141579363174857)))
    (leaf 2808008)) (fork 1172 (fork 1188 (fork 1204 (leaf 2550156) (leaf 141579363142089)) (fork 1204 (leaf
    2811420) (leaf 141579363142089))) (fork 1188 (fork 1204 (leaf 2190732) (leaf 422779445234249)) (fork 1204
    (leaf 2550220) (leaf 422779445496393)))))) (fork 1200 (leaf 2811404) (fork 1156 (fork 1172 (fork 1188
    (fork 1204 (leaf 1699152) (leaf 774623182874953)) (fork 1204 (leaf 141579365827017) (leaf
    141579363174857))) (leaf 2808008)) (fork 1172 (fork 1188 (fork 1204 (leaf 2189708) (leaf 141579363142089))
    (fork 1204 (leaf 2811420) (leaf 141579363142089))) (fork 1188 (fork 1204 (leaf 2256268) (leaf
    422779445234249)) (fork 1204 (leaf 2173388) (leaf 422779445496393))))))) (fork 1184 (fork 1200 (fork 1156
    (fork 1172 (leaf 1139912) (fork 1188 (fork 1204 (leaf 779278927177121) (leaf 779278927178145)) (fork 1204
    (leaf 779278927167905) (leaf 779278927169953)))) (fork 1172 (leaf 1189064) (fork 1188 (fork 1204 (leaf
    502201997033857) (leaf 422779444972105)) (fork 1204 (leaf 221826531823489) (leaf 422779445496393)))))
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 776306810038441)) (fork 1204 (leaf
    2445708) (leaf 142403980118729))) (fork 1188 (fork 1204 (leaf 775207298442409) (leaf 776306810071209))
    (fork 1204 (leaf 2435532) (leaf 775482176346281)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2550156) (leaf
    142403980118729)) (fork 1204 (leaf 2811420) (leaf 142403980118729))) (fork 1188 (fork 1204 (leaf
    502201997033857) (leaf 142953735965385)) (fork 1204 (leaf 2550220) (leaf 422779445496393)))))) (fork 1200
    (fork 1156 (fork 1172 (fork 1188 (leaf 2707852) (fork 1204 (leaf 2711948) (leaf 2811276))) (fork 1188
    (fork 1204 (leaf 783676973687169) (leaf 2250952)) (fork 1204 (leaf 783676973678977) (leaf
    783676973681025)))) (fork 1172 (fork 1188 (fork 1204 (leaf 142403979332297) (leaf 2811340)) (fork 1204
    (leaf 2811420) (leaf 2695628))) (fork 1188 (fork 1204 (leaf 141579351409097) (leaf 2811340)) (fork 1204
    (leaf 141579351345609) (leaf 422779445496393))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 142403980380873)) (fork 1204 (leaf 142403980380873) (leaf 142403980380873))) (fork 1188
    (fork 1204 (leaf 142403980380873) (leaf 142403980380873)) (fork 1204 (leaf 142403980380873) (leaf
    142403980380873)))) (fork 1172 (fork 1188 (fork 1204 (leaf 142403980380873) (leaf 142403980380873)) (fork
    1204 (leaf 2811420) (leaf 142403980380873))) (fork 1188 (fork 1204 (leaf 142403980380873) (leaf
    142403980380873)) (fork 1204 (leaf 142403980380873) (leaf 422779445496393))))))))) (fork 1152 (fork 1168
    (fork 1184 (fork 1200 (leaf 584768) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    775739874372137)) (leaf 1486024)) (fork 1188 (fork 1204 (leaf 1158344) (leaf 776289630202409)) (leaf
    1155272))) (fork 1172 (fork 1188 (fork 1204 (leaf 774623182808649) (leaf 3054028)) (leaf 3054092)) (fork
    1188 (leaf 2169292) (leaf 2935108))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 2713100)) (leaf 2693644)) (leaf 2672964)) (fork 1172 (fork 1188 (leaf 2724364) (fork 1204
    (leaf 2811420) (leaf 3037644))) (leaf 2672964))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 774623182875209)) (leaf 1486024)) (fork 1188 (fork 1204 (leaf 1158344) (leaf
    774623182891593)) (fork 1204 (leaf 1223880) (leaf 141579354819017)))) (fork 1172 (fork 1188 (fork 1204
    (leaf 774623182808649) (leaf 3054028)) (leaf 3054092)) (fork 1188 (leaf 2169292) (fork 1204 (leaf 3052044)
    (leaf 141579354753481))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 1156296)) (fork 1204 (leaf 779278927135137) (leaf 2693708))) (fork 1188 (fork 1204 (leaf
    779553805346465) (leaf 780653316975265)) (fork 1204 (leaf 2496972) (leaf 2693580)))) (leaf 2410820)) (fork
    1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 776358349646505)) (fork 1204 (leaf 2451916)
    (leaf 775791413971625))) (fork 1188 (fork 1204 (leaf 776323989938857) (leaf 780653316975265)) (fork 1204
    (leaf 2496972) (leaf 776341169801897)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2974156) (leaf 3054028))
    (fork 1204 (leaf 2811420) (leaf 3054028))) (fork 1188 (fork 1204 (leaf 493423083880841) (leaf
    424428712675337)) (fork 1204 (leaf 2496972) (leaf 424428712675337)))))) (fork 1200 (fork 1156 (fork 1172
    (fork 1188 (fork 1204 (leaf 1699152) (leaf 2713036)) (fork 1204 (leaf 141579351425481) (leaf 2693580)))
    (fork 1188 (fork 1204 (leaf 783951851595393) (leaf 783676973689217)) (fork 1204 (leaf 141579351474633)
    (leaf 2693580)))) (fork 1172 (fork 1188 (leaf 1157320) (leaf 3039692)) (fork 1188 (leaf 1157320) (leaf
    2205896)))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 71519861994745)) (fork 1204
    (leaf 71519861994745) (leaf 71519861994745))) (fork 1188 (fork 1204 (leaf 775172938704521) (leaf
    776272450333321)) (fork 1204 (leaf 71519861994745) (leaf 71519861994745)))) (fork 1172 (fork 1188 (fork
    1204 (leaf 2974156) (leaf 3054028)) (leaf 3039692)) (fork 1188 (fork 1204 (leaf 71519861994745) (leaf
    71519861994745)) (fork 1204 (leaf 71519861994745) (leaf 71519861994745)))))))) (fork 1168 (fork 1184 (fork
    1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 1238216)) (leaf 2693644)) (leaf
    3001860)) (fork 1172 (fork 1188 (leaf 2724364) (fork 1204 (leaf 2811420) (leaf 1238216))) (fork 1188 (leaf
    2724364) (fork 1204 (leaf 2546124) (leaf 2148676))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 141579363183049)) (leaf 1155272)) (fork 1188 (fork 1204 (leaf 2190796) (leaf
    774623182891337)) (leaf 1155272))) (fork 1172 (fork 1188 (fork 1204 (leaf 141579363116489) (leaf
    141579363142089)) (leaf 2728136)) (fork 1188 (leaf 2169292) (leaf 2728136))))) (fork 1200 (leaf 2811404)
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 141579363183049)) (fork 1204 (leaf
    141579363120585) (leaf 141579363174857))) (fork 1188 (fork 1204 (leaf 2190796) (leaf 774623182891337))
    (leaf 2256332))) (fork 1172 (fork 1188 (fork 1204 (leaf 141579363116489) (leaf 141579363142089)) (fork
    1204 (leaf 2811420) (leaf 141579363142089))) (fork 1188 (leaf 2169292) (fork 1204 (leaf 2173388) (leaf
    141579363142089))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 1156296)) (fork 1204 (leaf 779278927135137) (leaf 2693708))) (fork 1188 (fork 1204 (leaf
    779278927177121) (leaf 779278927178145)) (fork 1204 (leaf 2496972) (leaf 2693580)))) (fork 1172 (leaf
    1189064) (fork 1188 (fork 1204 (leaf 2724428) (leaf 141579343022537)) (fork 1204 (leaf 2728524) (leaf
    141579342957001))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 142403980126921))
    (fork 1204 (leaf 2451916) (leaf 142403980126921))) (fork 1188 (fork 1204 (leaf 775207298442409) (leaf
    776306810071209)) (fork 1204 (leaf 2496972) (leaf 775482176346281)))) (fork 1172 (fork 1188 (fork 1204
    (leaf 142403980126921) (leaf 142403980126921)) (fork 1204 (leaf 2811420) (leaf 142403980126921))) (fork
    1188 (fork 1204 (leaf 493423083880841) (leaf 141579346430409)) (fork 1204 (leaf 2550220) (leaf
    141579346430409)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    2713036)) (fork 1204 (leaf 141579351425481) (leaf 2693580))) (fork 1188 (fork 1204 (leaf 141579351487945)
    (leaf 783676973689217)) (fork 1204 (leaf 141579351474633) (leaf 2693580)))) (fork 1172 (fork 1188 (fork
    1204 (leaf 141579351359945) (leaf 2811340)) (fork 1204 (leaf 2811420) (leaf 2695628))) (fork 1188 (fork
    1204 (leaf 141579351409097) (leaf 2811340)) (fork 1204 (leaf 141579351345609) (leaf 141579351345609)))))
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 71519862519033)) (fork 1204 (leaf
    71519862519033) (leaf 71519862519033))) (fork 1188 (fork 1204 (leaf 71519862519033) (leaf 71519862519033))
    (fork 1204 (leaf 71519862519033) (leaf 71519862519033)))) (fork 1172 (fork 1188 (fork 1204 (leaf
    71519862519033) (leaf 71519862519033)) (fork 1204 (leaf 2811420) (leaf 71519862519033))) (fork 1188 (fork
    1204 (leaf 71519862519033) (leaf 71519862519033)) (fork 1204 (leaf 71519862519033) (leaf
    71519862519033)))))))))))) (fork 1104 (fork 1120 (fork 1136 (fork 1152 (fork 1168 (fork 1184 (fork 1200
    (leaf 584768) (fork 1156 (fork 1172 (leaf 2706820) (fork 1188 (fork 1204 (leaf 775190118573609) (leaf
    776289630202409)) (fork 1204 (leaf 775190118569513) (leaf 775464996477481)))) (fork 1172 (leaf 2941380)
    (fork 1188 (fork 1204 (leaf 775190118508073) (leaf 427984945601185)) (fork 1204 (leaf 282883787169321)
    (leaf 427984945863329)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    788624775977473)) (fork 1204 (leaf 2542980) (leaf 788624775977473))) (leaf 2158020)) (fork 1172 (fork 1188
    (fork 1204 (leaf 3038604) (leaf 436781055007233)) (fork 1204 (leaf 2811420) (leaf 436781055007233))) (fork
    1188 (fork 1204 (leaf 2745868) (leaf 427984945601185)) (fork 1204 (leaf 428534706325537) (leaf
    427984945863329))))) (fork 1156 (fork 1172 (leaf 2805124) (fork 1188 (fork 1204 (leaf 2252172) (leaf
    774623182891593)) (fork 1204 (leaf 2444676) (leaf 774623182887497)))) (fork 1172 (leaf 2395396) (fork 1188
    (fork 1204 (leaf 2252172) (leaf 427984945601185)) (fork 1204 (leaf 282041973513801) (leaf
    427984945863329))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 780103561144993)) (fork 1204 (leaf 2744908) (leaf 779828683233953))) (fork 1188 (fork 1204 (leaf
    2182532) (leaf 780653316975265)) (fork 1204 (leaf 2419140) (leaf 779828683250337)))) (fork 1172 (fork 1188
    (fork 1204 (leaf 1696076) (leaf 427984962312865)) (fork 1204 (leaf 2811420) (leaf 427984962312865))) (fork
    1188 (fork 1204 (leaf 2182532) (leaf 427984945601185)) (fork 1204 (leaf 2419140) (leaf
    427984945863329))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 776358349646505))
    (fork 1204 (leaf 3006796) (leaf 775791413971625))) (fork 1188 (fork 1204 (leaf 776323989938857) (leaf
    780653316975265)) (fork 1204 (leaf 775190118569513) (leaf 776341169801897)))) (fork 1172 (fork 1188 (fork
    1204 (leaf 2484556) (leaf 427984962312865)) (fork 1204 (leaf 2811420) (leaf 427984962312865))) (fork 1188
    (fork 1204 (leaf 776049111704233) (leaf 427984945601185)) (fork 1204 (leaf 282883787169321) (leaf
    427984945863329)))))) (fork 1200 (fork 1156 (leaf 2133252) (fork 1172 (fork 1188 (fork 1204 (leaf 3039500)
    (leaf 432383008496257)) (fork 1204 (leaf 2811420) (leaf 432383008496257))) (fork 1188 (fork 1204 (leaf
    2745612) (leaf 427984945601185)) (fork 1204 (leaf 3039564) (leaf 427984945863329))))) (fork 1156 (fork
    1172 (leaf 2395396) (fork 1188 (fork 1204 (leaf 1697100) (leaf 776272450333321)) (fork 1204 (leaf 2444676)
    (leaf 775447816608393)))) (fork 1172 (leaf 2395396) (fork 1188 (fork 1204 (leaf 427435182447009) (leaf
    427984945601185)) (fork 1204 (leaf 3039564) (leaf 427984945863329)))))))) (fork 1168 (fork 1184 (fork 1200
    (fork 1156 (fork 1172 (fork 1188 (leaf 1699148) (fork 1204 (leaf 2547084) (leaf 2809356))) (fork 1188
    (fork 1204 (leaf 780378438737953) (leaf 2680260)) (fork 1204 (leaf 287797229489185) (leaf
    283433526210089)))) (fork 1172 (fork 1188 (leaf 2968964) (fork 1204 (leaf 2811420) (leaf
    296043555102209))) (fork 1188 (fork 1204 (leaf 780378438737953) (leaf 2680260)) (fork 1204 (leaf
    287797229489185) (leaf 427984945863329))))) (fork 1156 (fork 1172 (leaf 2706820) (fork 1188 (leaf 2806984)
    (fork 1204 (leaf 141579363065289) (leaf 774623182887241)))) (fork 1172 (fork 1188 (leaf 2968964) (leaf
    2550092)) (fork 1188 (leaf 2806984) (fork 1204 (leaf 141579363065289) (leaf 427984945863329)))))) (fork
    1200 (leaf 2811404) (fork 1156 (fork 1172 (leaf 2706820) (fork 1188 (leaf 2806984) (fork 1204 (leaf
    1762636) (leaf 774623182887241)))) (fork 1172 (fork 1188 (leaf 2544840) (fork 1204 (leaf 2811420) (leaf
    2543816))) (fork 1188 (leaf 2544840) (fork 1204 (leaf 141579363065289) (leaf 427984945863329))))))) (fork
    1184 (fork 1200 (fork 1156 (fork 1172 (leaf 3050884) (fork 1188 (fork 1204 (leaf 2248068) (leaf
    779278927178145)) (fork 1204 (leaf 2919684) (leaf 779278927174049)))) (fork 1172 (fork 1188 (leaf 2968964)
    (fork 1204 (leaf 2811420) (leaf 221276775963521))) (fork 1188 (fork 1204 (leaf 2248068) (leaf
    427984945339041)) (fork 1204 (leaf 2919684) (leaf 427984945863329))))) (fork 1156 (fork 1172 (fork 1188
    (leaf 1699148) (fork 1204 (leaf 2550028) (leaf 427435202107809))) (fork 1188 (fork 1204 (leaf 2919684)
    (leaf 776306810071209)) (fork 1204 (leaf 2919684) (leaf 776306810063017)))) (fork 1172 (fork 1188 (leaf
    2968964) (leaf 2550092)) (fork 1188 (fork 1204 (leaf 2919684) (leaf 427984945339041)) (fork 1204 (leaf
    2919684) (leaf 427984945863329)))))) (fork 1200 (fork 1156 (leaf 2133252) (fork 1172 (fork 1188 (fork 1204
    (leaf 1696076) (leaf 1731916)) (fork 1204 (leaf 2811420) (leaf 141579351268809))) (fork 1188 (fork 1204
    (leaf 2811148) (leaf 427984945339041)) (fork 1204 (leaf 3035336) (leaf 427984945863329))))) (fork 1156
    (fork 1172 (fork 1188 (leaf 1699148) (fork 1204 (leaf 1698124) (leaf 141579342880201))) (fork 1188 (fork
    1204 (leaf 1697100) (leaf 774898060798345)) (fork 1204 (leaf 1762636) (leaf 774898060794249)))) (fork 1172
    (fork 1188 (fork 1204 (leaf 1696076) (leaf 1731916)) (fork 1204 (leaf 2811420) (leaf 141579351268809)))
    (fork 1188 (fork 1204 (leaf 141579354676681) (leaf 427984945339041)) (fork 1204 (leaf 141579363065289)
    (leaf 427984945863329))))))))) (fork 1152 (fork 1168 (fork 1184 (fork 1200 (leaf 584768) (fork 1156 (fork
    1172 (leaf 1699016) (fork 1188 (fork 1204 (leaf 775190118573609) (leaf 776289630202409)) (fork 1204 (leaf
    774623182886473) (leaf 776289630194217)))) (fork 1172 (leaf 2941380) (fork 1188 (fork 1204 (leaf
    493148206241097) (leaf 427435189787041)) (fork 1204 (leaf 282041973513801) (leaf 427435190049185))))))
    (fork 1200 (fork 1156 (leaf 2673028) (fork 1172 (fork 1188 (fork 1204 (leaf 361464490113409) (leaf
    2729484)) (fork 1204 (leaf 2811420) (leaf 1731784))) (fork 1188 (leaf 2157956) (fork 1204 (leaf
    427435189000609) (leaf 427435190049185))))) (fork 1156 (fork 1172 (leaf 1699016) (fork 1188 (fork 1204
    (leaf 774623182890569) (leaf 774623182891593)) (fork 1204 (leaf 774623182886473) (leaf 774623182887497))))
    (fork 1172 (leaf 1748168) (fork 1188 (fork 1204 (leaf 493148206241097) (leaf 427435189787041)) (fork 1204
    (leaf 282041973513801) (leaf 427435190049185))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188
    (fork 1204 (leaf 1699152) (leaf 780103561144993)) (fork 1204 (leaf 2496780) (leaf 779828683233953))) (fork
    1188 (fork 1204 (leaf 2742540) (leaf 780653316975265)) (fork 1204 (leaf 2990412) (leaf 779828683250337))))
    (fork 1172 (fork 1188 (fork 1204 (leaf 2744588) (leaf 221276775963521)) (fork 1204 (leaf 2811420) (leaf
    221276775963521))) (fork 1188 (fork 1204 (leaf 2419076) (leaf 427435189787041)) (fork 1204 (leaf 2728524)
    (leaf 427435190049185))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    776358349646505)) (fork 1204 (leaf 2496780) (leaf 775791413971625))) (fork 1188 (fork 1204 (leaf
    776323989938857) (leaf 780653316975265)) (fork 1204 (leaf 2990412) (leaf 776341169801897)))) (fork 1172
    (fork 1188 (fork 1204 (leaf 3053836) (leaf 2468172)) (fork 1204 (leaf 2811420) (leaf 2468172))) (fork 1188
    (fork 1204 (leaf 493148206241097) (leaf 427435189787041)) (fork 1204 (leaf 2990412) (leaf
    427435190049185)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    783676973656449)) (fork 1204 (leaf 3006796) (leaf 784226729466497))) (leaf 2248904)) (fork 1172 (fork 1188
    (fork 1204 (leaf 3039500) (leaf 141579351268809)) (fork 1204 (leaf 2811420) (leaf 141579351268809))) (fork
    1188 (fork 1204 (leaf 2745612) (leaf 427435189787041)) (fork 1204 (leaf 3039564) (leaf
    427435190049185))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 776272450300553))
    (fork 1204 (leaf 3006796) (leaf 775447816313481))) (fork 1188 (fork 1204 (leaf 775172938704521) (leaf
    776272450333321)) (fork 1204 (leaf 2990412) (leaf 775447816608393)))) (fork 1172 (fork 1188 (fork 1204
    (leaf 3039500) (leaf 72069617765625)) (fork 1204 (leaf 2811420) (leaf 72069617765625))) (fork 1188 (fork
    1204 (leaf 493148206241097) (leaf 72619373595897)) (fork 1204 (leaf 3039564) (leaf 427435190049185))))))))
    (fork 1168 (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 2218252) (fork 1204 (leaf
    493148188677449) (leaf 2809356))) (fork 1188 (leaf 2675076) (leaf 2808332))) (fork 1172 (fork 1188 (leaf
    1695944) (fork 1204 (leaf 2811420) (leaf 282041955954249))) (fork 1188 (leaf 2148740) (fork 1204 (leaf
    1762504) (leaf 427435190049185))))) (fork 1156 (fork 1172 (fork 1188 (leaf 2218252) (fork 1204 (leaf
    2550028) (leaf 2223372))) (fork 1188 (fork 1204 (leaf 774623182890313) (leaf 2805960)) (fork 1204 (leaf
    774623182886217) (leaf 774623182887241)))) (fork 1172 (fork 1188 (leaf 1695944) (leaf 2550092)) (fork 1188
    (fork 1204 (leaf 141579363259849) (leaf 2805960)) (fork 1204 (leaf 141579363065289) (leaf
    427435190049185)))))) (fork 1200 (leaf 2811404) (fork 1156 (fork 1172 (fork 1188 (leaf 2218252) (fork 1204
    (leaf 2222348) (leaf 2256140))) (fork 1188 (fork 1204 (leaf 774623182890313) (leaf 2805960)) (fork 1204
    (leaf 774623182886217) (leaf 774623182887241)))) (fork 1172 (fork 1188 (fork 1204 (leaf 72069616192761)
    (leaf 2256204)) (fork 1204 (leaf 2811420) (leaf 2206028))) (fork 1188 (fork 1204 (leaf 141579363259849)
    (leaf 2256204)) (fork 1204 (leaf 141579363065289) (leaf 427435190049185))))))) (fork 1184 (fork 1200 (fork
    1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 779278927161761)) (fork 1204 (leaf 2496780)
    (leaf 779278927141281))) (fork 1188 (fork 1204 (leaf 2808076) (leaf 779278927178145)) (fork 1204 (leaf
    1713352) (leaf 779278927174049)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2744588) (leaf 221276775963521))
    (fork 1204 (leaf 2811420) (leaf 221276775963521))) (fork 1188 (fork 1204 (leaf 1696968) (leaf
    427435189524897)) (fork 1204 (leaf 2728524) (leaf 427435190049185))))) (fork 1156 (fork 1172 (fork 1188
    (fork 1204 (leaf 1699152) (leaf 775757054240937)) (fork 1204 (leaf 2550028) (leaf 775757054232745))) (fork
    1188 (fork 1204 (leaf 776306810069161) (leaf 776306810071209)) (fork 1204 (leaf 774898060793225) (leaf
    776306810063017)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2484556) (leaf 2468172)) (leaf 2550092)) (fork
    1188 (fork 1204 (leaf 141579363259849) (leaf 427435189524897)) (fork 1204 (leaf 141854224197321) (leaf
    427435190049185)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    783676973656449)) (fork 1204 (leaf 141579345696201) (leaf 141579351432649))) (leaf 2248904)) (fork 1172
    (fork 1188 (fork 1204 (leaf 2744588) (leaf 141579351268809)) (fork 1204 (leaf 2811420) (leaf
    141579351268809))) (fork 1188 (fork 1204 (leaf 2811148) (leaf 427435189524897)) (fork 1204 (leaf 2728268)
    (leaf 427435190049185))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    72069618289913)) (fork 1204 (leaf 72069618289913) (leaf 72069618289913))) (fork 1188 (fork 1204 (leaf
    72069618289913) (leaf 72069618289913)) (fork 1204 (leaf 72069618289913) (leaf 72069618289913)))) (fork
    1172 (fork 1188 (fork 1204 (leaf 72069618289913) (leaf 72069618289913)) (fork 1204 (leaf 2811420) (leaf
    72069618289913))) (fork 1188 (fork 1204 (leaf 72069618289913) (leaf 72069618289913)) (fork 1204 (leaf
    72069618289913) (leaf 427435190049185)))))))))) (fork 1136 (fork 1152 (fork 1168 (fork 1184 (fork 1200
    (leaf 584768) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 776289630169641)) (fork
    1204 (leaf 3053068) (leaf 775464996182569))) (fork 1188 (fork 1204 (leaf 776289630200361) (leaf
    776289630202409)) (fork 1204 (leaf 282883787169321) (leaf 775464996477481)))) (fork 1172 (fork 1188 (fork
    1204 (leaf 2189708) (leaf 423621275540009)) (fork 1204 (leaf 2811420) (leaf 423621275540009))) (fork 1188
    (fork 1204 (leaf 776014751965737) (leaf 424497432152745)) (fork 1204 (leaf 282883787169321) (leaf
    427984945863329)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    2713100)) (fork 1204 (leaf 3036428) (leaf 2713100))) (fork 1188 (fork 1204 (leaf 2745868) (leaf
    788624776010241)) (fork 1204 (leaf 296593322511873) (leaf 788624776010241)))) (fork 1172 (fork 1188 (fork
    1204 (leaf 3038604) (leaf 436781055007233)) (fork 1204 (leaf 2811420) (leaf 436781055007233))) (fork 1188
    (fork 1204 (leaf 2745868) (leaf 424497432152745)) (fork 1204 (leaf 296593322511873) (leaf
    427984945863329))))) (fork 1156 (fork 1172 (leaf 2805124) (fork 1188 (fork 1204 (leaf 2252172) (leaf
    774623182891593)) (fork 1204 (leaf 282041973579337) (leaf 774623182887497)))) (fork 1172 (fork 1188 (fork
    1204 (leaf 2189708) (leaf 422779461950025)) (fork 1204 (leaf 2811420) (leaf 422779461950025))) (fork 1188
    (fork 1204 (leaf 2252172) (leaf 424497432152745)) (fork 1204 (leaf 282041973579337) (leaf
    427984945863329))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 780653316942497)) (fork 1204 (leaf 2711948) (leaf 779828682955425))) (fork 1188 (fork 1204 (leaf
    780653316973217) (leaf 780653316975265)) (fork 1204 (leaf 287247473942177) (leaf 779828683250337)))) (fork
    1172 (fork 1188 (fork 1204 (leaf 2712140) (leaf 427984962312865)) (fork 1204 (leaf 2811420) (leaf
    427984962312865))) (fork 1188 (fork 1204 (leaf 780378438738593) (leaf 424497432152745)) (fork 1204 (leaf
    287247473942177) (leaf 427984945863329))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 776358349646505)) (fork 1204 (leaf 287247470812833) (leaf 775791413971625))) (fork 1188 (fork 1204
    (leaf 776323989938857) (leaf 780653316975265)) (fork 1204 (leaf 283485082324649) (leaf 776341169801897))))
    (fork 1172 (fork 1188 (fork 1204 (leaf 287247470812833) (leaf 424222570957481)) (fork 1204 (leaf 2811420)
    (leaf 424222570957481))) (fork 1188 (fork 1204 (leaf 776049111704233) (leaf 424497432152745)) (fork 1204
    (leaf 283485082324649) (leaf 427984945863329)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204
    (leaf 1699152) (leaf 2712972)) (fork 1204 (leaf 3039628) (leaf 2712972))) (fork 1188 (fork 1204 (leaf
    2745612) (leaf 783676973689217)) (fork 1204 (leaf 292195276000897) (leaf 784226729499265)))) (fork 1172
    (fork 1188 (fork 1204 (leaf 3039500) (leaf 432383008496257)) (fork 1204 (leaf 2811420) (leaf
    432383008496257))) (fork 1188 (fork 1204 (leaf 2745612) (leaf 424497432152745)) (fork 1204 (leaf
    292195276000897) (leaf 427984945863329))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 776272450300553)) (fork 1204 (leaf 3039628) (leaf 775447816313481))) (fork 1188 (fork 1204 (leaf
    776272450331273) (leaf 776272450333321)) (fork 1204 (leaf 282866607300233) (leaf 775447816608393)))) (fork
    1172 (fork 1188 (fork 1204 (leaf 3039500) (leaf 423604095670921)) (fork 1204 (leaf 2811420) (leaf
    423604095670921))) (fork 1188 (fork 1204 (leaf 775997572096649) (leaf 424497432152745)) (fork 1204 (leaf
    282866607300233) (leaf 427984945863329)))))))) (fork 1168 (fork 1184 (fork 1200 (fork 1156 (fork 1172
    (fork 1188 (fork 1204 (leaf 1699152) (leaf 2809356)) (fork 1204 (leaf 2547084) (leaf 2809356))) (fork 1188
    (fork 1204 (leaf 2807308) (leaf 779828682987553)) (fork 1204 (leaf 437330799348225) (leaf
    779828682987553)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2544908) (leaf 296043555102209)) (fork 1204
    (leaf 2811420) (leaf 296043555102209))) (fork 1188 (fork 1204 (leaf 2807308) (leaf 424497432152745)) (fork
    1204 (leaf 437330799348225) (leaf 427984945863329))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 2223372)) (fork 1204 (leaf 2550028) (leaf 2223372))) (fork 1188 (fork 1204 (leaf 2190732)
    (leaf 774623182891337)) (fork 1204 (leaf 141579363130825) (leaf 775464996214825)))) (fork 1172 (fork 1188
    (fork 1204 (leaf 2550156) (leaf 141579363146185)) (fork 1204 (leaf 2811420) (leaf 141579363146185))) (fork
    1188 (fork 1204 (leaf 2190732) (leaf 424497432152745)) (fork 1204 (leaf 141579363130825) (leaf
    427984945863329)))))) (fork 1200 (leaf 2811404) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 2256140)) (fork 1204 (leaf 2222348) (leaf 2256140))) (fork 1188 (fork 1204 (leaf 2256268) (leaf
    774623182891337)) (fork 1204 (leaf 141579363130825) (leaf 774623182887241)))) (fork 1172 (fork 1188 (fork
    1204 (leaf 2189708) (leaf 141579363146185)) (fork 1204 (leaf 2811420) (leaf 141579363146185))) (fork 1188
    (fork 1204 (leaf 2256268) (leaf 424497432152745)) (fork 1204 (leaf 141579363130825) (leaf
    427984945863329))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (leaf 3050884) (fork 1188 (fork 1204
    (leaf 2807052) (leaf 779278927178145)) (fork 1204 (leaf 221826531823489) (leaf 779278927174049)))) (fork
    1172 (fork 1188 (fork 1204 (leaf 2712140) (leaf 221276775963521)) (fork 1204 (leaf 2811420) (leaf
    221276775963521))) (fork 1188 (fork 1204 (leaf 2807052) (leaf 424497432152745)) (fork 1204 (leaf
    221826531823489) (leaf 427984945863329))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 776306810038441)) (fork 1204 (leaf 2550028) (leaf 775482176051369))) (fork 1188 (fork 1204 (leaf
    776306810069161) (leaf 776306810071209)) (fork 1204 (leaf 142129102166729) (leaf 775482176346281)))) (fork
    1172 (fork 1188 (fork 1204 (leaf 2550156) (leaf 142129102166729)) (fork 1204 (leaf 2811420) (leaf
    142129102166729))) (fork 1188 (fork 1204 (leaf 776031931834537) (leaf 424497432152745)) (fork 1204 (leaf
    142129102166729) (leaf 427984945863329)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 2811276)) (fork 1204 (leaf 2711948) (leaf 2811276))) (fork 1188 (fork 1204 (leaf 2811148)
    (leaf 783676973689217)) (fork 1204 (leaf 141579351345609) (leaf 783676973685121)))) (fork 1172 (fork 1188
    (fork 1204 (leaf 2744588) (leaf 141579351268809)) (fork 1204 (leaf 2811420) (leaf 141579351268809))) (fork
    1188 (fork 1204 (leaf 2811148) (leaf 424497432152745)) (fork 1204 (leaf 141579351345609) (leaf
    427984945863329))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 142129102428873))
    (fork 1204 (leaf 142129102428873) (leaf 142129102428873))) (fork 1188 (fork 1204 (leaf 142129102428873)
    (leaf 142129102428873)) (fork 1204 (leaf 142129102428873) (leaf 142129102428873)))) (fork 1172 (fork 1188
    (fork 1204 (leaf 142129102428873) (leaf 142129102428873)) (fork 1204 (leaf 2811420) (leaf
    142129102428873))) (fork 1188 (fork 1204 (leaf 142129102428873) (leaf 142129102428873)) (fork 1204 (leaf
    142129102428873) (leaf 427984945863329))))))))) (fork 1152 (fork 1168 (fork 1184 (fork 1200 (leaf 584768)
    (fork 1156 (fork 1172 (leaf 1699016) (fork 1188 (fork 1204 (leaf 776289630200361) (leaf 776289630202409))
    (fork 1204 (leaf 774623182886473) (leaf 776289630194217)))) (fork 1172 (leaf 1748168) (fork 1188 (fork
    1204 (leaf 493148206241097) (leaf 423638438434985)) (fork 1204 (leaf 282041973579337) (leaf
    423638438959273)))))) (fork 1200 (fork 1156 (leaf 2673028) (fork 1172 (fork 1188 (fork 1204 (leaf
    361464490113409) (leaf 2729484)) (fork 1204 (leaf 2811420) (leaf 1731784))) (fork 1188 (leaf 2157956)
    (fork 1204 (leaf 423638437910697) (leaf 423638438959273))))) (fork 1156 (fork 1172 (leaf 1699016) (fork
    1188 (fork 1204 (leaf 774623182890569) (leaf 774623182891593)) (fork 1204 (leaf 774623182886473) (leaf
    774623182887497)))) (fork 1172 (leaf 1748168) (fork 1188 (fork 1204 (leaf 493148206241097) (leaf
    423638438434985)) (fork 1204 (leaf 282041973579337) (leaf 423638438959273))))))) (fork 1184 (fork 1200
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 780653316942497)) (fork 1204 (leaf
    2496780) (leaf 779828682955425))) (fork 1188 (fork 1204 (leaf 2742540) (leaf 780653316975265)) (fork 1204
    (leaf 1713352) (leaf 779828683250337)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2712140) (leaf
    221276775963521)) (fork 1204 (leaf 2811420) (leaf 221276775963521))) (fork 1188 (fork 1204 (leaf 2419076)
    (leaf 423638438697129)) (fork 1204 (leaf 2728524) (leaf 423638438959273))))) (fork 1156 (fork 1172 (fork
    1188 (fork 1204 (leaf 1699152) (leaf 776358349646505)) (fork 1204 (leaf 2496780) (leaf 775791413971625)))
    (fork 1188 (fork 1204 (leaf 776323989938857) (leaf 780653316975265)) (fork 1204 (leaf 775172938700425)
    (leaf 776341169801897)))) (fork 1172 (fork 1188 (fork 1204 (leaf 3053836) (leaf 423638455408809)) (fork
    1204 (leaf 2811420) (leaf 423638455408809))) (fork 1188 (fork 1204 (leaf 493148206241097) (leaf
    423638438697129)) (fork 1204 (leaf 282866607300233) (leaf 423638438959273)))))) (fork 1200 (fork 1156
    (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 783676973656449)) (fork 1204 (leaf 3036428) (leaf
    784226729466497))) (fork 1188 (fork 1204 (leaf 2745612) (leaf 783676973689217)) (fork 1204 (leaf 1697992)
    (leaf 784226729499265)))) (fork 1172 (fork 1188 (fork 1204 (leaf 3039500) (leaf 141579351268809)) (fork
    1204 (leaf 2811420) (leaf 141579351268809))) (fork 1188 (fork 1204 (leaf 2745612) (leaf 423638438697129))
    (fork 1204 (leaf 141579351345609) (leaf 423638438959273))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204
    (leaf 1699152) (leaf 71794739895545)) (fork 1204 (leaf 3036428) (leaf 71794739895545))) (fork 1188 (fork
    1204 (leaf 775172938704521) (leaf 776272450333321)) (fork 1204 (leaf 71794739895545) (leaf
    775447816608393)))) (fork 1172 (fork 1188 (fork 1204 (leaf 3039500) (leaf 71794739895545)) (fork 1204
    (leaf 2811420) (leaf 71794739895545))) (fork 1188 (fork 1204 (leaf 71794739895545) (leaf 71794739895545))
    (fork 1204 (leaf 71794739895545) (leaf 423638438959273)))))))) (fork 1168 (fork 1184 (fork 1200 (fork 1156
    (fork 1172 (fork 1188 (leaf 2218252) (fork 1204 (leaf 493148188677449) (leaf 2809356))) (fork 1188 (leaf
    2675076) (leaf 2808332))) (fork 1172 (fork 1188 (leaf 1500360) (fork 1204 (leaf 2811420) (leaf
    283416345554569))) (fork 1188 (leaf 1500360) (fork 1204 (leaf 1762504) (leaf 423638438959273))))) (fork
    1156 (fork 1172 (fork 1188 (leaf 2218252) (fork 1204 (leaf 2550028) (leaf 2223372))) (fork 1188 (fork 1204
    (leaf 774623182890313) (leaf 774623182891337)) (fork 1204 (leaf 774623182886217) (leaf 774623182887241))))
    (fork 1172 (fork 1188 (leaf 1695944) (fork 1204 (leaf 2811420) (leaf 141579363146185))) (fork 1188 (fork
    1204 (leaf 141579363259849) (leaf 423638438434985)) (fork 1204 (leaf 141579363130825) (leaf
    423638438959273)))))) (fork 1200 (leaf 2811404) (fork 1156 (fork 1172 (fork 1188 (leaf 2218252) (fork 1204
    (leaf 2222348) (leaf 2256140))) (fork 1188 (fork 1204 (leaf 774623182890313) (leaf 774623182891337)) (fork
    1204 (leaf 774623182886217) (leaf 774623182887241)))) (fork 1172 (fork 1188 (fork 1204 (leaf
    71794738322681) (leaf 141579363146185)) (fork 1204 (leaf 2811420) (leaf 141579363146185))) (fork 1188
    (fork 1204 (leaf 141579363259849) (leaf 423638438434985)) (fork 1204 (leaf 141579363130825) (leaf
    423638438959273))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 779278927145377)) (fork 1204 (leaf 2496780) (leaf 779278927141281))) (fork 1188 (fork 1204 (leaf
    2808076) (leaf 779278927178145)) (fork 1204 (leaf 1713352) (leaf 779278927174049)))) (fork 1172 (fork 1188
    (fork 1204 (leaf 2712140) (leaf 221276775963521)) (fork 1204 (leaf 2811420) (leaf 221276775963521))) (fork
    1188 (fork 1204 (leaf 2807052) (leaf 423638438697129)) (fork 1204 (leaf 2728524) (leaf
    423638438959273))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 775757054240937))
    (fork 1204 (leaf 2550028) (leaf 775482176329897))) (fork 1188 (fork 1204 (leaf 776306810069161) (leaf
    776306810071209)) (fork 1204 (leaf 774898060793225) (leaf 775482176346281)))) (fork 1172 (fork 1188 (fork
    1204 (leaf 2544908) (leaf 142678857984713)) (fork 1204 (leaf 2811420) (leaf 142678857984713))) (fork 1188
    (fork 1204 (leaf 141579363259849) (leaf 423638438697129)) (fork 1204 (leaf 142678857984713) (leaf
    423638438959273)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    783676973656449)) (fork 1204 (leaf 141579345696201) (leaf 141579351432649))) (fork 1188 (fork 1204 (leaf
    2811148) (leaf 783676973689217)) (fork 1204 (leaf 141579351345609) (leaf 141579351481801)))) (fork 1172
    (fork 1188 (fork 1204 (leaf 2744588) (leaf 141579351268809)) (fork 1204 (leaf 2811420) (leaf
    141579351268809))) (fork 1188 (fork 1204 (leaf 2811148) (leaf 423638438697129)) (fork 1204 (leaf
    141579351345609) (leaf 423638438959273))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 71794740419833)) (fork 1204 (leaf 71794740419833) (leaf 71794740419833))) (fork 1188 (fork 1204
    (leaf 71794740419833) (leaf 71794740419833)) (fork 1204 (leaf 71794740419833) (leaf 71794740419833))))
    (fork 1172 (fork 1188 (fork 1204 (leaf 71794740419833) (leaf 71794740419833)) (fork 1204 (leaf 2811420)
    (leaf 71794740419833))) (fork 1188 (fork 1204 (leaf 71794740419833) (leaf 71794740419833)) (fork 1204
    (leaf 71794740419833) (leaf 71794740419833))))))))))) (fork 1120 (fork 1136 (fork 1152 (fork 1168 (fork
    1184 (fork 1200 (leaf 584768) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    776289630169641)) (fork 1204 (leaf 3051916) (leaf 775464996182569))) (fork 1188 (fork 1204 (leaf
    775190118573609) (leaf 776289630202409)) (fork 1204 (leaf 3051852) (leaf 775464996477481)))) (leaf
    2935236))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 2676996) (fork 1204 (leaf 569821932429857)
    (leaf 2677316))) (leaf 2158020)) (fork 1172 (fork 1188 (leaf 1993928) (fork 1204 (leaf 2811420) (leaf
    2673092))) (fork 1188 (leaf 2152900) (fork 1204 (leaf 3035468) (leaf 2673092))))) (fork 1156 (fork 1172
    (fork 1188 (fork 1204 (leaf 1699152) (leaf 774623182875209)) (fork 1204 (leaf 3051916) (leaf
    774623182871113))) (fork 1188 (fork 1204 (leaf 2249100) (leaf 774623182891593)) (fork 1204 (leaf 3051852)
    (leaf 774623182887497)))) (fork 1172 (fork 1188 (fork 1204 (leaf 3055116) (leaf 775447816182281)) (fork
    1204 (leaf 2811420) (leaf 775447816182281))) (leaf 2430152))))) (fork 1184 (fork 1200 (fork 1156 (fork
    1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 780103561144993)) (leaf 2939396)) (fork 1188 (fork 1204
    (leaf 780653316973217) (leaf 780653316975265)) (leaf 2410948))) (fork 1172 (leaf 2939332) (fork 1188 (fork
    1204 (leaf 780378438738593) (leaf 780378439002785)) (leaf 2410948)))) (fork 1156 (fork 1172 (fork 1188
    (fork 1204 (leaf 1699152) (leaf 776358349646505)) (fork 1204 (leaf 3051916) (leaf 775791413971625))) (fork
    1188 (fork 1204 (leaf 776323989938857) (leaf 780653316975265)) (fork 1204 (leaf 3051852) (leaf
    776341169801897)))) (fork 1172 (leaf 2939332) (fork 1188 (fork 1204 (leaf 776049111704233) (leaf
    433207625828993)) (fork 1204 (leaf 3051852) (leaf 433207625828993)))))) (fork 1200 (fork 1156 (fork 1172
    (fork 1188 (leaf 1987784) (fork 1204 (leaf 3039628) (leaf 2249928))) (fork 1188 (leaf 1987784) (fork 1204
    (leaf 220177260074898) (leaf 2249928)))) (fork 1172 (fork 1188 (fork 1204 (leaf 3038604) (leaf 2168008))
    (leaf 2173128)) (fork 1188 (fork 1204 (leaf 783676973556097) (leaf 2168008)) (leaf 2173128)))) (fork 1156
    (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 775722694503049)) (fork 1204 (leaf 3039628) (leaf
    775447816592009))) (fork 1188 (fork 1204 (leaf 1697100) (leaf 776272450333321)) (fork 1204 (leaf 3051852)
    (leaf 775447816608393)))) (fork 1172 (fork 1188 (fork 1204 (leaf 3038604) (leaf 2168008)) (fork 1204 (leaf
    2811420) (leaf 2168008))) (leaf 2430152)))))) (fork 1168 (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork
    1188 (leaf 1699148) (leaf 2024648)) (leaf 2148804)) (fork 1172 (fork 1188 (fork 1204 (leaf
    569821932429857) (leaf 2806284)) (fork 1204 (leaf 2811420) (leaf 2543948))) (leaf 2148804))) (fork 1156
    (fork 1172 (fork 1188 (leaf 1699148) (fork 1204 (leaf 2547084) (leaf 774623182870857))) (fork 1188 (leaf
    2806984) (leaf 2692296))) (fork 1172 (fork 1188 (fork 1204 (leaf 2550156) (leaf 220177236481938)) (leaf
    2550092)) (fork 1188 (leaf 2806984) (leaf 2695368))))) (fork 1200 (leaf 2811404) (fork 1156 (fork 1172
    (fork 1188 (leaf 1699148) (fork 1204 (leaf 1698124) (leaf 774623182870857))) (fork 1188 (leaf 2806984)
    (leaf 2692296))) (fork 1172 (fork 1188 (leaf 2544840) (fork 1204 (leaf 2811420) (leaf 141579333180873)))
    (leaf 2430152))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 1699148) (leaf 1975496))
    (fork 1188 (fork 1204 (leaf 779278927176097) (leaf 779278927178145)) (fork 1204 (leaf 780378438729889)
    (leaf 2954440)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2494860) (leaf 2494796)) (leaf 2695756)) (fork
    1188 (fork 1204 (leaf 779278927110561) (leaf 779278927112609)) (fork 1204 (leaf 780378438729889) (leaf
    2954440))))) (fork 1156 (fork 1172 (fork 1188 (leaf 1699148) (fork 1204 (leaf 2547084) (leaf 2954440)))
    (fork 1188 (fork 1204 (leaf 775207298442409) (leaf 776306810071209)) (leaf 2692296))) (fork 1172 (fork
    1188 (fork 1204 (leaf 2550156) (leaf 2494796)) (leaf 2550092)) (fork 1188 (fork 1204 (leaf
    775207298376873) (leaf 776031932098729)) (leaf 2692296))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188
    (leaf 1699148) (leaf 3036360)) (fork 1188 (leaf 1987784) (leaf 2811212))) (fork 1172 (fork 1188 (fork 1204
    (leaf 1696076) (leaf 1731916)) (fork 1204 (leaf 2811420) (leaf 2168008))) (fork 1188 (fork 1204 (leaf
    783676973556097) (leaf 2168008)) (fork 1204 (leaf 141579333180873) (leaf 2168008))))) (fork 1156 (fork
    1172 (fork 1188 (leaf 1699148) (fork 1204 (leaf 1698124) (leaf 2954440))) (fork 1188 (fork 1204 (leaf
    1697100) (leaf 774898060798345)) (leaf 2692296))) (fork 1172 (fork 1188 (fork 1204 (leaf 1696076) (leaf
    1731916)) (fork 1204 (leaf 2811420) (leaf 2168008))) (leaf 2430152))))))) (fork 1152 (fork 1168 (fork 1184
    (fork 1200 (leaf 584768) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 1649864)) (fork
    1204 (leaf 774623182870089) (leaf 2955788))) (fork 1188 (fork 1204 (leaf 775190118573609) (leaf
    776289630202409)) (fork 1204 (leaf 3051852) (leaf 2199884)))) (leaf 2935236))) (fork 1200 (fork 1156 (fork
    1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 1731784)) (leaf 2693644)) (leaf 2158020)) (fork 1172 (fork
    1188 (leaf 2724364) (fork 1204 (leaf 2811420) (leaf 1731784))) (fork 1188 (leaf 2724364) (fork 1204 (leaf
    3035468) (leaf 2673092))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 1649864))
    (fork 1204 (leaf 774623182870089) (leaf 2955788))) (fork 1188 (fork 1204 (leaf 774623182890569) (leaf
    774623182891593)) (fork 1204 (leaf 3051852) (leaf 2199884)))) (fork 1172 (leaf 1748168) (fork 1188 (fork
    1204 (leaf 2986508) (leaf 141579354873289)) (fork 1204 (leaf 3052044) (leaf 141579354676681))))))) (fork
    1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 780103561144993)) (leaf
    1975496)) (fork 1188 (fork 1204 (leaf 1647816) (leaf 780653316975265)) (leaf 1648840))) (fork 1172 (fork
    1188 (fork 1204 (leaf 779278927012257) (leaf 2494796)) (leaf 2695756)) (fork 1188 (leaf 2724172) (leaf
    2410948)))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 776358349646505)) (fork 1204
    (leaf 3006796) (leaf 775791413971625))) (fork 1188 (fork 1204 (leaf 776323989938857) (leaf
    780653316975265)) (fork 1204 (leaf 2990412) (leaf 776341169801897)))) (fork 1172 (fork 1188 (fork 1204
    (leaf 2484556) (leaf 2468172)) (fork 1204 (leaf 2811420) (leaf 2468172))) (fork 1188 (fork 1204 (leaf
    493423084148105) (leaf 433207625828481)) (fork 1204 (leaf 2990412) (leaf 433207625828481)))))) (fork 1200
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 784501607393921)) (leaf 1648840)) (fork
    1188 (fork 1204 (leaf 2745676) (leaf 783676973689217)) (leaf 1648840))) (fork 1172 (fork 1188 (fork 1204
    (leaf 141579351241161) (leaf 141579351268809)) (leaf 2173128)) (fork 1188 (leaf 2724172) (leaf 2173128))))
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 775722694503049)) (fork 1204 (leaf
    3006796) (leaf 72069617777913))) (fork 1188 (fork 1204 (leaf 775172938704521) (leaf 776272450333321))
    (fork 1204 (leaf 2990412) (leaf 775447816608393)))) (fork 1172 (fork 1188 (fork 1204 (leaf 72069617777913)
    (leaf 72069617777913)) (fork 1204 (leaf 2811420) (leaf 72069617777913))) (fork 1188 (fork 1204 (leaf
    493423084148105) (leaf 141579368504777)) (fork 1204 (leaf 3039564) (leaf 141579368504777)))))))) (fork
    1168 (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2809356))
    (leaf 2693644)) (leaf 2148804)) (fork 1172 (fork 1188 (leaf 2724364) (fork 1204 (leaf 2811420) (leaf
    2543948))) (leaf 2148804))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2223436))
    (fork 1204 (leaf 141579363177929) (leaf 2199884))) (fork 1188 (fork 1204 (leaf 141579363198409) (leaf
    774623182891337)) (fork 1204 (leaf 141579363194313) (leaf 2199884)))) (fork 1172 (fork 1188 (leaf 1646792)
    (leaf 2550092)) (fork 1188 (leaf 1646792) (leaf 2695368))))) (fork 1200 (leaf 2811404) (fork 1156 (fork
    1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 2223436)) (fork 1204 (leaf 141579363177929) (leaf
    2199884))) (fork 1188 (fork 1204 (leaf 141579363198409) (leaf 774623182891337)) (fork 1204 (leaf
    141579363194313) (leaf 2199884)))) (fork 1172 (fork 1188 (fork 1204 (leaf 141579363243465) (leaf 2256204))
    (fork 1204 (leaf 2811420) (leaf 2206028))) (fork 1188 (fork 1204 (leaf 141579363259849) (leaf 2256204))
    (fork 1204 (leaf 141579363065289) (leaf 141579363065289))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172
    (fork 1188 (fork 1204 (leaf 1699152) (leaf 779278927161761)) (leaf 1975496)) (fork 1188 (fork 1204 (leaf
    1647816) (leaf 779278927178145)) (fork 1204 (leaf 1713352) (leaf 141579343076809)))) (fork 1172 (fork 1188
    (fork 1204 (leaf 779278927012257) (leaf 2494796)) (leaf 2695756)) (fork 1188 (leaf 2724172) (fork 1204
    (leaf 2728524) (leaf 141579342880201))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    141854224328393)) (fork 1204 (leaf 141854224328393) (leaf 141854224328393))) (fork 1188 (fork 1204 (leaf
    141854224328393) (leaf 776306810071209)) (fork 1204 (leaf 141854224328393) (leaf 141854224328393)))) (fork
    1172 (fork 1188 (fork 1204 (leaf 2484556) (leaf 2468172)) (leaf 2550092)) (fork 1188 (fork 1204 (leaf
    141854224328393) (leaf 141854224328393)) (fork 1204 (leaf 141854224328393) (leaf 141854224328393))))))
    (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 141579351457225)) (fork 1204
    (leaf 141579351237065) (leaf 141579351432649))) (fork 1188 (fork 1204 (leaf 2745676) (leaf
    783676973689217)) (leaf 2811212))) (fork 1172 (fork 1188 (fork 1204 (leaf 141579351241161) (leaf
    141579351268809)) (fork 1204 (leaf 2811420) (leaf 141579351268809))) (fork 1188 (leaf 2724172) (fork 1204
    (leaf 2728268) (leaf 141579351268809))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    141854224590537)) (fork 1204 (leaf 141854224590537) (leaf 141854224590537))) (fork 1188 (fork 1204 (leaf
    141854224590537) (leaf 141854224590537)) (fork 1204 (leaf 141854224590537) (leaf 141854224590537)))) (fork
    1172 (fork 1188 (fork 1204 (leaf 141854224590537) (leaf 141854224590537)) (fork 1204 (leaf 2811420) (leaf
    141854224590537))) (fork 1188 (fork 1204 (leaf 141854224590537) (leaf 141854224590537)) (fork 1204 (leaf
    141854224590537) (leaf 141854224590537)))))))))) (fork 1136 (fork 1152 (fork 1168 (fork 1184 (fork 1200
    (leaf 584768) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 776289630169641)) (fork
    1204 (leaf 3053068) (leaf 775464996182569))) (fork 1188 (fork 1204 (leaf 2183564) (leaf 776289630202409))
    (fork 1204 (leaf 1223880) (leaf 775464996477481)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2189708) (leaf
    422779461950025)) (fork 1204 (leaf 2811420) (leaf 422779461950025))) (fork 1188 (fork 1204 (leaf 2723396)
    (leaf 423604078959241)) (fork 1204 (leaf 3052044) (leaf 423604079221385)))))) (fork 1200 (fork 1156 (fork
    1172 (fork 1188 (leaf 2707852) (fork 1204 (leaf 502201978683777) (leaf 2713100))) (fork 1188 (leaf
    2676996) (leaf 2696716))) (fork 1172 (fork 1188 (leaf 1140936) (fork 1204 (leaf 2811420) (leaf
    283450705292457))) (fork 1188 (leaf 1993928) (fork 1204 (leaf 1207496) (leaf 423604079221385))))) (fork
    1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 774623182875209)) (fork 1204 (leaf 3053068)
    (leaf 774623182871113))) (fork 1188 (fork 1204 (leaf 2249100) (leaf 774623182891593)) (fork 1204 (leaf
    1223880) (leaf 774623182887497)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2189708) (leaf 422779461950025))
    (fork 1204 (leaf 2811420) (leaf 422779461950025))) (fork 1188 (fork 1204 (leaf 2252172) (leaf
    423604078959241)) (fork 1204 (leaf 3052044) (leaf 423604079221385))))))) (fork 1184 (fork 1200 (fork 1156
    (fork 1172 (leaf 1139912) (fork 1188 (fork 1204 (leaf 780653316973217) (leaf 780653316975265)) (fork 1204
    (leaf 779278927167905) (leaf 780653316967073)))) (fork 1172 (leaf 1189064) (fork 1188 (fork 1204 (leaf
    502201997033857) (leaf 423604078697097)) (fork 1204 (leaf 221826531823489) (leaf 423604079221385)))))
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 776358349646505)) (fork 1204 (leaf
    3051916) (leaf 775791413971625))) (fork 1188 (fork 1204 (leaf 776323989938857) (leaf 780653316975265))
    (fork 1204 (leaf 775207298438313) (leaf 776341169801897)))) (fork 1172 (fork 1188 (fork 1204 (leaf
    2494860) (leaf 423604095670921)) (fork 1204 (leaf 2811420) (leaf 423604095670921))) (fork 1188 (fork 1204
    (leaf 502201997033857) (leaf 423604078959241)) (fork 1204 (leaf 282900967038121) (leaf
    423604079221385)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 2707852) (fork 1204 (leaf 3039628)
    (leaf 2712972))) (fork 1188 (fork 1204 (leaf 783676973687169) (leaf 783676973689217)) (fork 1204 (leaf
    783676973678977) (leaf 783676973681025)))) (fork 1172 (fork 1188 (leaf 1140936) (fork 1204 (leaf 2811420)
    (leaf 141579351268809))) (fork 1188 (fork 1204 (leaf 141579351409097) (leaf 423604078697097)) (fork 1204
    (leaf 141579351345609) (leaf 423604079221385))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 775722694503049)) (fork 1204 (leaf 3039628) (leaf 775447816592009))) (fork 1188 (fork 1204
    (leaf 776272450331273) (leaf 776272450333321)) (fork 1204 (leaf 774898060525961) (leaf 775447816608393))))
    (fork 1172 (fork 1188 (fork 1204 (leaf 2969996) (leaf 72344495586553)) (fork 1204 (leaf 2811420) (leaf
    72344495586553))) (fork 1188 (fork 1204 (leaf 141579351409097) (leaf 423604078959241)) (fork 1204 (leaf
    72344495586553) (leaf 423604079221385)))))))) (fork 1168 (fork 1184 (fork 1200 (fork 1156 (leaf 2148612)
    (fork 1172 (fork 1188 (fork 1204 (leaf 352410700183881) (leaf 2806284)) (fork 1204 (leaf 2811420) (leaf
    1238216))) (fork 1188 (leaf 2985476) (fork 1204 (leaf 423604078172809) (leaf 423604079221385))))) (fork
    1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 774623182874953)) (fork 1204 (leaf 2445708)
    (leaf 141579363178953))) (fork 1188 (fork 1204 (leaf 2190732) (leaf 774623182891337)) (fork 1204 (leaf
    1138888) (leaf 141579363195337)))) (fork 1172 (fork 1188 (fork 1204 (leaf 2550156) (leaf 141579363146185))
    (fork 1204 (leaf 2811420) (leaf 141579363146185))) (fork 1188 (fork 1204 (leaf 2190732) (leaf
    423604078959241)) (fork 1204 (leaf 141579363130825) (leaf 423604079221385)))))) (fork 1200 (leaf 2811404)
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 774623182874953)) (fork 1204 (leaf
    141579365827017) (leaf 141579363178953))) (fork 1188 (fork 1204 (leaf 2256268) (leaf 774623182891337))
    (fork 1204 (leaf 141579363130825) (leaf 141579363195337)))) (fork 1172 (fork 1188 (fork 1204 (leaf
    2189708) (leaf 141579363146185)) (fork 1204 (leaf 2811420) (leaf 141579363146185))) (fork 1188 (fork 1204
    (leaf 2256268) (leaf 423604078959241)) (fork 1204 (leaf 141579363130825) (leaf 423604079221385)))))))
    (fork 1184 (fork 1200 (fork 1156 (fork 1172 (leaf 1139912) (fork 1188 (fork 1204 (leaf 779278927176097)
    (leaf 779278927178145)) (fork 1204 (leaf 779278927167905) (leaf 779278927169953)))) (fork 1172 (leaf
    1189064) (fork 1188 (fork 1204 (leaf 502201997033857) (leaf 423604078697097)) (fork 1204 (leaf
    221826531823489) (leaf 423604079221385))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 142129102232265)) (fork 1204 (leaf 2445708) (leaf 142129102232265))) (fork 1188 (fork 1204 (leaf
    775207298442409) (leaf 776306810071209)) (fork 1204 (leaf 142129102232265) (leaf 142129102232265)))) (fork
    1172 (fork 1188 (fork 1204 (leaf 2550156) (leaf 142129102232265)) (fork 1204 (leaf 2811420) (leaf
    142129102232265))) (fork 1188 (fork 1204 (leaf 142129102232265) (leaf 142129102248649)) (fork 1204 (leaf
    142129102232265) (leaf 423604079221385)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (leaf 2707852)
    (fork 1204 (leaf 2711948) (leaf 2811276))) (fork 1188 (fork 1204 (leaf 783676973687169) (leaf
    783676973689217)) (fork 1204 (leaf 783676973678977) (leaf 783676973681025)))) (fork 1172 (fork 1188 (fork
    1204 (leaf 142129101445833) (leaf 141579351268809)) (fork 1204 (leaf 2811420) (leaf 141579351268809)))
    (fork 1188 (fork 1204 (leaf 141579351409097) (leaf 423604078697097)) (fork 1204 (leaf 141579351345609)
    (leaf 423604079221385))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    142129102494409)) (fork 1204 (leaf 142129102494409) (leaf 142129102494409))) (fork 1188 (fork 1204 (leaf
    142129102494409) (leaf 142129102494409)) (fork 1204 (leaf 142129102494409) (leaf 142129102494409)))) (fork
    1172 (fork 1188 (fork 1204 (leaf 142129102494409) (leaf 142129102494409)) (fork 1204 (leaf 2811420) (leaf
    142129102494409))) (fork 1188 (fork 1204 (leaf 142129102494409) (leaf 142129102494409)) (fork 1204 (leaf
    142129102494409) (leaf 142129102510793))))))))) (fork 1152 (fork 1168 (fork 1184 (fork 1200 (leaf 584768)
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 776289630169641)) (leaf 1486024)) (fork
    1188 (fork 1204 (leaf 776289630200361) (leaf 776289630202409)) (fork 1204 (leaf 1223880) (leaf
    776289630194217)))) (fork 1172 (leaf 1748168) (fork 1188 (fork 1204 (leaf 2986508) (leaf 423054323145097))
    (fork 1204 (leaf 3052044) (leaf 423054323407241)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork
    1204 (leaf 1699152) (leaf 2713100)) (leaf 2693644)) (fork 1188 (fork 1204 (leaf 2745868) (leaf
    352960448296073)) (leaf 2696716))) (fork 1172 (fork 1188 (leaf 2724364) (fork 1204 (leaf 2811420) (leaf
    1731784))) (fork 1188 (leaf 2724364) (fork 1204 (leaf 1207496) (leaf 423054323407241))))) (fork 1156 (fork
    1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 774623182875209)) (leaf 1486024)) (fork 1188 (fork 1204
    (leaf 774623182890569) (leaf 774623182891593)) (fork 1204 (leaf 1223880) (leaf 774623182887497)))) (fork
    1172 (leaf 1748168) (fork 1188 (fork 1204 (leaf 2986508) (leaf 423054323145097)) (fork 1204 (leaf 3052044)
    (leaf 423054323407241))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 780653316942497)) (leaf 1975496)) (fork 1188 (fork 1204 (leaf 780653316973217) (leaf
    780653316975265)) (fork 1204 (leaf 1713352) (leaf 780653316967073)))) (fork 1172 (leaf 1189064) (fork 1188
    (fork 1204 (leaf 2724428) (leaf 423054322882953)) (fork 1204 (leaf 2728524) (leaf 423054323407241)))))
    (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 776358349646505)) (fork 1204 (leaf
    775172938684041) (leaf 775791413971625))) (fork 1188 (fork 1204 (leaf 776323989938857) (leaf
    780653316975265)) (fork 1204 (leaf 775172938700425) (leaf 776341169801897)))) (fork 1172 (fork 1188 (fork
    1204 (leaf 493423084131721) (leaf 423054339856777)) (fork 1204 (leaf 2811420) (leaf 423054339856777)))
    (fork 1188 (fork 1204 (leaf 493423084148105) (leaf 423054323145097)) (fork 1204 (leaf 282316851486089)
    (leaf 423054323407241)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    141579351457225)) (fork 1204 (leaf 141579351425481) (leaf 141579351432649))) (fork 1188 (fork 1204 (leaf
    141579351487945) (leaf 141579351489993)) (fork 1204 (leaf 141579351474633) (leaf 141579351481801)))) (fork
    1172 (fork 1188 (fork 1204 (leaf 141579351359945) (leaf 141579351268809)) (fork 1204 (leaf 2811420) (leaf
    141579351268809))) (fork 1188 (fork 1204 (leaf 141579351409097) (leaf 423054322882953)) (fork 1204 (leaf
    141579351345609) (leaf 423054323407241))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152)
    (leaf 72619373624569)) (fork 1204 (leaf 72619373624569) (leaf 72619373624569))) (fork 1188 (fork 1204
    (leaf 72619373624569) (leaf 776272450333321)) (fork 1204 (leaf 72619373624569) (leaf 72619373624569))))
    (fork 1172 (fork 1188 (fork 1204 (leaf 72619373624569) (leaf 72619373624569)) (fork 1204 (leaf 2811420)
    (leaf 72619373624569))) (fork 1188 (fork 1204 (leaf 72619373624569) (leaf 72619373624569)) (fork 1204
    (leaf 72619373624569) (leaf 423054323407241)))))))) (fork 1168 (fork 1184 (fork 1200 (fork 1156 (fork 1172
    (fork 1188 (fork 1204 (leaf 1699152) (leaf 2809356)) (leaf 2693644)) (fork 1188 (fork 1204 (leaf 2807308)
    (leaf 352960448296073)) (leaf 2808332))) (fork 1172 (fork 1188 (leaf 2724364) (fork 1204 (leaf 2811420)
    (leaf 1238216))) (fork 1188 (leaf 2724364) (fork 1204 (leaf 1762504) (leaf 423054323407241))))) (fork 1156
    (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 141579363183049)) (fork 1204 (leaf 141579363177929)
    (leaf 141579363178953))) (fork 1188 (fork 1204 (leaf 141579363198409) (leaf 141579363199433)) (fork 1204
    (leaf 141579363194313) (leaf 141579363195337)))) (fork 1172 (fork 1188 (fork 1204 (leaf 141579363243465)
    (leaf 141579363146185)) (fork 1204 (leaf 2811420) (leaf 141579363146185))) (fork 1188 (fork 1204 (leaf
    141579363259849) (leaf 423054323145097)) (fork 1204 (leaf 141579363130825) (leaf 423054323407241))))))
    (fork 1200 (leaf 2811404) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf
    141579363183049)) (fork 1204 (leaf 141579363177929) (leaf 141579363178953))) (fork 1188 (fork 1204 (leaf
    141579363198409) (leaf 141579363199433)) (fork 1204 (leaf 141579363194313) (leaf 141579363195337)))) (fork
    1172 (fork 1188 (fork 1204 (leaf 141579363243465) (leaf 141579363146185)) (fork 1204 (leaf 2811420) (leaf
    141579363146185))) (fork 1188 (fork 1204 (leaf 141579363259849) (leaf 423054323145097)) (fork 1204 (leaf
    141579363130825) (leaf 423054323407241))))))) (fork 1184 (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork
    1204 (leaf 1699152) (leaf 779278927145377)) (leaf 1975496)) (fork 1188 (fork 1204 (leaf 779278927176097)
    (leaf 779278927178145)) (fork 1204 (leaf 1713352) (leaf 779278927169953)))) (fork 1172 (leaf 1189064)
    (fork 1188 (fork 1204 (leaf 2724428) (leaf 423054322882953)) (fork 1204 (leaf 2728524) (leaf
    423054323407241))))) (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf 1699152) (leaf 142953735957193))
    (fork 1204 (leaf 142953735957193) (leaf 142953735957193))) (fork 1188 (fork 1204 (leaf 142953735957193)
    (leaf 142953735957193)) (fork 1204 (leaf 142953735957193) (leaf 142953735957193)))) (fork 1172 (fork 1188
    (fork 1204 (leaf 142953735957193) (leaf 142953735957193)) (fork 1204 (leaf 2811420) (leaf
    142953735957193))) (fork 1188 (fork 1204 (leaf 142953735957193) (leaf 142953735957193)) (fork 1204 (leaf
    142953735957193) (leaf 423054323407241)))))) (fork 1200 (fork 1156 (fork 1172 (fork 1188 (fork 1204 (leaf
    1699152) (leaf 141579351457225)) (fork 1204 (leaf 141579351425481) (leaf 141579351432649))) (fork 1188
    (fork 1204 (leaf 141579351487945) (leaf 141579351489993)) (fork 1204 (leaf 141579351474633) (leaf
    141579351481801)))) (fork 1172 (fork 1188 (fork 1204 (leaf 141579351359945) (leaf 141579351268809)) (fork
    1204 (leaf 2811420) (leaf 141579351268809))) (fork 1188 (fork 1204 (leaf 141579351409097) (leaf
    423054322882953)) (fork 1204 (leaf 141579351345609) (leaf 423054323407241))))) (fork 1156 (fork 1172 (fork
    1188 (fork 1204 (leaf 1699152) (leaf 141579369053641)) (fork 1204 (leaf 141579369053641) (leaf
    141579369053641))) (fork 1188 (fork 1204 (leaf 141579369053641) (leaf 141579369053641)) (fork 1204 (leaf
    141579369053641) (leaf 141579369053641)))) (fork 1172 (fork 1188 (fork 1204 (leaf 141579369053641) (leaf
    141579369053641)) (fork 1204 (leaf 2811420) (leaf 141579369053641))) (fork 1188 (fork 1204 (leaf
    141579369053641) (leaf 141579369053641)) (fork 1204 (leaf 141579369053641) (leaf
    141579369053641)))))))))))))

theorem checked_mixed :
    check s4_4_4 tree_mixed ((((((0
      ||| orbit s4_4_4 4 0 1 true)
      ||| orbit s4_4_4 2 0 2 true)
      ||| orbit s4_4_4 4 4 5 true)
      ||| orbit s4_4_4 2 4 6 true)
      ||| orbit s4_4_4 4 8 9 true)
      ||| orbit s4_4_4 2 8 10 false) = true := by
  decide +kernel

end Trotignon.Minimality

namespace Trotignon.Minimality
open Equiv SimpleGraph
set_option maxHeartbeats 2000000

abbrev Graph12 := SimpleGraph (Fin 12)
variable {G : Graph12}

lemma reindex {s t : Perm (Fin 12)} (a : Anti G s) (p : Perm (Fin 12))
    (e : ∀ i, p (t i) = s (p i)) : Anti (pull G p) t := by
  intro x y h
  change G.Adj (p x) (p y) ↔ ¬G.Adj (p (t x)) (p (t y))
  rw [e,e]
  exact a _ _ (p.injective.ne h)

lemma inverse {s : Perm (Fin 12)} (a : Anti G s) : Anti G s⁻¹ := by
  intro x y h
  have t := a _ _ (s.symm.injective.ne h)
  simp only [apply_symm_apply] at t
  change G.Adj x y ↔ ¬G.Adj (s.symm x) (s.symm y)
  tauto

def Reduced : Prop :=
  ∀ G : Graph12, Anti G s4_4_4 → G.Adj 0 1 → G.Adj 4 5 → G.Adj 8 9 →
    G.Adj 0 2 → G.Adj 4 6 → Good G

def Aligned : Prop :=
  ∀ G : Graph12, Anti G s4_4_4 → G.Adj 0 1 → G.Adj 4 5 → G.Adj 8 9 → Good G

def turn0 : Perm (Fin 12) where
  toFun := ![1,2,3,0,4,5,6,7,8,9,10,11]
  invFun := ![3,0,1,2,4,5,6,7,8,9,10,11]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def turn1 : Perm (Fin 12) where
  toFun := ![0,1,2,3,5,6,7,4,8,9,10,11]
  invFun := ![0,1,2,3,7,4,5,6,8,9,10,11]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def turn2 : Perm (Fin 12) where
  toFun := ![0,1,2,3,4,5,6,7,9,10,11,8]
  invFun := ![0,1,2,3,4,5,6,7,11,8,9,10]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def swap02 : Perm (Fin 12) where
  toFun := ![8,9,10,11,4,5,6,7,0,1,2,3]
  invFun := ![8,9,10,11,4,5,6,7,0,1,2,3]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def swap12 : Perm (Fin 12) where
  toFun := ![0,1,2,3,8,9,10,11,4,5,6,7]
  invFun := ![0,1,2,3,8,9,10,11,4,5,6,7]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def revAll : Perm (Fin 12) where
  toFun := ![1,0,3,2,5,4,7,6,9,8,11,10]
  invFun := ![1,0,3,2,5,4,7,6,9,8,11,10]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

/-- A block exchange places two present opposite pairs first. -/
lemma majority (f : Reduced) (a : Anti G s4_4_4)
    (u : G.Adj 0 1) (v : G.Adj 4 5) (w : G.Adj 8 9)
    (h : (G.Adj 0 2 ∧ G.Adj 4 6) ∨ (G.Adj 0 2 ∧ G.Adj 8 10) ∨
        (G.Adj 4 6 ∧ G.Adj 8 10)) : Good G := by
  rcases h with ⟨i,j⟩|⟨i,k⟩|⟨j,k⟩
  · exact f G a u v w i j
  · exact unpull (p := swap12) (f _ (reindex a swap12 (by decide)) u w v i k)
  · exact unpull (p := swap02) (f _ (reindex a swap02 (by decide)) w v u k j)

/-- Reversing all three cycles preserves the first edges and flips every opposite pair. -/
lemma align (f : Reduced) : Aligned := by
  intro G a u v w
  by_cases h : (G.Adj 0 2 ∧ G.Adj 4 6) ∨ (G.Adj 0 2 ∧ G.Adj 8 10) ∨
        (G.Adj 4 6 ∧ G.Adj 8 10)
  · exact majority f a u v w h
  refine unpull (p := revAll) (majority f (reindex (inverse a) revAll (by decide))
    u.symm v.symm w.symm ?_)
  change (G.Adj 1 3 ∧ G.Adj 5 7) ∨ (G.Adj 1 3 ∧ G.Adj 9 11) ∨ (G.Adj 5 7 ∧ G.Adj 9 11)
  have e0 : G.Adj 0 2 ↔ ¬ G.Adj 1 3 := a 0 2 (by decide)
  have e1 : G.Adj 4 6 ↔ ¬ G.Adj 5 7 := a 4 6 (by decide)
  have e2 : G.Adj 8 10 ↔ ¬ G.Adj 9 11 := a 8 10 (by decide)
  tauto

/-- Shift the starting point of each four-cycle independently. -/
lemma normalize (f : Reduced) : ∀ G : Graph12, Anti G s4_4_4 → Good G := by
  have step2 : ∀ G : Graph12, Anti G s4_4_4 → G.Adj 0 1 → G.Adj 4 5 → Good G := by
    intro H a u v
    by_cases w : H.Adj 8 9
    · exact align f H a u v w
    have e : H.Adj 9 10 := Classical.byContradiction fun h => w ((a 8 9 (by decide)).mpr h)
    exact unpull (p := turn2) (align f _ (reindex a turn2 (by decide)) u v e)
  have step1 : ∀ G : Graph12, Anti G s4_4_4 → G.Adj 0 1 → Good G := by
    intro H a u
    by_cases v : H.Adj 4 5
    · exact step2 H a u v
    have e : H.Adj 5 6 := Classical.byContradiction fun h => v ((a 4 5 (by decide)).mpr h)
    exact unpull (p := turn1) (step2 _ (reindex a turn1 (by decide)) u e)
  intro H a
  by_cases u : H.Adj 0 1
  · exact step1 H a u
  have e : H.Adj 1 2 := Classical.byContradiction fun h => u ((a 0 1 (by decide)).mpr h)
  exact unpull (p := turn0) (step1 _ (reindex a turn0 (by decide)) e)
end Trotignon.Minimality

namespace Trotignon.Minimality
open Equiv SimpleGraph
set_option maxHeartbeats 2000000

lemma reduced_ok : Reduced := by
  intro G a u v w i j
  have z := (valid_zero (G := G)).union
    (valid_orbit (by decide) a 4 0 1 true (by decide) (by simp [u]))
  have z := z.union (valid_orbit (by decide) a 2 0 2 true (by decide) (by simp [i]))
  have z := z.union (valid_orbit (by decide) a 4 4 5 true (by decide) (by simp [v]))
  have z := z.union (valid_orbit (by decide) a 2 4 6 true (by decide) (by simp [j]))
  have z := z.union (valid_orbit (by decide) a 4 8 9 true (by decide) (by simp [w]))
  by_cases k : G.Adj 8 10
  · exact check_ok (by decide) a tree_s4_4_4
      (z.union (valid_orbit (by decide) a 2 8 10 true (by decide) (by simp [k]))) checked_s4_4_4
  · exact check_ok (by decide) a tree_mixed
      (z.union (valid_orbit (by decide) a 2 8 10 false (by decide) (by simp [k]))) checked_mixed

theorem below {n : ℕ} (hp : 0 < n) (hd : 4 ∣ n) (hn : n < 16)
    (G : SimpleGraph (Fin n)) (h : IsSelfComplementary G) : Good G := by
  obtain ⟨s,hs⟩ := h
  change Perm (Fin n) at s
  change Anti G s at hs
  have ub := s.sum_cycleType_le
  rw [Fintype.card_fin] at ub
  have lb := hs.size
  rcases shapes s.cycleType (by omega) (fun _ hm => hs.four hm) with e|e|e|e|e|e|e
  all_goals simp [e] at ub lb
  · omega
  · have : n = 4 := by omega
    subst n
    exact transport hs s4 (e.trans type_s4.symm)
      (fun _ a => check_ok (by decide) a tree_s4 valid_zero checked_s4)
  · have : n = 8 := by omega
    subst n
    exact transport hs s8 (e.trans type_s8.symm)
      (fun _ a => check_ok (by decide) a tree_s8 valid_zero checked_s8)
  · have : n = 8 := by omega
    subst n
    exact transport hs s4_4 (e.trans type_s4_4.symm)
      (fun _ a => check_ok (by decide) a tree_s4_4 valid_zero checked_s4_4)
  · have : n = 12 := by omega
    subst n
    exact transport hs s12 (e.trans type_s12.symm)
      (fun _ a => check_ok (by decide) a tree_s12 valid_zero checked_s12)
  · have : n = 12 := by omega
    subst n
    exact transport hs s8_4 (e.trans type_s8_4.symm)
      (fun _ a => check_ok (by decide) a tree_s8_4 valid_zero checked_s8_4)
  · have : n = 12 := by omega
    subst n
    exact transport hs s4_4_4 (e.trans type_s4_4_4.symm) (normalize reduced_ok)
end Trotignon.Minimality

namespace Trotignon

/-- Orders admitting a counterexample to the original Conjecture 3.2. -/
def CounterexampleOrder (n : ℕ) : Prop :=
  0 < n ∧ 4 ∣ n ∧ ∃ G : SimpleGraph (Fin n), IsSelfComplementary G ∧
    ¬ HasInducedC5 G ∧ ¬ HasSkewPartition G ∧ ¬ HasSymmetricPartition G

/-- No positive order divisible by four and strictly below sixteen can work. -/
theorem no_smaller {n : ℕ} (h : CounterexampleOrder n) : 16 ≤ n := by
  obtain ⟨hp,hd,G,hs,h5,hk,hr⟩ := h
  by_contra! hn
  exact (Minimality.below hp hd hn G hs).elim h5 (fun e => e.elim hk hr)


/-- The original conjecture fails first at 16 vertices. -/
theorem smallest_counterexample : IsLeast {n : ℕ | CounterexampleOrder n} 16 :=
  ⟨⟨by decide, by decide, G16, G16_counterexample⟩, fun _ h => no_smaller h⟩

#print axioms Trotignon.no_smaller
#print axioms Trotignon.smallest_counterexample

end Trotignon
