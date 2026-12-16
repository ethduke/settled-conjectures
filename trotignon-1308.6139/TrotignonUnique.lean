import Order16Check
import Order16Cycles
import Order16Four0
import Order16Four1
import Order16Four2
namespace Trotignon.Order16
open Minimality Trotignon.Compact Equiv
set_option exponentiation.threshold 1024
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

variable {G : Graph}
lemma repull {s t : Perm V} (h : Anti G s) (p : Perm V)
    (e : ∀ i, p (t i) = s (p i)) : Anti (pull G p) t := by
  intro x y hxy
  change G.Adj (p x) (p y) ↔ ¬G.Adj (p (t x)) (p (t y))
  rw [e,e]
  exact h _ _ (p.injective.ne hxy)

lemma back {s : Perm V} (h : Anti G s) : Anti G s⁻¹ := by
  intro x y hxy
  have t := h _ _ (s.symm.injective.ne hxy)
  simp only [apply_symm_apply] at t
  change G.Adj x y ↔ ¬G.Adj (s.symm x) (s.symm y)
  tauto

lemma norm844_0 (H : Graph) (h : Anti H s844)
    (a8 : H.Adj 8 9) (a12 : H.Adj 12 13)
    (b8 : H.Adj 8 10) (b12 : H.Adj 12 14) : Classified H := by
  have w := valid_zero (G := H)
  have w := w.union (valid_orbit (by decide) h 4 8 9 true (by decide) (by simp [a8]))
  have w := w.union (valid_orbit (by decide) h 2 8 10 true (by decide) (by simp [b8]))
  have w := w.union (valid_orbit (by decide) h 4 12 13 true (by decide) (by simp [a12]))
  have w := w.union (valid_orbit (by decide) h 2 12 14 true (by decide) (by simp [b12]))
  exact Compact.sound (sound844 h) case844_0 w ok_case844_0

lemma norm844_1 (H : Graph) (h : Anti H s844)
    (a8 : H.Adj 8 9) (a12 : H.Adj 12 13)
    (b8 : H.Adj 8 10) (b12 : ¬ H.Adj 12 14) : Classified H := by
  have w := valid_zero (G := H)
  have w := w.union (valid_orbit (by decide) h 4 8 9 true (by decide) (by simp [a8]))
  have w := w.union (valid_orbit (by decide) h 2 8 10 true (by decide) (by simp [b8]))
  have w := w.union (valid_orbit (by decide) h 4 12 13 true (by decide) (by simp [a12]))
  have w := w.union (valid_orbit (by decide) h 2 12 14 false (by decide) (by simp [b12]))
  exact Compact.sound (sound844 h) case844_1 w ok_case844_1

def p844_11 : Perm V where
  toFun := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  invFun := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  left_inv := by decide
  right_inv := by decide

def p844_10 : Perm V where
  toFun := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  invFun := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  left_inv := by decide
  right_inv := by decide

def p844_01 : Perm V where
  toFun := ![0,1,2,3,4,5,6,7,12,13,14,15,8,9,10,11]
  invFun := ![0,1,2,3,4,5,6,7,12,13,14,15,8,9,10,11]
  left_inv := by decide
  right_inv := by decide

def p844_00 : Perm V where
  toFun := ![0,7,6,5,4,3,2,1,9,8,11,10,13,12,15,14]
  invFun := ![0,7,6,5,4,3,2,1,9,8,11,10,13,12,15,14]
  left_inv := by decide
  right_inv := by decide

lemma order844 : ∀ H : Graph, Anti H s844 → H.Adj 8 9 → H.Adj 12 13 → Classified H := by
  intro H h a8 a12
  have c8 : H.Adj 8 10 ↔ ¬ H.Adj 9 11 := h 8 10 (by decide)
  have c12 : H.Adj 12 14 ↔ ¬ H.Adj 13 15 := h 12 14 (by decide)
  by_cases b8 : H.Adj 8 10
  ·
    by_cases b12 : H.Adj 12 14
    ·
      exact liftClass (p := p844_11) (norm844_0 _ (repull h p844_11 (by decide))
        a8 a12 b8 b12)
    ·
      exact liftClass (p := p844_10) (norm844_1 _ (repull h p844_10 (by decide))
        a8 a12 b8 b12)
  ·
    by_cases b12 : H.Adj 12 14
    ·
      exact liftClass (p := p844_01) (norm844_1 _ (repull h p844_01 (by decide))
        a12 a8 b12 b8)
    ·
      have r8 : H.Adj 9 11 := by have := c8; tauto
      have r12 : H.Adj 13 15 := by have := c12; tauto
      exact liftClass (p := p844_00) (norm844_0 _ (repull (back h) p844_00 (by decide))
        a8.symm a12.symm r8 r12)

def turn844_1 : Perm V where
  toFun := ![0,1,2,3,4,5,6,7,8,9,10,11,13,14,15,12]
  invFun := ![0,1,2,3,4,5,6,7,8,9,10,11,15,12,13,14]
  left_inv := by decide
  right_inv := by decide

lemma step844_1 : ∀ H : Graph, Anti H s844 → H.Adj 8 9 → Classified H := by
  intro H h a8
  by_cases a : H.Adj 12 13
  · exact order844 H h a8 a
  have b : H.Adj 13 14 := Classical.byContradiction fun e => a ((h 12 13 (by decide)).mpr e)
  exact liftClass (p := turn844_1) (order844 _ (repull h turn844_1 (by decide)) a8 b)

def turn844_0 : Perm V where
  toFun := ![0,1,2,3,4,5,6,7,9,10,11,8,12,13,14,15]
  invFun := ![0,1,2,3,4,5,6,7,11,8,9,10,12,13,14,15]
  left_inv := by decide
  right_inv := by decide

lemma step844_0 : ∀ H : Graph, Anti H s844 → Classified H := by
  intro H h
  by_cases a : H.Adj 8 9
  · exact step844_1 H h a
  have b : H.Adj 9 10 := Classical.byContradiction fun e => a ((h 8 9 (by decide)).mpr e)
  exact liftClass (p := turn844_0) (step844_1 _ (repull h turn844_0 (by decide)) b)

lemma norm4444_0 (H : Graph) (h : Anti H s4444)
    (a0 : H.Adj 0 1) (a4 : H.Adj 4 5) (a8 : H.Adj 8 9) (a12 : H.Adj 12 13)
    (b0 : H.Adj 0 2) (b4 : H.Adj 4 6) (b8 : H.Adj 8 10) (b12 : H.Adj 12 14) : Classified H := by
  have w := valid_zero (G := H)
  have w := w.union (valid_orbit (by decide) h 4 0 1 true (by decide) (by simp [a0]))
  have w := w.union (valid_orbit (by decide) h 2 0 2 true (by decide) (by simp [b0]))
  have w := w.union (valid_orbit (by decide) h 4 4 5 true (by decide) (by simp [a4]))
  have w := w.union (valid_orbit (by decide) h 2 4 6 true (by decide) (by simp [b4]))
  have w := w.union (valid_orbit (by decide) h 4 8 9 true (by decide) (by simp [a8]))
  have w := w.union (valid_orbit (by decide) h 2 8 10 true (by decide) (by simp [b8]))
  have w := w.union (valid_orbit (by decide) h 4 12 13 true (by decide) (by simp [a12]))
  have w := w.union (valid_orbit (by decide) h 2 12 14 true (by decide) (by simp [b12]))
  exact Compact.sound (sound4444 h) case4444_0 w ok_case4444_0

lemma norm4444_1 (H : Graph) (h : Anti H s4444)
    (a0 : H.Adj 0 1) (a4 : H.Adj 4 5) (a8 : H.Adj 8 9) (a12 : H.Adj 12 13)
    (b0 : H.Adj 0 2) (b4 : H.Adj 4 6) (b8 : H.Adj 8 10) (b12 : ¬ H.Adj 12 14) : Classified H := by
  have w := valid_zero (G := H)
  have w := w.union (valid_orbit (by decide) h 4 0 1 true (by decide) (by simp [a0]))
  have w := w.union (valid_orbit (by decide) h 2 0 2 true (by decide) (by simp [b0]))
  have w := w.union (valid_orbit (by decide) h 4 4 5 true (by decide) (by simp [a4]))
  have w := w.union (valid_orbit (by decide) h 2 4 6 true (by decide) (by simp [b4]))
  have w := w.union (valid_orbit (by decide) h 4 8 9 true (by decide) (by simp [a8]))
  have w := w.union (valid_orbit (by decide) h 2 8 10 true (by decide) (by simp [b8]))
  have w := w.union (valid_orbit (by decide) h 4 12 13 true (by decide) (by simp [a12]))
  have w := w.union (valid_orbit (by decide) h 2 12 14 false (by decide) (by simp [b12]))
  exact Compact.sound (sound4444 h) case4444_1 w ok_case4444_1

lemma norm4444_2 (H : Graph) (h : Anti H s4444)
    (a0 : H.Adj 0 1) (a4 : H.Adj 4 5) (a8 : H.Adj 8 9) (a12 : H.Adj 12 13)
    (b0 : H.Adj 0 2) (b4 : H.Adj 4 6) (b8 : ¬ H.Adj 8 10) (b12 : ¬ H.Adj 12 14) : Classified H := by
  have w := valid_zero (G := H)
  have w := w.union (valid_orbit (by decide) h 4 0 1 true (by decide) (by simp [a0]))
  have w := w.union (valid_orbit (by decide) h 2 0 2 true (by decide) (by simp [b0]))
  have w := w.union (valid_orbit (by decide) h 4 4 5 true (by decide) (by simp [a4]))
  have w := w.union (valid_orbit (by decide) h 2 4 6 true (by decide) (by simp [b4]))
  have w := w.union (valid_orbit (by decide) h 4 8 9 true (by decide) (by simp [a8]))
  have w := w.union (valid_orbit (by decide) h 2 8 10 false (by decide) (by simp [b8]))
  have w := w.union (valid_orbit (by decide) h 4 12 13 true (by decide) (by simp [a12]))
  have w := w.union (valid_orbit (by decide) h 2 12 14 false (by decide) (by simp [b12]))
  exact Compact.sound (sound4444 h) case4444_2 w ok_case4444_2

def p4444_1111 : Perm V where
  toFun := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  invFun := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  left_inv := by decide
  right_inv := by decide

def p4444_1110 : Perm V where
  toFun := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  invFun := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  left_inv := by decide
  right_inv := by decide

def p4444_1101 : Perm V where
  toFun := ![0,1,2,3,4,5,6,7,12,13,14,15,8,9,10,11]
  invFun := ![0,1,2,3,4,5,6,7,12,13,14,15,8,9,10,11]
  left_inv := by decide
  right_inv := by decide

def p4444_1100 : Perm V where
  toFun := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  invFun := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  left_inv := by decide
  right_inv := by decide

def p4444_1011 : Perm V where
  toFun := ![0,1,2,3,8,9,10,11,12,13,14,15,4,5,6,7]
  invFun := ![0,1,2,3,12,13,14,15,4,5,6,7,8,9,10,11]
  left_inv := by decide
  right_inv := by decide

def p4444_1010 : Perm V where
  toFun := ![0,1,2,3,8,9,10,11,4,5,6,7,12,13,14,15]
  invFun := ![0,1,2,3,8,9,10,11,4,5,6,7,12,13,14,15]
  left_inv := by decide
  right_inv := by decide

def p4444_1001 : Perm V where
  toFun := ![0,1,2,3,12,13,14,15,4,5,6,7,8,9,10,11]
  invFun := ![0,1,2,3,8,9,10,11,12,13,14,15,4,5,6,7]
  left_inv := by decide
  right_inv := by decide

def p4444_1000 : Perm V where
  toFun := ![5,4,7,6,9,8,11,10,13,12,15,14,1,0,3,2]
  invFun := ![13,12,15,14,1,0,3,2,5,4,7,6,9,8,11,10]
  left_inv := by decide
  right_inv := by decide

def p4444_0111 : Perm V where
  toFun := ![4,5,6,7,8,9,10,11,12,13,14,15,0,1,2,3]
  invFun := ![12,13,14,15,0,1,2,3,4,5,6,7,8,9,10,11]
  left_inv := by decide
  right_inv := by decide

def p4444_0110 : Perm V where
  toFun := ![4,5,6,7,8,9,10,11,0,1,2,3,12,13,14,15]
  invFun := ![8,9,10,11,0,1,2,3,4,5,6,7,12,13,14,15]
  left_inv := by decide
  right_inv := by decide

def p4444_0101 : Perm V where
  toFun := ![4,5,6,7,12,13,14,15,0,1,2,3,8,9,10,11]
  invFun := ![8,9,10,11,0,1,2,3,12,13,14,15,4,5,6,7]
  left_inv := by decide
  right_inv := by decide

def p4444_0100 : Perm V where
  toFun := ![1,0,3,2,9,8,11,10,13,12,15,14,5,4,7,6]
  invFun := ![1,0,3,2,13,12,15,14,5,4,7,6,9,8,11,10]
  left_inv := by decide
  right_inv := by decide

def p4444_0011 : Perm V where
  toFun := ![8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7]
  invFun := ![8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7]
  left_inv := by decide
  right_inv := by decide

def p4444_0010 : Perm V where
  toFun := ![1,0,3,2,5,4,7,6,13,12,15,14,9,8,11,10]
  invFun := ![1,0,3,2,5,4,7,6,13,12,15,14,9,8,11,10]
  left_inv := by decide
  right_inv := by decide

def p4444_0001 : Perm V where
  toFun := ![1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14]
  invFun := ![1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14]
  left_inv := by decide
  right_inv := by decide

def p4444_0000 : Perm V where
  toFun := ![1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14]
  invFun := ![1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14]
  left_inv := by decide
  right_inv := by decide

lemma order4444 : ∀ H : Graph, Anti H s4444 → H.Adj 0 1 → H.Adj 4 5 → H.Adj 8 9 → H.Adj 12 13 → Classified H := by
  intro H h a0 a4 a8 a12
  have c0 : H.Adj 0 2 ↔ ¬ H.Adj 1 3 := h 0 2 (by decide)
  have c4 : H.Adj 4 6 ↔ ¬ H.Adj 5 7 := h 4 6 (by decide)
  have c8 : H.Adj 8 10 ↔ ¬ H.Adj 9 11 := h 8 10 (by decide)
  have c12 : H.Adj 12 14 ↔ ¬ H.Adj 13 15 := h 12 14 (by decide)
  by_cases b0 : H.Adj 0 2
  ·
    by_cases b4 : H.Adj 4 6
    ·
      by_cases b8 : H.Adj 8 10
      ·
        by_cases b12 : H.Adj 12 14
        ·
          exact liftClass (p := p4444_1111) (norm4444_0 _ (repull h p4444_1111 (by decide))
            a0 a4 a8 a12 b0 b4 b8 b12)
        ·
          exact liftClass (p := p4444_1110) (norm4444_1 _ (repull h p4444_1110 (by decide))
            a0 a4 a8 a12 b0 b4 b8 b12)
      ·
        by_cases b12 : H.Adj 12 14
        ·
          exact liftClass (p := p4444_1101) (norm4444_1 _ (repull h p4444_1101 (by decide))
            a0 a4 a12 a8 b0 b4 b12 b8)
        ·
          exact liftClass (p := p4444_1100) (norm4444_2 _ (repull h p4444_1100 (by decide))
            a0 a4 a8 a12 b0 b4 b8 b12)
    ·
      by_cases b8 : H.Adj 8 10
      ·
        by_cases b12 : H.Adj 12 14
        ·
          exact liftClass (p := p4444_1011) (norm4444_1 _ (repull h p4444_1011 (by decide))
            a0 a8 a12 a4 b0 b8 b12 b4)
        ·
          exact liftClass (p := p4444_1010) (norm4444_2 _ (repull h p4444_1010 (by decide))
            a0 a8 a4 a12 b0 b8 b4 b12)
      ·
        by_cases b12 : H.Adj 12 14
        ·
          exact liftClass (p := p4444_1001) (norm4444_2 _ (repull h p4444_1001 (by decide))
            a0 a12 a4 a8 b0 b12 b4 b8)
        ·
          have r0 : ¬ H.Adj 1 3 := by have := c0; tauto
          have r4 : H.Adj 5 7 := by have := c4; tauto
          have r8 : H.Adj 9 11 := by have := c8; tauto
          have r12 : H.Adj 13 15 := by have := c12; tauto
          exact liftClass (p := p4444_1000) (norm4444_1 _ (repull (back h) p4444_1000 (by decide))
            a4.symm a8.symm a12.symm a0.symm r4 r8 r12 r0)
  ·
    by_cases b4 : H.Adj 4 6
    ·
      by_cases b8 : H.Adj 8 10
      ·
        by_cases b12 : H.Adj 12 14
        ·
          exact liftClass (p := p4444_0111) (norm4444_1 _ (repull h p4444_0111 (by decide))
            a4 a8 a12 a0 b4 b8 b12 b0)
        ·
          exact liftClass (p := p4444_0110) (norm4444_2 _ (repull h p4444_0110 (by decide))
            a4 a8 a0 a12 b4 b8 b0 b12)
      ·
        by_cases b12 : H.Adj 12 14
        ·
          exact liftClass (p := p4444_0101) (norm4444_2 _ (repull h p4444_0101 (by decide))
            a4 a12 a0 a8 b4 b12 b0 b8)
        ·
          have r0 : H.Adj 1 3 := by have := c0; tauto
          have r4 : ¬ H.Adj 5 7 := by have := c4; tauto
          have r8 : H.Adj 9 11 := by have := c8; tauto
          have r12 : H.Adj 13 15 := by have := c12; tauto
          exact liftClass (p := p4444_0100) (norm4444_1 _ (repull (back h) p4444_0100 (by decide))
            a0.symm a8.symm a12.symm a4.symm r0 r8 r12 r4)
    ·
      by_cases b8 : H.Adj 8 10
      ·
        by_cases b12 : H.Adj 12 14
        ·
          exact liftClass (p := p4444_0011) (norm4444_2 _ (repull h p4444_0011 (by decide))
            a8 a12 a0 a4 b8 b12 b0 b4)
        ·
          have r0 : H.Adj 1 3 := by have := c0; tauto
          have r4 : H.Adj 5 7 := by have := c4; tauto
          have r8 : ¬ H.Adj 9 11 := by have := c8; tauto
          have r12 : H.Adj 13 15 := by have := c12; tauto
          exact liftClass (p := p4444_0010) (norm4444_1 _ (repull (back h) p4444_0010 (by decide))
            a0.symm a4.symm a12.symm a8.symm r0 r4 r12 r8)
      ·
        by_cases b12 : H.Adj 12 14
        ·
          have r0 : H.Adj 1 3 := by have := c0; tauto
          have r4 : H.Adj 5 7 := by have := c4; tauto
          have r8 : H.Adj 9 11 := by have := c8; tauto
          have r12 : ¬ H.Adj 13 15 := by have := c12; tauto
          exact liftClass (p := p4444_0001) (norm4444_1 _ (repull (back h) p4444_0001 (by decide))
            a0.symm a4.symm a8.symm a12.symm r0 r4 r8 r12)
        ·
          have r0 : H.Adj 1 3 := by have := c0; tauto
          have r4 : H.Adj 5 7 := by have := c4; tauto
          have r8 : H.Adj 9 11 := by have := c8; tauto
          have r12 : H.Adj 13 15 := by have := c12; tauto
          exact liftClass (p := p4444_0000) (norm4444_0 _ (repull (back h) p4444_0000 (by decide))
            a0.symm a4.symm a8.symm a12.symm r0 r4 r8 r12)

def turn4444_3 : Perm V where
  toFun := ![0,1,2,3,4,5,6,7,8,9,10,11,13,14,15,12]
  invFun := ![0,1,2,3,4,5,6,7,8,9,10,11,15,12,13,14]
  left_inv := by decide
  right_inv := by decide

lemma step4444_3 : ∀ H : Graph, Anti H s4444 → H.Adj 0 1 → H.Adj 4 5 → H.Adj 8 9 → Classified H := by
  intro H h a0 a4 a8
  by_cases a : H.Adj 12 13
  · exact order4444 H h a0 a4 a8 a
  have b : H.Adj 13 14 := Classical.byContradiction fun e => a ((h 12 13 (by decide)).mpr e)
  exact liftClass (p := turn4444_3) (order4444 _ (repull h turn4444_3 (by decide)) a0 a4 a8 b)

def turn4444_2 : Perm V where
  toFun := ![0,1,2,3,4,5,6,7,9,10,11,8,12,13,14,15]
  invFun := ![0,1,2,3,4,5,6,7,11,8,9,10,12,13,14,15]
  left_inv := by decide
  right_inv := by decide

lemma step4444_2 : ∀ H : Graph, Anti H s4444 → H.Adj 0 1 → H.Adj 4 5 → Classified H := by
  intro H h a0 a4
  by_cases a : H.Adj 8 9
  · exact step4444_3 H h a0 a4 a
  have b : H.Adj 9 10 := Classical.byContradiction fun e => a ((h 8 9 (by decide)).mpr e)
  exact liftClass (p := turn4444_2) (step4444_3 _ (repull h turn4444_2 (by decide)) a0 a4 b)

def turn4444_1 : Perm V where
  toFun := ![0,1,2,3,5,6,7,4,8,9,10,11,12,13,14,15]
  invFun := ![0,1,2,3,7,4,5,6,8,9,10,11,12,13,14,15]
  left_inv := by decide
  right_inv := by decide

lemma step4444_1 : ∀ H : Graph, Anti H s4444 → H.Adj 0 1 → Classified H := by
  intro H h a0
  by_cases a : H.Adj 4 5
  · exact step4444_2 H h a0 a
  have b : H.Adj 5 6 := Classical.byContradiction fun e => a ((h 4 5 (by decide)).mpr e)
  exact liftClass (p := turn4444_1) (step4444_2 _ (repull h turn4444_1 (by decide)) a0 b)

def turn4444_0 : Perm V where
  toFun := ![1,2,3,0,4,5,6,7,8,9,10,11,12,13,14,15]
  invFun := ![3,0,1,2,4,5,6,7,8,9,10,11,12,13,14,15]
  left_inv := by decide
  right_inv := by decide

lemma step4444_0 : ∀ H : Graph, Anti H s4444 → Classified H := by
  intro H h
  by_cases a : H.Adj 0 1
  · exact step4444_1 H h a
  have b : H.Adj 1 2 := Classical.byContradiction fun e => a ((h 0 1 (by decide)).mpr e)
  exact liftClass (p := turn4444_0) (step4444_1 _ (repull h turn4444_0 (by decide)) b)


/-- The nontrivial cycle lengths sum to 16 and are multiples of four. -/
lemma shapes16 (l : Multiset ℕ) (hl : l.sum = 16) (h : ∀ a ∈ l, 4 ∣ a ∧ 4 ≤ a) :
    l = {16} ∨ l = {8,8} ∨ l = {12,4} ∨ l = {8,4,4} ∨ l = {4,4,4,4} := by
  induction l using Multiset.induction_on with
  | empty => simp at hl
  | cons a l _ =>
    rw [Multiset.sum_cons] at hl
    have ha := h a (by simp)
    have aa : a = 4 ∨ a = 8 ∨ a = 12 ∨ a = 16 := by omega
    rcases shapes l (by omega) (fun m hm => h m (by simp [hm])) with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp at hl <;> rcases aa with rfl|rfl|rfl|rfl <;> first | omega | decide

theorem classify (h : IsSelfComplementary G) : Classified G := by
  obtain ⟨s,a⟩ := h
  change Perm V at s
  change Anti G s at a
  have ub := s.sum_cycleType_le
  rw [Fintype.card_fin] at ub
  have lb := a.size
  have hd : 4 ∣ s.cycleType.sum := Multiset.dvd_sum (fun _ hm => (a.four hm).1)
  rcases shapes16 s.cycleType (by omega) (fun _ hm => a.four hm) with e|e|e|e|e
  · exact useType a s16 (e.trans (by decide +kernel))
      (fun _ k => Compact.sound (sound16 k) case16 valid_zero ok_case16)
  · exact useType a s88 (e.trans (by decide +kernel))
      (fun _ k => Compact.sound (sound88 k) case88 valid_zero ok_case88)
  · apply useType a s124 (e.trans (by decide +kernel))
    intro H k
    exact useType (k.odd 1) s4444 (by decide +kernel) step4444_0
  · exact useType a s844 (e.trans (by decide +kernel)) step844_0
  · exact useType a s4444 (e.trans (by decide +kernel)) step4444_0

end Trotignon.Order16

namespace Trotignon
open SimpleGraph

/-- Every minimum counterexample to Conjecture 3.2 is isomorphic to the original G16. -/
theorem unique_minimum :
    IsLeast {n : ℕ | CounterexampleOrder n} 16 ∧
    ∀ G : SimpleGraph (Fin 16), IsSelfComplementary G → ¬ HasInducedC5 G →
      ¬ HasSkewPartition G → ¬ HasSymmetricPartition G → Nonempty (G ≃g G16) := by
  refine ⟨smallest_counterexample, ?_⟩
  intro G h free skew symm
  exact (Order16.classify h).resolve_left fun good => good.elim free (fun p => p.elim skew symm)

#print axioms Trotignon.unique_minimum
end Trotignon
