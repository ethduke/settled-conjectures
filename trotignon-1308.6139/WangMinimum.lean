import Wang624
import TrotignonMinimality

/-!
# The least positive even counterexample order for Wang's Conjecture 6.24

We reuse the cycle lemmas and pair-orbit encoding of TrotignonMinimality.
A partition leaf now supplies a permutation of its four labels as well.
The complementing permutation is allowed to change under relabelling.
In particular, a 12-cycle can be replaced by its cube.
-/

namespace Wang.Minimality
open Trotignon Trotignon.Minimality Equiv Equiv.Perm SimpleGraph
variable {n : ℕ} {G : SimpleGraph (Fin n)} {s : Perm (Fin n)}

/-- Keep the complementing permutation explicit until we finish relabelling. -/
def Covered (G : SimpleGraph (Fin n)) : Prop :=
  HasInducedC5 G ∨ ∃ p : Fin n → Fin 4, Function.Surjective p ∧
    (Rectangle G p ∨ Diamond G p) ∧ ∃ t : Perm (Fin n), Anti G t ∧
    ∃ τ : Perm (Fin 4), ∀ v, p (t v) = τ (p v)

lemma conclusion (h : Covered G) (free : ¬ HasInducedC5 G) :
    HasPartitionWith G (PreservesParts G) := by
  obtain ⟨p, hp, parts, t, a, τ, e⟩ := h.resolve_left free
  have iso : ∀ u v, Gᶜ.Adj (t u) (t v) ↔ G.Adj u v := by
    intro u v
    by_cases he : u = v
    · subst v; simp
    rw [compl_adj, a u v he, and_iff_right (t.injective.ne he)]
  exact ⟨p, hp, parts, { toEquiv := t, map_rel_iff' := @iso }, τ, e⟩

lemma liftCovered {p : Perm (Fin n)} (h : Covered (pull G p)) : Covered G := by
  rcases h with ⟨x,hi,hx⟩ | ⟨x,hi,part,t,a,τ,e⟩
  · exact .inl ⟨p ∘ x,p.injective.comp hi,hx⟩
  refine .inr ⟨x ∘ p.symm,hi.comp p.symm.surjective,?_,p * t * p⁻¹,?_,τ,?_⟩
  · rcases part with ⟨h01,h02,h32,h31⟩ | ⟨h01,h23⟩
    · left
      refine ⟨?_,?_,?_,?_⟩
      all_goals
        intro i j u v
        first | simpa [pull] using h01 _ _ u v | simpa [pull] using h02 _ _ u v
              | simpa [pull] using h32 _ _ u v | simpa [pull] using h31 _ _ u v
    · right
      refine ⟨?_,?_⟩
      all_goals
        intro i j u v
        first | simpa [pull] using h01 _ _ u v | simpa [pull] using h23 _ _ u v
  · intro i j ne
    simpa [pull] using a _ _ (p.symm.injective.ne ne)
  · intro i
    simpa using e (p.symm i)

lemma byType (h : Anti G s) (t : Perm (Fin n)) (ht : s.cycleType = t.cycleType)
    (f : ∀ H, Anti H t → Covered H) : Covered G := by
  obtain ⟨p,rfl⟩ := isConj_iff.mp (isConj_of_cycleType_eq ht.symm)
  apply liftCovered (p := p)
  apply f
  intro x y hxy
  simpa [pull] using h (p x) (p y) (p.injective.ne hxy)

variable [NeZero n]

lemma cycleCovered {w z : ℕ} (hw : Valid G w) (e : pent n w z = true) : Covered G := by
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

/-- The payload stores 2 bits per label, four 4-bit representatives from bit 32,
and the four images of the labels from bit 48. -/
def partitionTest (s : Perm (Fin n)) (w z : ℕ) (rect : Bool) : Bool :=
  (every fun t : Fin 4 => decide (colour z (vertex n (z >>> 32) t.val) = t)) &&
  (every fun i : Fin n => decide (colour z (s i) = colour (z >>> 48) (colour z i))) &&
  every fun i : Fin n => every fun j : Fin n =>
    let a := colour z i
    let b := colour z j
    if a = 0 ∧ b = 1 then w.testBit (slot i j true)
    else if rect then
      if a = 3 ∧ b = 2 then w.testBit (slot i j true)
      else if (a = 0 ∧ b = 2) ∨ (a = 3 ∧ b = 1) then w.testBit (slot i j false)
      else true
    else if a = 2 ∧ b = 3 then w.testBit (slot i j false)
    else true

lemma partitionCovered {w z : ℕ} {rect : Bool} (a : Anti G s) (hw : Valid G w)
    (e : partitionTest s w z rect = true) : Covered G := by
  simp only [partitionTest, Bool.and_eq_true] at e
  have onto : Function.Surjective (colour (n := n) z) :=
    fun t => ⟨_, of_decide_eq_true (every_ok e.1.1 t)⟩
  let τ : Fin 4 → Fin 4 := colour (z >>> 48)
  have acts (i : Fin n) : colour z (s i) = τ (colour z i) :=
    of_decide_eq_true (every_ok e.1.2 i)
  have surj : Function.Surjective τ := by
    intro t
    obtain ⟨v,rfl⟩ := onto t
    obtain ⟨i,rfl⟩ := s.surjective v
    exact ⟨_, (acts i).symm⟩
  have bij : Function.Bijective τ := ⟨(Finite.injective_iff_surjective).mpr surj, surj⟩
  refine .inr ⟨_,onto,?_,s,a,Equiv.ofBijective τ bij,acts⟩
  have f := fun i j => every_ok (every_ok e.2 i) j
  cases rect
  · right
    refine ⟨?_,?_⟩
    · intro i j hi hj
      exact (hw i j true (by simpa [hi,hj] using f i j)).mpr rfl
    · intro i j hi hj
      exact (hw i j false (by simpa [hi,hj] using f i j)).not.mpr (by decide)
  · left
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      intro i j hi hj
      first
      | exact (hw i j false (by simpa [hi,hj] using f i j)).not.mpr (by decide)
      | exact (hw i j true (by simpa [hi,hj] using f i j)).mpr rfl

def verify (s : Perm (Fin n)) : Tree → ℕ → Bool
  | .leaf z, w =>
    if z % 4 = 0 then pent n w (z >>> 2)
    else partitionTest s w (z >>> 2) (z % 4 == 2)
  | .fork z l r, w =>
    let i := vertex n z 0
    let j := vertex n z 1
    decide (i ≠ j) &&
      (verify s l (w ||| orbit s (z >>> 8) i j false) &&
       verify s r (w ||| orbit s (z >>> 8) i j true))

theorem verify_ok (hn : n ≤ 16) (a : Anti G s) (t : Tree) {w : ℕ} (hw : Valid G w)
    (e : verify s t w = true) : Covered G := by
  induction t generalizing w with
  | leaf z =>
    rw [verify] at e
    split at e
    · exact cycleCovered hw e
    · exact partitionCovered a hw e
  | fork z l r hl hr =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at e
    by_cases h : G.Adj (vertex n z 0) (vertex n z 1)
    · exact hr (hw.union (valid_orbit hn a _ _ _ true e.1 (by simp [h]))) e.2.2
    · exact hl (hw.union (valid_orbit hn a _ _ _ false e.1 (by simp [h]))) e.2.1

end Wang.Minimality

namespace Wang.Minimality
open Trotignon Trotignon.Minimality Trotignon.Minimality.Tree Equiv SimpleGraph
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

-- Reproducible by check_wang.py. Each fork stores (i,j,length) in 4,4,remaining
-- bits. Leaf tags 0,1,2 specify pentagons, diamonds and rectangles respectively.
def cert_s4 : Tree :=
  (fork 1040 (leaf 158831103241617590) (leaf 158906093370606290))

theorem verified_s4 : verify s4 cert_s4 0 = true := by decide +kernel

def cert_s8 : Tree :=
  (fork 2080 (leaf 33918061111204057) (leaf 33993051240358753))

theorem verified_s8 : verify s8 cert_s8 0 = true := by decide +kernel

def cert_s4_4 : Tree :=
  (fork 1088 (fork 1104 (fork 544 (fork 612 (leaf 33918061111250137) (leaf 33918061111293145)) (fork 1120
  (leaf 88103059279961225) (fork 1136 (leaf 88173153146336393) (fork 1040 (fork 1108 (leaf
  158831103241663670) (leaf 158831103241694390)) (fork 1108 (leaf 158906093370821330) (leaf
  158906093370683090)))))) (fork 1120 (leaf 88103059279961225) (fork 1136 (fork 1040 (fork 1108 (leaf
  158831103241832630) (leaf 158831103241694390)) (fork 1108 (leaf 158906093370821330) (leaf
  158906093370790610))) (leaf 88107440146603553)))) (fork 1104 (fork 1120 (fork 1136 (leaf
  88173153146336393) (fork 1040 (fork 1108 (leaf 158831103241663670) (leaf 158831103241801910)) (fork 1108
  (leaf 158906093370652370) (leaf 158906093370683090)))) (leaf 88177534012978721)) (fork 544 (fork 1120
  (fork 1136 (fork 1040 (fork 1108 (leaf 158831103241832630) (leaf 158831103241801910)) (fork 1108 (leaf
  158906093370652370) (leaf 158906093370790610))) (leaf 88107440146603553)) (leaf 88177534012978721)) (fork
  612 (leaf 33993051240192865) (leaf 33993051240281953)))))

theorem verified_s4_4 : verify s4_4 cert_s4_4 0 = true := by decide +kernel

def cert_s8_4 : Tree :=
  (fork 2176 (fork 2192 (fork 2208 (leaf 88385633799407753) (fork 2224 (leaf 88455727692417161) (fork 2064
  (fork 2080 (fork 2096 (fork 1088 (leaf 2950464) (leaf 1459456)) (fork 1176 (leaf 158831103253460150) (leaf
  158831103261324470))) (fork 2096 (fork 1088 (leaf 2950464) (leaf 1459456)) (fork 1176 (leaf
  158831103253460150) (leaf 158831103261324470)))) (fork 2080 (fork 2096 (fork 1176 (leaf
  158906093425840850) (leaf 158906093390451410)) (fork 1088 (leaf 2954304) (leaf 1139776))) (fork 2096 (fork
  1176 (leaf 158906093425840850) (leaf 158906093390451410)) (fork 1088 (leaf 2954304) (leaf 1139776)))))))
  (fork 2208 (leaf 88385633799407753) (fork 2224 (fork 2064 (fork 2080 (fork 2096 (fork 1088 (leaf 2688320)
  (leaf 1443072)) (fork 1176 (leaf 158831103296713910) (leaf 158831103261324470))) (fork 2096 (fork 1088
  (leaf 2688320) (leaf 1443072)) (fork 1176 (leaf 158831103296713910) (leaf 158831103261324470)))) (fork
  2080 (fork 2096 (fork 1176 (leaf 158906093425840850) (leaf 158906093417976530)) (fork 1088 (leaf 2692160)
  (leaf 1138752))) (fork 2096 (fork 1176 (leaf 158906093425840850) (leaf 158906093417976530)) (fork 1088
  (leaf 2692160) (leaf 1138752))))) (leaf 88390014666154529)))) (fork 2192 (fork 2208 (fork 2224 (leaf
  88455727692417161) (fork 2064 (fork 2080 (fork 2096 (fork 1088 (leaf 2164032) (leaf 1475840)) (fork 1176
  (leaf 158831103253460150) (leaf 158831103288849590))) (fork 2096 (fork 1088 (leaf 2164032) (leaf 1475840))
  (fork 1176 (leaf 158831103253460150) (leaf 158831103288849590)))) (fork 2080 (fork 2096 (fork 1176 (leaf
  158906093382587090) (leaf 158906093390451410)) (fork 1088 (leaf 2167872) (leaf 1140800))) (fork 2096 (fork
  1176 (leaf 158906093382587090) (leaf 158906093390451410)) (fork 1088 (leaf 2167872) (leaf 1140800))))))
  (leaf 88460108559163937)) (fork 2208 (fork 2224 (fork 2064 (fork 2080 (fork 2096 (fork 1088 (leaf 2426176)
  (leaf 1492224)) (fork 1176 (leaf 158831103296713910) (leaf 158831103288849590))) (fork 2096 (fork 1088
  (leaf 2426176) (leaf 1492224)) (fork 1176 (leaf 158831103296713910) (leaf 158831103288849590)))) (fork
  2080 (fork 2096 (fork 1176 (leaf 158906093382587090) (leaf 158906093417976530)) (fork 1088 (leaf 2430016)
  (leaf 1141824))) (fork 2096 (fork 1176 (leaf 158906093382587090) (leaf 158906093417976530)) (fork 1088
  (leaf 2430016) (leaf 1141824))))) (leaf 88390014666154529)) (leaf 88460108559163937))))

theorem verified_s8_4 : verify s8_4 cert_s8_4 0 = true := by decide +kernel

def cert_s4_4_4 : Tree :=
  (fork 1088 (fork 1120 (fork 1104 (fork 1168 (fork 1200 (leaf 88103059337895049) (fork 1152 (fork 1136
  (leaf 577600) (fork 1204 (fork 1172 (leaf 88103059315612809) (leaf 158906093390343890)) (fork 1184 (leaf
  88103059311156361) (fork 1172 (leaf 2955328) (leaf 2958400))))) (fork 1204 (fork 1136 (leaf 577600) (fork
  1172 (leaf 88103059315612809) (leaf 158906093390343890))) (leaf 677952)))) (fork 1184 (fork 1152 (leaf
  88103059311156361) (fork 1136 (leaf 577600) (fork 1156 (fork 1172 (fork 1204 (leaf 88103059315612809)
  (fork 1200 (leaf 158906093417869010) (leaf 2266176))) (fork 1204 (leaf 2431040) (fork 1200 (leaf 2436160)
  (leaf 88390014666154529)))) (leaf 694336)))) (fork 1200 (fork 1172 (fork 1136 (leaf 577600) (fork 1204
  (leaf 88103059315612809) (leaf 158906093417869010))) (leaf 710720)) (fork 1204 (fork 1172 (leaf
  88103059315612809) (leaf 2986560)) (fork 1136 (leaf 577600) (fork 1188 (fork 1172 (leaf 2955328) (leaf
  88390014666154529)) (leaf 2954304))))))) (fork 1172 (fork 1204 (leaf 88103059315612809) (fork 1156 (fork
  1136 (fork 1168 (fork 1200 (leaf 88103059337895049) (leaf 158906093390451410)) (fork 1188 (leaf
  88103059288874121) (fork 1200 (leaf 1387648) (leaf 2955840)))) (leaf 1937728)) (fork 1168 (fork 1136 (fork
  1200 (leaf 88103059337895049) (leaf 158906093390451410)) (leaf 1937728)) (leaf 2462016)))) (fork 1200
  (fork 1188 (fork 1156 (leaf 88103059288874121) (fork 1184 (fork 1152 (leaf 88103059311156361) (fork 1136
  (fork 1168 (leaf 1501312) (fork 1204 (leaf 158906093417976530) (leaf 2468928))) (leaf 1937728))) (leaf
  2724160))) (fork 1136 (fork 1168 (leaf 88103059337895049) (fork 1204 (leaf 158906093417976530) (leaf
  1387648))) (leaf 1937728))) (fork 1204 (fork 1188 (fork 1156 (leaf 88103059288874121) (fork 1136 (fork
  1168 (leaf 1385600) (leaf 2986560)) (leaf 1937728))) (leaf 2986304)) (fork 1168 (leaf 2958464) (leaf
  88390014666154529)))))) (fork 1152 (fork 1184 (fork 1136 (fork 1104 (leaf 88173153177531529) (fork 1168
  (fork 1204 (leaf 649280) (fork 1200 (leaf 581696) (fork 1172 (leaf 158906093390451410) (leaf
  88385633799512201)))) (fork 1172 (fork 1200 (leaf 647232) (leaf 3056192)) (fork 1200 (fork 1204 (leaf
  158906093417976530) (leaf 88385633799512201)) (leaf 3056192))))) (fork 1168 (fork 1200 (leaf 581696) (fork
  1188 (fork 1172 (fork 1204 (fork 1104 (leaf 1971264) (leaf 88107440182255137)) (leaf 1976384)) (fork 1204
  (fork 1104 (leaf 158906093390343890) (leaf 1647680)) (leaf 88385633799512201))) (leaf 600128))) (fork 1204
  (fork 1172 (fork 1104 (leaf 2004032) (leaf 88107440182255137)) (fork 1188 (fork 1156 (leaf
  88385633799407753) (leaf 2500992)) (leaf 2435520))) (fork 1200 (fork 1156 (fork 1172 (fork 1104 (leaf
  158906093417869010) (leaf 1649728)) (leaf 88385633799512201)) (leaf 598080)) (leaf 3056192))))) (fork 1188
  (fork 1172 (fork 1104 (fork 1156 (leaf 2707840) (fork 1200 (fork 1168 (fork 1204 (leaf 88455727692417161)
  (leaf 2805888)) (fork 1136 (leaf 709696) (fork 1204 (leaf 2494848) (leaf 158906093417869010)))) (fork 1204
  (leaf 2969984) (fork 1136 (leaf 2707584) (leaf 2957760))))) (fork 1136 (fork 1204 (leaf 1696064) (fork
  1200 (leaf 1695808) (fork 1168 (leaf 158906093390451410) (fork 1156 (leaf 2760064) (leaf 2756672)))))
  (fork 1156 (leaf 88107440155516449) (fork 1204 (leaf 88107440182255137) (leaf 1970496))))) (fork 1168
  (fork 1136 (fork 1104 (fork 1200 (leaf 88173153204270217) (fork 1204 (leaf 660544) (leaf
  88173153155249289))) (fork 1204 (leaf 1696832) (fork 1156 (leaf 2762048) (leaf 2756928)))) (fork 1204
  (fork 1104 (fork 1200 (leaf 599104) (leaf 158906093390343890)) (leaf 1647680)) (leaf 2762176))) (fork 1200
  (fork 1104 (leaf 2806848) (fork 1204 (fork 1136 (leaf 158906093417976530) (fork 1156 (leaf
  88107440155516449) (leaf 1646656))) (leaf 2806336))) (fork 1204 (fork 1104 (leaf 2757696) (fork 1136 (fork
  1156 (leaf 88390014666050081) (leaf 2756672)) (leaf 88107440177798689))) (leaf 88390014666154529)))))
  (leaf 33993051296981857))) (fork 1156 (fork 1188 (fork 1104 (fork 1204 (leaf 2183552) (fork 1168 (fork
  1200 (fork 1136 (leaf 88173153204270217) (leaf 1987648)) (leaf 2249792)) (fork 1172 (fork 1200 (fork 1136
  (leaf 2445440) (leaf 158906093417869010)) (leaf 88390014666050081)) (leaf 3056208)))) (fork 1136 (fork
  1172 (fork 1200 (leaf 1699136) (fork 1204 (leaf 1696080) (fork 1168 (leaf 158906093390451410) (leaf
  88390014666050081)))) (fork 1168 (fork 1204 (leaf 2249088) (leaf 3056208)) (fork 1200 (fork 1204 (leaf
  158906093417976530) (leaf 3056208)) (leaf 88390014666050081)))) (leaf 88107440155516449))) (fork 1184
  (fork 1136 (fork 1104 (fork 1168 (fork 1200 (leaf 88173153204270217) (leaf 676928)) (fork 1172 (leaf
  693312) (fork 1204 (leaf 2183296) (leaf 88173153155249289)))) (fork 1200 (fork 1172 (leaf 1698880) (fork
  1168 (leaf 650304) (fork 1204 (leaf 158906093417976530) (leaf 2265408)))) (fork 1168 (fork 1172 (fork 1204
  (leaf 1697856) (leaf 158906093390451410)) (leaf 2248768)) (leaf 2265152)))) (fork 1204 (fork 1172 (fork
  1104 (fork 1168 (fork 1200 (leaf 88455727692417161) (leaf 3051904)) (leaf 2004032)) (leaf
  88107440182255137)) (fork 1168 (fork 1104 (fork 1200 (leaf 2248832) (leaf 158906093390343890)) (leaf
  1648704)) (leaf 2435520))) (fork 1200 (fork 1168 (leaf 601152) (fork 1104 (fork 1172 (leaf
  158906093417869010) (leaf 2436160)) (leaf 2019648))) (fork 1168 (fork 1104 (leaf 2249792) (leaf 1648704))
  (fork 1104 (fork 1172 (leaf 2266176) (leaf 88390014666154529)) (leaf 88107440177798689)))))) (leaf
  33993051296981857))) (leaf 33993051277321057)))) (fork 1152 (fork 1184 (fork 1168 (fork 1104 (fork 1136
  (leaf 88173153177531529) (fork 1172 (leaf 616512) (fork 1200 (leaf 581696) (fork 1204 (leaf
  158906093390343890) (leaf 88385633799512201))))) (fork 1200 (leaf 581696) (fork 1204 (fork 1156 (fork 1172
  (fork 1136 (leaf 1449088) (leaf 88107440182255137)) (leaf 1452096)) (leaf 1451072)) (fork 1172 (fork 1136
  (leaf 158906093390451410) (leaf 1976640)) (leaf 88385633799512201))))) (fork 1204 (fork 1188 (fork 1156
  (leaf 88385633799407753) (fork 1200 (fork 1136 (fork 1104 (leaf 88173153177531529) (fork 1172 (leaf
  1449088) (leaf 158906093417976530))) (fork 1104 (leaf 614464) (fork 1172 (leaf 88107440182255137) (leaf
  2007296)))) (leaf 3055872))) (fork 1200 (fork 1136 (fork 1104 (leaf 88173153177531529) (fork 1172 (leaf
  1485888) (leaf 158906093417976530))) (leaf 1223744)) (leaf 3056192))) (fork 1172 (fork 1200 (fork 1104
  (fork 1136 (leaf 88173153177531529) (leaf 158906093417869010)) (leaf 1482816)) (leaf 3056192)) (leaf
  88385633799512201)))) (fork 1156 (fork 1188 (fork 1168 (fork 1172 (fork 1104 (fork 1136 (fork 1200 (leaf
  88173153204270217) (leaf 2974784)) (leaf 1139776)) (fork 1204 (leaf 1696080) (fork 1136 (fork 1200 (leaf
  1465472) (leaf 158906093390451410)) (leaf 88107440155516449)))) (leaf 2761984)) (fork 1200 (fork 1204
  (fork 1104 (fork 1172 (leaf 1696080) (leaf 2757888)) (fork 1136 (fork 1172 (leaf 1696080) (leaf
  158906093417976530)) (leaf 88107440155516449))) (fork 1136 (leaf 2809408) (fork 1172 (fork 1104 (leaf
  158906093417869010) (leaf 88107440155516449)) (leaf 3056208)))) (leaf 88390014666050081))) (fork 1120
  (fork 1104 (fork 1136 (fork 1200 (fork 1168 (leaf 88173153204270217) (leaf 711744)) (fork 1172 (leaf
  662592) (fork 1204 (leaf 1138816) (leaf 88173153155249289)))) (fork 1168 (fork 1172 (leaf 1139776) (fork
  1200 (leaf 615488) (fork 1204 (leaf 158906093390343890) (leaf 2759104)))) (fork 1200 (fork 1204 (leaf
  1138752) (fork 1172 (leaf 158906093417869010) (leaf 2807872))) (leaf 2758720)))) (fork 1204 (fork 1172
  (fork 1136 (fork 1200 (fork 1168 (leaf 88455727692417161) (leaf 2496768)) (leaf 1449024)) (leaf
  88107440182255137)) (fork 1200 (fork 1136 (fork 1168 (leaf 1204352) (leaf 158906093417976530)) (leaf
  1155136)) (leaf 2990400))) (fork 1168 (fork 1200 (leaf 631872) (fork 1136 (fork 1172 (leaf
  158906093390451410) (leaf 2991168)) (leaf 1942848))) (fork 1200 (fork 1136 (leaf 2808896) (leaf 1155136))
  (fork 1136 (fork 1172 (leaf 2759744) (leaf 88390014666154529)) (leaf 88107440177798689)))))) (leaf
  33993051296981857))) (leaf 33993051296905057))) (fork 1188 (fork 1156 (fork 1172 (fork 1136 (fork 1204
  (leaf 1696080) (fork 1200 (leaf 2223360) (fork 1168 (fork 1104 (leaf 2974848) (leaf 158906093390451410))
  (leaf 88390014666050081)))) (fork 1104 (fork 1204 (leaf 1696080) (fork 1168 (leaf 1987840) (fork 1200
  (leaf 158906093417869010) (leaf 88390014666050081)))) (leaf 88107440155516449))) (fork 1200 (fork 1204
  (fork 1104 (fork 1184 (fork 1136 (fork 1168 (leaf 88173153204270217) (leaf 2452544)) (leaf 1141824)) (leaf
  2807040)) (fork 1136 (fork 1168 (leaf 1465472) (leaf 158906093417976530)) (leaf 88107440155516449))) (leaf
  3056208)) (fork 1168 (fork 1136 (leaf 3008000) (fork 1204 (fork 1104 (leaf 158906093390343890) (leaf
  88107440155516449)) (leaf 3056208))) (leaf 88390014666050081)))) (fork 1184 (fork 1120 (fork 1104 (fork
  1136 (fork 1168 (fork 1200 (leaf 88173153204270217) (leaf 678976)) (fork 1204 (leaf 695360) (fork 1172
  (leaf 1140864) (leaf 88173153155249289)))) (fork 1200 (fork 1204 (leaf 1141824) (fork 1168 (leaf 617536)
  (fork 1172 (leaf 158906093417869010) (leaf 2267584)))) (fork 1168 (fork 1172 (leaf 1140800) (fork 1204
  (leaf 158906093390343890) (leaf 2250816))) (leaf 2267200)))) (fork 1172 (fork 1204 (fork 1136 (fork 1168
  (fork 1200 (leaf 88455727692417161) (leaf 3053824)) (leaf 1481792)) (leaf 88107440182255137)) (fork 1168
  (fork 1136 (fork 1200 (leaf 1239168) (leaf 158906093390451410)) (leaf 1157184)) (leaf 2468160))) (fork
  1200 (fork 1168 (leaf 633920) (fork 1136 (fork 1204 (leaf 158906093417976530) (leaf 2468928)) (leaf
  1944896))) (fork 1168 (fork 1136 (leaf 2251840) (leaf 1157184)) (fork 1136 (fork 1204 (leaf 2268224) (leaf
  88390014666154529)) (leaf 88107440177798689)))))) (leaf 33993051277321057)) (leaf 33993051296905057)))
  (leaf 33993051277244257))))

theorem verified_s4_4_4 :
    verify s4_4_4 cert_s4_4_4 ((((((0
      ||| orbit s4_4_4 4 0 1 true)
      ||| orbit s4_4_4 2 0 2 true)
      ||| orbit s4_4_4 4 4 5 true)
      ||| orbit s4_4_4 2 4 6 true)
      ||| orbit s4_4_4 4 8 9 true)
      ||| orbit s4_4_4 2 8 10 true) = true := by
  decide +kernel

def cert_mixed : Tree :=
  (fork 1168 (fork 1200 (fork 1104 (fork 1136 (leaf 88173153204270217) (fork 1152 (fork 1088 (fork 1120
  (leaf 88103059337895049) (fork 1184 (leaf 581696) (fork 1188 (fork 1156 (leaf 2020416) (fork 1172 (fork
  1204 (leaf 88455727692417161) (leaf 2805888)) (leaf 599104))) (fork 1156 (leaf 2024512) (leaf
  88455727692521609))))) (fork 1156 (leaf 615488) (fork 1184 (leaf 581696) (fork 1188 (fork 1172 (fork 1204
  (leaf 88455727692417161) (leaf 1238080)) (leaf 2806912)) (leaf 88455727692521609))))) (fork 1188 (fork
  1088 (fork 1156 (leaf 1987712) (fork 1120 (leaf 88103059337895049) (fork 1184 (leaf 1993792) (leaf
  2811392)))) (fork 1184 (leaf 617536) (leaf 2811392))) (fork 1156 (fork 1184 (fork 1204 (fork 1172 (leaf
  88455727692417161) (leaf 2256320)) (leaf 2249856)) (leaf 2811392)) (leaf 88455727692521609))))) (fork 1156
  (fork 1136 (fork 1120 (fork 1088 (leaf 88103059337895049) (fork 1188 (leaf 1465472) (fork 1184 (fork 1152
  (leaf 581696) (leaf 1469504)) (fork 1152 (fork 1204 (fork 1172 (leaf 88455727692417161) (leaf 1204352))
  (leaf 631872)) (leaf 2811392))))) (fork 1184 (leaf 650304) (fork 1188 (leaf 1465472) (fork 1172 (fork 1204
  (leaf 88455727692417161) (leaf 2809216)) (leaf 2811200))))) (fork 1188 (leaf 88107440155516449) (leaf
  2024768))) (fork 1188 (fork 1152 (fork 1136 (fork 1120 (fork 1088 (leaf 88103059337895049) (fork 1184
  (leaf 581696) (leaf 1500224))) (leaf 648256)) (leaf 1994048)) (fork 1184 (fork 1136 (fork 1172 (fork 1204
  (leaf 88455727692417161) (leaf 2256192)) (leaf 1501312)) (leaf 1994048)) (leaf 2811392))) (leaf
  88455727692521609)))) (fork 1172 (fork 1204 (fork 1152 (fork 1104 (fork 1136 (fork 1184 (leaf
  88173153177531529) (leaf 2711680)) (fork 1088 (fork 1120 (leaf 88103059315612809) (leaf 1971264)) (fork
  1156 (leaf 1139776) (leaf 1188928)))) (fork 1136 (fork 1120 (fork 1088 (leaf 88103059315612809) (leaf
  1449024)) (fork 1188 (leaf 1696832) (leaf 1713216))) (leaf 88107440182255137))) (fork 1184 (fork 1156
  (fork 1104 (fork 1088 (fork 1120 (leaf 88103059315612809) (fork 1188 (leaf 2183552) (leaf 3051904))) (leaf
  2189376)) (fork 1136 (fork 1120 (fork 1088 (leaf 88103059315612809) (leaf 3004672)) (leaf 1697856)) (leaf
  88107440182255137))) (fork 1188 (fork 1136 (leaf 3055104) (fork 1104 (fork 1088 (fork 1120 (leaf 2168896)
  (leaf 2969984)) (leaf 1140800)) (leaf 88107440182255137))) (leaf 2811408))) (leaf 88460108559059489)))
  (fork 1120 (fork 1104 (fork 1152 (fork 1136 (fork 1184 (leaf 88173153177531529) (leaf 662592)) (fork 1088
  (fork 1184 (leaf 88103059311156361) (leaf 2955328)) (fork 1156 (leaf 1139776) (leaf 1188928)))) (fork 1088
  (leaf 677952) (fork 1156 (leaf 2249984) (fork 1188 (leaf 2250816) (fork 1184 (leaf 3054080) (leaf
  3037248)))))) (fork 1136 (leaf 158906093390451410) (fork 1156 (fork 1188 (leaf 88107440155516449) (leaf
  1942848)) (fork 1152 (fork 1088 (leaf 1937728) (leaf 1156160)) (fork 1184 (leaf 1943872) (leaf
  88107440204537377)))))) (leaf 33993051266311009))) (fork 1088 (fork 1152 (fork 1120 (fork 1184 (leaf
  88103059311156361) (fork 1104 (fork 1136 (leaf 577600) (fork 1188 (fork 1156 (leaf 88103059288874121)
  (fork 1204 (leaf 158906093390343890) (leaf 2957440))) (leaf 661568))) (fork 1188 (fork 1156 (leaf
  88103059288874121) (leaf 2724160)) (leaf 2696320)))) (fork 1204 (fork 1104 (fork 1136 (fork 1184 (leaf
  88173153177531529) (leaf 660544)) (leaf 158906093390343890)) (fork 1188 (fork 1136 (leaf 1696832) (leaf
  1647680)) (leaf 1713216))) (leaf 33993051266311009))) (fork 1136 (fork 1120 (leaf 675904) (fork 1204 (fork
  1188 (leaf 2252160) (fork 1156 (leaf 2248768) (fork 1184 (leaf 3052032) (leaf 3035200)))) (leaf
  33993051266311009))) (fork 1104 (fork 1204 (leaf 158906093390343890) (fork 1120 (leaf 677952) (leaf
  33993051266311009))) (fork 1188 (fork 1156 (leaf 88107440155516449) (leaf 1986880)) (fork 1184 (fork 1120
  (leaf 1937728) (fork 1156 (leaf 1648704) (leaf 2172992))) (leaf 88107440204537377)))))) (leaf
  33993051266234209)))) (fork 1204 (fork 1172 (fork 1184 (fork 1104 (fork 1136 (fork 1152 (leaf
  88173153177531529) (leaf 2189440)) (fork 1188 (fork 1088 (fork 1120 (leaf 88103059315612809) (leaf
  2004032)) (leaf 2004224)) (fork 1156 (leaf 2451904) (leaf 2811408)))) (fork 1136 (fork 1156 (fork 1120
  (fork 1088 (leaf 88103059315612809) (leaf 1481792)) (leaf 1698112)) (fork 1188 (leaf 2484544) (leaf
  2811408))) (leaf 88107440182255137))) (fork 1152 (fork 1156 (fork 1136 (fork 1120 (fork 1088 (leaf
  88103059315612809) (fork 1200 (fork 1188 (leaf 2480384) (leaf 2496768)) (leaf 3004672))) (fork 1188 (leaf
  1696080) (leaf 2744896))) (fork 1104 (fork 1088 (fork 1120 (leaf 88103059315612809) (leaf 2445696)) (leaf
  1971456)) (leaf 88107440182255137))) (fork 1188 (fork 1104 (leaf 2712128) (fork 1136 (fork 1120 (fork 1088
  (leaf 2723904) (leaf 2480384)) (leaf 1696064)) (leaf 88107440182255137))) (leaf 2811408))) (leaf
  88460108559059489))) (fork 1120 (fork 1188 (fork 1088 (fork 1156 (leaf 88103059288874121) (fork 1104 (fork
  1184 (fork 1152 (leaf 88103059311156361) (leaf 694336)) (leaf 2724416)) (fork 1136 (fork 1184 (fork 1152
  (leaf 88103059311156361) (fork 1200 (leaf 158906093417976530) (leaf 2986496))) (leaf 2723904)) (leaf
  1937728)))) (fork 1200 (fork 1104 (fork 1184 (fork 1136 (leaf 1141888) (leaf 1141824)) (leaf 2807040))
  (fork 1136 (leaf 158906093417976530) (fork 1156 (leaf 88107440155516449) (leaf 1944896)))) (leaf
  33993051266234209))) (fork 1136 (fork 1104 (fork 1184 (fork 1152 (leaf 88173153177531529) (leaf 695360))
  (fork 1156 (fork 1088 (leaf 577600) (fork 1200 (leaf 711744) (leaf 33993051266234209))) (leaf
  88173153181987977))) (fork 1200 (leaf 158906093417976530) (fork 1088 (leaf 2986304) (leaf
  33993051266234209)))) (fork 1088 (leaf 2431424) (fork 1200 (fork 1184 (leaf 1223744) (fork 1152 (leaf
  2496960) (fork 1104 (leaf 2545728) (leaf 88107440204537377)))) (leaf 33993051266234209))))) (leaf
  33993051254514529))) (fork 1088 (fork 1120 (fork 1104 (fork 1184 (fork 1152 (leaf 88103059311156361) (fork
  1156 (fork 1136 (leaf 577600) (fork 1200 (fork 1172 (leaf 158906093417869010) (fork 1188 (leaf
  88103059288874121) (leaf 2435200))) (fork 1172 (fork 1188 (leaf 88390014666050081) (leaf 2955776)) (leaf
  88390014666154529)))) (leaf 694336))) (fork 1136 (leaf 577600) (fork 1188 (fork 1200 (fork 1172 (leaf
  158906093417869010) (leaf 710720)) (fork 1172 (leaf 2955328) (leaf 88390014666154529))) (fork 1172 (fork
  1200 (leaf 158906093417869010) (leaf 2954304)) (leaf 2692160))))) (fork 1156 (fork 1188 (leaf
  88103059288874121) (fork 1136 (fork 1152 (fork 1184 (leaf 88103059311156361) (fork 1200 (leaf 708672)
  (fork 1172 (leaf 2693696) (leaf 88390014666154529)))) (leaf 2464832)) (leaf 1937728))) (fork 1184 (fork
  1172 (leaf 2462016) (fork 1136 (fork 1152 (leaf 88385633799512201) (fork 1200 (leaf 2174080) (leaf
  88390014666154529))) (leaf 1937728))) (fork 1136 (leaf 2726976) (leaf 1937728))))) (fork 1200 (fork 1172
  (fork 1136 (fork 1184 (fork 1104 (fork 1152 (leaf 88173153177531529) (leaf 693312)) (fork 1156 (leaf
  1698880) (leaf 1748032))) (fork 1156 (leaf 2809216) (fork 1188 (leaf 2805824) (fork 1152 (leaf 2695744)
  (leaf 2543680))))) (fork 1104 (leaf 158906093417869010) (fork 1156 (fork 1188 (leaf 88107440155516449)
  (leaf 2019648)) (fork 1152 (leaf 1970496) (fork 1184 (leaf 1649728) (leaf 88107440204537377)))))) (leaf
  33993051254514529)) (leaf 33993051266311009))) (leaf 33993051254437729))))

theorem verified_mixed :
    verify s4_4_4 cert_mixed ((((((0
      ||| orbit s4_4_4 4 0 1 true)
      ||| orbit s4_4_4 2 0 2 true)
      ||| orbit s4_4_4 4 4 5 true)
      ||| orbit s4_4_4 2 4 6 true)
      ||| orbit s4_4_4 4 8 9 true)
      ||| orbit s4_4_4 2 8 10 false) = true := by
  decide +kernel


-- Normalize the three four-cycles, transporting the symmetry witness too.
variable {G : Graph12}

def ReducedW : Prop :=
  ∀ G : Graph12, Anti G s4_4_4 → G.Adj 0 1 → G.Adj 4 5 → G.Adj 8 9 →
    G.Adj 0 2 → G.Adj 4 6 → Covered G

def AlignedW : Prop :=
  ∀ G : Graph12, Anti G s4_4_4 → G.Adj 0 1 → G.Adj 4 5 → G.Adj 8 9 → Covered G

/-- A block exchange places two present opposite pairs first. -/
lemma majorityW (f : ReducedW) (a : Anti G s4_4_4)
    (u : G.Adj 0 1) (v : G.Adj 4 5) (w : G.Adj 8 9)
    (h : (G.Adj 0 2 ∧ G.Adj 4 6) ∨ (G.Adj 0 2 ∧ G.Adj 8 10) ∨
        (G.Adj 4 6 ∧ G.Adj 8 10)) : Covered G := by
  rcases h with ⟨i,j⟩|⟨i,k⟩|⟨j,k⟩
  · exact f G a u v w i j
  · exact liftCovered (p := swap12) (f _ (reindex a swap12 (by decide)) u w v i k)
  · exact liftCovered (p := swap02) (f _ (reindex a swap02 (by decide)) w v u k j)

/-- Reversing all three cycles preserves the first edges and flips every opposite pair. -/
lemma alignW (f : ReducedW) : AlignedW := by
  intro G a u v w
  by_cases h : (G.Adj 0 2 ∧ G.Adj 4 6) ∨ (G.Adj 0 2 ∧ G.Adj 8 10) ∨
        (G.Adj 4 6 ∧ G.Adj 8 10)
  · exact majorityW f a u v w h
  refine liftCovered (p := revAll) (majorityW f (reindex (inverse a) revAll (by decide))
    u.symm v.symm w.symm ?_)
  change (G.Adj 1 3 ∧ G.Adj 5 7) ∨ (G.Adj 1 3 ∧ G.Adj 9 11) ∨ (G.Adj 5 7 ∧ G.Adj 9 11)
  have e0 : G.Adj 0 2 ↔ ¬ G.Adj 1 3 := a 0 2 (by decide)
  have e1 : G.Adj 4 6 ↔ ¬ G.Adj 5 7 := a 4 6 (by decide)
  have e2 : G.Adj 8 10 ↔ ¬ G.Adj 9 11 := a 8 10 (by decide)
  tauto

/-- Shift the starting point of each four-cycle independently. -/
lemma normalizeW (f : ReducedW) : ∀ G : Graph12, Anti G s4_4_4 → Covered G := by
  have step2 : ∀ G : Graph12, Anti G s4_4_4 → G.Adj 0 1 → G.Adj 4 5 → Covered G := by
    intro H a u v
    by_cases w : H.Adj 8 9
    · exact alignW f H a u v w
    have e : H.Adj 9 10 := Classical.byContradiction fun h => w ((a 8 9 (by decide)).mpr h)
    exact liftCovered (p := turn2) (alignW f _ (reindex a turn2 (by decide)) u v e)
  have step1 : ∀ G : Graph12, Anti G s4_4_4 → G.Adj 0 1 → Covered G := by
    intro H a u
    by_cases v : H.Adj 4 5
    · exact step2 H a u v
    have e : H.Adj 5 6 := Classical.byContradiction fun h => v ((a 4 5 (by decide)).mpr h)
    exact liftCovered (p := turn1) (step2 _ (reindex a turn1 (by decide)) u e)
  intro H a
  by_cases u : H.Adj 0 1
  · exact step1 H a u
  have e : H.Adj 1 2 := Classical.byContradiction fun h => u ((a 0 1 (by decide)).mpr h)
  exact liftCovered (p := turn0) (step1 _ (reindex a turn0 (by decide)) e)

lemma reducedW_ok : ReducedW := by
  intro G a u v w i j
  have z := (valid_zero (G := G)).union
    (valid_orbit (by decide) a 4 0 1 true (by decide) (by simp [u]))
  have z := z.union (valid_orbit (by decide) a 2 0 2 true (by decide) (by simp [i]))
  have z := z.union (valid_orbit (by decide) a 4 4 5 true (by decide) (by simp [v]))
  have z := z.union (valid_orbit (by decide) a 2 4 6 true (by decide) (by simp [j]))
  have z := z.union (valid_orbit (by decide) a 4 8 9 true (by decide) (by simp [w]))
  by_cases k : G.Adj 8 10
  · exact verify_ok (by decide) a cert_s4_4_4
      (z.union (valid_orbit (by decide) a 2 8 10 true (by decide) (by simp [k]))) verified_s4_4_4
  · exact verify_ok (by decide) a cert_mixed
      (z.union (valid_orbit (by decide) a 2 8 10 false (by decide) (by simp [k]))) verified_mixed

theorem below {n : ℕ} (hp : 0 < n) (he : Even n) (hn : n < 16)
    (G : SimpleGraph (Fin n)) (h : IsSelfComplementary G) : Covered G := by
  obtain ⟨s,hs⟩ := h
  change Perm (Fin n) at s
  change Anti G s at hs
  have ub := s.sum_cycleType_le
  rw [Fintype.card_fin] at ub
  have lb := hs.size
  have hd : 4 ∣ s.cycleType.sum := Multiset.dvd_sum (fun _ hm => (hs.four hm).1)
  obtain ⟨k,hk⟩ := he
  rcases shapes s.cycleType (by omega) (fun _ hm => hs.four hm) with e|e|e|e|e|e|e
  all_goals simp [e] at ub lb
  · omega
  · have : n = 4 := by omega
    subst this
    exact byType hs s4 (e.trans type_s4.symm)
      (fun _ a => verify_ok (by decide) a cert_s4 valid_zero verified_s4)
  · have : n = 8 := by omega
    subst this
    exact byType hs s8 (e.trans type_s8.symm)
      (fun _ a => verify_ok (by decide) a cert_s8 valid_zero verified_s8)
  · have : n = 8 := by omega
    subst this
    exact byType hs s4_4 (e.trans type_s4_4.symm)
      (fun _ a => verify_ok (by decide) a cert_s4_4 valid_zero verified_s4_4)
  · have : n = 12 := by omega
    subst this
    -- A partition need only be preserved by *some* antimorphism.
    apply byType hs s12 (e.trans type_s12.symm)
    intro H a
    exact byType (a.odd 1) s4_4_4 (by decide +kernel) (normalizeW reducedW_ok)
  · have : n = 12 := by omega
    subst this
    exact byType hs s8_4 (e.trans type_s8_4.symm)
      (fun _ a => verify_ok (by decide) a cert_s8_4 valid_zero verified_s8_4)
  · have : n = 12 := by omega
    subst this
    exact byType hs s4_4_4 (e.trans type_s4_4_4.symm) (normalizeW reducedW_ok)

end Wang.Minimality

namespace Wang
open Trotignon

/-- Exactly the positive even orders where Wang's conclusion can fail. -/
def CounterexampleOrder624 (n : ℕ) : Prop :=
  0 < n ∧ Even n ∧ ∃ G : SimpleGraph (Fin n), IsSelfComplementary G ∧
    ¬ HasInducedC5 G ∧ ¬ HasPartitionWith G (PreservesParts G)

theorem below_sixteen624 {n : ℕ} (hp : 0 < n) (he : Even n) (hn : n < 16)
    (G : SimpleGraph (Fin n)) (hs : IsSelfComplementary G) (free : ¬ HasInducedC5 G) :
    HasPartitionWith G (PreservesParts G) :=
  Minimality.conclusion (Minimality.below hp he hn G hs) free

theorem no_smaller624 {n : ℕ} (h : CounterexampleOrder624 n) : 16 ≤ n := by
  obtain ⟨hp,he,G,hs,free,bad⟩ := h
  by_contra! hn
  exact bad (below_sixteen624 hp he hn G hs free)

/-- Wang's Conjecture 6.24 fails first at 16 vertices. -/
theorem smallest_counterexample624 : IsLeast {n : ℕ | CounterexampleOrder624 n} 16 := by
  obtain ⟨hp,he,hs,free,bad⟩ := G16_counterexample624
  exact ⟨⟨hp,he,G16,hs,free,bad⟩, fun _ h => no_smaller624 h⟩

#print axioms Wang.below_sixteen624
#print axioms Wang.no_smaller624
#print axioms Wang.smallest_counterexample624

end Wang
