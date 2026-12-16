import ExpTransfer

/-! Replace four vertices of H16 by a split graph and its complement
in alternation. The remaining twelve vertices stay singletons.
One labelled split graph carries an arbitrary square Boolean matrix. -/
namespace Growth
open SimpleGraph Trotignon Wang Gap

def width (k : ℕ) := (k-3)/2
abbrev Bits (k : ℕ) := Fin (width k) → Fin (width k) → Bool
def sizeAt (k : ℕ) (j : J) := if j = 0 then k-3 else 1
variable {k : ℕ}

def entry (B : Bits k) (x y : ℕ) : Prop :=
  if h : x < width k then
    if g : y < width k then B ⟨x,h⟩ ⟨y,g⟩ = true else False
  else False

def inside (B : Bits k) (x y : ℕ) : Prop :=
  if x < width k then
    if y < width k then True else entry B x (y - width k)
  else
    if y < width k then entry B y (x - width k) else False

theorem inside_symm (B : Bits k) (x y : ℕ) : inside B x y ↔ inside B y x := by
  by_cases hx : x < width k <;> by_cases hy : y < width k <;> simp [inside,hx,hy]

abbrev Layout (k : ℕ) := Fin (4*k) ≃ Space (sizeAt k)
noncomputable def layout (hk : 4 ≤ k) : Layout k :=
  (Fintype.equivFinOfCardEq ((card_space (sizeAt k)).trans
    (congrArg (4 * ·) (by simp [sizeAt]; omega : sizeAt k 0 + sizeAt k 1 +
      sizeAt k 2 + sizeAt k 3 = k)))).symm

variable (e : Layout k) (B : Bits k)
def model : Graph (4*k) where
  Adj x y := x ≠ y ∧ (if (e x).1 = (e y).1 then
      (inside B (e x).2.val (e y).2.val ↔ clique (e x).1)
    else H16.Adj (e x).1 (e y).1)
  symm := by
    constructor
    rintro x y ⟨h,z⟩
    refine ⟨h.symm,?_⟩
    by_cases a : (e x).1 = (e y).1
    · rw [if_pos a] at z
      rw [if_pos a.symm,inside_symm,← congrArg clique a]
      exact z
    · rw [if_neg a] at z
      rw [if_neg (Ne.symm a)]
      exact z.symm
  loopless := ⟨fun _ h => h.1 rfl⟩

def scheme (hk : 4 ≤ k) : Scheme (model e B) := by
  let f := (e.trans (spin (sizeAt k))).trans e.symm
  have shift (x) : (e (f x)).1 = rot (e x).1 := by
    simp only [f,Equiv.trans_apply,Equiv.apply_symm_apply]; rfl
  have pos (x) : (e (f x)).2.val = (e x).2.val := by
    have a := congrArg (fun z : Space (sizeAt k) => z.2.val) (e.apply_symm_apply (spin (sizeAt k) (e x)))
    exact a
  refine { π := fun x => (e x).1, onto := ?_, cross := ?_,
           s := f, shift := shift, anti := ?_ }
  · intro i
    have hp : 0 < sizeAt k (block i) := by unfold sizeAt; split <;> omega
    exact ⟨e.symm ⟨i,⟨0,hp⟩⟩,by simp⟩
  · intro x y a
    change (x ≠ y ∧ _) ↔ _
    rw [and_iff_right (show x ≠ y from fun h => a (by rw [h])),if_neg a]
  · intro x y ne
    change (x ≠ y ∧ _) ↔ ¬ (f x ≠ f y ∧ _)
    rw [and_iff_right ne,and_iff_right (f.injective.ne ne),pos,pos,shift,shift]
    by_cases a : (e x).1 = (e y).1
    · rw [if_pos a,if_pos (congrArg rot a),toggle (e x).1]
      tauto
    · rw [if_neg a,if_neg (rot.injective.ne a)]
      exact Wang.flips _ _ a

theorem belongs (hk : 4 ≤ k) : badW (model e B) ∧ HasSkewPartition (model e B) := by
  let P := scheme e B hk
  refine ⟨⟨⟨P.s,P.anti⟩,?_,P.no_wang⟩,P.toGroups.ordinary_skew⟩
  classical
  let p (x : Fin (4*k)) := decide ((e x).2.val < width k ↔ clique (e x).1)
  apply P.toGroups.no_cycle p
  intro x y ne he hp
  change (e x).1 = (e y).1 at he
  change (x ≠ y ∧ _) ↔ _
  rw [and_iff_right ne,if_pos he]
  simp only [p,he,decide_eq_decide] at hp
  simp only [p,decide_eq_true_eq,he,inside]
  split_ifs <;> tauto

/-- Read each bit from a fixed pair of vertices in group zero. -/
theorem read_bit (i j : Fin (width k)) :
    (model e B).Adj
      (e.symm ⟨0,⟨i.val,by change i.val < k-3; unfold width at *; omega⟩⟩)
      (e.symm ⟨0,⟨width k + j.val,by change width k + j.val < k-3; unfold width at *; omega⟩⟩)
    ↔ B i j = true := by
  change (_ ≠ _ ∧ _) ↔ _
  rw [and_iff_right (by
    intro h
    have u := congrArg (fun x : Space (sizeAt k) => x.2.val) (e.symm.injective h)
    change i.val = width k + j.val at u
    omega)]
  rw [e.apply_symm_apply,e.apply_symm_apply,if_pos rfl]
  change (inside B i.val (width k + j.val) ↔ clique 0) ↔ B i j = true
  have h : ¬ width k + j.val < width k := by omega
  rw [inside,if_pos i.isLt,if_neg h,Nat.add_sub_cancel_left,entry,dif_pos i.isLt,dif_pos j.isLt]
  simp [clique]

theorem model_inj : Function.Injective (model e) := by
  intro A C h
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [← read_bit e A i j,← read_bit e C i j,h]

end Growth
