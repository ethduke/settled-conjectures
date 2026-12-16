import GapBase

/-! Three cut positions in the k−1 gaps give four positive ordered sizes. -/
namespace Gap
open Finset

abbrev Cuts (k : ℕ) := ↥((univ : Finset (Fin (k-1))).powersetCard 3)
variable {k : ℕ}

theorem count_cuts (k : ℕ) : Nat.card (Cuts k) = (k-1).choose 3 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

theorem three (c : Cuts k) : c.val.card = 3 := (mem_powersetCard.mp c.property).2

def bars (c : Cuts k) := c.val.orderEmbOfFin (three c)
def sizes (c : Cuts k) : J → ℕ :=
  ![(bars c 0).val + 1, (bars c 1).val - (bars c 0).val,
    (bars c 2).val - (bars c 1).val, k - 1 - (bars c 2).val]

theorem good_sizes (c : Cuts k) :
    (∀ i, 0 < sizes c i) ∧ sizes c 0 + sizes c 1 + sizes c 2 + sizes c 3 = k := by
  have a : (bars c 0).val < (bars c 1).val := (bars c).strictMono (by decide : (0:Fin 3) < 1)
  have b : (bars c 1).val < (bars c 2).val := (bars c).strictMono (by decide : (1:Fin 3) < 2)
  have d := (bars c 2).isLt
  constructor
  · intro i
    rcases (by decide : ∀ j : J, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i with rfl | rfl | rfl | rfl
    · exact Nat.succ_pos _
    · exact Nat.sub_pos_of_lt a
    · exact Nat.sub_pos_of_lt b
    · exact Nat.sub_pos_of_lt d
  · change (bars c 0).val+1 + ((bars c 1).val-(bars c 0).val) + ((bars c 2).val-(bars c 1).val) + (k-1-(bars c 2).val) = k
    omega

theorem sizes_injective : Function.Injective (sizes (k := k)) := by
  intro c d h
  have a := congrFun h 0
  have b := congrFun h 1
  have z := congrFun h 2
  change (bars c 0).val + 1 = (bars d 0).val + 1 at a
  change (bars c 1).val - (bars c 0).val = (bars d 1).val - (bars d 0).val at b
  change (bars c 2).val - (bars c 1).val = (bars d 2).val - (bars d 1).val at z
  have c1 : (bars c 0).val < (bars c 1).val := (bars c).strictMono (by decide : (0:Fin 3) < 1)
  have c2 : (bars c 1).val < (bars c 2).val := (bars c).strictMono (by decide : (1:Fin 3) < 2)
  have d1 : (bars d 0).val < (bars d 1).val := (bars d).strictMono (by decide : (0:Fin 3) < 1)
  have d2 : (bars d 1).val < (bars d 2).val := (bars d).strictMono (by decide : (1:Fin 3) < 2)
  have eq : (bars c : Fin 3 → Fin (k-1)) = bars d := by
    funext i
    have v : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases v i with rfl | rfl | rfl <;> apply Fin.ext <;> omega
  have r := congrArg Set.range eq
  unfold bars at r
  rw [range_orderEmbOfFin,range_orderEmbOfFin] at r
  exact Subtype.ext (Finset.coe_injective r)
end Gap
