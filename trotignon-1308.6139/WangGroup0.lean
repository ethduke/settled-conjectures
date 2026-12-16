import WangTrials0
namespace Wang.Count
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def Passed (k : ℕ) := ∃ order data, checkOne k order data = true ∧ List.Nodup order

def Through (n : ℕ) : Prop := ∀ k < n, Passed k

lemma advance {n : ℕ} (h : Through n) (p : Passed n) : Through (n+1) := by
  intro k hk
  by_cases eq : k = n
  · exact eq.symm ▸ p
  exact h k (by omega)

theorem through0 : Through 0 := by intro k h; omega
theorem through1 : Through 1 := advance through0 ⟨_,_,trial0,by decide +kernel⟩
theorem through2 : Through 2 := advance through1 ⟨_,_,trial1,by decide +kernel⟩
theorem through3 : Through 3 := advance through2 ⟨_,_,trial2,by decide +kernel⟩
theorem through4 : Through 4 := advance through3 ⟨_,_,trial3,by decide +kernel⟩
theorem through5 : Through 5 := advance through4 ⟨_,_,trial4,by decide +kernel⟩
theorem through6 : Through 6 := advance through5 ⟨_,_,trial5,by decide +kernel⟩
theorem through7 : Through 7 := advance through6 ⟨_,_,trial6,by decide +kernel⟩
theorem through8 : Through 8 := advance through7 ⟨_,_,trial7,by decide +kernel⟩
theorem through9 : Through 9 := advance through8 ⟨_,_,trial8,by decide +kernel⟩
theorem through10 : Through 10 := advance through9 ⟨_,_,trial9,by decide +kernel⟩
theorem through11 : Through 11 := advance through10 ⟨_,_,trial10,by decide +kernel⟩
theorem through12 : Through 12 := advance through11 ⟨_,_,trial11,by decide +kernel⟩
theorem through13 : Through 13 := advance through12 ⟨_,_,trial12,by decide +kernel⟩
theorem through14 : Through 14 := advance through13 ⟨_,_,trial13,by decide +kernel⟩
theorem through15 : Through 15 := advance through14 ⟨_,_,trial14,by decide +kernel⟩
theorem through16 : Through 16 := advance through15 ⟨_,_,trial15,by decide +kernel⟩
theorem through17 : Through 17 := advance through16 ⟨_,_,trial16,by decide +kernel⟩
theorem through18 : Through 18 := advance through17 ⟨_,_,trial17,by decide +kernel⟩
theorem through19 : Through 19 := advance through18 ⟨_,_,trial18,by decide +kernel⟩
theorem through20 : Through 20 := advance through19 ⟨_,_,trial19,by decide +kernel⟩
theorem through21 : Through 21 := advance through20 ⟨_,_,trial20,by decide +kernel⟩
theorem through22 : Through 22 := advance through21 ⟨_,_,trial21,by decide +kernel⟩
theorem through23 : Through 23 := advance through22 ⟨_,_,trial22,by decide +kernel⟩
theorem through24 : Through 24 := advance through23 ⟨_,_,trial23,by decide +kernel⟩
theorem through25 : Through 25 := advance through24 ⟨_,_,trial24,by decide +kernel⟩
theorem through26 : Through 26 := advance through25 ⟨_,_,trial25,by decide +kernel⟩
theorem through27 : Through 27 := advance through26 ⟨_,_,trial26,by decide +kernel⟩
theorem through28 : Through 28 := advance through27 ⟨_,_,trial27,by decide +kernel⟩
theorem through29 : Through 29 := advance through28 ⟨_,_,trial28,by decide +kernel⟩
theorem through30 : Through 30 := advance through29 ⟨_,_,trial29,by decide +kernel⟩
theorem through31 : Through 31 := advance through30 ⟨_,_,trial30,by decide +kernel⟩
theorem through32 : Through 32 := advance through31 ⟨_,_,trial31,by decide +kernel⟩
theorem through33 : Through 33 := advance through32 ⟨_,_,trial32,by decide +kernel⟩
theorem through34 : Through 34 := advance through33 ⟨_,_,trial33,by decide +kernel⟩
theorem through35 : Through 35 := advance through34 ⟨_,_,trial34,by decide +kernel⟩
theorem through36 : Through 36 := advance through35 ⟨_,_,trial35,by decide +kernel⟩
theorem through37 : Through 37 := advance through36 ⟨_,_,trial36,by decide +kernel⟩
theorem through38 : Through 38 := advance through37 ⟨_,_,trial37,by decide +kernel⟩
theorem through39 : Through 39 := advance through38 ⟨_,_,trial38,by decide +kernel⟩
theorem through40 : Through 40 := advance through39 ⟨_,_,trial39,by decide +kernel⟩
theorem through41 : Through 41 := advance through40 ⟨_,_,trial40,by decide +kernel⟩
theorem through42 : Through 42 := advance through41 ⟨_,_,trial41,by decide +kernel⟩
theorem through43 : Through 43 := advance through42 ⟨_,_,trial42,by decide +kernel⟩
theorem through44 : Through 44 := advance through43 ⟨_,_,trial43,by decide +kernel⟩
theorem through45 : Through 45 := advance through44 ⟨_,_,trial44,by decide +kernel⟩
theorem through46 : Through 46 := advance through45 ⟨_,_,trial45,by decide +kernel⟩
theorem through47 : Through 47 := advance through46 ⟨_,_,trial46,by decide +kernel⟩
theorem through48 : Through 48 := advance through47 ⟨_,_,trial47,by decide +kernel⟩
theorem through49 : Through 49 := advance through48 ⟨_,_,trial48,by decide +kernel⟩
theorem through50 : Through 50 := advance through49 ⟨_,_,trial49,by decide +kernel⟩
theorem through51 : Through 51 := advance through50 ⟨_,_,trial50,by decide +kernel⟩
theorem through52 : Through 52 := advance through51 ⟨_,_,trial51,by decide +kernel⟩
theorem through53 : Through 53 := advance through52 ⟨_,_,trial52,by decide +kernel⟩
theorem through54 : Through 54 := advance through53 ⟨_,_,trial53,by decide +kernel⟩
theorem through55 : Through 55 := advance through54 ⟨_,_,trial54,by decide +kernel⟩
theorem through56 : Through 56 := advance through55 ⟨_,_,trial55,by decide +kernel⟩
theorem through57 : Through 57 := advance through56 ⟨_,_,trial56,by decide +kernel⟩
theorem through58 : Through 58 := advance through57 ⟨_,_,trial57,by decide +kernel⟩
theorem through59 : Through 59 := advance through58 ⟨_,_,trial58,by decide +kernel⟩
theorem through60 : Through 60 := advance through59 ⟨_,_,trial59,by decide +kernel⟩
theorem through61 : Through 61 := advance through60 ⟨_,_,trial60,by decide +kernel⟩
theorem through62 : Through 62 := advance through61 ⟨_,_,trial61,by decide +kernel⟩
theorem through63 : Through 63 := advance through62 ⟨_,_,trial62,by decide +kernel⟩
theorem through64 : Through 64 := advance through63 ⟨_,_,trial63,by decide +kernel⟩
theorem through65 : Through 65 := advance through64 ⟨_,_,trial64,by decide +kernel⟩
theorem through66 : Through 66 := advance through65 ⟨_,_,trial65,by decide +kernel⟩
theorem through67 : Through 67 := advance through66 ⟨_,_,trial66,by decide +kernel⟩
theorem through68 : Through 68 := advance through67 ⟨_,_,trial67,by decide +kernel⟩
theorem through69 : Through 69 := advance through68 ⟨_,_,trial68,by decide +kernel⟩
theorem through70 : Through 70 := advance through69 ⟨_,_,trial69,by decide +kernel⟩
theorem through71 : Through 71 := advance through70 ⟨_,_,trial70,by decide +kernel⟩
theorem through72 : Through 72 := advance through71 ⟨_,_,trial71,by decide +kernel⟩
theorem through73 : Through 73 := advance through72 ⟨_,_,trial72,by decide +kernel⟩
theorem through74 : Through 74 := advance through73 ⟨_,_,trial73,by decide +kernel⟩
theorem through75 : Through 75 := advance through74 ⟨_,_,trial74,by decide +kernel⟩
theorem through76 : Through 76 := advance through75 ⟨_,_,trial75,by decide +kernel⟩
theorem through77 : Through 77 := advance through76 ⟨_,_,trial76,by decide +kernel⟩
theorem through78 : Through 78 := advance through77 ⟨_,_,trial77,by decide +kernel⟩
theorem through79 : Through 79 := advance through78 ⟨_,_,trial78,by decide +kernel⟩
theorem through80 : Through 80 := advance through79 ⟨_,_,trial79,by decide +kernel⟩
theorem through81 : Through 81 := advance through80 ⟨_,_,trial80,by decide +kernel⟩
theorem through82 : Through 82 := advance through81 ⟨_,_,trial81,by decide +kernel⟩
theorem through83 : Through 83 := advance through82 ⟨_,_,trial82,by decide +kernel⟩
theorem through84 : Through 84 := advance through83 ⟨_,_,trial83,by decide +kernel⟩
theorem through85 : Through 85 := advance through84 ⟨_,_,trial84,by decide +kernel⟩
theorem through86 : Through 86 := advance through85 ⟨_,_,trial85,by decide +kernel⟩
theorem through87 : Through 87 := advance through86 ⟨_,_,trial86,by decide +kernel⟩
theorem through88 : Through 88 := advance through87 ⟨_,_,trial87,by decide +kernel⟩
theorem through89 : Through 89 := advance through88 ⟨_,_,trial88,by decide +kernel⟩
theorem through90 : Through 90 := advance through89 ⟨_,_,trial89,by decide +kernel⟩
end Wang.Count
