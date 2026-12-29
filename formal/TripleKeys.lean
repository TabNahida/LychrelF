import TripleArithmetic

/-! All remaining pair sums at the common third image. Small separate
    declarations bound the amount of reduction needed per kernel check. -/
namespace TripleKeys
set_option maxHeartbeats 0
set_option maxRecDepth 65536

abbrev Profile := Nat × Nat × Nat × Nat
def solutions : List Profile :=
  [(2, 4, 2, 16),
   (2, 4, 7, 2),
   (2, 8, 12, 11),
   (2, 8, 17, 6),
   (6, 14, 2, 2),
   (6, 14, 6, 16),
   (6, 18, 12, 6),
   (6, 18, 16, 11)]

def total (p : Profile) := sig p.1 p.2.1 p.2.2.1 p.2.2.2

def valid (a b c d : Nat) :=
  decide (g3 (sig a b c d) = 477339904267 ↔ (a,b,c,d) ∈ solutions)
def check (a b : Nat) :=
  (List.range 19).all fun c => (List.range 19).all fun d => valid a b c d

theorem row2_0 : check 2 0 := by decide +kernel
theorem row2_1 : check 2 1 := by decide +kernel
theorem row2_2 : check 2 2 := by decide +kernel
theorem row2_3 : check 2 3 := by decide +kernel
theorem row2_4 : check 2 4 := by decide +kernel
theorem row2_5 : check 2 5 := by decide +kernel
theorem row2_6 : check 2 6 := by decide +kernel
theorem row2_7 : check 2 7 := by decide +kernel
theorem row2_8 : check 2 8 := by decide +kernel
theorem row2_9 : check 2 9 := by decide +kernel
theorem row2_10 : check 2 10 := by decide +kernel
theorem row2_11 : check 2 11 := by decide +kernel
theorem row2_12 : check 2 12 := by decide +kernel
theorem row2_13 : check 2 13 := by decide +kernel
theorem row2_14 : check 2 14 := by decide +kernel
theorem row2_15 : check 2 15 := by decide +kernel
theorem row2_16 : check 2 16 := by decide +kernel
theorem row2_17 : check 2 17 := by decide +kernel
theorem row2_18 : check 2 18 := by decide +kernel

theorem row6_0 : check 6 0 := by decide +kernel
theorem row6_1 : check 6 1 := by decide +kernel
theorem row6_2 : check 6 2 := by decide +kernel
theorem row6_3 : check 6 3 := by decide +kernel
theorem row6_4 : check 6 4 := by decide +kernel
theorem row6_5 : check 6 5 := by decide +kernel
theorem row6_6 : check 6 6 := by decide +kernel
theorem row6_7 : check 6 7 := by decide +kernel
theorem row6_8 : check 6 8 := by decide +kernel
theorem row6_9 : check 6 9 := by decide +kernel
theorem row6_10 : check 6 10 := by decide +kernel
theorem row6_11 : check 6 11 := by decide +kernel
theorem row6_12 : check 6 12 := by decide +kernel
theorem row6_13 : check 6 13 := by decide +kernel
theorem row6_14 : check 6 14 := by decide +kernel
theorem row6_15 : check 6 15 := by decide +kernel
theorem row6_16 : check 6 16 := by decide +kernel
theorem row6_17 : check 6 17 := by decide +kernel
theorem row6_18 : check 6 18 := by decide +kernel

theorem batch2 : (List.range 19).all (check 2) := by
  rw [show List.range 19 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] by decide]
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    row2_0, row2_1, row2_2, row2_3, row2_4, row2_5, row2_6, row2_7, row2_8, row2_9,
    row2_10, row2_11, row2_12, row2_13, row2_14, row2_15, row2_16, row2_17, row2_18]

theorem batch6 : (List.range 19).all (check 6) := by
  rw [show List.range 19 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] by decide]
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    row6_0, row6_1, row6_2, row6_3, row6_4, row6_5, row6_6, row6_7, row6_8, row6_9,
    row6_10, row6_11, row6_12, row6_13, row6_14, row6_15, row6_16, row6_17, row6_18]

theorem classified {a b c d : Nat} (ha : a < 19) (hb : b < 19) (hc : c < 19)
    (hd : d < 19) : g3 (sig a b c d) = 477339904267 ↔ (a,b,c,d) ∈ solutions := by
  by_cases h : a = 2 ∨ a = 6
  · have first : (List.range 19).all (check a) := by
      rcases h with rfl|rfl
      · exact batch2
      · exact batch6
    have second := List.all_eq_true.mp first b (List.mem_range.mpr hb)
    have third := List.all_eq_true.mp second c (List.mem_range.mpr hc)
    exact of_decide_eq_true (List.all_eq_true.mp third d (List.mem_range.mpr hd))
  · constructor
    · exact fun g => False.elim (h (restrict hb hc hd ha g))
    · intro f
      have r : solutions.all (fun p => decide (p.1 = 2 ∨ p.1 = 6)) := by decide
      exact False.elim (h (of_decide_eq_true (List.all_eq_true.mp r _ f)))

end TripleKeys
