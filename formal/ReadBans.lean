import ReadLeading

namespace DecimalSeventeen
open DecimalStrip (Gate Cell ten cut factor O W)
open DecimalSignal (At neutral)
open Middle (pair next)
set_option maxHeartbeats 3000000
set_option maxRecDepth 131072
variable {n x y j k t m r i b a p q h l u v d z s w : Nat}

/-- Two impossible strings of width factors, using just two outer columns. -/
def ban7 := [10,1,10,1,10,10,10]
def ban9 := [10,10,1,1,1,10,1,10,10]

theorem first_ban : precheck ban7=false := by decide +kernel
theorem second_ban : precheck ban9=false := by decide +kernel

def clean : List Nat → Bool
  | [] => true
  | d::ds => (d::ds).take 7 != ban7 && (d::ds).take 9 != ban9 && clean ds

theorem trace_take (x n k : Nat) : (trace x n).take k=trace x (min n k) := by
  induction n generalizing x k with
  | zero => simp [trace]
  | succ n ih => cases k <;> simp [trace,ih]

theorem legal_all (p : 0<x) (n : Nat) : clean (trace x n)=true := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [trace,clean]
    simp only [Bool.and_eq_true,bne_iff_ne]
    refine ⟨⟨?_,?_⟩,ih (step_pos p)⟩
    · rw [←trace,trace_take]
      intro h
      have z := real_path_all p (min (n+1) 7)
      simp only [h,first_ban,Bool.false_eq_true] at z
    rw [←trace,trace_take]
    intro h
    have z := real_path_all p (min (n+1) 9)
    simp only [h,second_ban,Bool.false_eq_true] at z

theorem legal (p : 0<x) (_w : 2≤W x) (n : Nat) : clean (trace x n)=true :=
  legal_all p n

end DecimalSeventeen
