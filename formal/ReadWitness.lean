import ReadAfter

namespace DecimalSeventeen
open DecimalStrip (Gate Cell ten cut factor O W)
open DecimalSignal (At neutral)
open Middle (pair next)
set_option maxHeartbeats 3000000
set_option maxRecDepth 131072
variable {n x y j k t m r i b a p q h l u v d z s w : Nat}

open DecimalStrip.Fast (orbit advance size bit gate)

def twin (x j k : Nat) :=
  let d := if bit x (size x)=1 then 10 else 1
  let b := (gate x j).c
  decide (b≤1 ∧ gate x j=neutral d b ∧ gate x k=neutral d b)

def twins (j k : Nat) : Nat → Nat → Bool
  | _,0 => true
  | x,n+1 => twin x j k && twins j k (advance x) n

theorem twins_ok (a : twins j k x n=true) : Agree x j x k n := by
  intro t h
  induction n generalizing t x with
  | zero => omega
  | succ n ih =>
    rw [twins,Bool.and_eq_true] at a
    cases t with
    | zero =>
      have v : (cut x j).c≤1 ∧ cut x j=neutral (factor x) (cut x j).c ∧
          cut x k=neutral (factor x) (cut x j).c := by
        simpa only [factor,Middle.upper,Nat.sub_zero,DecimalStrip.Fast.bit_eq,
          DecimalStrip.Fast.size_eq,DecimalStrip.Fast.gate_eq,twin,decide_eq_true_eq]
          using a.1
      exact ⟨_,v.1,rfl,v.2⟩
    | succ t =>
      rw [←DecimalSignal.later]
      exact ih a.2 t (by omega)

def witness := 1312599999917499937999999995299091430999999959999699099537040690729915999999091999999999606969227138994999992700840000009080000000003930307728610050000000000004700908569000000040000300900462959300097600093987200000

theorem sixteen : 0<witness ∧ W witness=214 ∧
    Agree witness 44 witness 88 16 ∧ Q witness 44=5 ∧ Q witness 88=6 ∧
    Q (O witness 15) 44=11 ∧ Q (O witness 15) 88=18 ∧
    Q (O witness 16) 44=2 ∧ Q (O witness 16) 88=17 := by
  refine ⟨by decide,?_,twins_ok (by decide +kernel),?_⟩
  · rw [DecimalStrip.Fast.size_eq]
    decide +kernel
  simp only [Q,pair,DecimalStrip.Fast.orbit_eq,DecimalStrip.Fast.high_eq,
    DecimalStrip.Fast.low_eq]
  decide +kernel

end DecimalSeventeen
