import TimingSamples
import SignalRead

namespace DecimalTiming
open DecimalStrip (O W cut factor ten)
open DecimalSignal (mode neutral)
open DecimalStrip.Fast (advance size bit gate)
set_option maxHeartbeats 175000000
set_option maxRecDepth 131072
variable {x j i n r b s : Nat}

def tick (x j i b : Nat) :=
  let d := mode 2 i
  decide ((if bit x (size x)=1 then 10 else 1)=d ∧
    gate x j=neutral d b ∧ x/10^j%10 + (advance x-x)/10^j%10≠9)

def trace (j : Nat) : Nat → Nat → Nat → Nat → Bool
  | _,_,_,0 => true
  | x,i,s,n+1 => tick x j i (s/2^n%2) &&
      trace j (advance x) (i+1) s n

def Reading (x j i b : Nat) : Prop :=
  factor x=mode 2 i ∧ cut x j=neutral (mode 2 i) b ∧ Middle.pair ten x j≠9

theorem trace_ok (e : trace j x i s n=true) (v : r<n) :
    Reading (O x r) j (i+r) (s/2^(n-1-r)%2) := by
  induction n generalizing x i r with
  | zero => omega
  | succ n ih =>
    rw [trace,Bool.and_eq_true] at e
    cases r with
    | zero =>
      change Reading x j i (s/2^n%2)
      simpa only [Reading,factor,Middle.upper,Nat.sub_zero,DecimalStrip.Fast.bit_eq,
        DecimalStrip.Fast.size_eq,DecimalStrip.Fast.gate_eq,Middle.pair,
        DecimalStrip.Fast.high_eq,DecimalStrip.Fast.low_eq,tick,decide_eq_true_eq] using e.1
    | succ r =>
      have z := ih e.2 (r:=r) (by omega)
      rwa [DecimalSignal.later,show i+1+r=i+(r+1) by omega,
        show n-1-r=n+1-1-(r+1) by omega] at z

def left := 1620747978999658995999999999999999999999999999999999996290399900000034100400000000000000000000000000000000000370960009996879758025
def right := 1512168778274949998907995999999999999999999999999999996492299390000109200400000000000000000000000000000350770060999949472878852215
def common := 104522686036590646698

theorem pair67 :
    0<left ∧ 0<right ∧ W left=130 ∧ W right=130 ∧
    (∀ r<67, Reading (O left r) 54 (10+r) (common/2^(66-r)%2) ∧
      Reading (O right r) 54 (27+r) (common/2^(66-r)%2)) ∧
    Reading (O left 67) 54 77 1 ∧ Reading (O right 67) 54 94 0 := by
  have a : trace 54 left 10 (2*common+1) 68=true := by decide +kernel
  have b : trace 54 right 27 (2*common) 68=true := by decide +kernel
  refine ⟨by decide,by decide,?_,?_,?_,trace_ok a (r:=67) (by decide),
    trace_ok b (r:=67) (by decide)⟩
  · rw [DecimalStrip.Fast.size_eq]
    decide +kernel
  · rw [DecimalStrip.Fast.size_eq]
    decide +kernel
  intro r h
  have u := trace_ok a (r:=r) (by omega)
  have v := trace_ok b (r:=r) (by omega)
  rw [show 68-1-r=66-r+1 by omega,Nat.pow_succ,Nat.mul_comm _ 2,
    ←Nat.div_div_eq_div_mul,show (2*common+1)/2=common by omega] at u
  rw [show 68-1-r=66-r+1 by omega,Nat.pow_succ,Nat.mul_comm _ 2,
    ←Nat.div_div_eq_div_mul,show (2*common)/2=common by omega] at v
  exact ⟨u,v⟩

end DecimalTiming
