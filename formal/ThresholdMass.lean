import ThresholdRate

/-! An extra weight t on either extreme sum. Every other pair has 98 ordered choices altogether. -/
namespace DecimalThreshold
open DecimalMoment
open PellMiddle (tally)
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

variable {P : W → Prop} {r L m d B S E : Nat}

def rebate (t q : Nat) := if q=0 ∨ q=18 then t else 1
def load (t : Nat) (qs : List Nat) := t^(qs.length-rank qs)*DecimalMiddle.ways qs

theorem short_rank (qs : List Nat) : rank qs≤qs.length := by
  induction qs with
  | nil => decide +kernel
  | cons q qs ih => rw [step,List.length_cons];split <;> omega

theorem push (t q : Nat) (qs : List Nat) :
    load t (q::qs)=(rebate t q*(tiles q).length)*load t qs := by
  have s := short_rank qs
  rw [load,load,DecimalMiddle.ways,step,List.length_cons,rebate]
  split
  · rw [show qs.length+1-(rank qs+0)=qs.length-rank qs+1 by omega,Nat.pow_succ];ac_rfl
  rw [show qs.length+1-(rank qs+1)=qs.length-rank qs by omega,Nat.one_mul];ac_rfl

theorem choices (t : Nat) :
    add alphabet (fun q => rebate t q*(tiles q).length)=2*t+98 := by
  let f := fun q => if q=0 ∨ q=18 then 1 else 0
  let g := fun q => if q=0 ∨ q=18 then 0 else (tiles q).length
  have w : add alphabet f=2 ∧ add alphabet g=98 := by decide +kernel
  have e (q : Nat) : rebate t q*(tiles q).length=f q*t+g q := by
    unfold rebate f g
    split
    · next p =>
      have i : (tiles q).length=1 := by rcases p with rfl|rfl <;> decide +kernel
      simp [i]
    simp
  simp only [e,add_sum,right,w.1,w.2]

theorem total (t n : Nat) :
    add (profiles n) (load t)=(2*t+98)^n := by
  induction n with
  | zero => simp [DecimalMoment.add,profiles,load,DecimalMiddle.ways]
  | succ n ih =>
    rw [profiles,nest]
    simp only [add_map,push,right,choices,ih,Nat.pow_succ,Nat.mul_comm]

theorem cost (t : Nat) (h : 0<t) (l : rank qs≤k) :
    t^qs.length * DecimalMiddle.ways qs ≤ t^k * load t qs := by
  rw [load,←Nat.mul_assoc,←Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h (by omega))

#print axioms total
end DecimalThreshold
