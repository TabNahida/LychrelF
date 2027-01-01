import MomentDensity

/-! Every non-extreme opposite sum costs a fixed fraction of the possible predecessors. -/
namespace DecimalThreshold
open DecimalMoment
open PellMiddle (tally)
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

variable {P : W → Prop} {r L m d B S E : Nat}

def rank (qs : List Nat) := binary qs+large qs

theorem step (q : Nat) (qs : List Nat) :
    rank (q::qs)=rank qs+(if q=0 ∨ q=18 then 0 else 1) := by
  by_cases a : q=0 ∨ q=18
  · simp [rank,binary,large,options,a]
  by_cases b : q=1 ∨ q=17 <;> simp [rank,binary,large,options,a,b] <;> omega

theorem decay (b : Nat) : 3^b * fib (b+2) ≤ 2*5^b := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    match b with
    | 0 => decide +kernel
    | 1 => decide +kernel
    | b+2 =>
      have p := ih b (by omega)
      have t := ih (b+1) (by omega)
      rw [fibStep (b+2),Nat.mul_add,Nat.pow_succ 3,Nat.mul_right_comm _ 3,
        Nat.mul_right_comm (3^(b+1)) 3,Nat.pow_succ 3,Nat.mul_right_comm _ 3,
        Nat.pow_succ 5]
      rw [Nat.pow_succ 5] at t ⊢
      rw [Nat.pow_succ 3,show b+1+2=b+2+1 by omega] at t
      omega

theorem attenuation (a b : Nat) :
    6^(a+b)*(2^b*fib (a+2)) ≤ 2*5^(a+b)*(2^a*3^b) := by
  have k := Nat.mul_le_mul (decay a)
    (Nat.pow_le_pow_left (show 6*2≤5*3 by decide) b)
  have l := Nat.mul_le_mul_left (2^a) k
  rw [Nat.mul_pow 6 2,Nat.mul_pow 5 3] at l
  rw [Nat.pow_add,Nat.pow_add 5,show 6^a=2^a*3^a by rw [←Nat.mul_pow]]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans l (Nat.le_of_eq (by ac_rfl)))

theorem relax (h : k≤n) (f : 6^n*E≤4*5^n*S) : 6^k*E≤4*5^k*S := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add,Nat.pow_add 5] at f
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0<5 by decide) (n:=d))
  refine Nat.le_trans (Nat.mul_le_mul_right (6^k*E)
    (Nat.pow_le_pow_left (show 5≤6 by decide) d)) ?_
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans f (Nat.le_of_eq (by ac_rfl)))

#print axioms attenuation
end DecimalThreshold
