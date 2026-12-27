import FifthDigits

/-! A tight four-pair loop for every base in the band. Its innermost carry is free. -/
namespace MersenneRate
open EndpointGrowth hiding credit
open FourPair DyadicGap
set_option maxHeartbeats 2000000
variable {b r t m n g k x y a h u v j f d l i : Nat} {c e p q z : Port} {X Y Z W : Frame}

namespace Cycle

def pt (s q u v : Nat) : Rim := ⟨⟨s,q⟩,u,v⟩
def node (b p : Nat) := pt (2*p) (2*p-1) (2*b-(6*p+1)) (2*b-(14*p+1))
def tail (p : Nat) := pt (4*p) (4*p-1) (4*p-4) (4*p-5)
def gate (b : Nat) := pt (b+1) (b-1) (b-7) (b-8)

macro "check_cycle" : tactic =>
  `(tactic| (simp [node,tail,gate,pt,Valid,Flat,Quiet,Rise,Jump,Cell,Gate,Out] <;> omega))

theorem prefixRun (size : 8*2^t≤b+1) (hb : 31≤b) :
    Strip b (node b 1) (node b (2^t)) t := by
  induction t with
  | zero => exact .empty (by check_cycle)
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^t)] at size ⊢
    have pos := Nat.two_pow_pos t
    refine (ih (by omega)).snoc ?_
    refine .make 0 1 0 1 1 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> check_cycle

theorem four (band : Band b r) : Block b (node b 1) (node b 1) (r+2) := by
  have size := band.size
  have total := band.exactB
  have start := prefixRun (t:=r) (b:=b) (by omega) size.2
  have step1 : Stable b (node b (2^r)) (tail (2^r)) := by
    refine .make 0 1 0 0 1 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> check_cycle
  have step2 : Stable b (tail (2^r)) (gate b) := by
    refine .make 0 0 0 0 0 1 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> check_cycle
  refine ⟨gate b,(start.snoc step1).snoc step2,?_⟩
  refine .make 0 0 1 0 0 0 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> check_cycle

#print axioms four
end Cycle
end MersenneRate
