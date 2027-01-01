import MomentGrowth

/-! The two explicit entry rows. No powers of the target width have to be expanded. -/
namespace DecimalMoment
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

open PellMiddle (tally)
open Nine (reaches gap count)

private theorem row {p d n r u : Nat} (c : Nat) (h : p^n*r≤d^n*u) :
    p^n*(9*c*r)≤d^n*(9*(c*u)) := by
  rw [Nat.mul_left_comm,←Nat.mul_assoc 9 c u,Nat.mul_left_comm (d^n)]
  exact Nat.mul_le_mul_left _ h

def abundant (L : Nat) (P : W → Prop) := factor L*10^power L ≤ 9*tally L P

set_option exponentiation.threshold 50000
theorem even {u : Nine.Node} (e : u.states=[1143976384281064])
    (h : ∀ n, 170193^n*1831108351686458958070 ≤ 10000^n*count (0+2*21+2*n) u)
    (n : Nat) : abundant (58+2*n) (reaches (gap (58+2*n))) := by
  let m := 0+2*21+2*n
  have s := Nine.even_copies e m
  rw [show m+16=58+2*n by unfold m;omega,show m+5=gap (58+2*n) by unfold m gap;omega] at s
  unfold abundant power factor
  rw [ite_eq_left (show (58+2*n)%2=0 by omega),ite_eq_left (show (58+2*n)%2=0 by omega)]
  apply Nat.le_trans _ (Nat.mul_le_mul_left 9 s)
  apply round (a:=61547) (p:=170193) (b:=10000) (n:=n) (h:=2770) (c:=9*7938000*1831108351686458958070)
    (by decide) (by decide +kernel) even_rate (by omega)
  exact row 7938000 (h n)

theorem odd {u : Nine.Node} (e : u.states=[1143976384281026])
    (h : ∀ n, 16246^n*72557879279209 ≤ 1000^n*count (1+2*14+2*n) u)
    (n : Nat) : abundant (45+2*n) (reaches (gap (45+2*n))) := by
  let m := 1+2*14+2*n
  have s := Nine.odd_copies e m
  rw [show m+16=45+2*n by unfold m;omega,show m+4=gap (45+2*n) by unfold m gap;omega] at s
  unfold abundant power factor
  rw [ite_eq_right (show ¬(45+2*n)%2=0 by omega),ite_eq_right (show ¬(45+2*n)%2=0 by omega)]
  apply Nat.le_trans _ (Nat.mul_le_mul_left 9 s)
  apply round (a:=60537) (p:=16246) (b:=1000) (n:=n) (h:=1925) (c:=9*364500*72557879279209)
    (by decide) (by decide +kernel) odd_rate (by omega)
  exact row 364500 (h n)

#print axioms even
#print axioms odd
end DecimalMoment
