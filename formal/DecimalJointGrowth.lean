import DecimalIntegerParents

/-!
Across two consecutive widths, the allowance for shorter parents
can be taken from the larger width and the same-width allowance
from the smaller one.
-/
namespace DecimalAncestor.Rise
open Coded ImagePairs
set_option maxHeartbeats 1400000

def extra (n : Nat) := 2^((n-3)/2)

theorem extraPairs {z : Option D} {q : List Nat}
    (long : 2 ≤ span (middle z) q) :
    cap z q.length = extra (span (middle z) q) := by
  cases z <;> simp only [cap,extra,span,middle,List.length_nil,List.length_singleton] <;>
    congr 1 <;> omega

theorem extraGrow (n : Nat) : extra n ≤ extra (n+1) := by
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem allowance (n : Nat) (h : 2 ≤ n) :
    joint n ≤ maximum n + extra n := by
  by_cases a : n=2
  · subst n;decide
  by_cases e : n%2=0
  · rw [show n=2*(n/2) by omega,jointEven _ (by omega)]
    unfold maximum extra
    rw [ite_eq_left (by omega),show 2*(n/2)/2=n/2 by omega,
        show (2*(n/2)-3)/2=n/2-2 by omega]
    exact Nat.le_refl _
  · rw [show n=2*(n/2)+1 by omega,jointOdd _ (by omega)]
    unfold maximum extra
    rw [ite_eq_right (by omega),show (2*(n/2)+1)/2=n/2 by omega,
        show (2*(n/2)+1-3)/2=n/2-1 by omega]
    exact Nat.sub_le _ _

theorem toEven (r : Nat) (h : 1 ≤ r) : boundOdd r ≤ boundEven (r+1) := by
  have a := increasing (r-1)
  have b := fibStep (r-1)
  rw [show r-1+1=r by omega] at a b
  rw [show r-1+2=r+1 by omega] at b
  unfold boundOdd boundEven
  rw [Nat.add_sub_cancel]
  omega

theorem toOdd (r : Nat) (h : 1 ≤ r) : boundEven r + reduce r ≤ boundOdd r := by
  by_cases low : r=1
  · subst r;decide
  have a := positive (show 1 ≤ r-1 by omega)
  have b := fibStep (r-1)
  rw [show r-1+1=r by omega,show r-1+2=r+1 by omega] at b
  have c := fibStep (r-2)
  rw [show r-2+1=r-1 by omega,show r-2+2=r by omega] at c
  unfold boundOdd boundEven reduce
  split
  · have := positive (show 1 ≤ r-2 by omega)
    unfold loss;split <;> omega
  · omega

theorem adjacent (n : Nat) (h : 2 ≤ n) :
    maximum n + extra (n+1) ≤ joint (n+1) := by
  by_cases e : n%2=0
  · rw [show n=2*(n/2) by omega,jointOdd _ (by omega)]
    unfold maximum extra
    rw [ite_eq_left (by omega), show 2*(n/2)/2=n/2 by omega,
        show (2*(n/2)+1-3)/2=n/2-1 by omega]
    have := toOdd (n/2) (by omega)
    omega
  · rw [show n=2*(n/2)+1 by omega,show 2*(n/2)+1+1=2*(n/2+1) by omega,jointEven _ (by omega)]
    unfold maximum extra
    rw [ite_eq_right (by omega),show (2*(n/2)+1)/2=n/2 by omega,
        show (2*(n/2+1)-3)/2=n/2+1-2 by omega]
    exact Nat.add_le_add_right (toEven (n/2) (by omega)) _

theorem monotone (n : Nat) (h : 1 ≤ n) : joint n ≤ joint (n+1) := by
  by_cases a : n=1
  · subst n;decide
  · have := allowance n (by omega)
    have := adjacent n (by omega)
    have := extraGrow n
    omega

#print axioms adjacent
#print axioms monotone
end DecimalAncestor.Rise
