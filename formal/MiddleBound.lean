import MiddleGrowth
import MiddleDefect

/-!
Centres cannot remain constant in base 2^k + 1, even when the digit
is allowed to change at every step. More generally a divisibility
test on the initial central digit suffices in an arbitrary base.
-/
namespace Middle
open Ordinary (orbit)
variable {b : Nat} (hb : 1 < b)

def Split (n : Nat) :=
  2 ≤ width hb n ∧ ∃ j, 2*j ≤ width hb n+1 ∧ width hb n ≤ 2*j+3 ∧ low hb n j ≠ digit hb n

theorem width_bound {n N r k : Nat} (all : span hb n N) (cap : b ≤ 2^k+1)
    (div : b-1 ∣ 2^r * digit hb n) :
    width hb (orbit b n N)+2 ≤ 2*(width hb n+r) := by
  have start : 2 ≤ width hb n := (all 0 (by omega)).1
  have p := positive hb (n:=n) (by omega)
  by_cases late : r ≤ N
  · have e := extreme hb all late div
    have tail := subspan hb (s:=r) (t:=N-r) all (by omega)
    have endp := extreme_width hb tail e
    rw [←shift,Nat.add_sub_of_le late] at endp
    have := (growth hb p cap r).2.1
    omega
  have := (growth hb p cap N).2.1
  omega

theorem time_bound {n N r k : Nat} (all : span hb n N) (cap : b ≤ 2^k+1)
    (div : b-1 ∣ 2^r * digit hb n) :
    N < (k+2)*(width hb n+2*r-1) := by
  have start : 2 ≤ width hb n := (all 0 (by omega)).1
  have p := positive hb (n:=n) (by omega)
  have h := width_bound hb all cap div
  have a := wait_bound hb p cap N
  have le := Nat.mul_le_mul_left (k+2) (show width hb (orbit b n N)+1 ≤
      width hb n+(width hb n+2*r-1) by omega)
  rw [Nat.mul_add _ (width hb n)] at le
  omega

theorem interrupt {n r k : Nat} (len : 2 ≤ width hb n) (cap : b ≤ 2^k+1)
    (div : b-1 ∣ 2^r * digit hb n) :
    ∃ t, t ≤ (k+2)*(width hb n+2*r-1) ∧ Split hb (orbit b n t) := by
  let N := (k+2)*(width hb n+2*r-1)
  have p := positive hb (n:=n) (by omega)
  apply Classical.byContradiction
  intro miss
  have all : span hb n N := by
    intro t ht
    have size := Nat.le_trans len (growth hb p cap t).1
    refine ⟨size,?_⟩
    intro j u v
    exact Classical.byContradiction (fun h => miss ⟨t,ht,size,j,u,v,h⟩)
  exact Nat.lt_irrefl N (time_bound hb all cap div)

theorem power {n k : Nat} (eq : b = 2^k+1) (len : 2 ≤ width hb n) :
    ∃ t, t ≤ (k+2)*(width hb n+2*k-1) ∧ Split hb (orbit b n t) := by
  apply interrupt hb len (by omega : b ≤ 2^k+1) (r:=k)
  rw [show b-1 = 2^k by omega]
  exact Nat.dvd_mul_right _ _

theorem recurring {n k : Nat} (eq : b = 2^k+1) (p : 0 < n) (T : Nat) :
    ∃ t, T ≤ t ∧ Split hb (orbit b n t) := by
  let s := T+(k+2)
  have len : 2 ≤ width hb (orbit b n s) := by
    have q := wait_bound hb p (Nat.le_of_eq eq) s
    have small : k+2 ≤ (k+2)*width hb n := by
      have a := Nat.mul_le_mul_left (k+2) (width_pos hb p)
      rwa [Nat.mul_one] at a
    by_cases e : width hb (orbit b n s) < 2
    · have a := Nat.mul_le_mul_left (k+2) (show width hb (orbit b n s)+1 ≤ 2 by omega)
      unfold s at *
      omega
    omega
  obtain ⟨t,_,broken⟩ := power hb eq len
  exact ⟨s+t,by unfold s; omega,by rw [shift]; exact broken⟩

#print axioms Middle.width_bound
#print axioms Middle.time_bound
#print axioms Middle.interrupt
#print axioms Middle.power
#print axioms Middle.recurring
end Middle
