import CenterTotals

/-! Exact sizes of the sets of supported middles across all
four choices of the two boundary carries. -/
namespace DecimalObstruction
open Coded ImagePairs DecimalAncestor
set_option maxHeartbeats 2300000
variable {u v w l r : W} {x y z b n : Nat} {s t : Cut} {a c : D}

theorem even_stats (k : Nat) :
    total (2*k) degree=2*19^k ∧ total (2*k) diag=10^k ∧
      total (2*k) row=0 ∧ total (2*k) col=0 := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    obtain ⟨a,b,c,d⟩ := totals (2*k)
    rw [Nat.mul_succ,Nat.pow_succ,Nat.pow_succ]
    omega

theorem odd_stats (k : Nat) :
    total (4*k+1) degree=20*19^(2*k) ∧ total (4*k+1) diag=0 ∧
      total (4*k+1) row=0 ∧ total (4*k+1) col=10*162^k := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    obtain ⟨a,b,c,d⟩ := totals (4*k+1)
    obtain ⟨e,f,g,h⟩ := totals (4*k+1+2)
    rw [Nat.mul_succ,Nat.mul_succ 2,Nat.pow_add,Nat.pow_succ,
        show 4*k+4+1=4*k+1+2+2 by omega]
    omega

theorem even (k : Nat) : (accepted (2*k)).length+10^k=2*19^k := by
  rw [amount]
  have h := even_stats k
  have := occupancy (2*k)
  omega

theorem one_mod_four (k : Nat) :
    (accepted (4*k+1)).length+10*162^k=20*19^(2*k) := by
  rw [amount]
  have h := odd_stats k
  have := occupancy (4*k+1)
  omega

theorem three_mod_four (k : Nat) :
    (accepted (4*k+3)).length+90*162^k=20*19^(2*k+1) := by
  rw [amount,Nat.pow_succ]
  have h := odd_stats k
  have u := totals (4*k+1)
  rw [show 4*k+3=4*k+1+2 by omega]
  have := occupancy (4*k+1+2)
  omega

def supportSize : Nat → Nat
  | n => if n%2=0 then 2*19^(n/2)-10^(n/2)
         else 20*19^(n/2)-(if n%4=1 then 10 else 90)*162^(n/4)

theorem closed_form (n : Nat) : (accepted n).length=supportSize n := by
  rw [supportSize]
  split
  · have h := even (n/2)
    rw [show 2*(n/2)=n by omega] at h
    omega
  split
  · have h := one_mod_four (n/4)
    rw [show 4*(n/4)+1=n by omega,show 2*(n/4)=n/2 by omega] at h
    omega
  · have h := three_mod_four (n/4)
    rw [show 4*(n/4)+3=n by omega,show 2*(n/4)+1=n/2 by omega] at h
    omega

#print axioms closed_form
end DecimalObstruction
