import CrowdRatio

/-! A window only has to survive the unused part of the past horizon.
Match the first and last thirds of the integer rescaling in pairs,
keeping the endpoint term in the summation by parts. -/
namespace DecimalRadii
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
open DecimalRenewal
set_option maxHeartbeats 2400000
variable {x n t l r i j k a b h s d u K m : Nat} {v : Nat → Frame → Nat}

def level (k s : Nat) := max s (k-s)

noncomputable def B (x n t k s : Nat) :=
  C x n t (level k s) + (level k s-s) * J x n t (level k s)

noncomputable def D (x n t k h : Nat) :=
  totalAt x n t (10+k) fun y l => Claim y l (h+1)

noncomputable def S (x n t k : Nat) := acc (delay k) (D x n t k)

/-- Seven copies of each width can pay three copies of each column.
The chosen birth length must both fit the margins and reach the
remaining width. Both inequalities include the rounding constants. -/
theorem single_level (x n t : Nat) (bound : j<k*3) :
    B x n t k (j/3) ≤ D x n t k (j/7) := by
  let i := level k (j/3)
  let h := j/7+1
  have fit : west h+east h ≤ 10+i := by unfold i h level west east; omega
  have spare' : i-j/3 ≤ spare (10+i) h := by unfold spare i h level west east; omega
  have horizon : span (10+k)≤h+span (10+i) := by unfold span i h level; omega
  have ok : i≤k := by unfold i level; omega
  have bound (y : Nat) : tally n (Fresh y (10+i)) + (i-j/3)*tally n (Initial y (10+i)) ≤
      tally n (Claim y (10+k) h) := by
    apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ spare') _)
    apply Nat.le_trans (level_fee y _ _ n fit)
    exact enlarge fun _ _ e => ⟨10+i,by omega,by omega,horizon,e⟩
  have q := acc_le (n:=t) fun s _ => bound (O x s)
  rw [acc_add,acc_mul] at q
  exact q

theorem scales (x n t k : Nat) :
    3*acc k (B x n t k) ≤ 7*S x n t k := by
  unfold S
  rw [←copies (B x n t k) (by decide : 0<3),←copies (D x n t k) (by decide : 0<7)]
  apply Nat.le_trans _ (longer (i:=k*3) (by unfold delay; omega))
  exact acc_le fun _ hj => single_level _ _ _ hj

theorem upper (cert : Gauge v) (p : 0<x) (w : 2*n+2≤W x)
    (short : 10+k<n) (t : Nat) :
    28*S x n t k + 21*F x n t k ≤
      28*H x n t+28*((k+delay k)*n)+49*F x n t (delay k) := by
  have a : S x n t k ≤ delay k*n + sheet x n t (10+k) Marked := by
    unfold S D totalAt area
    rw [←delayed,acc_swap]
    exact flexible cert p w short t
  have e := stock_total cert p (n:=n) (k:=k) (by omega) t
  have g := rescale p (n:=n) (by omega) t k
  rw [Nat.add_mul k]
  omega

#print axioms single_level
#print axioms upper
end DecimalRadii
