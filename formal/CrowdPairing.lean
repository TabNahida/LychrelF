import CrowdRadii

/-! Sum in pairs from the middle towards both endpoints.
The extra columns at one radius pay for the first difference of C. -/
namespace DecimalRadii
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
open DecimalRenewal
set_option maxHeartbeats 2400000
variable {x n t l r i j k a b h s d u K m : Nat} {v : Nat → Frame → Nat}

theorem pair (p : 0<x) (w : n≤W x) (t : Nat)
    (km : k=a+m) (ab : m≤a) (lo : r<m) :
    4*C x n t (a+r+1) + 2*r*C x n t (a+r+1) ≤
    B x n t k (m-(r+1)) + B x n t k (a+r) + 2*(r+1)*C x n t (a+r+1+1) := by
  have eq : level k (m-(r+1))=a+r+1 := by unfold level; omega
  have le : level k (a+r) ≤ a+r+1 := by unfold level; omega
  have bound := monotone p w t le
  have mult := Nat.mul_le_mul_right (J x n t (a+r+1))
    (show 2*(r+1) ≤ a+r+1-(m-(r+1)) by omega)
  have q := Nat.mul_le_mul_left (2*(r+1)) (Nat.le_of_eq (difference p w t (a+r+1)))
  have f : 2*(r+1)*C x n t (a+r+1) =
      2*r*C x n t (a+r+1) + 2*C x n t (a+r+1) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]
  rw [Nat.mul_add (2*(r+1)),f] at q
  unfold B
  rw [eq]
  omega

theorem partial_sum (p : 0<x) (w : n≤W x) (t : Nat)
    (km : k=a+m) (ab : m≤a) (lo : r≤m) :
    4*F x n t (a+r+1) + acc (m-r) (B x n t k) ≤
    4*F x n t (a+1) + acc (a+r) (B x n t k) + 2*r*C x n t (a+r+1) := by
  induction r with
  | zero =>
    have z : acc m (B x n t k)≤acc a (B x n t k) := longer ab
    simp only [Nat.add_zero,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul]
    omega
  | succ r ih =>
    have e := ih (by omega)
    have b := pair p w t km ab lo
    rw [show m-r=m-(r+1)+1 by omega,acc_next] at e
    rw [←Nat.add_assoc a r 1,delta x n t (a+r+1),acc_next _ (a+r)]
    omega

def half (k : Nat) := k-k/2+1

theorem lower (p : 0<x) (w : n≤W x) (t : Nat) (size : 4≤k) :
    12*F x n t k ≤ 7*S x n t k + 12*F x n t (half k) + 3*((k-4)*C x n t k) := by
  have a := partial_sum p w t (show k=k-k/2+k/2 by omega) (by omega)
    (r:=k/2) (by omega)
  rw [show k-k/2+k/2=k by omega,Nat.sub_self,acc_zero,delta] at a
  have b := Nat.mul_le_mul (show 2*(k/2)≤k by omega)
    (monotone p w t (show k≤k+1 by omega))
  have c : k*C x n t k=(k-4)*C x n t k + 4*C x n t k := by
    rw [←Nat.add_mul,show k-4+4=k by omega]
  have e := scales x n t k
  unfold half
  omega

#print axioms lower
end DecimalRadii
