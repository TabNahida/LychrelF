import CrowdPairing

/-! Integer comparisons for the twelfth-power maximum. -/
namespace DecimalRadii
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
open DecimalRenewal
set_option maxHeartbeats 2400000
variable {x n t l r i j k a b h s d u K m : Nat} {v : Nat → Frame → Nat}

theorem tangent (u : Nat) :
    (12*u+7)^12 = 12^12*u^5*(u+1)^7 +
      (13841287201+u*(284735050992+u*(2684644766496+u*(15340827237120+u*(59171762200320+u*(153383590158336+u*(262186678075392+u*(289724246654976+u*(198967580098560+u*(77293509672960+u*(13002646487040))))))))))) := by
  grind

theorem local_ratio {P Q z : Nat} (pos : 0<u)
    (hi : x^12 * u^7 ≤ y^12 * z^7) (ok : P^12 * z^7 ≤ Q^12 * u^7) :
    P*x ≤ Q*y := by
  apply (Nat.pow_le_pow_iff_left (by decide : 12≠0)).mp
  rw [Nat.mul_pow,Nat.mul_pow]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=7) pos)
  calc
    P^12*x^12*u^7 = P^12*(x^12*u^7) := Nat.mul_assoc _ _ _
    _ ≤ P^12*(y^12*z^7) := Nat.mul_le_mul_left _ hi
    _ = P^12*z^7*y^12 := by ac_rfl
    _ ≤ Q^12*u^7*y^12 := Nat.mul_le_mul_right _ ok
    _ = Q^12*y^12*u^7 := by ac_rfl

theorem slope {c y : Nat} (pos : 0<u)
    (hi : (y+c)^12*u^7 ≤ y^12*(u+1)^7) : 12*(u*c) ≤ 7*y := by
  have ok : (12*u)^12*(u+1)^7 ≤ (12*u+7)^12*u^7 := by
    rw [Nat.mul_pow,tangent]
    calc
      _ = (12^12*u^5*(u+1)^7)*u^7 := by
        rw [show u^12=u^5*u^7 from Nat.pow_add u 5 7]
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have h := local_ratio pos hi ok
  rw [Nat.mul_add,Nat.add_mul,Nat.mul_assoc 12 u c] at h
  omega

theorem small_scale {z y a b q : Nat} (pos : 0<u)
    (den : 0<b) (bound : b*z≤a*u)
    (est : 10000^12 * a^7 ≤ q^12 * b^7)
    (hi : x^12 * u^7 ≤ y^12 * z^7) :
    10000*x ≤ q*y := by
  refine local_ratio pos hi ?_
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=7) den)
  calc
    b^7*(10000^12*z^7) = 10000^12*(b*z)^7 := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ 10000^12*(a*u)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound 7)
    _ = (10000^12*a^7)*u^7 := by rw [Nat.mul_pow,Nat.mul_assoc]
    _ ≤ q^12*b^7*u^7 := Nat.mul_le_mul_right _ est
    _ = b^7*(q^12*u^7) := by ac_rfl

theorem recurrence (cert : Gauge v) (p : 0<x) (w : 2*n+2≤W x)
    (size : 4≤k) (short : 10+k<n) (lim : k≤K) (g : 2*n≤gains x t)
    (few : ∀ s, s≤t → tally n (hole (O x s) 0) ≤ K) :
    69*Y x n t K k ≤
      48*Y x n t K (half k)+49*Y x n t K (delay k)+12*((k-4)*C x n t k) := by
  have u := upper cert p w short t
  have l := lower p (by omega : n≤W x) t size
  have a := init_H p (n:=n) (by omega) K few
  have b : (k+delay k)*n ≤ gains x t*K := by
    rw [Nat.mul_comm]
    have b := Nat.mul_le_mul_left n (show k+delay k≤2*K by unfold delay; omega)
    rw [Nat.mul_left_comm,←Nat.mul_assoc] at b
    exact Nat.le_trans b (Nat.mul_le_mul_right K g)
  unfold Y
  omega

#print axioms slope
#print axioms recurrence
end DecimalRadii
