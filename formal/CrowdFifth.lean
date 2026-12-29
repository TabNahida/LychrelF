import CrowdRatio

/-! Polynomial upper bounds for the two neighbours of a maximum after
raising the normalized quantity to its fifth power. Set u=d+6. Each
right-hand remainder has nonnegative coefficients. -/
namespace DecimalRenewal
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
set_option maxHeartbeats 2000000
variable {x n t l r i j k a b h s d u : Nat} {v : Nat → Frame → Nat}

def minusQ (d : Nat) := 3229+d*(1140+d*(100))

theorem minusExact (d : Nat) : minusQ d ^ 5 =
    100^5*(d+6)^7*(d+5)^3 +
      (1106759650607149+d*(1458829980941700+d*(836981908284500+d*(272860863960000+d*(55247752900000+d*(7108556400000+d*(567010000000+d*(25600000000+d*(500000000))))))))) := by
  unfold minusQ
  grind

def plusQ (d : Nat) := 3949+d*(1260+d*(100))

theorem plusExact (d : Nat) : plusQ d ^ 5 =
    100^5*(d+6)^7*(d+7)^3 +
      (183070798994749+d*(390476199966300+d*(306677919324500+d*(126415659240000+d*(30947968900000+d*(4685763600000+d*(432610000000+d*(22400000000+d*(500000000))))))))) := by
  unfold plusQ
  grind

theorem local_ratio {P Q z : Nat} (pos : 0<u)
    (hi : x^5 * u^3 ≤ y^5 * z^3) (ok : P^5 * z^3 ≤ Q^5 * u^3) :
    P*x ≤ Q*y := by
  apply (Nat.pow_le_pow_iff_left (by decide : 5≠0)).mp
  rw [Nat.mul_pow,Nat.mul_pow]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=3) pos)
  calc
    P^5*x^5*u^3 = P^5*(x^5*u^3) := Nat.mul_assoc _ _ _
    _ ≤ P^5*(y^5*z^3) := Nat.mul_le_mul_left _ hi
    _ = P^5*z^3*y^5 := by ac_rfl
    _ ≤ Q^5*u^3*y^5 := Nat.mul_le_mul_right _ ok
    _ = Q^5*y^5*u^3 := by ac_rfl

theorem last_scale {z y : Nat} (pos : 0<u) (bound : 7*z≤3*u)
    (hi : x^5 * u^3 ≤ y^5 * z^3) :
    1000*x ≤ 602*y := by
  refine local_ratio pos hi ?_
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<7^3)
  calc
    7^3*(1000^5*z^3) = 1000^5*(7*z)^3 := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ 1000^5*(3*u)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound 3)
    _ = (1000^5*3^3)*u^3 := by rw [Nat.mul_pow,Nat.mul_assoc]
    _ ≤ (7^3*602^5)*u^3 := Nat.mul_le_mul_right _ (by decide)
    _ = 7^3*(602^5*u^3) := Nat.mul_assoc _ _ _

theorem neighbors {x y z d : Nat}
    (prev : x^5*(d+6)^3 ≤ y^5*(d+5)^3)
    (next : z^5*(d+6)^3 ≤ y^5*(d+7)^3) :
    100*(d+6)^2*x ≤ minusQ d*y ∧ 100*(d+6)^2*z ≤ plusQ d*y := by
  constructor
  · apply local_ratio (by omega) prev
    rw [Nat.mul_pow,←Nat.pow_mul,minusExact]
    have e : 100^5*((d+6)^(2*5))*(d+5)^3 =
        (100^5*(d+6)^7*(d+5)^3)*(d+6)^3 := by grind
    rw [e,Nat.add_mul]
    omega
  · apply local_ratio (by omega) next
    rw [Nat.mul_pow,←Nat.pow_mul,plusExact]
    have e : 100^5*((d+6)^(2*5))*(d+7)^3 =
        (100^5*(d+6)^7*(d+7)^3)*(d+6)^3 := by grind
    rw [e,Nat.add_mul]
    omega

#print axioms neighbors

theorem slope {x y z c b j d : Nat}
    (prev : x^5*(d+6)^3 ≤ y^5*(d+5)^3)
    (next : z^5*(d+6)^3 ≤ y^5*(d+7)^3)
    (a : x+c=y) (q : y+b=z) (dif : c=b+j) :
    3*y ≤ 5*((d+6)*c) ∧ 22*y ≤ 100*((d+6)*((d+6)*j)) := by
  obtain ⟨lo,hi⟩ := neighbors prev next
  have e : 100*(d+6)^2 = minusQ d+60*(d+6)+11 := by unfold minusQ; grind
  have f : 100*(d+6)^2*2 = minusQ d+plusQ d+22 := by unfold minusQ plusQ; grind
  have y₁ : 100*(d+6)^2*y = minusQ d*y+60*((d+6)*y)+11*y := by
    rw [e,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 60]
  have y₂ : 2*(100*(d+6)^2*y) = minusQ d*y+plusQ d*y+22*y := by
    rw [←Nat.mul_assoc 2,Nat.mul_comm 2,f,Nat.add_mul,Nat.add_mul]
  have y₃ : 100*(d+6)^2*y = 100*(d+6)^2*x + 100*(d+6)^2*c := by rw [←Nat.mul_add,a]
  have y₄ : 100*(d+6)^2*z = 100*(d+6)^2*y + 100*(d+6)^2*b := by rw [←Nat.mul_add,q]
  have y₅ : 100*(d+6)^2*c = 100*(d+6)^2*b + 100*((d+6)*((d+6)*j)) := by
    rw [dif,Nat.mul_add,Nat.mul_assoc 100 _ j,Nat.pow_two,Nat.mul_assoc (d+6) (d+6) j]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0<20*(d+6) by omega)
    have s : 20*(d+6)*(3*y) = 60*((d+6)*y) := by grind
    have h : 20*(d+6)*(5*((d+6)*c))=100*(d+6)^2*c := by grind
    rw [s,h]
    omega
  · omega

theorem no_peak {x y z c b j d m : Nat} (pos : 0<y)
    (prev : x^5*(d+6)^3 ≤ y^5*(d+5)^3)
    (next : z^5*(d+6)^3 ≤ y^5*(d+7)^3)
    (far : 1000*m ≤602*y)
    (a : x+c=y) (q : y+b=z) (dif : c=b+j)
    (cost : 12*((d+8)*c)+6*((d+8)*((d+8)*j))+21*x ≤ 49*m) : False := by
  obtain ⟨f,g⟩ := slope prev next a q dif
  have t := Nat.mul_le_mul (show d+6≤d+8 by omega)
    (Nat.mul_le_mul_right j (show d+6≤d+8 by omega))
  have e : (d+8)*c=(d+6)*c+2*c := by grind
  rw [e] at cost
  omega

#print axioms no_peak

end DecimalRenewal
