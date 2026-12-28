import PhaseColours

/-! One and two bits of lookahead give stronger bounds for odd periods. -/
namespace Cadence.Uniform
open Arithmetic
set_option maxHeartbeats 4600000
variable {a g d j l t n q p r : Nat} {m : Int} {F : Flow a g d m}

namespace Split
variable (s : Split F l j t q n) (v : Rail F)
include s v

theorem scaled (h i k : Nat)
    (same : v.f j (h+t*i+1) = v.f j (h+t*k+1)) :
    F.x (j+1) (h+1+t*i)-F.x (j+1) (h+1+t*k)=
    (a:Int)*(F.x (j+1) (h+t*i)-F.x (j+1) (h+t*k)) := by
  have dep : j<d := Nat.lt_of_lt_of_le s.active s.depth
  have u := v.repeats (Nat.le_of_lt dep) s.old
  have link (r : Nat) :
      (a:Int)*F.x (j+1) (h+t*r) = F.x (j+1) (h+1+t*r) - a*F.x j h +
        m*(2*v.R j h+v.f j (h+t*r+1)) := by
    rw [v.simple dep ((F.good v.borders dep).2 (by omega)),
      u.r.roll,u.x.roll,Nat.add_right_comm]
  rw [Int.mul_sub,link i,link k,same]
  omega

theorem width (h i k : Nat) :
    ((a-1:Nat):Int)*(F.x (j+1) (h+t*i)-F.x (j+1) (h+t*k))≤m := by
  have dep : j<d := Nat.lt_of_lt_of_le s.active s.depth
  rw [Int.natCast_sub (by have := F.large; omega),Int.natCast_one]
  exact v.narrow dep ((F.good v.borders dep).2 (by omega))
    (v.repeats (Nat.le_of_lt dep) s.old) h i k

theorem single : (a-1)*a*((q-1)/2) ≤ n := by
  have dep : j<d := Nat.lt_of_lt_of_le s.active s.depth
  have := F.large
  apply (s.classes 0).colours (s.classes 1) (s.width v 1)
    (fun i => (v.f j (0+t*i+1)).toNat) (c:=2)
  · intro i
    have := v.grows j (0+t*i+1) dep
    unfold bit at this
    omega
  · intro i k eq
    apply s.scaled v 0 i k
    have := (v.grows j (0+t*i+1) dep).1
    have := (v.grows j (0+t*k+1) dep).1
    omega
  · omega
  · have := s.prime.1; omega

theorem double : (a-1)*(a*a)*((q-1)/4) ≤ n := by
  have dep : j<d := Nat.lt_of_lt_of_le s.active s.depth
  have := F.large
  apply (s.classes 0).colours (s.classes 2) (s.width v 2)
    (fun i => (2*v.f j (0+t*i+1)+v.f j (1+t*i+1)).toNat) (c:=4)
  · intro i
    have a0 := v.grows j (0+t*i+1) dep
    have a1 := v.grows j (1+t*i+1) dep
    unfold bit at a0 a1
    omega
  · intro i k eq
    have a0 := v.grows j (0+t*i+1) dep
    have a1 := v.grows j (1+t*i+1) dep
    have b0 := v.grows j (0+t*k+1) dep
    have b1 := v.grows j (1+t*k+1) dep
    unfold bit at a0 a1 b0 b1
    rw [s.scaled v 1 i k (by omega),s.scaled v 0 i k (by omega),
      Int.natCast_mul,Int.mul_assoc]
  · exact Nat.mul_pos (by omega) (by omega)
  · have := s.prime.1; omega

theorem oddGrowth (np : n≤q*p) (big : 3≤q) : (a-1)*a ≤ 3*p := by
  have e := Nat.le_trans (s.single v) np
  have : 1 ≤ (q-1)/2 := by omega
  have bad : q≠4 := by
    intro e
    have := s.prime.2 2 (by rw [e]; decide)
    omega
  have le : q ≤ 3*((q-1)/2) := by by_cases z : (q-1)/2=1 <;> omega
  have h := Nat.le_trans e (Nat.mul_le_mul_right p le)
  rw [Nat.mul_right_comm 3] at h
  exact Nat.le_of_mul_le_mul_right h (by omega)

theorem longGrowth (np : n≤q*p) (big : 5≤q) : (a-1)*(a*a) ≤ 7*p := by
  have e := Nat.le_trans (s.double v) np
  have : 1 ≤ (q-1)/4 := by omega
  have bad : q≠8 := by
    intro e
    have := s.prime.2 2 (by rw [e]; decide)
    omega
  have le : q ≤ 7*((q-1)/4) := by by_cases z : (q-1)/4=1 <;> omega
  have h := Nat.le_trans e (Nat.mul_le_mul_right p le)
  rw [Nat.mul_right_comm 7] at h
  exact Nat.le_of_mul_le_mul_right h (by omega)

theorem divides : q ∣ g := by
  have jle : j+1≤d := Nat.le_trans s.active s.depth
  have cy : Cyclic (t*q) (F.x (j+1)) :=
    (v.repeats jle (fun h i hle => s.full h i (Nat.le_trans hle s.active))).x
  have wrap : Cyclic g (F.x (j+1)) := fun i => F.cyclic _ i jle
  apply Nat.dvd_of_mod_eq_zero
  apply Nat.eq_zero_of_not_pos
  intro e
  have u := s.separated 0 0 (g%q) e (Nat.mod_lt _ (by have := s.prime.1; omega))
  apply u
  apply Cong.of_eq
  rw [Nat.mul_zero,←cy.roll _ (g/q),Nat.add_assoc,Nat.mul_assoc t q,←Nat.left_distrib,
    Nat.mod_add_div,Nat.mul_comm t g,wrap.roll]

end Split
end Cadence.Uniform
