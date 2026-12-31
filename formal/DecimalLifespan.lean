import DecimalRenewal
import CrowdPower

/-! The exponent 25/39 for the number of one-step roots
joining a prescribed decimal orbit. -/
namespace DecimalLifespan
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
open DecimalRenewal
set_option maxHeartbeats 2400000
variable {x n t l r i j k a b h s d u K m : Nat} {v : Nat → Frame → Nat}

def Fits (n K : Nat) : Prop := (148*K)^25*(K-14)^14 < (3*n)^25

theorem supply (p : 0<x) (space : 2*n+2≤W x) (big : 15≤K) (small : K<n)
    (test : Fits n K) :
    ∃ t, t≤10*n ∧ K<tally n (hole (O x t) 0) := by
  apply Classical.byContradiction
  intro absent
  have few (s : Nat) (h : s≤10*n) : tally n (hole (O x s) 0) ≤ K :=
    Nat.le_of_not_lt fun v => absent ⟨s,h,v⟩
  let g := gains x (10*n)
  have high : 2*n≤g := by
    have h := stepsWidth p (by omega) (n:=2*n) (t:=10*n) (by omega)
    unfold g gains
    omega
  let m := K-10
  have km : K=10+m := by unfold m; omega
  have lo := DecimalRenewal.lower p (by omega : n≤W x) high km few
  have hi := bound Cost.certificate p space high (show 10*n≤5*g by omega)
    small (by omega : 5≤m) (by omega) few
  have bad : g^25*(3*n)^25 ≤ g^25*((148*K)^25*(K-14)^14) := by
    calc
      _ = (g*(3*n))^25 := (Nat.mul_pow _ _ _).symm
      _ ≤ (4*Y x n (10*n) K m)^25 := Nat.pow_le_pow_left lo 25
      _ = 4^25*(Y x n (10*n) K m)^25 := Nat.mul_pow _ _ _
      _ ≤ 4^25*((37*(g*K))^25*(m-4)^14) := Nat.mul_le_mul_left _ hi
      _ = _ := by
        rw [show m-4=K-14 by omega,← Nat.mul_assoc,←Nat.mul_pow,
          show 4*(37*(g*K)) = g*(148*K) by grind,Nat.mul_pow g,Nat.mul_assoc]
  exact Nat.not_le_of_gt test (Nat.le_of_mul_le_mul_left bad (Nat.pow_pos (by omega)))

theorem roots (p : 0<x) (space : 2*n+2≤W x) (big : 15≤K) (small : K<n)
    (count : k+3≤K) (test : Fits n K) :
    ∃ t f, t≤10*n+2 ∧ Family (O x t) k f := by
  obtain ⟨t,le,a⟩ := supply p space big small test
  have b := (width_between x t).1
  have m := obtainMany (n:=n) (x:=O x t) (k:=k+2) (by omega) (by omega)
  obtain ⟨s,b,ms,r⟩ := prepare (ow _ t p) (by omega) m
  obtain ⟨f,g⟩ := many_roots ms r
  have h : O x (t+s) = O (O x t) s := VanLandingham.append_at ten rfl _
  exact ⟨t+s,f,by omega,h.symm ▸ g⟩

set_option exponentiation.threshold 1000 in
theorem power (pos : 2≤s) :
    15≤s^25 ∧ s^25<50*s^39 ∧ Fits (50*s^39) (s^25) := by
  have a := Nat.pow_le_pow_left pos 25
  have b : s^25 ≤ s^39 := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨by omega,by omega,?_⟩
  unfold Fits
  calc
    (148*s^25)^25*(s^25-14)^14 ≤ (148*s^25)^25*(s^25)^14 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 14)
    _ = 148^25*s^(39*25) := by
      rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_assoc,←Nat.pow_add]
    _ < (3*50)^25*s^(39*25) := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (show 0<s by omega))
    _ = (3*(50*s^39))^25 := by rw [←Nat.mul_assoc 3 50,Nat.mul_pow (3*50) (s^39),←Nat.pow_mul]

theorem orbit_roots_25_39 (p : 0<x) (room : 100*s^39+2≤W x) (ks : k+3≤s^25) :
    ∃ t f, t≤500*s^39+2 ∧ Family (O x t) k f := by
  have low : 2≤s := by
    by_cases d : s≤1
    · have := Nat.pow_le_pow_left d 25; omega
    omega
  obtain ⟨a,b,c⟩ := power low
  obtain ⟨t,f,u,h⟩ := roots (k:=k) p (by omega) a b ks c
  exact ⟨t,f,by omega,h⟩

theorem conditional (p : VanLandingham.Lychrel 10 x) (room : 100*s^39+2≤W x)
    (ks : k+3≤s^25) :
    ∃ t f, t≤500*s^39+2 ∧ Family (O x t) k f ∧
      ∀ i, Coded.Lychrel ten (f i) := by
  obtain ⟨t,f,u,h⟩ := orbit_roots_25_39 p.1 room ks
  exact ⟨t,f,u,h,fun i => transfer p (h.2 i).2.2 (h.2 i).2.1⟩

#print axioms orbit_roots_25_39
#print axioms conditional

end DecimalLifespan
