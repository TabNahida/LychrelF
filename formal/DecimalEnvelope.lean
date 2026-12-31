import CrowdEnvelope
import SpatialClock

/-! Use the first B gains instead of a fixed number of additions.
This gives an exact test with an adjustable deadline. -/
namespace DecimalEnvelope
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
open DecimalRenewal
open DecimalLifespan (knee R)
set_option maxHeartbeats 2500000
variable {x n t b d i j k K m r z I : Nat}

theorem first_gains (p : 0<x) (h : b≤gains x t) :
    ∃ s, s≤t ∧ gains x s=b := by
  induction t with
  | zero =>
    rw [gains_zero] at h
    exact ⟨0,by omega,by rw [gains_zero]; omega⟩
  | succ t ih =>
    by_cases u : b≤gains x t
    · obtain ⟨s,a,c⟩ := ih u
      exact ⟨s,by omega,c⟩
    rw [gains_step p] at h
    have := eb (O x t)
    exact ⟨t+1,by omega,by rw [gains_step p]; omega⟩

theorem clock (p : 0<x) (b : Nat) :
    ∃ s, s≤4*b+1 ∧ gains x s=b := by
  apply first_gains p
  have h := Spatial.rate p (4*b+1)
  have c := (Spatial.credit_le (DecimalRead.A x)).1
  change 4*b+1+4*W x+_ ≤ 4*W (O x (4*b+1))+_ at h
  unfold gains
  omega

def Fits (n b K d : Nat) : Prop :=
  let m := K-10
  51^d*(n*n)+2*(100^d*(scale m d*((4*b+1)*K)+reserve n b K m)) <
    51^d*(2*(b*n)+n)

theorem supply (p : 0<x) (space : 2*n+2≤W x) (big : 15≤K) (small : K<n)
    (test : Fits n b K d) :
    ∃ t, t≤4*b+1 ∧ K<tally n (hole (O x t) 0) := by
  apply Classical.byContradiction
  intro absent
  obtain ⟨t,lim,h⟩ := clock p b
  have few (s : Nat) (st : s≤t) : tally n (hole (O x s) 0) ≤ K :=
    Nat.le_of_not_lt fun v => absent ⟨s,by omega,v⟩
  let m := K-10
  have a := cleared p (by omega : n≤W x) (show K=10+m by unfold m; omega) h few
  have c := iterate p space (show 10+m<n by omega) (by omega) h few d
  have u := Nat.le_trans (naive few (scale m d))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right K lim))
  have z := Nat.mul_le_mul_left (100^d) (Nat.add_le_add_right u (reserve n b K m))
  have v := Nat.mul_le_mul_left (51^d) a
  rw [Nat.mul_add (51^d) (n*n),Nat.mul_left_comm (51^d) 2] at v
  unfold Fits at test
  dsimp only at test
  unfold m at *
  omega

theorem roots (p : 0<x) (space : 2*n+2≤W x) (big : 15≤K) (small : K<n)
    (count : k+3≤K) (test : Fits n b K d) :
    ∃ t f, t≤4*b+3 ∧ Family (O x t) k f := by
  obtain ⟨t,le,a⟩ := supply p space big small test
  have z := (width_between x t).1
  have m := obtainMany (n:=n) (x:=O x t) (k:=k+2) (by omega) (by omega)
  obtain ⟨s,u,ms,r⟩ := prepare (ow _ t p) (by omega) m
  obtain ⟨f,g⟩ := many_roots ms r
  have h : O x (t+s) = O (O x t) s := VanLandingham.append_at ten rfl _
  exact ⟨t+s,f,by omega,h.symm ▸ g⟩

theorem conditional (p : VanLandingham.Lychrel 10 x) (space : 2*n+2≤W x)
    (big : 15≤K) (small : K<n) (count : k+3≤K) (test : Fits n b K d) :
    ∃ t f, t≤4*b+3 ∧ Family (O x t) k f ∧
      ∀ i, Coded.Lychrel ten (f i) := by
  obtain ⟨t,f,u,h⟩ := roots p.1 space big small count test
  exact ⟨t,f,u,h,fun i => transfer p (h.2 i).2.2 (h.2 i).2.1⟩

theorem geometric_fit (room : 10≤n) (cap : 3^d*K≤10^d*5)
    (test : 70*(100^d*K)≤51^d*n) : Fits n (2*n) K d := by
  let m := K-10
  have sm : scale m d ≤ 10 := by
    have a := decay m d
    have u := Nat.le_trans a (Nat.le_trans
      (Nat.mul_le_mul_left _ (show m-5≤K by unfold m; omega)) cap)
    have := Nat.le_of_mul_le_mul_left u (Nat.pow_pos (by decide))
    omega
  have a : scale m d*((4*(2*n)+1)*K) ≤ 81*(n*K) := by
    rw [←Nat.mul_assoc (scale m d),←Nat.mul_assoc 81]
    exact Nat.mul_le_mul_right K (Nat.le_trans (Nat.mul_le_mul_right (4*(2*n)+1) sm) (by omega))
  have z : reserve n (2*n) K m ≤ 24*(n*K) := by
    have v := Nat.mul_le_mul_right n (show m+R m ≤ 2*K by unfold R m; omega)
    rw [Nat.mul_assoc,Nat.mul_comm K n] at v
    rw [reserve,Nat.mul_assoc 2]
    omega
  have e : 2*(100^d*(scale m d*((4*(2*n)+1)*K)+reserve n (2*n) K m)) ≤ 3*(51^d*(n*n)) := by
    have b := Nat.mul_le_mul_left (100^d) (Nat.add_le_add a z)
    have c := Nat.mul_le_mul_right n test
    rw [Nat.mul_add (100^d) (81*(n*K)),Nat.mul_left_comm (100^d) 81,Nat.mul_left_comm (100^d) 24,
        Nat.mul_comm n K,←Nat.mul_assoc (100^d)] at b
    rw [Nat.mul_assoc 70,Nat.mul_assoc (51^d)] at c
    omega
  have pos : 0 < 51^d*n := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  unfold Fits
  dsimp only
  rw [Nat.mul_add (51^d),Nat.mul_assoc 2 n n,
      Nat.mul_left_comm (51^d) 2,Nat.mul_left_comm (51^d) 2]
  unfold m at *
  omega

theorem geometric_roots (p : 0<x) (space : 2*n+2≤W x) (big : 15≤K) (small : K<n)
    (count : k+3≤K) (cap : 3^d*K≤10^d*5) (test : 70*(100^d*K)≤51^d*n) :
    ∃ t f, t≤8*n+3 ∧ Family (O x t) k f := by
  obtain ⟨t,f,u,h⟩ := roots p space big small count (geometric_fit (by omega) cap test)
  exact ⟨t,f,by omega,h⟩

theorem trillion : Fits 1000000000000 2000000000000 6724390 11 := by
  unfold Fits
  decide +kernel

#print axioms trillion
#print axioms geometric_roots
#print axioms roots
#print axioms conditional
end DecimalEnvelope
