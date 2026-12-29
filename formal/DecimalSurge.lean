import CrowdGains
import CrowdLedger

/-!
At every large decimal scale D, at least exp(c D^(3/5)) nonpalindromic
roots of a common width join any given trajectory in a single addition.
The main statement and its quantitative refinement use only integers.
-/
namespace DecimalSurge
open DecimalRoots DecimalCrowds
open VanLandingham (append_at)
variable {x n k t s u : Nat}

theorem final_mass (p : 0<x) (w : 2*n+2 ≤ W x) (g : 2*n ≤ gains x t)
    (few : ∀ s, s<t → tally n (hole (O x s) 0) ≤ u+10) :
    gains x t * (9*n-15*u) ≤ 2*mass x n t u := by
  have h := sweep p (show n ≤ W x by omega) (by omega) few
  have a := sheet_row x n t (u+10)
  have b := Nat.mul_le_mul_right n g
  have c := Nat.mul_le_mul_left u g
  have d := Nat.mul_le_mul_right (sheet x n t (u+10) tip) (show u-1≤u+10 by omega)
  rw [Nat.mul_assoc 2] at b
  rw [Nat.mul_left_comm u 2,Nat.mul_comm u (gains x t)] at c
  rw [Nat.mul_sub,Nat.mul_left_comm _ 9,Nat.mul_left_comm _ 15]
  unfold mass
  omega

def Fits (n u : Nat) : Prop :=
  (3*u-1)^2*(168*(u+10))^3 < 4*(9*n-15*u)^3

theorem supply (p : 0<x) (room : 2*n+2≤W x) (pos : 0<u) (small : u+10≤n)
    (test : Fits n u) :
    ∃ t, t≤10*n ∧ u+10 < tally n (hole (O x t) 0) := by
  apply Classical.byContradiction
  intro absent
  have few (s : Nat) (h : s≤10*n) : tally n (hole (O x s) 0) ≤ u+10 :=
    Nat.le_of_not_lt (fun v => absent ⟨s,h,v⟩)
  let g := gains x (10*n)
  have bound : 2*n ≤ g := by
    have h := stepsWidth p (by omega) (n:=2*n) (t:=10*n) (by omega)
    unfold g gains
    omega
  have lo := final_mass p room bound (fun s h => few s (by omega))
  have hi : 2*mass x n (10*n) 1 ≤ g*(168*(u+10)) := by
    have b := Nat.mul_le_mul_left 2 (first_mass p (by omega) few)
    rw [Nat.mul_left_comm,←Nat.mul_assoc 2 84,show 2*84=168 by decide] at b
    exact b
  have power := cubic Cost.certificate p room pos small (10*n)
  have bad : g^3 * (4*(9*n-15*u)^3) ≤ g^3 * ((3*u-1)^2*(168*(u+10))^3) := by
    calc
      _ = 4*(g*(9*n-15*u))^3 := by rw [Nat.mul_pow g]; ac_rfl
      _ ≤ 4*(2*mass x n (10*n) u)^3 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left lo 3)
      _ = 2^3 * (4*(mass x n (10*n) u)^3) := by rw [Nat.mul_pow 2]; ac_rfl
      _ ≤ 2^3 * ((3*u-1)^2*(mass x n (10*n) 1)^3) := Nat.mul_le_mul_left _ power
      _ = (3*u-1)^2*(2*mass x n (10*n) 1)^3 := by rw [Nat.mul_pow 2]; ac_rfl
      _ ≤ (3*u-1)^2*(g*(168*(u+10)))^3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi 3)
      _ = _ := by rw [Nat.mul_pow g]; ac_rfl
  exact Nat.not_le_of_gt test (Nat.le_of_mul_le_mul_left bad (Nat.pow_pos (by omega)))

theorem roots (p : 0<x) (room : 2*n+2 ≤ W x) (pos : 0<u) (small : u+10≤n)
    (count : k+3≤u+10) (test : Fits n u) :
    ∃ t f, t≤10*n+2 ∧ Family (O x t) k f := by
  obtain ⟨t,le,a⟩ := supply p room pos small test
  have b := (width_between x t).1
  have m := obtainMany (n:=n) (x:=O x t) (k:=k+2) (by omega) (by omega)
  obtain ⟨s,b,ms,r⟩ := prepare (ow _ t p) (by omega) m
  obtain ⟨f,g⟩ := many_roots ms r
  have h : O x (t+s) = O (O x t) s := append_at ten rfl _
  exact ⟨t+s,f,by omega,h.symm ▸ g⟩

theorem scales (sp : 3≤s) :
    0<s^3-10 ∧ s^3-10+10≤25*s^5 ∧ Fits (25*s^5) (s^3-10) := by
  have a : 3^3 ≤ s^3 := Nat.pow_le_pow_left sp 3
  have b : 9*s^3 ≤ s^5 := by
    have z : 3^2 ≤ s^2 := Nat.pow_le_pow_left sp 2
    rw [show (5:Nat)=2+3 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ z
  refine ⟨by omega,by omega,?_⟩
  unfold Fits
  have low : 223*s^5 ≤ 9*(25*s^5)-15*(s^3-10) := by omega
  have high : 3*(s^3-10)-1 ≤ 3*s^3 := by omega
  have cmp : 3^2*168^3 < 4*223^3 := by decide
  rw [show s^3-10+10=s^3 by omega]
  calc
    _ ≤ (3*s^3)^2*(168*s^3)^3 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left high 2)
    _ = (3^2*168^3)*s^(5*3) := by
      rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,
          show 5*3=3*2+3*3 by decide,Nat.pow_add]
      ac_rfl
    _ < (4*223^3)*s^(5*3) := Nat.mul_lt_mul_of_pos_right cmp (Nat.pow_pos (by omega))
    _ = 4*(223*s^5)^3 := by rw [Nat.mul_pow,Nat.pow_mul,Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 3)

theorem three_fifths (p : 0<x) (room : 50*s^5+2≤W x) (ks : k+3≤s^3) :
    ∃ t f, t≤250*s^5+2 ∧ Family (O x t) k f := by
  by_cases sp : 3≤s
  · obtain ⟨a,b,c⟩ := scales sp
    obtain ⟨t,f,u,h⟩ := roots (k:=k) p (by omega) a b (by omega) c
    exact ⟨t,f,by omega,h⟩
  have low : 2 ≤ s := by
    by_cases d : s≤1
    · have := Nat.pow_le_pow_left d 3; omega
    omega
  rw [show s=2 by omega] at ks room ⊢
  obtain ⟨t,f,u,h⟩ := roots (n:=800) (u:=1) (k:=k) p (by omega) (by decide) (by decide)
    (by omega) (by unfold Fits; decide)
  exact ⟨t,f,by omega,h⟩

theorem conditional (p : VanLandingham.Lychrel 10 x) (room : 50*s^5+2≤W x)
    (ks : k+3≤s^3) :
    ∃ t f, t≤250*s^5+2 ∧ Family (O x t) k f ∧
      ∀ i, Coded.Lychrel ten (f i) := by
  obtain ⟨t,f,u,h⟩ := three_fifths p.1 room ks
  exact ⟨t,f,u,h,fun i => transfer p (h.2 i).2.2 (h.2 i).2.1⟩

#print axioms three_fifths
#print axioms conditional
end DecimalSurge
