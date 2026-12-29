import CrowdMaximum
import CrowdLedger

/-! A five-eighths exponent for distinct roots that merge with
an arbitrary positive decimal orbit. The comparison and the simpler
power family use only integer arithmetic. -/
namespace DecimalRenewal
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
set_option maxHeartbeats 2000000
variable {x n t l r i j k a b h s d u : Nat} {v : Nat → Frame → Nat}

variable {K m : Nat}

theorem count (p : 0<x) (w : n≤W x) (m t : Nat) :
    sheet x n t (10+m) hole ≤ H x n t + m*n + F x n t m := by
  induction m with
  | zero => simp [H,F]
  | succ m ih =>
    have e := inventory p w (10+m) t
    change sheet x n t (10+m) tip ≤ n+C x n t m at e
    rw [←Nat.add_assoc 10,sheet_split,delta,Nat.succ_mul]
    omega

theorem lower (p : 0<x) (w : n≤W x) (g : 2*n≤gains x t)
    (defm : K=10+m) (few : ∀ s, s≤t → tally n (hole (O x s) 0) ≤ K) :
    gains x t*(3*n) ≤ 4*Y x n t K m := by
  have h := sweep (t:=t) p w (by omega : 0<K) (fun s hs => few s (by omega))
  rw [defm] at h
  have a := count p w m t
  have b := init_H p w K few
  have c := Nat.mul_le_mul_right n g
  rw [Nat.mul_assoc 2] at c
  have f : m*n ≤ gains x t*K := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_left_comm,Y]
  omega

def Fits (n K : Nat) : Prop := (128*K)^5*(K-13)^3 < (3*n)^5

theorem supply (p : 0<x) (space : 2*n+2≤W x) (big : 14≤K) (small : K≤n)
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
  have lo := lower p (by omega : n≤W x) high km few
  have hi := maximum Cost.certificate p space high (show 10*n≤5*g by omega)
    small km (by omega) few
  have bad : g^5*(3*n)^5 ≤ g^5*((128*K)^5*(K-13)^3) := by
    calc
      _ = (g*(3*n))^5 := (Nat.mul_pow _ _ _).symm
      _ ≤ (4*Y x n (10*n) K m)^5 := Nat.pow_le_pow_left lo 5
      _ = 4^5*(Y x n (10*n) K m)^5 := Nat.mul_pow _ _ _
      _ ≤ 4^5*((32*(g*K))^5*(m-3)^3) := Nat.mul_le_mul_left _ hi
      _ = _ := by
        rw [show m-3=K-13 by omega,← Nat.mul_assoc,←Nat.mul_pow,
          show 4*(32*(g*K)) = g*(128*K) by grind,Nat.mul_pow g,Nat.mul_assoc]
  exact Nat.not_le_of_gt test (Nat.le_of_mul_le_mul_left bad (Nat.pow_pos (by omega)))

theorem roots (p : 0<x) (space : 2*n+2≤W x) (big : 14≤K) (small : K≤n)
    (count : k+3≤K) (test : Fits n K) :
    ∃ t f, t≤10*n+2 ∧ Family (O x t) k f := by
  obtain ⟨t,le,a⟩ := supply p space big small test
  have b := (width_between x t).1
  have m := obtainMany (n:=n) (x:=O x t) (k:=k+2) (by omega) (by omega)
  obtain ⟨s,b,ms,r⟩ := prepare (ow _ t p) (by omega) m
  obtain ⟨f,g⟩ := many_roots ms r
  have h : O x (t+s) = O (O x t) s := VanLandingham.append_at ten rfl _
  exact ⟨t+s,f,by omega,h.symm ▸ g⟩

theorem scales (pos : 2≤s) :
    14≤s^5 ∧ s^5≤43*s^8 ∧ Fits (43*s^8) (s^5) := by
  have a := Nat.pow_le_pow_left pos 5
  have b : s^5 ≤ s^8 := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨by omega,by omega,?_⟩
  unfold Fits
  calc
    (128*s^5)^5*(s^5-13)^3 ≤ (128*s^5)^5*(s^5)^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
    _ = 128^5*s^(8*5) := by
      rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_assoc,←Nat.pow_add]
    _ < (3*43)^5*s^(8*5) := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by omega))
    _ = (3*(43*s^8))^5 := by rw [←Nat.mul_assoc 3 43,Nat.mul_pow (3*43) (s^8),←Nat.pow_mul]

theorem five_eighths (p : 0<x) (room : 86*s^8+2≤W x) (ks : k+3≤s^5) :
    ∃ t f, t≤430*s^8+2 ∧ Family (O x t) k f := by
  have low : 2≤s := by
    by_cases d : s≤1
    · have := Nat.pow_le_pow_left d 5; omega
    omega
  obtain ⟨a,b,c⟩ := scales low
  obtain ⟨t,f,u,h⟩ := roots (k:=k) p (by omega) a b ks c
  exact ⟨t,f,by omega,h⟩

theorem conditional (p : VanLandingham.Lychrel 10 x) (room : 86*s^8+2≤W x)
    (ks : k+3≤s^5) :
    ∃ t f, t≤430*s^8+2 ∧ Family (O x t) k f ∧
      ∀ i, Coded.Lychrel ten (f i) := by
  obtain ⟨t,f,u,h⟩ := five_eighths p.1 room ks
  exact ⟨t,f,u,h,fun i => transfer p (h.2 i).2.2 (h.2 i).2.1⟩

#print axioms five_eighths
#print axioms conditional

end DecimalRenewal
