import CrowdOffsets

/-! A discrete sum with no endpoint error. Seven copies of an age
pay for three copies of an offset. The last uncovered copies are
charged only their trivial amount. -/
namespace DecimalLifespan
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
open DecimalRenewal
set_option maxHeartbeats 3000000
variable {x n t l r i j k a b h s d u K m : Nat} {v : Nat → Frame → Nat}

def knee (k : Nat) := (3*k+23)/10

noncomputable def E₀ (x n t k j : Nat) := acc t fun s => misses (O x s) n k j
noncomputable def extra (x n t k : Nat) := acc k (E₀ x n t k)

theorem sum_missed (p : 0<x) (room : n≤W x) (t : Nat)
    (lo : j≤m) (hi : m≤k) (b : cut k j≤m) :
    E₀ x n t k j + ((m-j)*J x n t m + C x n t m) ≤ C x n t j := by
  have a := acc_le (n:=t) fun s _ =>
    residual (O x s) n (Nat.le_trans room (width_between x s).1) (ow x s p) lo hi b
  rw [acc_add,acc_add t (fun s => (m-j)*_),acc_mul] at a
  exact a

theorem none_left (x n t : Nat) (e : knee k≤j) :
    E₀ x n t k j=0 := by
  unfold E₀
  rw [←Nat.mul_zero t,←acc_const]
  apply acc_eq
  intro s _
  unfold misses
  rw [←Nat.mul_zero k,←acc_const]
  exact acc_eq fun r _ => no_miss _ _ (by unfold cut; unfold knee at e; omega)

theorem trivial_cost (p : 0<x) (room : n≤W x) (t k j : Nat) :
    E₀ x n t k j ≤ C x n t j := by
  have a := acc_le (n:=t) (f:=fun s => misses (O x s) n k j)
    (g:=fun s => tally n (Fresh (O x s) (10+j))) fun s _ => by
      have h := initial_count (n:=n) (ow x s p)
        (Nat.le_trans room (width_between x s).1) k (10+j)
      rw [←h]
      apply Nat.le_trans _ (Nat.le_add_right _ _)
      apply acc_le
      intro r _
      rw [show 10+j+r=10+r+j by omega]
      exact enlarge fun _ _ z => z.1
  exact a

noncomputable def term (x n t k i : Nat) :=
  7*C x n t i + 10*((i+1-knee k)*J x n t i)

theorem buy (p : 0<x) (room : n≤W x) (t : Nat)
    (len : 5≤k) (lt : i<(k-knee k)*3) :
    7*E₀ x n t k (i/7) + term x n t k (k-1-i/3) ≤ 7*C x n t (i/7) := by
  have b : i/7≤k-1-i/3 := by unfold knee at lt; omega
  have c : cut k (i/7)≤k-1-i/3 := by unfold cut; omega
  have a := sum_missed p room t b (by omega : k-1-i/3≤k) c
  have m := Nat.mul_le_mul_right (J x n t (k-1-i/3))
    (show 10*(k-1-i/3+1-knee k)≤7*(k-1-i/3-i/7) by unfold knee; omega)
  rw [Nat.mul_assoc,Nat.mul_assoc 7] at m
  unfold term
  omega

theorem reverse_sum (f : Nat → Nat) (le : b≤k) :
    acc b (fun i => f (k-1-i)) + acc (k-b) f = acc k f := by
  induction b with
  | zero => simp
  | succ b ih =>
    have a := ih (by omega)
    rw [show k-b=k-(b+1)+1 by omega,acc_next f] at a
    rw [acc_next,show k-1-b=k-(b+1) by omega]
    omega

theorem paid_total (p : 0<x) (room : n≤W x) (t : Nat) (len : 5≤k) :
    49*extra x n t k + 3*acc (k-knee k) (fun i => term x n t k (k-1-i)) ≤
      49*F x n t (knee k) := by
  let l := knee k
  let A := fun i => 7*E₀ x n t k (i/7)
  let B := fun i => 7*C x n t (i/7)
  let U := fun i => term x n t k (k-1-i)
  have first := acc_le (n:=(k-l)*3) fun i hi => buy p room t len hi
  rw [acc_add,copies U (by decide : 0<3)] at first
  have all : acc (l*7) A + 3*acc (k-l) U ≤ acc (l*7) B := by
    have z := fun i => Nat.mul_le_mul_left 7 (trivial_cost p room t k (i/7))
    have ext (b : Nat) (e : (k-l)*3≤b) :
        acc b A + 3*acc (k-l) U ≤ acc b B := by
      induction b with
      | zero =>
        rw [show (k-l)*3=0 by omega] at first
        exact first
      | succ b ih =>
        by_cases q : b+1=(k-l)*3
        · rw [q]
          exact first
        have a := ih (by omega)
        have y : A b ≤ B b := z b
        rw [acc_next,acc_next B]
        omega
    exact ext _ (by unfold l knee; omega)
  have m : extra x n t k = acc l (E₀ x n t k) := by
    unfold extra
    have q := interval (E₀ x n t k) l (k-l)
    have r : acc (k-l) (fun i => E₀ x n t k (l+i)) = 0 := by
      rw [←Nat.mul_zero (k-l),←acc_const]
      exact acc_eq fun i _ => none_left x n t (by unfold l; omega)
    rw [r,show l+(k-l)=k by unfold l knee; omega,Nat.add_zero] at q
    exact q
  unfold A B at all
  rw [acc_mul,acc_mul (l*7) 7,copies _ (by decide : 0<7),copies _ (by decide : 0<7)] at all
  rw [m]
  unfold F
  unfold U l at *
  omega

theorem weighted (p : 0<x) (room : n≤W x) (t k d : Nat) :
    acc (knee k+d) (term x n t k) + 17*F x n t (knee k) + 10*(d*C x n t (knee k+d)) =
    acc (knee k) (term x n t k) + 17*F x n t (knee k+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    let i := knee k+d
    have e := difference p room t i
    have z := congrArg (fun v => d*v) e
    rw [Nat.mul_add] at z
    have a : term x n t k i=7*C x n t i + 10*((d+1)*J x n t i) := by
      unfold term
      rw [show i+1-knee k=d+1 by unfold i; omega]
    rw [←Nat.add_assoc,acc_next,delta,Nat.succ_mul d]
    rw [Nat.succ_mul d] at a
    unfold i at *
    omega

theorem estimate (p : 0<x) (room : n≤W x) (t : Nat) (len : 5≤k) :
    49*extra x n t k + 51*F x n t k ≤ 100*F x n t (knee k) + 49*(R k*C x n t k) := by
  have e := weighted p room t k (k-knee k)
  have a := reverse_sum (term x n t k) (show k-knee k≤k by omega)
  have d := paid_total p room t len
  have q : knee k≤k := by unfold knee; omega
  rw [show knee k+(k-knee k)=k by omega] at e
  rw [show k-(k-knee k)=knee k by omega] at a
  have m := Nat.mul_le_mul_right (C x n t k)
    (show 30*(k-knee k)≤49*R k by unfold knee R; omega)
  rw [Nat.mul_assoc,Nat.mul_assoc 49] at m
  omega

#print axioms estimate
end DecimalLifespan
