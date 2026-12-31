import DecimalLifespan

/-! Iterate the integer change of scale exactly. The additive cost
is kept outside the iteration and need only be paid once. -/
namespace DecimalEnvelope
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
open DecimalRenewal
open DecimalLifespan (knee R)
set_option maxHeartbeats 2500000
variable {x n t b d i j k K m r z I : Nat}

def scale (m : Nat) : Nat → Nat
  | 0 => m
  | d+1 => max 5 (knee (scale m d))

theorem within (low : 5≤m) (d : Nat) : 5≤scale m d ∧ scale m d≤m := by
  induction d with
  | zero => exact ⟨low,Nat.le_refl _⟩
  | succ d ih =>
    rw [scale]
    unfold knee
    omega

theorem decay (m d : Nat) : 10^d*(scale m d-5) ≤ 3^d*(m-5) := by
  induction d with
  | zero => simp [scale]
  | succ d ih =>
    have h : 10*(scale m (d+1)-5) ≤ 3*(scale m d-5) := by
      rw [scale]; unfold knee; omega
    calc
      _ = 10^d*(10*(scale m (d+1)-5)) := by rw [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ 10^d*(3*(scale m d-5)) := Nat.mul_le_mul_left _ h
      _ = 3*(10^d*(scale m d-5)) := Nat.mul_left_comm _ _ _
      _ ≤ 3*(3^d*(m-5)) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

def reserve (n b K m : Nat) := 11*(b*K)+(m+R m)*n

theorem step (p : 0<x) (w : 2*n+2≤W x) (space : 10+m<n)
    (low : 5≤j) (high : j≤m) (g : gains x t=b)
    (few : ∀ s, s≤t → tally n (hole (O x s) 0) ≤ K) :
    51*(F x n t j+reserve n b K m) ≤
      100*(F x n t (max 5 (knee j))+reserve n b K m) := by
  have a := DecimalLifespan.net Cost.certificate p w low (by omega) t
  have h := init_H p (n:=n) (by omega) K few
  rw [g] at h
  have l := Nat.mul_le_mul_right n (show j+R j≤m+R m by unfold R; omega)
  have z : F x n t (knee j) ≤ F x n t (max 5 (knee j)) := longer (by omega)
  unfold reserve
  omega

theorem iterate (p : 0<x) (w : 2*n+2≤W x) (space : 10+m<n)
    (low : 5≤m) (g : gains x t=b)
    (few : ∀ s, s≤t → tally n (hole (O x s) 0) ≤ K) (d : Nat) :
    51^d*(F x n t m+reserve n b K m) ≤
      100^d*(F x n t (scale m d)+reserve n b K m) := by
  induction d with
  | zero => simp [scale]
  | succ d ih =>
    obtain ⟨a,c⟩ := within low d
    have h := step p w space a c g few
    rw [Nat.pow_succ,Nat.pow_succ,scale]
    have r := Nat.mul_le_mul_left (100^d) h
    rw [←Nat.mul_assoc,←Nat.mul_assoc _ 100] at r
    apply Nat.le_trans _ r
    rw [Nat.mul_comm (51^d) 51,Nat.mul_comm (100^d) 51,
        Nat.mul_assoc,Nat.mul_assoc 51 (100^d)]
    exact Nat.mul_le_mul_left _ ih

theorem naive (few : ∀ s, s≤t → tally n (hole (O x s) 0) ≤ K) (j : Nat) :
    F x n t j ≤ j*(t*K) := by
  rw [F,←acc_const]
  exact acc_le fun i _ => (raw i K (fun s hs => few s (by omega))).1

theorem cleared (p : 0<x) (w : n≤W x) (eq : K=10+m) (g : gains x t=b)
    (few : ∀ s, s≤t → tally n (hole (O x s) 0) ≤ K) :
    2*(b*n)+n ≤ n*n + 2*(F x n t m + reserve n b K m) := by
  have h := sweep (t:=t) p w (by omega : 0<K) (fun s hs => few s (by omega))
  have a := count p w m t
  have z := init_H p w K few
  have u := Nat.mul_le_mul_right n (show m≤m+R m by omega)
  rw [g,eq] at h
  rw [g] at z
  unfold reserve
  omega

#print axioms iterate
end DecimalEnvelope
