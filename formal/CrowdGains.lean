import CrowdCubic
import CrowdHarvest

/-!
Sample the last row of each width. When the width grows, the first
column of every extreme run becomes active. In the other direction,
an interval surviving from the initial row needs space on the left.
-/
namespace DecimalCrowds
open DecimalRoots
variable {x n k i t l : Nat}

def gains (x t : Nat) := W (O x t) - W x

theorem gains_zero (x : Nat) : gains x 0 = 0 := Nat.sub_self _

theorem gains_step (p : 0<x) (t : Nat) :
    gains x (t+1) = gains x t + E (O x t) := by
  have := (width_between x t).1
  unfold gains
  rw [succ, plus _ (ow x t p)]
  omega

theorem activated (p : 0<x) (w : i<W x) (e : E x=1)
    (b : tip x 0 i) : hole (T x) 0 i := by
  intro y
  rcases retreat p w y with f|⟨a,r,h⟩
  · rw [e] at f
    exact b.2 f
  obtain ⟨j,z,s⟩ := b.1
  exact apart (at_idx s (by omega : j≤i) (by omega)) (live_at h (by omega) (by omega))

theorem boundary (p : 0<x) (w : n≤W x) (e : E x=1) (l : Nat) :
    tally n (tip x l) ≤ tally n (hole (T x) 0) := by
  apply offset (k:=l)
  intro i hi b
  obtain ⟨a,u,_⟩ := previous b (show 0≤l by omega)
  rw [Nat.sub_zero] at a u
  exact ⟨a,activated p (by omega) e u⟩

theorem start_row (p : 0<x) (w : n≤W x) (e : E x=1)
    (now : tally n (hole x 0) ≤ k) (next : tally n (hole (T x) 0) ≤ k)
    (l : Nat) : tally n (hole x l) ≤ (l+1)*k := by
  induction l with
  | zero => simpa using now
  | succ l ih =>
    have := boundary p w e l
    rw [splitRow,Nat.succ_mul (l+1)]
    omega

theorem first_mass (p : 0<x) (w : n≤W x)
    (few : ∀ s, s≤t → tally n (hole (O x s) 0) ≤ k) :
    mass x n t 1 ≤ gains x t * (84*k) := by
  have b : sheet x n t 11 hole ≤ gains x t * (12*k) := by
    induction t with
    | zero => simp [sheet,sample]
    | succ t ih =>
      have earlier := ih fun s hs => few s (by omega)
      unfold sheet at *
      rw [sample_next,gains_step p,Nat.add_mul]
      apply Nat.add_le_add earlier
      rcases (show E (O x t)=0 ∨ E (O x t)=1 by have := eb (O x t); omega) with e|e
      · simp [e]
      rw [e,Nat.one_mul,Nat.one_mul]
      have u := few (t+1) (by omega)
      rw [succ] at u
      exact start_row (ow x t p) (Nat.le_trans w (width_between x t).1) e (few t (by omega)) u 11
  have z := Nat.mul_le_mul_left 7 b
  rw [Nat.mul_left_comm,←Nat.mul_assoc 7 12,show 7*12=84 by decide] at z
  unfold mass
  change 7*sheet x n t 11 hole - _ ≤ _
  omega

theorem clean (p : 0<x) (w : n ≤ W x)
    (few : ∀ s, s<t → tally n (hole (O x s) 0) ≤ k) (pos : i<n)
    (past : i<gains x t+k) : hole (O x t) k i := by
  intro h
  obtain ⟨b,bt,born,all⟩ := history p (show i<W x by omega) h
  by_cases z : b=0
  · obtain ⟨a,hai,_⟩ := all 0 (by omega) (by omega)
    change i=a+(k+gains x t) at hai
    omega
  · obtain ⟨a,e,u⟩ := Or.resolve_left born z
    have := live_count e pos u
    have := few (b-1) (by omega)
    omega

theorem clean_column (p : 0<x) (w : n ≤ W x) (kp : 0<k)
    (few : ∀ s, s<t → tally n (hole (O x s) 0) ≤ k) (pos : i<n) :
    gains x t ≤ sample x t (fun y => mark (hole y k i)) + i := by
  induction t with
  | zero => rw [gains_zero]; omega
  | succ t ih =>
    have a := ih fun s hs => few s (by omega)
    rw [gains_step p,sample_next]
    by_cases z : i<gains x t+k
    · rw [yes (clean p w (fun s hs => few s (by omega)) pos z)]
      omega
    have := eb (O x t)
    omega

theorem sweep (p : 0<x) (w : n ≤ W x) (kp : 0<k)
    (few : ∀ s, s<t → tally n (hole (O x s) 0) ≤ k) :
    2*(gains x t*n)+n ≤ 2*sheet x n t k hole + n*n := by
  have h := acc_le (n:=n) fun i hi => clean_column p w kp few hi
  rw [acc_const,acc_add,Nat.mul_comm n] at h
  have e : acc n (fun j => sample x t (fun y => mark (hole y k j))) = sheet x n t k hole := by
    unfold sheet sample tally
    rw [acc_swap]
    exact acc_eq fun i _ => acc_mul n _ _
  rw [e] at h
  have z (m : Nat) : 2*acc m (fun i => i)+m = m*m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [acc_next,Nat.succ_mul m (m+1),Nat.mul_succ m m]
      omega
  have := z n
  omega

#print axioms sweep
end DecimalCrowds
