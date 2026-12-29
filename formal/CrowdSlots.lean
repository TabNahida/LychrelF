import CrowdMap
import CrowdShadow

/-!
Count shadows once per width. The first r widths are available to
cover the left boundary in time. At every later width, sample the
last term before the next width increase.
-/
namespace DecimalCrowds
open DecimalRoots
open DecimalTypical (Frame)
variable {x l n t j k s : Nat} {v : Nat → Frame → Nat}
set_option maxHeartbeats 1800000

def Slot (x l j y : Nat) : Prop :=
  ∃ t h, 0<h ∧ h≤span l ∧ W (O x t)+span l=y+h ∧ Shadow (O x t) l h j

noncomputable def sample (x t : Nat) (f : Nat → Nat) :=
  acc t (fun i => E (O x i)*f (O x i))

noncomputable def sheet (x n t l : Nat) (P : Nat → Nat → Nat → Prop) :=
  sample x t fun y => tally n (P y l)

theorem sample_next (x t) (f : Nat → Nat) :
    sample x (t+1) f = sample x t f + E (O x t)*f (O x t) := rfl

theorem slot_limit (cert : Gauge v) (p : 0 < x) (room : j+l+4 ≤ W x) (size : 10 ≤ l) :
    tally (W (O x t)+span l) (Slot x l j) ≤
      span l + sample x t (fun y => mark (free y l j)) := by
  induction t with
  | zero =>
    have z : tally (W x) (Slot x l j) = 0 := by
      apply blank
      rintro y hy ⟨u,h,_,b,e,_⟩
      have := (width_between x u).1
      omega
    have := segment (Slot x l j) (show W x ≤ W x+span l by omega)
    change tally (W x+span l) _ ≤ span l + 0
    omega
  | succ t ih =>
    rw [sample_next,succ,plus _ (ow x t p)]
    rcases (show E (O x t)=0 ∨ E (O x t)=1 by have := eb (O x t); omega) with e|e
    · simpa only [e,Nat.zero_mul,Nat.add_zero] using ih
    rw [e,Nat.one_mul,show W (O x t)+1+span l=W (O x t)+span l+1 by omega,addone,
        ← Nat.add_assoc]
    apply Nat.add_le_add ih
    apply mark_le
    rintro ⟨u,h,hp,b,w,g⟩
    have time : t ≤ u := by
      by_cases a : u ≤ t
      · have := laterWidth x a
        omega
      omega
    exact noBlock cert p room size b time (by omega) g

theorem slot_cost (cert : Gauge v) (p : 0 < x) (room : j+l+4 ≤ W x) (size : 10 ≤ l) :
    area t (span l) (fun s k => Shadow (O x s) l (k+1) j) ≤
      span l + sample x t (fun y => mark (free y l j)) := by
  apply Nat.le_trans _ (slot_limit cert p room size)
  apply place (fun s k => W (O x s)+span l-(k+1))
  · intro s st k hk a
    have := laterWidth x (show s ≤ t by omega)
    exact ⟨by omega,s,k+1,by omega,hk,by omega,a⟩
  · intro s st a ha first u ut b hb last e
    by_cases h : s < u
    · exact False.elim (separate cert p room size hb h (by omega) first last)
    by_cases k : u < s
    · exact False.elim (separate cert p room size ha k (by omega) last first)
    have eq : s=u := by omega
    subst u
    exact ⟨rfl,by omega⟩

noncomputable def fees (x l n : Nat) :=
  acc (span l) fun k => tally n (Shadow x l (k+1))

theorem slots (cert : Gauge v) (p : 0 < x) (w : 2*n+2 ≤ W x) (size : 10 ≤ l)
    (small : l<n) (t : Nat) :
    acc t (fun s => fees (O x s) l n) ≤ span l*n + sheet x n t l free := by
  have a := acc_le (n:=n) (fun j hj =>
    slot_cost (t:=t) cert p (show j+l+4 ≤ W x by omega) size)
  rw [acc_add, acc_const,Nat.mul_comm n] at a
  have b : acc n (fun j => sample x t (fun y => mark (free y l j))) = sheet x n t l free := by
    unfold sheet sample tally
    rw [acc_swap]
    exact acc_eq fun i _ => acc_mul n _ _
  rw [b] at a
  suffices h : acc t (fun s => fees (O x s) l n) =
      acc n (fun j => area t (span l) (fun s k => Shadow (O x s) l (k+1) j)) by
    rwa [h]
  unfold area fees tally
  rw [acc_swap n t]
  exact acc_eq fun i _ => acc_swap _ _ _

#print axioms slots
end DecimalCrowds
