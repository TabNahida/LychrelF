import CrowdAllocation

/-! Compare the new charges to the number of births in two ranges.
The change of scale is integer arithmetic, with no rounding loss. -/
namespace DecimalRenewal
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
set_option maxHeartbeats 2000000
variable {x n t l r i j k a b h s d u : Nat} {v : Nat → Frame → Nat}

theorem longer {f : Nat → Nat} (le : i≤j) : acc i f≤acc j f := by
  induction j with
  | zero => rw [show i=0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i=j+1
    · rw [h]; exact Nat.le_refl _
    have := ih (by omega)
    rw [acc_next]
    omega

theorem interval (f : Nat → Nat) (a b : Nat) :
    acc (a+b) f=acc a f+acc b (fun j => f (a+j)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc,acc_next,ih,acc_next (fun j => f (a+j)),Nat.add_assoc]

theorem copies (f : Nat → Nat) {a : Nat} (p : 0<a) (n : Nat) :
    acc (n*a) (fun j => f (j/a))=a*acc n f := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : acc a (fun j => f ((n*a+j)/a))=a*f n := by
      rw [←acc_const a (f n)]
      apply acc_eq
      intro j hj
      rw [Nat.mul_comm n,Nat.mul_add_div p,Nat.div_eq_of_lt hj,Nat.add_zero]
    rw [Nat.succ_mul,interval,ih,h,acc_next f,Nat.mul_add]

theorem rescale (p : 0<x) (w : n≤W x) (t k : Nat) :
    7*F x n t k ≤ 7*F x n t (delay k) + 4*acc k (fun i => C x n t (delay k+4*i/7)) := by
  let f := fun i => C x n t (delay k+i)
  have s : acc ((k-delay k)*7) (fun j => f (j/7)) ≤
      acc (k*4) (fun j => f (4*(j/4)/7)) := by
    apply Nat.le_trans _ (longer (i:=(k-delay k)*7) (by unfold delay; omega))
    apply acc_le
    intro j hj
    exact monotone p w t (by omega)
  have u := copies (fun i => f (4*i/7)) (by decide : 0<4) k
  rw [copies f (by decide : 0<7),u] at s
  have a : F x n t k = F x n t (delay k) + acc (k-delay k) f := by
    have z := interval (C x n t) (delay k) (k-delay k)
    rw [show delay k+(k-delay k)=k by unfold delay; omega] at z
    exact z
  rw [a,Nat.mul_add]
  exact Nat.add_le_add_left s _

theorem scaled (cert : Gauge v) (p : 0<x) (space : 2*n+2≤W x)
    (short : 10+k<n) (t : Nat) :
    12*(k*C x n t k)+6*(k*(k*J x n t k))+21*F x n t k ≤
      28*H x n t+28*((k+delay k)*n)+49*F x n t (delay k) := by
  let l := 10+k
  let S := acc t fun s => fees (O x s) l n
  have a : delay k * (2*C x n t k + k*J x n t k) ≤ 2*S := by
    have a := acc_le (n:=t) fun s _ => fee (O x s) (10+k) n (by omega)
    rw [acc_mul,acc_add,acc_mul,acc_mul,acc_mul,delayed,show 10+k-10=k by omega] at a
    exact a
  have b : S ≤ delay k*n + sheet x n t (10+k) Marked := by
    rw [←delayed]
    exact allocation cert p space (by omega) short t
  have e := stock_total cert p (n:=n) (k:=k) (by omega) t
  have g := rescale p (n:=n) (by omega) t k
  have h := Nat.mul_le_mul_right (2*C x n t k + k*J x n t k)
    (show 3*k≤7*delay k by unfold delay; omega)
  rw [Nat.mul_assoc 7,Nat.mul_assoc 3,Nat.mul_add k,Nat.mul_left_comm k 2] at h
  rw [Nat.add_mul k]
  omega

theorem init_H (p : 0<x) (w : n≤W x) (k : Nat)
    (few : ∀ s, s≤t → tally n (hole (O x s) 0) ≤ k) :
    H x n t ≤ 11*(gains x t*k) := by
  induction t with
  | zero => simp [H,sheet,sample]
  | succ t ih =>
    have b := ih fun i hi => few i (by omega)
    unfold H sheet at *
    rw [sample_next,gains_step p,Nat.add_mul]
    rcases (show E (O x t)=0 ∨ E (O x t)=1 by have := eb (O x t); omega) with g|g
    · rw [g,Nat.zero_mul,Nat.zero_mul]; omega
    rw [g,Nat.one_mul,Nat.one_mul]
    have u := few (t+1) (by omega)
    rw [succ] at u
    have := start_row (ow x t p) (Nat.le_trans w (width_between x t).1) g (few t (by omega)) u 10
    omega

#print axioms scaled

noncomputable def Y (x n t K k : Nat) := F x n t k+12*(gains x t*K)

theorem recurrence (cert : Gauge v) (p : 0<x) (w : 2*n+2≤W x)
    {K : Nat} (short : 10+k<n) (lim : k≤K) (g : 2*n≤gains x t)
    (few : ∀ s, s≤t → tally n (hole (O x s) 0) ≤ K) :
    12*(k*C x n t k)+6*(k*(k*J x n t k))+21*Y x n t K k ≤
      49*Y x n t K (delay k) := by
  have q := scaled cert p w short t
  have a := init_H p (n:=n) (by omega) K few
  have b : (k+delay k)*n ≤ gains x t*K := by
    rw [Nat.mul_comm]
    have b := Nat.mul_le_mul_left n (show k+delay k≤2*K by unfold delay; omega)
    rw [Nat.mul_left_comm,←Nat.mul_assoc] at b
    exact Nat.le_trans b (Nat.mul_le_mul_right K g)
  unfold Y
  omega

theorem step_Y (K k x n t : Nat) :
    Y x n t K (k+1)=Y x n t K k+C x n t k := by
  rw [Y,Y,delta]
  omega

theorem raw (k K : Nat)
    (few : ∀ s, s<t → tally n (hole (O x s) 0) ≤ K) :
    C x n t k ≤ t*K ∧ (K≤10+k → C x n t k=0) := by
  have b (s : Nat) (st : s<t) : tally n (Fresh (O x s) (10+k)) ≤ K ∧
      (K≤10+k → tally n (Fresh (O x s) (10+k))=0) := by
    have u := few s st
    constructor
    · apply Nat.le_trans _ u
      apply enlarge
      intro j hj m
      have e := m.2
      obtain ⟨i,ij,_⟩ := m.1
      exact zero_iff.mpr (live_at e (by omega) (by omega))
    intro l
    apply blank
    intro j hj m
    have e := m.2
    obtain ⟨i,ij,_⟩ := m.1
    rw [show j-(10+k)=i by omega] at e
    have := live_count ij hj e
    omega
  have a : C x n t k ≤ t*K := by
    have e := acc_le (n:=t) fun s h => (b s h).1
    rw [acc_const] at e
    exact e
  refine ⟨a,fun l => ?_⟩
  have c := acc_eq (n:=t) (g:=fun _ => 0) (fun s h => (b s h).2 l)
  rw [acc_const,Nat.mul_zero] at c
  exact c

#print axioms recurrence

end DecimalRenewal
