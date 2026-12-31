import CrowdRatio

/-! Keep the persistence witness at the birth row. This makes it
possible to match a debit on a future row to an earlier width. -/
namespace DecimalLifespan
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
open DecimalRenewal
set_option maxHeartbeats 3000000
variable {x n t l r i j k a b h s d u K m : Nat} {v : Nat → Frame → Nat}

def From (v : Nat → Frame → Nat) (x r d i : Nat) :=
  Initial x (r+d) i ∧ Pending v (T x) r d i

theorem left_step (cert : Gauge v) (p : 0<x) (room : n+3≤W x) (size : 10≤r) (d : Nat) :
    stock v (T x) n r d ≤ stock v x n r (d+E x) + tally n (From v x r d) := by
  let old := fun i => Pending v (T x) r d i ∧ ¬Initial x (r+d) i
  have a : stock v (T x) n r d ≤ tally n old + tally n (From v x r d) := by
    apply union_bound
    intro i hi e
    by_cases b : Initial x (r+d) i
    · exact Or.inr ⟨b,e⟩
    exact Or.inl ⟨e,b⟩
  apply Nat.le_trans a
  apply Nat.add_le_add_right
  apply inject (prior x (r+d))
  · intro i hi h
    exact ⟨by unfold prior; split <;> omega,earlier cert p (by omega) size h.1 h.2⟩
  intro i hi b j hj c eq
  have u (k) : prior x (r+d) k ≤ k ∧ k ≤ prior x (r+d) k+1 := by unfold prior; split <;> omega
  have := u i
  have := u j
  by_cases f : i<j
  · exact False.elim (left_gap c.1.1 b.1.1.1 f (by omega))
  by_cases g : j<i
  · exact False.elim (left_gap b.1.1 c.1.1.1 g (by omega))
  omega

theorem debit_saved (cert : Gauge v) (p : 0<x) (room : n+l+3≤W x) (size : 10≤r) (big : 10≤l)
    (h : Nat) (hd : h=span l-span r) :
    acc h (stock v (T x) n r) + E x*tally n (Used x l r) ≤
      acc h (stock v x n r) + acc h (fun j => tally n (From v x r j)) := by
  have f := acc_le (n:=h) fun j _ => left_step cert p (n:=n) (by omega) size j
  rw [acc_add] at f
  rcases (show E x=0 ∨ E x=1 by have := eb x; omega) with e|e
  · simp only [e,Nat.add_zero,Nat.zero_mul] at f ⊢
    have z : acc h (fun j => stock v x n r j) = acc h (stock v x n r) := rfl
    omega
  have m := oldest cert p room size big h hd
  have b := shift h (stock v x n r)
  rw [e,Nat.one_mul]
  rw [e] at f
  omega

noncomputable def account (v : Nat → Frame → Nat) (x n t r d : Nat) :=
  acc t fun i => acc d fun j => tally n (From v (O x i) r j)

theorem traced (cert : Gauge v) (p : 0<x) (room : n+l+3≤W x) (size : 10≤r) (big : 10≤l)
    (t h : Nat) (hd : h=span l-span r) :
    cost x n t l r ≤ n + account v x n t r h := by
  suffices b : acc h (stock v (O x t) n r) + cost x n t l r ≤
      n + account v x n t r h by omega
  induction t with
  | zero =>
    have a := budget (v:=v) n x r h
    have := limit n (hole x (r+h))
    rw [show O x 0=x from rfl]
    simp only [cost,sample,account,acc_zero,Nat.add_zero]
    omega
  | succ t ih =>
    have w := (width_between x t).1
    have b := debit_saved cert (ow x t p) (n:=n) (l:=l) (by omega) size big h hd
    unfold cost account at *
    simp only [sample_next,acc_next,succ]
    omega

def R (k : Nat) := 3*k/7
def limitLevel (k : Nat) := 7*(R k)/3

theorem choose_level (k : Nat) :
    span (10+limitLevel k)=R k ∧ limitLevel k≤k ∧ R k≤k := by
  unfold limitLevel R span
  omega

noncomputable def entries (v : Nat → Frame → Nat) (x n k : Nat) :=
  acc k fun r => acc (R k-delay r) fun j => tally n (From v x (10+r) j)

theorem receipts (cert : Gauge v) (p : 0<x) (space : 2*n+2≤W x)
    (small : 10+k<n) (t : Nat) :
    sheet x n t (10+limitLevel k) Marked ≤
    H x n t + k*n + acc t fun i => entries v (O x i) n k := by
  obtain ⟨eq,lk,_⟩ := choose_level k
  have a := partition cert p (n:=n) (k:=limitLevel k) (by omega) t
  have e := longer (f:=fun i => cost x n t (10+limitLevel k) (10+i)) lk
  have u := acc_le (n:=k) fun r _ =>
    traced cert p (n:=n) (l:=10+limitLevel k) (by omega)
      (show 10≤10+r by omega) (by omega) t (R k-delay r) (by rw [eq,delayed])
  rw [acc_add,acc_const] at u
  unfold account at u
  rw [acc_swap k t] at u
  unfold entries DecimalRenewal.H
  omega

#print axioms receipts
end DecimalLifespan
