import CrowdDisjoint

/-! At each column compare the number of distinct claims with the
number of marked sampled rows. The early widths contribute R n. -/
namespace DecimalLifespan
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
open DecimalRenewal
set_option maxHeartbeats 3000000
variable {x n t l r i j k a b h s d u K m : Nat} {v : Nat → Frame → Nat}

def Seat (x l j y : Nat) : Prop :=
  ∃ t h, 0<h ∧ h≤span l ∧ W (O x t)+span l=y+h ∧ ∃ m, Shadow (O x t) m h j

theorem count_marked (p : 0<x) (j l : Nat) :
    tally (W (O x t)+span l) (Seat x l j) ≤
      span l + sample x t (fun y => mark (Marked y l j)) := by
  induction t with
  | zero =>
    have z : tally (W x) (Seat x l j) = 0 := by
      apply blank
      rintro y hy ⟨u,h,_,b,e,_⟩
      have := (width_between x u).1
      omega
    have := segment (Seat x l j) (show W x ≤ W x+span l by omega)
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
    rintro ⟨u,h,hp,b,w,r,g⟩
    have time : t ≤ u := by
      by_cases a : u ≤ t
      · have := laterWidth x a
        omega
      omega
    have eq : O (O x t) (u-t)=O x u := by
      have z : O x (t+(u-t))=O (O x t) (u-t) := VanLandingham.append_at ten rfl _
      rw [show t+(u-t)=u by omega] at z
      exact z.symm
    refine ⟨u-t,h,hp,b,?_,r,?_⟩
    · rw [eq]; omega
    · rwa [eq]

theorem column (cert : Gauge v) (p : 0<x) (room : j+(10+k)+4≤W x) :
    area t (R k) (fun s h => Claim v (O x s) n k (h+1) j) ≤
      R k + sample x t (fun y => mark (Marked y (10+limitLevel k) j)) := by
  have q := count_marked (t:=t) p j (10+limitLevel k)
  have z := (choose_level k).1
  rw [z] at q
  apply Nat.le_trans _ q
  apply place (fun s h => W (O x s)+R k-(h+1))
  · intro s st h hb a
    have := laterWidth x (show s ≤ t by omega)
    exact ⟨by omega,s,h+1,by omega,by omega,by omega,source (by omega) hb a⟩
  · intro s st a ha first u ut b hb last e
    by_cases h : s < u
    · exact False.elim (disjoint cert p room (by omega) hb h (by omega) first last)
    by_cases q' : u < s
    · exact False.elim (disjoint cert p room (by omega) ha q' (by omega) last first)
    have eq : s=u := by omega
    subst u
    exact ⟨rfl,by omega⟩

theorem packing (cert : Gauge v) (p : 0<x) (w : 2*n+2≤W x)
    (small : 10+k<n) (t : Nat) :
    acc t (fun s => booked v (O x s) n k) ≤ R k*n + sheet x n t (10+limitLevel k) Marked := by
  let l := 10+limitLevel k
  have a := acc_le (n:=n) (fun j hj =>
    column (n:=n) (t:=t) cert p (show j+(10+k)+4 ≤ W x by omega))
  rw [acc_add, acc_const,Nat.mul_comm n] at a
  have b : acc n (fun j => sample x t (fun y => mark (Marked y l j))) = sheet x n t l Marked := by
    unfold sheet sample tally
    rw [acc_swap]
    exact acc_eq fun i _ => acc_mul n _ _
  rw [b] at a
  suffices h : acc t (fun s => booked v (O x s) n k) =
      acc n (fun j => area t (R k) (fun s h => Claim v (O x s) n k (h+1) j)) by
    rwa [h]
  unfold area booked tally
  rw [acc_swap n t]
  exact acc_eq fun i _ => acc_swap _ _ _

theorem net (cert : Gauge v) (p : 0<x) (w : 2*n+2≤W x)
    (len : 5≤k) (small : 10+k<n) (t : Nat) :
    51*F x n t k ≤ 100*F x n t (knee k)+49*(DecimalRenewal.H x n t+(k+R k)*n) := by
  have a := receipts cert p w small t
  have b := matched v x n t k
  have c := packing cert p w small t
  have d := estimate p (by omega : n≤W x) t len
  rw [Nat.add_mul k]
  omega

theorem recurrence (cert : Gauge v) (p : 0<x) (w : 2*n+2≤W x)
    (len : 5≤k) (small : 10+k<n) (lim : k≤K) (g : 2*n≤gains x t)
    (few : ∀ s, s≤t → tally n (hole (O x s) 0) ≤ K) :
    51*Y x n t K k ≤ 100*Y x n t K (knee k) := by
  have a := net cert p w len small t
  have b := init_H p (n:=n) (by omega) K few
  have c : (k+R k)*n ≤ gains x t*K := by
    rw [Nat.mul_comm]
    have b := Nat.mul_le_mul_left n (show k+R k≤2*K by unfold R; omega)
    rw [Nat.mul_left_comm,←Nat.mul_assoc] at b
    exact Nat.le_trans b (Nat.mul_le_mul_right K g)
  unfold Y
  omega

#print axioms recurrence
end DecimalLifespan
