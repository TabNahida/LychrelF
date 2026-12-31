import CrowdTrace

/-! A debit from offset r and age j can usually be paid by a mark
at width distance R - delay r - j. A short birth may lack space. -/
namespace DecimalLifespan
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
open DecimalRenewal
set_option maxHeartbeats 3000000
variable {x n t l r i j k a b h s d u K m : Nat} {v : Nat → Frame → Nat}

def cut (k j : Nat) := k-(3+7*j/3)

def Reaches (x n k r j i : Nat) : Prop :=
  ∃ m u, cut k j≤m ∧ u<n ∧ i+m=u+(r+j) ∧ Initial x (10+m) u

def Paid (v : Nat → Frame → Nat) (x n k r j i : Nat) :=
  From v x (10+r) j i ∧ Reaches x n k r j i

def Miss (x n k r j i : Nat) :=
  Initial x (10+r+j) i ∧ ¬Reaches x n k r j i

theorem divide (v : Nat → Frame → Nat) (x n k r j : Nat) :
    tally n (From v x (10+r) j) ≤
    tally n (Paid v x n k r j)+tally n (Miss x n k r j) := by
  apply union_bound
  intro i _ e
  by_cases h : Reaches x n k r j i
  · exact Or.inl ⟨e,h⟩
  exact Or.inr ⟨e.1,h⟩

theorem no_miss (x n : Nat) (wide : cut k j≤r+j) :
    tally n (Miss x n k r j)=0 := by
  apply blank
  rintro i hi ⟨b,e⟩
  exact e ⟨r+j,i,wide,hi,rfl,by rwa [←Nat.add_assoc]⟩

/-- Trim a first window at its right end. The new window is still
first, as an extra column on its left would extend the original. -/
theorem trim (f : Initial x (10+m) i) (l : a≤m) :
    Initial x (10+a) (i-(m-a)) := by
  obtain ⟨⟨⟨b,e,z⟩,active⟩,_,short⟩ := f
  have b₀ : i-(10+m)=b := by omega
  have h : Bar (T x) (i-(m-a)) (10+a) :=
    ⟨b,by omega,sub z (by omega) (by omega)⟩
  refine ⟨⟨h,fun j hj => live_at active (by omega) (by omega)⟩,h,?_⟩
  rintro ⟨c,u,⟨q,v,w⟩⟩
  apply short
  obtain ⟨s,p,t⟩ := z
  have eq : q=s := by
    have h : c+1=b+0 := by omega
    have e := w 1 (by omega)
    rw [h,t 0 (by omega)] at e
    exact e.symm
  refine ⟨c,by omega,s,p,fun j hj => ?_⟩
  by_cases h : j=0
  · rw [h,w 0 (by omega),eq]
  rw [show c+j=b+(j-1) by omega,t _ (by omega)]

/-- Each longer start removes one opportunity for a missing mark. -/
theorem deduct (x n : Nat) (large : cut k j≤m) (len : r+j≤m) :
    tally n (Miss x n k r j) + tally n (Initial x (10+m)) ≤
    tally n (Initial x (10+r+j)) := by
  let w := m-(r+j)
  let p := fun i => Initial x (10+m) (i+w) ∧ i+w<n
  have shifted : tally n (Initial x (10+m)) ≤ tally n p := by
    apply offset (k:=w)
    intro i hi b
    have e := b.1.1
    obtain ⟨a,t,_⟩ := e
    have h : w≤i := by unfold w; omega
    unfold p
    exact ⟨h,by rwa [Nat.sub_add_cancel h],by rwa [Nat.sub_add_cancel h]⟩
  apply Nat.le_trans (Nat.add_le_add_left shifted _)
  apply tally_add
  intro i
  by_cases h : p i
  · have e := trim h.1 len
    rw [←Nat.add_assoc,show i+w-(m-(r+j))=i by unfold w; omega] at e
    have z : ¬Miss x n k r j i :=
      fun f => f.2 ⟨m,i+w,large,h.2,by unfold w; omega,h.1⟩
    rw [no z,yes h,yes e]
    decide
  rw [no h,Nat.add_zero]
  exact mark_le fun e => e.1

noncomputable def misses (x n k j : Nat) :=
  acc k fun r => tally n (Miss x n k r j)

theorem residual (x n : Nat) (room : n≤W x) (p : 0<x)
    (lo : j≤m) (hi : m≤k) (cutoff : cut k j≤m) :
    misses x n k j + ((m-j)*tally n (Initial x (10+m)) + tally n (Fresh x (10+m))) ≤
      tally n (Fresh x (10+j)) := by
  have b := acc_le (n:=m-j) fun r hr => deduct (r:=r) x n cutoff (by omega)
  rw [acc_add,acc_const] at b
  have e : acc (m-j) (fun r => tally n (Initial x (10+r+j))) =
      acc (m-j) (fun r => tally n (Initial x (10+j+r))) :=
    acc_eq fun r _ => by rw [show 10+r+j=10+j+r by omega]
  rw [e] at b
  have g := initial_count p room (m-j) (10+j)
  rw [show 10+j+(m-j)=10+m by omega] at g
  have z : acc (k-(m-j)) (fun r => tally n (Miss x n k (m-j+r) j))=0 := by
    rw [←Nat.mul_zero (k-(m-j)),←acc_const]
    exact acc_eq fun r _ => no_miss x n (by omega)
  have a := interval (fun r => tally n (Miss x n k r j)) (m-j) (k-(m-j))
  rw [show m-j+(k-(m-j))=k by omega,z] at a
  unfold misses
  omega

#print axioms residual
end DecimalLifespan
