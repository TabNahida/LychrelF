import CrowdPlacement
import CrowdShares

/-! At one distance, assign distinct columns to all matched debits
and keep one column for each window at the full scale. -/
namespace DecimalLifespan
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
open DecimalRenewal
set_option maxHeartbeats 3000000
variable {x n t l r i j k a b h s d u K m : Nat} {v : Nat → Frame → Nat}

theorem bill_count (pos : 0<h) (eq : h+delay r+j=R k) :
    tally n (Paid v x n k r j) ≤ tally n (Bill v x n k h r) := by
  apply inject (placeAt h r j)
  · intro i _ e
    have c : Bill v x n k h r (placeAt h r j i) := ⟨j,i,eq,e,rfl⟩
    obtain ⟨m,u,p,_,q,_⟩ := locate pos c
    exact ⟨by omega,c⟩
  intro i _ f a _ g same
  obtain ⟨b,t,_⟩ := f.1.1.1.1
  obtain ⟨c,z,_⟩ := g.1.1.1.1
  unfold placeAt at same
  omega

theorem bill_sum (v : Nat → Frame → Nat) (x n k : Nat) (pos : 0<h) (b : Nat) :
    acc b (fun r => tally n (Bill v x n k h r)) ≤
    tally n (fun a => ∃ r, r<b ∧ Bill v x n k h r a) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [acc_next]
    apply Nat.le_trans (Nat.add_le_add_right ih _)
    apply tally_add
    intro i
    by_cases e : Bill v x n k h b i
    · have a : ¬∃ r, r<b ∧ Bill v x n k h r i := by
        rintro ⟨r,l,z⟩
        exact Nat.ne_of_lt l (unique_rank pos z e)
      have f : ∃ r, r<b+1 ∧ Bill v x n k h r i := ⟨b,by omega,e⟩
      rw [no a,yes e,yes f]
      decide
    rw [no e,Nat.add_zero]
    apply mark_le
    rintro ⟨r,l,a⟩
    exact ⟨r,by omega,a⟩

theorem fixed_layer (v : Nat → Frame → Nat) (x n : Nat) (pos : 0<h) (hi : h≤R k) :
    tally n (Fresh x (10+k)) + acc k (fun r => tally n (Bill v x n k h r)) ≤
    tally n (Claim v x n k h) := by
  have a : tally n (Fresh x (10+k)) ≤ tally n (Backup x k h) := by
    apply offset (k:=west h)
    intro i _ z
    obtain ⟨s,e,_⟩ := z.1
    have t := (fit_span (l:=10+k) (by omega)
      (show h≤span (10+k) by unfold span; unfold R at hi; omega)).2
    have q : west h≤i := by omega
    unfold Backup
    exact ⟨q,by rwa [Nat.sub_add_cancel q]⟩
  apply Nat.le_trans (Nat.add_le_add a (bill_sum v x n k pos k))
  apply tally_add
  intro c
  by_cases b : Backup x k h c
  · have a : ¬∃ r, r<k ∧ Bill v x n k h r c := by
      rintro ⟨_,_,e⟩
      exact outside pos e b
    have q : Claim v x n k h c := Or.inl b
    rw [yes b,no a,yes q]
    decide
  rw [no b,Nat.zero_add]
  exact mark_le fun ⟨r,_,z⟩ => Or.inr ⟨r,z⟩

theorem flip (f : Nat → Nat) (d : Nat) :
    acc d (fun j => f (d-(j+1))) = acc d f := by
  have a := reverse_sum f (Nat.le_refl d)
  rw [Nat.sub_self,acc_zero,Nat.add_zero] at a
  rw [←a]
  exact acc_eq fun j _ => by rw [show d-(j+1)=d-1-j by omega]

noncomputable def booked (v : Nat → Frame → Nat) (x n k : Nat) :=
  acc (R k) fun h => tally n (Claim v x n k (h+1))

theorem link (v : Nat → Frame → Nat) (x n k : Nat) :
    R k*tally n (Fresh x (10+k)) + entries v x n k ≤
    booked v x n k + acc k (misses x n k) := by
  have a := acc_le (n:=R k) fun h hi => fixed_layer v x n (h:=h+1) (by omega) hi
  rw [acc_add,acc_const,acc_swap (R k) k] at a
  let g := fun r h => tally n (Bill v x n k (h+1) r)
  have q (r : Nat) : acc (R k-delay r) (fun j => tally n (From v x (10+r) j)) ≤
      acc (R k) (g r) + acc k (fun j => tally n (Miss x n k r j)) := by
    have e := (choose_level k).2.2
    have b := acc_le (n:=R k-delay r) fun j _ => divide v x n k r j
    rw [acc_add] at b
    apply Nat.le_trans b
    apply Nat.add_le_add _ (longer (by omega))
    apply Nat.le_trans _ (longer (i:=R k-delay r) (by omega))
    rw [←flip (g r)]
    apply acc_le
    intro j hj
    exact bill_count (by omega) (by omega)
  have b := acc_le (n:=k) fun r _ => q r
  rw [acc_add,acc_swap k k] at b
  unfold entries booked misses
  unfold g at b
  omega

theorem matched (v : Nat → Frame → Nat) (x n t k : Nat) :
    R k*C x n t k + acc t (fun s => entries v (O x s) n k) ≤
    acc t (fun s => booked v (O x s) n k) + extra x n t k := by
  have a := acc_le (n:=t) fun s _ => link v (O x s) n k
  rw [acc_add,acc_mul,acc_add t (fun s => booked v (O x s) n k),acc_swap t k] at a
  exact a

#print axioms matched
end DecimalLifespan
