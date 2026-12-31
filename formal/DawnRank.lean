import DawnCheck

namespace DecimalRead.Back
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

theorem key_lt (x i k : Nat) : key x i k < 32^k := by
  induction k generalizing i with
  | zero => simp [key]
  | succ k ih =>
    rw [key,Nat.pow_succ]
    have := qBound x i
    have v := ih (i+1)
    omega

theorem drop (x i k : Nat) : key x i (k+1)%32^k=key x i k := by
  have more (j n : Nat) : key x j (n+1)=key x j n+pair ten x (j+n)*32^n := by
    induction n generalizing j with
    | zero => simp [key]
    | succ n ih =>
      rw [key,ih,key.eq_2 x j n,Nat.mul_add,←Nat.add_assoc,Nat.pow_succ,
          show j+1+n=j+(n+1) by omega]
      congr 1
      rw [←Nat.mul_assoc (pair ten x (j+(n+1))),Nat.mul_comm 32]
  rw [more,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (key_lt x i k)]

theorem findBound (z : blocked k h (key x 0 k)=true) :
    ∃ i, i<1024 ∧ dataAt i=key x 0 (size i) ∧ 0<rank i ∧ rank i<h := by
  induction k with
  | zero => simp [blocked] at z
  | succ k ih =>
    rw [blocked,Bool.or_eq_true,drop] at z
    rcases z with r | r
    · let j := index (k+1) (key x 0 (k+1))
      have e : size j=k+1 ∧ dataAt j=key x 0 (k+1) ∧ 0<rank j ∧ rank j<h := by
        simpa [lowerRank,j,and_assoc] using r
      refine ⟨j,Nat.mod_lt _ (by decide : 0<1024),?_,e.2.2⟩
      rw [e.1,e.2.1]
    exact ih r

theorem earlier (hx : 0<x) (n : Nat) (h : Nat) (b : h ≤ n+1)
    (k : Nat) : blocked k h (key (O x n) 0 k) ≠ true := by
  induction n generalizing h k with
  | zero =>
    intro e
    obtain ⟨i,_,_,p,q⟩ := findBound e
    omega
  | succ n ih =>
    intro e
    obtain ⟨i,u,r,v,l⟩ := findBound e
    have s := extract passed u
    have a : rank i ≠ 0 := Nat.ne_of_gt v
    simp only [audit,beq_iff_eq,a,Bool.or_eq_true,false_or,Bool.and_eq_true,r] at s
    apply ih (rank i) (by omega) (size i)
    apply real_all (at_pos hx n)
    unfold gate
    rw [ite_eq_left rfl]
    split
    · exact s.1.2
    · exact s.2

end DecimalRead.Back
