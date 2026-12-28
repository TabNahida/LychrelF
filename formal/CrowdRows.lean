import CrowdColumns
/-!
Every run with at least l+1 sites contributes its first l sites to the
short endings. None of these can pay for an earlier birth. This extra
disjointness gives the strict improvement over the square-root exponent.
-/
namespace DecimalCrowds
open DecimalRoots
variable {x k l n t i : Nat}

theorem previous (e : tip x l i) (h : k≤l) :
    l-k≤i ∧ tip x k (i-(l-k)) ∧ ¬free x l (i-(l-k)) := by
  obtain ⟨⟨a,z,s⟩,noPrev⟩ := e
  rw [show i-(l-k)=a+k by omega]
  refine ⟨by omega,⟨⟨a,rfl,sub s (by omega) (by omega)⟩,?_⟩,?_⟩
  · rintro ⟨b,y,w⟩
    obtain ⟨u,f,d⟩ := s
    obtain ⟨v,g,c⟩ := w
    have ev : u=v := by
      have t0 := d 0 (by omega)
      have t1 := c 1 (by omega)
      rwa [show a+0=b+1 by omega,t1,eq_comm] at t0
    apply noPrev
    refine ⟨b,by omega,v,g,fun r hr => ?_⟩
    by_cases r0 : r=0
    · exact c r (by omega)
    rw [show b+r=a+(r-1) by omega,d (r-1) (by omega),ev]
  · exact fun q => q ⟨a,by omega,by omega,s⟩

theorem tally_add {p q u : Nat → Prop}
    (h : ∀ i, mark (p i)+mark (q i) ≤ mark (u i)) :
    tally n p + tally n q ≤ tally n u := by
  unfold tally
  rw [← acc_add]
  exact acc_le fun i _ => h i

theorem row (x l n : Nat) :
    tally n (free x l) + l * tally n (tip x l) ≤ tally n (hole x l) := by
  let A := fun k i => hole x k i ∧ ¬free x l i
  have h (k : Nat) (le : k≤l) : k*tally n (tip x l) ≤ tally n (A k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have z : tally n (tip x l) ≤ tally n (fun i => tip x k i ∧ ¬free x l i) :=
        offset (k:=l-k) (fun i _ e => previous e (by omega))
      have m : tally n (A k)+tally n (fun i => tip x k i ∧ ¬free x l i) ≤
          tally n (A (k+1)) := by
        apply tally_add
        intro i
        by_cases y : hole x k i
        · have j : ¬ (tip x k i ∧ ¬free x l i) := fun u => y u.1.1
          rw [no j,Nat.add_zero]
          by_cases u : A k i
          · have v : A (k+1) i := ⟨fun a => y (bar_small a (by omega)),u.2⟩
            rw [yes v]; exact unit _
          rw [no u]; omega
        have j : ¬ A k i := fun u => y u.1
        rw [no j,Nat.zero_add]
        by_cases u : tip x k i ∧ ¬free x l i
        · have v : A (k+1) i := ⟨u.1.2,u.2⟩
          rw [yes v]; exact unit _
        rw [no u]; omega
      rw [Nat.succ_mul]
      exact Nat.le_trans (Nat.add_le_add (ih (by omega)) z) m
  apply Nat.le_trans (Nat.add_le_add_left (h l (by omega)) _)
  apply tally_add
  intro i
  by_cases u : free x l i
  · have v : ¬ A l i := fun y => y.2 u
    have z : hole x l i := cold_short u
    rw [no v,Nat.add_zero,yes z]; exact unit _
  rw [no u,Nat.zero_add]
  by_cases v : A l i
  · rw [yes v.1]; exact unit _
  rw [no v]; omega

theorem rows (x n t l : Nat) :
    totalAt x n t l free + l * totalAt x n t l tip ≤ totalAt x n t l hole := by
  have u := acc_le (n:=t) (fun s _ => row (O x s) l n)
  rw [acc_add,acc_mul] at u
  exact u

theorem splitRow (x l n : Nat) :
    tally n (hole x (l+1)) = tally n (hole x l)+tally n (tip x l) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [addone,addone n (hole x l),addone n (tip x l),ih]
    by_cases h : hole x l n
    · have g : hole x (l+1) n := fun u => h (bar_small u (by omega))
      have e : ¬ tip x l n := fun u => h u.1
      rw [yes h,yes g,no e]; omega
    have p : Bar x n l := Classical.byContradiction h
    rw [no h]
    by_cases g : hole x (l+1) n
    · have e : tip x l n := ⟨p,g⟩
      rw [yes g,yes e]; omega
    have e : ¬tip x l n := fun u => g u.2
    rw [no g,no e]; omega

theorem splitArea (x n t l : Nat) :
    totalAt x n t (l+1) hole = totalAt x n t l hole+totalAt x n t l tip := by
  unfold totalAt area
  simp only [splitRow,acc_add]

#print axioms rows
#print axioms splitArea
end DecimalCrowds
