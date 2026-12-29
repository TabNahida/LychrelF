import CrowdSlots

/-!
The first new window starting a run earns the whole width of its
shadow. Every further window earns at least one more column.
-/
namespace DecimalCrowds
open DecimalRoots
variable {x i j l h n r a : Nat}
set_option maxHeartbeats 1800000

def Initial (x l i : Nat) := Fresh x l i ∧ Edge (T x) i l

theorem left_gap (edge : Edge x i l) (bar : Bar x j l) (lt : j<i) (hi : i≤j+l) :
    False := by
  obtain ⟨⟨a,m,⟨z,f,d⟩⟩,short⟩ := edge
  obtain ⟨b,w,⟨v,g,k⟩⟩ := bar
  have at_pos (y : Nat) (lo : b ≤ y) (hy : y ≤ j) : Q x y = v := by
    rw [show y=b+(y-b) by omega]; exact k _ (by omega)
  have eq : v=z := by
    have e := at_pos a (by omega) (by omega)
    rw [← Nat.add_zero a,d 0 (by omega)] at e
    exact e.symm
  apply short
  refine ⟨a-1,by omega,z,f,fun u hu => ?_⟩
  by_cases p : u=0
  · rw [at_pos _ (by omega) (by omega),eq]
  rw [show a-1+u=a+(u-1) by omega,d _ (by omega)]

def Bonus (x l h r j : Nat) := ∃ i, Initial x l i ∧ j+west h<i ∧ i≤j+west h+r

theorem bonus (x l h n : Nat) (fit : west h+r≤l) :
    r*tally n (Initial x l) ≤ tally n (Bonus x l h r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    let P := fun j => Initial x l (j+(west h+(r+1)))
    have a : tally n (Initial x l) ≤ tally n P := by
      apply offset (k:=west h+(r+1))
      intro i _ h₀
      obtain ⟨b,e,_⟩ := h₀.1.1
      unfold P
      rw [Nat.sub_add_cancel (show west h+(r+1)≤i by omega)]
      exact ⟨by omega,h₀⟩
    rw [Nat.succ_mul]
    apply Nat.le_trans (Nat.add_le_add (ih (by omega)) a)
    apply tally_add
    intro j
    by_cases b : P j
    · have e : ¬ Bonus x l h r j := by
        rintro ⟨i,c,u,v⟩
        exact left_gap b.2 c.1.1 (by omega) (by omega)
      have z : Bonus x l h (r+1) j := ⟨_,b,by omega,by omega⟩
      rw [no e,yes b,yes z]
      omega
    rw [no b,Nat.add_zero]
    apply mark_le
    rintro ⟨i,c,u,v⟩
    exact ⟨i,c,u,by omega⟩

def spare (l h : Nat) := l-(west h+east h)

theorem level_fee (x l h n : Nat) (fit : west h+east h≤l) :
    tally n (Fresh x l) + spare l h * tally n (Initial x l) ≤ tally n (Shadow x l h) := by
  let P := fun j => Fresh x l (j+west h)
  have a : tally n (Fresh x l) ≤ tally n P := by
    apply offset (k:=west h)
    intro i _ h₀
    obtain ⟨b,e,_⟩ := h₀.1
    unfold P
    rw [Nat.sub_add_cancel (show west h≤i by omega)]
    exact ⟨by omega,h₀⟩
  apply Nat.le_trans (Nat.add_le_add a (bonus x l h n (r:=spare l h) (by unfold spare; omega)))
  apply tally_add
  intro j
  by_cases b : P j
  · have e : ¬ Bonus x l h (spare l h) j := by
      rintro ⟨i,c,u,v⟩
      exact left_gap c.2 b.1 u (by unfold spare at v; omega)
    have z : Shadow x l h j := ⟨_,b,by omega,by omega⟩
    rw [yes b,no e,yes z]
    omega
  rw [no b,Nat.zero_add]
  apply mark_le
  rintro ⟨i,c,u,v⟩
  exact ⟨i,c.1,by omega,by unfold spare at v; omega⟩

theorem triangle (l r : Nat) :
    6*r*l ≤ 6*acc r (fun k => spare l (k+1)) + 42*r + 7*r*(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have a : 3*l ≤ 3*spare l (r+1)+21+7*(r+1) := by
      unfold spare west east
      omega
    rw [acc_next]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at *
    omega

theorem fee (x l n : Nat) (size : 10 ≤ l) :
    span l * (2*tally n (Fresh x l) + (l-10)*tally n (Initial x l)) ≤ 2*fees x l n := by
  have u := acc_le (n:=span l) fun k hk => level_fee x l (k+1) n (fit_span size hk).2
  rw [acc_add,acc_const] at u
  have a : acc (span l) (fun k => spare l (k+1)*tally n (Initial x l)) =
      acc (span l) (fun k => spare l (k+1))*tally n (Initial x l) := by
    rw [Nat.mul_comm _ (tally _ _),←acc_mul]
    exact acc_eq fun i _ => Nat.mul_comm _ _
  rw [a] at u
  have b : span l * (l-10) ≤ 2*acc (span l) (fun k => spare l (k+1)) := by
    have f := triangle l (span l)
    have g : 7*span l+24 ≤ 3*l := (fit_span size (Nat.le_refl _)).1
    have h := Nat.mul_le_mul_right (span l) g
    rw [Nat.add_mul,Nat.mul_right_comm 3 l,Nat.mul_comm 24] at h
    rw [Nat.mul_sub, Nat.mul_comm _ 10]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc 6,Nat.mul_assoc 7] at f
    simp only [Nat.mul_assoc,Nat.mul_comm (span l) 24] at h
    omega
  have z := Nat.mul_le_mul_right (tally n (Initial x l)) b
  rw [Nat.mul_add, Nat.mul_left_comm _ 2, ←Nat.mul_assoc _ (l-10)]
  rw [Nat.mul_assoc 2] at z
  unfold fees
  omega

#print axioms fee
end DecimalCrowds
