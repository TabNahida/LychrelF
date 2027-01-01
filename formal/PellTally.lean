import PellMiddle

/-! Tally all fixed-width words, including leading zeros. -/
namespace PellMiddle
open Classical
def allPairs := (List.finRange 10).flatMap fun i => (List.finRange 10).map fun j => (i,j)

noncomputable def tally : Nat → (W → Prop) → Nat
  | 0, P => if P [] then 1 else 0
  | 1, P => ((List.finRange 10).map fun i => if P [i] then 1 else 0).sum
  | n+2, P => (allPairs.map fun u => tally n (fun w => P (pad u.1 u.2 w))).sum

@[simp] theorem zeroSum {α : Type} (xs : List α) :
    (xs.map fun _ => (0 : Nat)).sum = 0 := by
  induction xs <;> simp_all

theorem empty (n : Nat) : tally n (fun _ => False) = 0 := by
  match n with
  | 0 => simp [tally]
  | 1 => simp [tally]
  | n+2 => simp [tally,empty n]

def weight (q : Nat) (u : D × D) := if u.1.val+u.2.val=q then 1 else 0
def splits (q : Nat) := (allPairs.map (weight q)).sum

theorem linear {α : Type} (xs : List α) (f g : α → Nat) (s t : Nat) :
    (xs.map (fun u => f u*s + g u*t)).sum = (xs.map f).sum*s + (xs.map g).sum*t := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.add_mul]
    omega

theorem one (n q : Nat) (P R : W → Prop)
    (h : ∀ w i j, P (pad i j w) ↔ i.val+j.val=q ∧ R w) :
    tally (n+2) P = splits q*tally n R := by
  rw [tally]
  have e (u : D × D) :
      tally n (fun w => P (pad u.1 u.2 w)) = weight q u*tally n R + weight q u*0 := by
    by_cases a : u.1.val+u.2.val=q
    · simp only [h,a,true_and,weight,ite_true,Nat.one_mul,Nat.mul_zero,Nat.add_zero]
    · simp [h,a,weight,empty]
  simp only [e]
  rw [linear,splits,Nat.mul_zero,Nat.add_zero]

theorem two (n q r : Nat) (P R S : W → Prop) (d : q ≠ r)
    (h : ∀ w i j, P (pad i j w) ↔ (i.val+j.val=q ∧ R w) ∨ (i.val+j.val=r ∧ S w)) :
    tally (n+2) P = splits q*tally n R + splits r*tally n S := by
  rw [tally]
  have e (u : D × D) :
      tally n (fun w => P (pad u.1 u.2 w)) = weight q u*tally n R + weight r u*tally n S := by
    by_cases a : u.1.val+u.2.val=q
    · simp [h,weight,a,d]
    · by_cases b : u.1.val+u.2.val=r
      · simp [h,weight,b,Ne.symm d]
      · simp [h,weight,a,b,empty]
  simp only [e,linear,splits]

theorem transfer (n : Nat) :
    tally (n+2) (Pass 0 0) = 5*tally n (Pass 0 1) ∧
    tally (n+2) (Pass 1 1) = 5*tally n (Pass 1 0) ∧
    tally (n+2) (Pass 0 1) = 10*tally n (Pass 0 1)+5*tally n (Pass 1 1) ∧
    tally (n+2) (Pass 1 0) = 10*tally n (Pass 1 0)+5*tally n (Pass 0 0) := by
  have w4 : splits 4 = 5 := by decide +kernel
  have w9 : splits 9 = 10 := by decide +kernel
  have w14 : splits 14 = 5 := by decide +kernel
  rw [one n 4 _ _ same0, one n 14 _ _ same1, two n 9 14 _ _ _ (by decide) cross0,
      two n 9 4 _ _ _ (by decide) cross1, w4,w9,w14]
  exact ⟨rfl,rfl,rfl,rfl⟩

def pell : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => 2*pell (n+1)+pell n

def diagonal : Nat → Nat
  | 0 => 1
  | n+1 => 5^(n+1)*pell n

def off (n : Nat) := 5^n*pell n

theorem even_count (k : Nat) :
    tally (2*k) (Pass 0 0) = diagonal k ∧ tally (2*k) (Pass 1 1) = diagonal k ∧
    tally (2*k) (Pass 0 1) = off k ∧ tally (2*k) (Pass 1 0) = off k := by
  induction k with
  | zero => simp [tally,nil,diagonal,off,pell]
  | succ k ih =>
    obtain ⟨a,b,c,d⟩ := ih
    obtain ⟨e,f,g,h⟩ := transfer (2*k)
    rw [Nat.mul_succ,e,f,g,h,a,b,c,d]
    have r : 5*off k = diagonal (k+1) := by rw [off,diagonal,Nat.pow_succ]; grind
    have s : 10*off k+5*diagonal k = off (k+1) := by
      cases k with
      | zero => decide
      | succ i => simp only [off,diagonal,pell,Nat.pow_succ]; grind
    exact ⟨r,r,s,s⟩

theorem odd_count (k : Nat) :
    tally (2*k+1) (Pass 0 0) = 0 ∧ tally (2*k+1) (Pass 1 1) = 0 ∧
    tally (2*k+1) (Pass 0 1) = 0 ∧ tally (2*k+1) (Pass 1 0) = 0 := by
  induction k with
  | zero => simp [tally,single]
  | succ k ih =>
    obtain ⟨a,b,c,d⟩ := ih
    obtain ⟨e,f,g,h⟩ := transfer (2*k+1)
    rw [show 2*(k+1)+1=2*k+1+2 by omega,e,f,g,h,a,b,c,d]
    decide

end PellMiddle
