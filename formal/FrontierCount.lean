import FrontierLogic

/-! Count the verdicts in an interval. The final expressions depend
    only on membership of the four representatives. -/
namespace Frontier
open Half
set_option maxHeartbeats 3300000
variable {a k n lo i q : Nat} {l r : List Page}

def entry : List Page → Nat → Nat
  | [], _ => 0
  | b::bs, j => if j<b.size then b.data/65536^j else entry bs (j-b.size)

theorem lookupPage (d : scan k lo q=true) (p : i<k) :
    check (lo+i) (q/65536^i)=true := by
  induction k generalizing q i lo with
  | zero => omega
  | succ k ih =>
    rw [scan,Bool.and_eq_true_iff] at d
    cases i with
    | zero => simpa using d.1
    | succ i =>
      have t := ih d.2 (by omega : i<k)
      rw [Nat.div_div_eq_div_mul,← Nat.pow_succ',show lo+1+i=lo+i.succ by omega] at t
      exact t

theorem atIndex (d : good lo l) (p : i<len l) :
    check (lo+i) (entry l i)=true := by
  induction l generalizing lo i with
  | nil => simp [len] at p
  | cons b l ih =>
    rw [good] at d
    rw [entry]
    split
    · exact lookupPage d.1 (by assumption)
    · rw [len] at p
      have t := ih d.2 (by omega : i-b.size<len l)
      rw [show lo+b.size+(i-b.size)=lo+i by omega] at t
      exact t

theorem lenAdd (l r : List Page) : len (l++r)=len l+len r := by
  induction l with
  | nil => simp [len]
  | cons b l ih => simp only [List.cons_append,len,ih,Nat.add_assoc]

theorem concat (a : good lo l) (b : good (lo+len l) r) : good lo (l++r) := by
  induction l generalizing lo with
  | nil => exact b
  | cons y l ih =>
    rw [good] at a
    rw [len,← Nat.add_assoc] at b
    exact And.intro a.1 (ih a.2 b)

def Property (s : Bool) (x : Nat) := if s then Strict x else Positive x

open Classical in
noncomputable def vote (P : Prop) : Nat := if P then 1 else 0

noncomputable def count (s : Bool) (lo : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => vote (Property s lo)+count s (lo+1) k

theorem countAdd (s : Bool) (lo k j : Nat) :
    count s lo (k+j)=count s lo k+count s (lo+k) j := by
  induction k generalizing lo with
  | zero => simp [count]
  | succ k ih =>
    rw [Nat.succ_add,count,count,ih,show lo+1+k=lo+(k+1) by omega,Nat.add_assoc (vote _)]

def group (s : Bool) (q : Nat) :=
  if s && q/8%2==0 then 0 else min (q%8) 5

noncomputable def term (a b c d e : Nat) :=
  a+b*vote (Strict 4262)+c*vote (Strict 17498)+d*vote (Strict 33378)+e*vote (Strict 33898)

def unit (v j : Nat) : Nat := if v=j then 1 else 0

theorem localVote (s : Bool) (p : 0<a) (h : check a q=true) :
    let v := group s q
    vote (Property s a)=term (unit v 1) (unit v 2) (unit v 3) (unit v 4) (unit v 5) := by
  have e : Property s a ↔ Answer (group s q) := by
    obtain ⟨x,y⟩ := tells p h
    have clamp : Answer (min (q%8) 5) ↔ Answer (q%8) := by
      by_cases z : q%8≤5
      · rw [Nat.min_eq_left z]
      rw [Nat.min_eq_right (by omega)]
      have l : q%8≠0 := by omega
      have k : q%8≠1 := by omega
      have i : q%8≠2 := by omega
      have m : q%8≠3 := by omega
      have n : q%8≠4 := by omega
      simp [Answer,pivot,l,k,i,m,n]
    cases s with
    | false => exact x.trans clamp.symm
    | true =>
      by_cases u : q/8%2=0
      · simp [Property,y,u,group,Answer]
      · have t : q/8%2=1 := by omega
        simpa [Property,group,t,y] using clamp.symm
  rw [propext e]
  have cap : group s q≤5 := by unfold group;split <;> omega
  generalize group s q=v at *
  have u : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 := by omega
  rcases u with h|h|h|h|h|h <;> subst v <;>
    simp [Answer,unit,term,pivot,vote] <;> (split <;> grind)

def freq (s : Bool) (j : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, q => unit (group s q) j+freq s j k (q/65536)

def total (s : Bool) (j : Nat) : List Page → Nat
  | [] => 0
  | b::t => freq s j b.size b.data+total s j t

theorem tallyPage (s : Bool) (p : 0<lo) (h : scan k lo q=true) :
    count s lo k=term (freq s 1 k q) (freq s 2 k q) (freq s 3 k q) (freq s 4 k q) (freq s 5 k q) := by
  induction k generalizing lo q with
  | zero => simp [freq,count,term]
  | succ k ih =>
    rw [scan,Bool.and_eq_true_iff] at h
    rw [count,localVote s p h.1,ih (by omega) h.2]
    simp only [term,freq,Nat.add_mul]
    omega

theorem tally (s : Bool) (p : 0<lo) (h : good lo l) :
    count s lo (len l)=term (total s 1 l) (total s 2 l) (total s 3 l) (total s 4 l) (total s 5 l) := by
  induction l generalizing lo with
  | nil => simp [total,count,len,term]
  | cons b l ih =>
    rw [good] at h
    rw [len,countAdd,tallyPage s p h.1,ih (by omega) h.2]
    simp only [term,total,Nat.add_mul]
    omega

#print axioms tally
end Frontier
