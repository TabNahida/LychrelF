import ShiftRigidity

/-! Existence at both alternatives of the rigidity theorem.
In base 2^(q+1)-1 the five-digit witness succeeds once in one step
and once in q+1 steps, and can never give a third shift. -/
namespace Shift
open Ordinary PowerBases
set_option maxHeartbeats 4200000
variable {b p q r t : Nat}

def sample (b : Nat) := [1,0,b-1,b-2,b-1]
def phase (b t : Nat) := [t,0,b-t,b-t-1,b-1,t-1]
def start (b : Nat) := PowerBases.read b (sample b)
def cur (b t : Nat) := PowerBases.read b (phase b t)

local macro "digits_calc" : tactic =>
  `(tactic| (simp [start,cur,sample,phase,PowerBases.read]
             apply Int.ofNat_inj.mp
             simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
             repeat rw [Int.ofNat_sub (by omega)]
             try simp only [Int.natCast_add,Int.natCast_mul]
             grind -verbose))

theorem entering (hb : 1 < b) : 0 < start b ∧ width b (start b)=5 ∧
    orbit b (start b) 1=b*start b ∧ cur b 1=b*start b := by
  obtain ⟨a,d,_,v⟩ := PowerCuts.canonical hb (xs:=sample b)
    (by simp [allowed,sample]; omega) (by simp [sample])
  refine ⟨a,d,?_,?_⟩
  · change PowerBases.read b (sample b)+rev b (PowerBases.read b (sample b))=_
    rw [v]
    digits_calc
  · digits_calc

theorem turn (p : 0 < t) (small : t < b) :
    orbit b (cur b t) 1=cur b t+PowerBases.read b (phase b t).reverse := by
  have hb : 1 < b := by omega
  have a := PowerCuts.canonical hb (xs:=phase b t)
    (by simp [phase,allowed]; omega) (by simpa [phase])
  exact congrArg (cur b t + ·) a.2.2.2

theorem sweep (hb : 1 < b) (eq : b+1=2*(t*2^q)) (p : 0 < t) :
    orbit b (cur b t) (q+1)=b*cur b 1 := by
  induction q generalizing t with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at eq
    rw [turn p (by omega),show b=2*t-1 by omega]
    digits_calc
  | succ q ih =>
    have ne : b+1=2*(2*t*2^q) := by
      rw [eq,Nat.pow_succ]; ac_rfl
    have small : 2*t<b := by
      have a := Nat.mul_le_mul_left (2*t) (show 1≤2^q from Nat.two_pow_pos _)
      rw [Nat.mul_one] at a
      omega
    have step : orbit b (cur b t) 1=cur b (2*t) := by
      rw [turn p (by omega)]
      digits_calc
    rw [Nat.add_comm (q+1) 1,orbit_eq hb,Coded.iterate_sum,
      ← orbit_eq hb,← orbit_eq hb,step]
    exact ih ne (by omega)

theorem exception (hb : 1 < b) (eq : b+1=2^(q+1)) :
    0<start b ∧ width b (start b)=5 ∧ orbit b (start b) 1=b*start b ∧
    orbit b (b*start b) (q+1)=b*(b*start b) ∧
    ∀ t, orbit b (b*(b*start b)) t ≠ b*(b*(b*start b)) := by
  obtain ⟨pos,size,go,s⟩ := entering hb
  have u := sweep hb (t:=1) (q:=q) (by rw [eq,Nat.pow_succ,Nat.one_mul,Nat.mul_comm]) (by decide)
  rw [s] at u
  refine ⟨pos,size,go,u,?_⟩
  rintro (_|r) hit
  · have h : 0 < b := by omega
    have a := Nat.mul_lt_mul_of_pos_right hb (Nat.mul_pos h (Nat.mul_pos h pos))
    rw [Nat.one_mul] at a
    change b*(b*start b)=_ at hit
    omega
  · have k := (three hb pos (p:=0) go u hit).2.2.1
    simp at k
    omega

theorem possibilities (hb : 1 < b) (p q : Nat) :
    (∃ x, 0<x ∧ orbit b x (p+1)=b*x ∧ orbit b (b*x) (q+1)=b*(b*x)) ↔
    (p=q ∧ b=2^p) ∨ (p=0 ∧ b+1=2^(q+1)) := by
  constructor
  · rintro ⟨x,pos,a,c⟩
    rcases rigidity hb pos a c with ⟨h,k,_⟩|r
    · exact Or.inl ⟨h,k.symm⟩
    · exact Or.inr r
  · rintro (⟨rfl,e⟩|⟨rfl,e⟩)
    · cases p with
      | zero => simp at e; omega
      | succ p =>
        obtain ⟨x,pos,_,rep,_⟩ := sharp hb e.symm (k:=2) (by decide)
        obtain ⟨a,c⟩ := (repeatsSucc hb _).mp rep
        rw [a] at c
        exact ⟨x,pos,a,((repeatsSucc hb _).mp c).1⟩
    · obtain ⟨pos,_,a,c,_⟩ := exception hb e
      exact ⟨_,pos,a,c⟩

theorem counterexample :
    let x := start 3
    x=104 ∧ orbit 3 x 1=3*x ∧ orbit 3 x 3=9*x ∧
      orbit 3 x 16=rev 3 (orbit 3 x 16) := by decide +kernel

#print axioms possibilities
#print axioms exception
end Shift
