import SyntheticFinite

namespace DecimalSynthetic
open Lean.Grind
open DecimalSignal (A B C H D N K Bez block)
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 2400000
variable {S : Type} [Ring S] {z u x y : S} {a b c d : Int}

namespace Term
open Semiring

theorem times_num (p : (a:S)*x=(b:S)) (q : (c:S)*y=(d:S)) :
    ((↑(a*c:Int)):S)*(x*y)=(↑(b*d:Int):S) := by
  rw [Ring.intCast_mul,Ring.intCast_mul,←p,←q,mul_assoc,mul_assoc,
    ←mul_assoc (c:S) x,Ring.intCast_mul_comm c x,mul_assoc]

theorem plus_num (p : (a:S)*x=(b:S)) (q : (c:S)*y=(d:S)) :
    ((↑(a*c:Int)):S)*(x+y)=(↑(c*b+a*d:Int):S) := by
  rw [Ring.intCast_add,Ring.intCast_mul c b,Ring.intCast_mul a d,
    left_distrib,Int.mul_comm,Ring.intCast_mul,mul_assoc,p,
    Ring.intCast_mul_comm c (a:S),mul_assoc _ (c:S) y,q]

def Fraction (v : Term) (a b : Int) :=
  ∀ {S : Type} [Ring S] (z u : S), z*u=1 → (B:S)*z=(A:S) →
    (a:S)*eval z u v=(b:S)

/-- The same numerator and positive denominator work in every endomorphism
ring with these two relations. Arbitrary endomorphisms need not commute. -/
theorem fraction (v : Term) : ∃ a b, 0<a ∧ Fraction v a b := by
  induction v with
  | num b =>
    exact ⟨1,b,by decide,fun {_} _ _ _ _ _ => by rw [eval,Ring.intCast_one,one_mul]⟩
  | forward => exact ⟨B,A,by decide,fun {_} _ _ _ _ h => h⟩
  | back =>
    refine ⟨A,B,by decide,?_⟩
    intro S _ z u g h
    rw [eval,←h,mul_assoc,g,mul_one]
  | add v w ih ik =>
    obtain ⟨a,b,r,p⟩ := ih
    obtain ⟨c,d,s,q⟩ := ik
    exact ⟨a*c,c*b+a*d,Int.mul_pos r s,
      fun {_} _ z u g h => plus_num (p z u g h) (q z u g h)⟩
  | mul v w ih ik =>
    obtain ⟨a,b,r,p⟩ := ih
    obtain ⟨c,d,s,q⟩ := ik
    exact ⟨a*c,b*d,Int.mul_pos r s,
      fun {_} _ z u g h => times_num (p z u g h) (q z u g h)⟩

def UnitAt (x : S) := ∃ y : S, x*y=1 ∧ y*x=1
def Divisible (S : Type) [Ring S] := ∀ a : Int, a≠0 → UnitAt (a:S)

theorem unit_factor (p : (a:S)*x=(b:S)) (k : UnitAt (b:S)) : UnitAt x := by
  obtain ⟨t,r,s⟩ := k
  refine ⟨(a:S)*t,?_,?_⟩
  · rw [←mul_assoc,←Ring.intCast_mul_comm,p,r]
  rw [Ring.intCast_mul_comm,mul_assoc,p,s]

theorem rat_clear {v : Term} (e : Fraction v a b) : (a:Rat)*val v=(b:Rat) :=
  e root dual inverse_root (by decide +kernel)

/-- The unique divisibility needed after realization is a hypothesis. -/
theorem iso (div : Divisible S) (inv : z*u=1) (rel : (B:S)*z=(A:S)) {v : Term}
    (h : ¬Divides v) : UnitAt (eval z u v) := by
  obtain ⟨a,b,r,e⟩ := fraction v
  have t := rat_clear e
  have pos := Int.ne_of_gt r
  have k : b≠0 := by
    intro w
    rw [w,Rat.intCast_zero,Rat.mul_eq_zero] at t
    rcases t with h₁|h₂
    · rw [←Rat.intCast_zero] at h₁
      exact pos (Rat.intCast_inj.mp h₁)
    exact h ((exact _).mpr h₂)
  exact unit_factor (e z u inv rel) (div b k)

theorem realized_zero (div : Divisible S) (inv : z*u=1) (rel : (B:S)*z=(A:S))
    {v : Term} (h : Divides v) : eval z u v=0 := by
  obtain ⟨a,b,r,e⟩ := fraction v
  have t := rat_clear e
  rw [(exact v).mp h,Rat.mul_zero,←Rat.intCast_zero] at t
  have k := e z u inv rel
  rw [←Rat.intCast_inj.mp t,Ring.intCast_zero] at k
  obtain ⟨c,_,l⟩ := div a (Int.ne_of_gt r)
  rw [←one_mul (eval z u v),←l,mul_assoc,k,mul_zero]

theorem jump_iso (div : Divisible S) (inv : z*u=1) (rel : (B:S)*z=(A:S)) :
    UnitAt (u-1) := by
  have h : ¬Divides jump := by rw [exact,val,eval_jump]; exact distinct
  have t := iso div inv rel h
  simp only [jump,minus,eval,Ring.intCast_neg,Ring.intCast_one,Ring.neg_mul,
    one_mul,Ring.sub_eq_add_neg] at t ⊢
  exact t

end Term

end DecimalSynthetic
