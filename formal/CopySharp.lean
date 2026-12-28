import CopyRepeat
import CopyBudget

/-!
Six zeros per ten additions are necessary in the leading term. The
constant ten in five times the zero budget is independently necessary
at the fifth step.
-/
namespace Guard.Budget
open Middle (width low high pair upper lower next)
open Ordinary (orbit)
open Pattern

theorem arbitrarilyLong {m : Nat} (pos : 0 < m) :
    ∃ n v, 0 < n ∧ width ten n + 2 = 192*m ∧ width ten v = 60*m ∧
      Copies ten n v (6*m-1) ∧
      ¬ Same ten (orbit 10 n (10*m)) (orbit 10 v (10*m)) (width ten (orbit 10 v (10*m))) := by
  let t := 10*m-1
  let d := 3+3*t
  have extent : d = 30*m := by unfold d t; omega
  obtain ⟨v,positive,w,outer⟩ := reference (d:=d) (by omega)
  obtain ⟨n,p,size,c,body⟩ := surround (6*m-1) d positive
  have hit : need t = 6*m-1 := by unfold need t; omega
  have last : t%10 = 9 := by unfold t; omega
  have init : Ready n v (6*m-1) 0 (3+3*t) := ⟨c,outer,body⟩
  have z := Ready.travel init (t:=t) (by omega)
  rw [hit,Nat.sub_self] at z
  refine ⟨n,v,p,by omega,by omega,c,?_⟩
  rw [show 10*m = t+1 by omega]
  exact z.collision last

theorem short : Copies ten 900009900009 9 4 := by
  refine ⟨by decide, by decide +kernel, ?_, ?_⟩
  · have w : width ten 9 = 1 := by decide +kernel
    intro j lt
    have : j = 0 := by omega
    subst j
    decide +kernel
  · intro j lower lt
    have w : width ten 9 = 1 := by decide +kernel
    have p : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases p with z|z|z|z <;> subst j <;> decide +kernel

theorem failsAtFive :
    ¬ Same ten (orbit 10 900009900009 5) (orbit 10 9 5) (width ten (orbit 10 9 5)) := by
  intro yes
  have fail : low ten (orbit 10 900009900009 5) 4 ≠ low ten (orbit 10 9 5) 4 :=
    by decide +kernel
  exact fail (yes 4 (by decide +kernel)).1

def Guarantee (f : Nat → Nat) : Prop :=
  ∀ n x k t, Copies ten n x k → f t ≤ k →
    Same ten (orbit 10 n t) (orbit 10 x t) (width ten (orbit 10 x t))

theorem exactRate :
    Guarantee (fun t => (3*t+10)/5) ∧
    (∀ a b c : Nat, 0 < b → Guarantee (fun t => (a*t+c)/b) → 3*b ≤ 5*a) ∧
    ∀ c : Nat, Guarantee (fun t => (3*t+c)/5) → 10 ≤ c := by
  refine ⟨fun _ _ _ _ s h => copies s h, ?_, ?_⟩
  · intro a b c bpos all
    obtain ⟨n,v,_,_,_,cp,no⟩ := arbitrarilyLong (m:=c+1) (by omega)
    apply Classical.byContradiction
    intro bad
    apply no
    apply all n v _ _ cp
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul bpos).mpr
    have mul := Nat.mul_le_mul_right (c+1) (show 10*a+2 ≤ 6*b by omega)
    rw [Nat.add_mul,Nat.mul_assoc 10,Nat.mul_assoc 6] at mul
    rw [show (6*(c+1)-1).succ = 6*(c+1) by omega,Nat.mul_comm (6*(c+1)) b,
      Nat.mul_left_comm b 6,Nat.mul_left_comm a 10]
    omega
  · intro c all
    apply Classical.byContradiction
    intro bad
    exact failsAtFive (all _ _ _ _ short (by change (3*5+c)/5 ≤ 4; omega))

#print axioms arbitrarilyLong
#print axioms exactRate
end Guard.Budget
