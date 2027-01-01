import DecimalMaximum
import MiddleDigits

/-! Reduce the existence of a predecessor of any completion to
two tests on the prescribed central word. -/
namespace DecimalObstruction
open Coded ImagePairs DecimalAncestor
set_option maxHeartbeats 2300000
variable {u v w l r : W} {x y z b n : Nat} {s t : Cut} {a c : D}

def Supports (v : W) := ∃ s, Arrives s v

def Completion (v : W) (y : Nat) :=
  0<y ∧ ∃ l r : W, l.length=r.length ∧ rep y=l++v++r

def HasParent (v : W) :=
  ∃ x, 0<x ∧ Completion v (x+Ordinary.rev 10 x)

theorem snoc (u : W) (p : 0<u.length) : ∃ v : W, ∃ a : D, u=v++[a] := by
  cases e : u.reverse with
  | nil => have := congrArg List.length e; simp only [List.length_reverse,List.length_nil] at this; omega
  | cons a v =>
    refine ⟨v.reverse,a,?_⟩
    have h := congrArg List.reverse e
    simpa using h

theorem inward (eq : l.length=r.length) (h : Arrives s (l++v++r)) : Supports v := by
  induction l generalizing r s with
  | nil =>
    have := List.length_eq_zero_iff.mp eq.symm
    exact ⟨s,by simpa [this] using h⟩
  | cons a l ih =>
    obtain ⟨u,c,rfl⟩ := snoc r (by simp at eq; omega)
    have w : Arrives s (wrap a (l++v++u) c) := by simpa [wrap] using h
    obtain ⟨t,_,_,z⟩ := peelStep w
    exact ih (r:=u) (by simp at eq; omega) z

theorem shifted (eq : l.length=r.length) (e : a::w=l++v++r) (h : Arrives s w) :
    Supports v.tail := by
  cases l with
  | nil =>
    have z := List.length_eq_zero_iff.mp eq.symm
    simp [z] at e
    subst v
    exact ⟨s,h⟩
  | cons b l =>
    cases v with
    | nil =>
      exact ⟨.a,[],rfl,rfl⟩
    | cons c v =>
      simp only [List.cons_append,List.cons.injEq] at e
      have m : w=(l++[c])++v++r := by rw [e.2]; simp
      rw [m] at h
      exact inward (by simpa using eq) h

theorem val_cons (a : D) (w : W) :
    value (a::w)=a.val*10^w.length+value w := by
  change value ([a]++w)=_
  rw [value_append,one]

theorem widths (x : Nat) :
    (rep x).length≤(rep (x+Ordinary.rev 10 x)).length ∧
    (rep (x+Ordinary.rev 10 x)).length≤(rep x).length+1 := by
  have e := Middle.length_step (by decide : 1<10) x
  simpa only [rep,List.length_reverse,Middle.width,Middle.next] using e

theorem paths (x : Nat) (pos : 0<x+Ordinary.rev 10 x) :
    Arrives .a (rep (x+Ordinary.rev 10 x)) ∨
    ∃ w, rep (x+Ordinary.rev 10 x)=1::w ∧ Arrives .c w := by
  let y := x+Ordinary.rev 10 x
  have m : mirrorSum (rep x)=y := repSum x
  have z := widths x
  by_cases same : (rep x).length=(rep y).length
  · left
    exact ⟨rep x,same,by simp [Cut.hi,Cut.lo,repSum,valRep]⟩
  have g : (rep y).length=(rep x).length+1 := by unfold y at *; omega
  cases hv : rep y with
  | nil => rw [hv] at g; simp at g
  | cons a w =>
    right
    have len : (rep x).length=w.length := by rw [hv] at g; simp at g; omega
    have head : a.val=1 := by
      have l₀ := (EndpointGrowth.standard_form (by decide : 1<10) y).2 pos
      change 0<lead (rep y) at l₀
      rw [hv] at l₀
      change 0<a.val at l₀
      have k := EndpointGrowth.word_bound (by decide : 1<10) (rep x)
      have j := EndpointGrowth.word_bound (by decide : 1<10) (rep x).reverse
      rw [List.length_reverse,len] at j
      rw [len] at k
      have val := valRep y
      rw [hv,val_cons] at val
      by_cases large : 2≤a.val
      · have := Nat.mul_le_mul_right (10^w.length) large
        unfold mirrorSum at m
        omega
      omega
    have d : a=1 := Fin.ext head
    refine ⟨w,by rw [d],rep x,len,?_⟩
    have val := valRep y
    rw [hv,val_cons,head] at val
    simpa [Cut.lo,Cut.hi,m] using (show y=1*10^w.length+value w from val.symm)

theorem necessary (p : HasParent v) : Supports v ∨ Supports v.tail := by
  obtain ⟨x,_,pos,l,r,eq,e⟩ := p
  rcases paths x pos with h|⟨w,g,h⟩
  · rw [e] at h
    exact .inl (inward eq h)
  · exact .inr (shifted eq (g.symm.trans e) h)

#print axioms necessary
end DecimalObstruction
