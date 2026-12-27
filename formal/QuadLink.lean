import QuadTrap
import SlowRate

/-! From ordinary quaternary numbers to tapes. -/
namespace Quaternary
open Coded
set_option maxHeartbeats 4000000
variable {x y z u v : Tape} {i n : Nat}

open Middle Shift Slow RunShell
def slice (x : Tape) : Slice := ⟨x.length,value x,value x.reverse⟩
def num (d : Nat) (x : Tape) := ((ends 4 d).wrap 4 (slice x)).val

theorem view (d : Nat) (h : d<4) (x : Tape) : View 4 d (num d x) (slice x) :=
  ⟨h,⟨x,rfl,rfl,rfl⟩,rfl⟩

theorem widthNum (d : Nat) (h : d<4) (x : Tape) :
    width base (num d x)=x.length+4 := ((view d h x).basic base).1

theorem fromAt (a : At base n i) (w : 4≤width base n) : ∃ x, n=num i x := by
  obtain ⟨u,h,e,g⟩ := present a w
  obtain ⟨x,l,v,b⟩ := e
  have eq : slice x=u := by cases u;simp_all [slice]
  rw [← eq] at g
  exact ⟨x,g.symm⟩

theorem numUnique (h : num 0 x=num 0 y) : x=y := by
  have l : x.length=y.length := by
    have w := congrArg (width base) h
    rw [widthNum _ (by decide),widthNum _ (by decide)] at w;omega
  apply unique l
  change (4*4^x.length+value x)*16+0=(4*4^y.length+value y)*16+0 at h
  rw [l] at h
  omega


theorem first (x : Tape) :
    next 4 (num 0 x)=(4*4^x.length+mirrorSum x)*16+1 := by
  rw [next,((view 0 (by decide) x).basic base).2]
  change (4*4^x.length+value x)*16+0 + ((0*4^x.length+value x.reverse)*16+1) = _
  rw [Nat.zero_mul,mirrorSum];omega

theorem second (x : Tape) :
    next 4 (num 1 x)=(9*4^x.length+mirrorSum x)*16+6 := by
  rw [next,((view 1 (by decide) x).basic base).2]
  change (5*4^x.length+value x)*16+1 + ((4*4^x.length+value x.reverse)*16+5) = _
  rw [mirrorSum];omega

theorem third (x : Tape) :
    next 4 (num 2 x)=(19*4^x.length+mirrorSum x+1)*16 := by
  rw [next,((view 2 (by decide) x).basic base).2]
  change (10*4^x.length+value x)*16+6 + ((9*4^x.length+value x.reverse)*16+10) = _
  rw [mirrorSum];omega

theorem toStep (e : next 4 (num 0 x)=num 1 u) (f : next 4 (num 1 u)=num 2 v)
    (g : next 4 (num 2 v)=num 0 y) (a : u.length=x.length)
    (b : v.length=u.length) (c : y.length=v.length+1) : Step G x y := by
  rw [first] at e
  rw [second] at f
  rw [third] at g
  change _=(5*4^u.length+value u)*16+1 at e
  change _=(10*4^v.length+value v)*16+6 at f
  change _=(4*4^y.length+value y)*16+0 at g
  have l := small y
  rw [a] at e
  rw [b] at f
  rw [c,Nat.pow_succ] at g l
  obtain ⟨w,t,r⟩ := EndpointGrowth.fixed_width base v.length (mirrorSum v+1) (by omega)
  refine ⟨u,v,w,⟨a,?_⟩,⟨b,?_⟩,⟨t,?_⟩,unique (by rw [List.length_cons,t,c]) ?_⟩
  · change mirrorSum x+0=1*4^x.length+value u;omega
  · change mirrorSum u+0=1*4^u.length+value v;omega
  · change mirrorSum v+1=0*4^v.length+value w;rw [Nat.zero_mul,Nat.zero_add,r]
  · rw [headVal,t,r,show G.z.val=3 by rfl];omega

theorem oneRound (size : 4≤width base n)
    (z : Round base n 2) (e : n=num 0 x) (f : atTime 4 n 3=num 0 y) : Step G x y := by
  have p : 1<width base n := by omega
  have h₁ : width base (next 4 n)=width base n := z.held.prefix (by decide : 1≤2)
  have h₂ : width base (next 4 (next 4 n))=width base n := z.held
  have h₃ := z.widths p
  obtain ⟨u,s⟩ := fromAt (i:=1) (n:=next 4 n)
    (z.atStep (by decide) p (by decide : 1≤2)) (by rw [h₁];exact size)
  obtain ⟨v,d⟩ := fromAt (i:=2) (n:=next 4 (next 4 n))
    (z.atStep (by decide) p (by decide : 2≤2)) (by rw [h₂];exact size)
  change next 4 (next 4 (next 4 n))=num 0 y at f
  rw [show atTime 4 n (2+1)=num 0 y from f,e] at h₃
  rw [d,e] at h₂
  rw [s,e] at h₁
  rw [widthNum _ (by decide),widthNum _ (by decide)] at h₁ h₂ h₃
  rw [d] at f
  rw [s] at d
  rw [e] at s
  exact toStep s d f (by omega) (by omega) (by omega)

theorem track (h : Regime base 2 n) :
    ∃ w : Nat → Tape, (∀ i, sample 4 2 n i=num 0 (w i)) ∧
      Runs w := by
  have size (i : Nat) : 4≤width base (sample 4 2 n i) := by
    rw [h.size (by decide)]
    exact Nat.le_trans h.1 (Nat.le_add_right _ _)
  have a (i : Nat) := fromAt (h.outer (by decide) i) (size i)
  let w (i : Nat) := Classical.choose (a i)
  have e (i : Nat) : sample 4 2 n i=num 0 (w i) := Classical.choose_spec (a i)
  exact ⟨w,e,fun i => oneRound (size i) (h.round (by decide) i) (e i) ((later 4 2 n i).symm.trans (e (i+1)))⟩


theorem spread (a : Regime base 2 n) {k j : Nat} (l : 9*k≤j) :
    ∃ x, atTime 4 n (j*3) = num 0 (pads x k) := by
  obtain ⟨w,e,h⟩ := track a
  obtain ⟨x,f⟩ := layers h k (j-9*k)
  rw [Nat.add_sub_of_le l] at f
  exact ⟨x,(e j).trans (congrArg (num 0) f)⟩

theorem tail (p : 0<n) (a : BoundedRate base 2 n) :
    ∃ t, ∀ j, ∃ x, atTime 4 n (t+j*3) = num 0 (pads x (j/9)) := by
  obtain ⟨t,g⟩ := a.tail (by decide) p
  refine ⟨t,fun j => ?_⟩
  rw [sum]
  exact spread g (by omega)

#print axioms spread
#print axioms tail
end Quaternary
