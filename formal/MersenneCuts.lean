import ShiftPrefix

/-! Column equations for a shift after q additions in base 2^q-1.
Here m=2^(q-1). The q-1 earlier carries are coded by integers below m. -/
namespace MersenneClock
open Shift PowerRoots
set_option maxHeartbeats 3200000
variable {b m x y a f : Nat} {s t : Cut}

structure Params (b m : Nat) : Prop where
  radix : 2<b
  sum : b+1=2*m
  odd : (m-1)%2=1

def bar (b m : Nat) (s : Cut) : Cut :=
  ⟨b-1-s.h,b-1-s.l,m-1-s.a,m-1-s.f,1-s.u,1-s.v⟩

def Link (b m : Nat) (s t : Cut) : Prop :=
  s.h<b ∧ t.l<b ∧ ∃ y, Pre b m (s.h+t.l) y s.a s.f t.a t.f ∧
    Col b y s.u s.v t.u t.v t.h s.l

theorem Link.limits (e : Link b m s t) :
    s.h<b ∧ s.l<b ∧ s.a<m ∧ s.f<m ∧ s.u≤1 ∧ s.v≤1 ∧
    t.h<b ∧ t.l<b ∧ t.a<m ∧ t.f<m ∧ t.u≤1 ∧ t.v≤1 := by
  obtain ⟨_,_,y,p,q⟩ := e
  have := p.bounds
  unfold Col at q
  omega

theorem Link.flip (e : Link b m s t) : Link b m (bar b m s) (bar b m t) := by
  obtain ⟨h,l,y,p,q⟩ := e
  refine ⟨by simp [bar]; omega,by simp [bar]; omega,_,?_,invertCol q⟩
  simp only [bar,show b-1-s.h+(b-1-t.l)=2*b-2-(s.h+t.l) by omega]
  exact p.invert

theorem Link.unflip (e : Link b m s t) : bar b m (bar b m t)=t := by
  have := e.limits
  unfold bar
  cases t
  simp_all only [Cut.mk.injEq]
  omega

def B0 (m : Nat) : Cut := ⟨0,0,m-1,0,0,1⟩
def C0 (b m : Nat) : Cut := ⟨b-1,b-1,m-1,0,0,1⟩
def dead (m : Nat) : Cut := ⟨1,0,m-1,0,1,1⟩
def trap (b m : Nat) : Cut := ⟨0,b-2,m-1,0,1,1⟩

namespace Params
variable (p : Params b m)
include p

theorem flat (e : Link b m s t) (i : s=A ∨ s=F ∨ s=E ∨ s=G) :
    (s.h=1 ∧ (t=B0 m ∨ t=dead m)) ∨ (s.h=0 ∧ (t=G ∨ t=A)) := by
  have ⟨r,w,_⟩ := p
  obtain ⟨_,_,y,h,z⟩ := e
  have a : s.a=0 ∧ s.f=0 ∧ s.l=s.v ∧ s.h=s.u := by
    rcases i with rfl|rfl|rfl|rfl <;> decide
  have b' := (h.stuck a.1).1 a.2.1
  have u := h.total
  simp only [a.1,a.2.1,b',Nat.add_zero,Nat.mul_zero] at u
  have n := h.bounds
  unfold Col at z
  have t' : (s.h=1 ∧ y=b ∧ t.v=1) ∨ (s.h=0 ∧ y=0 ∧ t.v=0) := by omega
  have k : m*(s.h+t.l)=0 ∨ t.l=0 := by
    by_cases l : s.h=0
    · have g : y=0 := by omega
      left;omega
    right
    by_cases d : 2≤s.h+t.l
    · have := Nat.mul_le_mul_left m d
      omega
    omega
  have l : t.l=0 := by
    rcases k with g|g
    · have h' := Nat.mul_eq_zero.mp g
      omega
    exact g
  rw [l,Nat.add_zero] at u
  cases t
  simp only [B0,dead,G,A,Cut.mk.injEq] at *
  rcases t' with ⟨d,f,g⟩|⟨d,f,g⟩
  · rw [d,Nat.mul_one] at u
    left;omega
  · rw [d,Nat.mul_zero] at u
    right;omega

theorem ends (h : Pre b m x (b-1) (m-1) 0 a f) (lim : x≤b) :
    x=b-1 ∧ a=m-1 ∧ f=0 := by
  obtain ⟨r,w,_⟩ := p
  have h' := h.total
  have l := h.bounds
  have g : b*(m-1)+b=m*b := by
    rw [←Nat.mul_succ,show (m-1).succ=m by omega,Nat.mul_comm]
  rw [Nat.mul_add] at h'
  have k := Nat.mul_le_mul_left m lim
  have t : f=0 := by
    by_cases q : 1≤f
    · have := Nat.mul_le_mul_left b q
      omega
    omega
  rw [t,Nat.mul_zero] at h'
  have a1 : x≤b-1 := by
    by_cases q : x=b
    · rw [q] at h'
      omega
    omega
  have a2 : b-1≤x := by
    by_cases q : x≤b-2
    · have q' := Nat.mul_le_mul_left m q
      have j : m*(b-2)+m*2=m*b := by rw [←Nat.mul_add,show b-2+2=b by omega]
      omega
    omega
  have e : x=b-1 := by omega
  rw [e] at h'
  have j : m*(b-1)+m=m*b := by rw [←Nat.mul_succ,show (b-1).succ=b by omega]
  omega

theorem fromB (e : Link b m s t) (i : s=B0 m ∨ s=dead m) :
    (s.h=0 ∧ t=C0 b m) ∨ (s.h=1 ∧ t=trap b m) := by
  have ⟨r,w,_⟩ := p
  obtain ⟨_,_,y,h,z⟩ := e
  have a : s.a=m-1 ∧ s.f=0 ∧ s.l=0 ∧ s.v=1 ∧ s.h=s.u := by
    rcases i with rfl|rfl <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  unfold Col at z
  have g : y=b-1 := by omega
  rw [a.1,a.2.1,g] at h
  have q := p.ends h (by omega)
  cases t
  simp only [C0,trap,Cut.mk.injEq] at *
  omega

theorem noTrap (e : Link b m (trap b m) t) : False := by
  obtain ⟨r,w,_⟩ := p
  obtain ⟨_,_,y,h,z⟩ := e
  have l := h.bounds
  have u := h.total
  unfold Col at z
  simp only [trap,Nat.zero_add,Nat.mul_add] at *
  have k := Nat.mul_le_mul_left m (show t.l≤b-1 by omega)
  have i : m*(b-1)+m=m*b := by rw [←Nat.mul_succ,show (b-1).succ=b by omega]
  have g : b*(m-1)+b=m*b := by
    rw [←Nat.mul_succ,show (m-1).succ=m by omega,Nat.mul_comm]
  omega

theorem fromC (e : Link b m (C0 b m) t) : t=bar b m E ∨ t=bar b m F := by
  obtain ⟨r,w,odd⟩ := p
  obtain ⟨_,_,y,h,z⟩ := e
  unfold Col at z
  simp only [C0] at *
  have a : y=b-2 := by omega
  have q := h.invert
  rw [show 2*b-2-y=b by omega,Nat.sub_self,Nat.sub_zero] at q
  have k := q.bounds
  have f : m-1-t.f=0 := by
    have u := (q.stuck rfl).2.2 odd
    omega
  have u := q.total
  rw [f,Nat.add_zero,Nat.mul_zero] at u
  let x := 2*b-2-(b-1+t.l)
  have j : m*x+(m-1-t.a)<2*m := by unfold x;omega
  have small : x<2 := by
    by_cases v : 2≤x
    · have := Nat.mul_le_mul_left m v
      omega
    omega
  have lx : (x=0 ∧ m*x=0) ∨ (x=1 ∧ m*x=m) := by
    rcases (show x=0 ∨ x=1 by omega) with d|d <;> simp [d]
  have g := h.bounds
  unfold x at *
  cases t
  simp only [bar,E,F,Cut.mk.injEq] at *
  omega

end Params
end MersenneClock
