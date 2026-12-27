import MersenneCuts

/-! Six states and their complements. Each carries an input digit and
one carry bit for the *preceding* single addition. -/
namespace MersenneClock
open Shift
set_option maxHeartbeats 2000000
variable {b m x y u v : Nat} {s t : Cut}

def Simple (b m : Nat) (s : Cut) (x u : Nat) :=
  ((s=A ∨ s=F ∨ s=E ∨ s=G) ∧ x=0 ∧ u=0) ∨
  (s=B0 m ∧ x=b-1 ∧ u=1) ∨ (s=C0 b m ∧ x=b-2 ∧ u=0)

def Known (b m : Nat) (s : Cut) (x u : Nat) :=
  Simple b m s x u ∨
    ∃ t y v, Simple b m t y v ∧ s=bar b m t ∧ x=b-1-y ∧ u=1-v

def Tip (b m : Nat) (s : Cut) := s=E ∨ s=bar b m E

def Live (b m : Nat) (s : Cut) := Tip b m s ∨
  ∃ t, Link b m s t ∧ (Tip b m t ∨ ∃ f, Link b m t f)

def Step (b m : Nat) (s t : Cut) (x u : Nat) := t.l=x ∧
  ∃ y v, Known b m t y v ∧ y+s.h+u=x+b*v

namespace Params
variable (p : Params b m)
include p

theorem simple (e : Simple b m s x u) :
    bar b m (bar b m s)=s ∧ x<b ∧ u≤1 := by
  have ⟨r,w,_⟩ := p
  rcases e with ⟨h,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rcases h with rfl|rfl|rfl|rfl <;> simp [bar,A,F,E,G] <;> omega
  · simp [bar,B0];omega
  · simp [bar,C0];omega

theorem known (e : Known b m s x u) :
    Known b m (bar b m s) (b-1-x) (1-u) ∧ x<b ∧ u≤1 := by
  rcases e with e|⟨t,y,v,f,rfl,rfl,rfl⟩
  · have m := p.simple e
    exact ⟨Or.inr ⟨_,_,_,e,rfl,rfl,rfl⟩,m.2⟩
  obtain ⟨a,g,h⟩ := p.simple f
  rw [a,show b-1-(b-1-y)=y by omega,show 1-(1-v)=v by omega]
  exact ⟨Or.inl f,by omega,by omega⟩

theorem close (e : Known b m E x u) : x=0 ∧ u=0 := by
  have ⟨r,w,_⟩ := p
  simp only [Known,Simple,bar,A,E,F,G,B0,C0,Cut.mk.injEq] at e
  rcases e with h|⟨q,y,v,h,g,_,_⟩
  · omega
  rcases h with ⟨h,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩
  · rcases h with rfl|rfl|rfl|rfl <;> simp only at g <;> omega
  · simp only at g;omega
  · simp only at g;omega

theorem flipTip (e : Tip b m s) : Tip b m (bar b m s) := by
  rcases e with rfl|rfl
  · exact Or.inr rfl
  · exact Or.inl (p.simple (s:=E) (x:=0) (u:=0) (Or.inl
      ⟨Or.inr (Or.inr (Or.inl rfl)),rfl,rfl⟩)).1

theorem flipLive (e : Live b m s) : Live b m (bar b m s) := by
  rcases e with e|⟨t,f,g⟩
  · exact Or.inl (p.flipTip e)
  refine Or.inr ⟨_,f.flip,?_⟩
  rcases g with g|⟨_,q⟩
  · exact Or.inl (p.flipTip g)
  · exact Or.inr ⟨_,q.flip⟩

theorem prune (e : Live b m (dead m)) : False := by
  have ⟨r,w,_⟩ := p
  rcases e with e|⟨t,f,g⟩
  · simp [Tip,dead,E,bar] at e
  have t' : t=trap b m := by
    rcases p.fromB f (Or.inr rfl) with ⟨q,_⟩|⟨_,a⟩
    · contradiction
    exact a
  subst t
  rcases g with g|⟨_,q⟩
  · simp [Tip,E,bar,trap] at g
  exact p.noTrap q

theorem advance (e : Simple b m s x u) (f : Link b m s t) (g : Live b m t) :
    Step b m s t x u := by
  have ⟨r,w,_⟩ := p
  rcases e with ⟨a,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rcases p.flat f a with ⟨l,z⟩|⟨l,z⟩
    · rcases z with rfl|rfl
      · exact ⟨rfl,b-1,1,Or.inl (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)),by omega⟩
      exact False.elim (p.prune g)
    · have h : t.l=0 := by rcases z with rfl|rfl <;> rfl
      exact ⟨h,0,0,Or.inl (Or.inl ⟨by rcases z with rfl|rfl <;> simp,rfl,rfl⟩),by omega⟩
  · rcases p.fromB f (Or.inl rfl) with ⟨_,rfl⟩|⟨l,_⟩
    · exact ⟨rfl,b-2,0,Or.inl (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)),by simp [B0];omega⟩
    contradiction
  · obtain ⟨q,i,a⟩ : ∃ q, (q=E ∨ q=F) ∧ t=bar b m q := by
      rcases p.fromC f with h|h
      · exact ⟨E,Or.inl rfl,h⟩
      · exact ⟨F,Or.inr rfl,h⟩
    subst t
    have k : (bar b m q).l=b-2 := by rcases i with rfl|rfl <;> simp [bar,E,F] <;> omega
    exact ⟨k,_,_,Or.inr ⟨q,0,0,Or.inl ⟨by rcases i with rfl|rfl <;> simp,rfl,rfl⟩,rfl,rfl,rfl⟩,by simp [C0];omega⟩

theorem flow (e : Known b m s x u) (f : Link b m s t) (g : Live b m t) :
    Step b m s t x u := by
  rcases e with e|⟨r,y,v,q,rfl,rfl,rfl⟩
  · exact p.advance e f g
  obtain ⟨a,i,j⟩ := p.simple q
  have h := f.flip
  rw [a] at h
  obtain ⟨l,w,z,mv,o⟩ := p.advance q h (p.flipLive g)
  obtain ⟨n,lo,up⟩ := p.known mv
  rw [f.unflip] at n
  have lim := h.limits
  have lim' := f.limits
  simp only [bar] at l
  refine ⟨by omega,_,_,n,?_⟩
  simp only [bar]
  rcases (show z=0 ∨ z=1 by omega) with a|a <;> simp [a] at o ⊢ <;> omega

end Params
end MersenneClock
