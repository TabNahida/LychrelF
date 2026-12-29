import SignalOrbit

namespace DecimalCoding
open DecimalStrip (Gate Cell O W cut factor ten)
open DecimalSignal (neutral)
open Middle (pair next)
set_option maxHeartbeats 2400000
set_option maxRecDepth 131072
variable {n m x y j i k t w b d q r p h l a u : Nat} {s : Gate}

/-- The inner high-carry bit is recorded only on steps without growth. -/
def delta (d : Nat) (s : Gate) := if d=1 then 1-s.a else 0
def side (q : Nat) := if q<9 then 1 else 0
def weight (d : Nat) : Int := if d=1 then 2 else 1
def cost (d b : Nat) : Int :=
  if d=1 then 20-21*(b:Int) else 10-20*(b:Int)
def move (d q a : Nat) := if d=1 then (2*q+1+a)%21 else (q+10)%20
def right (d q a : Nat) : Gate := ⟨if d=1 then 1-a else q%10+1,q/10⟩

structure Follows (d b q r : Nat) (s : Gate) : Prop where
  mode : d=1 ∨ d=10
  small : q≤18
  avoid : q≠9
  carry : b=side q
  nextQ : r=move d q (delta d s)
  nextGate : s=right d q (delta d s)
  equation : (r:Int) = weight d*(q:Int)-cost d b+(delta d s:Int)

theorem flat (g : s.good 1) (c : b≤1) (e : Cell 1 (neutral 1 b) s q h l)
    (a : q≠9) : Follows 1 b q (h+l) s := by
  obtain ⟨i,j⟩ := g
  obtain ⟨z,x,y,f,v⟩ := e
  simp only [neutral] at f v
  have B : b=side q := by unfold side;split <;> omega
  have K : b+s.c=1 := by omega
  refine ⟨.inl rfl,z,a,B,?_,DecimalStrip.equal_gate ?_ ?_,?_⟩ <;>
    simp only [delta,move,right,cost,weight,ite_true] <;> omega

theorem gain (g : s.good 10) (c : b≤1) (e : Cell 10 (neutral 10 b) s q h l)
    (a : q≠9) : Follows 10 b q (h+l) s := by
  obtain ⟨i,j⟩ := g
  obtain ⟨z,x,y,f,v⟩ := e
  simp only [neutral] at f v
  have B : b=side q := by unfold side;split <;> omega
  have H : h=9*b := by
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;> omega
  refine ⟨.inr rfl,z,a,B,?_,DecimalStrip.equal_gate ?_ ?_,?_⟩ <;>
    simp only [delta,move,right,cost,weight,show ¬ (10:Nat)=1 by decide,ite_false] <;> omega

theorem follows (w : j<W x) (c : b≤1) (v : cut x j=neutral (factor x) b)
    (a : pair ten x j≠9) :
    Follows (factor x) b (pair ten x j) (pair ten (next 10 x) j) (cut x (j+1)) := by
  have e := DecimalStrip.at_cell w
  rw [v] at e
  have g := DecimalStrip.valid x (j+1)
  rw [show pair ten (next 10 x) j=Middle.high ten (next 10 x) j+
      Middle.low ten (next 10 x) j by simp only [pair,Nat.add_comm]]
  rcases DecimalStrip.factor_cases x with m|m <;> rw [m] at g e ⊢
  · exact flat g c e a
  · exact gain g c e a

theorem injective (m : d=1 ∨ d=10) (u : q≤18) (v : r≤18)
    (e : move d q i=move d r i) : q=r := by
  rcases m with rfl|rfl <;> simp only [move, show ¬ (10:Nat)=1 by decide,
    ite_true,ite_false] at e <;> omega

end DecimalCoding
