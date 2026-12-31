import TradeCheck
import GaugeColumns

namespace DecimalTrade
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower next)
open DecimalRead
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {x y i j a b k n r t m u v p : Nat} {z : Bank} {s : Point}

/-- This is the indicator of a palindromic first output. -/
def hit (x : Nat) := if T x = Ordinary.rev 10 (T x) then 1 else 0

/-- In a growing sum the high digit is delayed by one place. -/
def lag (x j : Nat) :=
  if G x=0 then 0 else high ten (T x) j + 1

def Actual (x j : Nat) (s : Point) :=
  s.d=lag x j ∧ s.c=lower ten x j ∧
  s.h=upper ten x j ∧ (T x=Ordinary.rev 10 (T x) → s.m=1)

theorem startActual (hx : 0<x) (r : Nat) : Actual x 0 ⟨r,r,2*G x,0,1,G x⟩ := by
  refine ⟨?_,rfl,rfl,fun _ => rfl⟩
  rcases Middle.bit ten (n:=x) (j:=0) with g|g
  · simp [lag,G,g]
  have h : high ten (T x) 0=1 := (Middle.grows ten x hx).2 g
  simp [lag,G,g,h]

theorem Actual.advance (hs : Actual x j s) (hx : 0<x) (z : Bank) :
    let q := pair ten x j
    let a := upper ten x (j+1)
    let w := push z s q a
    Actual x (j+1) w ∧ w.x=read z s.x q ∧ w.y=read z s.y (pair ten (T x) j) := by
  obtain ⟨d,c,h,e⟩ := hs
  have l : low ten (T x) j = (pair ten x j+s.c)%10 := by
    rw [c]; exact (lowEq x j).2
  have f : (if s.d=0 then (pair ten x j+upper ten x (j+1))%10 else s.d-1) =
      high ten (T x) j := by
    rw [d]
    rcases Middle.bit ten (n:=x) (j:=0) with g|g
    · have v := (highEq x j hx).2
      rw [g,Nat.add_zero] at v
      simpa only [lag,G,g,↓reduceIte] using v.symm
    simp [lag,G,g]
  have newLag : (if s.d=0 then 0 else (pair ten x j+upper ten x (j+1))%10+1) =
      lag x (j+1) := by
    rw [d]
    rcases Middle.bit ten (n:=x) (j:=0) with g|g
    · simp [lag,G,g]
    have v := (highEq x j hx).2
    rw [g] at v
    simp [lag,G,g,T,v]
  dsimp only [push]
  rw [f,newLag,←l]
  refine ⟨⟨rfl,?_,rfl,?_⟩,rfl,rfl⟩
  · rw [c]; exact (lowEq x j).1.symm
  intro eq
  have v : high ten (T x) j=low ten (T x) j :=
    congrArg (fun w => Middle.atPos w j) ((Ordinary.palindrome ten _).mp eq).symm
  rw [ite_eq_left v,e eq]

theorem Actual.select (hs : Actual x j s) (hx : 0<x) (z : Bank) :
    ∃ v, v<19 ∧ Actual x (j+1) (step z s v) ∧
        (step z s v).x = read z s.x (pair ten x j) ∧
        (step z s v).y = read z s.y (pair ten (T x) j) := by
  have a := hiBound x (j+1)
  have b := qBound x j
  have h := hs.2.2.1.trans (highEq x j hx).1
  let v := 2*pair ten x j + upper ten x (j+1) - 19*s.h
  refine ⟨v,by unfold v;omega,?_⟩
  have k : 19*s.h+v=2*pair ten x j + upper ten x (j+1) := by unfold v;omega
  have u : (19*s.h+v)/2=pair ten x j := by omega
  have w : (19*s.h+v)%2=upper ten x (j+1) := by omega
  unfold step
  simp only [u,w]
  exact hs.advance hx z

end DecimalTrade
