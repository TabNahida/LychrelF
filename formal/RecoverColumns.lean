import PalShift

/-! Read the initial digits out of the equations for a single shift.
The two recurrences below involve only the carry record and the delay. -/
namespace RecoverBase
open Shift Middle PowerRoots
set_option maxHeartbeats 2200000
variable {b r x j : Nat} {hb : 1<b}

structure Record where
  a : Nat → Nat
  f : Nat → Nat
  u : Nat → Nat
  v : Nat → Nat

def record (hb : 1<b) (x r : Nat) : Record :=
  ⟨fun j => code (up hb x j) r, fun j => code (down hb x j) r,
   fun j => up hb x j r, fun j => down hb x j r⟩

def prev (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => v i

def Record.P (z : Record) (m j : Nat) :=
  m*(prev z.u j+z.v (j+2))+z.a j+z.f (j+1)

def Record.Q (z : Record) (m j : Nat) :=
  m*(z.u j+z.v (j+1))+z.a (j+1)+z.f j

def finalSum (hb : 1<b) (x r j : Nat) := pair hb (atTime b x r) j

theorem outer (s : Schedule hb x r) :
    finalSum hb x r 0=b ∧ ∃ v, (record hb x r).P (2^r) 0=2^r*v := by
  have z := lastColumn s (nonempty hb s.pos)
  rw [zeroLast hb s.pos,(nextBits s).2,show down hb x 0 r=0 from rfl] at z
  unfold Col at z
  constructor
  · unfold finalSum;omega
  · refine ⟨down hb x 2 r,?_⟩
    change 2^r*(0+down hb x 2 r)+code (up hb x 0) r+code (down hb x 1) r=_
    rw [show code (up hb x 0) r=0 from codeZero s.earlier,(firstPair s).2.2.1,Nat.zero_add,Nat.add_zero]

theorem left (s : Schedule hb x r) (len : j<width hb x) :
    prev (finalSum hb x r) j + (record hb x r).u j =
      b*prev (record hb x r).u j + high hb x j := by
  cases j with
  | zero =>
    change 0+up hb x 0 r = b*0+_
    rw [s.first,up,s.last,Nat.mul_zero]
  | succ i =>
    have q := lastColumn s (show i<width hb x by omega)
    change pair hb (atTime b x r) i+up hb x (i+1) r=b*up hb x i r+_
    exact ((q.2.2.2.2.2.2.2.1).elim
      (fun ⟨a,e⟩ => by rw [a,Nat.mul_zero,Nat.zero_add,e])
      (fun ⟨a,e⟩ => by rw [a,Nat.mul_one,e]))

theorem right (s : Schedule hb x r) (len : j+1<width hb x) :
    finalSum hb x r (j+1) + (record hb x r).v (j+1) =
      b*(record hb x r).v (j+2)+low hb x j := by
  have q := lastColumn s len
  rw [lowMore hb s.pos] at q
  change pair hb (atTime b x r) (j+1)+down hb x (j+1) r=b*down hb x (j+2) r+_
  exact ((q.2.2.2.2.2.2.2.2).elim
    (fun ⟨a,e⟩ => by rw [a,Nat.mul_zero,Nat.zero_add,e])
    (fun ⟨a,e⟩ => by rw [a,Nat.mul_one,e]))

theorem relation {m hi lo before after y u v s t a f c d : Nat}
    (g : y+b*(a+d)=m*(hi+lo)+c+f)
    (l : before+u=b*s+hi) (h : after+v=b*t+lo) :
    m*(before+after)+(m*(u+v)+c+f)=y+b*(m*(s+t)+a+d) := by
  have z := congrArg (m*·) l
  have w := congrArg (m*·) h
  grind -verbose

theorem recurrence (s : Schedule hb x r) (len : j+1<width hb x) :
    let y := finalSum hb x r
    let z := record hb x r
    2^r*(prev y j+y (j+1))+z.Q (2^r) j=y j+b*z.P (2^r) j :=
  relation (history s (j:=j) (by omega) (Nat.le_refl r)).total (left s (by omega : j<width hb x)) (right s len)

theorem reflect (s : Schedule hb x r) (len : j<width hb x) :
    finalSum hb x r j=finalSum hb x r (width hb x-1-j) := by
  have a := s.widths r (Nat.le_refl _)
  have h : j < (Coded.digits hb (atTime b x r)).length := by
    change j<width hb (atTime b x r);omega
  have k : width hb x-1-j < (Coded.digits hb (atTime b x r)).length := by
    change _<width hb (atTime b x r);omega
  unfold finalSum pair low high
  rw [Middle.reflected _ h,Middle.reflected _ k]
  change low hb _ j + low hb _ (width hb (atTime b x r)-1-j)=
    low hb _ (width hb x-1-j)+low hb _ (width hb (atTime b x r)-1-(width hb x-1-j))
  rw [a,show width hb x-1-(width hb x-1-j)=j by omega,Nat.add_comm]

end RecoverBase
