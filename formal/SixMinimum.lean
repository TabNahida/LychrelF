import SixZero
import ShiftMersenne

/-! Among shifts with no palindrome on the way, the minimum width is
six, attained for every delay p≥2 only by one word in base 2^p−1. -/
namespace SmallShift
open Shift Middle RecoverBase ColumnTape
set_option maxHeartbeats 3500000
variable {b x r t : Nat} {hb : 1<b}

def avoids (b x p : Nat) : Prop :=
  0<x ∧ Ordinary.orbit b x p=b*x ∧ ∀ i, i<p →
    Ordinary.rev b (Ordinary.orbit b x i)≠Ordinary.orbit b x i

theorem atLeastSix (hb : 1<b) (delay : 0<r) (h : avoids b x (r+1)) :
    6≤Ordinary.width b x := by
  obtain ⟨pos,hit,avoid⟩ := h
  have lo := minimum hb pos delay hit (avoid 0 (by omega))
  by_cases eq : Ordinary.width b x=5
  · exact (avoid 1 (by omega) (immediate hb pos delay hit eq)).elim
  omega

theorem full {p : Nat → Nat} (bound : ∀ i, p i≤1)
    (h : code p r+1=2^r) (lt : t<r) : p t=1 := by
  have small (j : Nat) : code p j<2^j := by
    induction j with
    | zero => simp [code]
    | succ j ih => rw [code,Nat.pow_succ]; have := bound j;omega
  induction r with
  | zero => omega
  | succ r ih =>
    rw [code,Nat.pow_succ] at h
    have a := bound r
    have l := small r
    by_cases q : t=r
    · rw [q];omega
    exact ih (by omega) (by omega)

theorem mersenne (hb : 1<b) (_delay : 0<r) (size : b+1=2^(r+1)) :
    avoids b (b*start b) (r+1) ∧ Ordinary.width b (b*start b)=6 := by
  obtain ⟨pos,w,_,hit,_⟩ := exception hb size
  have p := Nat.mul_pos (show 0<b by omega) pos
  have s := schedule hb p hit
  have w6 : Ordinary.width b (b*start b)=6 := by
    rw [Ordinary.width_eq hb] at w ⊢
    exact (widthTimes hb pos).trans (by rw [show width hb (start b)=5 from w])
  refine ⟨⟨p,hit,?_⟩,w6⟩
  rintro (_|t) hi pal
  · have e := (PalShift.criterion hb p hit).mp pal
    omega
  have l := (Visit.zeroCarries s (t:=t) (by omega) pal
    (show 1≤width hb (b*start b) from nonempty hb p)).1
  have a := (firstPair s).1
  rw [zeroLast hb pos,Nat.add_zero,Nat.mul_one] at a
  rw [Nat.pow_succ] at size
  have h := full (p:=up hb (b*start b) 1) (r:=r) (fun _ => bit_bound hb _ _)
    (by omega) (by omega : t<r)
  omega

theorem regularSix (s : Schedule hb x r) (delay : 0<r) (size : width hb x=6)
    (nonzero : 0<low hb x 0) :
    Ordinary.rev b (atTime b x 1)=atTime b x 1 := by
  obtain ⟨v,same⟩ := sixEquations s delay size
  have two : 2≤outerK hb x := by unfold outerK;omega
  have a := (v.aligned two).2.2
  have c := v.uniform two
  have l := (lastPair s).2
  rw [size] at l
  change pre hb x r 5=0 at l
  have edge : pre hb x r (width hb x)=0 := congrArg Cut.a (rightEnd s)
  have top : pre hb x r 0=0 := codeZero s.earlier
  apply noFlow s delay
  intro i hi
  apply firstBit delay
  change 2*pre hb x r i<_
  have q := v.half two
  have := Nat.two_pow_pos r
  rw [size] at edge
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 by omega) with h|h|h|h|h|h|h <;>
    rw [h] <;> omega

theorem shapeSix (s : Schedule hb x r) (delay : 0<r) (size : width hb x=6)
    (zero : low hb x 0=0) : b+1=2^(r+1) ∧ x=b*start b := by
  have v := (sixEquations s delay size).1
  rw [show outerK hb x=1 by unfold outerK;omega] at v
  obtain ⟨be,lo,hi,mi,unit,_⟩ := v.forced
  refine ⟨by rw [Nat.pow_succ];omega,?_⟩
  have l (j : Nat) (h : j<6) : high hb x j=low hb x (6-1-j) := by
    have p := across hb (show j<width hb x by omega)
    rw [size] at p
    exact p
  have e : high hb x 1=0 := (nextBits s).1.symm.trans lo
  have u := (l 0 (by decide)).symm.trans s.first
  have i := (l 1 (by decide)).symm.trans e
  have c := (l 2 (by decide)).symm.trans (show high hb x 2=b-1 by omega)
  have d := (l 3 (by decide)).symm.trans (show high hb x 3=b-2 by omega)
  have a := represent hb x
  rw [size] at a
  change low hb x 5=1 at u
  change low hb x 4=0 at i
  change low hb x 3=b-1 at c
  change low hb x 2=b-2 at d
  have ww : low hb x 1=b-1 := by omega
  simp [num,zero,ww,u,i,c,d] at a
  simp [start,sample,PowerBases.read]
  grind -verbose

theorem extremal (hb : 1<b) (delay : 0<r) :
    avoids b x (r+1) ∧ Ordinary.width b x=6 ↔ b+1=2^(r+1) ∧ x=b*start b := by
  constructor
  · rintro ⟨⟨pos,hit,avoid⟩,len⟩
    have s := schedule hb pos hit
    rw [Ordinary.width_eq hb] at len
    by_cases z : low hb x 0=0
    · exact shapeSix s delay len z
    exact (avoid 1 (by omega) (regularSix s delay len (by omega))).elim
  · rintro ⟨q,rfl⟩
    exact mersenne hb delay q

#print axioms atLeastSix
#print axioms extremal
end SmallShift
